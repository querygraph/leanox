/* Nonblocking datagrams. OCaml's Unix.sendto and recvfrom cap the
   transfer at their internal buffer size and discard MSG_TRUNC. */
#include <errno.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/socketaddr.h>
#include <caml/unixsupport.h>

value leanox_udp_send(value fd, value data, value dest) {
  union sock_addr_union sa;
  socklen_param_type len = 0;
  if (Is_block(dest)) caml_unix_get_sockaddr(Field(dest, 0), &sa, &len);
  ssize_t n = sendto(Int_val(fd), String_val(data), caml_string_length(data), 0,
                     len ? &sa.s_gen : NULL, len);
  if (n < 0) caml_uerror("sendto", Nothing);
  return Val_unit;
}

value leanox_udp_recv(value fd, value buf) {
  CAMLparam2(fd, buf);
  CAMLlocal2(result, src);
  union sock_addr_union sa;
  struct iovec iov = {Bytes_val(buf), caml_string_length(buf)};
  struct msghdr msg = {.msg_name = &sa, .msg_namelen = sizeof sa,
                       .msg_iov = &iov, .msg_iovlen = 1};
  ssize_t n = recvmsg(Int_val(fd), &msg, 0);
  if (n < 0) caml_uerror("recvmsg", Nothing);
  if (msg.msg_flags & MSG_TRUNC) caml_unix_error(EMSGSIZE, "recvmsg", Nothing);
  src = caml_unix_alloc_sockaddr(&sa, msg.msg_namelen, -1);
  result = caml_alloc_tuple(2);
  Store_field(result, 0, Val_long(n));
  Store_field(result, 1, src);
  CAMLreturn(result);
}

static void option(value fd, int level, int name, const void *data, socklen_t len) {
  if (setsockopt(Int_val(fd), level, name, data, len) < 0)
    caml_uerror("setsockopt", Nothing);
}

/* Option order follows the OCaml variant. IPv4 multicast values are
   bytes on BSD, whereas IPv6 takes an int. */
value leanox_udp_option(value fd, value ipv6, value kind, value arg) {
  static const int v4[] = {IP_TTL, IP_MULTICAST_TTL, IP_MULTICAST_LOOP};
  static const int v6[] = {IPV6_UNICAST_HOPS, IPV6_MULTICAST_HOPS, IPV6_MULTICAST_LOOP};
  int i = Int_val(kind), n = Int_val(arg);
  if (Bool_val(ipv6)) option(fd, IPPROTO_IPV6, v6[i], &n, sizeof n);
  else if (i == 0) option(fd, IPPROTO_IP, v4[i], &n, sizeof n);
  else {
    unsigned char byte = n;
    option(fd, IPPROTO_IP, v4[i], &byte, sizeof byte);
  }
  return Val_unit;
}

/* IPAddr carries no IPv6 scope ID. Use the default interface, as
   libuv does for an address without a zone. */
value leanox_udp_interface(value fd, value addr) {
  if (caml_string_length(addr) == 4) {
    struct in_addr ip = GET_INET_ADDR(addr);
    option(fd, IPPROTO_IP, IP_MULTICAST_IF, &ip, sizeof ip);
  } else {
    unsigned int index = 0;
    option(fd, IPPROTO_IPV6, IPV6_MULTICAST_IF, &index, sizeof index);
  }
  return Val_unit;
}

value leanox_udp_membership(value fd, value group, value iface, value join) {
  if (caml_string_length(group) == 4) {
    struct ip_mreq req = {.imr_multiaddr = GET_INET_ADDR(group)};
    if (Is_block(iface)) req.imr_interface = GET_INET_ADDR(Field(iface, 0));
    option(fd, IPPROTO_IP, Bool_val(join) ? IP_ADD_MEMBERSHIP : IP_DROP_MEMBERSHIP,
           &req, sizeof req);
  } else {
    struct ipv6_mreq req = {.ipv6mr_multiaddr = GET_INET6_ADDR(group)};
    option(fd, IPPROTO_IPV6, Bool_val(join) ? IPV6_JOIN_GROUP : IPV6_LEAVE_GROUP,
           &req, sizeof req);
  }
  return Val_unit;
}
