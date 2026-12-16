/* Unix.getaddrinfo discards the EAI code on failure. Lean reports it
   through the returned promise, in libuv's portable error numbering. */
#define _GNU_SOURCE
#include <errno.h>
#include <netdb.h>
#include <caml/misc.h>
#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/signals.h>
#include <caml/socketaddr.h>
#include <caml/unixsupport.h>

static const struct { int eai, code; const char *text; } errors[] = {
#ifdef EAI_ADDRFAMILY
  {EAI_ADDRFAMILY, 3000, "address family not supported"},
#endif
  {EAI_AGAIN, 3001, "temporary failure"},
  {EAI_BADFLAGS, 3002, "bad ai_flags value"},
  {EAI_FAIL, 3004, "permanent failure"},
  {EAI_FAMILY, 3005, "ai_family not supported"},
  {EAI_MEMORY, 3006, "out of memory"},
#if defined(EAI_NODATA) && EAI_NODATA != EAI_NONAME
  {EAI_NODATA, 3007, "no address"},
#endif
  {EAI_NONAME, 3008, "unknown node or service"},
  {EAI_OVERFLOW, 3009, "argument buffer overflow"},
  {EAI_SERVICE, 3010, "service not available for socket type"},
  {EAI_SOCKTYPE, 3011, "socket type not supported"},
#ifdef EAI_BADHINTS
  {EAI_BADHINTS, 3013, "invalid value for hints"},
#endif
#ifdef EAI_PROTOCOL
  {EAI_PROTOCOL, 3014, "resolved protocol is unknown"},
#endif
  {0, 0, NULL}
};

static int resolver_error(int rc, int system_error) {
  if (rc == EAI_SYSTEM) return system_error;
  for (int i = 0; errors[i].text; i++)
    if (errors[i].eai == rc) return errors[i].code;
  return EINVAL;
}

const char *leanox_dns_message(int code) {
  for (int i = 0; errors[i].text; i++)
    if (errors[i].code == code) return errors[i].text;
  return NULL;
}

value leanox_getaddrinfo(value host, value service, value family) {
  CAMLparam3(host, service, family);
  CAMLlocal2(result, ip);
  struct addrinfo hints = {0}, *first;
  hints.ai_family = Int_val(family) == 1 ? AF_INET :
                    Int_val(family) == 2 ? AF_INET6 : AF_UNSPEC;
  char *h = caml_stat_strdup(String_val(host));
  char *s = caml_string_length(service) ? caml_stat_strdup(String_val(service)) : NULL;
  caml_enter_blocking_section();
  int rc = getaddrinfo(h, s, &hints, &first);
  int err = errno;
  caml_leave_blocking_section();
  caml_stat_free(h);
  if (s) caml_stat_free(s);
  if (rc) caml_unix_error(resolver_error(rc, err), "getaddrinfo", Nothing);

  /* Keep the resolver's order and duplicates, including distinct
     protocols for the same address. */
  mlsize_t count = 0;
  for (struct addrinfo *p = first; p; p = p->ai_next)
    if (p->ai_family == AF_INET || p->ai_family == AF_INET6) count++;
  result = caml_alloc(count, 0);
  mlsize_t i = 0;
  for (struct addrinfo *p = first; p; p = p->ai_next) {
    if (p->ai_family == AF_INET)
      ip = caml_unix_alloc_inet_addr(&((struct sockaddr_in *)p->ai_addr)->sin_addr);
    else if (p->ai_family == AF_INET6)
      ip = caml_unix_alloc_inet6_addr(&((struct sockaddr_in6 *)p->ai_addr)->sin6_addr);
    else continue;
    Store_field(result, i, ip);
    i++;
  }
  freeaddrinfo(first);
  CAMLreturn(result);
}

value leanox_getnameinfo(value address) {
  CAMLparam1(address);
  CAMLlocal1(result);
  union sock_addr_union sa;
  socklen_param_type len;
  char host[NI_MAXHOST], service[NI_MAXSERV];
  caml_unix_get_sockaddr(address, &sa, &len);
  caml_enter_blocking_section();
  int rc = getnameinfo(&sa.s_gen, len, host, sizeof host, service, sizeof service, 0);
  int err = errno;
  caml_leave_blocking_section();
  if (rc) caml_unix_error(resolver_error(rc, err), "getnameinfo", Nothing);
  result = caml_alloc_tuple(2);
  Store_field(result, 0, caml_copy_string(host));
  Store_field(result, 1, caml_copy_string(service));
  CAMLreturn(result);
}
