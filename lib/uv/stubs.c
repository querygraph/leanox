#include <stdint.h>
#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/unixsupport.h>

/* Lean ships the archive without uv.h. These are the public libuv 1.x
   CPU records on the same 64-bit Unix ABI as the interpreter. */
struct uv_cpu_times_s {
  uint64_t user, nice, sys, idle, irq;
};
struct uv_cpu_info_s {
  const char *model;
  int speed;
  struct uv_cpu_times_s cpu_times;
};
extern int uv_cpu_info(struct uv_cpu_info_s **, int *);
extern void uv_free_cpu_info(struct uv_cpu_info_s *, int);

value leanox_cpu_info(value unit) {
  CAMLparam1(unit);
  CAMLlocal2(result, cpu);
  struct uv_cpu_info_s *cores;
  int count;
  int rc = uv_cpu_info(&cores, &count);
  if (rc < 0) caml_unix_error(-rc, "uv_cpu_info", Nothing);
  result = caml_alloc_tuple(count);
  for (int i = 0; i < count; i++) {
    const struct uv_cpu_info_s *core = &cores[i];
    cpu = caml_alloc_tuple(3);
    Store_field(cpu, 0, caml_copy_string(core->model));
    Store_field(cpu, 1, Val_int(core->speed));
    Store_field(cpu, 2, caml_alloc_initialized_string(
        sizeof core->cpu_times, (const char *)&core->cpu_times));
    Store_field(result, i, cpu);
  }
  uv_free_cpu_info(cores, count);
  CAMLreturn(result);
}

#define MEMORY_QUERY(name) \
  extern uint64_t uv_get_##name##_memory(void); \
  value leanox_##name##_memory(value unit) { \
    return caml_copy_int64(uv_get_##name##_memory()); \
  }

MEMORY_QUERY(free)
MEMORY_QUERY(total)
MEMORY_QUERY(constrained)
MEMORY_QUERY(available)

#include <netinet/in.h>
#include <caml/socketaddr.h>

union interface_address {
  struct sockaddr_in v4;
  struct sockaddr_in6 v6;
};
struct uv_interface_address_s {
  char *name;
  char phys_addr[6];
  int is_internal;
  union interface_address address, netmask;
};
extern int uv_interface_addresses(struct uv_interface_address_s **, int *);
extern void uv_free_interface_addresses(struct uv_interface_address_s *, int);

static value ip(int family, union interface_address *addr) {
  return family == AF_INET6
    ? caml_unix_alloc_inet6_addr(&addr->v6.sin6_addr)
    : caml_unix_alloc_inet_addr(&addr->v4.sin_addr);
}

value leanox_interfaces(value unit) {
  CAMLparam1(unit);
  CAMLlocal2(result, entry);
  struct uv_interface_address_s *list;
  int count;
  int rc = uv_interface_addresses(&list, &count);
  if (rc < 0) caml_unix_error(-rc, "uv_interface_addresses", Nothing);
  result = caml_alloc_tuple(count);
  for (int i = 0; i < count; i++) {
    struct uv_interface_address_s *item = &list[i];
    int family = item->address.v4.sin_family;
    entry = caml_alloc_tuple(5);
    Store_field(entry, 0, caml_copy_string(item->name));
    Store_field(entry, 1, caml_alloc_initialized_string(sizeof item->phys_addr, item->phys_addr));
    Store_field(entry, 2, Val_bool(item->is_internal));
    Store_field(entry, 3, ip(family, &item->address));
    Store_field(entry, 4, ip(family, &item->netmask));
    Store_field(result, i, entry);
  }
  uv_free_interface_addresses(list, count);
  CAMLreturn(result);
}

/* Match Lean 4.36's runtime/uv/system.cpp, including its buffer size.
   The interpreter inherits libuv's argument setup from the host. */
extern int uv_get_process_title(char *, size_t);
extern int uv_set_process_title(const char *);

value leanox_get_process_title(value unit) {
  char title[512];
  int rc = uv_get_process_title(title, sizeof title);
  if (rc < 0) caml_unix_error(-rc, "uv_get_process_title", Nothing);
  return caml_copy_string(title);
}

value leanox_set_process_title(value title) {
  int rc = uv_set_process_title(String_val(title));
  if (rc < 0) caml_unix_error(-rc, "uv_set_process_title", Nothing);
  return Val_unit;
}
