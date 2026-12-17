/* A socket owner can retire a listener during collection, when calling
   OCaml is unsafe. Keep the event loop's single activity count here. */
#include <errno.h>
#include <stdatomic.h>
#include <stddef.h>
#include <unistd.h>
#include <caml/custom.h>
#include <caml/memory.h>

static atomic_size_t activity;

CAMLprim value leanox_loop_activate(value unit) {
  atomic_fetch_add(&activity, 1);
  return Val_unit;
}

CAMLprim value leanox_loop_deactivate(value unit) {
  atomic_fetch_sub(&activity, 1);
  return Val_unit;
}

CAMLprim value leanox_loop_alive(value unit) {
  return Val_bool(atomic_load(&activity) != 0);
}

struct owner { int fd, listening; };
#define Owner(v) ((struct owner *)Data_custom_val(v))

static void release(value v) {
  int saved = errno;
  if (Owner(v)->fd >= 0) close(Owner(v)->fd);
  if (Owner(v)->listening) leanox_loop_deactivate(Val_unit);
  errno = saved;
}

static const struct custom_operations ops = {
  "leanox.socket", release, custom_compare_default, custom_hash_default,
  custom_serialize_default, custom_deserialize_default, custom_compare_ext_default,
  custom_fixed_length_default
};

CAMLprim value leanox_socket_own(value fd) {
  value v = caml_alloc_custom(&ops, sizeof(struct owner), 0, 1);
  *Owner(v) = (struct owner){ Int_val(fd), 0 };
  return v;
}

CAMLprim value leanox_socket_fd(value v) {
  return Val_int(Owner(v)->fd);
}

/* An explicit close, on the event loop domain between polls: the
   descriptor and the listener's activity go now, the owner later. */
CAMLprim value leanox_socket_close(value v) {
  if (Owner(v)->fd >= 0) close(Owner(v)->fd);
  Owner(v)->fd = -1;
  if (Owner(v)->listening) leanox_loop_deactivate(Val_unit);
  Owner(v)->listening = 0;
  return Val_unit;
}

/* Serialized by the socket read lock. Repeated listen only changes backlog. */
CAMLprim value leanox_socket_listening(value v) {
  if (!Owner(v)->listening) {
    Owner(v)->listening = 1;
    leanox_loop_activate(Val_unit);
  }
  return Val_unit;
}
