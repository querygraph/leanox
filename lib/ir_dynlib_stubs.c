#include <dlfcn.h>
#include <caml/alloc.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/misc.h>
#include <caml/signals.h>

value leanox_dlopen(value path) {
  CAMLparam1(path);
  /* A library constructor can block. Neither a path in the OCaml heap
     nor the loader's thread-local error buffer may cross the boundary. */
  char *file = caml_stat_strdup(String_val(path));
  caml_enter_blocking_section();
  void *handle = dlopen(file, RTLD_LAZY | RTLD_GLOBAL);
  const char *error = handle ? NULL : dlerror();
  char *message = error ? caml_stat_strdup(error) : NULL;
  caml_leave_blocking_section();
  caml_stat_free(file);
  if (!handle) {
    value text = caml_copy_string(message ? message : "");
    caml_stat_free(message);
    caml_failwith_value(text);
  }
  CAMLreturn(caml_copy_nativeint((intnat)handle));
}

value leanox_dlclose(value handle) {
  dlclose((void *)Nativeint_val(handle));
  return Val_unit;
}

value leanox_dlsym(value handle, value name) {
  CAMLparam2(handle, name);
  /* A null symbol address can be valid. Only a fresh loader error
     distinguishes an absent symbol. */
  dlerror();
  void *address = dlsym((void *)Nativeint_val(handle), String_val(name));
  if (dlerror()) CAMLreturn(Val_none);
  CAMLreturn(caml_alloc_some(caml_copy_nativeint((intnat)address)));
}
