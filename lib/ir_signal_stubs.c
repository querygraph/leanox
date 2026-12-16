/* The handler never enters OCaml. Each signal has its own pending bit.
   Pipe bytes are wakeups only, so even a full pipe cannot lose a bit. */
#include <errno.h>
#include <signal.h>
#include <stdatomic.h>
#include <unistd.h>
#include <caml/mlvalues.h>
#include <caml/unixsupport.h>

_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "signal delivery needs lock-free int");
static atomic_int writer;
static atomic_int pending[NSIG];
static struct sigaction previous[NSIG];

static void wake(int fd) {
  int saved = errno;
  while (write(fd, "s", 1) < 0 && errno == EINTR) {}
  errno = saved;
}

/* The loop owns both ends for the lifetime of the process. Both
   operations are nonblocking, so no runtime lock handoff is needed. */
CAMLprim value leanox_loop_notify(value fd) {
  wake(Int_val(fd));
  return Val_unit;
}

CAMLprim value leanox_loop_drain(value fd) {
  char bytes[256];
  while (read(Int_val(fd), bytes, sizeof bytes) < 0 && errno == EINTR) {}
  return Val_unit;
}

static void received(int n) {
  if (!atomic_exchange(&pending[n], 1)) wake(atomic_load(&writer));
}

CAMLprim value leanox_signal_wake(value unit) {
  wake(atomic_load(&writer));
  return Val_unit;
}

/* The registry lock serializes changes to process-wide dispositions.
   Refuse to take over a handler belonging to the runtime or host. */
CAMLprim value leanox_signal_install(value number, value fd) {
  intnat n = Long_val(number);
  if (n <= 0 || n >= NSIG || n == SIGPIPE || n == SIGBUS || n == SIGFPE ||
      n == SIGILL || n == SIGSEGV || n == SIGSTOP || n == SIGKILL)
    caml_unix_error(EINVAL, "signal", Nothing);
  struct sigaction old, action = {0};
  if (sigaction(n, NULL, &old)) caml_uerror("signal", Nothing);
  if (old.sa_handler != SIG_DFL && old.sa_handler != SIG_IGN)
    caml_unix_error(EBUSY, "signal", Nothing);
  sigemptyset(&action.sa_mask);
  action.sa_handler = received;
  action.sa_flags = SA_RESTART;
  atomic_store(&writer, Int_val(fd));
  atomic_store(&pending[n], 0);
  if (sigaction(n, &action, &previous[n])) caml_uerror("signal", Nothing);
  return Val_unit;
}

CAMLprim value leanox_signal_take(value number) {
  return Val_bool(atomic_exchange(&pending[Int_val(number)], 0));
}

CAMLprim value leanox_signal_restore(value number) {
  intnat n = Long_val(number);
  struct sigaction current;
  if (!sigaction(n, NULL, &current) && current.sa_handler == received)
    sigaction(n, &previous[n], NULL);
  return Val_unit;
}
