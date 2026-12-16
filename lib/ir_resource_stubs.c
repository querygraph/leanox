/* Unix observations for Std.Internal.UV.System. LeanOx reads the scalar
   section of a constructor in little-endian order on its 64-bit hosts. */
#define _GNU_SOURCE
#include <errno.h>
#include <stdint.h>
#include <sys/resource.h>
#include <time.h>
#ifdef __APPLE__
#include <sys/sysctl.h>
#endif
#include <caml/alloc.h>
#include <caml/mlvalues.h>
#include <caml/unixsupport.h>

value leanox_uptime(value unit) {
#ifdef __APPLE__
  int mib[] = {CTL_KERN, KERN_BOOTTIME};
  struct timeval boot;
  size_t size = sizeof boot;
  if (sysctl(mib, 2, &boot, &size, NULL, 0)) caml_uerror("sysctl", Nothing);
  time_t now = time(NULL);
  if (now == (time_t)-1) caml_uerror("time", Nothing);
  return Val_long(now - boot.tv_sec);
#else
  struct timespec t;
  if (clock_gettime(CLOCK_BOOTTIME, &t)) caml_uerror("clock_gettime", Nothing);
  return Val_long(t.tv_sec);
#endif
}

static uint64_t milliseconds(struct timeval t) {
  return (uint64_t)t.tv_sec * 1000 + t.tv_usec / 1000;
}

value leanox_getrusage(value unit) {
  struct rusage r;
  if (getrusage(RUSAGE_SELF, &r)) caml_uerror("getrusage", Nothing);
  /* RUsage has no object fields. libuv reports peak RSS in KiB. */
  uint64_t words[] = {
    milliseconds(r.ru_utime), milliseconds(r.ru_stime), r.ru_maxrss,
    r.ru_ixrss, r.ru_idrss, r.ru_isrss, r.ru_minflt, r.ru_majflt,
    r.ru_nswap, r.ru_inblock, r.ru_oublock, r.ru_msgsnd, r.ru_msgrcv,
    r.ru_nsignals, r.ru_nvcsw, r.ru_nivcsw
  };
#ifdef __APPLE__
  words[2] /= 1024;
#endif
  return caml_alloc_initialized_string(sizeof words, (const char *)words);
}

value leanox_getpriority(value pid) {
  /* A nice value of -1 is also a successful result. */
  errno = 0;
  int priority = getpriority(PRIO_PROCESS, Int_val(pid));
  if (priority == -1 && errno) caml_uerror("getpriority", Nothing);
  return Val_int(priority);
}

value leanox_setpriority(value pid, value priority) {
  if (setpriority(PRIO_PROCESS, Int_val(pid), Int_val(priority)))
    caml_uerror("setpriority", Nothing);
  return Val_unit;
}
