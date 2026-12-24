/* The few operating system facts OCaml's Unix library does not expose:
   errno numbers and Lean's classification of them, nanosecond file times,
   clocks and flock. Each raises Unix_error on failure, like Unix does. */
#define _GNU_SOURCE
#include <errno.h>
#include <signal.h>
#include <spawn.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <sys/file.h>
#include <stdio.h>
#include <sys/stat.h>
#include <sys/utsname.h>
#include <time.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <sys/socket.h>
#include <caml/alloc.h>
#include <caml/memory.h>
#include <caml/mlvalues.h>
#include <caml/signals.h>
#include <caml/unixsupport.h>

/* How Lean's runtime (lean_decode_io_error) reports each errno: the
   IO.Error constructor and the text of its details. The rows were read
   from Lean 4.36's own runtime on macOS and are keyed by name, so each
   platform supplies its own numbers. Any other errno is an otherError. */
static const struct { int code; int kind; const char *text; } io_errors[] = {
  {EPERM, 13, "operation not permitted"},
  {ENOENT, 11, "no such file or directory"},
  {ESRCH, 16, "no such process"},
  {EINTR, 10, "interrupted system call"},
  {EIO, 5, "i/o error"},
  {ENXIO, 16, "no such device or address"},
  {E2BIG, 14, "argument list too long"},
  {ENOEXEC, 12, "exec format error"},
  {EBADF, 12, "bad file descriptor"},
  {ECHILD, 16, "no such process"},
  {EDEADLK, 2, "resource busy or locked"},
  {ENOMEM, 14, "not enough memory"},
  {EACCES, 13, "permission denied"},
  {EFAULT, 1, "bad address in system call argument"},
  {EBUSY, 2, "resource busy or locked"},
  {EEXIST, 0, "file already exists"},
  {EXDEV, 4, "cross-device link not permitted"},
  {ENODEV, 4, "no such device"},
  {ENOTDIR, 15, "not a directory"},
  {EISDIR, 15, "illegal operation on a directory"},
  {EINVAL, 12, "invalid argument"},
  {ENFILE, 14, "file table overflow"},
  {EMFILE, 14, "too many open files"},
  {ENOTTY, 7, "inappropriate ioctl for device"},
  {ETXTBSY, 2, "text file is busy"},
  {EFBIG, 13, "file too large"},
  {ENOSPC, 14, "no space left on device"},
  {ESPIPE, 4, "invalid seek"},
  {EROFS, 13, "read-only file system"},
  {EMLINK, 14, "too many links"},
  {EPIPE, 3, "broken pipe"},
  {EDOM, 12, "invalid argument"},
  {ERANGE, 4, "result too large"},
  {EAGAIN, 14, "resource temporarily unavailable"},
  {EINPROGRESS, 0, "socket is already connected"},
  {EALREADY, 1, "connection already in progress"},
  {ENOTSOCK, 12, "socket operation on non-socket"},
  {EDESTADDRREQ, 12, "destination address required"},
  {EMSGSIZE, 14, "message too long"},
  {EPROTOTYPE, 8, "protocol wrong type for socket"},
  {ENOPROTOOPT, 4, "protocol not available"},
  {EPROTONOSUPPORT, 8, "protocol not supported"},
  {ESOCKTNOSUPPORT, 1, "socket type not supported"},
  {ENOTSUP, 4, "operation not supported on socket"},
  {EAFNOSUPPORT, 4, "address family not supported"},
  {EADDRINUSE, 2, "address already in use"},
  {EADDRNOTAVAIL, 4, "address not available"},
  {ENETDOWN, 3, "network is down"},
  {ENETUNREACH, 16, "network is unreachable"},
  {ENETRESET, 3, "connection reset by peer"},
  {ECONNABORTED, 13, "software caused connection abort"},
  {ECONNRESET, 3, "connection reset by peer"},
  {ENOBUFS, 14, "no buffer space available"},
  {EISCONN, 0, "socket is already connected"},
  {ENOTCONN, 12, "socket is not connected"},
  {ESHUTDOWN, 1, "cannot send after transport endpoint shutdown"},
  {ETIMEDOUT, 9, "connection timed out"},
  {ECONNREFUSED, 16, "connection refused"},
  {ELOOP, 12, "too many symbolic links encountered"},
  {ENAMETOOLONG, 12, "name too long"},
  {EHOSTDOWN, 1, "host is down"},
  {EHOSTUNREACH, 16, "host is unreachable"},
  {ENOTEMPTY, 6, "directory not empty"},
  {ENOLCK, 14, "resource temporarily unavailable"},
  {ENOSYS, 4, "function not implemented"},
#ifdef EFTYPE
  {EFTYPE, 1, "inappropriate file type or format"},
#endif
  {EOVERFLOW, 1, "value too large for defined data type"},
  {ECANCELED, 1, "operation canceled"},
  {EIDRM, 3, "broken pipe"},
  {ENOMSG, 16, "no data available"},
  {EILSEQ, 12, "illegal byte sequence"},
  {EBADMSG, 8, "protocol error"},
  {ENODATA, 16, "no data available"},
  {ENOLINK, 3, "connection reset by peer"},
  {ENOSR, 14, "no buffer space available"},
  {ENOSTR, 12, "invalid argument"},
  {EPROTO, 8, "protocol error"},
  {ETIME, 9, "connection timed out"},
  {EOPNOTSUPP, 4, "operation not supported on socket"},
};

extern const char *leanox_dns_message(int code);

/* The IO.Error constructor, errno and details for a Unix error. */
value leanox_io_error(value err) {
  CAMLparam1(err);
  CAMLlocal1(r);
  int e = caml_unix_code_of_unix_error(err), kind = 1;
  char unknown[64];
  const char *text = NULL;
  for (size_t i = 0; i < sizeof io_errors / sizeof io_errors[0]; i++)
    if (io_errors[i].code == e) { kind = io_errors[i].kind; text = io_errors[i].text; break; }
  if (!text) text = leanox_dns_message(e);
  if (!text) { snprintf(unknown, sizeof unknown, "Unknown system error %d", -e); text = unknown; }
  r = caml_alloc_tuple(3);
  Store_field(r, 0, Val_int(kind));
  Store_field(r, 1, Val_int(e));
  Store_field(r, 2, caml_copy_string(text));
  CAMLreturn(r);
}

/* stat or lstat: access and modification times as seconds and
   nanoseconds, size, link count and kind (0 directory, 1 file,
   2 symbolic link, 3 other), the order of Lean's FileType. */
value leanox_stat(value path, value follow) {
  CAMLparam2(path, follow);
  CAMLlocal1(r);
  struct stat st;
  char *p = caml_stat_strdup(String_val(path));
  caml_enter_blocking_section();
  int rc = Bool_val(follow) ? stat(p, &st) : lstat(p, &st);
  caml_leave_blocking_section();
  caml_stat_free(p);
  if (rc != 0) caml_uerror("stat", path);
#ifdef __APPLE__
  struct timespec a = st.st_atimespec, m = st.st_mtimespec;
#else
  struct timespec a = st.st_atim, m = st.st_mtim;
#endif
  int kind = S_ISDIR(st.st_mode) ? 0 : S_ISREG(st.st_mode) ? 1 : S_ISLNK(st.st_mode) ? 2 : 3;
  r = caml_alloc_tuple(7);
  Store_field(r, 0, Val_long(a.tv_sec));
  Store_field(r, 1, Val_long(a.tv_nsec));
  Store_field(r, 2, Val_long(m.tv_sec));
  Store_field(r, 3, Val_long(m.tv_nsec));
  Store_field(r, 4, Val_long(st.st_size));
  Store_field(r, 5, Val_long(st.st_nlink));
  Store_field(r, 6, Val_int(kind));
  CAMLreturn(r);
}

/* Nanoseconds of the monotonic clock. */
value leanox_mono_nanos(value unit) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return Val_long((long)t.tv_sec * 1000000000L + t.tv_nsec);
}

/* Seconds and nanoseconds since the epoch. */
value leanox_realtime(value unit) {
  CAMLparam1(unit);
  CAMLlocal1(r);
  struct timespec t;
  clock_gettime(CLOCK_REALTIME, &t);
  r = caml_alloc_tuple(2);
  Store_field(r, 0, Val_long(t.tv_sec));
  Store_field(r, 1, Val_long(t.tv_nsec));
  CAMLreturn(r);
}

/* flock with 0 unlock, 1 shared, 2 exclusive; without blocking, false
   when another holds the lock. */
value leanox_flock(value fd, value how, value block) {
  int op = Int_val(how) == 0 ? LOCK_UN : Int_val(how) == 1 ? LOCK_SH : LOCK_EX;
  if (!Bool_val(block)) op |= LOCK_NB;
  caml_enter_blocking_section();
  int rc = flock(Int_val(fd), op);
  int e = errno;
  caml_leave_blocking_section();
  if (rc == 0) return Val_true;
  if (e == EWOULDBLOCK && !Bool_val(block)) return Val_false;
  errno = e;
  caml_uerror("flock", Nothing);
}

/* IO.FS.renameIfNew (Lean 4.37): an atomic rename that fails when the
   target exists, as Lean's runtime does it. */
#if defined(__APPLE__)
#include <fcntl.h>
#include <stdio.h>
#else
#include <fcntl.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <linux/fs.h>
#endif
value leanox_rename_if_new(value from, value to) {
#if defined(__APPLE__)
  int rc = renameatx_np(AT_FDCWD, String_val(from), AT_FDCWD, String_val(to), RENAME_EXCL);
#else
  int rc = syscall(SYS_renameat2, AT_FDCWD, String_val(from), AT_FDCWD, String_val(to), RENAME_NOREPLACE);
#endif
  if (rc != 0) caml_uerror("rename", Nothing);
  return Val_unit;
}

/* setenv copies both arguments. No pointers into the OCaml heap are
   retained in the process environment. */
value leanox_change_env(value key, value replacement) {
  if (Is_none(replacement)) {
    if (unsetenv(String_val(key)) != 0) caml_uerror("unsetenv", Nothing);
  } else {
    if (setenv(String_val(key), String_val(Some_val(replacement)), 1) != 0)
      caml_uerror("setenv", Nothing);
  }
  return Val_unit;
}

static void system_name(struct utsname *u) {
  if (uname(u) != 0) caml_uerror("uname", Nothing);
}

/* Field order of Std.Internal.UV.System.UnameInfo. */
value leanox_uname(value unit) {
  struct utsname u;
  system_name(&u);
  const char *fields[] = {u.sysname, u.release, u.version, u.machine, NULL};
  return caml_copy_string_array(fields);
}

/* The target triple of this machine, in the form Lean reports it. */
value leanox_target(value unit) {
  struct utsname u;
  char buf[600];
  system_name(&u);
#if defined(__APPLE__)
  snprintf(buf, sizeof buf, "%s-apple-darwin%s", u.machine, u.release);
#elif defined(__linux__)
  snprintf(buf, sizeof buf, "%s-unknown-linux-gnu", u.machine);
#else
  snprintf(buf, sizeof buf, "%s-unknown-%s", u.machine, u.sysname);
#endif
  return caml_copy_string(buf);
}

/* Start a process with posix_spawnp, which is safe while other domains
   run, unlike fork: the program searched in PATH, its arguments and
   environment, its working directory if given, the descriptors for its
   standard streams, and whether it starts a new session. */
value leanox_spawn(value cmd, value argv, value env, value cwd, value fds, value setsid) {
  CAMLparam5(cmd, argv, env, cwd, fds);
  CAMLxparam1(setsid);
  size_t na = Wosize_val(argv), ne = Wosize_val(env);
  char **a = malloc((na + 1) * sizeof *a), **e = malloc((ne + 1) * sizeof *e);
  for (size_t i = 0; i < na; i++) a[i] = (char *)String_val(Field(argv, i));
  for (size_t i = 0; i < ne; i++) e[i] = (char *)String_val(Field(env, i));
  a[na] = NULL; e[ne] = NULL;
  posix_spawn_file_actions_t actions;
  posix_spawnattr_t attr;
  posix_spawn_file_actions_init(&actions);
  for (int i = 0; i < 3; i++) posix_spawn_file_actions_adddup2(&actions, Int_val(Field(fds, i)), i);
  /* The _np name is the one older systems have; newer ones also call it
     posix_spawn_file_actions_addchdir. */
#ifdef __clang__
#pragma clang diagnostic push
#pragma clang diagnostic ignored "-Wdeprecated-declarations"
#endif
  if (Is_some(cwd)) posix_spawn_file_actions_addchdir_np(&actions, String_val(Some_val(cwd)));
#ifdef __clang__
#pragma clang diagnostic pop
#endif
  posix_spawnattr_init(&attr);
  sigset_t none, all;
  sigemptyset(&none);
  sigfillset(&all);
  posix_spawnattr_setsigmask(&attr, &none);
  posix_spawnattr_setsigdefault(&attr, &all);
  short flags = POSIX_SPAWN_SETSIGMASK | POSIX_SPAWN_SETSIGDEF;
  if (Bool_val(setsid)) flags |= POSIX_SPAWN_SETSID;
  posix_spawnattr_setflags(&attr, flags);
  pid_t pid;
  /* The caller resolved the command (Ir_environment.spawn). */
  int rc = posix_spawn(&pid, String_val(cmd), &actions, &attr, a, e);
  posix_spawn_file_actions_destroy(&actions);
  posix_spawnattr_destroy(&attr);
  free(a); free(e);
  if (rc != 0) { errno = rc; caml_uerror("posix_spawn", cmd); }
  CAMLreturn(Val_int(pid));
}

value leanox_spawn_bytecode(value *argv, int argn) {
  return leanox_spawn(argv[0], argv[1], argv[2], argv[3], argv[4], argv[5]);
}

/* Wait for a child: its exit code, or 128 plus the signal that ended
   it as shells report it, or -1 if it is still running and the caller
   would not block. */
value leanox_waitpid(value pid, value block) {
  int status, e;
  pid_t r;
  caml_enter_blocking_section();
  do r = waitpid(Int_val(pid), &status, Bool_val(block) ? 0 : WNOHANG); while (r < 0 && errno == EINTR);
  e = errno;
  caml_leave_blocking_section();
  if (r < 0) { errno = e; caml_uerror("waitpid", Nothing); }
  if (r == 0) return Val_int(-1);
  if (WIFSIGNALED(status)) return Val_int(128 + WTERMSIG(status));
  return Val_int(WEXITSTATUS(status));
}

/* TCP keep-alive with the idle time before the first probe, in seconds,
   as libuv's uv_tcp_keepalive sets it. */
value leanox_keepalive(value fd, value enable, value delay) {
  int on = Bool_val(enable), d = Int_val(delay);
  if (setsockopt(Int_val(fd), SOL_SOCKET, SO_KEEPALIVE, &on, sizeof on) < 0)
    caml_uerror("setsockopt", Nothing);
  if (on) {
#ifdef TCP_KEEPALIVE
    if (setsockopt(Int_val(fd), IPPROTO_TCP, TCP_KEEPALIVE, &d, sizeof d) < 0)
#else
    if (setsockopt(Int_val(fd), IPPROTO_TCP, TCP_KEEPIDLE, &d, sizeof d) < 0)
#endif
      caml_uerror("setsockopt", Nothing);
  }
  return Val_unit;
}
