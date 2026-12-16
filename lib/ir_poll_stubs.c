/* select(2) rejects a high descriptor even when only one is watched.
   poll(2) sizes its input by the number of watches instead. */
#include <errno.h>
#include <caml/alloc.h>
#include <poll.h>
#include <stdint.h>
#include <stdlib.h>
#include <caml/fail.h>
#include <caml/memory.h>
#include <caml/signals.h>
#include <caml/unixsupport.h>

static size_t append(struct pollfd *fds, size_t i, value list, short events) {
  for (; list != Val_emptylist; list = Field(list, 1)) {
    fds[i].fd = Int_val(Field(list, 0));
    fds[i++].events = events;
  }
  return i;
}

static size_t length(value list) {
  size_t n = 0;
  for (; list != Val_emptylist; list = Field(list, 1)) n++;
  return n;
}

CAMLprim value leanox_poll(value reads, value writes, value timeout) {
  CAMLparam0();
  CAMLlocal3(rd, wr, result);
  size_t n = length(reads) + length(writes);
  if ((nfds_t)n != n || n > SIZE_MAX / sizeof(struct pollfd))
    caml_unix_error(EINVAL, "poll", Nothing);
  struct pollfd *fds = malloc(n * sizeof(*fds));
  if (!fds && n) caml_raise_out_of_memory();
  size_t count = append(fds, 0, reads, POLLIN);
  append(fds, count, writes, POLLOUT);
  int ms = Int_val(timeout);
  caml_enter_blocking_section();
  int rc = poll(fds, (nfds_t)n, ms);
  int error = errno;
  caml_leave_blocking_section();
  /* HUP and ERR also wake the operation. The read or write reports
     EOF or the actual socket error to the caller. */
  if (rc < 0) {
    free(fds);
    caml_unix_error(error, "poll", Nothing);
  }
  rd = wr = Val_emptylist;
  for (size_t i = 0; i < n; i++) {
    if (!fds[i].revents) continue;
    value cell = caml_alloc_small(2, Tag_cons);
    Field(cell, 0) = Val_int(fds[i].fd);
    Field(cell, 1) = i < count ? rd : wr;
    if (i < count) rd = cell; else wr = cell;
  }
  free(fds);
  result = caml_alloc_small(3, 0);
  Field(result, 0) = rd;
  Field(result, 1) = wr;
  Field(result, 2) = Val_emptylist;
  CAMLreturn(result);
}
