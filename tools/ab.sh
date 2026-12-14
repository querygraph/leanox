#!/bin/zsh
# tools/ab.sh LIB N A B : compare two leanox executables (say a build of
# main and a build of a branch) on LIB.olean, one checking domain,
# interleaved N runs each. Prints minimum and median cycles and the median
# instruction count. Background load only adds cycles, so on a busy
# machine the minima are the figures to compare.
L="$(cd "$(dirname $0)/.." && lean --print-libdir)"; lib=$1; n=$2; a=$3; b=$4
for i in $(seq $n); do for e in A B; do
  exe=$a; [[ $e == B ]] && exe=$b
  LEANOX_LOAD_JOBS=1 /usr/bin/time -l $exe check -j 1 "$L/$lib.olean" 2>&1 | awk -v e=$e '/instructions retired/{i=$1} /cycles elapsed/{c=$1} / errors/{err=$3} END{print e, c, i, err}'
done; done | /usr/bin/python3 -c '
import sys,statistics as st
d={}
for l in sys.stdin:
  e,c,i,err=l.split(); d.setdefault(e,[]).append((int(c),int(i),err))
for e in sorted(d):
  cs=[x[0] for x in d[e]]; ins=[x[1] for x in d[e]]
  print(e,"cycles min %.2fG median %.2fG  instr %.2fG  errors %s"%(min(cs)/1e9,st.median(cs)/1e9,st.median(ins)/1e9,set(x[2] for x in d[e])))
'
