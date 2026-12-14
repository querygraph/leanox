#!/bin/zsh
# tools/ab.sh LIB N : interleave LEANOX_EVAL=1 and 2 on one domain, N runs each; print min and median cycles and instructions
L="$(cd /Users/alexy/src/leanox && lean --print-libdir)"; lib=$1; n=$2; exe=/Users/alexy/src/leanox/_build/default/bin/main.exe
for i in $(seq $n); do for e in 1 2; do
  LEANOX_EVAL=$e LEANOX_LOAD_JOBS=1 /usr/bin/time -l $exe check -j 1 "$L/$lib.olean" 2>&1 | awk -v e=$e '/instructions retired/{i=$1} /cycles elapsed/{c=$1} / errors/{err=$3} END{print e, c, i, err}'
done; done | /usr/bin/python3 -c '
import sys,statistics as st
d={}
for l in sys.stdin:
  e,c,i,err=l.split(); d.setdefault(e,[]).append((int(c),int(i),err))
for e in sorted(d):
  cs=[x[0] for x in d[e]]; ins=[x[1] for x in d[e]]
  print("eval",e,"cycles min %.2fG median %.2fG  instr %.2fG  errors %s"%(min(cs)/1e9,st.median(cs)/1e9,st.median(ins)/1e9,set(x[2] for x in d[e])))
'
