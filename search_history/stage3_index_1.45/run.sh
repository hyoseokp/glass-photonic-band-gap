#!/bin/bash
# Stage 3: largest gap at the fixed index 1.45 (permittivity 2.1025), two runs one after the other
# Original command (paths made relative, minutes as given on the cluster):
#   export FF=1 AIM=.003 NB=5 NK=12,16 SEP=.012 MEM=1.6e10 SG=R FIX=1
#   NA=2400 PW=.7,1.3   python3 ex.py out/F208_145a.jsonl 45  bcc 208 P1 0 "file:(light16b)/F208_145.jsonl,(light14)/R208_0.jsonl,(light19)/R208_2.jsonl" 2.1025
#   NA=2400 PW=.62,1.42 python3 ex.py out/F208_145f.jsonl 125 bcc 208 P1 0 "file:out/F208_145a.jsonl" 2.1025
# bash run.sh = both, bash run.sh a = first run only, bash run.sh f = second run from the stored end of the first
# MINUTES=x sets another time limit, DEV=cpu runs without a GPU (start test only).
# Results go to out/; the records of the original run are in records/ and stay untouched.
cd "$(dirname "$0")"; mkdir -p out
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-16} OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-16}
export FF=1 AIM=.003 NB=5 NK=12,16 SEP=.012 MEM=${MEM:-1.6e10} SG=R FIX=1
[ "$1" = f ] || NA=2400 PW=.7,1.3 python3 ex.py out/F208_145a.jsonl ${MINUTES:-45} bcc 208 P1 0 "file:start/light16b_F208_145.jsonl,start/light14_R208_0.jsonl,start/light19_R208_2.jsonl" 2.1025
[ "$1" = a ] && exit
S=out/F208_145a.jsonl; [ "$1" = f ] && S=start/F208_145a.jsonl
NA=2400 PW=.62,1.42 python3 ex.py out/F208_145f.jsonl ${MINUTES:-125} bcc 208 P1 0 "file:$S" 2.1025
