#!/bin/bash
# Stage 4: silica, index 1.444 (permittivity 2.0851), 479 pairs of coefficients, plane waves up to 2.6 k_n
# Original command (paths made relative, minutes as given on the cluster):
#   export FF=1 NB=5 NK=12,16 SEP=.012 MEM=1.6e10 SG=R UP=9999
#   FIX=1 RTOL=9 AIM=.001 CQ=2.6 NA=1500 PW=.7,1.3 D0=.02 python3 ex.py out/H1444.jsonl 148 bcc 208 P1 0 "file:des/h1.jsonl:-1" 2.0851
# (the original line went on with verify2.py, the check of the whole zone and of the grids; that program is ../../bands/verify2.py)
# MINUTES=x sets another time limit, DEV=cpu runs without a GPU (start test only).
# Results go to out/; the records of the original run are in records/ and stay untouched.
cd "$(dirname "$0")"; mkdir -p out
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-16} OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-16}
export TORCH_ALLOW_TF32_CUBLAS_OVERRIDE=0      # as in the original job: no 32-bit shortcut in GPU matrix products
export FF=1 NB=5 NK=12,16 SEP=.012 MEM=${MEM:-1.6e10} SG=R UP=9999 FIX=1 RTOL=9 AIM=.001 CQ=2.6 NA=1500 PW=.7,1.3 D0=.02
python3 ex.py out/H1444.jsonl ${MINUTES:-148} bcc 208 P1 0 "file:start/h1.jsonl:-1" 2.0851
