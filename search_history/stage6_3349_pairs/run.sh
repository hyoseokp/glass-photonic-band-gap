#!/bin/bash
# Stage 6: silica with 3349 pairs of coefficients (components up to 2.0 x 2 k_n), plane waves up to 2.6 k_n: the published crystal
# Original command (paths made relative, minutes as given on the cluster):
#   export GM=2.0 MEM=1.6e10 && CQ=2.6 NA=1500 D0=.02 bash fine.sh (stage 5)/K1444a.jsonl P1444 bcc 208 2.085136 70
# (the original line went on with verify2.py; that program is ../../bands/verify2.py)
# MINUTES=x sets another time limit, DEV=cpu runs without a GPU (start test only).
# Results go to out/; the records of the original run are in records/ and stay untouched.
cd "$(dirname "$0")"; mkdir -p out
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-16} OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-16}
export TORCH_ALLOW_TF32_CUBLAS_OVERRIDE=0      # as in the original job: no 32-bit shortcut in GPU matrix products
export GM=2.0 MEM=${MEM:-1.6e10} CQ=2.6 NA=1500 D0=.02
bash fine.sh start/K1444a.jsonl P1444 bcc 208 2.085136 ${MINUTES:-70}
