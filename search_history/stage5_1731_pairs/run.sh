#!/bin/bash
# Stage 5: silica with 1731 pairs of coefficients (components up to 1.6 x 2 k_n), plane waves up to 2.0 k_n
# Original command (paths made relative, minutes as given on the cluster):
#   export GM=1.6 && CQ=2.0 NA=2000 D0=.03 bash fine.sh (stage 4)/H1444.jsonl K1444a bcc 208 2.085136 22
# (the original line went on with a second run, K1444, at the cut-off 2.6 k_n; the published crystal does not descend from it)
# MINUTES=x sets another time limit, DEV=cpu runs without a GPU (start test only).
# Results go to out/; the records of the original run are in records/ and stay untouched.
cd "$(dirname "$0")"; mkdir -p out
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-16} OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-16}
export TORCH_ALLOW_TF32_CUBLAS_OVERRIDE=0      # as in the original job: no 32-bit shortcut in GPU matrix products
export GM=1.6 CQ=2.0 NA=2000 D0=.03 MEM=${MEM:-1.6e10}
bash fine.sh start/H1444.jsonl K1444a bcc 208 2.085136 ${MINUTES:-22}
