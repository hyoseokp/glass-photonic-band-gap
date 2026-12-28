#!/bin/bash
# Crystal of index 1.40, last run: 1731 pairs, from the crystal of index 1.4142 with 1731 pairs. Programs: ../../stage5_1731_pairs
# Original command (paths made relative, minutes as given on the cluster):
#   export GM=1.6 && CQ=2.6 NA=1500 D0=.02 bash fine.sh out/H1414_0_g1.6.jsonl K1400b bcc 208 1.96 21
# MINUTES=x sets another time limit, DEV=cpu runs without a GPU (start test only).
# Results go to out/; the records of the original run are in records/ and stay untouched.
cd "$(dirname "$0")"; mkdir -p out
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-16} OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-16}
S=$PWD
export TORCH_ALLOW_TF32_CUBLAS_OVERRIDE=0      # as in the original job: no 32-bit shortcut in GPU matrix products
export GM=1.6 MEM=${MEM:-1.6e10} CQ=2.6 NA=1500 D0=.02
cd ../../stage5_1731_pairs; mkdir -p out
bash fine.sh "$S/start/H1414_0_g1.6.jsonl" K1400b bcc 208 1.96 ${MINUTES:-21}
