#!/bin/bash
# Crystal of index 1.52, last run: 2160 pairs, from the crystal with 1121 pairs. Programs: ../../stage6_3349_pairs
# Original command (paths made relative, minutes as given on the cluster):
#   export GM=2.0 MEM=1.6e10 && CQ=2.6 NA=1500 D0=.02 bash fine.sh K152.jsonl P152 bcc 136 2.3104 35
# MINUTES=x sets another time limit, DEV=cpu runs without a GPU (start test only).
# Results go to out/; the records of the original run are in records/ and stay untouched.
cd "$(dirname "$0")"; mkdir -p out
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-16} OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-16}
S=$PWD
export TORCH_ALLOW_TF32_CUBLAS_OVERRIDE=0      # as in the original job: no 32-bit shortcut in GPU matrix products
export GM=2.0 MEM=${MEM:-1.6e10} CQ=2.6 NA=1500 D0=.02
cd ../../stage6_3349_pairs; mkdir -p out
bash fine.sh "$S/start/K152.jsonl" P152 bcc 136 2.3104 ${MINUTES:-35}
