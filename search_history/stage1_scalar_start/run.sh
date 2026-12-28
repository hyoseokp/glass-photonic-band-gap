#!/bin/bash
# Stage 1: 60 random starts (seed 0), optimized for the scalar wave, the best 6 go on with Maxwell's equations
# Original command (paths made relative, minutes as given on the cluster):
#   SG=R NA=400 NS=60 KEEP=6 FS=.08 python3 seq.py out/R208_0.jsonl 168 bcc 208 P1 0 sc-rand 3.0
# MINUTES=x sets another time limit, DEV=cpu runs without a GPU (start test only).
# Results go to out/; the records of the original run are in records/ and stay untouched.
cd "$(dirname "$0")"; mkdir -p out
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-16} OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-16}
export SG=R NA=400 NS=${NS:-60} KEEP=6 FS=.08
python3 seq.py out/R208_0.jsonl ${MINUTES:-168} bcc 208 P1 0 sc-rand 3.0
