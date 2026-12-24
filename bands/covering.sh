#!/bin/bash
# Covering of the zone on the processor cores: bash covering.sh FILE LINE|fX CUT NAME [PROCESSES] [THREADS] ; W0^2 comes from NS random points on the graphics card GPU (default 0)
F=$1;L=$2;C=$3;N=$4;P=${5:-64};T=${6:-4};mkdir -p out log
[ -s out/$N.w0 ] || SAMPLE=1 NS=${NS:-3000} CUDA_VISIBLE_DEVICES=${GPU:-0} python3 ${CERT:-covering.py} $F $L out/$N.w0 $C > log/${N}_w0.log 2>&1
E=$(cat out/$N.w0) || exit 1;echo "$(date +%T) $N cut $C w0^2 $E, $P processes with $T threads"
export DEV=cpu TH=$T NC=0 M0=${M0:-32} NMAX=${NMAX:-16}
for i in $(seq 0 $((P-1)));do CUDA_VISIBLE_DEVICES= PART=$i/$P python3 ${CERT:-covering.py} $F $L out/${N}_$i.json $C $E 9 > log/${N}_$i.log 2>&1 & done;wait
echo "$(date +%T) $(python3 covering_sum.py out/$N $P)"
