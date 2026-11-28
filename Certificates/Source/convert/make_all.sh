#!/bin/bash
# Regenerates the Lean modules of the certificates from the data of this folder.
#   PYTHON=/path/to/python LEAN4CAP=/path/to/Lean4CAP bash Certificates/Source/convert/make_all.sh
# The interpreter needs numpy and python-flint; LEAN4CAP is a checkout of https://github.com/lukasliehr/Lean4CAP
# (the package `certgen`). The six cells run one after the other; cell I takes the longest.
set -e
cd "$(dirname "$0")"
PY=${PYTHON:-python3}
OUT=../../Cells
mkdir -p out
$PY sepcert.py ../certificates/LP_N6.json out/sepcert.json
$PY graphcert.py out/graphcert.json
$PY graphlean.py out/graphcert.json ../../Graph/G6.lean
$PY n6cert.py I   N6_I_pen1_50   $OUT --ceps 1/100000000 > out/I.json
$PY n6cert.py II0 N6_II_0        $OUT --ceps 1/1000000   > out/II0.json
$PY n6cert.py II1 N6_II_1        $OUT --ceps 1/1000000   > out/II1.json
$PY n6cert.py II2 N6_II_2        $OUT --ceps 1/1000000   > out/II2.json
$PY n6cert.py II3 N6_II_3        $OUT --ceps 1/1000000   > out/II3.json
$PY n6cert.py III N6_III_pen1_20 $OUT --ceps 1/1000000   > out/III.json
