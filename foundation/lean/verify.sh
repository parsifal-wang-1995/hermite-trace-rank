#!/usr/bin/env bash
# Compile the line lemmas without modifying the historical proof library.
set -euo pipefail
if (( $# > 1 )) || [[ $# -eq 1 && "$1" != --full ]]; then
    echo "Usage: bash verify.sh [--full]" >&2
    exit 2
fi
here="$(cd "$(dirname "$0")" && pwd)"
project="$(cd "$here/../../invariants/lean" && pwd)"
cd "$project"
unset LEAN_PATH
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.olean || ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/RingTheory/Valuation/ValuationSubring.olean ]]; then
    lake build Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.LinearAlgebra.Dimension.Constructions \
        Mathlib.Tactic.Linarith Mathlib.Basic.Real.Basic Mathlib.Algebra.Order.BigOperators.Group.Finset \
        Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic Mathlib.RingTheory.Valuation.ValuationSubring
fi
toolchain="$(lake env lean --print-prefix)"
deps="$(lake env printenv LEAN_PATH)"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
mkdir "$work/ATG"
cp "$here/ATG/"*.lean "$work/ATG/"
cp "$here/ATG.lean" "$here/Verify.lean" "$work/"
cd "$work"
export PATH="$toolchain/bin:$PATH" LEAN_PATH="$work:$deps"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
sources=(Levels Flags Weighted Interchange TensorHall LatticeSize Composition Interval Profiles PathBound Residues Diagonal DiagonalBound)
for name in "${sources[@]}"; do
    lean -DautoImplicit=false -DwarningAsError=true -o "ATG/$name.olean" "ATG/$name.lean"
done
lean -DautoImplicit=false -DwarningAsError=true -o ATG.olean ATG.lean
report="$(lean -DautoImplicit=false -DwarningAsError=true Verify.lean)"
printf '%s\n' "$report"
mapfile -t targets < <(awk '$1 == "#print" && $2 == "axioms" {print $3}' Verify.lean)
(( ${#targets[@]} ))
for name in "${targets[@]}"; do
    grep -Fqx -e "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" \
        -e "'$name' depends on axioms: [propext, Quot.sound]" \
        -e "'$name' depends on axioms: [propext]" \
        -e "'$name' does not depend on any axioms" <<< "$report"
done
if [[ $# -eq 1 ]]; then
    export LEAN_NUM_THREADS=1
    leanchecker --verbose ATG
    leanchecker-paranoid --verbose ATG
    leanexport ATG -- "${targets[@]}" | nanoda_bin "$project/nanoda.json"
fi
