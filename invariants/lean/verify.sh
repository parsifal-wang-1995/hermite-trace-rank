#!/usr/bin/env bash
# Run from any directory. Use --full to replay the kernel and export to Nanoda.
set -euo pipefail
cd "$(dirname "$0")"

if (( $# > 1 )) || [[ $# -eq 1 && "$1" != --full ]]; then
  echo "Usage: bash verify.sh [--full]" >&2
  exit 2
fi

lake build
results=()
while read -r command kind result rest; do
  if [[ "$command" == '#print' && "$kind" == axioms && -z "$rest" ]]; then
    results+=("$result")
  fi
done < Check.lean
(( ${#results[@]} > 0 ))
report=$(lake env lean Check.lean)
printf '%s\n' "$report"
for result in "${results[@]}"; do
  if ! grep -Fqx "'$result' depends on axioms: [propext, Classical.choice, Quot.sound]" <<< "$report"; then
    echo "Unexpected or missing axiom report for $result" >&2
    exit 1
  fi
done
echo "Verified axiom lists for ${#results[@]} declarations."

if (( $# == 1 )); then
  lake env leanchecker --verbose DegreeInvariants
  lake env leanchecker-paranoid --verbose DegreeInvariants
  lake env leanexport DegreeInvariants -- "${results[@]}" | lake env nanoda_bin nanoda.json
fi
