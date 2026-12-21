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
if ! report=$(lake env lean Check.lean); then
  printf '%s\n' "$report" >&2
  exit 1
fi
# The pretty printer may wrap long lists of axioms after commas.
report=$(awk '/,$/ { printf "%s", $0; next } { print }' <<< "$report")
printf '%s\n' "$report"
for result in "${results[@]}"; do
  # Some algebraic lemmas need only a subset of the standard axioms.
  if ! grep -Fqx \
    -e "'$result' depends on axioms: [propext, Classical.choice, Quot.sound]" \
    -e "'$result' depends on axioms: [propext, Classical.choice]" \
    -e "'$result' depends on axioms: [propext, Quot.sound]" \
    -e "'$result' depends on axioms: [Classical.choice, Quot.sound]" \
    -e "'$result' depends on axioms: [propext]" \
    -e "'$result' depends on axioms: [Classical.choice]" \
    -e "'$result' depends on axioms: [Quot.sound]" \
    -e "'$result' does not depend on any axioms" <<< "$report"; then
    echo "Unexpected or missing axiom report for $result" >&2
    exit 1
  fi
done
echo "Verified axiom lists for ${#results[@]} declarations."

if (( $# == 1 )); then
  # Each proof replay loads its imports. Bound simultaneous kernel
  # work independently of the parallelism used for Lake builds.
  export LEAN_NUM_THREADS="${REPLAY_THREADS:-1}"
  lake env leanchecker --verbose DegreeInvariants
  lake env leanchecker-paranoid --verbose DegreeInvariants
  lake env leanexport DegreeInvariants -- "${results[@]}" | lake env nanoda_bin nanoda.json
fi
