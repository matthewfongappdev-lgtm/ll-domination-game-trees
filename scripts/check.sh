#!/usr/bin/env bash
# Checks that the proofs are complete and use only the standard axioms.
# Run from the repository root after `lake build`.
set -euo pipefail

echo "1. Searching the Lean files for forbidden keywords"
forbidden='\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|opaque)\b'
if grep -nE "$forbidden" Problems/*.lean; then
  echo "FAIL: forbidden keyword found"
  exit 1
fi
echo "   none found"

echo "2. Printing the axioms the main theorems depend on"
out=$(lake env lean Axioms.lean)
echo "$out"
allowed='^(propext|Classical\.choice|Quot\.sound)$'
bad=$(echo "$out" | grep -o "depends on axioms: \[[^]]*\]" \
      | sed -E 's/.*\[(.*)\]/\1/' | tr ',' '\n' | sed 's/ //g' | grep -vE "$allowed" | grep -v '^$' || true)
n=$(echo "$out" | grep -c "depends on axioms" || true)
if [ "$n" -ne 1 ]; then
  echo "FAIL: expected axiom reports for 1 theorem, got $n"
  exit 1
fi
if [ -n "$bad" ]; then
  echo "FAIL: unexpected axioms: $bad"
  exit 1
fi
echo "   only propext, Classical.choice and Quot.sound"

echo "3. Re-checking the compiled proofs with leanchecker"
checker="$(dirname "$(elan which lean)")/leanchecker"
for m in Problems.P032; do
  lake env "$checker" "$m"
  echo "   $m: ok"
done

echo "ALL CHECKS PASSED"
