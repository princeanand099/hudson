#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Building Hudson and Solution ==="
lake build Hudson Solution

echo "=== 2. Running Axiom Audit ==="
lake env lean Hudson/AuditAxioms.lean

echo "=== 3. Checking Hygiene ==="
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|unsafeCast|implemented_by|extern|partial)\b' Hudson.lean Hudson/ comparator/Solution.lean; then
  echo "HYGIENE_CHECK_FAILED"
  exit 1
fi
echo "HYGIENE_CHECK_PASSED"

echo "=== 4. Running Comparator ==="
lake comparator
