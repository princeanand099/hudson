#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Fetch Mathlib cache ==="
lake exe cache get || true

echo "=== 2. Build Hudson library and comparator Solution ==="
lake build Hudson Solution

echo "=== 3. Static hygiene check ==="
if grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|unsafeCast|implemented_by|extern|partial def|skipKernelTC)\b' Hudson.lean Hudson/ comparator/Solution.lean \
  --exclude='AuditAxioms.lean' | grep -vE '^[^:]+:[0-9]+:[[:space:]]*(--|/-)'; then
  echo "ERROR: Banned construct detected!"
  exit 1
fi
echo "Hygiene check passed."

echo "=== 4. Axiom audit ==="
lake env lean Hudson/AuditAxioms.lean

echo "=== 5. Comparator verification ==="
lake comparator
