#!/usr/bin/env bash
# Recheck the dependency closure of the four main results with two kernels.
# Export once, then replay sequentially to limit peak memory.
set -euo pipefail
export LEAN_NUM_THREADS=2
ulimit -s 262144
export RUST_MIN_STACK=268435456
proof=$(mktemp)
trap 'rm -f "$proof"' EXIT
lake env leanexport WindowBound -- Descent.window Descent.window_lower Descent.walk Descent.word_lower Descent.actual_core Descent.group_bound \
  | gzip -1 > "$proof"
gzip -dc "$proof" | lake env nanoda_bin nanoda.json
gzip -dc "$proof" | lake env leanchecker --from-export /dev/stdin
