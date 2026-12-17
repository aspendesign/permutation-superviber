#!/usr/bin/env bash
set -euo pipefail
# The dependency closure of the all-sizes theorem requires a large recursion stack.
ulimit -s 262144
export RUST_MIN_STACK=268435456
lake env leanexport AlmanacSolution -- \
  AlmanacSubmission.strengthened_lower AlmanacSubmission.quantitative AlmanacSubmission.uniform_gain \
  Flank.all_words Flank.versus65 Flank.strict65 Flank.word_lower \
  Flank.scaled_improvement Flank.improvement \
  Flank.minimum19 Flank.minimum22 Flank.minimum25 Flank.minimum28 \
  Flank.previous19 Flank.previous22 Flank.previous25 Flank.previous28 \
  | lake env leanchecker --from-export /dev/stdin
