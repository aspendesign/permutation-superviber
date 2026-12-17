#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env leanchecker --verbose FlankCoordinates FlankCount FlankGeometry FlankLedger \
  FlankBound FlankCompare FlankExamples FlankResult AlmanacSolution
