#!/bin/sh
# Request the pinned cache for the mathlib imports used in this project.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
sed -n 's/^public import \(Mathlib\..*\)$/\1/p' Lean/*.lean | sort -u | xargs lake exe cache get
