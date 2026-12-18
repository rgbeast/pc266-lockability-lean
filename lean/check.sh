#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  "") exec lake env bash check.sh --local ;;
  --local) ;;
  *) echo "Usage: bash check.sh [--local]" >&2; exit 2 ;;
esac
build=$(mktemp -d)
trap 'rm -f "$build/Lockability.olean" "$build/Instrument.olean" "$build/Preparation.olean" "$build/Limits.olean" "$build/Optimality.olean" "$build/Stopping.olean" "$build/Closure.olean" "$build/Sharpness.olean" "$build/verification"; rmdir "$build"' EXIT
lean --version
export LEAN_PATH="$build:${LEAN_PATH:-}"
lean -j1 -o "$build/Lockability.olean" Lockability.lean | tee "$build/verification"
lean -j1 -o "$build/Instrument.olean" Instrument.lean | tee -a "$build/verification"
lean -j1 -o "$build/Limits.olean" Limits.lean | tee -a "$build/verification"
lean -j1 -o "$build/Preparation.olean" Preparation.lean | tee -a "$build/verification"
lean -j1 -o "$build/Optimality.olean" Optimality.lean | tee -a "$build/verification"
lean -j1 -o "$build/Stopping.olean" Stopping.lean | tee -a "$build/verification"
lean -j1 -o "$build/Closure.olean" Closure.lean | tee -a "$build/verification"
lean -j1 -o "$build/Sharpness.olean" Sharpness.lean | tee -a "$build/verification"
lean -j1 Prefixes.lean | tee -a "$build/verification"
lean -j1 Branching.lean | tee -a "$build/verification"
bash audit-log.sh "$build/verification"
