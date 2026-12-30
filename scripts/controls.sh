#!/bin/sh
# Each temporary mutation must fail at the specified proof obligation.
set -eu
work=$1
change() {
  sed "$1" "$work/MixedStatement.lean" > "$work/Changed.lean"
  test "$(diff "$work/MixedStatement.lean" "$work/Changed.lean" | grep -c '^> ')" = 1
  line=$(grep -nF "$2" "$work/Changed.lean" | head -1 | cut -d: -f1)
  test -n "$line"
  if test -n "${LEAN_LOCAL_GUARD:-}"; then (cd "$(dirname "$LEAN_LOCAL_GUARD")" && sh "$LEAN_LOCAL_GUARD"); fi
  if lean -R "$work" "$work/Changed.lean" > "$work/bad" 2>&1; then exit 1; fi
  grep -qiE "Changed.lean:${line}:[0-9]+: error: .*type mismatch" "$work/bad" || { head -15 "$work/bad"; exit 1; }
  grep -iE "Changed.lean:${line}:[0-9]+: error: .*type mismatch" "$work/bad" | sed 's|.*Changed.lean:|Changed.lean:|'
  echo "PASS negative control $3"
}
change '1,/^  rw /s/∃ t, G.IsNClique (k-1) t := by/∃ t, G.IsNClique k t := by/' 'exact (necessity hk hg hh e).1' 'replace k-1 by k'
change '1,/^  rw /s/H.chromaticNumber = k/H.chromaticNumber ≤ k/' 'exact (necessity hk hg hh e).1' 'allow a spare on the target'
change 's/Nat.card V < n := by/Nat.card V + 1 < n := by/' 'exact ⟨hc,hlt⟩' 'exclude the smallest possible increase'
