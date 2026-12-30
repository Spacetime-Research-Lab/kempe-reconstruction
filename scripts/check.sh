#!/bin/sh
# From a checkout with the pinned mathlib cache. Each invocation starts
# with an empty directory for all project compilation outputs.
set -eu
export LEAN_NUM_THREADS=1
unset LEAN_PATH
cd "$(dirname "$0")/.."
case "${1:-}" in
  '') replay=no ;;
  --replay) replay=yes ;;
  *) echo 'Usage: sh scripts/check.sh [--replay]' >&2; exit 2 ;;
esac
guard() {
  if test -n "${LEAN_LOCAL_GUARD:-}"; then sh "$LEAN_LOCAL_GUARD"; fi
}
guard
shasum -a 256 -c SHA256SUMS
lean --version
lean --version | grep -F 'version 4.37.1,' >/dev/null
dep=$(lake env printenv LEAN_PATH)
mathlib=.lake/packages/mathlib
test "$(git -C "$mathlib" rev-parse HEAD)" = 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf
git -C "$mathlib" diff --quiet HEAD -- Mathlib lean-toolchain lake-manifest.json
cmp lean-toolchain "$mathlib/lean-toolchain"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cp Lean/*.lean "$work/"
test "$(find "$work" -name '*.lean' | wc -l | tr -d ' ')" = 74
test "$(sort -u scripts/modules.txt | wc -l | tr -d ' ')" = 74
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|sorryAx)([^[:alnum:]_]|$)' "$work"/*.lean; then exit 1; fi
export LEAN_PATH="$work:$dep"
count=0
for mod in $(cat scripts/modules.txt); do
  guard
  lean -DwarningAsError=true -R "$work" -o "$work/$mod.olean" "$work/$mod.lean" > "$work/$mod.log" 2>&1 || { cat "$work/$mod.log"; exit 1; }
  cat "$work/$mod.log"
  grep '^#print axioms ' "$work/$mod.lean" | cut -d' ' -f3 > "$work/names"
  test -s "$work/names"
  while read -r name; do
    if test "$mod" = KempePilot; then name="KempePilot.$name"; fi
    expected="'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    case "$name" in
      KempeMixed.clique_inj) expected="'$name' does not depend on any axioms";;
      KempePrime.mixed|KempeMixed.project_block) expected="'$name' depends on axioms: [propext, Quot.sound]";;
    esac
    grep -Fx "$expected" "$work/$mod.log" >/dev/null
    count=$((count+1))
  done < "$work/names"
done
test "$count" = 185
for target in theorem_1_1 reconstruction certificate theorem_7_1 theorem_7_1_orders theorem_7_1_bound theorem_7_1_numeric one_spare_unique certificate_7_1; do
  grep -hFx "'Hexagon.$target' depends on axioms: [propext, Classical.choice, Quot.sound]" "$work"/*.log >/dev/null
done
echo 'PASS clean build of 74 modules and 185 named axiom checks'
if test "$replay" = yes; then
  for mod in $(cat scripts/modules.txt); do
    guard
    leanchecker -v "$mod"
  done
  echo 'PASS kernel replay of 74 modules'
fi
sh scripts/controls.sh "$work"
