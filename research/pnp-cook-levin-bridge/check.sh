#!/usr/bin/env bash
set -euo pipefail

if [ "$#" -ne 3 ]; then
  echo "Usage: $0 <pinned Formal Conjectures checkout> <Tan checkout> <pinned PSubsetNP.lean>" >&2
  exit 2
fi

here=$(cd "$(dirname "$0")" && pwd)
formal=$(cd "$1" && pwd)
tan=$(cd "$2" && pwd)
subset=$3

test "$(git -C "$formal" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$tan" rev-parse HEAD)" = 879c4835640119ad009abeb62ebd7a96f87eb9e8

test "$(shasum -a 256 < "$subset" | cut -d ' ' -f 1)" = \
  62bf9ee19400230c43c2496157a906bf36a745c7baf4491755c5d211d4f5e654

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
modules="CookLevin Prog D3Fam D3OneHot D3Shift Sit D3Acc D3Init Emb Asm Pre Pkg"
for module in Comp $modules; do
  git -C "$tan" show "HEAD:$module.lean" > "$scratch/$module.lean"
done
model=Problems/PVersusNP/Millennium
mkdir -p "$scratch/$(dirname "$model")"
test "$(git -C "$tan/LeanMillenniumPrizeProblems" rev-parse HEAD)" = 603053dc267cf3efe422f438eb78098c0ececd6f
git -C "$tan/LeanMillenniumPrizeProblems" show "HEAD:$model.lean" | sed -n '1,334p' > "$scratch/$model.lean"
patch -s -d "$scratch" -p1 < "$here/tableau.patch"
patch -s -d "$scratch" -p1 < "$here/composition.patch"
cp "$subset" "$scratch/PSubsetUpstream.lean"
cp "$here/ExactBridge.lean" "$here/TableauInterop.lean" "$here/VerifierAdapter.lean" \
  "$here/UnaryCompare.lean" "$here/UnaryHorner.lean" "$here/WitnessGate.lean" \
  "$here/TaggedWitnessGate.lean" "$here/GateCommand.lean" "$here/CommandVerifier.lean" "$scratch/"

cd "$formal"
lake build +FormalConjecturesForMathlib.Computability.Complexity +Mathlib.Tactic.Ring \
  +Mathlib.Computability.Primrec.List +Mathlib.Data.List.Sigma \
  +Mathlib.Data.List.Infix +Mathlib.Algebra.Polynomial.Inductions
lake env bash -c '
  set -euo pipefail
  scratch=$1
  export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
  for module in Comp PSubsetUpstream ExactBridge "$2" $3 TableauInterop VerifierAdapter UnaryCompare UnaryHorner WitnessGate TaggedWitnessGate GateCommand CommandVerifier; do
    lean --trust=0 --root="$scratch" -DautoImplicit=false -DmaxHeartbeats=1800000 \
      -o "$scratch/$module.olean" "$scratch/$module.lean" 2>&1 | tee "$scratch/$module.log"
    if grep -Eq "sorryAx|declaration uses .sorry." "$scratch/$module.log"; then
      exit 1
    fi
  done
' bash "$scratch" "$model" "$modules"
