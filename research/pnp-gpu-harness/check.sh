#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
lean_bin=${LEAN:-lean}
cp "$here/../pnp-resolution-replay/SatBoundary.lean" "$here/GpuHarness.lean" "$scratch/"
export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
"$lean_bin" --trust=0 --root="$scratch" -o "$scratch/SatBoundary.olean" "$scratch/SatBoundary.lean" > "$scratch/boundary.log"
"$lean_bin" --trust=0 --root="$scratch" "$scratch/GpuHarness.lean" > "$scratch/harness.log" || { cat "$scratch/harness.log"; exit 1; }
cat "$scratch/harness.log"
! grep -Eq 'sorryAx|declaration uses .sorry.' "$scratch/boundary.log" "$scratch/harness.log"
