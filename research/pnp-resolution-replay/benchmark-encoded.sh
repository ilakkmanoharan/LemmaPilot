#!/bin/sh
set -eu
lean=${1:-lean}
leanc=${2:-leanc}
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d "${TMPDIR:-/tmp}/encoded-sat.XXXXXX")
trap 'rm -rf "$build"' EXIT
cd "$here"
export LEAN_PATH="$build"
for module in SatLogWidth SatDecompositionChecker SatIndexedJoin SatCheckerCost SatEncodedCost BenchmarkEncoded
do
    "$lean" --trust=0 -o "$build/$module.olean" -c "$build/$module.c" "$module.lean" >&2
done
"$leanc" -O2 -o "$build/benchmark" \
    "$build/SatLogWidth.c" "$build/SatDecompositionChecker.c" \
    "$build/SatIndexedJoin.c" "$build/SatCheckerCost.c" \
    "$build/SatEncodedCost.c" "$build/BenchmarkEncoded.c"
"$build/benchmark"
