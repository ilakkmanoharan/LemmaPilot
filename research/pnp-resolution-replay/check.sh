#!/bin/sh
set -eu
lean=${1:-lean}
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
build=$(mktemp -d "${TMPDIR:-/tmp}/pnp-replay.XXXXXX")
trap 'rm -rf "$build"' EXIT
for module in SatResolutionCache SatResolutionDag SatResolutionSlice SatResolutionParameters SatResolutionPigeonhole SatResolutionCritical SatResolutionRestriction SatResolutionStrong SatResolutionRup SatResolutionRupAdditions SatResolutionDrat SatResolutionCook SatNeuralCache SatRenamingCache SatAdaptiveCache SatCacheFrontier SatTseitinCache SatLogWidth SatDecompositionChecker SatIndexedJoin SatCheckerCost SatEncodedCost SatBitMachine SatMemoryTrace SatConcreteRAM SatFlatArena SatUnifiedRAM SatInterpretedFrontend
do
    LEAN_PATH="$build" "$lean" --trust=0 -o "$build/$module.olean" "$here/$module.lean"
done
