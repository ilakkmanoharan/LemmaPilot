#!/bin/sh
set -eu
lean=${1:-lean}
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$here"
build=$(mktemp -d "${TMPDIR:-/tmp}/pnp-replay.XXXXXX")
trap 'rm -rf "$build"' EXIT
modules="
SatResolutionCache
SatResolutionDag
SatResolutionSlice
SatResolutionParameters
SatResolutionPigeonhole
SatResolutionCritical
SatResolutionRestriction
SatResolutionStrong
SatResolutionRup
SatResolutionRupAdditions
SatResolutionDrat
SatResolutionCook
SatNeuralCache
SatRenamingCache
SatAdaptiveCache
SatCacheFrontier
SatTseitinCache
SatLogWidth
SatTseitinGirth
SatTseitinExpansion
SatTseitinFibers
SatTseitinAlignment
SatTseitinRobustAlignment
SatTseitinBoundarySupports
SatBoundary
SatNeuralReduction
SatDecompositionChecker
SatIndexedJoin
SatCheckerCost
SatEncodedCost
SatBitMachine
"
for module in $modules
do
    LEAN_PATH="$build" "$lean" --trust=0 -o "$build/$module.olean" "$here/$module.lean"
done

{
    for module in $modules
    do
        printf 'import %s\n' "$module"
    done
    cat "$here/audit.lean"
} > "$build/AuditAll.lean"
LEAN_PATH="$build" "$lean" --trust=0 "$build/AuditAll.lean"
