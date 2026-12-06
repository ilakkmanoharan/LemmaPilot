#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
lean_bin=${LEAN:-lean}
export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
for module in SatResolutionCache SatResolutionDag SatResolutionSlice SatResolutionParameters SatResolutionPigeonhole SatResolutionCritical SatResolutionRestriction SatNeuralCache SatRenamingCache SatAdaptiveCache SatCacheFrontier SatTseitinCache SatTseitinGirth SatTseitinExpansion SatTseitinFibers
do
  "$lean_bin" --trust=0 --root="$here/../pnp-resolution-replay" -o "$scratch/$module.olean" "$here/../pnp-resolution-replay/$module.lean" >> "$scratch/audit" || { tail -25 "$scratch/audit"; exit 1; }
done
"$lean_bin" --trust=0 --root="$here" -DautoImplicit=false "$here/CacheWork.lean" >> "$scratch/audit" || { tail -35 "$scratch/audit"; exit 1; }
"$lean_bin" --trust=0 --root="$here" -o "$scratch/ScanCache.olean" -DautoImplicit=false "$here/ScanCache.lean" >> "$scratch/audit" || { tail -45 "$scratch/audit"; exit 1; }
"$lean_bin" --trust=0 --root="$here" -o "$scratch/ScanRename.olean" -DautoImplicit=false "$here/ScanRename.lean" >> "$scratch/audit" || { tail -45 "$scratch/audit"; exit 1; }
"$lean_bin" --trust=0 --root="$here" -o "$scratch/AsymmetricScan.olean" -DautoImplicit=false "$here/AsymmetricScan.lean" >> "$scratch/audit" || { tail -45 "$scratch/audit"; exit 1; }
"$lean_bin" --trust=0 --root="$here" -DautoImplicit=false "$here/RenamedCache.lean" >> "$scratch/audit" || { tail -180 "$scratch/audit"; exit 1; }
"$lean_bin" --trust=0 --root="$here" -DautoImplicit=false "$here/CoreReplacement.lean" >> "$scratch/audit" || { tail -100 "$scratch/audit"; exit 1; }
"$lean_bin" --trust=0 --root="$here" -DautoImplicit=false "$here/OddTseitinCore.lean" >> "$scratch/audit" || { tail -135 "$scratch/audit"; exit 1; }
"$lean_bin" --trust=0 --root="$here" -o "$scratch/TseitinForest.olean" -DautoImplicit=false "$here/TseitinForest.lean" >> "$scratch/audit" || { tail -135 "$scratch/audit"; exit 1; }
"$lean_bin" --trust=0 --root="$here" -DautoImplicit=false "$here/TseitinLoss.lean" >> "$scratch/audit" || { tail -135 "$scratch/audit"; exit 1; }
tail -43 "$scratch/audit"
! grep -Eq 'sorryAx|declaration uses .sorry.' "$scratch/audit"
