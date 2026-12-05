import Lean

open Lean

set_option maxHeartbeats 0 in
/- Audit theorem dependencies by module of origin. The checker appends
this command after imports of exactly the modules that it compiled. -/
#eval show CoreM Unit from do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let path ← IO.getEnv "LEMMAPILOT_AUDIT_INVENTORY"
  let mut total := 0
  let mut rows : Array String := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := modules[idx.toNat]!.toString
    if !mod.startsWith "Sat" then continue
    let deps ← collectAxioms name
    let unexpected := deps.filter (fun dep => !allowed.contains dep)
    if !unexpected.isEmpty then
      throwError "{name} in {mod} depends on unexpected axioms {unexpected.toList}"
    match info with
    | .thmInfo _ =>
      total := total + 1
      if path.isSome then
        rows := rows.push s!"AUDIT\t{mod}\t{name}\t{String.intercalate "," (deps.toList.map Name.toString)}"
    | _ => pure ()
  if let some file := path then
    IO.FS.writeFile file (String.intercalate "\n" (rows.qsort (· < ·)).toList ++ "\n")
  IO.println s!"AUDITED {total} theorem constants"
