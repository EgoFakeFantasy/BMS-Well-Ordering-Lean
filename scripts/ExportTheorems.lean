import LeanExport.Basic

open Lean

/-- Export the dependency closure of every theorem in the requested modules,
including private theorems. Ownership is by defining module, not namespace. -/
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a list of compiled modules")
  initSearchPath (← findSysroot)
  let names := ((← IO.FS.readFile file).splitOn "\n").map (·.trimAscii.toString)
    |>.filter (!·.isEmpty) |>.map (·.toName)
  let env ← importModules (names.toArray.map fun n => {module := n}) {}
  let mut roots := #[]
  for name in names do
    let some idx := env.getModuleIdx? name
      | throw (IO.userError s!"Missing imported module {name}")
    let data := env.header.moduleData[idx.toNat]!
    for c in data.constants do
      if c.isTheorem then
        roots := roots.push c.name
  if roots.isEmpty then throw (IO.userError "No project theorems to check")
  IO.eprintln s!"Exporting {roots.size} theorem declarations from {names.length} modules"
  LeanExport.dumpEnv env (some roots.toList)
