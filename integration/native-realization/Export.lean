import LeanExport.Basic
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `NativeRealization}] {}
  let mut roots : List Name := []
  for i in [:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == `NativeRealization then
      for c in env.header.moduleData[i]!.constants do
        if c.isTheorem || c.isAxiom || (!c.isUnsafe && !c.name.isInternal) then
          roots := c.name :: roots
  if roots.isEmpty then throw (IO.userError "empty root scope")
  LeanExport.dumpEnv env (some roots.reverse)
