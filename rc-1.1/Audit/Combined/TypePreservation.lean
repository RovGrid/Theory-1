import Lean
open Lean
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let all ← searchPathRef.get
  let sys ← findSysroot
  searchPathRef.set ["/tmp/tmp.ju1e5epsOl", sys / "lib" / "lean"]
  let targetNames := [
    `ROVGRID.ProofAtlas30.matrixCells, `ROVGRID.ProofAtlas30.swapReps, `ROVGRID.ProofAtlas30.c10,
    `ROVGRID.Laws.selection,`ROVGRID.Laws.compatibility,`ROVGRID.Laws.conjugate,`ROVGRID.Laws.extension,`ROVGRID.Laws.closure,`ROVGRID.Laws.master,
    `ROVGRID.AfterFive.hits,`ROVGRID.AfterFive.triangle,`ROVGRID.AfterFive.residualStep,`ROVGRID.AfterFive.compatible,`ROVGRID.AfterFive.joint,`ROVGRID.AfterFive.connect,`ROVGRID.AfterFive.variableContact,`ROVGRID.AfterFive.forceSide,`ROVGRID.AfterFive.cutoff,`ROVGRID.AfterFive.twoCounts,`ROVGRID.AfterFive.fromCounts,`ROVGRID.AfterFive.independence]
  withImportModules #[{module := `Integrated}] {} fun old => do
    searchPathRef.set all
    withImportModules #[{module := `AllTogether}] {} fun fresh => do
      for n in targetNames do
        let some a := old.find? n | throw <| IO.userError s!"Missing old {n}"
        let some b := fresh.find? n | throw <| IO.userError s!"Missing new {n}"
        unless a.type == b.type do throw <| IO.userError s!"TYPE CHANGED {n}"
        IO.println s!"SAME_TYPE {n}"
      IO.println s!"TYPE_PRESERVATION_PASS {targetNames.length}"
