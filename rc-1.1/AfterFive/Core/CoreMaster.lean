import FiveLaws
open Lean Elab Command
-- Assemble the actual elaborated types without retyping or specializing them.
run_cmd do
  let names := [``ROVGRID.Laws.selection, ``ROVGRID.Laws.compatibility,
    ``ROVGRID.Laws.conjugate, ``ROVGRID.Laws.extension, ``ROVGRID.Laws.closure]
  let env ← getEnv
  let mut ty := mkConst ``True
  let mut proof := mkConst ``True.intro
  for n in names.reverse do
    let some c := env.find? n | throwError "missing theorem"
    unless c.levelParams.isEmpty do throwError "unexpected universes"
    proof := mkApp4 (mkConst ``And.intro) c.type ty (mkConst n) proof
    ty := mkApp2 (mkConst ``And) c.type ty
  liftCoreM <| addDecl (.thmDecl {name := `ROVGRID.Laws.master,levelParams := [],type := ty,value := proof})
#print ROVGRID.Laws.master
#print axioms ROVGRID.Laws.master
