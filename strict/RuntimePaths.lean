import Lean
import Lean.Compiler.ImplementedByAttr

open Lean
namespace RuntimeTrace

-- Match the original checker traversal: expression collectExprConstants in types
-- and bodies, plus implementedBy edges. No trusted-module exclusions.
partial def collectExprConstants (e : Expr) (acc : NameSet := ∅) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .app f a => collectExprConstants a (collectExprConstants f acc)
  | .lam _ t b _ | .forallE _ t b _ => collectExprConstants b (collectExprConstants t acc)
  | .letE _ t v b _ => collectExprConstants b (collectExprConstants v (collectExprConstants t acc))
  | .mdata _ b | .proj _ _ b => collectExprConstants b acc
  | _ => acc

def traceRoot (env : Environment) (root : Name) : IO Unit := do
  let mut queue : Array (Name × List String) := #[(root,[root.toString])]
  let mut seen : NameSet := (∅ : NameSet).insert root
  let mut i := 0
  let mut count := 0
  while i < queue.size do
    let (n, path) := queue[i]!
    i := i+1
    if let some info := env.find? n then
      let unapproved := match info with
        | .axiomInfo _ => !(#[`propext, `Classical.choice, `Quot.sound].contains n)
        | _ => false
      if info.isUnsafe || info.isPartial || unapproved then
        count := count+1
        let description := String.intercalate " " path
        IO.println s!"BLOCKER_PATH {root}: {description}"
      let mut edges : Array (Name × String) := #[]
      if let some impl := Lean.Compiler.implementedByAttr.getParam? env n then
        edges := edges.push (impl, "implementedBy")
      for d in (collectExprConstants info.type).toList do
        edges := edges.push (d,"type")
      if let some v := info.value? (allowOpaque := true) then
        for d in (collectExprConstants v).toList do
          edges := edges.push (d,"body")
      for (d,k) in edges do
        if !seen.contains d then
          seen := seen.insert d
          queue := queue.push (d,path ++ [s!"--{k}--> {d}"])
    else
      throw <| IO.userError s!"missing declaration {n}"
  IO.println s!"PATH_SUMMARY {root}: {queue.size} declarations; {count} unsafe/partial/unapproved-axiom nodes"

end RuntimeTrace

-- Use the identical module import API and trust level as the original checker.
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  if args == ["--self-test"] then
    let env ← importModules #[{module := `Lean}] {} 0
    RuntimeTrace.traceRoot env `True.intro
    return 0
  unless args.isEmpty do
    throw <| IO.userError "unexpected arguments"
  let env ← importModules #[{module := `ROVGRID.StrictCandidate}] {} 0
  for n in [`ROVGRID.StrictCandidate.derived_triangular,
            `ROVGRID.StrictCandidate.derived_cyclotomic,
            `ROVGRID.StrictCandidate.derived_face_compatibility,
            `ROVGRID.StrictCandidate.constructed_chain] do
    RuntimeTrace.traceRoot env n
  return 0
