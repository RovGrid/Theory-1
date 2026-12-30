import Lean
import Lean.Compiler.ImplementedByAttr
import strict.StrictChain

open Lean Elab Command
namespace RuntimeTrace

-- Match the original checker traversal: expression constants in types
-- and bodies, plus implementedBy edges. No trusted-module exclusions.
partial def constants (e : Expr) (acc : NameSet := ∅) : NameSet :=
  match e with
  | .const n _ => acc.insert n
  | .app f a => constants a (constants f acc)
  | .lam _ t b _ | .forallE _ t b _ => constants b (constants t acc)
  | .letE _ t v b _ => constants b (constants v (constants t acc))
  | .mdata _ b | .proj _ _ b => constants b acc
  | _ => acc

def trace (env : Environment) (root : Name) : IO Unit := do
  let mut queue : Array (Name × List String) := #[(root,[root.toString])]
  let mut seen : NameSet := (∅ : NameSet).insert root
  let mut i := 0
  let mut count := 0
  while i < queue.size do
    let (n, path) := queue[i]!
    i := i+1
    if let some info := env.find? n then
      if info.isUnsafe || info.isPartial || n == `lcProof then
        count := count+1
        IO.println s!"BLOCKER_PATH {root}: {String.intercalate " " path}"
      let mut edges : Array (Name × String) := #[]
      if let some impl := Lean.Compiler.implementedByAttr.getParam? env n then
        edges := edges.push (impl, "implementedBy")
      for d in (constants info.type).toList do
        edges := edges.push (d,"type")
      if let some v := info.value? (allowOpaque := true) then
        for d in (constants v).toList do
          edges := edges.push (d,"body")
      for (d,k) in edges do
        if !seen.contains d then
          seen := seen.insert d
          queue := queue.push (d,path ++ [s!"--{k}--> {d}"])
    else
      throw <| IO.userError s!"missing declaration {n}"
  IO.println s!"PATH_SUMMARY {root}: {queue.size} declarations; {count} unsafe/partial nodes"

run_cmd do
  let env ← getEnv
  for n in [`ROVGRID.StrictCandidate.derived_triangular,
            `ROVGRID.StrictCandidate.derived_cyclotomic,
            `ROVGRID.StrictCandidate.derived_face_compatibility,
            `ROVGRID.StrictCandidate.constructed_chain] do
    liftIO <| trace env n
end RuntimeTrace
