import Lean
import Lean.Compiler.ImplementedByAttr

/- Separate type/body dependency audit. Never replaces the legacy Paranoia
   report or the full-corpus gate. The executable itself is a diagnostic,
   not a new axiom or a kernel. -/
open Lean Meta Elab Std

namespace ROVGRID.ParanoiaAudit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

def nativeName (n : Name) : Bool :=
  ["Lean.ofReduce", "Lean.reduce", "Lean.nativeDecide", "Lean.trustCompiler"].any
    (fun p => n.toString.startsWith p)

partial def exprDeps (todo : List Expr) (acc : NameSet) : NameSet :=
  match todo with
  | [] => acc
  | e :: rest =>
    match e with
    | .const n _ => exprDeps rest (acc.insert n)
    | .app f a => exprDeps (f :: a :: rest) acc
    | .lam _ t b _ => exprDeps (t :: b :: rest) acc
    | .forallE _ t b _ => exprDeps (t :: b :: rest) acc
    | .letE _ t v b _ => exprDeps (t :: v :: b :: rest) acc
    | .mdata _ b => exprDeps (b :: rest) acc
    | .proj n _ b => exprDeps (b :: rest) (acc.insert n)
    | _ => exprDeps rest acc

def expressions (ci : ConstantInfo) : List Expr :=
  ci.type :: (match ci.value? (allowOpaque := true) with
    | some e => [e]
    | none =>
      match ci with
      | .recInfo r => r.rules.map (fun rule => rule.rhs)
      | _ => [])

def directIssues (n : Name) (ci : ConstantInfo) : List String := Id.run do
  let mut issues := []
  if ci.isUnsafe then issues := ("unsafe: " ++ n.toString) :: issues
  if ci.isPartial then issues := ("partial: " ++ n.toString) :: issues
  if nativeName n then issues := ("native: " ++ n.toString) :: issues
  if n == `sorryAx then issues := "sorryAx" :: issues
  if (expressions ci).any Expr.hasMVar then
    issues := ("metavariable: " ++ n.toString) :: issues
  if let .axiomInfo _ := ci then
    unless allowed.contains n do
      issues := ("axiom: " ++ n.toString) :: issues
  return issues

structure Scan where
  visited : NameSet := ∅
  issues : List String := []
  implementationEdges : List String := []
deriving Inhabited

partial def walk (env : Environment) (followImpl : Bool)
    (todo : List Name) (state : Scan) : Scan :=
  match todo with
  | [] => state
  | n :: rest =>
    if state.visited.contains n then walk env followImpl rest state
    else
      let state := {state with visited := state.visited.insert n}
      match env.find? n with
      | none => walk env followImpl rest
          {state with issues := ("missing: " ++ n.toString) :: state.issues}
      | some ci =>
        let deps := exprDeps (expressions ci) ∅
        let state := {state with issues := directIssues n ci ++ state.issues}
        let (next, state) :=
          if followImpl then
            match Lean.Compiler.implementedByAttr.getParam? env n with
            | some impl =>
              (impl :: deps.toList ++ rest,
               {state with implementationEdges :=
                 (n.toString ++ " -> " ++ impl.toString) :: state.implementationEdges})
            | none => (deps.toList ++ rest, state)
          else (deps.toList ++ rest, state)
        walk env followImpl next state

def audit (env : Environment) (n : Name) : IO UInt32 := do
  match env.find? n with
  | some (.thmInfo _) => pure ()
  | _ => throw (IO.userError s!"Missing theorem or wrong kind: {n}")
  let axs ← (Lean.collectAxioms n : CoreM (Array Name)).toIO'
    {fileName := "", fileMap := default} {env := env}
  let logical := walk env false [n] {}
  let runtime := walk env true [n] {}
  let badAxioms := axs.toList.filter (fun a => !allowed.contains a)
  let logicalOK := badAxioms.isEmpty && logical.issues.isEmpty
  let runtimeOnly := runtime.issues.filter (fun issue => !logical.issues.contains issue)
  let report := Json.mkObj [
    ("theorem", toJson n.toString),
    ("kernelAxioms", toJson (axs.toList.map Name.toString)),
    ("logicalCount", toJson logical.visited.toList.length),
    ("logicalIssues", toJson logical.issues),
    ("logicalPass", toJson logicalOK),
    ("runtimeCount", toJson runtime.visited.toList.length),
    ("runtimeIssues", toJson runtime.issues),
    ("runtimeOnlyIssues", toJson runtimeOnly),
    ("implementationEdges", toJson runtime.implementationEdges),
    ("runtimePass", toJson runtime.issues.isEmpty)]
  IO.println ("ROVGRID_AUDIT " ++ report.compress)
  return if logicalOK then 0 else 1
end ROVGRID.ParanoiaAudit

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | [moduleName, theoremName] =>
    initSearchPath (← findSysroot)
    let env ← importModules #[{module := moduleName.toName}] {} 0
    ROVGRID.ParanoiaAudit.audit env theoremName.toName
  | _ => throw (IO.userError "Expected module and fully qualified theorem")
