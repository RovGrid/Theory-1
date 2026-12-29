import Lean
import ROVGRID_Euler_Totient

open Lean Meta Elab Command
namespace ROVGRID.MetamathBridge

-- Retain actual kernel AST, ignoring only non-semantic metadata.
partial def encode (e : Expr) : Json :=
  match e with
  | .bvar i => Json.arr #[toJson "bvar", toJson i]
  | .fvar i => Json.arr #[toJson "fvar", toJson (reprStr i)]
  | .mvar i => Json.arr #[toJson "mvar", toJson (reprStr i)]
  | .sort l => Json.arr #[toJson "sort", toJson (reprStr l)]
  | .const n ls => Json.arr #[toJson "const", toJson (reprStr n), toJson (ls.map reprStr)]
  | .app f a => Json.arr #[toJson "app", encode f, encode a]
  | .lam n t b bi => Json.arr #[toJson "lam", toJson (reprStr n), encode t, encode b, toJson (reprStr bi)]
  | .forallE n t b bi => Json.arr #[toJson "forall", toJson (reprStr n), encode t, encode b, toJson (reprStr bi)]
  | .letE n t v b nd => Json.arr #[toJson "let", toJson (reprStr n), encode t, encode v, encode b, toJson nd]
  | .lit l => Json.arr #[toJson "lit", toJson (reprStr l)]
  | .mdata _ b => encode b
  | .proj n i b => Json.arr #[toJson "proj", toJson (reprStr n), toJson i, encode b]

partial def formula (e : Expr) : Json := Id.run do
  let e := e.consumeMData
  let a := e.getAppArgs
  if e.getAppFn.isConstOf ``And && a.size == 2 then
    return Json.arr #[toJson "and", formula a[0]!, formula a[1]!]
  if e.getAppFn.isConstOf ``Eq && a.size == 3 then
    return Json.arr #[toJson "eq", encode a[0]!, encode a[1]!, encode a[2]!]
  return Json.arr #[toJson "atom", encode e]

partial def traceProof (input : Expr) : MetaM Json := do
  let e := input.consumeMData
  let t ← inferType e
  let a := e.getAppArgs
  let f := e.getAppFn
  let mut kind := "unsupported"
  let mut children : Array Expr := #[]
  let mut dep := ""
  if f.isConstOf ``And.intro && a.size == 4 then
    kind := "and-intro"
    children := #[a[2]!, a[3]!]
  else if f.isConstOf ``And.left && a.size == 3 then
    kind := "and-left"
    children := #[a[2]!]
  else if f.isConstOf ``And.right && a.size == 3 then
    kind := "and-right"
    children := #[a[2]!]
  else if f.isConstOf ``Eq.refl && a.size == 2 then
    kind := "eq-refl"
  else if f.isConstOf ``Eq.symm && a.size == 4 then
    kind := "eq-symm"
    children := #[a[3]!]
  else if f.isConstOf ``Eq.trans && a.size == 6 then
    kind := "eq-trans"
    children := #[a[4]!, a[5]!]
  else
    match e with
    | .proj n i b =>
      if n == ``And && i < 2 then
        kind := if i == 0 then "and-left" else "and-right"
        children := #[b]
    | .const n _ =>
      match ← getConstInfo n with
      | .thmInfo _ =>
        kind := "theorem-reference"
        dep := n.toString
      | _ => pure ()
    | _ => pure ()
  let traces ← children.mapM traceProof
  return Json.mkObj [("kind", toJson kind), ("dependency", toJson dep),
    ("type", formula t), ("rawType", encode t), ("rawProof", encode e),
    ("children", Json.arr traces)]

def exportTheorem (n : Name) : MetaM Json := do
  match ← getConstInfo n with
  | .thmInfo info =>
    let trace ← traceProof info.value
    return Json.mkObj [("name", toJson n.toString), ("statement", formula info.type),
      ("rawStatement", encode info.type), ("trace", trace)]
  | _ => throwError "Expected theorem: {n}"

def exportType (n : Name) : MetaM Json := do
  let info ← getConstInfo n
  return Json.mkObj [("name", toJson n.toString), ("rawStatement", encode info.type)]

-- Export the actual eight unresolved bodies. Resolve the generated
-- private theorem from the public root, never invent a replacement.
partial def refs (e : Expr) (acc : Array Name) : Array Name :=
  match e with
  | .const n _ => if acc.contains n then acc else acc.push n
  | .app f a => refs a (refs f acc)
  | .lam _ t b _ => refs b (refs t acc)
  | .forallE _ t b _ => refs b (refs t acc)
  | .letE _ t v b _ => refs b (refs v (refs t acc))
  | .mdata _ b => refs b acc
  | .proj n _ b => refs b (if acc.contains n then acc else acc.push n)
  | _ => acc

def leafRows : MetaM (Array Json) := do
  let .thmInfo root ← getConstInfo ``ROVGRID.EulerTotient.double_euler_closure
    | throwError "Expected public theorem"
  let .const hidden _ := root.value.consumeMData.getAppFn
    | throwError "Expected actual generated proof reference"
  unless hidden.toString == "ROVGRID.EulerTotient.double_euler_closure._proof_1_1" do
    throwError "Private dependency changed; review exact frontier: {hidden}"
  let names : Array Name := #[
    ``ROVGRID.EulerTotient.phi136,
    ``ROVGRID.EulerTotient.phi888,
    ``ROVGRID.EulerTotient.phi1024,
    ``ROVGRID.EulerTotient.codon_count,
    ``ROVGRID.EulerTotient.mutation_edges,
    ``ROVGRID.Hopf160Concrete.rank_P,
    ``ROVGRID.Hopf160Concrete.rank_Q, hidden]
  names.mapM fun n => do
    let .thmInfo info ← getConstInfo n
      | throwError "Not a theorem: {n}"
    let dependencies := refs info.value (refs info.type #[])
    return Json.mkObj [("name",toJson n.toString),
      ("rawStatement",encode info.type),("rawProof",encode info.value),
      ("directConstants",toJson (dependencies.map Name.toString))]

run_cmd do
  let rows ← liftTermElabM (liftM leafRows)
  liftIO <| IO.FS.writeFile "lean-mm-evidence/leaf-kernel-terms.json" (Json.arr rows).compress

end ROVGRID.MetamathBridge
