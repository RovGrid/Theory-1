import ROVGRID_BooleanDistinction

/-! Standalone executable SVG exporter. Every point is computed from the
original Boolean source, rather than assigned by an illustration. -/

open ROVGRID.BooleanDistinction

def svgPoint (n : Nat) : String :=
  let x := 24 + (n % 32)*10
  let y := 75 + (n / 32)*10
  let color := if distinction n then "#03529D" else "#C6CDD5"
  s!"<circle cx=\"{x}\" cy=\"{y}\" r=\"4\" fill=\"{color}\"/>"

def svgOutput : String :=
  let total := states.length
  let support := (states.filter distinction).length
  let rest := (states.filter (fun x => !distinction x)).length
  "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"360\" height=\"435\" viewBox=\"0 0 360 435\">" ++
  "<rect width=\"360\" height=\"435\" fill=\"white\"/>" ++
  "<g font-family=\"sans-serif\" fill=\"#17212B\"><text x=\"180\" y=\"28\" font-size=\"16\" text-anchor=\"middle\">ROVGRID | Lean-generated state space</text>" ++
  s!"<text x=\"180\" y=\"51\" font-size=\"14\" text-anchor=\"middle\">{total} - {support} = {rest}</text></g>" ++
  String.join (states.map svgPoint) ++
  s!"<text x=\"180\" y=\"414\" font-family=\"sans-serif\" font-size=\"12\" text-anchor=\"middle\" fill=\"#03529D\">{support} selected / {rest} complement</text></svg>"

def main : IO Unit := do
  IO.FS.writeFile "rovgrid-boolean.svg" svgOutput
  IO.println s!"ROVGRID_SVG_GENERATED total={states.length} selected={(states.filter distinction).length} complement={(states.filter (fun x => !distinction x)).length}"
