import ROVGRID_GeometricAtlas

/-! Standalone atlas export. All plotted objects are evaluated by Lean.
Planar views of higher dimensional data are projections, not isometries.
Historical model coordinates are explicitly distinguished from survey data. -/
namespace ROVGRID.AtlasExport

open ROVGRID.GeometricAtlas

def dot (x y : Int) (r : Nat) (c : String) : String :=
  s!"<circle cx=\"{x}\" cy=\"{y}\" r=\"{r}\" fill=\"{c}\"/>"

def edge (x y u v : Int) (c : String := "#03529D") : String :=
  s!"<line x1=\"{x}\" y1=\"{y}\" x2=\"{u}\" y2=\"{v}\" stroke=\"{c}\" stroke-width=\"1.5\"/>"

def label (x y : Int) (s : String) : String :=
  s!"<text x=\"{x}\" y=\"{y}\" font-size=\"14\" fill=\"#17212B\">{s}</text>"

def blue : String := "#03529D"
def gray : String := "#C6CDD5"

def document (title body : String) : String :=
  "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"720\" height=\"450\" viewBox=\"0 0 720 450\">" ++
  "<rect width=\"720\" height=\"450\" fill=\"white\"/>" ++
  "<g font-family=\"sans-serif\">" ++ label 20 26 title ++ body ++ "</g></svg>"

def firstCell : String :=
  document "01 | First distinction: four coordinate vertices"
    (String.join (distinctionVertices.map fun p =>
      dot (110+180*p.1) (100+180*p.2) 8 blue))

def stateGrid : String :=
  let xs := ROVGRID.BooleanDistinction.states
  let pred := ROVGRID.BooleanDistinction.distinction
  document "02 | Binary state space (actual distinction predicate)"
    (String.join (xs.map fun n =>
      let p := stateXY n
      dot (30+10*(p.1:Int)) (55+10*(p.2:Int)) 4 (if pred n then blue else gray)) ++
     label 380 110 s!"Total: {xs.length}" ++
     label 380 150 s!"Selected: {(xs.filter pred).length}" ++
     label 380 190 s!"Complement: {(xs.filter (fun n => !pred n)).length}")

def affineCode : String :=
  document "03 | Affine code: sixteen words on eight vertices"
    (String.join ((ROVGRID.AffineCubeE8.code.zipIdx).flatMap fun (w,i) =>
      (List.range 8).map fun (j : Nat) =>
        dot (55+30*(j:Int)) (65+22*(i:Int)) 8
          (if ROVGRID.AffineCubeE8.bit w.val j = 1 then blue else gray)))

def signs (s i : Nat) : Int := if s.testBit i then -1 else 1

def coordinateRoots : List (List Int) :=
  (List.range 8).flatMap fun i =>
    (List.range 2).map fun s =>
      (List.range 8).map fun j => if i=j then 2*signs s 0 else 0

def supportRoots : List (List Int) :=
  (ROVGRID.AffineCubeE8.code.filter
    (fun w => ROVGRID.AffineCubeE8.weight w == 4)).flatMap fun w =>
      (List.range 16).map fun s =>
        (List.range 8).map fun j =>
          if ROVGRID.AffineCubeE8.bit w.val j = 1 then
            signs s (((List.range j).filter
              (fun i => ROVGRID.AffineCubeE8.bit w.val i == 1)).length)
          else 0

def rootVectors : List (List Int) := coordinateRoots ++ supportRoots

def rootProjection (v : List Int) : Int × Int :=
  (v[0]!+2*v[2]!+3*v[4]!+4*v[6]!,
    v[1]!+2*v[3]!+3*v[5]!+4*v[7]!)

def rootView : String :=
  document "04 | Construction A: scaled E8 root vectors (linear projection)"
    (String.join (rootVectors.map fun v =>
      let p := rootProjection v
      dot (210+15*p.1) (220+15*p.2) 4 blue) ++
      label 430 100 s!"Root vectors: {rootVectors.length}" ++
      label 430 125 "Overlaps possible in 2D")

def shellView : String :=
  document "05 | Four-dimensional projective shell (linear projection)"
    (String.join (ROVGRID.HopfEnumeration.X.map fun v =>
      let (a,b,c,d) := v
      dot (200+38*a+12*c) (220+38*b+12*d) 3 blue) ++
      label 405 100 s!"Shell: {ROVGRID.HopfEnumeration.B3.length}" ++
      label 405 130 s!"Directions: {ROVGRID.HopfEnumeration.X.length}")

def hopfView : String :=
  document "06 | Normalized Hopf map: projected sphere"
    ("<circle cx=\"220\" cy=\"220\" r=\"165\" fill=\"none\" stroke=\"#C6CDD5\"/>" ++
     String.join (ROVGRID.HopfEnumeration.X.map fun v =>
      let h := hopfXYZ v
      let n := norm4 v
      dot (220+165*h.1/n) (220+165*h.2.1/n) 3
        (if h.2.2 < 0 then gray else blue)) ++
      label 430 100 s!"Base fibers: {ROVGRID.HopfEnumeration.fibers.length}" ++
      label 430 130 "Front/back hemispheres")

def asInt (x : Rat) : Int := x.num / (x.den : Int)

def boxPoint (p : Rat × Rat × Rat) : Int × Int :=
  let (x,y,z) := p
  (55+12*asInt x+5*asInt z,65+10*asInt y+3*asInt z)

def adjacent (p q : Rat × Rat × Rat) : Bool :=
  decide (((if p.1 != q.1 then 1 else 0 : Nat) +
    (if p.2.1 != q.2.1 then 1 else 0) +
    (if p.2.2 != q.2.2 then 1 else 0))=1)

def cuboidView : String :=
  let vs := boxVertices 16
  document "07 | Cuboid from the unique dynamic closure"
    (String.join (vs.flatMap fun p =>
      (vs.filter (adjacent p)).map fun q =>
        let u := boxPoint p
        let v := boxPoint q
        edge u.1 u.2 v.1 v.2) ++
     label 400 100 s!"Dimensions: {boxX 16}, {boxY 16}, {boxZ 16}" ++
     label 400 130 s!"Half surface: {boxArea 16}" ++
     label 400 160 s!"Frame: {4*(boxX 16+boxY 16+boxZ 16)}")

def latticeView : String :=
  document "08 | Rational lattice near pi cutoff (N,D)"
    (String.join ((List.range 13).map fun i =>
      let t := 660+i
      let x := (ROVGRID.LatticeGap.D 3 t : Int)
      let y := (ROVGRID.LatticeGap.N 3 t : Int)
      dot (40+5*(x-4669)) (380-(y-14668)) 5
        (if t=666 ∨ t=670 then blue else gray)) ++
      label 440 90 s!"666: {ROVGRID.LatticeGap.N 3 666}/{ROVGRID.LatticeGap.D 3 666}" ++
      label 440 120 s!"670: {ROVGRID.LatticeGap.N 3 670}/{ROVGRID.LatticeGap.D 3 670}")

def pyramidView : String :=
  let b : Int := 8 * 55
  let h : Int := 144 + 136
  let x : Int := 30
  let y : Int := 365
  document "09 | Ideal Giza design section (cubits; not survey)"
    (edge x y (x+b) y ++ edge x y (x+b/2) (y-h) ++
      edge (x+b) y (x+b/2) (y-h) ++
      edge (x+b/2) y (x+b/2) (y-h) gray ++
      label 190 395 s!"Base: {b}" ++ label 270 220 s!"Height: {h}" ++
      label 490 120 s!"P(3): {ROVGRID.PyramidalClosure.mass 3}" ++
      label 490 150 "55^2 - 1 = 3024")

def integralView : String :=
  let xs := List.range 71
  let area := (List.range 21).map fun i =>
    let t : Int := (50+i : Nat)
    let y := 370-t^3/1000
    s!"{30+6*t},{y}"
  let curve := xs.map fun i =>
    let t : Int := (i : Nat)
    s!"{30+6*t},{370-t^3/1000}"
  document "10 | Integral of 2x^3 on [5,7] (sampled rendering)"
    ("<polygon points=\"330,370 " ++ String.intercalate " " area ++
      " 450,370\" fill=\"#B8D6F0\"/>" ++
      "<polyline points=\"" ++ String.intercalate " " curve ++
      "\" fill=\"none\" stroke=\"#03529D\" stroke-width=\"2\"/>" ++
      edge 30 370 460 370 gray ++ label 330 400 "5" ++ label 450 400 "7" ++
      label 480 130 "Integral = 888")

def views : List (String × String) :=
  [("01-bindu",firstCell),("02-boolean",stateGrid),("03-affine",affineCode),
   ("04-e8",rootView),("05-shell",shellView),("06-hopf",hopfView),
   ("07-cuboid",cuboidView),("08-lattice",latticeView),
   ("09-pyramid",pyramidView),("10-integral",integralView)]

end ROVGRID.AtlasExport

def main : IO Unit := do
  let roots := ROVGRID.AtlasExport.rootVectors
  if roots.length != 240 then throw (IO.userError "E8 root count mismatch")
  if !(roots.all fun v => v.length == 8 && (v.map fun x => x*x).sum == 4) then
    throw (IO.userError "E8 root norm mismatch")
  IO.FS.createDirAll "rovgrid-atlas"
  for (name,svg) in ROVGRID.AtlasExport.views do
    IO.FS.writeFile ("rovgrid-atlas/" ++ name ++ ".svg") svg
    IO.println s!"LEAN_ATLAS_GENERATED {name}.svg"
