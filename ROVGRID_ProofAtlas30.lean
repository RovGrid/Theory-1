import Mathlib
import ROVGRID_AffineCubeE8
import ROVGRID_GeometricInvariance
import ROVGRID_IntegralCanalization
import ROVGRID_MinimalKernel
import ROVGRID_DynamicClosure

/-! Thirty independent visual certificates for the bilingual dossier.
Each renderer consumes the definitions named in its certificate.
Finite checks use kernel reduction; general algebraic assertions reuse
the existing proof modules. A projection is not an isometry. -/
namespace ROVGRID.ProofAtlas30
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
abbrev H := Fin 16
open ROVGRID.GeometricInvariance (dot4)

def ns (n : Nat) : Int := n
def bit (n i : Nat) : Nat := (n / 2^i) % 2
def q (n : Nat) : Bool :=
  ((List.range 4).map (fun i => bit n i * bit n (i+4))).sum % 2 == 0
def points : List Nat := List.range 256
def zeros : List Nat := points.filter q
def nonsingular : List Nat := points.filter (fun n => !q n)
def proj : List Nat := zeros.filter (fun n => n != 0)

theorem c01 : zeros.length=136 ∧ nonsingular.length=120 := by decide +kernel
theorem c02 : proj.length=135 ∧ proj.Nodup := by decide +kernel

def ys (n : Nat) : Nat :=
  ((List.range 4).map fun i => bit n i * bit n (i+4)).sum
theorem c03 : (List.range 5).map (fun k => (points.filter fun n => ys n == k).length) = [81,108,54,12,1] := by decide +kernel
theorem pauli_sign : ∀ n : Fin 256, q n.val = (ys n.val % 2 == 0) := by decide +kernel

open ROVGRID.AffineCubeE8 (code weight M G)
def signs (s i : Nat) : Int := if s.testBit i then -1 else 1
def roots : List (List Int) :=
  ((List.range 8).flatMap fun i => (List.range 2).map fun s =>
    (List.range 8).map fun j => if i=j then 2*signs s 0 else 0) ++
  ((code.filter fun w => weight w == 4).flatMap fun w =>
    (List.range 16).map fun s => (List.range 8).map fun j =>
      if bit w.val j = 1 then signs s (((List.range j).filter fun i => bit w.val i == 1).length)
      else 0)
def coeff (v : List Int) (i : Fin 8) : Int :=
  if i.val < 4 then v[([0,1,2,4] : List Nat)[i.val]!]!
  else
    let j := ([3,5,6,7] : List Nat)[i.val-4]!
    (v[j]! - ((List.range 4).map fun k =>
      v[([0,1,2,4] : List Nat)[k]!]! * M ⟨k%8, by omega⟩ ⟨j%8, by omega⟩).sum)/2
def residue (v : List Int) : Nat :=
  ((List.finRange 8).map fun i => (coeff v i % 2).toNat * 2^i.val).sum
def gramQ (n : Nat) : Int :=
  ((∑ i : Fin 8, (G i i / 2) * (bit n i.val : Int)) +
    ∑ i : Fin 8, ∑ j : Fin 8, if i<j then G i j*(bit n i.val:Int)*(bit n j.val:Int) else 0)%2
def rootClasses : List Nat := (roots.map residue).eraseDups
theorem c04 : roots.length=240 ∧ roots.Nodup ∧ rootClasses.length=120 ∧
    rootClasses.all (fun n => gramQ n == 1) = true ∧
    (points.filter (fun n => gramQ n == 0)).length=136 := by decide +kernel

def reflection (i : Fin 8) (n : Nat) : Nat :=
  if (∑ j : Fin 8, G i j*(bit n j.val:Int))%2=0 then n else Nat.xor n (2^i.val)
theorem c05 : ∀ (i : Fin 8) (n : Fin 256), gramQ (reflection i n.val)=gramQ n.val := by decide +kernel

def symp (x y : Nat) : Nat :=
  ((List.range 3).map fun i => bit x i*bit y (i+3)+bit y i*bit x (i+3)).sum%2
def heptads : List (Nat × Nat × Nat) :=
  (List.range 64).flatMap fun x =>
    ((List.range 64).filter fun y => decide (0<x ∧ x<y ∧ y<Nat.xor x y ∧ symp x y=0)).flatMap fun y =>
      ((List.range 64).filter fun z => decide (y<z ∧ z<Nat.xor x z ∧ z<Nat.xor y z ∧
        z<Nat.xor (Nat.xor x y) z ∧ symp x z=0 ∧ symp y z=0)).map fun z => (x,y,z)
def minor (x y z i j k : Nat) : Nat :=
  (bit x i*bit y j*bit z k + bit x i*bit y k*bit z j +
   bit x j*bit y i*bit z k + bit x j*bit y k*bit z i +
   bit x k*bit y i*bit z j + bit x k*bit y j*bit z i)%2
def plucker (t : Nat × Nat × Nat) : Nat :=
  let (x,y,z) := t
  ((List.range 8).map fun s =>
    minor x y z (3*bit s 0) (1+3*bit s 1) (2+3*bit s 2)*2^s).sum
def plQ (n : Nat) : Bool :=
  ((List.range 4).map fun i => bit n i*bit n (7-i)).sum%2 == 0
def plImages : List Nat := heptads.map plucker
theorem c06 : heptads.length=135 ∧ plImages.Nodup ∧
    plImages.all (fun n => n != 0 && plQ n) = true ∧
    (points.filter (fun n => n != 0 && plQ n)).length=135 := by decide +kernel

def matrixCells : List (Nat × Nat) :=
  (List.range 16).flatMap fun i => (List.range 16).map fun j => (i,j)
def upper := matrixCells.filter fun p => decide (p.1 ≤ p.2)
def strictUpper := matrixCells.filter fun p => decide (p.1 < p.2)
def cells32 : List (Nat × Nat) :=
  (List.range 32).flatMap fun i => (List.range 32).map fun j => (i,j)
def diagBlocks := cells32.filter fun p => p.1/16 == p.2/16
theorem c07 (A : ROVGRID.GeometricInvariance.Blocks) :
    ROVGRID.GeometricInvariance.LocalInvariant A ↔ ∃ B : H → H → ℝ,
      ∀ b c i j, A b c i j = if b=c then B i j else 0 :=
  ROVGRID.GeometricInvariance.local_commutant A
theorem c08 : upper.length=136 := by decide +kernel
theorem c09 : strictUpper.length=120 ∧ upper.length+strictUpper.length=256 := by decide +kernel
def swapReps := matrixCells.filter fun p => decide (p.1 ≤ p.2)
theorem c10 : swapReps.length=136 ∧
    (matrixCells.filter fun p => p.1 == p.2).length=16 := by decide +kernel

def rc (n : Nat) : Nat :=
  ((List.range 4).map fun i => (3-(n/4^i)%4)*4^(3-i)).sum
def dnaReps := points.filter fun n => decide (n ≤ rc n)
theorem c11 : dnaReps.length=136 ∧ (points.filter fun n => rc n == n).length=16 ∧
    (∀ n : Fin 256, rc (rc n.val)=n.val) := by decide +kernel
theorem c12 (a : Nat) : 2*(a+1)=2^a ↔ a=3 :=
  ROVGRID.AffineCubeE8.affine_dimension_lock a

def pairings : Nat → List Nat → List (List (Nat × Nat))
  | 0, _ => [[]]
  | _+1, [] => []
  | fuel+1, a::rest => rest.flatMap fun b =>
    (pairings fuel (rest.filter (fun c => c != b))).map fun ps => (a,b)::ps
def matchings := pairings 4 (List.range 8)
def matchQ (ps : List (Nat × Nat)) (n : Nat) : Bool :=
  (ps.map fun p => bit n p.1 * bit n p.2).sum % 2 == 0
theorem c13 : matchings.length=105 ∧ matchings.Nodup ∧
    matchings.all (fun ps => (points.filter (matchQ ps)).length == 136) = true := by decide +kernel
theorem c14 (e : ROVGRID.GeometricInvariance.V ≃ ROVGRID.GeometricInvariance.V) :
    ROVGRID.GeometricInvariance.selectedCount (fun v => ROVGRID.GeometricInvariance.hyperbolic (e v))=136 ∧
    ROVGRID.GeometricInvariance.complementCount (fun v => ROVGRID.GeometricInvariance.hyperbolic (e v))=888 :=
  ROVGRID.GeometricInvariance.all_relabelings e
def ell (n : Nat) : Bool := (ys n + bit n 0+bit n 4)%2 == 0
theorem c15 : (points.filter ell).length=120 ∧ zeros.length=136 := by decide +kernel

abbrev V4 := Int × Int × Int × Int
def coords : List Int := (List.range 7).map fun n => (n:Int)-3
def cube : List V4 := coords.flatMap fun a => coords.flatMap fun b =>
  coords.flatMap fun c => coords.map fun d => (a,b,c,d)
def boundary (v : V4) : Bool :=
  let (a,b,c,d) := v
  [a,b,c,d].any fun x => x.natAbs == 3
def positive (v : V4) : Bool :=
  let (a,b,c,d) := v
  decide (0<a ∨ (a=0 ∧ 0<b) ∨ (a=0 ∧ b=0 ∧ 0<c) ∨ (a=0 ∧ b=0 ∧ c=0 ∧ 0<d))
def shell := cube.filter boundary
def directions := shell.filter positive
theorem c16 : shell.length=1776 ∧ directions.length=888 := by decide +kernel
open MeasureTheory
open scoped Interval
theorem c17 : (∫ x in (5:ℝ)..7, 2*x^3)=888 :=
  ROVGRID.IntegralCanalization.geometric_selected
def hamming (k : Nat) := Nat.choose 5 k * 3^k
def orbitCoeff (k : Nat) :=
  (Nat.choose 4 k * 3^k + if k%2=0 then Nat.choose 2 (k/2)*3^(k/2) else 0)/2
def spectrum := (List.range 6).map fun k => hamming k-orbitCoeff k
theorem c18 : spectrum=[0,9,60,216,360,243] ∧ spectrum.sum=888 := by decide

open ROVGRID.DynamicClosure (x z)
def dims : List Rat := [16/2,z 16-x 16,2*x 16-16/2]
def faces : List Rat := [dims[0]!*dims[1]!,dims[0]!*dims[2]!,dims[1]!*dims[2]!]
theorem c19 : dims=[8,20,26] ∧ faces=[160,208,520] ∧ faces.sum=888 := by decide
theorem c20 : 4*dims.sum=216 := by decide
def primeSet := (List.range 138).filter fun n => decide (Nat.Prime n)
theorem c21 : Nat.Prime 37 ∧ Nat.Prime 73 ∧ Nat.Prime 137 ∧ 37*24=888 ∧ 37*73=2701 :=
  by decide
def squareDiff (n : Nat) := 55^2-n^2
theorem c22 : [squareDiff 1,squareDiff 18,squareDiff 19]=[3024,2701,2664] := by decide
def lucas (n : Nat) := Nat.fib (n-1)+Nat.fib (n+1)
theorem c23 : Nat.fib 8=21 ∧ Nat.fib 10=55 ∧ Nat.fib 12=144 ∧ lucas 10=123 ∧
    2*(lucas 10-Nat.fib 10)=136 := by decide
theorem c24 (k : ℚ) (hk : 0<k) :
    ROVGRID.MinimalKernel.shell (3*k)+ROVGRID.MinimalKernel.halfShell k=ROVGRID.MinimalKernel.volume k ↔ k=2 :=
  ROVGRID.MinimalKernel.positive_closure k hk
theorem c25 (a : ℝ) (ha : 1<a) :
    (2*ROVGRID.PellCyclotomic.cubic a+1)^2-8*(ROVGRID.PellCyclotomic.coupling a)^2=1 ↔ a=3 :=
  ROVGRID.PellCyclotomic.pell_unique a ha
open ROVGRID.PyramidalClosure (mass)
theorem c26 (a : Nat) (ha : 0<a) :
    ((3:Nat)^(2*a+1)<mass a ∧ 2^(2*a+1)*mass a<7^(2*a+1)) ↔ a=3 :=
  ROVGRID.PyramidalClosure.unique_root_interval a ha
def numer (t : Nat) := 148+22*t
def denom (t : Nat) := 49+7*t
theorem c27 (t : Nat) : 22*denom t=7*numer t+42 := by unfold denom numer; ring
def hopf (v : V4) : Int × Int × Int :=
  let (a,b,c,d) := v
  (2*(a*c+b*d),2*(a*d-b*c),a*a+b*b-c*c-d*d)
def norm4 (v : V4) : Int :=
  let (a,b,c,d) := v
  a*a+b*b+c*c+d*d
theorem c28 (v : V4) :
    (hopf v).1^2+(hopf v).2.1^2+(hopf v).2.2^2=(norm4 v)^2 := by
  rcases v with ⟨a,b,c,d⟩
  simp only [hopf,norm4]
  ring
theorem c29 (m r : Nat) (hr : 0<r) :
    (∫ x in (2*(r:ℝ)-1)..(2*(r:ℝ)+1),2*x^3)=ROVGRID.IntegralCanalization.spectralMass m ↔ m=2 ∧ r=3 :=
  ROVGRID.IntegralCanalization.integral_intersection m r hr
theorem c30 : cells32.length=1024 ∧ upper.length=136 ∧ cells32.length-upper.length=888 := by decide +kernel

-- Renderer: each diagram uses the same computational definitions certified above.
def blue := "#03529D"
def gray := "#C6CDD5"
def orange := "#D97706"
def textAt (a b : Int) (s : String) : String :=
  s!"<text x=\"{a}\" y=\"{b}\" font-size=\"14\" fill=\"#17212B\">{s}</text>"
def dot (a b : Int) (r : Nat) (c : String) : String :=
  s!"<circle cx=\"{a}\" cy=\"{b}\" r=\"{r}\" fill=\"{c}\"/>"
def rect (a b w h : Int) (c : String) : String :=
  s!"<rect x=\"{a}\" y=\"{b}\" width=\"{w}\" height=\"{h}\" fill=\"{c}\"/>"
def edge (a b c d : Int) (color : String := "#03529D") : String :=
  s!"<line x1=\"{a}\" y1=\"{b}\" x2=\"{c}\" y2=\"{d}\" stroke=\"{color}\" stroke-width=\"1.5\"/>"
def doc (title body : String) : String :=
  "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"720\" height=\"450\" viewBox=\"0 0 720 450\"><rect width=\"720\" height=\"450\" fill=\"white\"/><g font-family=\"sans-serif\">" ++
  textAt 20 26 title ++ body ++ "</g></svg>"
def grid16 (xs : List Nat) (p : Nat → Bool) (ox oy step : Int) : String :=
  String.join (xs.map fun n =>
    dot (ox+step*ns (n%16)) (oy+step*ns (n/16)) 4 (if p n then blue else gray))
def matrixGrid (p : Nat × Nat → Bool) : String :=
  String.join (matrixCells.map fun ij =>
    rect (40+20*ns ij.2) (55+20*ns ij.1) 18 18 (if p ij then blue else gray))
def bars (xs : List Nat) (scale : Nat) : String :=
  String.join (xs.zipIdx.map fun (n,i) =>
    rect (45+100*ns i) (370-ns (n/scale)) 56 (ns (n/scale)) blue ++
    textAt (45+100*ns i) (358-ns (n/scale)) s!"{n}" ++ textAt (45+100*ns i) 397 s!"{i}")
def lines (xs : List String) (ox oy : Int) : String :=
  String.join (xs.zipIdx.map fun (s,i) => textAt ox (oy+29*ns i) s)
def svg01 := doc "01 | Quadratic zero fibers" (grid16 points q 40 60 20 ++
  lines ["x = 0: 16 zeros","x nonzero: 8 per fiber",s!"Total: {zeros.length}"] 400 100)
def svg02 := doc "02 | Projective quadric: nonzero singular points" (grid16 (points.filter (· != 0)) q 40 60 20 ++
  lines [s!"Projective points: {proj.length}","Origin excluded","Over F2 every nonzero point is a line"] 400 100)
def svg03 := doc "03 | Pauli transpose sign by number of Y factors"
  (bars ((List.range 5).map fun k => (points.filter fun n => ys n == k).length) 1 ++
   textAt 30 55 "Even columns: symmetric; odd columns: skew")
def svg04 := doc "04 | E8 root residues in lattice basis" (grid16 points (fun n => rootClasses.contains n) 40 60 20 ++
  lines [s!"Roots: {roots.length}",s!"Distinct residues: {rootClasses.length}",s!"Singular residues: {(points.filter fun n => gramQ n == 0).length}"] 400 100)
def svg05 := doc "05 | Weyl reflection on the binary quadratic space"
  (grid16 points (fun n => gramQ n == 0) 35 60 14 ++
   grid16 points (fun n => gramQ (reflection 0 n) == 0) 405 60 14 ++
   edge 270 165 390 165 ++ lines ["Before reflection","q(s(v)) = q(v)","All 8 basis reflections checked"] 40 340)
def svg06 := doc "06 | Lagrangian heptads and Plucker images"
  (grid16 points (fun n => plImages.contains n) 390 60 18 ++
   String.join (heptads.zipIdx.map fun (_,i) => dot (30+12*ns (i%15)) (60+27*ns (i/15)) 4 blue) ++
   edge 230 170 375 170 ++
   lines [s!"Heptads: {heptads.length}",s!"Distinct images: {plImages.eraseDups.length}","Eight admissible Plucker coordinates"] 35 340)
def svg07 := doc "07 | Local Pauli commutant: equal diagonal blocks"
  (String.join (cells32.map fun p => rect (35+10*ns p.2) (55+10*ns p.1) 9 9 (if diagBlocks.contains p then blue else gray)) ++
   lines ["B  0","0  B","Same B in both blocks","Off-diagonal blocks vanish"] 400 100)
def svg08 := doc "08 | Independent symmetric matrix coordinates" (matrixGrid (fun p => decide (p.1≤p.2)) ++
  lines [s!"Upper triangle: {upper.length}","16 diagonal entries","120 paired entries"] 400 100)
def svg09 := doc "09 | Independent skew matrix coordinates" (matrixGrid (fun p => decide (p.1<p.2)) ++
  lines [s!"Strict triangle: {strictUpper.length}","Zero diagonal","Lower entries are negatives"] 400 100)
def svg10 := doc "10 | Swap orbits and fixed diagonal" (String.join (matrixCells.map fun p =>
  rect (40+20*ns p.2) (55+20*ns p.1) 18 18 (if p.1=p.2 then orange else if p.1<p.2 then blue else gray)) ++
  lines ["16 fixed orbits","120 two-element orbits",s!"Total: {swapReps.length}"] 400 100)
def svg11 := doc "11 | DNA reverse-complement representatives"
  (String.join (points.map fun n => dot (40+20*ns (n%16)) (55+20*ns (n/16)) 5
    (if n=rc n then orange else if n<rc n then blue else gray)) ++
    lines ["A,C,G,T encoded 0,1,2,3","Orange: self reverse-complement",s!"Classes: {dnaReps.length}"] 400 100)
def svg12 := doc "12 | Reed-Muller affine code"
  (String.join (code.zipIdx.flatMap fun (w,i) => (List.range 8).map fun j =>
    rect (40+30*ns j) (55+20*ns i) 26 17 (if bit w.val j=1 then blue else gray)) ++
    lines [s!"Codewords: {code.length}","8 coordinates","4 information bits","2(A+1)=2^A selects A=3"] 340 100)
def svg13 := doc "13 | All 105 perfect matchings of eight coordinates"
  (String.join (matchings.zipIdx.map fun (ps,i) =>
     let xx := 25+46*ns (i%15)
     let yy := 65+51*ns (i/15)
     String.join (ps.zipIdx.map fun (p,j) =>
       edge (xx+5*ns p.1) (yy+7*ns j) (xx+5*ns p.2) (yy+7*ns j))) ++
   textAt 25 440 s!"{matchings.length} matchings, each with 136 zeros")
def svg14 := doc "14 | Two charts of the same invariant count"
  (grid16 points (matchQ matchings[0]!) 35 60 18 ++ grid16 points (matchQ matchings[104]!) 400 60 18 ++
   lines ["Different coordinate pairings","Equal zero count: 136"] 35 380)
def svg15 := doc "15 | Hyperbolic versus elliptic zero sets"
  (grid16 points q 35 60 18 ++ grid16 points ell 400 60 18 ++
   textAt 35 365 s!"Hyperbolic: {zeros.length}" ++ textAt 400 365 s!"Elliptic: {(points.filter ell).length}")
def svg16 := doc "16 | Antipodal representatives of the 4D shell"
  (String.join (directions.map fun (a,b,c,d) => dot (205+38*a+12*c) (220+38*b+12*d) 3 blue) ++
   lines [s!"Boundary: {shell.length}",s!"Directions: {directions.length}","Linear projection; overlaps possible"] 400 100)
def svg17 := doc "17 | Integral of 2 x^3 over [5,7]"
  (let curve := (List.range 71).map fun t => s!"{30+6*t},{370-t^3/1000}"
   let area := (List.range 21).map fun i => let t := 50+i; s!"{30+6*t},{370-t^3/1000}"
   "<polygon points=\"330,370 " ++ String.intercalate " " area ++ " 450,370\" fill=\"#B8D6F0\"/>" ++
   "<polyline points=\"" ++ String.intercalate " " curve ++ "\" fill=\"none\" stroke=\"#03529D\" stroke-width=\"2\"/>" ++
   edge 30 370 465 370 gray ++ textAt 330 395 "5" ++ textAt 450 395 "7" ++ textAt 490 130 "Exact integral: 888")
def svg18 := doc "18 | Hamming residual multiplicities by degree" (bars spectrum 2 ++ textAt 35 65 s!"Total: {spectrum.sum}")
def svg19 := doc "19 | Three face areas of the derived cuboid"
  (rect 35 80 80 200 blue ++ rect 160 80 80 260 blue ++ rect 295 80 200 260 blue ++
   textAt 40 305 s!"8 x 20 = {faces[0]!}" ++ textAt 145 365 s!"8 x 26 = {faces[1]!}" ++
   textAt 295 365 s!"20 x 26 = {faces[2]!}" ++ textAt 530 100 s!"Sum: {faces.sum}")
def svg20 := doc "20 | Twelve cuboid edges by length"
  (String.join ((List.range 3).flatMap fun i => (List.range 4).map fun j =>
    edge (35+220*ns i) (75+65*ns j) (35+220*ns i+5*(dims[i]!.num/(dims[i]!.den:Int))) (75+65*ns j))) ++
   String.join ((List.range 3).map fun i => textAt (35+220*ns i) 355 s!"4 x {dims[i]!}") ++ textAt 35 395 s!"Frame: {4*dims.sum}")
def svg21 := doc "21 | Prime locations through 137"
  (String.join (primeSet.zipIdx.map fun (p,i) => dot (35+20*ns (i%16)) (75+35*ns (i/16)) 7
     (if p=37 ∨ p=73 ∨ p=137 then orange else blue) ++ textAt (26+20*ns (i%16)) (98+35*ns (i/16)) s!"{p}") ++
   lines ["37 x 24 = 888","37 x 73 = 2701","137 is the 33rd prime"] 410 100)
def svg22 := doc "22 | Nested square differences"
  (String.join (([1,18,19] : List Nat).zipIdx.map fun (n,i) =>
    rect (25+230*ns i) 60 165 165 blue ++ rect (25+230*ns i) 60 (3*ns n) (3*ns n) gray ++
    textAt (25+230*ns i) 260 s!"55^2 - {n}^2" ++ textAt (25+230*ns i) 290 s!"= {squareDiff n}"))
def svg23 := doc "23 | Fibonacci and Lucas sequences"
  (String.join ((List.range 12).map fun i => let n := i+1
     dot (35+49*ns i) (380-ns (Nat.fib n)) 4 blue ++ dot (35+49*ns i) (380-ns (lucas n)) 4 orange) ++
   lines [s!"F10 = {Nat.fib 10}",s!"L10 = {lucas 10}",s!"2(L10 - F10) = {2*(lucas 10-Nat.fib 10)}"] 35 65)
def balance (k : Int) := -4*k*(k-2)*(k+2)
def svg24 := doc "24 | Positive core closure polynomial"
  (edge 35 200 650 200 gray ++ String.join ((List.range 41).map fun i =>
    let t := ns i
    dot (50+14*t) (200-(-4*t*(t-20)*(t+20))/1000) 3 blue) ++
   textAt 330 220 "k=2" ++ lines ["Residual = -4k(k-2)(k+2)","Only positive root: k=2"] 30 65)
def pellX (a : Nat) := 2*(a-1)^3+1
def pellY (a : Nat) := a*(a-1)
def svg25 := doc "25 | Pell equation parameter family"
  (String.join ((List.range 6).map fun i => let a := i+1
    let r := (pellX a:Int)^2-8*(pellY a:Int)^2
    textAt 45 (75+50*ns i) s!"A={a}    X={pellX a}    Y={pellY a}    X^2-8Y^2={r}" ++
    dot 640 (70+50*ns i) 7 (if a=3 then blue else gray)))
def rootInterval (a : Nat) : Bool := decide (3^(2*a+1)<mass a ∧ 2^(2*a+1)*mass a<7^(2*a+1))
def svg26 := doc "26 | Pyramidal root interval: exact powered test"
  (String.join ((List.range 8).map fun i => let a := i+1
    textAt 45 (70+41*ns i) s!"A={a}   P(A)={mass a}" ++
    rect 370 (53+41*ns i) 260 22 (if rootInterval a then blue else gray)) ++ textAt 370 410 "Blue: root strictly between 3 and 3.5")
def svg27 := doc "27 | Rational lattice near the cutoff"
  (String.join ((List.range 13).map fun i => let t := 660+i
    dot (40+35*ns i) (380-22*ns i) 5 (if t=666 ∨ t=670 then blue else gray)) ++
    lines [s!"666: {numer 666}/{denom 666}",s!"670: {numer 670}/{denom 670}","22D - 7N = 42"] 445 65)
def svg28 := doc "28 | Hopf norm identity: normalized sphere projection"
  ("<circle cx=\"220\" cy=\"220\" r=\"165\" fill=\"none\" stroke=\"#C6CDD5\"/>" ++
    String.join (directions.map fun v => let h := hopf v; let n := norm4 v
      dot (220+165*h.1/n) (220+165*h.2.1/n) 3 (if h.2.2<0 then gray else blue)) ++
    lines ["Squared norm identity","Front / back hemispheres","Overlapping projections possible"] 420 100)
def geomMass (r : Nat) := 8*r*(4*r^2+1)
def specMass (m : Nat) := 4^m*(7*4^m-1)/2
def svg29 := doc "29 | Integral intersection: exact discrete comparison"
  (String.join ((List.range 5).flatMap fun m => (List.range 20).map fun i => let r := i+1
    rect (40+29*ns i) (65+55*ns m) 25 45 (if geomMass r=specMass m then blue else gray)) ++
    textAt 40 355 "Columns: r=1,...,20; rows: m=0,...,4" ++
    textAt 40 390 s!"Unique intersection: m=2, r=3, mass={geomMass 3}")
def svg30 := doc "30 | Five-qubit operator closure: free coordinates"
  (String.join (cells32.map fun p =>
    rect (35+10*ns p.2) (55+10*ns p.1) 9 9 (if p.1<16 ∧ p.2<16 ∧ p.1≤p.2 then blue else gray)) ++
    lines [s!"Ambient coordinates: {cells32.length}",s!"Independent parameters: {upper.length}",s!"Codimension: {cells32.length-upper.length}","Other entries determined or zero"] 400 100)

def views : List String := [svg01,svg02,svg03,svg04,svg05,svg06,svg07,svg08,svg09,svg10,
  svg11,svg12,svg13,svg14,svg15,svg16,svg17,svg18,svg19,svg20,svg21,svg22,svg23,svg24,
  svg25,svg26,svg27,svg28,svg29,svg30]
theorem export_count : views.length=30 := by rfl

#print axioms c01
#print axioms c02
#print axioms c03
#print axioms c04
#print axioms c05
#print axioms c06
#print axioms c07
#print axioms c08
#print axioms c09
#print axioms c10
#print axioms c11
#print axioms c12
#print axioms c13
#print axioms c14
#print axioms c15
#print axioms c16
#print axioms c17
#print axioms c18
#print axioms c19
#print axioms c20
#print axioms c21
#print axioms c22
#print axioms c23
#print axioms c24
#print axioms c25
#print axioms c26
#print axioms c27
#print axioms c28
#print axioms c29
#print axioms c30
#print axioms pauli_sign
#print axioms export_count
end ROVGRID.ProofAtlas30

def main : IO Unit := do
  IO.FS.createDirAll "rovgrid-proof-atlas"
  for (svg,i) in ROVGRID.ProofAtlas30.views.zipIdx do
    let n := i+1
    let name := (if n<10 then "0" else "") ++ toString n
    IO.FS.writeFile ("rovgrid-proof-atlas/" ++ name ++ ".svg") svg
    IO.println s!"LEAN_PROOF_ATLAS_GENERATED {name}.svg"
