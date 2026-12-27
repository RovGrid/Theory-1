import Mathlib
import ROVGRID_AffineCubeE8
import ROVGRID_GeometricInvariance
import ROVGRID_IntegralCanalization
import ROVGRID_MinimalKernel
import ROVGRID_DynamicClosure

/- ProofAtlas30Math | Lab | 5567776739195e6895b5a93bb3cac5a770233ed8 | ROVGRID_ProofAtlas30.lean | historical check 50049710178 -/
section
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
theorem c19 : dims=[8,20,26] ∧ faces=[160,208,520] ∧ faces.sum=888 := by
  norm_num [dims, faces, ROVGRID.DynamicClosure.x, ROVGRID.DynamicClosure.z]
theorem c20 : 4*dims.sum=216 := by
  norm_num [dims, ROVGRID.DynamicClosure.x, ROVGRID.DynamicClosure.z]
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
    ((3:Nat)^(2*a+1) < mass a ∧ 2^(2*a+1)*mass a < 7^(2*a+1)) ↔ a=3 :=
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
end ROVGRID.ProofAtlas30
end
