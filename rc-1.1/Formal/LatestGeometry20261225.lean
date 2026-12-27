import Std

/- Source: rg_work/LatestGeometry.lean -/
section
/- ROVGRID, 25 December 2026. New formal continuation.
   The polynomial address budget is derived from the lattice argument in the
   written proof; the full Hermite lower bound is not claimed by these lemmas.
   This module proves the algebraic bridge and exact geometry of several
   recent constructions. -/
namespace ROVGRID.LatestGeometry
open Lean.Grind
set_option maxHeartbeats 2000000

def delta (r : Int) := r*(r-3)
def hex (r : Int) := 3*r*r+3*r+1
def inner (r : Int) := 3*r*r-3*r+1
def boundary (r : Int) := 6*r
def star (r : Int) := 2*hex r-1
def codeBudget (r : Int) := 7*r*r+5*r+1

theorem balance_factor (r : Int) : inner r-1-boundary r = 3*delta r := by
  unfold inner boundary delta
  grind

theorem star_gap (r : Int) : codeBudget r-star r = r*(r-1) := by
  unfold codeBudget star hex
  grind

theorem gap_factor (r : Int) : codeBudget r-star r-6=(r-3)*(r+2) := by
  unfold codeBudget star hex
  grind

theorem gap_select (r : Int) (hr : 0<r) : codeBudget r-star r=6 ↔ r=3 := by
  constructor
  · intro h
    have hz : (r-3)*(r+2)=0 := by rw [← gap_factor,h]; decide
    rcases Int.mul_eq_zero.mp hz with h1 | h2 <;> omega
  · intro h
    subst r
    decide

theorem balance_select (r : Int) (hr : 0<r) : inner r-1=boundary r ↔ r=3 := by
  constructor
  · intro h
    have hf := balance_factor r
    have hz : r*(r-3)=0 := by unfold delta at hf; omega
    rcases Int.mul_eq_zero.mp hz with h1 | h2 <;> omega
  · intro h
    subst r
    decide

theorem same_selection (r : Int) (hr : 0<r) :
    (inner r-1=boundary r) ↔ (codeBudget r-star r=6) := by
  rw [balance_select r hr,gap_select r hr]

-- The source geometry, with no array enumeration.
def Hex (r x y : Int) : Prop := -r≤x ∧ x≤r ∧ -r≤y ∧ y≤r ∧ -r≤x+y ∧ x+y≤r

theorem axial_contact (r x y : Int) (hr : 0≤r) :
    Hex r x y ∧ Hex r (x-2*r) y ↔ x=r ∧ y=0 := by
  unfold Hex
  omega

theorem diagonal_contact (r x y : Int) (hr : 0≤r) :
    Hex r x y ∧ Hex r (x-r) (y-r) ↔ x+y=r ∧ 0≤x ∧ 0≤y := by
  unfold Hex
  omega

-- Closure of the two disks. The angle condition requires all U corners
-- (four incident triangles) to pair with L corners (one incident triangle).
-- The finite-injection step is represented by its two cardinal inequalities.
theorem equal_star_sizes (k l n m : Int) (hk : 0<k)
    (hkl : k≤l) (hlk : l≤k) (hperim : k*n=l*m) : k=l ∧ n=m := by
  have he : l=k := by omega
  subst l
  constructor
  · rfl
  · have hz : k*(n-m)=0 := by grind
    rcases Int.mul_eq_zero.mp hz with h1 | h2 <;> omega

theorem seam_corner_choice (a : Int) (ha : a=1 ∨ a=3 ∨ a=4) (h : 4+a≤6) : a=1 := by omega

theorem unique_overlap (u v : Nat) (hu : u≤4) (hv : v≤4)
    (h : 2^u+2^v=8) : u=2 ∧ v=2 := by
  have h1 : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 := by omega
  have h2 : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 := by omega
  rcases h1 with h1|h1|h1|h1|h1 <;> rcases h2 with h2|h2|h2|h2|h2 <;> subst u <;> subst v <;> simp_all

-- Exact modular address count of the selected 73-point star.
def starPoint (x y : Int) : Bool :=
  decide ((-3≤x ∧ -3≤y ∧ -3≤-x-y) ∨ (x≤3 ∧ y≤3 ∧ -x-y≤3))
def pts : List (Int×Int) :=
  ((List.range 13).flatMap (fun x => (List.range 13).map (fun y => ((Int.ofNat x)-6,(Int.ofNat y)-6)))).filter (fun p => starPoint p.1 p.2)
def addr (p : Int×Int) : Int := (p.1-23*p.2)%79
def holes : List Nat := (List.range 79).filter (fun k => !(pts.map addr).contains (Int.ofNat k))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem concrete_star_addresses : pts.length=73 ∧ (pts.map addr).Nodup ∧ holes=[18,19,37,42,60,61] := by decide +kernel

theorem selected_outputs (r : Int) (hr : 0<r) (h : codeBudget r-star r=6) :
    r=3 ∧ hex r=37 ∧ star r=73 ∧ codeBudget r=79 ∧
    (r-1)^3=8 ∧ r*(r-1)=6 ∧ (r+1)^5=1024 ∧
    ((r+1)^5-(2*(r-1)^3)*(2*(r-1)^3+1)/2)=888 := by
  have he := (gap_select r hr).mp h
  subst r
  decide

#print axioms gap_select
#print axioms same_selection
#print axioms axial_contact
#print axioms diagonal_contact
#print axioms equal_star_sizes
#print axioms unique_overlap
#print axioms concrete_star_addresses
#print axioms selected_outputs
end ROVGRID.LatestGeometry
end
