import Lean
namespace ROVGRID.MomentCore
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem square_residue (x : Int) : (x*x)%2=x%2 := by
  rw [Int.mul_emod]
  have h : x%2=0 ∨ x%2=1 := by omega
  rcases h with h|h <;> rw [h] <;> decide

theorem cube_residue (x : Int) : (x*x*x)%6=x%6 := by
  rw [Int.mul_emod (x*x) x 6, Int.mul_emod x x 6]
  have h : x%6=0 ∨ x%6=1 ∨ x%6=2 ∨ x%6=3 ∨ x%6=4 ∨ x%6=5 := by omega
  rcases h with h|h|h|h|h|h <;> rw [h] <;> decide

def P1 (xs : List Int) : Int := xs.sum
def P2 (xs : List Int) : Int := (xs.map fun x => x*x).sum
def P3 (xs : List Int) : Int := (xs.map fun x => x*x*x).sum

theorem list_square_residue (xs : List Int) : P2 xs % 2 = P1 xs % 2 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [P1,P2,List.map_cons,List.sum_cons] at *
    rw [Int.add_emod (x*x), Int.add_emod x, square_residue, ih]

theorem list_cube_residue (xs : List Int) : P3 xs % 6 = P1 xs % 6 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [P1,P3,List.map_cons,List.sum_cons] at *
    rw [Int.add_emod (x*x*x), Int.add_emod x, cube_residue, ih]

theorem universal_moment_congruence (xs ys : List Int) :
    (P2 xs-P2 ys)%2=(P1 xs-P1 ys)%2 ∧
    (P3 xs-P3 ys)%6=(P1 xs-P1 ys)%6 := by
  constructor
  · rw [Int.sub_emod (P2 xs), Int.sub_emod (P1 xs), list_square_residue, list_square_residue]
  · rw [Int.sub_emod (P3 xs), Int.sub_emod (P1 xs), list_cube_residue, list_cube_residue]

-- Integer multiplicity differences; nonnegative histograms follow by taking
-- coordinatewise positive and negative parts. Length is not fixed in advance.
theorem signed_lattice_surjective (u v : Int) :
    ∃ a b c d : Int,
      a+b+c+d=0 ∧ b+2*c+3*d=0 ∧
      b+4*c+9*d=2*u ∧ b+8*c+27*d=6*v := by
  refine ⟨2*u-v,3*v-5*u,4*u-3*v,v-u,?_,?_,?_,?_⟩ <;> omega

def F1000 (n : Nat) := if n=0 then 0 else 1+(n-1)%999

theorem fold_residue (n : Nat) : F1000 n % 999 = n%999 := by
  unfold F1000
  split <;> omega

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*factorial n

theorem fold_kernel_factors :
    (List.range 10).map (fun i => Nat.gcd (factorial i) 999) =
      [1,1,1,3,3,3,9,9,9,27] := by decide +kernel

theorem fold_kernel_product :
    ((List.range 10).map (fun i => Nat.gcd (factorial i) 999)).foldl (·*·) 1=531441 := by decide +kernel

theorem mod37_factorial_invertible :
    ∀ i : Fin 15, Nat.gcd (factorial i.val) 37=1 := by decide +kernel

def histogram : List Nat := [57,203,383,525,532,408,273,139,45,27,10,4,0,1,1]
def alternative : List Nat := [58,199,389,521,533,408,273,139,45,27,10,4,0,1,1]
def moment (h : List Nat) (k : Nat) : Nat :=
    (h.zipIdx.map fun p => p.1 * p.2^k).sum

theorem published_moments :
    (List.range 15).map (moment histogram) =
      [2608,10097,48727,272123,1714603,12041027,93639787,802306403,
       7523816923,76504715747,833669342347,9612946957283,115890700870843,
       1445617848272867,18502270018169707] := by decide +kernel

theorem low_moment_control :
    (List.range 4).map (moment alternative)=(List.range 4).map (moment histogram) ∧
    moment alternative 4=moment histogram 4+24 ∧ histogram ≠ alternative := by decide +kernel

theorem published_residues :
    histogram.map (·%37) = [20,18,13,7,14,1,14,28,8,27,10,4,0,1,1] := by decide +kernel

#print axioms square_residue
#print axioms cube_residue
#print axioms list_square_residue
#print axioms list_cube_residue
#print axioms universal_moment_congruence
#print axioms signed_lattice_surjective
#print axioms fold_residue
#print axioms fold_kernel_factors
#print axioms fold_kernel_product
#print axioms mod37_factorial_invertible
#print axioms published_moments
#print axioms low_moment_control
#print axioms published_residues
end ROVGRID.MomentCore
