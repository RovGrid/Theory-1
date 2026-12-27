import Mathlib

/- ROVGRID_AffineCubeE8 | Theory-1 | 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8 | ROVGRID_AffineCubeE8.lean | historical check 49104890823 -/
section
namespace ROVGRID.AffineCubeE8
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def source : Nat := 1
def arity : Nat := 3
def binary : Nat := arity - source

def bit (x i : Nat) : Nat := (x / 2^i) % 2
def affine (a : Fin 16) (v : Fin 8) : Nat :=
  (bit a.val 3 + bit a.val 0 * bit v.val 0 +
    bit a.val 1 * bit v.val 1 + bit a.val 2 * bit v.val 2) % 2

def mask (a : Fin 16) : Fin 256 :=
  ⟨(∑ v : Fin 8, affine a v * 2^v.val) % 256, Nat.mod_lt _ (by decide)⟩
def code : List (Fin 256) := (List.finRange 16).map mask
def weight (x : Fin 256) : Nat := ∑ v : Fin 8, bit x.val v.val
def dot (x y : Fin 256) : Nat :=
  (∑ v : Fin 8, bit x.val v.val * bit y.val v.val) % 2
def dual : List (Fin 256) :=
  (List.finRange 256).filter (fun x => code.all (fun y => dot x y == 0))

theorem primitive_sizes : binary ^ arity = 8 ∧ binary ^ (arity + source) = 16 := by decide
theorem affine_injective : Function.Injective mask := by
  change ∀ a b : Fin 16, mask a = mask b → a = b
  decide +kernel
theorem weights :
    (code.filter (fun x => weight x == 0)).length = 1 ∧
    (code.filter (fun x => weight x == 4)).length = 14 ∧
    (code.filter (fun x => weight x == 8)).length = 1 := by decide +kernel
theorem doubly_even : ∀ a : Fin 16, weight (mask a) % 4 = 0 := by decide +kernel
theorem self_dual : ∀ x : Fin 256, x ∈ code ↔ x ∈ dual := by decide +kernel

-- Information coordinates 0,1,2,4 on the affine cube.
-- First four rows: affine functions dual to those coordinates.
-- Last four rows: twice the coordinate vectors at the remaining vertices.
def M : Matrix (Fin 8) (Fin 8) ℤ := fun i j =>
  if i.val = 0 then (((1 + bit j.val 0 + bit j.val 1 + bit j.val 2) % 2 : Nat) : ℤ)
  else if i.val < 4 then ((bit j.val (i.val-1) : Nat) : ℤ)
  else if j.val = ([3,5,6,7] : List Nat)[i.val-4]! then 2 else 0

def G : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j => (∑ k : Fin 8, M i k * M j k) / 2

def Gi : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2,0,0,0,-1,-1,-1,0;
     0,2,0,0,-1,-1,0,-1;
     0,0,2,0,-1,0,-1,-1;
     0,0,0,2,0,-1,-1,-1;
     -1,-1,-1,0,2,1,1,1;
     -1,-1,0,-1,1,2,1,1;
     -1,0,-1,-1,1,1,2,1;
     0,-1,-1,-1,1,1,1,2]

theorem gram_exact : ∀ i j : Fin 8, 2 * G i j = (M * M.transpose) i j := by decide +kernel
theorem gram_symmetric : ∀ i j : Fin 8, G i j = G j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem gram_diagonal : ∀ i : Fin 8, G i i = 2 := by decide +kernel
theorem inverse_certificate : ∀ i j : Fin 8, (G * Gi) i j = (1 : Matrix (Fin 8) (Fin 8) ℤ) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem unimodular_certificate : ∃ z : ℤ, G.det * z = 1 := by
  refine ⟨Gi.det, ?_⟩
  have h : G * Gi = 1 := by
    ext i j
    exact inverse_certificate i j
  rw [← Matrix.det_mul, h, Matrix.det_one]

-- Positivity certificate: an explicit rational LDL^T decomposition.
def L : Matrix (Fin 8) (Fin 8) ℚ :=
  !![1,0,0,0,0,0,0,0;
     1/2,1,0,0,0,0,0,0;
     1/2,1/3,1,0,0,0,0,0;
     1/2,1/3,1/4,1,0,0,0,0;
     1/2,1/3,1/4,-3/5,1,0,0,0;
     1/2,1/3,-1/2,2/5,-1/4,1,0,0;
     1/2,-1/3,1/2,2/5,-1/4,-1/3,1,0;
     0,2/3,1/2,2/5,-1/4,-1/3,-1/2,1]
def diag : Fin 8 → ℚ := ![2,3/2,4/3,5/4,4/5,3/4,2/3,1/2]
def Gq : Matrix (Fin 8) (Fin 8) ℚ := fun i j => G i j

theorem ldl_certificate : ∀ i j : Fin 8,
    Gq i j = (L * Matrix.diagonal diag * L.transpose) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem diagonal_positive : ∀ i : Fin 8, 0 < diag i := by decide +kernel
theorem lower_unit : ∀ i j : Fin 8, i < j → L i j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
theorem lower_diag : ∀ i : Fin 8, L i i = 1 := by decide +kernel

-- The dimension-selection statement uses only the explicit self-duality
-- dimension constraint for the affine-code family, not all possible codes.
theorem exponential_strict (d : Nat) (hd : 4 ≤ d) : 2*(d+1) < 2^d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : 4 ≤ d
    · have hh := ih h
      rw [pow_succ]
      omega
    · have he : d = 3 := by omega
      subst d
      decide

theorem affine_dimension_lock (d : Nat) : (2*(d+1) = 2^d) ↔ d = 3 := by
  by_cases h : d < 4
  · interval_cases d <;> decide
  · have hh := exponential_strict d (by omega)
    omega

theorem root_count_from_weights :
    2 * 8 + (code.filter (fun x => weight x == 4)).length * 2^4 = 240 := by
  rw [weights.2.1]
  decide

#print axioms primitive_sizes
#print axioms affine_injective
#print axioms weights
#print axioms doubly_even
#print axioms self_dual
#print axioms gram_exact
#print axioms gram_symmetric
#print axioms gram_diagonal
#print axioms inverse_certificate
#print axioms unimodular_certificate
#print axioms ldl_certificate
#print axioms diagonal_positive
#print axioms lower_unit
#print axioms lower_diag
#print axioms affine_dimension_lock
#print axioms root_count_from_weights
end ROVGRID.AffineCubeE8
end
