import Mathlib
import ROVGRID_AffineCubeE8

/- ROVGRID_ParityLock | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_ParityLock.lean | historical check 49104890823 -/
section
/-! Parity lock for the constructed affine-code Gram matrix.
The specific quadratic form, not self-duality alone, selects plus type.
All finite certificates are checked using kernel reduction. -/
namespace ROVGRID.ParityLock
open BigOperators
open ROVGRID.AffineCubeE8
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- The norm divided by two, reduced modulo two, in the existing
-- integral Gram basis (coordinates represented by bits).
def gramQ (x : ℕ) : ℤ :=
  ((∑ i : Fin 8, (G i i / 2) * (bit x i.val : ℤ)) +
    ∑ i : Fin 8, ∑ j : Fin 8,
      if i < j then G i j * (bit x i.val : ℤ) * (bit x j.val : ℤ)
      else 0) % 2

def hyperbolic (x : ℕ) : ℤ :=
  ((bit x 0 : ℤ)*bit x 4 + (bit x 1 : ℤ)*bit x 5 +
   (bit x 2 : ℤ)*bit x 6 + (bit x 3 : ℤ)*bit x 7) % 2

-- One anisotropic plane and three hyperbolic planes.
def elliptic (x : ℕ) : ℤ :=
  (hyperbolic x + (bit x 0 : ℤ) + bit x 4) % 2

-- This is an affine complement, not a quadratic form at the origin.
def complement (x : ℕ) : ℤ := 1 - hyperbolic x

def columns : List ℕ := [7,24,124,188,11,36,125,194]
def basisMap (x : ℕ) : ℕ :=
  (List.range 8).foldl
    (fun acc i => Nat.xor acc (if bit x i = 1 then columns[i]! else 0)) 0

def points : List ℕ := List.range 256

theorem basis_bijective_certificate :
    (points.map basisMap).Nodup ∧
    (points.map basisMap).all (fun x => decide (x < 256)) = true := by
  decide +kernel

theorem gram_hyperbolic_isometry :
    ∀ x : Fin 256, gramQ (basisMap x.val) = hyperbolic x.val := by
  decide +kernel

theorem hyperbolic_zero_count :
    (points.filter (fun x => gramQ x == 0)).length = 136 ∧
    (points.filter (fun x => hyperbolic x == 0)).length = 136 := by
  decide +kernel

theorem elliptic_zero_count :
    (points.filter (fun x => elliptic x == 0)).length = 120 := by
  decide +kernel

theorem origin_values :
    gramQ 0 = 0 ∧ hyperbolic 0 = 0 ∧ elliptic 0 = 0 ∧ complement 0 = 1 := by
  decide +kernel

theorem hyperbolic_singular_witness :
    ((List.range 16).all (fun x => hyperbolic x == 0)) = true := by
  decide +kernel

theorem elliptic_singular_witness :
    ((List.range 8).all (fun x => elliptic (2*x) == 0)) = true := by
  decide +kernel

-- The two extra gate bits are fixed to zero.
def gated (q : ℕ → ℤ) (x : ℕ) : Bool :=
  decide (x / 256 = 0 ∧ q (x % 256) = 0)

theorem gram_partition :
    ((List.range 1024).filter (gated gramQ)).length = 136 ∧
    ((List.range 1024).filter (fun x => !(gated gramQ x))).length = 888 := by
  decide +kernel

theorem elliptic_partition :
    ((List.range 1024).filter (gated elliptic)).length = 120 ∧
    ((List.range 1024).filter (fun x => !(gated elliptic x))).length = 904 := by
  decide +kernel

-- Counterexample: four independent repeated-bit pairs, self-dual
-- under the binary dot product, but not doubly even.
def pairCode : List (Fin 256) :=
  [0,3,12,15,48,51,60,63,192,195,204,207,240,243,252,255]
theorem pair_code_self_dual :
    ∀ x : Fin 256, x ∈ pairCode ↔
      pairCode.all (fun y => dot x y == 0) = true := by
  decide +kernel
theorem pair_code_not_doubly_even :
    (3 : Fin 256) ∈ pairCode ∧ weight (3 : Fin 256) = 2 := by
  decide +kernel

theorem parity_lock :
    (points.filter (fun x => gramQ x == 0)).length = 136 ∧
    ((List.range 1024).filter (gated gramQ)).length = 136 ∧
    ((List.range 1024).filter (fun x => !(gated gramQ x))).length = 888 := by
  exact ⟨hyperbolic_zero_count.1, gram_partition.1, gram_partition.2⟩

#print axioms basis_bijective_certificate
#print axioms gram_hyperbolic_isometry
#print axioms hyperbolic_zero_count
#print axioms elliptic_zero_count
#print axioms origin_values
#print axioms hyperbolic_singular_witness
#print axioms elliptic_singular_witness
#print axioms gram_partition
#print axioms elliptic_partition
#print axioms pair_code_self_dual
#print axioms pair_code_not_doubly_even
#print axioms parity_lock
end ROVGRID.ParityLock
end
