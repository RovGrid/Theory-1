import Mathlib

/- ROVGRID_BooleanDistinction | Theory-1 | 0069dcf796026b29b54115be67eb3cbdb5ef85bf | ROVGRID_BooleanDistinction.lean | historical check 49104890823 -/
section
/-! ROVGRID: Minimal Boolean Distinction.
The finite certificates below verify a concrete construction, not a
derivation of physical reality. The global degree lower bound uses
the classical Reed–Muller weight-gap theorem (see accompanying note). -/
namespace ROVGRID.BooleanDistinction
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def states : List ℕ := List.range (2^10)

-- Coordinates 0,...,9 encode ten binary distinctions.
def pairBit (x i j : ℕ) : Bool := x.testBit i && x.testBit j

def quadratic (x : ℕ) : Bool :=
  !(((pairBit x 2 3 != pairBit x 4 5) != pairBit x 6 7) != pairBit x 8 9)

def distinction (x : ℕ) : Bool :=
  !(x.testBit 0) && !(x.testBit 1) && quadratic x

-- Square-free algebraic normal form over F₂, encoded by masks.
def masks : List ℕ :=
  [0,1,2,3,12,13,14,15,48,49,50,51,192,193,194,195,768,769,770,771]

def monomial (m x : ℕ) : Bool :=
  (List.range 10).all (fun i => !(m.testBit i) || x.testBit i)

def anf (x : ℕ) : Bool :=
  masks.foldl (fun acc m => acc != monomial m x) false

def monomialDegree (m : ℕ) : ℕ :=
  ((List.range 10).filter (fun i => m.testBit i)).length

theorem state_count : states.length = 1024 := by decide +kernel

theorem support_count : (states.filter distinction).length = 136 := by decide +kernel

theorem complement_count :
    (states.filter (fun x => !distinction x)).length = 888 := by decide +kernel

theorem anf_agrees :
    (states.all (fun x => anf x == distinction x)) = true := by decide +kernel

theorem distinct_masks : masks.Nodup := by decide +kernel

theorem masks_in_range : (masks.all (fun m => decide (m < 1024))) = true := by decide +kernel

theorem anf_max_degree :
    (masks.map monomialDegree).foldl max 0 = 4 := by decide +kernel

theorem counts_closed :
    (states.filter distinction).length +
      (states.filter (fun x => !distinction x)).length = 1024 := by
  rw [support_count, complement_count]

-- Arithmetic corollary of the externally established RM(3,10) weight gap.
-- This does NOT formalize the general Reed–Muller weight-gap theorem.
theorem degree_three_gap_arithmetic (w : ℕ)
    (h : w = 0 ∨ w = 128 ∨ 192 ≤ w) : w ≠ 136 := by omega

#print axioms state_count
#print axioms support_count
#print axioms complement_count
#print axioms anf_agrees
#print axioms distinct_masks
#print axioms masks_in_range
#print axioms anf_max_degree
#print axioms counts_closed
#print axioms degree_three_gap_arithmetic
end ROVGRID.BooleanDistinction
end
