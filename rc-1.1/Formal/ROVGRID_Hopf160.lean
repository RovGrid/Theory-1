import Mathlib

/- ROVGRID_Hopf160 | Theory-1 | 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8 | ROVGRID_Hopf160.lean | historical check 49104890823 -/
section
namespace ROVGRID.Hopf160
set_option warningAsError true

-- Nested averaging projections: F (fiber), G (base orbit), J (global).
-- These are abstract ring identities; concrete partitions are enumerated separately.
variable {R : Type*} [Ring R]

theorem difference_projection (f g : R)
    (hf : f*f=f) (hg : g*g=g) (hfg : f*g=g) (hgf : g*f=g) :
    (f-g)*(f-g)=f-g := by
  calc
    (f-g)*(f-g) = f*f-f*g-g*f+g*g := by noncomm_ring
    _ = f-g := by rw [hf,hfg,hgf,hg]; abel

theorem augmented_projection (f g j : R)
    (hf : f*f=f) (hg : g*g=g) (hj : j*j=j)
    (hfg : f*g=g) (hgf : g*f=g)
    (hfj : f*j=j) (hgj : g*j=j)
    (hjf : j*f=j) (hjg : j*g=j) :
    (f-g+j)*(f-g+j)=f-g+j := by
  have hp := difference_projection f g hf hg hfg hgf
  have hpj : (f-g)*j=0 := by rw [sub_mul,hfj,hgj,sub_self]
  have hjp : j*(f-g)=0 := by rw [mul_sub,hjf,hjg,sub_self]
  calc
    (f-g+j)*(f-g+j) = (f-g)*(f-g)+(f-g)*j+j*(f-g)+j*j := by noncomm_ring
    _ = f-g+j := by rw [hp,hpj,hjp,hj]; abel

theorem nested_difference (f g j : R) :
    (f-g+j)-(f-g)=j := by abel

-- Numerical ranks follow from the specified nested partitions.
theorem rank_arithmetic :
    (8+8+8+16 : ℕ)=40 ∧ (4*40 : ℕ)=160 ∧
    (40-4 : ℕ)=36 ∧ (40-4+1 : ℕ)=37 := by decide

theorem trace_ratios :
    (36:ℚ)/160=9/40 ∧ (37:ℚ)/160-36/160=1/160 := by norm_num

-- A coordinate subset invariant under all base-orbit permutations
-- and containing whole fibers cannot realize either proposed rank.
theorem whole_orbit_obstruction (a b : ℕ) :
    32*a+64*b ≠ 36 ∧ 32*a+64*b ≠ 37 := by omega

#print axioms difference_projection
#print axioms augmented_projection
#print axioms nested_difference
#print axioms rank_arithmetic
#print axioms trace_ratios
#print axioms whole_orbit_obstruction


theorem hopf160_polynomial :
    (25600 : ℚ)*(36/160)^2-11680*(36/160)+1332=0 ∧
    (25600 : ℚ)*(37/160)^2-11680*(37/160)+1332=0 := by
  norm_num

theorem hopf160_roots (x : ℚ) :
    25600*x^2-11680*x+1332=0 ↔ x=36/160 ∨ x=37/160 := by
  constructor
  · intro h
    have hm : (160*x-36)*(160*x-37)=0 := by nlinarith
    rcases mul_eq_zero.mp hm with h1 | h2
    · left
      linarith
    · right
      linarith
  · rintro (rfl | rfl) <;> norm_num

theorem hopf160_unique_ranks (r s : ℤ) :
    (s-r=1 ∧ r+s=73 ∧ r*s=1332) ↔ (r=36 ∧ s=37) := by
  constructor
  · rintro ⟨h1,h2,_⟩
    constructor <;> omega
  · rintro ⟨rfl,rfl⟩
    norm_num

-- The four joint blocks J, G-J, F-G, I-F have dimensions 1,3,36,120.
-- A scalar idempotent over Q is necessarily zero or one.
theorem scalar_idempotent (x : ℚ) : x*x=x ↔ x=0 ∨ x=1 := by
  constructor
  · intro h
    have hm : x*(x-1)=0 := by nlinarith
    rcases mul_eq_zero.mp hm with h1 | h2
    · exact Or.inl h1
    · right
      linarith
  · rintro (rfl | rfl) <;> norm_num

def blockRank (a b c d : Bool) : ℕ :=
  (if a then 1 else 0)+(if b then 3 else 0)+
  (if c then 36 else 0)+(if d then 120 else 0)

theorem all_block_ranks (a b c d : Bool) :
    blockRank a b c d ∈
      ([0,1,3,4,36,37,39,40,120,121,123,124,156,157,159,160] : List ℕ) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem block_ranks_below_41 (a b c d : Bool) :
    blockRank a b c d ≤ 40 →
      blockRank a b c d ∈ ([0,1,3,4,36,37,39,40] : List ℕ) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

#print axioms hopf160_polynomial
#print axioms hopf160_roots
#print axioms hopf160_unique_ranks
#print axioms scalar_idempotent
#print axioms all_block_ranks
#print axioms block_ranks_below_41

end ROVGRID.Hopf160
end
