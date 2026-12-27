import Mathlib

/- Current official source: 936671ba42362f6bb5fd371348974a589090a407 -/
section
namespace ROVGRID.E8Fingerprint
set_option warningAsError true

abbrev V := BitVec 8
def b (x : V) (i : Nat) : V := (x >>> i) &&& 1
def qE (x : V) : V :=
  b x 0 ^^^ b x 1 ^^^ b x 2 ^^^ b x 3 ^^^
  b x 4 ^^^ b x 5 ^^^ b x 6 ^^^ b x 7 ^^^
  (b x 0 &&& b x 1) ^^^ (b x 1 &&& b x 2) ^^^
  (b x 2 &&& b x 3) ^^^ (b x 3 &&& b x 4) ^^^
  (b x 4 &&& b x 5) ^^^ (b x 5 &&& b x 6) ^^^
  (b x 2 &&& b x 7)
def qGrid (x : V) : V :=
  (b x 0 &&& b x 4) ^^^ (b x 1 &&& b x 5) ^^^
  (b x 2 &&& b x 6) ^^^ (b x 3 &&& b x 7)
def chooseCol (x : V) (i : Nat) (c : V) : V :=
  if b x i = 1 then c else 0
def phi (x : V) : V :=
  chooseCol x 0 5 ^^^ chooseCol x 1 18 ^^^
  chooseCol x 2 33 ^^^ chooseCol x 3 85 ^^^
  chooseCol x 4 9 ^^^ chooseCol x 5 19 ^^^
  chooseCol x 6 52 ^^^ chooseCol x 7 253
def psi (x : V) : V :=
  chooseCol x 0 34 ^^^ chooseCol x 1 71 ^^^
  chooseCol x 2 35 ^^^ chooseCol x 3 50 ^^^
  chooseCol x 4 69 ^^^ chooseCol x 5 38 ^^^
  chooseCol x 6 76 ^^^ chooseCol x 7 156

-- The finite unary checks are reduced by the kernel, not native evaluation.
-- Additivity is proved algebraically, avoiding an exhaustive 16-bit check.
private theorem b_eq_bit (x : V) (i : Nat) :
    b x i = (if x.getLsbD i then 1 else 0) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro j hj
  simp only [b, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases h : j = 0
  · subst j
    simp only [Nat.add_zero]
    cases x.getLsbD i <;> decide
  · cases x.getLsbD i <;> simp [h]

private theorem chooseCol_additive (x y : V) (i : Nat) (c : V) :
    chooseCol (x ^^^ y) i c = chooseCol x i c ^^^ chooseCol y i c := by
  simp only [chooseCol, b_eq_bit, BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem quadratic_isometry (x : V) : qE (phi x) = qGrid x := by
  revert x
  decide +kernel

theorem additive (x y : V) : phi (x ^^^ y) = phi x ^^^ phi y := by
  simp only [phi, chooseCol_additive]
  ac_rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem left_inverse (x : V) : psi (phi x) = x := by
  revert x
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem right_inverse (x : V) : phi (psi x) = x := by
  revert x
  decide +kernel

def quadraticEquiv : V ≃ V where
  toFun := phi
  invFun := psi
  left_inv := left_inverse
  right_inv := right_inverse

theorem difference_isometry (x y : V) :
    qE (phi x ^^^ phi y) = qGrid (x ^^^ y) := by
  rw [← additive, quadratic_isometry]

#print axioms quadratic_isometry
#print axioms additive
#print axioms left_inverse
#print axioms right_inverse
#print axioms difference_isometry
end ROVGRID.E8Fingerprint
end
