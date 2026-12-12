import Mathlib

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

theorem quadratic_isometry (x : V) : qE (phi x) = qGrid x := by
  simp only [qE, qGrid, phi, chooseCol, b]
  bv_decide

theorem additive (x y : V) : phi (x ^^^ y) = phi x ^^^ phi y := by
  simp only [phi, chooseCol, b]
  bv_decide

theorem left_inverse (x : V) : psi (phi x) = x := by
  simp only [psi, phi, chooseCol, b]
  bv_decide

theorem right_inverse (x : V) : phi (psi x) = x := by
  simp only [psi, phi, chooseCol, b]
  bv_decide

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
