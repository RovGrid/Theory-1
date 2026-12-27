import Mathlib

/- VisualProofMath | Theory-1 | 8c216eebbd6e45c819a6aa50a083764cad8fd5c2 | ROVGRID_VisualProof.lean | historical check 50680275161 -/
section
/-! ROVGRID visual proof: the certified data below is the single source
for the triangle displayed in the Lean InfoView. Rendering is not a proof. -/
namespace ROVGRID.VisualProof

def base : ℕ := 35 * 24
def height : ℕ := 12 * 24
def hypotenuse : ℕ := 37 * 24

def pointA : ℤ × ℤ := (0, 0)
def pointB : ℤ × ℤ := (base, 0)
def pointC : ℤ × ℤ := (base, height)

def squaredDistance (p q : ℤ × ℤ) : ℤ :=
  (q.1 - p.1)^2 + (q.2 - p.2)^2

theorem edge_lengths :
    squaredDistance pointA pointB = (base : ℤ)^2 ∧
    squaredDistance pointB pointC = (height : ℤ)^2 ∧
    squaredDistance pointA pointC = (hypotenuse : ℤ)^2 := by decide

theorem right_angle :
    (pointA.1 - pointB.1)*(pointC.1 - pointB.1) +
    (pointA.2 - pointB.2)*(pointC.2 - pointB.2) = 0 := by decide

theorem nondegenerate : 0 < base ∧ 0 < height := by decide

#print axioms edge_lengths
#print axioms right_angle
#print axioms nondegenerate
end ROVGRID.VisualProof
end
