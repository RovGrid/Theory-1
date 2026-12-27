import Mathlib

/- Source: rg_extract/ROVGRID_Research_Bridges_20261225/ResearchBridges.lean -/
section
namespace ROVGRID.ResearchBridges

def Tri (a x y : ℤ) : Prop := x ≤ a ∧ y ≤ a ∧ -a ≤ x + y
def Hex (d x y : ℤ) : Prop :=
  -d ≤ x ∧ x ≤ d ∧ -d ≤ y ∧ y ≤ d ∧ -d ≤ x+y ∧ x+y ≤ d

theorem triangleDifference (a x y : ℤ) :
    Hex (3*a) x y ↔ ∃ u v : ℤ, Tri a u v ∧ Tri a (u-x) (v-y) := by
  unfold Hex Tri
  constructor
  · intro h
    refine ⟨a + min x 0, a + min y 0, ?_⟩
    omega
  · rintro ⟨u,v,h⟩
    omega

def Band (a x y : ℤ) : Prop :=
  0 ≤ x ∧ x ≤ 3*a ∧ 0 ≤ y ∧ y ≤ 3*a ∧
  3*a/2 ≤ x+y ∧ x+y ≤ 3*a/2+3*a

theorem bandDifference (a x y u v : ℤ) (p : Band a x y) (q : Band a u v) :
    Hex (3*a) (x-u) (y-v) := by
  unfold Band at p q
  unfold Hex
  omega

theorem transfer {G : Type*} [AddCommGroup G] (f : (ℤ × ℤ) →+ G) (a : ℤ)
    (h : ∀ x y u v : ℤ, Tri a x y → Tri a u v → f (x,y) = f (u,v) →
      (x,y) = (u,v))
    (x y u v : ℤ) (p : Band a x y) (q : Band a u v)
    (e : f (x,y) = f (u,v)) : (x,y) = (u,v) := by
  obtain ⟨i,j,r,s⟩ := (triangleDifference a _ _).mp (bandDifference a x y u v p q)
  have z : f ((x,y) - (u,v)) = 0 := by rw [map_sub, e, sub_self]
  have t : f (i,j) = f ((i,j) - ((x,y) - (u,v))) := by
    rw [map_sub, z, sub_zero]
  have eq := h i j _ _ r s t
  simp only [Prod.mk.injEq] at eq ⊢
  omega

theorem strictGap (a : ℤ) (ha : 3 ≤ a) :
    4*(6*a*(a+1)+1) < 3*(3*a+1)^2 := by
  nlinarith [sq_nonneg (a-3)]

theorem projectFiber (a p q t : ℤ) :
    (0 ≤ t ∧ t ≤ a ∧ 0 ≤ t+q ∧ t+q ≤ a ∧ 0 ≤ t-p ∧ t-p ≤ a) ↔
    max 0 (max (-q) p) ≤ t ∧ t ≤ a - max 0 (max q (-p)) := by
  omega

theorem width (p q : ℤ) :
    max 0 (max (-q) p) + max 0 (max q (-p)) =
    max |p| (max |q| |p+q|) := by
  rw [abs_eq_max_neg,abs_eq_max_neg,abs_eq_max_neg]
  omega

theorem curvature (V E F D : ℤ) (h : 3*F = 2*E) (k : D = 2*E) :
    6*V-D = 6*(V-E+F) := by omega

#print axioms triangleDifference
#print axioms bandDifference
#print axioms transfer
#print axioms strictGap
#print axioms projectFiber
#print axioms width
#print axioms curvature
end ROVGRID.ResearchBridges
end
