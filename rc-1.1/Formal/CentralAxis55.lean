import Mathlib

/- CentralAxis55 | Lab | 22d6ecd881e2a7c5cb42c3d4bcdcf43a08a9c37c | CentralAxis55.lean | historical check 48986411696 -/
section
namespace CentralAxis55
set_option maxHeartbeats 0

def tri (n : ℚ) : ℚ := n*(n+1)/2

theorem midpoint_unique (m d : ℚ) (h1 : m-d=37) (h2 : m+d=73) :
    m=55 ∧ d=18 := by constructor <;> linarith

theorem nontrivial_divisors :
    ((List.range 2702).filter (fun n => 1 < n && n < 2701 && 2701 % n == 0)) =
      [37,73] := by decide +kernel

theorem central_identities :
    (55:ℤ)^2-18^2=2701 ∧
    (55:ℤ)^2-19^2=3*888 ∧
    (19:ℤ)^2-18^2=37 ∧
    (2701:ℤ)=37*73 ∧ (2701:ℤ)=3*888+37 := by norm_num

theorem triangle_bridge :
    tri 10=55 ∧ tri 16=136 ∧ tri 10+9^2=tri 16 ∧
    (32:ℚ)^2-tri 16=888 := by norm_num [tri]

theorem unified_identity :
    (55:ℤ)^2-19^2=3*(32^2-(55+9^2)) := by norm_num

theorem general_identity (m : ℚ) :
    (3*m-2)^2-m^2=4*(m-1)*(2*m-1) := by ring

theorem triangle_index_unique (n : ℚ) (hn : 0 ≤ n) (h : tri n=136) :
    n=16 := by
  unfold tri at h
  have hz : (n-16)*(n+17)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h0|h0 <;> linarith

theorem combined_triangle :
    (2701:ℚ)+3627=tri 112 ∧ (2701:ℚ)+3617≠tri 112 := by norm_num [tri]

theorem cuboid_unique (x y z : ℚ) (hx : 0 < x)
    (hxy : x*y=160) (hxz : x*z=208) (hyz : y*z=520) :
    x=8 ∧ y=20 ∧ z=26 := by
  have h : x*x*520=160*208 := by
    calc
      x*x*520 = x*x*(y*z) := by rw [hyz]
      _ = (x*y)*(x*z) := by ring
      _ = 160*208 := by rw [hxy,hxz]
  have hz : (x-8)*(x+8)=0 := by nlinarith
  have hx8 : x=8 := by
    rcases mul_eq_zero.mp hz with h0|h0 <;> linarith
  subst x
  exact ⟨rfl,by linarith,by linarith⟩

theorem alternative_factorization : (1:ℕ)*2701=2701 := by decide

#print axioms midpoint_unique
#print axioms nontrivial_divisors
#print axioms central_identities
#print axioms triangle_bridge
#print axioms unified_identity
#print axioms general_identity
#print axioms triangle_index_unique
#print axioms combined_triangle
#print axioms cuboid_unique
#print axioms alternative_factorization
end CentralAxis55
end
