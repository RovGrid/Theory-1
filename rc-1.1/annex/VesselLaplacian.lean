import Mathlib
namespace ROVGRID.VesselLaplacian

open scoped BigOperators
-- The complete graph coordinate operator is n f minus the coordinate sum.
noncomputable def axisLap {X : Type*} [Fintype X] (f : X → ℝ) (x : X) : ℝ :=
  (Fintype.card X : ℝ)*f x - ∑ a, f a

theorem constant_mode {X : Type*} [Fintype X] (r : ℝ) (x : X) :
    axisLap (fun _ : X => r) x = 0 := by
  simp [axisLap,nsmul_eq_mul]

theorem contrast_mode {X : Type*} [Fintype X] (f : X → ℝ)
    (h : ∑ a, f a = 0) (x : X) :
    axisLap f x = (Fintype.card X : ℝ)*f x := by
  simp [axisLap,h]

theorem axis_conserves {X : Type*} [Fintype X] (f : X → ℝ) :
    ∑ x, axisLap f x = 0 := by
  simp [axisLap,Finset.sum_sub_distrib,Finset.mul_sum,nsmul_eq_mul]

noncomputable def productLap {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → Y → Z → ℝ) (x : X) (y : Y) (z : Z) : ℝ :=
  axisLap (fun a => f a y z) x +
  axisLap (fun a => f x a z) y +
  axisLap (fun a => f x y a) z

theorem separable_mode {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (f : X → ℝ) (g : Y → ℝ) (h : Z → ℝ) (a b c : ℝ)
    (hf : ∀ x, axisLap f x=a*f x)
    (hg : ∀ y, axisLap g y=b*g y)
    (hh : ∀ z, axisLap h z=c*h z)
    (x : X) (y : Y) (z : Z) :
    productLap (fun i j k => f i*g j*h k) x y z =
      (a+b+c)*(f x*g y*h z) := by
  have e1 := hf x
  have e2 := hg y
  have e3 := hh z
  simp only [axisLap] at e1 e2 e3
  unfold productLap axisLap
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  linear_combination (g y*h z)*e1 + (f x*h z)*e2 + (f x*g y)*e3

-- Sector labels and multiplicities are subset-sum/product counts.
def values : List Nat := [0,8,20,26,8+20,8+26,20+26,8+20+26]
def multiplicities : List Nat := [1,7,19,25,7*19,7*25,19*25,7*19*25]
theorem spectrum_arithmetic :
    values = [0,8,20,26,28,34,46,54] ∧
    multiplicities = [1,7,19,25,133,175,475,3325] ∧
    values.sum = 216 ∧ multiplicities.sum = 4160 ∧
    (values.zip multiplicities |>.map (fun p => p.1*p.2)).sum = 212160 := by decide

theorem frame_face_volume :
    (4*(8+20+26) : Nat)=6^3 ∧
    (2*8*26 : Nat)=416 ∧
    (416*(20/2) : Nat)=4160 ∧
    (6^2+1 : Nat)=37 ∧ (2*37-1 : Nat)=73 := by decide

#print axioms constant_mode
#print axioms contrast_mode
#print axioms axis_conserves
#print axioms separable_mode
#print axioms spectrum_arithmetic
#print axioms frame_face_volume
end ROVGRID.VesselLaplacian
