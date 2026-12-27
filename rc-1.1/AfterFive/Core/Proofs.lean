import Std
namespace ROVGRID.Review
open Lean.Grind
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

-- Twice the exact collision polynomial and twice the half-shell.
variable {K : Type} [CommRing K]
def C (n : K) := n^2*(n^2+1)
def P (n : K) := n^5
def H (a : K) := (a+1)^3-a^3
def S (a : K) := 2*H a-1
def D (a : K) := (2*a+1)^4-(2*a-1)^4
def gap (a : K) := 2*P (a+1)-C (a+1)-D a
def f (a : K) := 2*a^3+15*a^2-3*a+4

theorem factor (a : K) : gap a = a*(a-3)*f a := by
  unfold gap P C D f
  grind
theorem boundIdentity (a : K) : 20*f a = 40*a^3+3*(10*a-1)^2+77 := by
  unfold f
  grind
theorem starFactor (a : K) :
    C (a+1)-2*(a+1)^3-2*(S a-1) = a*(a+1)*(a-3)*(a+4) := by
  unfold C S H
  grind

section
variable {F : Type} [Field F] [IsCharP F 0] [LE F] [LT F]
  [Std.IsLinearOrder F] [Std.LawfulOrderLT F] [OrderedRing F]
theorem selected (a : F) (h : 0 < a) : gap a = 0 ↔ a = 3 := by
  have q := boundIdentity a
  have u : 0 ≤ (10*a-1)^2 := OrderedRing.sq_nonneg
  have v : 0 < a^3 := by
    rw [show a^3=a*a*a by grind]
    exact OrderedRing.mul_pos (OrderedRing.mul_pos h h) h
  have nz : a ≠ 0 := by grind
  have nf : f a ≠ 0 := by grind
  clear q u v
  rw [factor]
  grind
theorem starSelected (a : F) (h : 0 < a) :
    C (a+1) = 2*(a+1)^3+2*(S a-1) ↔ a=3 := by
  have := starFactor a
  have nz : a ≠ 0 := by grind
  have n1 : a+1 ≠ 0 := by grind
  have n4 : a+4 ≠ 0 := by grind
  have aux : a*(a+1)*(a-3)*(a+4) = 0 ↔ a = 3 := by grind
  grind
end

-- List product of all three coordinates with ordered pairs including the diagonal.
abbrev Pt := Nat × Nat × Nat
def cube (n : Nat) := (List.range n).flatMap fun i =>
  (List.range n).flatMap fun j => (List.range n).map fun k => (i,j,k)
def xy (p : Pt) : Int × Int := ((p.1:Int)-p.2.2,(p.2.1:Int)-p.2.2)
def exactPair (p q : Pt) := xy p == xy q
def periodicPair (p q : Pt) := (xy p).1 % 4 == (xy q).1 % 4
def total (test : Pt → Pt → Bool) :=
  ((cube 4).map fun p => (cube 4).countP (test p)).sum
theorem cubeSpec (i j k n : Nat) :
    (i,j,k) ∈ cube n ↔ i<n ∧ j<n ∧ k<n := by
  simp [cube,List.mem_flatMap,List.mem_map]
  grind
theorem sub (p q : Pt) (h : exactPair p q = true) : periodicPair p q = true := by
  simp [exactPair] at h
  simp [periodicPair,h]
theorem audit : (cube 4).Nodup ∧ (cube 4).length = 64 ∧
    total exactPair = 136 ∧ total periodicPair = 1024 := by decide +kernel
end ROVGRID.Review
