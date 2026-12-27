import Std
namespace ROVGRID.Cycle
open Lean.Grind
set_option maxHeartbeats 2000000
def p (h : Int) := 2*h+1
def q (h : Int) := 4*h+1
def T (h : Int) := p h * q h
def F (h n : Int) := ((h*n)%p h, (h*n)%q h)
def G (h x y : Int) := (2*q h*x-8*p h*y)%T h

theorem identity (h : Int) : h*(2*q h-8*p h) = 1-T h := by
  unfold T p q; grind

theorem left (h n : Int) : G h (F h n).1 (F h n).2 = n % T h := by
  have e := identity h
  have u := Int.emod_add_mul_ediv (h*n) (p h)
  have v := Int.emod_add_mul_ediv (h*n) (q h)
  have b : 2*q h*((h*n)%p h)-8*p h*((h*n)%q h) =
      n + (-n-2*(h*n/p h)+8*(h*n/q h))*T h := by
    unfold T at *
    grind
  unfold G F; dsimp; rw [b, Int.add_mul_emod_self_right]

theorem right (h x y : Int) : F h (G h x y) = (x%p h,y%q h) := by
  let w := 2*q h*x-8*p h*y
  have u := Int.emod_add_mul_ediv w (T h)
  have e := identity h
  have b : h*(w%T h) = x + (-q h*x+8*h*(x-y)-h*(w/T h)*q h)*p h := by
    unfold T at *
    unfold w at *
    grind
  have c : h*(w%T h) = y + (-p h*y+2*h*(x-y)-h*(w/T h)*p h)*q h := by
    unfold T at *
    unfold w at *
    grind
  apply Prod.ext
  · change (h*(w%T h))%p h = x%p h
    rw [b,Int.add_mul_emod_self_right]
  · change (h*(w%T h))%q h = y%q h
    rw [c,Int.add_mul_emod_self_right]
end ROVGRID.Cycle

namespace ROVGRID.Cycle
open Lean.Grind
theorem eqIff (h n m : Int) : F h n = F h m ↔ n%T h=m%T h := by
  constructor
  · intro e; rw [← left h n, ← left h m,e]
  · intro e
    have u (a : Int) : F h (a%T h) = F h a := by
      rw [← left h a,right]
      simp [F]
    rw [← u n,← u m,e]

theorem period (h n : Int) : F h (n+T h) = F h n := by
  apply (eqIff h _ _).mpr
  simp

theorem noShort (h t : Int) (a : 0<t) (b : t<T h) : F h t ≠ F h 0 := by
  intro e
  have r := (eqIff h t 0).mp e
  rw [Int.emod_eq_of_lt (by omega) b,Int.zero_emod] at r
  omega

theorem select (A : Int) (ha : 0<A) :
    (A+1)^3-A^3=4*A^2+1 ↔ A=3 := by
  constructor
  · intro e
    have u : A*(A-3)=0 := by grind
    rcases Int.mul_eq_zero.mp u with z|z <;> omega
  · intro e; subst A; decide

theorem clock (A h : Int) (ha : 0<A) (l : 2*h+1=(A+1)^3-A^3)
    (r : 2*h+1=4*A^2+1) :
    A=3 ∧ h=18 ∧ p h=37 ∧ q h=73 ∧ T h=2701 := by
  have e := (select A ha).mp (l.symm.trans r)
  subst A
  have z : h=18 := by change 2*h+1=37 at r; omega
  subst h; decide
#print axioms identity
#print axioms left
#print axioms right
#print axioms eqIff
#print axioms period
#print axioms noShort
#print axioms select
#print axioms clock
end ROVGRID.Cycle
