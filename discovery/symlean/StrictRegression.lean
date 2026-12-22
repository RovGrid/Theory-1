import CAS

-- Strict candidate: independently expand the original A=3 shell and volume.
-- These certificates verify the conditional construction, not the origin
-- of the admitted shell family or full-corpus closure.
#cas [factor] (((3*k+1)^4-(3*k-1)^4)/2+((2*k+1)^4-(2*k-1)^4)/4-2*(4*k)^3)
example (k : ℝ) :
    ((3*k+1)^4-(3*k-1)^4)/2+((2*k+1)^4-(2*k-1)^4)/4-2*(4*k)^3 =
      -4*k*(k-2)*(k+2) := by ring

example (k : ℝ) (hk : 1 ≤ k)
    (h : ((3*k+1)^4-(3*k-1)^4)/2+((2*k+1)^4-(2*k-1)^4)/4=2*(4*k)^3) :
    k=2 := by
  have hf : -4*k*(k-2)*(k+2)=0 := by
    calc
      -4*k*(k-2)*(k+2) =
          ((3*k+1)^4-(3*k-1)^4)/2+((2*k+1)^4-(2*k-1)^4)/4-2*(4*k)^3 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hf with h0 | h0
  · rcases mul_eq_zero.mp h0 with h1 | h1 <;> linarith
  · linarith

-- Exact constructed n and box, and compatibility of the radix witnesses.
example (k : ℝ) (hk : k=2) :
    let n := 8*k
    let x := n/2
    let y := (7*n-1)/3-(n+1)
    let z := 2*(n+1)-n/2
    n=16 ∧ n*(n+1)/2=136 ∧ x=8 ∧ y=20 ∧ z=26 ∧
    x*y+x*z+y*z=888 ∧ y*y+6*y=y*z ∧ 2*n*n+8=y*z := by
  subst k
  norm_num
example (a : ℝ) : (3*a+1)^2+(3*a+1)+1=3*(3*a^2+3*a+1) := by ring
