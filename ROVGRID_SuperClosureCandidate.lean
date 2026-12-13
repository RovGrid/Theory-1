import Mathlib

namespace ROVGRID.SuperClosureCandidate

def B (a : ℤ) := 2*a+1
def C (a : ℤ) := a*B a+1
def F (a : ℤ) := a*(B a)^2+1

theorem bridge (a : ℤ) : B a * C a - F a = 2*a := by
  unfold B C F
  ring

theorem lattice_point (a t : ℤ) :
    C a * ((B a)^2+t*B a) - B a*(F a+t*C a) = B a*(2*a) := by
  unfold B C F
  ring

theorem gcd_divides_residual (a d n : ℤ)
    (h : C a*d-B a*n=B a*(2*a)) :
    (↑(Int.gcd d n) : ℤ) ∣ B a*(2*a) := by
  rw [← h]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left d n) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right d n) _)

#print axioms bridge
#print axioms lattice_point
#print axioms gcd_divides_residual

/- Research plan, NOT CI-verified:
For positive integer A, s=2A, B=2A+1, C=AB+1, F=AB²+1.
g=gcd(C,F)=gcd(A+1,2).
Positive solutions CJ-FS=s: S=1+(C/g)n, J=B+(F/g)n, n>=0.
N=FS, D=BJ; CD-BN=Bs.
Full integer lattice: (D,N)=(B²,F)+t(B,C), t integer.
F divides N iff F/g divides t.
Q=N/D=C/B-s/D strictly increases from A+1/B² to limit A+1/B.
floor Q=A; only A=3 crosses pi.
For target tau strictly between endpoints,
n*=(g/F)(s/(C-B*tau)-B); last index strictly below is ceil(n*)-1.
A=3: n*=9.06563466 approximately; last index 9.
Full lattice t*=670.856965 approximately; last t=670, N/D=14888/4739.
gcd(N,D) divides Bs and is periodic with a period dividing Bs.
A=3: gcd(N,D)=gcd(11*n+1,21).
Preservation F|N is an additional hypothesis, not derived from 0 != 1.
All statements in this comment remain formalization obligations.
-/
end ROVGRID.SuperClosureCandidate
