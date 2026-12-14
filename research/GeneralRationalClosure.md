# General rational closure — research extension
Status: mathematical derivations below; not yet Lean-verified. Base run 44 verified the A=3 module. Conservation is an explicit hypothesis, not a consequence of 0≠1.

Let A be a positive integer, s=2A, B=s+1, C=AB+1, F=BC-s=AB²+1.
g=gcd(C,F)=gcd(C,s)=gcd(A+1,2), since B≡1 mod s and gcd(A+1,2A)=gcd(A+1,2).
CB-F=s. Subtract this particular solution from CJ-FS=s. Coprimality of C/g,F/g gives exactly S=1+(C/g)n, J=B+(F/g)n for integer n. Positivity of S forces n≥0 because C/g>1; conversely both positive.

N=FS,D=BJ gives CD-BN=Bs. Since gcd(B,C)=1, all integer lattice points are (D,N)=(B²,F)+t(B,C), t integer. F|N iff F|Ct iff F/g|t. Positive points have t≥-B+1 (not necessarily t≥0); for the restricted source t=(F/g)n≥0.

Q=N/D=C/B-s/D. For n≥0, D increases strictly, hence Q increases strictly from A+1/B² to the unattained limit A+1/B. Thus floor(Q)=A. Only A=3 has pi strictly between endpoints (use 3.14159<pi<3.14160).
For Q(0)<τ<C/B, solve D=Bs/(C-Bτ) to get n*=(g/F)(s/(C-Bτ)-B). The last nonnegative integer strictly below n* is ceil(n*)-1.
For A=3, n*≈9.06563466, t*=(F/g)n*≈670.856965. Restricted maximum n=9, t=666, N/D=14800/4711; unrestricted maximum t=670, N/D=14888/4739. These follow also by rational bounds on pi at the adjacent integer indices.

gcd(N,D) divides Bs by the determinant identity. For integer n, N,D are affine integer functions, so their gcd equals gcd(N,D,Bs) and is periodic with period Bs (least positive period divides Bs). For A=3, N=148(11n+1), D=7(74n+7). Both are odd/even? D is odd, so gcd is odd. The determinant is 42, hence gcd divides 21. Modulo 3 and 7, 148 is coprime to 21; therefore gcd(N,D)=gcd(11n+1,21), using the determinant to ensure every divisor of 21 dividing N divides D (for 7, D is always divisible by 7; for 3, C=22 is invertible but B=7 invertible and CD-BN=42). More directly C is coprime to 21, so any divisor of 21 dividing N divides D.

Lean candidates: polynomial identities; gcd reduction; general solution via coprime divisibility; lattice parameterization; divisibility restriction; monotonicity and limit; floor and pi uniqueness; crossing and ceiling; exact cutoff comparisons; gcd periodicity and specialization. See separate candidate Lean file. No new axioms intended.
