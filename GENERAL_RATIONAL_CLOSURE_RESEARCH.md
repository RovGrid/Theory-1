# General rational closure — research candidate (not Lean verified)

Verified predecessor: run 44, commit bdd92dc3b78fd41d623dca1df669c989775c0c52.
For positive integer A define s=2A, B=s+1, C=AB+1, F=BC-s=AB²+1.
The residual equation CJ-FS=s is an explicit assumption, not derived from 0≠1.

## Mathematical derivations pending formal verification
- gcd(C,F)=gcd(C,s)=gcd(A+1,2)=g, since C=A(s+1)+1 and s=2A.
- Subtract the base solution (1,B): C(J-B)=F(S-1). Coprimality after dividing by g gives S=1+(C/g)n, J=B+(F/g)n. Positivity forces n>=0 since C/g>1.
- N=FS,D=BJ gives CD-BN=Bs. gcd(B,C)=1, so all integer lattice points are (D,N)=(B²,F)+t(B,C). F|N iff (F/g)|t.
- Q=N/D=C/B-s/D increases strictly for n>=0, from A+1/B² to the excluded limit A+1/B. Thus floor(Q)=A. Only A=3 brackets pi, using 3+1/49<pi<3+1/7.
- For an interior target tau, n*=(g/F)(s/(C-B tau)-B). Strictly below target means n< n*, so the last index is ceil(n*)-1.
- For A=3, n*≈9.06563466; n=9 gives 14800/4711. On the unrestricted lattice t*=s/(C-B pi)-B≈670.856965, so t=670 gives 14888/4739, not t=666.
- gcd(N,D) divides Bs. The gcd equals gcd(N,D,Bs), hence is periodic in n with period Bs (minimal period divides Bs).
- A=3: N=148(11n+1), D=7(74n+7). D is odd only for some n? In fact 74n+7 is always odd, and coprime to 37, so gcd(148,D)=1. Since 11(74n+7)-74(11n+1)=3, gcd(11n+1,74n+7)=gcd(11n+1,3) (11 is coprime to 11n+1). More directly gcd(11n+1,7(74n+7)) divides 21 by the same identity and equals gcd(11n+1,21): 3 and 7 divisibility coincide on the respective common factors, and 21 is squarefree.

## Formalization status
ROVGRID_GeneralRationalClosure.lean contains five candidate elementary algebraic lemmas. No claim of successful Lean verification yet. General gcd, exhaustive parametrization, order, target cutoff and periodicity remain to be formalized. Do not merge into main or treat as a release.
