# Appendix — Combinatorial Pair Identity

Amit Mike Rov | ROVGRID 2.0 | December 2026

For any odd natural A, define s=2A, B=2A+1, C=1+AB, F=BC−s and g=gcd(F,C). The lattice theorem gives g=gcd(A+1,2)=2. Since Bs=2AB=2(C−1), the unordered pair count satisfies

choose(C,2) = C(C−1)/2 = C·Bs/g².

At A=3, C=22, Bs=42, g=2; hence choose(22,2)=22·42/4=231.

Oddness is an explicit hypothesis for the general identity. It is not inferred from 0≠1 or the unit alone. This is a combinatorial consequence, not a physical prediction or a necessary premise of the shell theorem.

Formal file: ROVGRID_CombinatorialPairs.lean. Four additional theorem audits are requested. The appendix is pending integrated CI verification on this branch; the 71 previously audited release results remain unchanged.
