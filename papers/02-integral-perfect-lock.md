# ROVGRID 2.0 — Integral Closure and the Double Perfect Lock

Amit Mike Rov | December 13, 2026 | Research preprint

## Abstract

A specified one-parameter integer lattice admits a closed-form period, a strict threshold cutoff and an exact gap between unrestricted and divisibility-preserving optima. For the dimension A=3 selected by the shell theorem, the threshold π yields indices 670 and 666. The denominator gap 28 and source size 6 are both perfect numbers. A separate Euclid–Euler argument proves uniqueness under simultaneous even perfection.

## 1. Integral and integer definitions

For A≥2 let s=2A. Define B=1+∫₀ˢ1 dx, C=1+∫₀ˢ(x+1/2) dx, F=∫₀ᴮ C dx−∫₀ˢ1 dx. Thus B=2A+1, C=1+AB, F=BC−s=(A+1)(4A²+1).

For t≥0 integral, N(t)=F+Ct, D(t)=B²+Bt, Q(t)=N(t)/D(t). Direct substitution gives CD(t)−BN(t)=Bs and Q(t)=C/B−s/[B(B+t)], strictly increasing towards C/B.

Preservation is defined by F | N(t). Let g=gcd(F,C)=gcd(A+1,2) and L=F/g. Since F | Ct iff L | t, the preserving indices are exactly multiples of L. The source equation FS+s=CJ is equivalent to the corresponding preserving lattice when N=FS and D=BJ.

## 2. General gap theorem

For F/B²<τ<C/B, the real crossing is t*=(B²τ−F)/(C−Bτ). The largest unrestricted integer with Q(t)<τ is r=ceil(t*)−1; the largest preserving one is p=L floor(r/L). Put j=r mod L. Then r−p=j, D(r)−D(p)=Bj, N(r)−N(p)=Cj, and 0≤j<L. These follow from monotonicity and Euclidean division, including strict equality at the crossing.

At A=3, s=6, B=7, C=22, F=148, L=74. With τ=π the exact rational inequalities Q(670)<π<Q(671) give r=670, p=666 and j=4. Thus

- Q(670)=14888/4739.
- Q(666)=14800/4711.
- Q(671)=355/113.
- ΔD=28, ΔN=88.

The retained ratio is maximal only under the stipulated lattice, source and threshold conditions; it is not claimed to be a globally optimal rational approximation.

## 3. Double perfect lock

Let σ(n) denote the sum of all positive divisors. For positive integers A,j with j even, the conditions σ(2A)=4A and σ((2A+1)j)=2(2A+1)j hold simultaneously iff (A,j)=(3,4).

Proof: By Euclid–Euler, any even perfect number is 2^q M with q≥1 and M=2^(q+1)−1 prime. Since B=2A+1>1 is odd and divides the second even perfect number, B=M and j=2^q. Then 2A=B−1=2^(q+1)−2 is 2 modulo 4. Applying Euclid–Euler to 2A forces its power of two to be exactly 2¹, so 2A=6, A=3. Now B=7 forces q=2 and j=4. Conversely σ(6)=12 and σ(28)=56. ∎

At the π crossing, j=4 follows from the cutoff independently of perfect-number conditions, so evenness and perfection are conclusions of that specialization. Odd perfect numbers are not covered by the general classification.

## 4. Integral characterization

For n≥1 define ρ_n(x)=sum of x^(d−1) over positive divisors d>1 of n. Then ∫₀¹ρ_n(x)dx=σ(n)/n−1, by finite summation and the divisor involution d↦n/d. This equals 1 iff n is perfect. This elementary identity does not by itself imply any physical conservation law.

## 5. Verification and limits

Formal sources: ROVGRID_RationalIntegralClosure.lean and ROVGRID_LatticeGap.lean. Key results: integral_bridge, all_solutions, pi_cutoff, preservation_iff, general_gap, pi_cutoff_exact, selected_gap, double_perfect_lock, perfect_lock_iff, pi_double_perfect. The integral characterization in Section 4 is an analytical corollary, not claimed as a separately audited Lean theorem.

[Run 44: 16 integral audits](https://github.com/RovGrid/Theory-1/actions/runs/49074150869). [Run 77: 26 lattice audits](https://github.com/RovGrid/Theory-1/actions/runs/49096652988). This is a preprint; physical necessity of the source and threshold remains open.

## References

- Euclid, Elements, Book IX, Proposition 36.
- Mathlib, Archive.Wiedijk100Theorems.PerfectNumbers (formal Euclid–Euler theorem), https://github.com/leanprover-community/mathlib4.
