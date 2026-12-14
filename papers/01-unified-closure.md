# ROVGRID 2.0 — A Unified Closure Theorem for a Discrete Shell Family

Amit Mike Rov | December 13, 2026 | Research preprint

## Abstract

A parametrized shell balance over natural dimensions A ≥ 2 and rational scales k ≥ 1 has the unique solution (3,2). At this solution the volume, half-shell and complementary shell are 1024, 136 and 888. The same selected dimension, when used in a separately specified integer lattice and strict π threshold, yields a denominator gap of 28 and the perfect numbers 6 and 28. The shell uniqueness and joint lattice conclusions are formalized in Lean 4. We distinguish the assumed closure structure from conclusions of the theorem.

## 1. Definitions and theorem

For rational x and integer A ≥ 2 define

- S_A(x) = ((x+1)^(A+1) − (x−1)^(A+1))/(A−1).
- H_A(k) = S_A((A−1)k)/(A−1).
- V_A(k) = (A−1)((A+1)k)^A.

**Theorem 1.** For A ≥ 2 and rational k ≥ 1, S_A(Ak)+H_A(k)=V_A(k) if and only if A=3 and k=2.

Proof: For A=2 or 4 the expanded polynomial equality is impossible for k≥1. For A≥5, put a=A, d=A−1, R=(A+1)k. Each of the two power differences in the shell formula is at most 2(A+1)R^A (by telescoping the difference of powers). The balance, multiplied by d², would imply d³ R^A ≤ 2(A+1)A R^A. Since R>0 and (A−1)³>2(A+1)A for A≥5, this is impossible. For A=3, S_3(x)=4x³+4x. The residual is 4k(4−k²), hence k=2 in the stated domain. Conversely substitution proves equality. ∎

At the selected solution S_3(6)=888, H_3(2)=136, V_3(2)=1024.

### Theorem 2 (unique folding closure — v1.1 extension)

Set D(n)=(n+1)^4−(n−1)^4=8n³+8n (the integral of 4x³ from n−1 to n+1). In the fixed four-dimensional shell family, for rational k>0 and p,q ∈ {1,2,4},

D(3k)/p + D(2k)/q = 128k³  iff  (p,q,k)=(2,4,2).

Proof: cancel k>0. Then (128−216/p−64/q)k²=24/p+16/q. The five nonpositive-coefficient cases are impossible; the four remaining squared scales are respectively 4, 11/5, 1/3 and 5/29. The last three have prime reduced denominators, whereas a rational square has a square reduced denominator. Thus k=2, p=2, q=4, and direct substitution proves the converse. The resulting counts are 888, 136 and 1024; the unweighted raw shell sum is 2320. ∎

The allowed orders are the subgroup orders of the cyclic quarter-turn action J(a,b,c,d)=(-b,a,-d,c), free on nonzero lattice points. The count identity concerns the specified rational shell formula; the integer lattice interpretation applies at the selected integral scale. The four-dimensional shell family, centers 3k and 2k, ambient 128k³ and allowed group are retained assumptions. This theorem does not establish simultaneous uniqueness over arbitrary dimensions and groups, or physical energy conservation.

Lean source: [ROVGRID_FoldingClosure.lean](../ROVGRID_FoldingClosure.lean). **New verification pending CI; the existing 1.0 audit remains historical.**

## 2. Affine self-duality

Let C_A=RM(1,A), the evaluation code of affine binary functions on F₂^A. Its length is 2^A and its dimension is A+1. For A≥3 all products of affine basis functions have even evaluation weight, so C_A is self-orthogonal. Self-duality requires 2(A+1)=2^A; this equation has the unique positive integer solution A=3. Conversely at A=3 self-orthogonality and equal dimensions imply self-duality. The shell balance therefore selects a self-dual affine code.

## 3. Joint arithmetic result

With s=2A, B=2A+1, C=1+AB, F=BC−s, define N(t)=F+Ct and D(t)=B²+Bt. Choose the last nonnegative integer t with N(t)/D(t)<π, and the last such t with F dividing N(t). At A=3 these indices are 670 and 666. The resulting denominator gap is 28, numerator gap 88, and s=6. Both s and the denominator gap are perfect. See Paper 2 for the proof. The gap index 4 is distinct from the shell scale 2.

## 4. Scope and reproducibility

The theorem assumes the shell family and its balance equation, and the joint result additionally specifies the lattice and selection criterion. Bare 0≠1 does not imply these assumptions: A=3, k=1 is a counterexample to deriving shell balance from self-duality alone. The residual is +12. No physical identification follows from this theorem alone.

Formal sources: ROVGRID_SingleClosure.lean, ROVGRID_Foundation2.lean, ROVGRID_LatticeGap.lean. Named results: single_closure, single_core_unique, foundation_single, foundation_lattice_joint, distinction_duality_not_sufficient.

Prior successful audits: [shell and integral release run 67](https://github.com/RovGrid/Theory-1/actions/runs/49085824904); [joint run 77](https://github.com/RovGrid/Theory-1/actions/runs/49096652988). The joint run reported 26 distinct audited lattice theorems without sorryAx or project-specific axioms. Combined release audit is tracked separately. This is a preprint, not a peer-reviewed publication.

## References

- Reed, I. S. (1954). A class of multiple-error-correcting codes and the decoding scheme. IRE Transactions on Information Theory 4, 38–49.
- MacWilliams, F. J. and Sloane, N. J. A. (1977). The Theory of Error-Correcting Codes. North-Holland.
- Lean 4 and Mathlib: https://lean-lang.org/ and https://github.com/leanprover-community/mathlib4.
