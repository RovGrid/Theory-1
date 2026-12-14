# ROVGRID 1.1 — Unified Closure Theory (verification candidate)

**Amit Mike Rov | Independent research | 13 December 2026 | Research preprint**

## Abstract
In an explicitly defined discrete shell family, a single balance equation selects the unique admissible pair (A,k)=(3,2) for natural A≥2 and rational k≥1. The selected affine code is self-dual and the shell partition is 1024=136+888. A specified rational lattice with strict π threshold yields the perfect numbers 6 and 28 and exact gap indices. Additional constructions establish binary-order equivalence, normalized cyclic trace uniqueness and a general unordered-pair identity specializing to 231. Six central audit groups containing 75 distinct named statements passed an integrated Lean 4 run. We distinguish the mathematical results from their assumptions, classical results, and prospective physical or biological interpretations.

## I. Minimal stated core

The primitive alphabet is the field F₂, with 0≠1. For a natural number A, let X_A=F₂^A, V_A be the vector space of F₂-valued functions on X_A, and C_A the subspace of affine functions c₀+Σ cᵢxᵢ. Use the dot product obtained by summing pointwise products over X_A.

The sole structural selection condition in this shell family is S_A(Ak)+H_A(k)=V(A,k), on the domain A≥2 and rational k≥1. Affine self-duality is a conclusion, not a selection condition.

For A≥2 define:
- S_A(n)=((n+1)^(A+1)−(n−1)^(A+1))/(A−1).
- H_A(k)=S_A((A−1)k)/(A−1).
- V(A,k)=(A−1)((A+1)k)^A.

Here V(A,k) denotes a scalar count, not the vector space V_A. The Lean definition uses natural subtraction and totalized division; the unique self-dual dimension is in the nondegenerate range A≥2.

These are explicit construction rules and a unit-scale domain restriction, not consequences of 0≠1. The former self-duality and positive-scale formulation selects exactly the same parameter pair; the new formulation does not assume self-duality.

### Theorem (single geometric closure)
For natural A≥2 and rational k≥1 the shell balance holds if and only if (A,k)=(3,2). In particular the affine code is self-dual.

Proof: put a=A, d=a−1, R=(a+1)k and D(n)=(n+1)^(A+1)−(n−1)^(A+1). The balance is dD(ak)+D(dk)=d³R^A. For x≥y≥0, telescoping gives x^(A+1)−y^(A+1)≤(A+1)(x−y)x^A. Both shell centers satisfy n−1≥0 and n+1≤R, so dD(ak)+D(dk)≤2a(a+1)R^A. For A≥5 the coefficient gap is d³−2a(a+1)=a²(a−5)+a−1>0, contradicting balance. For A=2 the residual is 21k²+4>0; for A=4 it is −(8385k⁴−1140k²−8)/9<0 for k≥1. For A=3 the residual is −4k(k−2)(k+2), selecting k=2, which satisfies balance. The previously established affine self-duality equivalence then gives C_A=C_A⊥.

At this point V(3,2)=1024, H₃(2)=136 and S₃(6)=888.
**1024 = 136 + 888.**

Formal verified source: [SingleClosure](ROVGRID_SingleClosure.lean). The theorem equivalent_admissibility proves equivalence with the original admissible parameter set, and foundation_single restates the complete original aggregate certificate with the new hypotheses. See the single integrated verification record below.

### Theorem 2 (unique folding closure — v1.1 extension)

Set D(n)=(n+1)^4−(n−1)^4=8n³+8n (the integral of 4x³ from n−1 to n+1). In the fixed four-dimensional shell family, for rational k>0 and p,q ∈ {1,2,4},

D(3k)/p + D(2k)/q = 128k³  iff  (p,q,k)=(2,4,2).

Proof: cancel k>0. Then (128−216/p−64/q)k²=24/p+16/q. The five nonpositive-coefficient cases are impossible; the four remaining squared scales are respectively 4, 11/5, 1/3 and 5/29. The last three have prime reduced denominators, whereas a rational square has a square reduced denominator. Thus k=2, p=2, q=4, and direct substitution proves the converse. The resulting counts are 888, 136 and 1024; the unweighted raw shell sum is 2320. ∎

The allowed orders are the subgroup orders of the cyclic quarter-turn action J(a,b,c,d)=(-b,a,-d,c), free on nonzero lattice points. The count identity concerns the specified rational shell formula; the integer lattice interpretation applies at the selected integral scale. The four-dimensional shell family, centers 3k and 2k, ambient 128k³ and allowed group are retained assumptions. This theorem does not establish simultaneous uniqueness over arbitrary dimensions and groups, or physical energy conservation.

Lean source: [ROVGRID_FoldingClosure.lean](ROVGRID_FoldingClosure.lean). **New verification pending CI; the existing 1.0 audit remains historical.**

### Equivalent formulations, not extra axioms
For k>0, each of the following selects exactly k=2: 128k³=256k²; 16k³+4k=32k²+4k; the shell-balance equation above. The equalities compare dimensionless counts. They are equivalent, not three independent empirical confirmations. For two distinct affine coordinate generators their overlap count is 2^(A−2) when A≥2; it is even iff A≥3. Exact generator-product enumeration for A=1 through 8 confirms the first self-orthogonal affine dimension is 3, whereas A=4 is self-orthogonal but not self-dual. The general overlap arithmetic is formally verified; the general identification of all generator products with that arithmetic is not asserted to have a separate Lean proof. Neither the unit-scale restriction nor the shell family follows from bare distinction. A real-valued subunit solution exists for A=4; this is not a rational countermodel. [Necessity search](ROVGRID_NecessitySearch.md).

## II. Orthogonal completeness and its scope

### 1. Orthogonal residual

Let C_A=RM(1,A)⊂F₂^(2^A), with the standard binary dot product. Its dimension is A+1. For A≥3, C_A⊆C_A^⊥: the product of any pair of affine basis functions sums to zero over F₂^A, as its degree is at most two. Consequently the dimension of C_A^⊥/C_A is H(A)=2^A−2(A+1). For A=1 or 2 the same expression is a signed dimension imbalance, not a quotient dimension.

For A≥4, q(x)=x₁x₂ is not affine, but its product with any affine function has degree at most three. Each resulting monomial sums to zero over F₂^A because at least one variable is absent. Hence q belongs to C_A^⊥ but not C_A. At A=3, H=0 and C_A=C_A^⊥. The equation H=0 has exactly one positive integer solution, since its value at 1 and 2 is −2, at 3 is 0, and H(A+1)−H(A)=2^A−2>0 for A≥2.

### 2. Proposed principle and countermodels

**Absolute distinction (proposed postulate):** require an affine self-orthogonal code to have no residual orthogonal quotient. Under this postulate, A=3 follows. This is stronger than ordinary binary distinction and is explicitly a model selection condition. It must not be presented as a consequence of 0≠1 alone.

For A=4 the affine code is consistent, contains every bitwise complement of its members and is self-orthogonal, while H(4)=6. This refutes any implication from bare distinction plus those properties to zero residual quotient. Furthermore, self-duality does not mean every distinct codeword is distinguished by testing its dot products with code members: all such products vanish. The relevant completeness is orthogonal quotient closure, not operational distinguishability of arbitrary states.

Even A=3 does not fix the shell scale without the shell balance; k=1 gives 120+20≠128. The unified closure theorem formally includes this countermodel.

## III. Exact mathematical extensions
The following are specified constructions within the research framework, with additional definitions indicated. A conjunction of exact results or equality of counts is not by itself a canonical map or a derivation of every construction rule from the core.

### A. Exceptional lattice and Boolean geometry
The binary affine code RM(1,3) has length 8, dimension 4, and weight distribution 1,14,1 at weights 0,4,8. It is doubly even and self-dual. The explicit Construction A Gram certificate is integral, even, positive definite and unimodular, using the verified inverse and positive LDL certificates. Identification with E8 uses the standard classification of positive definite even unimodular lattices of rank eight; the classification theorem is not claimed as a new formal proof. See [AffineCubeE8](ROVGRID_AffineCubeE8.lean) and [MinimalAffineClosure](ROVGRID_MinimalAffineClosure.lean).

The explicit mod-2 Gram quadratic form is isometric to the hyperbolic form consisting of four binary pair products. The zero count is (4⁴+2⁴)/2=136, with 120 nonzero-value states. Introduce two gate bits and select the zero form only when both gate bits are zero. The resulting Boolean function on ten variables has weight 136 and complement 888. Its minimum polynomial degree is 4: an explicit degree-four polynomial attains this weight and the general cubic exclusion is formally proved. The gate choice is an additional construction; unrestricted binary functions are not forced to have this weight. See [ParityLock](ROVGRID_ParityLock.lean), [BooleanDistinction](ROVGRID_BooleanDistinction.lean) and [BooleanLowerBound](ROVGRID_BooleanLowerBound.lean).

### B. Euler totient arithmetic
φ(136)=64, φ(888)=288, φ(1024)=512; the deficit is 160. This numerical split is not unique: (160,864) has the same two totients. See ROVGRID_Euler_Totient.lean.

### C. Discrete geometry and projectors
Construct the radius-three boundary of the four-dimensional integer cube, quotient by antipodal pairs, and use the specified finite Hopf key and orbit grouping. This gives 1776 boundary points, 888 projective representatives, 358 base keys, and a 160-row sector consisting of 40 fibers of size four. Averaging over fibers, orbit groups and the total sector gives the verified projectors F,G,J; P=F−G, Q=P+J have ranks 36 and 37. The normalized rank polynomial is

(160x−36)(160x−37)=0 ⇔ (320x−73)²=1.

Its roots are 36/160 and 37/160, with separation 1/160. This is a polynomial of normalized ranks, not a claim about the eigenvalues of P and Q. See [HopfEnumeration](ROVGRID_HopfEnumeration.lean), [Hopf160Concrete](ROVGRID_Hopf160Concrete.lean) and [Foundation2](ROVGRID_Foundation2.lean). The equality of the Euler deficit with the row count is an exact numerical bridge, not a canonical identification of the underlying sets.

### D. Phase, geometry and dynamics
[Phase](ROVGRID_Phase.lean), [E8Phase](ROVGRID_E8Phase.lean), [E8FoldBridge](ROVGRID_E8FoldBridge.lean), [E8Fingerprint](ROVGRID_E8Fingerprint.lean), [GeometryExtension](ROVGRID_GeometryExtension.lean) and [DynamicsAudit](ROVGRID_DynamicsAudit.lean) contain the explicit phase, finite orbit, geometric and dynamical constructions. Their own definitions and hypotheses govern their scope. The finite orbit correspondence alone is not a metric or additive isomorphism. Phase symmetry alone cannot fix physical masses, couplings or mixing, as shown by [IdentifiabilityAudit](ROVGRID_IdentifiabilityAudit.lean).

## IV. Integral and rational closure

### 1. Integral and integer definitions

For A≥2 let s=2A. Define B=1+∫₀ˢ1 dx, C=1+∫₀ˢ(x+1/2) dx, F=∫₀ᴮ C dx−∫₀ˢ1 dx. Thus B=2A+1, C=1+AB, F=BC−s=(A+1)(4A²+1).

For t≥0 integral, N(t)=F+Ct, D(t)=B²+Bt, Q(t)=N(t)/D(t). Direct substitution gives CD(t)−BN(t)=Bs and Q(t)=C/B−s/[B(B+t)], strictly increasing towards C/B.

Preservation is defined by F | N(t). Let g=gcd(F,C)=gcd(A+1,2) and L=F/g. Since F | Ct iff L | t, the preserving indices are exactly multiples of L. The source equation FS+s=CJ is equivalent to the corresponding preserving lattice when N=FS and D=BJ.

### 2. General gap theorem

For F/B²<τ<C/B, the real crossing is t*=(B²τ−F)/(C−Bτ). The largest unrestricted integer with Q(t)<τ is r=ceil(t*)−1; the largest preserving one is p=L floor(r/L). Put j=r mod L. Then r−p=j, D(r)−D(p)=Bj, N(r)−N(p)=Cj, and 0≤j<L. These follow from monotonicity and Euclidean division, including strict equality at the crossing.

At A=3, s=6, B=7, C=22, F=148, L=74. With τ=π the exact rational inequalities Q(670)<π<Q(671) give r=670, p=666 and j=4. Thus

- Q(670)=14888/4739.
- Q(666)=14800/4711.
- Q(671)=355/113.
- ΔD=28, ΔN=88.

The retained ratio is maximal only under the stipulated lattice, source and threshold conditions; it is not claimed to be a globally optimal rational approximation.

### 3. Double perfect lock

Let σ(n) denote the sum of all positive divisors. For positive integers A,j with j even, the conditions σ(2A)=4A and σ((2A+1)j)=2(2A+1)j hold simultaneously iff (A,j)=(3,4).

Proof: By Euclid–Euler, any even perfect number is 2^q M with q≥1 and M=2^(q+1)−1 prime. Since B=2A+1>1 is odd and divides the second even perfect number, B=M and j=2^q. Then 2A=B−1=2^(q+1)−2 is 2 modulo 4. Applying Euclid–Euler to 2A forces its power of two to be exactly 2¹, so 2A=6, A=3. Now B=7 forces q=2 and j=4. Conversely σ(6)=12 and σ(28)=56. ∎

At the π crossing, j=4 follows from the cutoff independently of perfect-number conditions, so evenness and perfection are conclusions of that specialization. Odd perfect numbers are not covered by the general classification.

### 4. Integral characterization

For n≥1 define ρ_n(x)=sum of x^(d−1) over positive divisors d>1 of n. Then ∫₀¹ρ_n(x)dx=σ(n)/n−1, by finite summation and the divisor involution d↦n/d. This equals 1 iff n is perfect. This elementary identity does not by itself imply any physical conservation law.

For A=3 the positive integer solutions of CJ−FS=s are S=11n+1 and J=74n+7, n≥0. The preserving ratios increase to 22/7; the last term strictly below π has n=9 and equals 14800/4711. The integral definitions and threshold are specified model conditions. Formal sources: ROVGRID_RationalIntegralClosure.lean and ROVGRID_LatticeGap.lean.

## V. Binary order and normalized operators

### 2. Binary-order equivalence

For x,y in F₂^r and a chosen highest nonzero bit p of x, change only y_p by adding the sum of x_i y_i over i≠p. Call the resulting vector z, and set w=z+x. The transformation is invertible: x=w+z, and the same pivot operation recovers y. The changed bit equals x·y. At the highest differing bit, z precedes w iff x·y=0; x=0 gives equality. Lean verifies the pivot involution, pair equivalence and highest-pivot order for the stated choice condition.

For m=2^r, the number of pairs with x·y=0 is m+(m−1)m/2=m(m+1)/2, since a nonzero x defines a nonzero linear functional. Define T(m)=(m²+m)/2=∫₀ᵐ(x+1/2)dx and R(m)=(7m²−m)/2. Then T+R=4m² and R(2m)=4R(m)+m. At m=16, T=136, R=888. The ambient 4m² partition is defined separately from the m² binary-pair space; the latter alone does not derive the larger ambient space.

### 3. Normalized cyclic trace

Let T be a rational linear functional on d×d rational matrices, d>0, with T(I)=1 and T(XY)=T(YX) for all X,Y. Using matrix units E_ij, cyclicity kills all off-diagonal units and equates all diagonal units. Normalization sets each diagonal value to 1/d. Hence T(X)=Tr(X)/d uniquely.

The concrete rational projectors P,Q,J in ROVGRID_Hopf160Concrete.lean have ranks 36,37,1 respectively and Q=P+J. Under the above trace assumptions T(P)=36/160, T(Q)=37/160, T(J)=1/160. Their normalized trace gap is 1/160; the two numbers satisfy (320x−73)²=1. They are normalized traces, not eigenvalues of the projectors.

## VI. Appendix — combinatorial pairs

For any odd natural A, define s=2A, B=2A+1, C=1+AB, F=BC−s and g=gcd(F,C). The lattice theorem gives g=gcd(A+1,2)=2. Since Bs=2AB=2(C−1), the unordered pair count satisfies

choose(C,2) = C(C−1)/2 = C·Bs/g².

At A=3, C=22, Bs=42, g=2; hence choose(22,2)=22·42/4=231.

Oddness is an explicit hypothesis for the general identity. It is not inferred from 0≠1 or the unit alone. This is a combinatorial consequence, not a physical prediction or a necessary premise of the shell theorem.

Formal source: ROVGRID_CombinatorialPairs.lean. All four named reports passed the integrated audit. This identity is an extension, not a premise of the closure theorem.

## VII. Research appendices (outside the core)

### A. Genetic combinatorics
The four-symbol length-three Hamming graph has 4³=64 vertices and 64×9/2=288 undirected edges. These equal φ(136) and φ(888), respectively. No canonical map, hereditary mechanism or biological necessity is established by the equal counts.

### B. Physical hypotheses and experimental protocol
The primary quantitative conjecture is sin²θW(MZ, MSbar)−|Vus|=1/160. The stronger pair of conjectures identifies the individual parameters with 37/160 and 36/160. A test of the difference does not by itself test both individual values. Specify observable conventions and full covariance in advance. For estimates W,V, the variance of W−V is Var(W)+Var(V)−2Cov(W,V). Under a justified Gaussian approximation, a residual of at least five standard deviations is a proposed strong rejection criterion. The targets were developed with knowledge of prior measurements. Future independent data are the prospective test; a precise match is evidence for the tested relation, not proof of a unique physical ontology. See [independent review and experimental protocol](ROVGRID_FoundationalIdentity.md).

The rational expression 137+36/1000−1/(24×37³)=20823853399/151959000 is an additional inverse fine-structure-constant candidate, with a verified arithmetic comparison to the reference value embedded in the source. Its identification with a measured constant is not derived from the core. See [Alpha](ROVGRID_Alpha.lean) and [GoldenBridge](ROVGRID_GoldenBridge.lean). No complete derivation of the Standard Model, gravity or all natural laws is claimed.

## VIII. Theory map
- Binary affine family + shell balance on the declared domain → unique (A,k)=(3,2) → self-duality and 1024=136+888.
- Orthogonal completeness as an independently specified condition → A=3; not a deduction from 0≠1 alone.
- Selected A + rational lattice + π cutoff → s=6, j=4, ΔD=28, ΔN=88. Simultaneous even perfection selects (A,j)=(3,4).
- Selected affine code + standard Construction A → E8; explicit finite Hopf and trace constructions → 1/160.
- Odd A + lattice arithmetic → unordered-pair identity; A=3 → 231.
- Totient, genetic and physical correspondences have their separately stated status.

## IX. Integrated formal verification

| Audit group | Named statements |
|---|---:|
| SingleClosure | 10 |
| RationalIntegralClosure | 16 |
| LatticeGap | 26 |
| TraceUniqueness | 9 |
| TrigonometricEquivalence | 10 |
| CombinatorialPairs | 4 |
| **Total** | **75** |

[Single integrated successful CI run](https://github.com/RovGrid/Theory-1/actions/runs/49104890823). Verified source commit: `0069dcf796026b29b54115be67eb3cbdb5ef85bf`. All 75 named reports depend only on standard Lean axioms (propext, Classical.choice, Quot.sound, as applicable); none depends on sorryAx or project-specific axioms. The complete workflow also checks auxiliary files; 75 is the count of the six selected audit groups, not the total number of declarations. The prose manuscript is not itself machine-checked. The standard E8 classification and explicitly analytical corollaries retain their stated status. See [audit transcript](ROVGRID_VERIFICATION.md). The original CI history is retained. This documentation release leaves the verified Lean files and workflows unchanged.

## X. References
- Euclid, Elements, IX.36; Euclid–Euler theorem (Mathlib Archive.Wiedijk100Theorems.PerfectNumbers).
- Reed, I. S. (1954), A class of multiple-error-correcting codes and the decoding scheme, IRE Transactions on Information Theory 4, 38–49.
- MacWilliams and Sloane (1977), The Theory of Error-Correcting Codes, North-Holland.
- Conway and Sloane (1999), Sphere Packings, Lattices and Groups, 3rd ed., Springer.
- [Lean 4](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4).
- ROVGRID proof modules at the verified commit above.

No claim of peer review, independently established novelty, or experimental confirmation is made.
