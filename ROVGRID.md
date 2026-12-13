# ROVGRID
## A unified mathematical framework of binary affine closure and geometric invariants
**Amit Mike Rov — independent researcher**

### Abstract
We specify a binary affine evaluation family, select an integer dimension A≥2 and a rational scale k≥1 by one geometric shell-balance condition. The unique admissible pair is (A,k)=(3,2), and affine self-duality follows. This yields a partition of 1024 into 136 and 888. Explicit constructions of an exceptional lattice Gram form, Boolean functions, Euler totient invariants and finite Hopf projectors provide additional exact results. The normalized projector rank polynomial is (320x−73)²=1. Physical identifications are proposed as falsifiable extensions, not as consequences of arithmetic alone. The central mathematical statements and auxiliary certificates have been checked by Lean 4; Z3 and SymLean provide independent auxiliary checks, not prerequisites of the Lean proof.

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

Formal verified source: [SingleClosure](ROVGRID_SingleClosure.lean). The theorem equivalent_admissibility proves equivalence with the original admissible parameter set, and foundation_single restates the complete original aggregate certificate with the new hypotheses. The mathematical source revision 0ac452a1997ee1bd09472fa4b356d08b0597ecb1 passed the complete Lean workflow (run 49021587995) on 12 December 2026 UTC / 13 December in Thailand. Z3 run 49021587984 also succeeded; SymLean run 49021588051 is an auxiliary discovery check and is not required for the Lean proof. The ten SingleClosure axiom reports contain only standard Lean axioms and no sorryAx.

### Equivalent formulations, not extra axioms
For k>0, each of the following selects exactly k=2: 128k³=256k²; 16k³+4k=32k²+4k; the shell-balance equation above. The equalities compare dimensionless counts. They are equivalent, not three independent empirical confirmations. For two distinct affine coordinate generators their overlap count is 2^(A−2) when A≥2; it is even iff A≥3. Exact generator-product enumeration for A=1 through 8 confirms the first self-orthogonal affine dimension is 3, whereas A=4 is self-orthogonal but not self-dual. The general overlap arithmetic is formally verified; the general identification of all generator products with that arithmetic is not asserted to have a separate Lean proof. Neither the unit-scale restriction nor the shell family follows from bare distinction. A real-valued subunit solution exists for A=4; this is not a rational countermodel. [Necessity search](ROVGRID_NecessitySearch.md).

## II. Exact mathematical extensions
The following are specified constructions within the research framework, with additional definitions indicated. A conjunction of exact results or equality of counts is not by itself a canonical map or a derivation of every construction rule from the core.

### A. Exceptional lattice and Boolean geometry
The binary affine code RM(1,3) has length 8, dimension 4, and weight distribution 1,14,1 at weights 0,4,8. It is doubly even and self-dual. The explicit Construction A Gram certificate is integral, even, positive definite and unimodular, using the verified inverse and positive LDL certificates. Identification with E8 uses the standard classification of positive definite even unimodular lattices of rank eight; the classification theorem is not claimed as a new formal proof. See [AffineCubeE8](ROVGRID_AffineCubeE8.lean) and [MinimalAffineClosure](ROVGRID_MinimalAffineClosure.lean).

The explicit mod-2 Gram quadratic form is isometric to the hyperbolic form consisting of four binary pair products. The zero count is (4⁴+2⁴)/2=136, with 120 nonzero-value states. Introduce two gate bits and select the zero form only when both gate bits are zero. The resulting Boolean function on ten variables has weight 136 and complement 888. Its minimum polynomial degree is 4: an explicit degree-four polynomial attains this weight and the general cubic exclusion is formally proved. The gate choice is an additional construction; unrestricted binary functions are not forced to have this weight. See [ParityLock](ROVGRID_ParityLock.lean), [BooleanDistinction](ROVGRID_BooleanDistinction.lean) and [BooleanLowerBound](ROVGRID_BooleanLowerBound.lean).

### B. Arithmetic and codon graph
Euler's totient function gives φ(136)=64, φ(888)=288 and φ(1024)=512, hence deficit 160. For the independently defined four-symbol length-three Hamming graph there are 64 vertices and 288 unordered single-symbol-substitution edges, since each vertex has nine neighbors. These counts describe the codon graph, not biological selection, dynamics or causality. The totient split is not unique: the split (160,864) also has totients (64,288). See [EulerTotient](ROVGRID_Euler_Totient.lean).

### C. Discrete geometry and projectors
Construct the radius-three boundary of the four-dimensional integer cube, quotient by antipodal pairs, and use the specified finite Hopf key and orbit grouping. This gives 1776 boundary points, 888 projective representatives, 358 base keys, and a 160-row sector consisting of 40 fibers of size four. Averaging over fibers, orbit groups and the total sector gives the verified projectors F,G,J; P=F−G, Q=P+J have ranks 36 and 37. The normalized rank polynomial is

(160x−36)(160x−37)=0 ⇔ (320x−73)²=1.

Its roots are 36/160 and 37/160, with separation 1/160. This is a polynomial of normalized ranks, not a claim about the eigenvalues of P and Q. See [HopfEnumeration](ROVGRID_HopfEnumeration.lean), [Hopf160Concrete](ROVGRID_Hopf160Concrete.lean) and [Foundation2](ROVGRID_Foundation2.lean). The equality of the Euler deficit with the row count is an exact numerical bridge, not a canonical identification of the underlying sets.

### D. Phase, geometry and dynamics
[Phase](ROVGRID_Phase.lean), [E8Phase](ROVGRID_E8Phase.lean), [E8FoldBridge](ROVGRID_E8FoldBridge.lean), [E8Fingerprint](ROVGRID_E8Fingerprint.lean), [GeometryExtension](ROVGRID_GeometryExtension.lean) and [DynamicsAudit](ROVGRID_DynamicsAudit.lean) contain the explicit phase, finite orbit, geometric and dynamical constructions. Their own definitions and hypotheses govern their scope. The finite orbit correspondence alone is not a metric or additive isomorphism. Phase symmetry alone cannot fix physical masses, couplings or mixing, as shown by [IdentifiabilityAudit](ROVGRID_IdentifiabilityAudit.lean).

## III. Physical extensions and experimental protocol
The primary quantitative conjecture is sin²θW(MZ, MSbar)−|Vus|=1/160. The stronger pair of conjectures identifies the individual parameters with 37/160 and 36/160. A test of the difference does not by itself test both individual values. Specify observable conventions and full covariance in advance. For estimates W,V, the variance of W−V is Var(W)+Var(V)−2Cov(W,V). Under a justified Gaussian approximation, a residual of at least five standard deviations is a proposed strong rejection criterion. The targets were developed with knowledge of prior measurements. Future independent data are the prospective test; a precise match is evidence for the tested relation, not proof of a unique physical ontology. See [independent review and experimental protocol](ROVGRID_FoundationalIdentity.md).

The rational expression 137+36/1000−1/(24×37³)=20823853399/151959000 is an additional inverse fine-structure-constant candidate, with a verified arithmetic comparison to the reference value embedded in the source. Its identification with a measured constant is not derived from the core. See [Alpha](ROVGRID_Alpha.lean) and [GoldenBridge](ROVGRID_GoldenBridge.lean). No complete derivation of the Standard Model, gravity or all natural laws is claimed.

## IV. Verification and open problems
Reproduce the pinned workflows and inspect theorem dependencies. [Unified verification record](ROVGRID_VERIFICATION.md). The foundational audit comprises 17 theorem reports; the necessity extension adds five; Single Closure adds ten. These 32 named audit entries contain only propext, Classical.choice and Quot.sound as applicable, with no sorryAx. The full successful run contained 345 reports for 250 distinct named statements and no reported sorryAx; five historical E8Fingerprint statements use native bv_decide-generated dependencies. The 18,252 build jobs include dependencies and are not a theorem count. See the verification record for scope. No peer review or experimental confirmation is claimed.

Open questions: derive or independently motivate the affine family, shell balance and unit-scale domain from a more primitive principle; establish canonical maps wherever structural identity rather than matching counts is proposed; derive physical dynamics and observable identifications. Bare distinction has models of different cardinalities. That obstruction is explicitly formalized and retained.

Foundational research hypothesis: Nature did not choose its architecture. Nature is its architecture. This is a research objective subject to mathematical and experimental scrutiny, not a proved conclusion.

## V. Rational integral closure — verified extension

The dimension selected by the shell theorem also supplies A=3 to the explicitly defined integral construction B=1+2A, C=1+A(2A+1), F=BC−2A. Under the conservation condition CJ−FS=2A, positive integer solutions at A=3 are exactly S=11n+1, J=74n+7 for n≥0. Their ratios Q=FS/(BJ) increase strictly toward 22/7, and Q(n)<pi iff n≤9. The unique maximal term below pi is 14800/4711. The integral definitions and conservation condition remain explicit, not consequences of bare distinction. [Full manuscript](ROVGRID_RationalIntegralClosure.md); [verified source](ROVGRID_RationalIntegralClosure.lean). Lean run 44 succeeded at bdd92dc3b78fd41d623dca1df669c989775c0c52; see verification record.
