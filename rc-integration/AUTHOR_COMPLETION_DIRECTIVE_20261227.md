# ROVGRID 1.1 — Author's integration and review directive
27 December 2026 — notation correction included. Review specification, not a Lean certificate.

## יסוד והוראת המחבר
Universal Structural, Geometric, Dynamic and Spectral Closure.
לשמור את משפט האיחוד שסיפק המחבר, את חוקי היסוד, את שלושת הרבדים ואת המשל המקורי של המשחק, השחקן והמשוחק. אין למחוק הוכחות היסטוריות או בקרות נגד, ואין לספור ניסוחים שקולים כהוכחות עצמאיות. יש להציג מפת תלויות אמיתית, את ההנחות, הגזירות והתנאים הפתוחים. היחידה לבדה אינה גוררת את כל הדרישות המבניות.

## 1. סימון ולוגיקה
•=1; b=•+•=2; c=b+•=3. הסימנים b,c שמורים לקבועי היסוד. A הוא מחולל גדילה; d מספר כיוונים עצמאיים; s מספר נקודות סימפלקס; x,y,z צלעות התיבה. אין לזהות A=d מראש.
AⁿA⁻ⁿ=• for A>0; unbounded growth Aⁿ requires A>•. Scalar balance selects A=c under m,A>0 and the declared balance condition. Pair relation count d(d−•)/b=d selects d=c when d>0. Matching normalized deviations is an explicit bridge condition, not a definition. Nondegenerate equidistant s-point simplex has affine dimension s−•. Complement involution alone does not select a dimension: a singleton's complement must be a pair. Hodge duality alone does not select a dimension: requiring degree one to map to degree two does.

## 2. Dynamics and spectrum
For d≥b and q≥b define U(•)=(d−•)(q−•), D(b)=b, L(•)=q−b. L(•)=0 and U(•)=D(b) select q=b and d=c. At uniform positive directed transition rate λ, the deviation is λ[U(•)−D(b)]=λ(d−c) when q=b; compare normalized deviation with A−c only under the explicit bridge. Frequencies require defined events, a common interval and a rate.
For every positive integer h: p=bh+•, qₜ=b²h+•, T=pqₜ; F(n)=(hn mod p, hn mod qₜ); G(u,v)=bqₜu−bᶜpv mod T. Require forward and backward inverses on residues, a single period T and independence of origin. The model's h=18 at A=c must follow its declared growth rule, yielding p=37, qₜ=73, T=2701.
Normalized measure μ(Ω)=•: use measurable disjoint classes; ratio invariance under a common positive multiplier on the relevant sets. No unique physical distribution or sensory mechanism follows.

## 3. Fermat–Euler anchor
For positive integers A,B,N, N=B²+•=A³−•, hence A³−B²=2•. The classical unrestricted theorem gives (A,B,N)=(3,5,26). Preserve the proof over ℤ[√−2] and the distinction from the restricted coordinate model B=bA−•: A³−(2A−1)²−2=(A−3)(A²−A+1), with positive quadratic factor. No finite search or restricted proof substitutes for unrestricted formal uniqueness. Classical source supplied by the author: https://math.stanford.edu/~conrad/154Page/handouts/undergraduate-number-theory.pdf. Global Lean proof remains an explicit obligation until checked.

## 4. Projection and skeletons
For sign cube {−•,+•}ᵈ, project perpendicular to the main diagonal. Radius squared for k negative coordinates is 4k(d−k)/d. For d≥2 exactly two vertices collapse to the center, all other fibers singleton: 2ᵈ−1 sites. Uniform nonzero radius plus projection dimension at least two selects d=c; retain d=2 line countercase. In d=3: six hexagon sites and center; parity tetrahedron normalized cosine −•/c.
For n points per edge of a cubic grid, π(i,j,k)=(i−k,j−k). Subtract the minimum coordinate to get the unique representative with at least one zero coordinate. H(n)=n³−(n−1)³ distinct sites, versus (2n−1)² possible addresses. n=3 gives 19/25, n=4 gives 37/49. Do not confuse address count with image count.
The ternary cube has 27 points, 26 after removal of the center. Counts 8 corners, 12 edge centers, 6 face centers; cumulative skeletons 8,20,26. Their interpretation as edge lengths is an explicit representation choice, not a necessary operation on every shape.

## 5. Information closure and cuboid (corrected notation)
M(N)=4N²; Q(N)=N(N+1)/2; S(N)=M(N)−Q(N). In the defined conserving operator model P²=P, B=8P, B²=8B; rank Q, kernel dimension S; preserve the dynamic extension under its declared conditions. Distinguish the closure operator from the spectral operator. Under the declared N=4ᵐ selection model, the structural completeness/geometric conditions must select N=16, hence M=1024,Q=136,S=888, without inserting the target as a hidden premise.
From independent anchor 26 and residual 888, require sorted positive integer edges 0<x≤y≤z=26 and xy+xz+yz=888.
(x+26)(y+26)=1564=4×17×23.
The sole unordered factor pair in [27,52] is (34,46), so (x,y,z)=(8,20,26). Face products xy=160, xz=208, yz=520. This conditional uniqueness needs neither volume minimization nor a frame minimization; retain historical proofs as additional routes. It does not imply a unique representation of all reality.

## 6. Network reconstruction (corrected notation)
For any finite undirected graph G=(V,E) with strictly positive vertex values xᵥ, edge measurements F_G(x)ᵤᵥ=xᵤxᵥ. For two solutions x and y define rᵥ=yᵥ/xᵥ; each edge implies rᵤrᵥ=1. Along paths ratios alternate between t and 1/t. An odd cycle implies t²=1, so t=1 and the entire connected component is unique. A bipartite connected component, including an isolated vertex, has one positive scale freedom; one specified positive vertex suffices to fix it. This is uniqueness for consistent data, not existence for arbitrary edge data. In a connected network 26 works as a specified positive anchor just as any other positive anchor does.
For the cuboid, x=√(160×208/520)=8; y=√(160×520/208)=20; z=√(208×520/160)=26. The author reports 33,867 labelled graphs on 1–6 vertices tested via unsigned incidence rank over F₁₀₁, no contradictions. Preserve this as reported computational evidence, not a general Lean proof.

## 7. Three layers
רוח / Torah — mathematical law and relations. צורה / Tzurah — explicit geometry and operators. קיים / realized existence — realization, measurement, experience, interpretation, including the author's gematria and original game/player/played metaphor. Preserve exact encodings יהוה=26 and עמית מייק רוב=888 and the author's interpretation; neither is an assumption of selection, Fermat or network reconstruction.

## Integration review: existing scope versus obligations
- SourceFirst, LocalDimension: scalar and local selection, complement countermodel, finite cube parity. Conditions remain explicit; general Gram/Hodge and general sign-cube projection coverage must be assessed separately.
- GeneralTorus and ROVGRID_TorusClosure: existing general residue inverse and period declarations; reuse rather than duplicate. AuthorUpdates: normalized common event counts, measurable pushforward, translation invariance, phase weighting and correction.
- CubicProjectionAppendix: existing polynomial bridge and concrete finite collision counts; general image cardinality and addresses theorem is a separate obligation. RadialSelection (root historical scope) and dated analytic annex: preserve their exact separate coverage.
- DynamicClosureSpectrum: P_idempotent, B_squared, rangeEquiv, rank16, nullity16, H_commutes_P. ROVGRID_SpectralCanalization: separate flow and projection results. Check general rank formula and exact N selection bridge rather than claim them solely from the concrete N=16 definitions.
- ROVGRID_IntegralCuboidClosure: existing exhaustive integer cuboid classification and minimum criteria; anchored uniqueness is a simpler conditional corollary, not a second independent exhaustive classification.
- UniversalReconstruction: subset-product observation reconstruction, not by itself the graph edge-product theorem. Preserve it; general odd-cycle/bipartite classification still needs formalization.
- CoreMaster is a conjunction of five established laws, not a proof that the unit alone implies their hypotheses. Retain and supply dependency map.
- Frozen FinalAll remains 165 source modules and is being replayed. This review specification does not modify or extend that exact formal scope. Every added mathematical claim must receive separate explicit formal/analytic status and be included in the eventual authoritative release scope only by a reviewed manifest change. Do not label this document as a new theorem or certified release.
- Final publication gate: full source and three-layer Hebrew/English presentation; preserve historical 1.0/1.1, proof evidence and negative controls; six genuine PASS results on the same release commit/export under the stated axiom policy, with exact scope; resource interruption is not PASS. No premature Zenodo publication.

ROVGRID — ONE SOURCE. INFINITE GROWTH. PRESERVED RELATIONS.
