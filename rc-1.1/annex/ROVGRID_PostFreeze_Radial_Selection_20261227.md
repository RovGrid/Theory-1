# ROVGRID — Post-freeze candidate: Diagonal Projection Radial Selection
Author's research conversation: https://chatgpt.com/c/6b2bc088-0074-83e8-bdc7-24b96e984659?messageId=6108f1a0-c920-4c84-9604-cfee56b96e57
Frozen release candidate: 165 module/target names, ZIP SHA256 88688b7a715cf388bb3532300179d4b23a22130f5c701e6c2e66fb0cb6e7076b. This separate candidate must not invalidate the frozen evidence or be counted as already integrated.

## Geometric theorem
Let d≥2 and V={−1,+1}^d. Let e=(1,…,1) and P(v)=v−(v·e/d)e, the orthogonal projection onto e⊥. Its image has 2^d−1 points. Indeed P(v)=P(w) iff v−w is a constant vector; the only distinct binary vertices with this property are the two all-equal vectors ±e. Both project to zero; all other fibers are singletons.
If v has k negative coordinates, ||P(v)||²=d−(d−2k)²/d=4k(d−k)/d.
All nonzero image points are equidistant from zero iff d∈{2,3}. For d≥3, k=1 and k=2 both occur, equality forces d−1=2(d−2), hence d=3; conversely k=1 and k=2 exhaust d=3. For d=2 only k=1 occurs: the image is a line, not a nondegenerate planar polygon. Thus adding dim(e⊥)≥2 selects d=3 uniquely.

For d=3 the six nonzero points have equal norm squared 8/3; they lie in the 2D plane and form a regular hexagon, being the three vectors (2/3,2/3,−4/3) and permutations and their negatives. The pairwise dot products at adjacent angles are 4/3, so the consecutive angle is 60°. The two collapsed cube vertices share origin. The resulting seven-point arrangement is the first centered hexagonal lattice pattern. Extending that lattice by concentric rings of 6r points is an additional declared growth rule; then H(A)=1+3A(A+1), and at A=3 counts 37. Two such 37-point sets with exactly one shared point have union 73. This does not conflate geometric dimension d with growth A.

## Tetrahedral angle
Two alternate cube vertices (1,1,1),(1,−1,−1) have scalar product −1 and squared norm 3. Hence cos θ=−1/3. θ≈109.47122063449069°; 110°−θ≈0.5287793655093083°. This difference is a defined comparison, not a natural angle law; assigning the integer count 37+73 to degrees remains unproved. Degree conversion is conventional. Do not claim physical resolution or self-identity from it.

## Independent exact computation
Enumerated 8,188 vertices d=2..12 using integer scaled coordinates dP(v), checked formula, image cardinality, fibers, and unique-radial condition. Distinct nonzero radii counts d=2..12: 1,1,2,2,3,3,4,4,5,5,6. Zero contradictions. This is finite computational evidence accompanying the analytic proof; Lean compilation not executed on this post-freeze candidate.

## Release decision
Place in a dated research addendum / next release queue, unless the author and Codex explicitly decide to incorporate it in the last frozen 1.1 acceptance revision. It is an additional conditional selector, not a correction of the existing core. No third-party novelty claim. Formalize projection fibers, norm identity, radial equivalence including d=2 control, and regular hexagon in the requested verification scope before claiming PASS.
