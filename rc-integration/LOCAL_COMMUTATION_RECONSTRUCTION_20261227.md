# ROVGRID — Local Commutation Reconstruction Theorem
Author's extension, 27 December 2026. Analytical proof, pending Lean verification. Staged separately from the running 172-module MasterAll audit at 80b7c24.

## Model and theorem
Let I be a finite set of coordinate indices, X_i arbitrary address sets, S a subset of their Cartesian product. The induced undirected graph on S has an edge exactly when two distinct states differ in one coordinate. For p in S write p[i←a] for replacement of coordinate i. Local square closure means that for every p in S, distinct i,j and values a in X_i, b in X_j different from p's corresponding values, if both p[i←a] and p[j←b] belong to S, then p[i←a,j←b] belongs to S. This is a local structural requirement, not a physical law inferred from the unit alone.

The following are equivalent:
(1) S satisfies local square closure.
(2) Each graph-connected component C equals the Cartesian product of its coordinate projections.

Proof (1)→(2). Take a finite path in C. Consecutive steps along distinct axes i,j may be swapped: at the intermediate vertex, reverse the first move and take the second. These are two outgoing moves on distinct axes. Square closure supplies the opposite corner, which is the intermediate state for the swapped pair. Both swapped edges exist by the induced graph definition; endpoints are unchanged. Therefore adjacent swaps reorder the finite list of axis labels arbitrarily while preserving the order of moves within each axis. For any two vertices p,q in C and any subset J of the axes, reorder all steps whose labels lie in J before the other steps. The intermediate vertex has q's coordinates on J and p's coordinates elsewhere and belongs to C. Thus C is closed under coordinate recombination. Given a target tuple whose coordinate values belong to the coordinate projections of C, choose one witness for each coordinate and recombine one coordinate at a time, starting at any vertex in C. Since I is finite, this constructs the target in C. The reverse inclusion is immediate.

Proof (2)→(1). The two outgoing neighbors of p are in its component, which is a full product, so their opposite corner is in the same component. Hence local square closure.

Finiteness is needed for the unrestricted full-product conclusion. For infinitely many binary coordinates, the set of finite-support binary sequences is connected by finite paths and is square-closed, but its coordinate projections have full infinite product. More precisely, in arbitrary dimension C equals the product of its projections restricted to the finite-coordinate-difference class of any base vertex in C. This follows by the same finite recombination argument.

Reversibility/induced edges are important: in a restricted directed transition system, vertex membership alone does not license both swapped edges. Use the stated model or explicitly require reversible moves and completion by actual edges.

## Application to the vessel
With the three coordinate projection sizes 8, 20, 26 from the declared skeleton model, connectivity and local square closure imply full independent addressing. Consequently (x,y,z)=(8,20,26), |S|=4160. The number Λ of tagged coordinate lines (one maximal line for each choice of the other coordinates) is 20×26+8×26+8×20=888. This is not the number of individual one-coordinate edges; that count is 4160×(7+19+25)/2=106080. The count 888 is also the number of tagged pair choices. These are two descriptions of the same objects, not independent evidence.

## Negative controls
Connectivity alone is insufficient: {00,10,01} is connected but lacks the fourth corner. Square closure alone does not imply a single global product: {00,11} has two singleton components. The theorem is an exact equivalence, so it replaces a global free assembly hypothesis by a local equivalent structural requirement plus connectivity, not a derivation from no assumptions. It applies to arbitrary finite numbers of axes and does not select the number of axes.

## Independent finite check
Exhaustively enumerated all nonempty subsets of four products: 2×2 (15 subsets, 11 satisfy both equivalent conditions); 2×3 (63, 33); 2×2×2 (255, 83); 2×2×3 (4095, 521). Total 4428 subsets; 648 satisfy both; zero disagreements. Computed local squares directly from coordinate-difference adjacency, and tested each connected component's size against the product of its projection cardinalities. This is a separate regression check, not a general proof certificate. Author's separate 4876-subset test remains reported, not independently reproduced.

## Integration instructions
Reuse IndependentTransitionCover for the maximal-line identification and DynamicCuboidClosure for concrete skeleton sizes. ExactVesselReconstruction currently assumes FreeAssembly and full pair projections; this theorem supplies a local-to-global route under its stated alternative hypotheses. Do not delete or count the previous conditional theorem as independent evidence of the same conclusion. Formalize using finite coordinate updates, path swapping or transport along reversible paths, and finite recombination. Require exact-source manifest update and full six-kernel replay before inclusion in the final certified release. This research branch does not alter the active MasterAll commit.

ROVGRID — ONE SOURCE. INFINITE GROWTH. PRESERVED RELATIONS.
