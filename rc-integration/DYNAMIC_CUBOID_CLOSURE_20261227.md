# ROVGRID — Dynamic Cuboid Closure | 27 December 2026
Author-supplied result; independent finite audit and analytical refinement. Candidate, not a release certificate.

Unit •=1, b=2, c=3. A=d=c is conditional on the previously declared scalar and dimension selection conditions. Reserve x,y,z for cuboid edge lengths. For states use p,q,r. Let Ω={−1,0,1}³; S₀,S₁,S₂ are the cells with at least 3,2,1 nonzero coordinates (respectively 8,20,26). Local motion changes one coordinate by one unit. Assume all allowed moves can be chosen and the player retains three successive observations p∈S₀, q∈S₁, r∈S₂. The budget k is a nonnegative integer, at most k steps for EACH transition; intermediate states are unrestricted unless explicitly specified.

D(p,q)=sum_i |p_i−q_i|. In the full grid the shortest path length equals D, since every move changes one coordinate by one and coordinatewise monotone adjustment attains D. Define T(k) by D(p,q)≤k and D(q,r)≤k. The largest distance is 2d=6. Opposite corners give a witness for failure at every k<6 (choose r=q). For k≥6 each pair of successive observations is reachable and the two paths concatenate. Thus T(k)=S₀×S₁×S₂ iff k≥6. This is a conditional derivation of complete addresses; it does not require 888 as a premise. Minimal coordinatewise address dimensions (x,y,z)=(8,20,26); 4160 triples and 160+208+520=888 tagged pair addresses.

## Shell-only path theorem
For boundary states p,q with at least two nonzero coordinates in p, choose a nonzero coordinate j of q and a nonzero coordinate i of p distinct from j. Adjust coordinate j monotonically to q_j while i stays fixed, then adjust all remaining coordinates monotonically while j stays fixed. This path avoids the origin and has length D. Both required transitions have a starting point with at least two nonzero coordinates. Thus removing the origin preserves all the relevant distances and all T(k), not merely the final count. For general boundary endpoints this is false: the three unordered pairs of opposite face centers have full-grid distance 2 and shell-only distance 4. The lower bound follows because two steps force the origin; a detour in a different coordinate attains four. All other pairs admit a shortest path: keep a common same-sign nonzero coordinate fixed or use distinct nonzero coordinates as above. This is a negative control.

## Independent exhaustive audit
All 4160 triples at each of seven budgets, plus breadth-first shortest-path search on the 26 shell vertices. Exact results (k, triples, p-q, p-r, q-r, tagged pair total):
0,8,8,8,8,24
1,152,32,80,92,204
2,584,56,176,212,444
3,1880,104,208,356,668
4,2960,128,208,464,800
5,3896,152,208,512,872
6,4160,160,208,520,888
Shell-only audit agrees for all seven rows. Pair projections do not include a requirement that observations be adjacent in the triple; p-r may be two transitions apart.

## Sharp counterexample to inference from pair counts
Label S₀ by 0..7, S₁ by 0..19 and S₂ by 0..25. Choose precisely one triple ((j+l) mod 8,j,l) for every j,l. All 520 q-r pairs occur, all 160 p-q pairs occur because varying l covers all eight residues, and all 208 p-r pairs occur because varying j covers all eight residues. 520 is minimal for full pair projections since q-r alone has 520 distinct pairs. The set is not the full product. This demonstrates that 888 alone does not prove completeness.

## Scope and relation to earlier results
The address-product theorem previously required coordinatewise independent choices. The dynamic theorem derives those choices from the explicit local motion, reachability budget, and three-observation memory model. It does not derive those model conditions from the unit alone, nor establish that nature realizes them. At k=6 the previous frame identity 4(8+20+26)=216=6³, square-plus-unit 6²+1=37 and double-minus-unit 73 are numerical bridges under the selected model, not independent proofs of the same selection. Keep the game/player/played interpretation separate from mathematical hypotheses.

The companion DynamicCuboidClosure.lean contains five finite/arithmetic theorem candidates covering skeleton counts, diameter, witness, the unbounded natural-budget equivalence, and address arithmetic. It formalizes the distance predicate, not the local-path equivalence, shell path proof, entire enumeration table, or sharp 520 witness. Those remain analytic/computational claims until separately formalized. The previous 165-module FinalAll manifest remains byte-identical; no six-kernel certificate is claimed for the annex. Include only after actual Lean and scope review.
