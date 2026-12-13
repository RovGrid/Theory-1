# ROVGRID 2.0 — Affine, Binary-Order and Operator Structures

Amit Mike Rov | December 13, 2026 | Research preprint

## Abstract

We record algebraic structures associated with the selected shell solution: the affine [8,4,4] code, a binary pivot involution, a triangular integral partition, and uniqueness of a normalized cyclic trace on a rational matrix algebra. The trace gap 1/160 is an exact consequence of specified projectors. It is not a derivation of measured physical couplings.

## 1. Affine code and lattice

At A=3, RM(1,3) has length 8 and dimension 4. Its 16 codewords have weights 0, 4 or 8, with enumerator 1+14z⁴+z⁸. It is doubly even and self-dual. The standard scaled Construction A lattice (integer vectors reducing to the code modulo 2, scaled by 1/√2) is the even unimodular E8 lattice up to isometry, by the classical dimension-eight classification. The repository formalizes selected code and lattice Gram properties; the classification is used as a standard mathematical result, not asserted here as a new Lean formalization.

## 2. Binary-order equivalence

For x,y in F₂^r and a chosen highest nonzero bit p of x, change only y_p by adding the sum of x_i y_i over i≠p. Call the resulting vector z, and set w=z+x. The transformation is invertible: x=w+z, and the same pivot operation recovers y. The changed bit equals x·y. At the highest differing bit, z precedes w iff x·y=0; x=0 gives equality. Lean verifies the pivot involution, pair equivalence and highest-pivot order for the stated choice condition.

For m=2^r, the number of pairs with x·y=0 is m+(m−1)m/2=m(m+1)/2, since a nonzero x defines a nonzero linear functional. Define T(m)=(m²+m)/2=∫₀ᵐ(x+1/2)dx and R(m)=(7m²−m)/2. Then T+R=4m² and R(2m)=4R(m)+m. At m=16, T=136, R=888. The ambient 4m² partition is defined separately from the m² binary-pair space; the latter alone does not derive the larger ambient space.

## 3. Normalized cyclic trace

Let T be a rational linear functional on d×d rational matrices, d>0, with T(I)=1 and T(XY)=T(YX) for all X,Y. Using matrix units E_ij, cyclicity kills all off-diagonal units and equates all diagonal units. Normalization sets each diagonal value to 1/d. Hence T(X)=Tr(X)/d uniquely.

The concrete rational projectors P,Q,J in ROVGRID_Hopf160Concrete.lean have ranks 36,37,1 respectively and Q=P+J. Under the above trace assumptions T(P)=36/160, T(Q)=37/160, T(J)=1/160. Their normalized trace gap is 1/160; the two numbers satisfy (320x−73)²=1. They are normalized traces, not eigenvalues of the projectors.

## 4. Physical identifiability

Identifying 37/160 with an electroweak mixing parameter is an additional hypothesis. Algebraically h²/(g²+h²)=37/160 iff h²/g²=37/123 for g>0. The matrix trace theorem does not enforce that coupling ratio. No physical law or experimental agreement is inferred here. The cited code and E8 construction are classical mathematics, not claims of discovery by ROVGRID.

## 5. Verification

ROVGRID_AffineCubeE8.lean; ROVGRID_Hopf160Concrete.lean; ROVGRID_TraceUniqueness.lean; ROVGRID_TrigonometricEquivalence.lean. Trace audit [run 60](https://github.com/RovGrid/Theory-1/actions/runs/49076424928), binary-order and integral audit [run 66](https://github.com/RovGrid/Theory-1/actions/runs/49080704530). The code uses the hypotheses stated above. This is a preprint, not a peer-reviewed physical theory.

## References

- Conway, J. H. and Sloane, N. J. A. (1999). Sphere Packings, Lattices and Groups, 3rd ed. Springer.
- MacWilliams, F. J. and Sloane, N. J. A. (1977). The Theory of Error-Correcting Codes. North-Holland.
