# ROVGRID — Parity Lock

Author: Amit Mike Rov

For the explicit affine-code Gram matrix G, define qG(x) = xᵀGx/2 mod 2 on binary coordinates. The even diagonal ensures this is well-defined on the lattice modulo twice the lattice. The existing Gram and inverse certificates establish the even unimodular construction. This appendix tests a new explicit basis change with columns [7,24,124,188,11,36,125,194] (binary masks) to the split hyperbolic form qH(x)=Σ x_i x_(i+4), i=0,…,3.

An independently checked enumeration gives 136 zeros for qG, and the explicit basis map is bijective and preserves the quadratic values. The actual elliptic alternative is qE=qH+x_0+x_4, not the affine complement 1+qH. Both quadratic forms vanish at the origin. They have the same nondegenerate polar form; qE has one anisotropic plane and three hyperbolic planes. Their Witt indices are respectively four and three. The elementary count is (4⁴+2⁴)/2=136 versus (4⁴−2⁴)/2=120. With two fixed gate bits, the complements in 1024 are 888 and 904.

The code spanned by 11000000,00110000,00001100,00000011 is self-dual but has weight two. Thus binary self-duality does not imply doubly-even weights. The standard integer lattice Z⁸ is odd unimodular. The corrected selection principle is the specific doubly-even affine-code construction and its Gram form, not self-duality alone. A general condition of a four-dimensional totally singular subspace likewise distinguishes the two nondegenerate quadratic types, conditional on the specified eight-dimensional space.

The finite Lean certificates and independent Z3/enumeration must pass CI before claiming formal verification. This does not establish that the affine closure, rank eight, two gate coordinates, or the physical interpretation follow from binary distinction alone. The frozen main branch is unchanged.
