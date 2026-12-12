# Necessity search — discovery task
Question: Can affine self-duality and scale closure be replaced by weaker, independently motivated principles?

1. Test whether minimum dimension with pairwise orthogonality of the entire affine evaluation code selects A=3. The Z3 script includes exact finite generator Gram enumeration for A=1,...,8, including a counterexample at A=4 to self-orthogonality implying self-duality. The general overlap parity arithmetic is submitted to Lean, but its identification with every affine generator inner product for arbitrary A remains a separate proof obligation. Minimality is an additional selection principle.
2. Test alternative scale constraints: cubic volume equals square area (as counts, not physical quantities with different units); half-shell equals triangular count. SymLean factors the equations. Z3 tests positive roots and alternatives. Lean attempts exact equivalences with shell balance. These criteria are equivalent on positive k, not independent evidence; none is established by distinction alone.
3. Seek countermodels and report them rather than assuming the desired result. The existing Foundation2 theorem distinction_not_unique already blocks unrestricted uniqueness from 0≠1.

Do not change main. No physical conclusion follows from these computations.