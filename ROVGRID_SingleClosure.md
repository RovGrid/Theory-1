# Single closure: derivation of affine self-duality

Work in the declared shell family, A an integer >=2 and k rational >=1. No self-duality condition is imposed.

Let a=A, d=a-1, R=(a+1)k. Let D(n)=(n+1)^(A+1)-(n-1)^(A+1).
The balance is equivalent to d D(ak)+D(dk)=d^3 R^A.

For x>=y>=0, x^(A+1)-y^(A+1) <= (A+1)(x-y)x^A (telescoping). Both centers ak and dk have n-1>=0 and n+1<=R, since k>=1. Consequently each D(n)<=2(a+1)R^A. The left side of the scaled balance is at most 2a(a+1)R^A.

For A>=5, d^3-2a(a+1)=a^2(a-5)+a-1>0. Since R>0, balance is impossible. At A=2 the residual is 21k^2+4>0. At A=4 it is -(8385k^4-1140k^2-8)/9<0 for k>=1. At A=3 it is -4k(k-2)(k+2), with unique admissible root k=2. Conversely (3,2) satisfies balance. The previously verified affine self-duality equivalence then gives self-duality as a consequence.

This is a new reduction: the self-duality selection condition is removed in exchange for restricting the domain from positive rational scale to scale at least one. The shell family and unit-scale lower bound are explicit and not derived from distinction. In the real-valued extension there is a positive subunit root at A=4, so the lower bound matters; this is not a rational countermodel. The construction rules for the other extensions remain independent unless an explicit derivation is given. The proof source has now passed the full Lean verification workflow.

The candidate now includes a bidirectional equivalence theorem for the old and new admissibility predicates and an exact restatement of the original aggregate certificate under the single-closure hypotheses. The unified release manuscript has the new theorem first. All existing verification commands remain intact. This is not a claim that every independent construction definition or physical law follows from the shell equation.

Verification: The mathematical source revision 0ac452a1997ee1bd09472fa4b356d08b0597ecb1 passed the complete Lean workflow (run 49021587995) on 12 December 2026 UTC / 13 December in Thailand. Z3 run 49021587984 also succeeded; SymLean run 49021588051 is an auxiliary discovery check and is not required for the Lean proof.
