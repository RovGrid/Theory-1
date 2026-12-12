# ROVGRID — The Minimal Boolean Distinction Theorem

Author: Amit Mike Rov  
Independent appendix to ROVGRID 1.0

## Definitions

Let X = F₂¹⁰. Its 1024 elements are the ten-coordinate binary states.
The value of the distinction 1−0 is one; the cardinality of its
binary alphabet is two. Counting states means integration with respect
to counting measure, not a continuous integral of the scalar 1.

All additions and multiplications in the following polynomial are over F₂:

F(x) = (1+x₁)(1+x₂)(1+x₃x₄+x₅x₆+x₇x₈+x₉x₁₀).

## Theorem

The support of F has size 136, its complement has size 888, and the
least algebraic degree of any Boolean function on ten variables
having support size 136 is four.

### Proof of the support and degree

The first two factors force x₁=x₂=0. For each of the four remaining
pairs, the product is zero in three assignments and one in one.
The number of assignments with an even number of nonzero products is

(4⁴ + 2⁴)/2 = 136.

Consequently the complement has size 1024−136=888.
The square-free algebraic normal form has 20 distinct monomials, and
its maximum degree is four (for example x₁x₂x₃x₄ occurs).
Uniqueness of the square-free algebraic normal form gives degree four.

### Proof of the lower bound

Every function of degree at most three on ten binary variables is a
word of the Reed–Muller code RM(3,10). Its minimum nonzero weight is
2^(10−3)=128. The classical low-weight gap says that any weight strictly
between d and 2d is of the form 2d−2^i for some integer i.
Here d=128; weight 136 would require 256−136=120 to be a power of two,
which is false. Equivalently the next nonzero weight after 128 is 192.

Reference: R. J. McEliece, “Restrictions on weight distribution of
Reed-Muller codes,” Information and Control 14(5), 442–456 (1969),
https://doi.org/10.1016/S0019-9958(69)90150-8.
See also T. Kasami and N. Tokura, “On the weight structure of
Reed-Muller codes,” IEEE Transactions on Information Theory 16,
752–759 (1970).

Thus degree at most three is impossible and the exhibited degree-four
construction attains the lower bound.

## Verification boundary

ROVGRID_BooleanDistinction.lean enumerates the finite construction and
checks both weights, the ANF evaluation, distinct monomial masks and
the maximal degree of the exhibited expression, using kernel reduction.
Its final arithmetic lemma is conditional on the classical weight gap;
the general Reed–Muller theorem is cited here, not formalized in Lean.
CI success and axiom status must be checked against the actual run.

This theorem proves existence and minimal degree, not uniqueness of F,
selection of ten coordinates from a single axiom, or a physical law.
No claim about the identity of a person follows from it.

## Relation to Euler appendix

The partition is the same numerical partition as the Euler appendix:
1024=136+888, φ(136)=64 and φ(888)=288. Those are separate exact
arithmetic and combinatorial results; the equal counts do not by
themselves identify the underlying sets or their physical dynamics.

The frozen main branch remains unchanged.
