# Symbolic foundation selection audit

Question: Can the target 136 be selected without imposing the target weight?

In the restricted family of gated Boolean functions on ten bits with quadratic factor G on eight bits, impose:
1. G depends only on the four pair products.
2. All four pairs are interchangeable.
3. G is nonconstant and has degree at most two.
4. G(0)=1 (zero normalization).

Z3 searches the entire 37-coefficient quadratic family under these conditions. It does not assume weight 136. The predicted unique ANF is 1 + x₁x₂ + x₃x₄ + x₅x₆ + x₇x₈. Without condition 4 both parity choices remain.

SymLean checks the parity-count recurrence (E,O) ↦ (3E+O,E+3O), with eigenvalues 4 and 2. Starting at (1,0), the closed form is E=(4^m+2^m)/2, O=(4^m−2^m)/2. Four pairs give 136 and 120, respectively. The two gate variables force a single gate assignment.

This is a conditional selection theorem, not a derivation of the family, dimension, or normalization from 0≠1. The same grammar works for any positive number of pairs. CI results and proof dependencies must be inspected separately.
