# ROVGRID Foundation 2.0 — verification record

Author: Amit Mike Rov

Proof revision: dd07f856302e7249508a0e8cbf3742f6178fd280  
Lean verification: [48976485141](https://github.com/RovGrid/Theory-1/actions/runs/48976485141), successful on 12 December 2026 (UTC).  
Z3: [48975284457](https://github.com/RovGrid/Theory-1/actions/runs/48975284457), successful.  
SymLean: [48975284427](https://github.com/RovGrid/Theory-1/actions/runs/48975284427), successful.

The Z3 and SymLean runs were performed on revision 33a127446757c8d02c259062d81dd126bb90e57e. The comparison to the final proof revision shows only changes to ROVGRID_Foundation2.lean and the addition of ROVGRID_FoundationalIdentity.md; the computational and symbolic sources and workflows were unchanged. The earlier Lean run on that revision failed due to the unnecessarySeqFocus linter, which was corrected.

## Central theorem audit

The successful final Lean log reports exactly the following 17 Foundation2 theorem audit entries:
- affine_three_orthogonal
- self_dual_three
- self_dual_iff_three
- admissible_iff
- unique_admissible
- distinction_not_unique
- conditional_gap
- affine_eval_injective
- affine_dimension
- ambient_dimension
- dot_nondegenerate
- self_duality_dimension_equation
- self_duality_selects_three
- self_dual_shell_closure
- gram_euler_bridge
- rank_polynomial
- foundation2

Each entry lists only propext, Classical.choice, Quot.sound. No sorryAx or error was found in the inspected successful job log. This is a statement about the audited Foundation2 theorems, not a claim that every theorem in the historical repository has identical proof dependencies.

The mathematical theorem proves existence and uniqueness of the admissible pair in its specified family. It does not derive the affine family or shell rule from 0 ≠ 1 alone. Its conditional_gap theorem requires explicit identification of the physical parameters with the normalized ranks. Formal verification does not verify an empirical identification, establish novelty, or constitute peer review.

The preserved Foundation 1.0 revision is 028ec73c34ca2eca0ab9da0ad9d74df6a12353b8. The planned public announcement is 13 December 2026, distinct from the successful proof run on 12 December.
