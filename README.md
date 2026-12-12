# ROVGRID Foundation 2.0

**Binary affine self-duality, geometric closure and exact mathematical invariants**

Author: **Amit Mike Rov**  
Version: 2.0 — mathematically verified foundation  
Planned public announcement: 13 December 2026

## Fundamental closure theorem

Within the specified binary affine evaluation family, self-duality holds if and only if A = 3. Under the specified positive shell-balance condition, the unique admissible pair is (A,k) = (3,2).

The constructed affine code RM(1,3) is doubly even and self-dual. Its integral Gram construction realizes the classical E8 lattice structure, and the explicit binary Gram isometry yields 136 isotropic elements among 256 states. The two-gate extension gives 1024 = 136 + 888. The minimum Boolean polynomial degree for weight 136 on ten binary coordinates is four.

Euler totient identities give 512 − 64 − 288 = 160, and the finite Hopf projector construction yields ranks 36 and 37. The normalized rank polynomial is (320x − 73)^2 = 1. Its root separation is exactly 1/160.

The central theorem is [ROVGRID_Foundation2.lean](ROVGRID_Foundation2.lean). See [formal verification record](ROVGRID_v2.0_CERTIFICATE.md) and [independent review protocol](ROVGRID_FoundationalIdentity.md).

## Scope and physical conjecture

The mathematical uniqueness theorem is relative to the specified affine family, self-duality and geometric shell-balance rules. Bare distinction 0 ≠ 1 does not imply these selection rules or the uniqueness of all mathematical structures. The code includes counterexamples to unrestricted uniqueness and physical identifiability. Equality of numerical invariants is not by itself an isomorphism or a physical law.

The proposed physical relation is sin²θW(MZ, MSbar) − |Vus| = 1/160, with compatible definitions for the CKM observable. The physical identification is a falsifiable conjecture, not a theorem about nature. The targets were developed with knowledge of existing measurements; independent future measurements are needed. The ontological identity of logical structure and nature is a foundational hypothesis. This work is not represented as peer reviewed.

## Reproduce

Install the pinned Lean toolchain (see lean-toolchain) using elan. Run lake update, lake exe cache get, and the ordered commands in [Lean verification](.github/workflows/lean.yml). Independent computational and symbolic checks are in [Z3](.github/workflows/discovery.yml) and [SymLean](.github/workflows/symlean.yml).

## Versions and citation

- [Foundation 1.0 — preserved release](https://github.com/RovGrid/Theory-1/tree/release/rovgrid-1.0)
- [Foundation 2.0 — verified proof revision](https://github.com/RovGrid/Theory-1/commit/dd07f856302e7249508a0e8cbf3742f6178fd280)

See CITATION.cff. No DOI has been assigned. No additional software license is granted by this README.
