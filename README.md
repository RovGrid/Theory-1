# ROVGRID 1.0

**Discrete geometry, affine closure and exceptional lattice structures**

Author: **Amit Mike Rov**  
Version: 1.0 — release candidate  
Planned public announcement: 13 December 2026

This repository is the independent scientific distribution of the ROVGRID mathematical research programme. It contains formal proofs, computational checks and reproducibility workflows.

## Results

- Unique positive common intersection at k = 2 for the specified polynomial constructions, yielding 1024 = 136 + 888.
- Four-dimensional projective shell with 888 states and a finite Hopf stratification into 358 base points.
- A 160-state sector with orthogonal projector ranks 36 and 37, yielding (320x - 73)^2 = 1.
- Construction of the binary affine code RM(1,3), self-duality from its minimal linear closure, and a Gram certificate for the classical Construction A realization of E8.
- Exact finite phase and quadratic-form certificates, and a rational representation close to the measured inverse fine-structure constant.

The construction rules are explicit mathematical assumptions. Their necessity from the primitives alone is open. The proposed physical identifications, including the mixing gap 1/160, are hypotheses rather than verified physical laws. Agreement with existing measurements is not independent experimental confirmation. This work is not represented as peer reviewed.

## Reproduce

Install the pinned Lean toolchain (see `lean-toolchain`) using elan. Run:

```sh
lake update
lake exe cache get
lake build
```

The complete ordered verification commands are in [Lean verification](.github/workflows/lean.yml). The Z3 and SymLean checks are specified in their respective workflows. See [Actions](https://github.com/RovGrid/Theory-1/actions) for results in this repository.

## Scope and provenance

The proof sources and workflows are copied byte-for-byte from the frozen, previously verified source revision. The original Git history is not imported. See [verification record](ROVGRID_v1.0_CERTIFICATE.md) for the source revision and the limits of the verification.

## Citation

See [CITATION.cff](CITATION.cff). No DOI has yet been assigned. No additional software license is granted by this README.
