# ROVGRID 1.3 — verified baseline and active strict-closure audit

Historical verified candidate: [231f37c](https://github.com/RovGrid/Theory-1/tree/231f37c09168906d89ddf737f685e567786a666c) (22 December 2026).
[Lean PASS](https://github.com/RovGrid/Theory-1/actions/runs/50978831364) · [Z3 PASS](https://github.com/RovGrid/Theory-1/actions/runs/50978831291) · [SymLean PASS](https://github.com/RovGrid/Theory-1/actions/runs/50978831485).

[Version 1.3 closure audit](ROVGRID_V13_ClosureAudit.md) · [Integrated dependency chain](ROVGRID_V13_DependencyChain.md) · [Strict logical closure audit](strict/README.md).

The three historical passes apply to the pinned revision only. The new strict audit runs in GitHub Actions and is **NOT VERIFIED** until all obligations pass and does not confer a release certificate. The existing formal proofs and hypotheses are preserved. No claim of full logical necessity or full tool integration is made.

## Preserved previous README

# ROVGRID 1.1 — verification candidate
**Unified Closure Theory — Amit Mike Rov | 13 December 2026**

[Unified research manuscript](ROVGRID.md) · [Integrated verification record](ROVGRID_VERIFICATION.md) · [Publication announcement](ROVGRID_LAUNCH.md) · [Citation](CITATION.cff)

The specified shell family has the unique admissible solution (A,k)=(3,2), yielding 1024=136+888. Rational lattice closure, double even perfection, affine and operator constructions, and the general pair identity (231 at A=3) are presented with explicit hypotheses.

**Version 1.1:** Theorem 2 selects the unique outer/inner folding orders and positive rational scale (2,4,2) in the fixed four-dimensional family. [Lean source](ROVGRID_FoldingClosure.lean). New CI audit pending.

**Version 1.0 historical audit: 75/75 audited named statements — PASS.** [Integrated Lean 4 run](https://github.com/RovGrid/Theory-1/actions/runs/49104890823). No sorryAx or custom axioms in these reports. Verified code: `0069dcf796026b29b54115be67eb3cbdb5ef85bf`. That release added documentation without altering those proof sources. Historical drafts and CI records remain available for reproducibility. Biological and physical interpretations are research appendices, not established physical laws. Preprint; no external peer review or DOI is implied.
