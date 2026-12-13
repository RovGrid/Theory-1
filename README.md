# ROVGRID

**A unified mathematical framework of binary affine closure and geometric invariants**

Author: **Amit Mike Rov**  
Release manuscript: 13 December 2026

[Read the unified theory](ROVGRID.md) · [Verification record](ROVGRID_VERIFICATION.md) · [Experimental protocol](ROVGRID_FoundationalIdentity.md)

## One core, explicit extensions

In the declared shell family, for natural A≥2 and rational k≥1, one shell-balance condition selects exactly one pair (A,k)=(3,2). Affine self-duality is derived rather than assumed. In this family:

**1024 = 136 + 888**

The specified finite Hopf projector construction produces the normalized rank polynomial **(320x−73)²=1**, with exact root gap **1/160**.

The main theory separates core assumptions, derived results, additional mathematical constructions and physical conjectures. The shell construction and domain are explicit; deriving them from distinction alone remains open. The earlier formulation selects exactly the same admissible pair.

The unified document supersedes the separate historical descriptions as the public entry point. Older proof files retain their original namespaces and provenance for reproducibility. The previous release is preserved in the archive branch release/rovgrid-1.0, not presented as a competing theory.

## Rational integral closure

The exhaustive integer solution family and unique tenth-term cutoff below pi are verified: **Q(9)=14800/4711**. [Rational integral closure manuscript](ROVGRID_RationalIntegralClosure.md) · [Lean source](ROVGRID_RationalIntegralClosure.lean) · [Successful run 44](https://github.com/RovGrid/Theory-1/actions/runs/49074150869). The release source is `bdd92dc3b78fd41d623dca1df669c989775c0c52`. The conservation condition is explicit. No unverified generalization is included in the formal claims.

## Reproduce

Use the pinned Lean toolchain and ordered [Lean workflow](.github/workflows/lean.yml), [Z3 workflow](.github/workflows/discovery.yml), and [SymLean workflow](.github/workflows/symlean.yml). See the verification record for exact checked commits and run links. This work is not represented as peer reviewed or experimentally confirmed.

[Launch announcement and scope](ROVGRID_LAUNCH.md) · [Single Closure source](ROVGRID_SingleClosure.lean)

The mathematical source revision 0ac452a1997ee1bd09472fa4b356d08b0597ecb1 passed the complete Lean workflow (run 49021587995) on 12 December 2026 UTC / 13 December in Thailand. Z3 run 49021587984 also succeeded; SymLean run 49021588051 is an auxiliary discovery check and is not required for the Lean proof.

Citation metadata: [CITATION.cff](CITATION.cff). No DOI has been assigned.
