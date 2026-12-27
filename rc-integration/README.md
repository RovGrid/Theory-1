# ROVGRID 1.1 Structural Selection — integration audit (not a release)

Base: 6cdb42ff668c55c67538cdc637afead411132ed5. The submitted RC package is distinct from the current Git tree. Do not transfer proof receipts between them.

The previous multi-kernel run reached Lean4Lean acceptance, then received SIGTERM during Nanoda (exit 143). This workflow preserves the root selection and official Lean 4.36 checker arguments, exports once and runs six engines independently with fail-fast disabled. Every job records the commit and export checksum. A failure or cancellation is not acceptance. The native official check enforces the axiom allowlist. This workflow must run successfully before its design is certified.

LeanParanoia original runtime verdict remains REJECTED for the four legacy statements; the separately successful logical-scope audit on the earlier exact source is not a replacement (runs 51604565395 and 51613239466). SafeVerify scoped PASS: 51601850221. Do not weaken policies, discard negative controls, or mark the full corpus verified.

Release candidate: Structural Selection, The Unified Theory of Vessels. Integrate the complete locally supplied RC archive and author supplement on a reviewed branch, preserve historical receipts, reproduce the full Mathlib split from pinned dependencies, and require row-by-row mathematics, geometry and empirical/interpretive evidence. Do not publish private historical sources. No release/tag/merge issued by this audit commit.
