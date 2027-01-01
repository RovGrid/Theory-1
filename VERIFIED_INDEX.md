# ROVGRID — verified corpus and independent replay index | 2027-01-01

Author: Amit Mike Rov. This archive distinguishes verified formal statements from research and historical infrastructure. It does not publish a final release tag.

## Certified scope of the existing receipts

| Candidate | Pinned commit | Audited declaration rows | Unique export roots | Dependency-closed declarations | Result |
|---|---|---:|---:|---:|---|
| 222 modules | 3636d025b4be1ecdb2b095fd9d31a6aebcac9b49 | 8,245 | 9,971 | 69,855 | [Six kernels + exact corpus gate PASS](https://github.com/RovGrid/Theory-1/actions/runs/52983197041) |
| 226 modules | 158d5fa7fea6e1a24f0ccd83ed8b0da7e72f2d07 | 8,245 | 9,971 | Same selected roots as 222 | [Six kernels + exact corpus gate PASS](https://github.com/RovGrid/Theory-1/actions/runs/52780039766) |
| 227 modules | 502e8382cc5519df8b5397d0c5f6b661918091be | 8,317 | 10,081 | 69,969 | [Six kernels + exact corpus gate PASS](https://github.com/RovGrid/Theory-1/actions/runs/52982593604) |

The 222 candidate removes four import-only aggregators while preserving root occurrences. The 227 audit contains all 8,245 audited rows from 222 plus 72 DimensionClosure rows. These rows include generated declarations, not only human-authored theorems. The exact exported bytes and the six engine receipts were downloaded and their SHA-256 identities cross-checked in the backup. The 222 source archive's 222 module hashes match the scope manifest.

- [222 source archive](https://github.com/RovGrid/Theory-1/actions/runs/52983197041/artifacts/18339821469)
- [222 exact export, source scope and coverage](https://github.com/RovGrid/Theory-1/actions/runs/52983197041/artifacts/18339548408)
- [222 native audit: all declaration names and module logs](https://github.com/RovGrid/Theory-1/actions/runs/52983197041/artifacts/18340354060)
- [227 exact export, source scope and coverage](https://github.com/RovGrid/Theory-1/actions/runs/52982593604/artifacts/18339338614)
- [227 native audit](https://github.com/RovGrid/Theory-1/actions/runs/52982593604/artifacts/18340811025)
- [227 pinned backup branch](https://github.com/RovGrid/Theory-1/tree/archive/verified-227-20270101)
- [Core and atlas scoped gate PASS](https://github.com/RovGrid/Theory-1/actions/runs/52983197071)

Artifact links have retention limits; the source commits and this index are preserved in Git history. Exact raw NDJSON SHA-256: 222 `c1f5b209e1393e4b34adae0d6a8e35731ec36d791488ca0953b096923cdfc9bf`; 227 `76f87553716be87bf9fa75d2ab68f249fde11ce2b466dbabd3aac64649a0aa29`.

## Extended Lake — archival experimental infrastructure, not a theorem of ROVGRID

The historical full-environment export at 505df081385e807ac748472f074f03efe01e3c8d includes 723,549 declaration groups, not 723,549 original ROVGRID theorems. Native, Leanchecker Paranoid and Lean4Lean accepted that full export in [run 52783046624](https://github.com/RovGrid/Theory-1/actions/runs/52783046624); the other engines did not complete successfully in that run. Historical Nanoda shard receipts from [run 53125715658](https://github.com/RovGrid/Theory-1/actions/runs/53125715658) were recombined: 402 successful receipts, 1 failed receipt excluded from coverage, 308,364 unique accepted groups of 723,549 (42.62%). No full Nanoda PASS is claimed. [Full external export](https://github.com/RovGrid/Theory-1/actions/runs/52783046624/artifacts/18254179178) remains a historical input, not a required release artifact. Retain both successes and failures.

## Scientific rationale

The full-environment replay was an independent interoperability and stress-test experiment, designed to distinguish checker/exporter/resource failures from failures of the exact ROVGRID proof corpus. Its benefit is methodological: reproducibility, identification of the trusted dependency boundary, and diagnostics of third-party verification engines. Rechecking an external library does not establish that its theorems follow from ROVGRID, that its proof methods are inferior, or that ROVGRID is more fundamental. Comparisons of proof economy must compare the same statements, assumptions, dependencies and proof measures; library theorems must be attributed to their original authors.

## Release separation

- Core and dependency-closed verified corpus: use the exact successful candidate, with all six engines and coverage gate intact.
- UST: separately identify verified transport/bridge results and explicit assumptions, without treating library theorems as novel ROVGRID results.
- Extended Lake and incomplete external audit tracks: background research only, not included as verified results or proposed release prerequisites. Historical evidence is not deleted or reclassified.
- The release-wide legacy strict-runtime gate, full Mathlib independence, physical interpretations and full Metamath translation are not certified by these receipts. A dependency-closed export may use Mathlib. Do not call the entire corpus Mathlib-free until the relevant import/type/value closure is demonstrated. Do not claim a final release was approved or tagged.

No proof source, permitted axiom policy or existing CI gate is changed by this archive index. The original pinned receipts certify their own commits only.
