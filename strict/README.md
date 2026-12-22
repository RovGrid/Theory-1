# Strict logical closure — active GitHub Actions audit, not a release certificate

Baseline: 231f37c09168906d89ddf737f685e567786a666c (historical 3/3 PASS).
The original formal sources are frozen. The candidate constructs n using the existing dyadic generator and proves its triangular compatibility, plus radix compatibility; it does not establish arbitrary unproved matching rules.

GitHub Actions now runs native kernel replay, frozen-source comparison, negative controls and actual pinned checker build/verification attempts. Lean4Checker is now the built-in leanchecker shipped with Lean 4.36.0; no project downgrade. Other Lean checker sources are rebuilt against the project toolchain; incompatibility is a blocked result, not a pass. Tools operate on scoped modules or candidate theorems. SafeVerify compares a separately compiled frozen reference. Metamath, Knife and MMVerify check an abstract positive and negative proof fixture; that is a verifier smoke test, not a translation of ROVGRID.

The strict full-corpus gate is deliberately fail-closed until complete graph coverage, approved local-hypothesis policy, every required bridge, independent candidate regression, and semantically faithful Metamath translation have actual verified evidence. Missing evidence is never success. A historical PASS is not transferred to new commits.

Run native check after building dependencies using the existing workflow. See strict-evidence artifact for actual results. No theorem from the frozen baseline was weakened. Source revision pins are recorded in tools.lock.json.

## First integration audit and repair
Run 50986959541 established scoped native and kernel replay, Result-Graph, and the Knife/MMVerify smoke tests. The remaining four integration blockers were identified in its logs: missing explicit depviz target, legacy replay API, old SafeVerify Mathlib/Cli versions, and Metamath executable path. The adapters now attempt specific version ports and corrected executable targets; no proof checks are disabled. These repairs require fresh verification. Concurrency prevents simultaneous Lean jobs on the same ref; no automatic failure retry is installed.

## Second integration repair
Run 50991888285 again passed the native proofs, kernel replay and Result-Graph. The remaining ports now address the removed String.trim API, the duplicate Cli dependency and both axiom API call sites in SafeVerify, and Metamath's quoted filename syntax. Its negative control must report a proof-specific error. Run 50993641271 built Hammer but stopped on the Archive dependency; the isolated laboratory now explicitly builds the same Archive module as the verified main workflow. These changes are not yet certified. No formal baseline source was edited.
