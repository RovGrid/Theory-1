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

## SafeVerify on Lean 4.36

Run `python3 strict/test_safe_monitor.py -v` and, after the workflow's original
build and native audit, `python3 strict/run_tools.py SafeVerify`. The adapter
applies strict/safeverify-436.patch to the exact upstream Main.lean in the
private tools checkout. The project and upstream pins are unchanged.

The public olean supplies imports. For module-format input both companions
are required and the last part supplies the complete declaration table.
Identical ordered imports share a persistent base. Each file is replayed from
its own original base with Kernel.Environment.replay. The submission never
inherits the target replay. The rebuilt terms are explicitly checked again
with Kernel.check and Kernel.isDefEq. Lean.collectAxioms runs after each replay.
For this comparison each required theorem must be present locally.

strict-evidence/safeverify.log streams stages. The .jsonl file records elapsed
seconds, sampled child RSS in KiB, and cgroup counters when available. Sampling
can miss short peaks. Compare the start and end counters before attributing a
kill to memory pressure. A signal alone does not establish its cause.
The JSON report must cover all three V13Integrated theorems, without duplicate
names, failed rows or forbidden axioms. A valid fixture must pass, and three
negative fixtures must fail with their respective reason codes. An arbitrary
process failure cannot satisfy these controls. This check remains scoped.

Recovery checks also compare two separately built module-format files with
identical module names. The report must include all three test theorems,
including two private names. Missing companions, an omitted private theorem,
and a changed private theorem must fail for the expected reason. Normal
Linux process exits include the child-specific wait4 peak RSS in KiB.
