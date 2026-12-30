# SafeVerify memory remediation — actual local results

The old pinned compatibility port was killed at status 137 comparing the exact same `ROVGRID_MinimalKernel.olean` to itself. Skipping duplicate preflight resolution alone advanced the first replay but the second was also killed (137). A shared immutable imported base for exactly equal import arrays, with independent kernel replays, succeeded. Unequal direct imports retain original transitive superset checks. The kernel replay, sanitization, explicit proof checks, type/definition comparison and axiom allowlist are unchanged. No ROVGRID theorem source has been altered.

**Scope:** this is a local scoped self-comparison of an actual compiled module from 4ec055e; not a comparison of the separate frozen reference chain, not the corpus, and not a claim of all external tools passing. 24/24 actual SafeVerify rows passed, with only Classical.choice, Quot.sound, propext; OLean SHA-256 0e6646e4624811fd09ff7504140fc795abb8f8c5d131b15dae8118183307663f. The independently compiled historical reference comparison must pass separately in the isolated workflow.

Actual log:
```text
Currently running on Lean v4.36.0
Running SafeVerify on target file: .lake/build/lib/lean/ROVGRID_MinimalKernel.olean and submission file: .lake/build/lib/lean/ROVGRID_MinimalKernel.olean.
Identical direct imports; transitive inclusion is reflexive. Independent replay follows.
------------------
Loading a shared immutable import environment for the two independent replays.
Replaying .lake/build/lib/lean/ROVGRID_MinimalKernel.olean
Finished setting up the environment.
Finished replay. Found 24 declarations.
------------------
Replaying .lake/build/lib/lean/ROVGRID_MinimalKernel.olean
Finished setting up the environment.
Finished replay. Found 24 declarations.
------------------
------------------
------------------
SafeVerify check passed.

real	1m23.977s
user	0m11.358s
sys	0m13.797s
```

Actual six fixture controls (the target-only check specifically excludes leakage between replays):
```json
[
  {
    "test": "positive",
    "expected_exit": 0,
    "actual_exit": 0,
    "pass": true
  },
  {
    "test": "type",
    "expected_exit": 1,
    "actual_exit": 1,
    "pass": true
  },
  {
    "test": "axiom",
    "expected_exit": 1,
    "actual_exit": 1,
    "pass": true
  },
  {
    "test": "missing-import",
    "expected_exit": 1,
    "actual_exit": 1,
    "pass": true
  },
  {
    "test": "no-target-leak",
    "expected_exit": 1,
    "actual_exit": 1,
    "pass": true
  },
  {
    "test": "def-mismatch",
    "expected_exit": 1,
    "actual_exit": 1,
    "pass": true
  }
]
```
