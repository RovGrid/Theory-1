# SafeVerify independent controls

Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9); SafeVerify pinned revision b291b588a53999a7e837dda61c7dbfe8c550c814. Built using the original compatibility port in strict/run_tools.py (31 build jobs succeeded). Mathlib v4.36.0 resolved to fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The tool's original three-axiom allowlist and comparison policy were retained.

Compile each independent Control.lean below with lean -DwarningAsError=true -o Control.olean Control.lean. For each submission, run the built executable with --verbose --save <report> ref/Control.olean <submission>/Control.olean. The actual exit codes were good=0, bad=1, axiom=1. The same JSON row-level acceptance conditions used by strict/run_tools.py were verified against all three reports.

```text
---- ref ----
import Init
theorem safeTest : True := True.intro
---- good ----
import Init
theorem safeTest : True := True.intro
Currently running on Lean v4.36.0
Running SafeVerify on target file: ref/Control.olean and submission file: good/Control.olean.
------------------
Replaying ref/Control.olean
Finished setting up the environment.
Finished replay. Found 1 declarations.
------------------
Replaying good/Control.olean
Finished setting up the environment.
Finished replay. Found 1 declarations.
------------------
------------------
------------------
SafeVerify check passed.
[["safeTest",
  {"targetInfo": {"constInfo": {"kind": "theorem"}, "axioms": []},
   "solutionInfo": {"constInfo": {"kind": "theorem"}, "axioms": []},
   "failureMode": null}]]
---- bad ----
import Init
theorem safeTest : (1 : Nat) = 1 := rfl
Currently running on Lean v4.36.0
Running SafeVerify on target file: ref/Control.olean and submission file: bad/Control.olean.
------------------
Replaying ref/Control.olean
Finished setting up the environment.
Finished replay. Found 1 declarations.
------------------
Replaying bad/Control.olean
Finished setting up the environment.
Finished replay. Found 1 declarations.
------------------
------------------
Found a problem in bad/Control.olean with declaration safeTest: theorem type mismatch
  Expected type: True
  Got type:      Eq.{1} Nat (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1)) (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1))
------------------
uncaught exception: SafeVerify check failed.
[["safeTest",
  {"targetInfo": {"constInfo": {"kind": "theorem"}, "axioms": []},
   "solutionInfo": {"constInfo": {"kind": "theorem"}, "axioms": []},
   "failureMode": "thmType"}]]
---- axiom ----
import Init
axiom added : True
theorem safeTest : True := added
Currently running on Lean v4.36.0
Running SafeVerify on target file: ref/Control.olean and submission file: axiom/Control.olean.
------------------
Replaying ref/Control.olean
Finished setting up the environment.
Finished replay. Found 1 declarations.
------------------
Replaying axiom/Control.olean
Finished setting up the environment.
Finished replay. Found 2 declarations.
------------------
safeTest used disallowed axioms. #[added]
------------------
Found a problem in axiom/Control.olean with declaration safeTest: uses disallowed axioms
  Disallowed axioms used: #[added]
------------------
uncaught exception: SafeVerify check failed.
[["safeTest",
  {"targetInfo": {"constInfo": {"kind": "theorem"}, "axioms": []},
   "solutionInfo": {"constInfo": {"kind": "theorem"}, "axioms": ["added"]},
   "failureMode": "axioms"}]]

```

This establishes the executable works on small fixtures and rejects changed theorem types and unauthorized axioms. It is **not** a PASS for the ROVGRID reference chain. The isolated exact-source replay remains a separate run: https://github.com/RovGrid/Theory-1/actions/runs/52753130269.
