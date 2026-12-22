# Strict logical closure — staging, not a verification certificate

Frozen verified baseline: `231f37c09168906d89ddf737f685e567786a666c`. All three historical workflows passed at that revision. The new material has **not** passed those workflows.

The existing Bindu proofs, shell selection assumptions, theorem statements and countermodels are preserved. No change to the mathematical foundations is authorized by a tool passing or failing. The objective is to distinguish an independently valid statement from a required implication in the unified chain.

## Changes
- `StrictChain.lean` is a candidate proof using the existing dyadic generator to construct n and derive its triangular matching, and checking radix compatibility for constructed values. It does not infer the selection rules from bare distinction, nor claim equivalence of arbitrary models.
- `tools.lock.json` pins eight requested external tools and the Metamath library at inspected upstream revisions. All five Lean tools currently declare other Lean versions; none is claimed compatible with 4.36.0.
- `fetch_tools.py DEST` fetches pinned sources locally, validates origin/revision, and returns nonzero for known toolchain mismatches. It does not build software or execute external jobs.
- `check.py` checks the frozen proof sources and attempts a local candidate axiom audit. It returns nonzero until the remaining obligations are implemented and verified. It is a staging gate, not yet a full logical dependency verifier.

## Required acceptance
Every required bridge must have a kernel proof from explicitly approved premises; local hypotheses are not automatically approved because they are not listed as global axioms. Preserve the exact original statements; use separate constructions where appropriate. A countermodel refutes an implication; a missing proof blocks acceptance but does not establish falsity. The published mathematical baseline is historical evidence, not a substitute for a fresh audit of new code.

Required independent evidence includes a kernel-derived graph (LeanDepViz and Result-Graph), axiom/policy check (LeanParanoia), kernel replay (Lean4Checker), frozen statement comparison (SafeVerify), Z3 and SymLean regression, and semantic correspondence of the Metamath translation verified by Metamath, Metamath-Knife and MMVerify. Any missing required evidence blocks strict closure. Tools must be ported/pinned to the project toolchain before checking its compiled modules. Do not downgrade the project or weaken theorem statements to get a green result.

Local commands:
```sh
python3 strict/fetch_tools.py /path/to/internal/tool-sources
python3 strict/check.py
```
No external workflow is required or authorized by these scripts. The installer requires network access; the check requires the existing Lean build products. No full automatic translation from Lean to Metamath is assumed.
