#!/usr/bin/env python3
"""Independent scoped logical/runtime audit. Legacy result remains unchanged."""
import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT = ROOT / "strict-evidence" / "paranoia-split"
OUT.mkdir(parents=True, exist_ok=True)
LIB = ROOT / ".lake/build/lib/lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = ["derived_triangular", "derived_cyclotomic",
           "derived_face_compatibility", "constructed_chain"]

def run(cmd, name, timeout=240):
    print("+", *map(str, cmd), flush=True)
    p = subprocess.run(list(map(str, cmd)), cwd=ROOT, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       timeout=timeout)
    (OUT / (name + ".log")).write_text(p.stdout)
    return p

def checked(cmd, name):
    p = run(cmd, name)
    if p.returncode:
        print(p.stdout, flush=True)
        raise RuntimeError(f"{name}: exit {p.returncode}")
    return p

def audit(module, name, expected=True, required=None):
    p = run(["lake", "env", "lean", "--run", "strict/ParanoiaLogical.lean",
             module, name], name)
    reports = [x.removeprefix("ROVGRID_AUDIT ") for x in p.stdout.splitlines()
               if x.startswith("ROVGRID_AUDIT ")]
    if len(reports) != 1:
        print(p.stdout, flush=True)
        raise RuntimeError(f"{name}: missing/duplicate audit report")
    r = json.loads(reports[0])
    (OUT / (name + ".json")).write_text(json.dumps(r, indent=2) + "\n")
    if r["theorem"] != name or r["logicalCount"] < 1:
        raise RuntimeError(f"{name}: incorrect audit scope")
    computed = set(r["kernelAxioms"]) <= ALLOWED and not r["logicalIssues"]
    if r["logicalPass"] != computed or computed != expected or p.returncode != (0 if expected else 1):
        raise RuntimeError(f"{name}: unexpected logical verdict")
    if r["runtimePass"] != (not r["runtimeIssues"]):
        raise RuntimeError(f"{name}: inconsistent runtime verdict")
    if not set(r["logicalIssues"]) <= set(r["runtimeIssues"]):
        raise RuntimeError(f"{name}: logical issues lost from runtime walk")
    if set(r["runtimeOnlyIssues"]) != set(r["runtimeIssues"]) - set(r["logicalIssues"]):
        raise RuntimeError(f"{name}: incorrect runtime-only classification")
    if required and required not in r["kernelAxioms"]:
        raise RuntimeError(f"{name}: expected forbidden axiom not detected")
    print(f"{name}: logical={'PASS' if computed else 'REJECT'}, "
          f"runtime={'PASS' if r['runtimePass'] else 'BLOCKED'}, "
          f"deps={r['logicalCount']}, runtime-only={r['runtimeOnlyIssues']}", flush=True)
    return r

def main():
    # Existing exact candidate and official kernel replay remain prerequisites.
    checked(["lake", "env", "leanchecker", "strict.StrictChain"], "kernel-replay")
    source = OUT / "ParanoiaControls.lean"
    source.write_text("""import Lean
namespace ROVGRID.ParanoiaControls
theorem valid : True := True.intro
axiom banned : False
theorem forged : False := banned
theorem incomplete : False := by sorry
unsafe def runtimeImpl (n : Nat) : Nat := unsafeCast n
@[implemented_by runtimeImpl] def logicalIdentity (n : Nat) : Nat := n
theorem implementation_only : logicalIdentity 3 = 3 := rfl
end ROVGRID.ParanoiaControls
""")
    fixture = LIB / "strict" / "ParanoiaControls.olean"
    fixture.parent.mkdir(parents=True, exist_ok=True)
    checked(["lake", "env", "lean", "-o", fixture, source], "compile-controls")
    ns = "ROVGRID.ParanoiaControls."
    mod = "strict.ParanoiaControls"
    valid = audit(mod, ns + "valid")
    if not valid["runtimePass"]:
        raise RuntimeError("clean control failed runtime profile")
    audit(mod, ns + "forged", False, ns + "banned")
    audit(mod, ns + "incomplete", False, "sorryAx")
    split = audit(mod, ns + "implementation_only")
    if split["runtimePass"] or not any(ns + "runtimeImpl" in x for x in split["runtimeOnlyIssues"]):
        raise RuntimeError("implementation-only negative runtime control missed")
    results = [audit("strict.StrictChain", "ROVGRID.StrictCandidate." + n)
               for n in TARGETS]
    summary = {
        "scope": "four candidate theorems, type/body versus implemented_by edges",
        "logicalProfile": "SCOPED_PASS",
        "runtimeProfile": "PASS" if all(r["runtimePass"] for r in results) else "BLOCKED",
        "legacyParanoia": "UNCHANGED; see legacy report",
        "fullCorpus": "NOT_CERTIFIED",
        "controls": "4/4",
        "theorems": results,
    }
    (OUT / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("SCOPED LOGICAL PROFILE PASS; runtime profile:", summary["runtimeProfile"], flush=True)

if __name__ == "__main__":
    main()
