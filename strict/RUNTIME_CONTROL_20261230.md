# Independent runtime-policy control — 2026-12-30

This experiment used Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and LeanParanoia revision 11c2385ade3cc417d69ce837bfda9d2c5b1d61ab, compiled by the exact compatibility port in strict/run_tools.py at 4ec055ed1e1b098fe32d2ece52c4b1064da0791b. The subprocess logging wrapper was changed, not the LeanParanoia policy. No command-line options were supplied to disable checks, trust modules, or allow new axioms.

## Actual source and output

```text

---SOURCE---
import Lean
namespace RuntimeControl
theorem basic : True := True.intro
theorem coreName : Lean.Name.str .anonymous "example" = Lean.Name.str .anonymous "example" := rfl
theorem ctor : Bool.ctorIdx true = Bool.ctorIdx true := rfl
#print axioms basic
#print axioms coreName
#print axioms ctor
end RuntimeControl

---KERNEL---
'RuntimeControl.basic' does not depend on any axioms
'RuntimeControl.coreName' does not depend on any axioms
'RuntimeControl.ctor' does not depend on any axioms

---basic---
KERNEL_AXIOMS RuntimeControl.basic: #[]
TYPE_BODY_WALK RuntimeControl.basic: 3 declarations; issues: #[]
{"failures":{},"success":true}

---coreName---
KERNEL_AXIOMS RuntimeControl.coreName: #[]
TYPE_BODY_WALK RuntimeControl.coreName: 8 declarations; issues: #[]
{"failures":{"CustomAxioms":["Uses disallowed axiom: lcProof"],"Unsafe":["Definition 'Lean.Name.str._override' is marked unsafe","Definition 'Lean.Name.anonymous._override' is marked unsafe","Definition 'unsafeCast' is marked unsafe","Definition 'Lean.Name.hash._override' is marked unsafe","Definition 'unsafeCast._proof_1' is marked unsafe","Definition 'lcProof' is marked unsafe","Definition 'Lean.Name.num._override' is marked unsafe","Definition 'Lean.Name.casesOn._override' is marked unsafe","Definition 'Bool.ctorIdx._impl' is marked unsafe","Definition 'getObjTagNat' is marked unsafe"]},"success":false}

---ctor---
KERNEL_AXIOMS RuntimeControl.ctor: #[]
TYPE_BODY_WALK RuntimeControl.ctor: 11 declarations; issues: #[]
{"failures":{"Unsafe":["Definition 'Bool.ctorIdx._impl' is marked unsafe","Definition 'getObjTagNat' is marked unsafe"]},"success":false}
d1ce5f5ea197835b2d7d901e8d5e70c67c81f9e9ec629add60a73a4b29e0059e  RuntimeControl.lean
7f6b12907fdf3518e87cfb1a75936e376859d652344a86659eaebf1f546abc50  RuntimeControl.olean

```

Actual exit codes: basic 0, coreName 1, ctor 1.
The compiler accepted all three statements with warningAsError=true; all have zero kernel axioms. The original runtime policy rejects the second and third statements because it follows compiler implementation edges into Lean's own unsafe overrides. The positive control passed. That reproduces the exact lcProof/unsafeCast signature independently of ROVGRID or Mathlib. It is not a failure of the mathematical kernel and it is not evidence that the original runtime policy passed.

## Reproduction

Save the source above as RuntimeControl.lean. Using the pinned project toolchain, build LeanParanoia using strict/run_tools.py's build_lean("LeanParanoia") function. Set LEAN_PATH to the fixture directory, compile with lean -DwarningAsError=true -o RuntimeControl.olean RuntimeControl.lean; run the built paranoia executable separately with RuntimeControl.basic, RuntimeControl.coreName, RuntimeControl.ctor. Preserve original exit codes. Never suppress the rejection.

## Scope and disposition

A faithful runtime audit and a logical type/body proof audit are different properties. The demonstrated incompatibility is with the additional runtime policy as currently applied, not with the 225-module kernel certificate. Keep runtime status BLOCKED; retain separate LeanParanoia logical-scope results. Do not label it PASS, alter the allowlist, disable implementation traversal, or claim that a new proof of a ROVGRID theorem alone fixes Lean core runtime overrides. A policy approved for the executable runtime would require separate accounting for these trusted compiler implementations and explicit validation; this is not that change.

SafeVerify diagnostic replay is independent: https://github.com/RovGrid/Theory-1/actions/runs/52753130269. Metamath full translation is a separate open mathematical obligation.
