# Research and verification log (selected milestones)

- Run 44 (49074150869): 16 rational-integral theorem reports; successful.
- Run 60 (49076424928): 9 trace theorem reports; successful.
- Run 66 (49080704530): 10 binary-order/integral reports; successful after earlier proof-code corrections.
- Run 67 (49085824904): existing main verification; successful.
- Run 71 (49085908258): failed lattice proof compilation (nested unfolding and gcd orientation); corrected in c119bb52d85368849180ea4c8b2e5dd56b9bd9a4.
- Run 74 (49087200526): failed on two parity proofs; corrected with explicit witnesses in 1758a1db0fcef08aa2c96f2476bf04a45d0d4d8f.
- Run 75 (49096279453): successful lattice audit, 24 audited theorem names.
- Run 76 (49096648898): failed expected audit count (24 rather than 26), despite proof reports.
- Run 77 (49096652988): successful, 26 distinct lattice theorem reports without sorryAx or custom axioms; joint theorem and explicit distinction/self-duality countermodel.
- Release integration commit eda2d1c304604736d4bcb6f0e4d450e96f277ab3 combines verified lattice, trace and binary-order modules with the existing main corpus. Combined run status must be checked before promotion.

All run IDs resolve under https://github.com/RovGrid/Theory-1/actions/runs/ID. This is a selected explanatory log, not a substitute for full original CI records. No failed run has been deleted.

- Runs 79 and 80: combined 71 named reports, successful.
- Run 82: 75 reports, failed solely on an unused simp argument under warningAsError.
- Run 83: clean integrated success, 75 distinct reports; verified source 0069dcf796026b29b54115be67eb3cbdb5ef85bf.
