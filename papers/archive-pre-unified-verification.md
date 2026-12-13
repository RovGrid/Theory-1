# ROVGRID — unified verification record

## Rational Integral Closure — final release source

Source revision `bdd92dc3b78fd41d623dca1df669c989775c0c52` passed [Lean run 44](https://github.com/RovGrid/Theory-1/actions/runs/49074150869) on 13 December 2026. The full workflow succeeded. The 16 reports for RationalIntegralClosure are integral_B, integral_C, integral_F, integral_bridge, all_solutions, unique_index, solution_ratio, Q_eval, Q_strict, Q_le, pi_cutoff, selected_value, maximal_below_pi, source_from_selected_core, index_from_selected_core, residual_not_forced. Each lists only propext, Classical.choice, Quot.sound as applicable. No sorryAx or custom axiom appears in these 16 reports. The standard Lean axioms and declared mathematical definitions/conditions are not being removed. Publication documentation is separate from the checked source. General-A classification and empirical interpretations are not certified by this run.


The previous unified manuscript was a documentation consolidation of the verified mathematical source revision 678fea492e5c4d6c1bdfed6ee84683d2e04cb17d. Its parent proof corpus is 5bed6530de10c35cd5479d953c6dd32f6e190a80.

## Single Closure — selected launch source

The mathematical source revision 0ac452a1997ee1bd09472fa4b356d08b0597ecb1 passed the complete Lean workflow (run 49021587995) on 12 December 2026 UTC / 13 December in Thailand. Z3 run 49021587984 also succeeded; SymLean run 49021588051 is an auxiliary discovery check and is not required for the Lean proof.

- [Lean 49021587995](https://github.com/RovGrid/Theory-1/actions/runs/49021587995) — completed, success; 31 ordered Lean commands (30 retained, one added), build succeeded (18,252 jobs including dependencies).
- [Z3 49021587984](https://github.com/RovGrid/Theory-1/actions/runs/49021587984) — completed, success.
- [SymLean 49021588051](https://github.com/RovGrid/Theory-1/actions/runs/49021588051) — auxiliary discovery workflow; consult its live status separately.

Ten SingleClosure reports: power_gap, shell_gap_bound, large_no_balance, two_no_balance, four_no_balance, single_closure, duality_from_shell, single_core_unique, equivalent_admissibility, foundation_single. All use only propext, Classical.choice and Quot.sound as applicable; CI enforces ten reports and absence of sorryAx in this audit. The full log has 345 axiom reports for 250 distinct named statements, none reporting sorryAx. Five E8Fingerprint statements have additional native bv_decide dependencies; this is not a claim of zero axioms across the entire corpus. The 14-conjunct aggregate theorem retains the former aggregate conclusion under the new shell/domain hypotheses. The equivalence theorem proves exactly the same admissible parameter set in both directions. No previous proof file or verification command was removed. Subsequent documentation-only commits reference this exact verified source rather than claiming new proof execution.

## Full proof corpus plus necessity extension
All three workflows completed successfully at 678fea492e5c4d6c1bdfed6ee84683d2e04cb17d:
- [Lean 48978433952](https://github.com/RovGrid/Theory-1/actions/runs/48978433952)
- [Z3 48978433934](https://github.com/RovGrid/Theory-1/actions/runs/48978433934)
- [SymLean 48978433937](https://github.com/RovGrid/Theory-1/actions/runs/48978433937)

Five additional Lean audit entries: overlap_even_iff, least_even_overlap, square_scale, triangle_scale, equivalent_scale_rules. All list only propext, Classical.choice, Quot.sound; no sorryAx was found in the inspected log. Z3 confirms unique positive roots k=2 for three equivalent rules and explicitly reports the countermodel k=3 when no scale rule is imposed. SymLean checks the factorization identities.

## Foundation proof corpus
At 5bed6530de10c35cd5479d953c6dd32f6e190a80:
- [Lean 48977591243](https://github.com/RovGrid/Theory-1/actions/runs/48977591243) — success
- [Z3 48977591264](https://github.com/RovGrid/Theory-1/actions/runs/48977591264) — success
- [SymLean 48977591248](https://github.com/RovGrid/Theory-1/actions/runs/48977591248) — success

The 17 Foundation2 audit entries are documented in [the original proof certificate](ROVGRID_v2.0_CERTIFICATE.md). The five necessity entries supplement them; 22 audited statements is not a count of every theorem in the repository. Verification is of the formal statements and explicit hypotheses, not of the physical identifications or every prose claim. Historical verification records are retained unchanged.
