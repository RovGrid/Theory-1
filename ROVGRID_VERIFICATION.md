# ROVGRID — unified verification record

The unified public manuscript is a documentation consolidation of the verified mathematical source revision 678fea492e5c4d6c1bdfed6ee84683d2e04cb17d. Its parent proof corpus is 5bed6530de10c35cd5479d953c6dd32f6e190a80.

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
