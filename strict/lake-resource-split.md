# Lake resource isolation

Original Lake audit selected tracked root modules, the strict candidate and verbatim legacy aliases. This exact selection code is retained. Lean 4.36.0 source `Lake/CLI/Check.lean` uses LAKE_CHECK_EXPORT=1 inside bwrap to export the default targets, then five bundled checkers and its native kernel, and an explicit axiom check. Separate runner jobs replay the same SHA256 export using the same pinned binaries, with stricter Nanoda axiom rejection; the final gate requires six successful results. No theorem source changed. The original monolithic run remains failed and this equivalent resource-isolated candidate requires actual results. Full Metamath semantics and the legacy runtime override policy are separate obligations.

Replay request: run the resource-isolated workflow on this exact audit branch, retaining failure evidence and the original failed run for comparison.
