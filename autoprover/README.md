# ROVGRID AutoProver: isolated LeanHammer experiment

LeanHammer v4.36.0, pinned upstream commit 93ab54b694b29352ac4a5862cd218a314c4501bd. The project's formal files and dependency manifest are not changed. The Actions runner uses a temporary copy and builds the Hammer dependency there. The v4.36 premise selector is local; dependency installation uses the network.

The first fixed goal is existence and uniqueness of the nonnegative triangular parameter given the existing admissible shell. The target is deliberately specified rather than discovered automatically. It is a test of proof construction using the existing corpus, not proof of a new foundational axiom.

Two distinct search attempts at most; 15-minute aggregate search budget after dependency installation; single experimental job at a time. No recursive retries, commits, merges, or changes of theorem hypotheses. Only candidates that compile with approved axioms and pass kernel replay are marked CANDIDATE_PASS. A failed search is UNPROVEN, not a refutation. An installation or dependency error is BLOCKED. A successful research run does not certify full ROVGRID closure. The explicit theorem and suggested proof scripts remain reviewable artifacts.

This first integration is not the full automated bridge-discovery controller. It does not automatically create goals or promote proofs.
