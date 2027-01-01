# ROVGRID — Metamath continuation (2027-01-01)

Status: **active research / partial translation, not a complete Metamath verification certificate**.
Source revision: 158d5fa7fea6e1a24f0ccd83ed8b0da7e72f2d07 (226 modules before reduction). Lean proofs and existing verification gates are unchanged. The later 227-module export is a separate obligation.

## Baseline from the received archive
| Scope | Total | Locally translated | Dependency-grounded |
|---|---:|---:|---:|
| All declarations with values | 66488 | 62988 | 40365 |
| Audited rows | 8245 | 6529 | 2831 |
| Roots | 9975 | 8256 | 4260 |

1287 recorded parts; 102612408339 bytes of generated databases were recorded by the prior pipeline, but the full generated databases were not retained. 3500 values remain untranslated. 2607 unproved imports were identified. Archive checksum audit and four sample proof replays passed locally; a deliberately corrupted sample was rejected. The earlier recorded three-verifier passes are inherited evidence, not a fresh full replay.

## Continuation
The accompanying patch adds priority scheduling, explicit retry of pass-3 resource/size failures, atomic tool download and decompression, and stricter report checks for exact verifier identities, duplicate ownership, cyclic dependency support and missing shared lemmas. Local synthetic tests passed; the Rust translator and all three pinned verifiers have not been rerun in this environment. No new verified proof is claimed.

Priority blockers (indices tied to the original export): 11908 (1766 audited rows affected, 419 sole blocker); 5012 (801 affected, 82 sole blocker). The accompanying priority file lists the top 12 known blockers, not the full 3500-entry ranking.

## Reproduction
The original Claude archive is required. It is not yet in this repository; the GitHub connector currently supports text-file commits, not uploading the 114 MiB compressed archive as a release asset. On a host with Rust, C compiler, Python, zstd, curl and network access, extract that archive into a fresh directory, verify its SHA256SUMS, and apply takeover.patch from this directory using patch -p1. Set ROVGRID_PRIORITY to the absolute path of priority-top12.idx, ROVGRID_RETRY_PASS3=1, PAR=1 and PART=40, and run bash run.sh in the extracted archive. Never use --fresh on the inherited ledger. Preserve all failure logs and prior results. A failure is a research result, not a reason to delete the branch or weaken the gates.

Publication authorized by Amit Mike Rov on 2027-01-01. Keep this research branch distinct from the release baseline.

## External archive mirror (Google Drive)

[Original archive, exact SHA-256 confirmed against Drive metadata](https://drive.google.com/file/d/11CXH4zT_md3_BNy8L3y39DPybTmxbLBO/view?usp=drivesdk).
Bytes: 118539540. SHA-256: `42de49b92c7fb31a4ebf41ddb1e3b6fbf3b9acc6a5a2d846e7bd0893395a9508`.
At the time of linking, Drive access is owner-only. The owner must enable General access → Anyone with the link → Viewer. The link will not download anonymously until access is enabled; no successful remote download is claimed yet.

On a Linux runner, install `gdown==5.2.0` (in a venv), then run `bash research/metamath-takeover/fetch-and-resume.sh /absolute/path/to/metamath-work`. Use FETCH_ONLY=1 to verify and prepare the archive without running the translator. A checksum mismatch stops execution. The script never resets the inherited state. The original archive remains unmodified.

## CI attempt d52b8fc — 2027-01-01
[Run 53128115772](https://github.com/RovGrid/Theory-1/actions/runs/53128115772) failed at archive retrieval, before patch application, translator compilation or any proof replay. Rust/Cargo and gdown installation passed. gdown reported "Cannot retrieve the public link of the file." Drive metadata confirmed owner-only permission. No proof was rejected in this run; no new proof was verified. Preserve this run as evidence. Retry failed jobs after the archive owner enables anonymous reader access. No change to Lean proofs or verification gates.
