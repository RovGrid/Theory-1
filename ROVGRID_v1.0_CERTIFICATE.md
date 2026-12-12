# ROVGRID 1.0 — verification record

Author: Amit Mike Rov  
Scientific distribution: RovGrid/Theory-1

## Prior frozen source

Source revision: `8f1eb3a998e8f1791733c8aed8e29a23cf29d437`.

The source revision passed two full GitHub Actions Lean verification runs, numbered 66 and 67 (run IDs 48790388587 and 48790395043). The run 67 log contained 231 axiom audit reports and no reported sorryAx. The affine cube and minimal affine closure theorems report only standard Lean axioms. Certain E8 fingerprint results use native bv_decide certificates; this additional computational trust is disclosed.

This distribution preserves the 28 proof, script and workflow files from that revision without importing the original history. The README, citation metadata and this verification record are distribution documentation, not new proof claims.

## Scientific scope

The identities and finite constructions are mathematical results under their stated definitions. Construction A and the uniqueness of the positive-definite even unimodular lattice of rank 8 are established mathematical results; the identification as E8 uses that external uniqueness theorem. The root-count arithmetic is formalized and the explicit root enumeration was checked computationally. Neither the necessity of all construction rules from the primitive numbers alone nor their physical interpretation is established.

The physical mixing-gap relation and fine-structure representation are proposed models compared with existing measurements, not experimentally established predictions. No independent peer review is claimed.

## Verification in this distribution

See the [Actions page](https://github.com/RovGrid/Theory-1/actions) for the status of the independent rerun on this repository. A passing source-repository run is not itself a passing run in this new repository.
