# The First Palindromic van der Waerden Threshold for Three Reds and Thirty Blues Equals 844

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/FJGGR.DNVSW  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25735301  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25735300

## Abstract

Ahmed, Kullmann and Snevily predicted the pair (844,855) for palindromic red–blue colorings avoiding three equally spaced red positions and thirty equally spaced blue positions. We determine the first coordinate, 844, by a computer-assisted exclusion at length 845. The admissible odd lengths are exactly those through 843, while all positive even lengths through 854 are admissible. We give the published lower examples and the parity reduction. We specify the finite problem at length 845 and report checks of full coverage and of all 939,854 final cases. We do not supply the proof files. Independent verification of the exclusion requires a new computation. The second coordinate remains open here.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_palindromic-van-der-waerden-3-30-threshold/tree/main/lean

Five supporting results of version 1 of the paper — Lemma 2.1 (parity-preserving end deletion), Proposition 2.2 (the length-843 and length-854 lower witnesses and derived length-844 witness), Section 1 existence and uniqueness of the threshold pair, Section 3 exact CNF encoding equivalence and counts (with forced blue center), and Section 3 case-partition coverage and UNSAT transfer soundness — are proved unconditionally in Lean 4 (`v4.37.1`) using only Lean's three standard axioms with no custom axioms. Theorem 1.1 is proved from one explicit typed external computational premise (`h_unsat : ¬ CNF.Satisfiable (phiCNF 845)`), with no custom axioms added. The external computer check for the length-845 exclusion (unsatisfiability of the 845-variable, 190,818-clause Boolean formula across the 939,854 final cases) is assumed as that typed hypothesis and is not proved or replayed in this repository; the second coordinate remains open. All 6 compared theorems pass `lake comparator` statement matching against `lean/RegistryChallenge.lean` and independent proof checking with `nanoda`. See `lean/README.md` and `lean/WHAT_TO_READ.md` for details and local verification commands.

## Contents

- `paper/palindromic_vdw_3_30_threshold_v1.pdf`: the paper (v1, 3 pages).
- `paper/palindromic_vdw_3_30_threshold_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 verification files (`lean/README.md`, `lean/WHAT_TO_READ.md`, `lean/CLAIM_MAP.tsv`).
- `LICENSE`: license terms.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See `LICENSE`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-30-threshold/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-30-threshold/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 09:06:08 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982142** (`2026-12-29 09:42:40 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-30-threshold/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-30-threshold/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (23 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 20:54:36 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 20:54 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
