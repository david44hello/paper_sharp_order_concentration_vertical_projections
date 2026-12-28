# Vertical Flatness Stops Space-Time Mass from Cramming into a Small Set of Times, at a Power Rate of Optimal Order

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-28)  
**Permanent record:** https://mathpreprints.org/BXMMW.DNPHX  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25702769  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25672790

## Abstract

How much of the mass of a ball can a space-time measure place over a small set of times? Let the measure be Ahlfors–David regular in the parabolic metric with constant A, and let its squared mean distances to vertical planes satisfy a Carleson bound with constant M. This is parabolic uniform rectifiability in quantitative form. We prove that in a normalized ball of radius one the mass over a set F of times is at most C A |F|^θ with θ = c/(1 + A²M), where c, C > 0 depend only on the dimensions. For all large A the order of this exponent is optimal: no power larger than C/(1 + A²M) holds uniformly, already for compactly supported measures concentrated on countably many patches of vertical planes. The same is true for projections onto several coordinates under arbitrary fixed dilation weights at least one, including ordinary Euclidean scaling, with constants that also depend on the weights. The estimate follows from an entropy inequality for every probability on the ball with a density of finite entropy with respect to the measure. For its proof we smooth all coordinates at once and differentiate a conditional covariance. If the vertical planes have k of the d spatial dimensions, this produces the term (d − k) log r at smoothing scale r, which cancels in the comparison of entropies.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_sharp_order_concentration_vertical_projections/tree/main/lean

Lean 4 (`v4.37.1`) checked proofs of all three main theorems of version 1 — Theorems 1.1, 1.2, and 1.3 (`Vertical.Geometry.main`, `Vertical.Geometry.sharp`, and `Vertical.Geometry.entropy`, `3` compared declarations in `lean/RegistryChallenge.lean`, all `3` unconditional) — checked against their stated Lean declarations via `lake comparator` and independently verified with `nanoda 0.4.32`. All three proofs use only Lean's three standard axioms, with no external theorems, custom axioms, paper-specific proof steps, or computer-check hypotheses assumed. The unnumbered remark about a different but comparable parabolic metric is outside the comparison.

The [Lean README](lean/README.md) details the compared statements, hypotheses, and verification commands. The [claim map](lean/CLAIM_MAP.tsv) and [proof guide](lean/WHAT_TO_READ.md) index the individual declarations.

Theorem numbers as in version 1 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_sharp_order_concentration_vertical_projections/

## Contents

- `paper/sharp_order_concentration_vertical_projections_v2.pdf`: the paper (v2, 9 pages).
- `paper/sharp_order_concentration_vertical_projections_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `LICENSE`, `NOTICE`: rights and notice for the Lean files and documentation.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 files and repository documentation (`lean/` and root documentation): Copyright (C) Dave Goel 2026–now. All rights reserved (see `LICENSE` and `NOTICE`). Mathlib and Lean are separate dependencies under their own licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1-lean`** — [`timestamps/v1-lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_sharp_order_concentration_vertical_projections/blob/main/timestamps/v1-lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1-lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_sharp_order_concentration_vertical_projections/blob/main/timestamps/v1-lean/SHA256SUMS.txt) (110 files: lean/) | RFC 3161 (DigiCert): `2026-12-28 01:52:35 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-28 01:52 UTC`)
- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_sharp_order_concentration_vertical_projections/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_sharp_order_concentration_vertical_projections/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 02:05:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981778** (`2026-12-27 02:15:46 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_sharp_order_concentration_vertical_projections/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_sharp_order_concentration_vertical_projections/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-28 02:25:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981927** (`2026-12-28 02:48:31 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
