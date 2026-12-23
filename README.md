# Relative Height Laws Halve Szpiro's Generic Discriminant Slope and Unlock Asymptotic Fermat

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/KCJSD.SJOHU  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25568280  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25295362  
**Hexagon:** https://hexagonmath.org/2612.02922  

## Summary

We apply relative logarithmic height inequalities over varying number fields of bounded relative degree `m` across four topics: ordinary-support slopes on `(n + 1)`-term sum hyperplanes (including seven-term cones and tangent surfaces with six stationary positions), universal field costs `O(d^(3/7)(δ_F + log 2d))` for Galois towers alongside cyclotomic and Taylor obstructions, exact relative Szpiro and Faltings height walls (`B > 6` globally and `B > 3` generically), and discriminant-free asymptotic Fermat, Catalan–Pillai, and moving-polynomial/factorial bounds.

## Repository Contents

- `paper/relative_szpiro_slope_asymptotic_fermat_v2.pdf` — Frozen `v2` manuscript PDF (31 pages).
- `paper/relative_szpiro_slope_asymptotic_fermat_v2.tex` — Public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v1.25`](https://github.com/david44hello/paper_relative-szpiro-slope-asymptotic-fermat/tree/v1.25/lean), Apache License 2.0).
- Earlier release: tag [`v1.25`](https://github.com/david44hello/paper_relative-szpiro-slope-asymptotic-fermat/tree/v1.25).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_relative-szpiro-slope-asymptotic-fermat/tree/v1.25/lean (checked with `lake comparator` using `nanoda` 0.4.32). 56 of 91 checked statements are proved unconditionally (eight projection-wall and seven-term arithmetic steps in Sections 2.1–2.2 and Appendix A, seventeen Table 2 ratio, group-order, Ree-group, leakage-share, and combinatorial steps in Section 3 and Appendix B, four quadratic-family and slope checks in Theorem 4(3), Lemma 4.1, and Theorem 5, seven Hall local, gap, Legendre-form, doubling, and iteration steps in Theorem 6, twelve Legendre/isogenous curve, principal-unit, double-root, golden-ratio unit-solution, and Catalan–Pillai steps in Appendix D, and eight polynomial-expansion, Chebyshev, factorial, and specialization steps in Section 5 and Appendix E), and 35 (nine deductions using cited results across Theorem 2(3), Lemma 4.1, Theorem 5, and Theorem 6, together with twenty-six deductions combining earlier inequalities, Riemann–Hurwitz counts, or family bounds across Theorems 1–7 and Appendices A and E) are proved from cited results of Goel 2026a, Goel 2026c, Silverman 2009, Diamond–Shurman 2005, Amoroso–Zannier 2000, and Voutier 1996 together with unformalized paper estimates, Riemann–Hurwitz counts, and divided family height bounds of this paper, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The seven main theorems themselves, heights over varying number fields, field costs, elliptic conductors and Faltings heights, Galois closures, finite simple group classification, and the relative Vojta inequality (1.11) are not formalized as stated.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:19:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
