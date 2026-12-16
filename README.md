# Relative Height Laws Halve Szpiro's Generic Discriminant Slope and Unlock Asymptotic Fermat

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.25` (December 16, 2026)  
**Preprint (Hexagon):** [hexagon:2612.02922](https://hexagonmath.org/2612.02922)  
**Archive (Zenodo, all versions):** [doi:10.5281/zenodo.25295362](https://doi.org/10.5281/zenodo.25295362)

This repository contains the frozen manuscript (`v1.25`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Relative Height Laws Halve Szpiro's Generic Discriminant Slope and Unlock Asymptotic Fermat*.

## Summary

We apply relative logarithmic height inequalities over varying number fields of bounded relative degree `m` across four settings: ordinary-support slopes on sum hyperplanes (including seven-term cones and tangent surfaces with six stationary positions), generic discriminant slope bounds halving Szpiro's slope over varying fields, sharp unit-field costs, and asymptotic Fermat-type applications.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/goel_field_costs_szpiro_v1.25.pdf` | Frozen `v1.25` manuscript PDF (30 pages) |
| `paper/goel_field_costs_szpiro_v1.25.tex` | Public LaTeX source for `v1.25` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization companion |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen Lean statement digest |

## Lean 4 Verification Scope

- **Verified declarations (`82` unconditional `PROVED` + `9` `PROVED GIVEN` = `91` mapped declarations, `0` custom axioms):** Selected proof steps across all seven theorems in Lean 4 (`v4.35.0`, checked with `lake comparator` using `nanoda 0.4.32`), including the unit construction and the deductions of the Szpiro and Fermat bounds from the stated height, conductor, and family estimates.
- **Scope boundary:** The underlying height, conductor, and algebraic-family estimates enter as explicit hypotheses and remain outside the formalization.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT.md`](lean/AUDIT.md) for the complete statement map and verification details.

## How to Verify

```bash
cd lean
lake build && lake env lean PrintAxioms.lean
```

## Companion Papers in This Five-Paper Series

| Paper | Title | Repository | Hexagon | Zenodo (all versions) |
| --- | --- | --- | --- | --- |
| Paper 1 | *Conjugate Configurations Flip the Discriminant Penalty Negative and Unlock Exception-Free Extended abc* | [`david44hello/paper_conjugate-configurations-extended-abc`](https://github.com/david44hello/paper_conjugate-configurations-extended-abc) | [2612.02916](https://hexagonmath.org/2612.02916) | [doi:10.5281/zenodo.25295346](https://doi.org/10.5281/zenodo.25295346) |
| Paper 2 | *Spanning Curves Break the Wronskian Barrier That Traps Universal Logarithmic Jets* | [`david44hello/paper_spanning-curves-wronskian-barrier`](https://github.com/david44hello/paper_spanning-curves-wronskian-barrier) | [2612.02917](https://hexagonmath.org/2612.02917) | [doi:10.5281/zenodo.25295348](https://doi.org/10.5281/zenodo.25295348) |
| Paper 3 | *Berkovich Trees Rule Out the Extremal Wronskian Models That Survive Every Local Test* | [`david44hello/paper_berkovich-trees-wronskian-models`](https://github.com/david44hello/paper_berkovich-trees-wronskian-models) | [2612.02920](https://hexagonmath.org/2612.02920) | [doi:10.5281/zenodo.25295355](https://doi.org/10.5281/zenodo.25295355) |
| Paper 4 | *Relative Height Laws Halve Szpiro's Generic Discriminant Slope and Unlock Asymptotic Fermat* | [`david44hello/paper_relative-szpiro-slope-asymptotic-fermat`](https://github.com/david44hello/paper_relative-szpiro-slope-asymptotic-fermat) | [2612.02922](https://hexagonmath.org/2612.02922) | [doi:10.5281/zenodo.25295362](https://doi.org/10.5281/zenodo.25295362) |
| Paper 5 | *Six-Exponential Effective abc Scale Slashed by Ten Orders of Magnitude* | [`david44hello/paper_six-exponential-effective-abc`](https://github.com/david44hello/paper_six-exponential-effective-abc) | [2612.02923](https://hexagonmath.org/2612.02923) | [doi:10.5281/zenodo.25295367](https://doi.org/10.5281/zenodo.25295367) |

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
