# Zhang's (2006) Dense Orbit Conjecture Proved in Every Dimension

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1.10` (December 16, 2026)  
**Preprint:** [Hexagon `2612.03021`](https://hexagonmath.org/2612.03021) · [Zenodo Concept DOI `10.5281/zenodo.25303398`](https://doi.org/10.5281/zenodo.25303398) (`v1.10`: [10.5281/zenodo.25303399](https://doi.org/10.5281/zenodo.25303399))

This repository contains the frozen manuscript (`v1.10`), public LaTeX source, figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Zhang's (2006) Dense Orbit Conjecture Proved in Every Dimension*.

## Summary

We prove Zhang's (2006) dense orbit conjecture that every polarized endomorphism of a projective variety over a number field has an algebraic point whose forward orbit is Zariski dense, in every dimension, with no smoothness assumption, and for all int-amplified endomorphisms. More generally, we establish Zariski-dense orbits for dominant rational self-maps on geometrically integral projective varieties over finitely generated fields of characteristic zero.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/zhang_dense_orbit_conjecture_v1.10.pdf` | Frozen `v1.10` manuscript PDF (17 pages) |
| `paper/zhang_dense_orbit_conjecture_v1.10.tex` | Public LaTeX source for `v1.10` (with `paper/figures/*.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization companion (`19` unconditional declarations including Lemma 4.2 in full, `0` custom axioms) |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, figures, repository metadata, and frozen Lean statement digest |

## Lean 4 Verification Scope

- **Verified declarations (`19` unconditional `PROVED` / `0` `PROVED GIVEN`, `0` custom axioms):** Lemma 4.2 in full and selected steps of the other proofs in Sections 2–7 (the numerical growth estimates of Section 2, the ring-theoretic, growth, and residue-class steps of Lemma 3.1, the counting step of Lemma 4.1, the identity principle for restricted power series used in Lemma 5.1, the group-theoretic core of Lemma 6.1, and the congruence and transitivity steps of Section 7), checked in Lean 4 (`v4.35.0`) with `lake comparator` using `nanoda 0.4.32`.
- **Scope boundary:** Lean's library does not yet contain intersection theory on projective varieties, dynamical degrees, or `p`-adic interpolation of iterates, so Theorems A and B and Corollary 8.1 themselves are not formalized.

See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), and [`lean/AUDIT.md`](lean/AUDIT.md) for the complete statement map and verification details.

## How to Verify

```bash
cd lean
bash scripts/check.sh
```

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
