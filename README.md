# Zhang's (2006) Dense Orbit Conjecture Proved in Every Dimension

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/QSPJK.MQLOQ  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25558851  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25303398  
**Hexagon:** https://hexagonmath.org/2612.03021  

This repository contains the frozen manuscript (`v2`), public LaTeX source, figures, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Zhang's (2006) Dense Orbit Conjecture Proved in Every Dimension*.

## Summary

We prove Zhang's (2006) dense orbit conjecture that every polarized endomorphism of a projective variety over a number field has an algebraic point whose forward orbit is Zariski dense, in every dimension, with no smoothness assumption, and for all int-amplified endomorphisms. More generally, we establish Zariski-dense orbits for dominant rational self-maps on geometrically integral projective varieties over finitely generated fields of characteristic zero.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/zhang_dense_orbit_conjecture_v2.pdf` | Frozen `v2` manuscript PDF |
| `paper/zhang_dense_orbit_conjecture_v2.tex` | Public LaTeX source for `v2` (with `paper/figures/*.pdf`) |
| `lean/` | Pure-Mathlib Lean 4 formalization companion (pinned at tag [`v1.10`](https://github.com/david44hello/paper_zhang-dense-orbit-conjecture/tree/v1.10/lean)) |
| `comparator/` | Frozen statement definitions and `lake comparator` configuration (`nanoda 0.4.32`) |

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_zhang-dense-orbit-conjecture/tree/v1.10/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 19 checked statements (Lemma 4.2 in full—Schur's prime-divisor step, simple-root Hensel lift, and p-adic integral embedding—together with 16 standalone algebraic, asymptotic, group-theoretic, and ultrametric steps under their displayed hypotheses supporting Sections 2–7: the dynamical-degree growth bounds of Section 2, binomial and Segre-sum bounds of Lemma 2.1, transitive-fiber, Krull-dimension surjection, growth contradiction, and residue-class steps of Lemma 3.1, counting step of Lemma 4.1, restricted power-series identity principle of Lemma 5.1, Jordan conjugation bound and constant-field subgroup step of Lemma 6.1, and congruence-class and transitive-action steps of Section 7) are proved unconditionally using only Lean's three standard axioms. Theorems A and B, Corollary 8.1, Lemmas 2.1, 3.1, 4.1, 5.1, and 6.1 as geometric statements, intersection theory on projective varieties, dynamical degrees, and p-adic interpolation of iterates are not formalized as stated.

## License

- Manuscript and figures (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 09:10:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981298** (`2026-12-23 09:35:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
