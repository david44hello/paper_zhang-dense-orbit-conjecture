# Lean proofs: steps of Zhang's dense orbit conjecture for maps of large topological degree

This folder proves in Lean 4 selected elementary steps of the proofs of the paper's theorems, stated with Lean's mathematical library: the bound on the lower dynamical degrees and the growth estimates of §2, the binomial count behind the one-cut bound of Lemma 2.1, the fixed-point, smoothness, growth and residue-class steps of Lemma 3.1, the counting step of Lemma 4.1, Lemma 4.2 itself (embeddings of finitely generated fields into ℚ_p, with Schur's prime divisors and the Hensel lift), the identity principle for restricted power series behind the last step of Lemma 5.1, the group-theoretic core of Lemma 6.1, and the congruence and transitivity steps of §7. Every theorem is proved outright, with its hypotheses stated in full. Theorems A and B and Corollary 8.1 themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 19 distinct declarations across 19 mapped rows (9 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
