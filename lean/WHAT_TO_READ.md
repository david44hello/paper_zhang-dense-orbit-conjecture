# What to read

This folder proves in Lean 4 selected elementary steps of the proofs of Theorems A and B that can be stated with Lean's mathematical library (Mathlib). Theorems A and B and Corollary 8.1 themselves are not formalized: they require intersection theory on singular projective varieties, dynamical degrees of rational maps, point counts over finite fields of Lang–Weil type, `p`-adic interpolation of iterates, Hilbert specialization for finite étale covers and Xie's adelic topology, which are beyond the library. Every Lean theorem here is proved outright, with its hypotheses stated in full. No result of another paper is assumed, and the Lean files contain no axioms of their own.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The statements are in [DenseOrbit/Paper/Statements.lean](DenseOrbit/Paper/Statements.lean) and the one shared definition, the growth rate `limsup a(s)^{1/s}` (taken in `[0, ∞]`), in [DenseOrbit/Defs.lean](DenseOrbit/Defs.lean). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Proved

- `sec2_dynamical_degree_bound` (§2): if a(s) ≤ K · c^{−s(n−j)} · D^s for all s, with K > 0, c > 1, D > 0 and j < n, then the growth rate of a is at most c^{−(n−j)} D, and this is less than D.
- `sec2_bigO_of_growthRate_lt` (§2): a nonnegative sequence whose growth rate is less than B > 0 is O(B^s).
- `lem2_1_expansion` and `lem2_1_segre_sum` (Lemma 2.1, formula (2)): for n ≥ 1, x(x + y)^{n−1} = Σ_{j<n} C(n−1, j) x^{n−j} y^j in any commutative semiring; and if a_j(s) = O(B^s) for every j < n, then h · Σ_{j<n} C(n−1, j) a_j(s) = O(B^s).
- `lem3_1_transitive_fiber_no_fixed_point` (Lemma 3.1): a group acting transitively on a set with at least two elements fixes no point of it.
- `lem3_1_surjection_injective` (Lemma 3.1): a surjective ring map from a domain of finite Krull dimension onto a ring of the same Krull dimension is injective.
- `lem3_1_growth_contradiction` (Lemma 3.1): if a(s) ≥ D^{ms} d for all s ≥ 1, with d > 0, m ≥ 1 and 0 ≤ B < D, then a(s) is not O(B^{ms}).
- `lem3_1_residue_class` (Lemma 3.1): an infinite set of natural numbers has infinitely many members in one residue class modulo m ≥ 1.
- `lem4_1_count` (Lemma 4.1): if N(s) = D^s + o(D^s) and b(s) = O(s B^s) with 0 < B < D, then b(s) < N(s) for all large s.
- `lem4_2_schur` (Lemma 4.2): a nonconstant integral polynomial has infinitely many prime divisors of its nonzero values.
- `lem4_2_simple_root_lift` (Lemma 4.2): a nonconstant integral polynomial that is separable over ℚ has a simple root in ℤ_p for infinitely many primes p.
- `lem4_2` (Lemma 4.2): for a field E finitely generated over ℚ and a finitely generated ℤ-subalgebra R of E, there are arbitrarily large primes p with an embedding E → ℚ_p taking R into ℤ_p.
- `lem5_1_restricted_series` and `lem5_1_interpolated_zeros` (Lemma 5.1, last step): over a complete ultrametric normed field, a power series Σ c_n x^n with c_n → 0 that has infinitely many distinct zeros in the closed unit disk has all coefficients zero; and, in characteristic zero, such a series that vanishes at infinitely many natural numbers vanishes at every natural number.
- `lem6_1_jordan_count` (Lemma 6.1): the union of the conjugates of a subgroup J of a finite group H has at most 1 + [H : J](|J| − 1) elements.
- `lem6_1_constant_field` (Lemma 6.1): if D G₀ = G for subgroups D and G₀ of a finite group G, and each conjugacy class of G₀ has a member with a G-conjugate in D, then D ∩ G₀ = G₀ and D = G.
- `sec7_crt_class` (§7): for finitely many distinct primes p_i and residue vectors a_i ∈ ℤ^n there are a ∈ ℤ^n and M ≥ 1 such that every t ∈ a + Mℤ^n satisfies t ≡ a_i mod p_i for all i.
- `sec7_image_transitive` and `sec7_stabilizer_transitive` (§7): the image of a transitive action under an equivariant surjection is transitive; and for a transitive action and an equivariant map q, the stabilizer of q(y₁) carries y₁ to every y₂ with q(y₂) = q(y₁).

## Not formalized

Theorems A and B and Corollary 8.1; the absence of invariant rational functions (§1); the comparison between models (1); the geometric parts of Lemmas 2.1 and 3.1 (Segre degrees of graphs, orbit closures, closed graphs of rational maps); Lemma 4.1 as a statement about periodic points (it uses the count of Dinh, Nguyên and Truong and resolution of singularities); Lemma 5.1 apart from its last step (it uses `p`-adic interpolation of iterates); and Lemma 6.1 as a statement about finite étale covers (it uses the Hrushovski–Lang–Weil estimates). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names, for each, what is beyond Lean's library.

## Where Lean takes another route

The Lean statements quantify over all data with the stated properties, so several are more general than the printed steps. `lem6_1_constant_field` does not assume that G₀ is normal in G, and assumes a G-conjugate in D for one member of each conjugacy class of G₀ only. Its proof counts fixed points of G₀ acting on the cosets G/D (Burnside's lemma) instead of bounding the union of conjugates of J = D ∩ G₀; the paper's bound on that union is proved separately as `lem6_1_jordan_count`. `lem3_1_surjection_injective` holds for every domain of finite Krull dimension, not only for the complete regular local rings to which the paper applies it. In `lem4_2` the proof follows the printed outline (clear denominators of the primitive element over the parameter ring, Schur's prime divisors at an integer specialization, independent lifts of the parameters in their residue classes, Hensel's lemma), choosing the independent lifts by a Baire category argument. `lem5_1_restricted_series` holds over every complete ultrametric field and uses a Strassmann-style argument, dividing out successive roots to bound every coefficient, instead of the paper's accumulation point in ℤ_p and translation; `lem5_1_interpolated_zeros` follows from it.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the 19 theorems of `DenseOrbit/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md).
- `#print axioms` for each of the 19 theorems: only `propext`, `Classical.choice` and `Quot.sound` (`sec7_image_transitive` uses none of them and `sec7_stabilizer_transitive` uses only `propext`), as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats nine of them.
- The Lean kernel replayed the 15 modules containing declarations. The root module contains imports only.
- The export of the whole library (35,631 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche`, `con-ron`, the NanoDa bundled with the comparator, and NanoDa 0.4.32. All seven checker runs passed.
- `lake comparator` on the 19 theorems: four runs, standard and `--paranoid`, once with the NanoDa bundled with the comparator and once with NanoDa 0.4.32. All four ended with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
