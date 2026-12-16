-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import DenseOrbit.Proofs.Restricted
public import DenseOrbit.Proofs.Schur
public import DenseOrbit.Proofs.Embedding
public import DenseOrbit.Proofs.Residue
public import DenseOrbit.Proofs.Growth
public import DenseOrbit.Proofs.KrullDim
public import DenseOrbit.Proofs.Jordan
public import DenseOrbit.Proofs.Congruences
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Statements

One theorem per formalized claim of the paper *Zhang's dense orbit conjecture and rational maps of large
topological degree*. Each docstring names the section and the claim of the paper.

Theorems A and B and Corollary 8.1 are not formalized: Lean's library (Mathlib) has no intersection theory
on projective varieties, no dynamical degrees, no Lang–Weil estimates and no `p`-adic interpolation of
iterates. The statements below are the elementary steps of the proofs, stated unconditionally.
-/

@[expose] public section

open Filter Asymptotics

namespace DenseOrbit

/-! ## §2 A degree bound after one cut -/

/-- §2, bound on the lower dynamical degrees. If `a(s) ≤ K · c^{-s(n-j)} · D^s` for all `s`, with `K > 0`,
`c > 1`, `D > 0` and `j < n`, then the growth rate `λ_j = limsup a(s)^{1/s}` is at most `c^{-(n-j)} D`, and
this bound is strictly less than `D`. -/
theorem sec2_dynamical_degree_bound {a : ℕ → ℝ} {K c D : ℝ} {n j : ℕ}
    (hK : 0 < K) (hc : 1 < c) (hD : 0 < D) (hjn : j < n)
    (ha : ∀ s : ℕ, a s ≤ K * ((c ^ s)⁻¹) ^ (n - j) * D ^ s) :
    growthRate a ≤ ENNReal.ofReal ((c ^ (n - j))⁻¹ * D) ∧ (c ^ (n - j))⁻¹ * D < D :=
  sec2_dynamical_degree_bound_proof hK hc hD hjn ha

/-- §2, "All `a_j(s)` with `j < n` are `O(B^s)`": a nonnegative sequence whose growth rate is less than
`B > 0` is `O(B^s)`. -/
theorem sec2_bigO_of_growthRate_lt {a : ℕ → ℝ} {B : ℝ} (ha : ∀ s : ℕ, 0 ≤ a s) (hB : 0 < B)
    (hlt : growthRate a < ENNReal.ofReal B) :
    a =O[atTop] (fun s : ℕ => B ^ s) :=
  sec2_bigO_of_growthRate_lt_proof ha hB hlt

/-- §2, Lemma 2.1, the expansion behind formula (2):
`H₁ (H₁ + H₂)^{n-1} = Σ_{j=0}^{n-1} C(n-1, j) H₁^{n-j} H₂^j` in any commutative semiring. -/
theorem lem2_1_expansion {R : Type*} [CommSemiring R] (x y : R) {n : ℕ} (hn : 1 ≤ n) :
    x * (x + y) ^ (n - 1) =
      ∑ j ∈ Finset.range n, ((n - 1).choose j : R) * (x ^ (n - j) * y ^ j) :=
  lem2_1_expansion_proof x y hn

/-- §2, Lemma 2.1, formula (2): if `a_j(s) = O(B^s)` for every `j < n`, then
`h · Σ_{j=0}^{n-1} C(n-1, j) a_j(s) = O(B^s)`; the top term `a_n(s)` does not occur. -/
theorem lem2_1_segre_sum {n : ℕ} {B : ℝ} (h : ℝ) (a : ℕ → ℕ → ℝ)
    (ha : ∀ j < n, (fun s : ℕ => a j s) =O[atTop] (fun s : ℕ => B ^ s)) :
    (fun s : ℕ => h * ∑ j ∈ Finset.range n, ((n - 1).choose j : ℝ) * a j s)
      =O[atTop] (fun s : ℕ => B ^ s) :=
  lem2_1_segre_sum_proof h a ha

/-! ## §3 An inverse fiber forces density -/

/-- §3, Lemma 3.1, first step ("a preperiodic orbit is impossible"): a group acting transitively on a set
with at least two elements fixes no point of it. -/
theorem lem3_1_transitive_fiber_no_fixed_point {Γ S : Type*} [Group Γ] [MulAction Γ S]
    [MulAction.IsPretransitive Γ S] [Nontrivial S] (s : S) :
    ∃ γ : Γ, γ • s ≠ s :=
  lem3_1_transitive_fiber_no_fixed_point_proof s

/-- §3, Lemma 3.1, smoothness step: a surjective ring map from a domain of finite Krull dimension onto a ring
of the same Krull dimension is injective ("Both rings have dimension `r`. If the source is regular it is a
domain, so the kernel is zero"). The paper applies it to complete regular local rings. -/
theorem lem3_1_surjection_injective {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    (φ : A →+* B) (hφ : Function.Surjective φ)
    (hdim : ringKrullDim B = ringKrullDim A) (hfin : ringKrullDim A < ⊤) :
    Function.Injective φ :=
  lem3_1_surjection_injective_proof φ hφ hdim hfin

/-- §3, Lemma 3.1, final contradiction: if `a(s) ≥ D^{ms} · d` for all `s ≥ 1`, with `d > 0`, `m ≥ 1` and
`0 ≤ B < D`, then `a(s)` is not `O(B^{ms})`. -/
theorem lem3_1_growth_contradiction {B D d : ℝ} {m : ℕ} (hB : 0 ≤ B) (hBD : B < D) (hm : 1 ≤ m)
    (hd : 0 < d) (a : ℕ → ℝ) (hlow : ∀ s : ℕ, 1 ≤ s → D ^ (m * s) * d ≤ a s) :
    ¬ a =O[atTop] (fun s : ℕ => B ^ (m * s)) :=
  lem3_1_growth_contradiction_proof hB hBD hm hd a hlow

/-- §3, Lemma 3.1, last paragraph: "Every infinite subsequence of the full `f`-orbit contains an infinite
subsequence in one residue class `j` modulo `m`": an infinite set of indices has infinitely many members in
one residue class modulo `m ≥ 1`. -/
theorem lem3_1_residue_class {S : Set ℕ} (hS : S.Infinite) {m : ℕ} (hm : 1 ≤ m) :
    ∃ j < m, {s ∈ S | s % m = j}.Infinite :=
  lem3_1_residue_class_proof hS hm

/-! ## §4 An étale cycle in a prescribed open set -/

/-- §4, Lemma 4.1, counting step: if `N(s) = D^s + o(D^s)` and `b(s) = O(s B^s)` with `0 < B < D`, then
`b(s) < N(s)` for all large `s` ("For large `s` this leaves a cycle contained in `V`"). -/
theorem lem4_1_count {N b : ℕ → ℝ} {B D : ℝ} (hB : 0 < B) (hBD : B < D)
    (hN : (fun s : ℕ => N s - D ^ s) =o[atTop] (fun s : ℕ => D ^ s))
    (hb : b =O[atTop] (fun s : ℕ => (s : ℝ) * B ^ s)) :
    ∀ᶠ s in atTop, b s < N s :=
  lem4_1_count_proof hB hBD hN hb

/-- §4, Lemma 4.2, Schur's observation as proved in the paper: a nonconstant integral polynomial has
infinitely many prime divisors of its nonzero values. -/
theorem lem4_2_schur (P : Polynomial ℤ) (hP : 0 < P.natDegree) :
    {p : ℕ | p.Prime ∧ ∃ z : ℤ, P.eval z ≠ 0 ∧ (p : ℤ) ∣ P.eval z}.Infinite :=
  lem4_2_schur_proof P hP

/-- §4, Lemma 4.2, simple roots and Hensel's lemma: a nonconstant integral polynomial that is separable over
`ℚ` has, for infinitely many primes `p`, a simple root in `ℤ_p`. -/
theorem lem4_2_simple_root_lift (f : Polynomial ℤ) (hdeg : 0 < f.natDegree)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    {p : ℕ | ∃ _ : Fact p.Prime, ∃ x : ℤ_[p],
      Polynomial.aeval x f = 0 ∧ IsUnit (Polynomial.aeval x (Polynomial.derivative f))}.Infinite :=
  lem4_2_simple_root_lift_proof f hdeg hsep

/-- §4, Lemma 4.2. Let `E` be finitely generated over `ℚ` and let `R ⊆ E` be a finitely generated
`ℤ`-subalgebra. For arbitrarily large primes `p` there is an embedding `E → ℚ_p` taking `R` into `ℤ_p`. -/
theorem lem4_2 {E : Type*} [Field E] [CharZero E] (hE : (⊤ : IntermediateField ℚ E).FG)
    (R : Subalgebra ℤ E) (hR : R.FG) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ ∃ _ : Fact p.Prime, ∃ φ : E →+* ℚ_[p], ∀ r ∈ R, ‖φ r‖ ≤ 1 :=
  lem4_2_proof hE R hR N

/-! ## §5 The return disk -/

/-- §5, proof of Lemma 5.1, the analytic step (identity principle for restricted power series): over a
complete ultrametric normed field, a power series `Σ c_n x^n` with `c_n → 0` that has infinitely many distinct
zeros in the closed unit disk has all coefficients zero. -/
theorem lem5_1_restricted_series {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (c : ℕ → K) (hc : Filter.Tendsto c Filter.atTop (nhds 0))
    (hz : {x : K | ‖x‖ ≤ 1 ∧ (∑' n : ℕ, c n * x ^ n) = 0}.Infinite) :
    ∀ n : ℕ, c n = 0 :=
  lem5_1_restricted_series_proof c hc hz

/-- §5, proof of Lemma 5.1, "any closed set containing infinitely many terms of the return sequence contains
all of it": over a complete ultrametric normed field of characteristic zero, if a restricted power series
`Σ c_n z^n` (`c_n → 0`) vanishes at infinitely many natural numbers `z = j`, it vanishes at every natural
number. -/
theorem lem5_1_interpolated_zeros {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (c : ℕ → K) (hc : Filter.Tendsto c Filter.atTop (nhds 0))
    (hz : {j : ℕ | (∑' n : ℕ, c n * (j : K) ^ n) = 0}.Infinite) :
    ∀ j : ℕ, (∑' n : ℕ, c n * (j : K) ^ n) = 0 :=
  lem5_1_interpolated_zeros_proof c hc hz

/-! ## §6 Transitivity by congruences -/

/-- §6, Lemma 6.1, the count in "The constant field": for a subgroup `J` of a finite group `H`, the union of
the conjugates of `J` has at most `1 + [H : J] (|J| - 1)` elements. -/
theorem lem6_1_jordan_count {H : Type*} [Group H] [Finite H] (J : Subgroup H) :
    (⋃ k : H, (fun x : H => k * x * k⁻¹) '' (J : Set H)).ncard ≤ 1 + J.index * (Nat.card J - 1) :=
  lem6_1_jordan_count_proof J

/-- §6, Lemma 6.1, "The constant field": let `G` be a finite group with subgroups `G₀` and `D` such that
`D G₀ = G`, and suppose that each conjugacy class of `G₀` has a member with a `G`-conjugate in `D`. Then
`J = D ∩ G₀` equals `G₀` and `D = G`. (No normality of `G₀` is needed.) -/
theorem lem6_1_constant_field {G : Type*} [Group G] [Finite G] (G₀ D : Subgroup G)
    (hprod : ∀ g : G, ∃ d ∈ D, ∃ n ∈ G₀, g = d * n)
    (hconj : ∀ c : ConjClasses G₀, ∃ σ : G₀, ConjClasses.mk σ = c ∧ ∃ h : G, h * (σ : G) * h⁻¹ ∈ D) :
    D ⊓ G₀ = G₀ ∧ D = ⊤ :=
  lem6_1_constant_field_proof G₀ D hprod hconj

/-! ## §7 Simultaneous specialization -/

/-- §7, the Chinese remainder step: for finitely many distinct primes `p_i` and residue vectors `a_i ∈ ℤ^n`,
there are `a ∈ ℤ^n` and `M ≥ 1` such that every `t ∈ a + M ℤ^n` satisfies `t ≡ a_i (mod p_i)` for all `i`. -/
theorem sec7_crt_class {ι : Type*} [Fintype ι] {n : ℕ} (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (a : ι → Fin n → ℤ) :
    ∃ (a₀ : Fin n → ℤ) (M : ℕ), 1 ≤ M ∧
      ∀ t : Fin n → ℤ, (∀ k, (M : ℤ) ∣ t k - a₀ k) → ∀ i k, (p i : ℤ) ∣ t k - a i k :=
  sec7_crt_class_proof p hp hinj a

/-- §7, "It follows that the intermediate fiber is transitive": the image of a transitive action under an
equivariant surjection is transitive. -/
theorem sec7_image_transitive {Γ Y X : Type*} [Group Γ] [MulAction Γ Y] [MulAction Γ X]
    [MulAction.IsPretransitive Γ Y] (q : Y → X) (hq : ∀ (γ : Γ) (y : Y), q (γ • y) = γ • q y)
    (hsurj : Function.Surjective q) :
    MulAction.IsPretransitive Γ X :=
  sec7_image_transitive_proof q hq hsurj

/-- §7, "the group over `K(x)` is transitive on the sheets of `q_i` above `x`. Indeed any Galois element
taking one such sheet to another must fix their common image": for a transitive action and an equivariant
map `q`, the stabilizer of `q(y₁)` carries `y₁` to every `y₂` with `q(y₂) = q(y₁)`. -/
theorem sec7_stabilizer_transitive {Γ Y X : Type*} [Group Γ] [MulAction Γ Y] [MulAction Γ X]
    [MulAction.IsPretransitive Γ Y] (q : Y → X) (hq : ∀ (γ : Γ) (y : Y), q (γ • y) = γ • q y)
    (y₁ y₂ : Y) (h12 : q y₁ = q y₂) :
    ∃ γ ∈ MulAction.stabilizer Γ (q y₁), γ • y₁ = y₂ :=
  sec7_stabilizer_transitive_proof q hq y₁ y₂ h12

end DenseOrbit
