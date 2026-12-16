-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import DenseOrbit.Proofs.Denominators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.Separable
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# §4, Lemma 4.2: Schur's observation and simple roots in `ℤ_p`

* `lem4_2_schur_proof`: a nonconstant integral polynomial has infinitely many prime divisors of its
  nonzero values. Proof as in the paper: if all such primes divided `N`, pick `a` with `b = P(a) ≠ 0`;
  then `P(a + bNt) = b · m` with `m ≡ 1 (mod N)`, and for suitable `t` we have `m ≠ 0, ±1`, so `m` has
  a prime factor, which divides a nonzero value of `P` but not `N`.
* `lem4_2_simple_root_lift_proof`: if moreover `f` is separable over `ℚ`, then `U f + V f' = c ≠ 0`
  with `U, V ∈ ℤ[X]`; for the infinitely many primes `p ∤ c` dividing some `f(z)`, `f'(z)` is a unit
  mod `p`, and Hensel's lemma lifts `z` to a simple root in `ℤ_p`.
-/

@[expose] public section

open Polynomial

namespace DenseOrbit

/-- A nonconstant integral polynomial takes any given value only finitely often. -/
theorem finite_setOf_eval_eq_of_natDegree_pos (P : Polynomial ℤ) (hP : 0 < P.natDegree) (c : ℤ) :
    {y : ℤ | P.eval y = c}.Finite := by
  have h0 : P - C c ≠ 0 := by
    intro h
    have hdeg := congrArg natDegree h
    rw [natDegree_sub_C, natDegree_zero] at hdeg
    omega
  refine (finite_setOfPred_isRoot h0).subset fun y hy => ?_
  simp only [Set.mem_ofPred_eq] at hy ⊢
  simp [IsRoot.def, hy]

/-- The finitely many arguments at which `P` takes one of the values `0`, `b`, `-b`. -/
theorem finite_setOf_eval_bad (P : Polynomial ℤ) (hP : 0 < P.natDegree) (b : ℤ) :
    {y : ℤ | P.eval y = 0 ∨ P.eval y = b ∨ P.eval y = -b}.Finite := by
  have h := ((finite_setOf_eval_eq_of_natDegree_pos P hP 0).union
    (finite_setOf_eval_eq_of_natDegree_pos P hP b)).union
    (finite_setOf_eval_eq_of_natDegree_pos P hP (-b))
  refine h.subset fun y hy => ?_
  rcases hy with hy | hy | hy
  · exact Or.inl (Or.inl hy)
  · exact Or.inl (Or.inr hy)
  · exact Or.inr hy

/-- Some argument avoids the finite bad set along the progression `a + b N t`. -/
theorem exists_progression_avoids (P : Polynomial ℤ) (hP : 0 < P.natDegree) (a b N : ℤ)
    (hbN : b * N ≠ 0) :
    ∃ t : ℤ, ¬ (P.eval (a + b * N * t) = 0 ∨ P.eval (a + b * N * t) = b ∨
      P.eval (a + b * N * t) = -b) := by
  have hinj : Function.Injective fun t : ℤ => a + b * N * t := by
    intro t₁ t₂ h
    exact mul_left_cancel₀ hbN (by simpa using h)
  obtain ⟨y, ⟨t, rfl⟩, hy⟩ :=
    ((Set.infinite_range_of_injective hinj).sdiff (finite_setOf_eval_bad P hP b)).nonempty
  exact ⟨t, hy⟩

/-- Key step: a prime factor of `P(a + bNt) / b` lies in the Schur set but does not divide `N`. -/
theorem schur_value_eq (P : Polynomial ℤ) (a N t : ℤ) :
    ∃ k : ℤ, P.eval (a + P.eval a * N * t) = P.eval a * (1 + N * (t * k)) := by
  obtain ⟨k, hk⟩ := sub_dvd_eval_sub (a + P.eval a * N * t) a P
  refine ⟨k, ?_⟩
  have hsub : a + P.eval a * N * t - a = P.eval a * N * t := by ring
  rw [hsub] at hk
  linear_combination hk

/-- §4, Lemma 4.2, Schur's observation as proved in the paper: a nonconstant integral polynomial has
infinitely many prime divisors of its nonzero values. -/
theorem lem4_2_schur_proof (P : Polynomial ℤ) (hP : 0 < P.natDegree) :
    {p : ℕ | p.Prime ∧ ∃ z : ℤ, P.eval z ≠ 0 ∧ (p : ℤ) ∣ P.eval z}.Infinite := by
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨a, ha⟩ := (finite_setOf_eval_eq_of_natDegree_pos P hP 0).infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ha
  set b := P.eval a with hb
  set N : ℤ := (B.factorial : ℤ) with hN
  have hN0 : N ≠ 0 := by
    rw [hN]; exact_mod_cast (Nat.factorial_pos B).ne'
  obtain ⟨t, ht⟩ := exists_progression_avoids P hP a b N (mul_ne_zero ha hN0)
  obtain ⟨k, hk⟩ := schur_value_eq P a N t
  rw [← hb] at hk
  set y := a + b * N * t with hy
  set m := 1 + N * (t * k) with hm
  have hm1 : m.natAbs ≠ 1 := by
    intro h1
    rcases Int.natAbs_eq_iff.mp h1 with h | h
    · exact ht (Or.inr (Or.inl (by rw [hk, h]; ring)))
    · exact ht (Or.inr (Or.inr (by rw [hk, h]; push_cast; ring)))
  have hq := Nat.minFac_prime hm1
  have hqm : ((m.natAbs.minFac : ℕ) : ℤ) ∣ m := Int.ofNat_dvd_left.mpr (Nat.minFac_dvd _)
  have hPy0 : P.eval y ≠ 0 := fun h => ht (Or.inl h)
  have hqS : m.natAbs.minFac ∈
      {p : ℕ | p.Prime ∧ ∃ z : ℤ, P.eval z ≠ 0 ∧ (p : ℤ) ∣ P.eval z} :=
    ⟨hq, y, hPy0, by rw [hk]; exact dvd_mul_of_dvd_right hqm b⟩
  have hqN : ((m.natAbs.minFac : ℕ) : ℤ) ∣ N := by
    rw [hN]
    exact Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hq.pos (hB hqS))
  have hq1 : ((m.natAbs.minFac : ℕ) : ℤ) ∣ 1 := by
    have h := dvd_sub hqm (dvd_mul_of_dvd_left hqN (t * k))
    rwa [hm, add_sub_cancel_right] at h
  exact hq.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hq1))

/-- §4, Lemma 4.2, simple roots and Hensel's lemma: a nonconstant integral polynomial that is separable
over `ℚ` has, for infinitely many primes `p`, a simple root in `ℤ_p`. -/
theorem lem4_2_simple_root_lift_proof (f : Polynomial ℤ) (hdeg : 0 < f.natDegree)
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    {p : ℕ | ∃ _ : Fact p.Prime, ∃ x : ℤ_[p],
      Polynomial.aeval x f = 0 ∧ IsUnit (Polynomial.aeval x (Polynomial.derivative f))}.Infinite := by
  have hcop : IsCoprime (f.map (Int.castRingHom ℚ)) ((derivative f).map (Int.castRingHom ℚ)) := by
    rw [← derivative_map]; exact hsep
  obtain ⟨U, V, c, hc, hUV⟩ := clear_bezout ℚ f (derivative f) (by
    simpa only [algebraMap_int_eq] using hcop)
  have hT : {p : ℕ | (p : ℤ) ∣ c}.Finite := by
    refine (Set.finite_Iic c.natAbs).subset fun p hp => ?_
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hc) (Int.ofNat_dvd_left.mp hp)
  refine ((lem4_2_schur_proof f hdeg).sdiff hT).mono ?_
  rintro p ⟨⟨hp, z, -, hpz⟩, hpc⟩
  have : Fact p.Prime := ⟨hp⟩
  have hpd : ¬ (p : ℤ) ∣ (derivative f).eval z := by
    intro hd
    apply hpc
    have hev := congrArg (eval z) hUV
    simp only [eval_add, eval_mul, eval_C] at hev
    rw [← hev]
    exact dvd_add (dvd_mul_of_dvd_right hpz _) (dvd_mul_of_dvd_right hd _)
  have haev : ∀ g : Polynomial ℤ, aeval (z : ℤ_[p]) g = ((g.eval z : ℤ) : ℤ_[p]) := by
    intro g
    have := aeval_algebraMap_apply_eq_algebraMap_eval (A := ℤ_[p]) z g
    simpa [algebraMap_int_eq] using this
  have hfa : ‖aeval (z : ℤ_[p]) f‖ < 1 := by
    rw [haev]; exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr hpz
  have hfd : ‖aeval (z : ℤ_[p]) (derivative f)‖ = 1 := by
    rw [haev]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => hpd ?_)
    exact (PadicInt.norm_int_lt_one_iff_dvd _).mp hlt
  have hnorm : ‖aeval (z : ℤ_[p]) f‖ < ‖aeval (z : ℤ_[p]) (derivative f)‖ ^ 2 := by
    rw [hfd, one_pow]; exact hfa
  obtain ⟨x, hx, -, hxd, -⟩ := hensels_lemma hnorm
  exact ⟨‹_›, x, hx, PadicInt.isUnit_iff.mpr (hxd.trans hfd)⟩

end DenseOrbit
