-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import DenseOrbit.Proofs.Independent

/-! Specialization of one primitive equation, retaining a finite list of
denominators and an integral root. -/

namespace DenseOrbit

open Polynomial

private theorem residue_zero_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ¬ IsUnit x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
  rfl

private theorem lift_special_root {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime]
    (φ : A →+* ℤ_[p]) (P a b : A[X]) (d : A)
    (hbez : a * P + b * derivative P = C d) (hd : IsUnit (φ d))
    (x : ℤ_[p]) (hx : PadicInt.toZMod (P.eval₂ φ x) = 0) :
    ∃ z : ℤ_[p], P.eval₂ φ z = 0 := by
  let alg : Algebra A ℤ_[p] := φ.toAlgebra
  have hx' : PadicInt.toZMod (aeval x P) = 0 := hx
  have hu : IsUnit (aeval x (derivative P)) := by
    by_contra hn
    have hder := (residue_zero_iff _).mpr hn
    have he := congrArg (fun q => PadicInt.toZMod (aeval x q)) hbez
    simp only [map_add, map_mul, hx', hder, mul_zero, add_zero, aeval_C] at he
    exact (residue_zero_iff (φ d)).mp he.symm hd
  have hnorm : ‖aeval x P‖ < ‖aeval x (derivative P)‖ ^ 2 := by
    rw [PadicInt.isUnit_iff.mp hu, one_pow]
    exact PadicInt.not_isUnit_iff.mp ((residue_zero_iff _).mp hx')
  obtain ⟨z, hz, _⟩ := hensels_lemma hnorm
  exact ⟨z, hz⟩

/-- Specialize integral parameters preserving the leading coefficient and
a nonzero Bézout constant. Schur gives a root modulo a large prime. Vary
the parameters in their residue box to obtain injectivity, then lift. -/
public theorem specialize_root {ι : Type*} [Finite ι]
    (schur : ∀ f : ℤ[X], 0 < f.natDegree →
      {p : ℕ | p.Prime ∧ ∃ z : ℤ, f.eval z ≠ 0 ∧ (p : ℤ) ∣ f.eval z}.Infinite)
    (P a b : (MvPolynomial ι ℤ)[X]) (d : MvPolynomial ι ℤ)
    (hp : 0 < P.natDegree) (hd : d ≠ 0) (hbez : a * P + b * derivative P = C d)
    (N : ℕ) : ∃ p : ℕ, N < p ∧ ∃ _ : Fact p.Prime,
      ∃ φ : MvPolynomial ι ℤ →+* ℤ_[p], Function.Injective φ ∧
        IsUnit (φ d) ∧ ∃ z : ℤ_[p], P.eval₂ φ z = 0 := by
  have hl := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp)
  obtain ⟨t, ht⟩ : ∃ t : ι → ℤ, MvPolynomial.eval t (P.leadingCoeff * d) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hl hd (MvPolynomial.funext (fun t => by rw [h, map_zero]))
  rw [map_mul, mul_ne_zero_iff] at ht
  let τ := MvPolynomial.eval t
  have hdeg : 0 < (P.map τ).natDegree := by
    rwa [natDegree_map_of_leadingCoeff_ne_zero τ ht.1]
  obtain ⟨p, ⟨hprime, z, _, hz⟩, hlarge⟩ :=
    (schur (P.map τ) hdeg).exists_gt (max N (τ d).natAbs)
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨φ, hi, he⟩ := independent_in_box t p
  have hu : IsUnit (φ d) := by
    by_contra hbad
    have heq := (residue_zero_iff _).mpr hbad
    rw [← RingHom.comp_apply, he, RingHom.comp_apply, Int.coe_castRingHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at heq
    have hdiv : p ∣ (τ d).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr heq
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hlarge))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr ht.2) hdiv)
  refine ⟨p, lt_of_le_of_lt (le_max_left _ _) hlarge, ‹Fact p.Prime›, φ, hi, hu, ?_⟩
  apply lift_special_root φ P a b d hbez hu (z : ℤ_[p])
  rw [hom_eval₂, he, map_intCast]
  have hroot := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hz
  rw [eval_map] at hroot
  simpa only [hom_eval₂, Int.coe_castRingHom] using
    (show Int.castRingHom (ZMod p) (P.eval₂ τ z) = 0 from hroot)

end DenseOrbit
