-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import DenseOrbit.Proofs.Denominators
public import DenseOrbit.Proofs.Specialize
public import Mathlib.RingTheory.Adjoin.FG

/-! Pass from an integral solution of a primitive equation to a field embedding
with integral images of all generators. -/

open Polynomial

namespace DenseOrbit

variable {A F E : Type*} [CommRing A] [Field F] [Field E]
    [Algebra A F] [IsFractionRing A F] [Algebra F E]

omit [IsFractionRing A F] in
private theorem evaluate_cleared {p : ℕ} [Fact p.Prime]
    (φ : A →+* ℤ_[p]) (σ : F →+* ℚ_[p])
    (hσ : σ.comp (algebraMap A F) = PadicInt.Coe.ringHom.comp φ)
    (z : ℤ_[p]) {Q : A[X]} {g : F[X]} {d : A}
    (he : Q.map (algebraMap A F) = C (algebraMap A F d) * g) :
    (↑(Q.eval₂ φ z) : ℚ_[p]) = (φ d : ℚ_[p]) * g.eval₂ σ (z : ℚ_[p]) := by
  have hd : σ (algebraMap A F d) = (φ d : ℚ_[p]) := DFunLike.congr_fun hσ d
  change PadicInt.Coe.ringHom (Q.eval₂ φ z) = _
  rw [hom_eval₂, ← hσ, ← eval₂_map, he, eval₂_mul, eval₂_C, hd]
  rfl

private theorem lift_at_root {L : Type*} [Field L] (basis : PowerBasis F E)
    (σ : F →+* L) (w : L) (hw : (minpoly F basis.gen).eval₂ σ w = 0) :
    ∃ ψ : E →+* L, ∀ g : F[X], ψ (aeval basis.gen g) = g.eval₂ σ w := by
  let alg : Algebra F L := σ.toAlgebra
  have hroot : aeval w (minpoly F basis.gen) = 0 := hw
  exact ⟨(basis.lift w hroot).toRingHom, basis.lift_aeval w hroot⟩

private theorem lift_fraction (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    {L : Type*} [Field L] (ψ : A →+* L) (hi : Function.Injective ψ) :
    ∃ σ : F →+* L, σ.comp (algebraMap A F) = ψ :=
  ⟨IsFractionRing.lift hi, RingHom.ext (IsFractionRing.lift_algebraMap hi)⟩

private theorem lift_basis (basis : PowerBasis F E) (S : Finset E)
    {P : A[X]} {s e : A} (hs : s ≠ 0)
    (hP : P.map (algebraMap A F) = C (algebraMap A F s) * minpoly F basis.gen)
    (hall : ∀ r ∈ S, ∃ (c : A) (Q : A[X]) (g : F[X]),
      c ∣ e ∧ Q.map (algebraMap A F) = C (algebraMap A F c) * g ∧ r = aeval basis.gen g)
    {p : ℕ} [Fact p.Prime] (φ : A →+* ℤ_[p]) (hi : Function.Injective φ)
    (hu : IsUnit (φ e)) (z : ℤ_[p]) (hz : P.eval₂ φ z = 0) :
    ∃ ψ : E →+* ℚ_[p], ∀ r ∈ S, ‖ψ r‖ ≤ 1 := by
  have hinj : Function.Injective (PadicInt.Coe.ringHom.comp φ) :=
    fun _ _ h => hi (PadicInt.coe_inj.mp h)
  obtain ⟨σ, hσ⟩ := lift_fraction F _ hinj
  have hroot : (minpoly F basis.gen).eval₂ σ (z : ℚ_[p]) = 0 := by
    have heq := evaluate_cleared φ σ hσ z hP
    rw [hz, PadicInt.coe_zero] at heq
    have hne : (φ s : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr
      (fun h => hs (hi (h.trans (map_zero φ).symm)))
    exact (mul_eq_zero.mp heq.symm).resolve_left hne
  obtain ⟨ψ, hψ⟩ := lift_at_root basis σ _ hroot
  refine ⟨ψ, ?_⟩
  intro r hr
  obtain ⟨c, Q, g, hc, hQ, rfl⟩ := hall r hr
  have hunit := isUnit_of_dvd_unit (map_dvd φ hc) hu
  have heq := congrArg norm (evaluate_cleared φ σ hσ z hQ)
  rw [norm_mul, PadicInt.norm_coe, PadicInt.norm_coe, PadicInt.isUnit_iff.mp hunit, one_mul] at heq
  rw [hψ]
  exact heq.symm.trans_le (PadicInt.norm_le_one (Q.eval₂ φ z))

public theorem embed_generators {ι : Type*} [Finite ι]
    [Algebra (MvPolynomial ι ℤ) F] [IsFractionRing (MvPolynomial ι ℤ) F]
    [Algebra.IsSeparable F E] (basis : PowerBasis F E)
    (schur : ∀ f : ℤ[X], 0 < f.natDegree →
      {p : ℕ | p.Prime ∧ ∃ z : ℤ, f.eval z ≠ 0 ∧ (p : ℤ) ∣ f.eval z}.Infinite)
    (S : Finset E) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ ∃ _ : Fact p.Prime, ∃ ψ : E →+* ℚ_[p], ∀ r ∈ S, ‖ψ r‖ ≤ 1 := by
  let B := MvPolynomial ι ℤ
  obtain ⟨e, he, hall⟩ := common_denominator B basis S
  obtain ⟨P, a, b, d, s, hdeg, hd, hbez, hed, hs, hP⟩ :=
    primitive_equation B (minpoly F basis.gen)
      (minpoly.natDegree_pos (Algebra.IsSeparable.isIntegral F basis.gen))
      (Algebra.IsSeparable.isSeparable F basis.gen) e he
  obtain ⟨p, hp, inst, φ, hi, hu, z, hz⟩ :=
    specialize_root schur P a b d hdeg hd hbez N
  exact ⟨p, hp, inst, lift_basis basis S hs hP hall φ hi
    (isUnit_of_dvd_unit (map_dvd φ hed) hu) z hz⟩

public theorem integral_on_adjoin {p : ℕ} [Fact p.Prime] (ψ : E →+* ℚ_[p]) (S : Finset E)
    (h : ∀ r ∈ S, ‖ψ r‖ ≤ 1) :
    ∀ r ∈ Algebra.adjoin ℤ (S : Set E), ‖ψ r‖ ≤ 1 := by
  intro r hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap n => simpa using (Padic.norm_int_le_one (p := p) n)
  | add x y _ _ hx hy => rw [map_add]; exact (Padic.nonarchimedean _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

end DenseOrbit
