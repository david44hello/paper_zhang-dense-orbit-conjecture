-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import DenseOrbit.Proofs.Embed
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Choose independent parameters, pass to their fraction field, and use
separability in characteristic zero. -/

open Polynomial

namespace DenseOrbit

variable {E : Type*} [Field E] [CharZero E] [Algebra.EssFiniteType ℚ E]

private theorem embed_algebraic {ι : Type*} [Finite ι]
    {A : Type*} [CommRing A] [IsDomain A] [Algebra A E] [Algebra.IsAlgebraic A E]
    (e : MvPolynomial ι ℤ ≃+* A) (hi : Function.Injective (algebraMap A E))
    (schur : ∀ f : ℤ[X], 0 < f.natDegree →
      {p : ℕ | p.Prime ∧ ∃ z : ℤ, f.eval z ≠ 0 ∧ (p : ℤ) ∣ f.eval z}.Infinite)
    (S : Finset E) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ ∃ _ : Fact p.Prime, ∃ ψ : E →+* ℚ_[p], ∀ r ∈ S, ‖ψ r‖ ≤ 1 := by
  let F := FractionRing A
  let σ : F →+* E := IsFractionRing.lift hi
  let alg : Algebra F E := σ.toAlgebra
  have : IsScalarTower A F E :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hi x).symm
  have : Algebra.IsAlgebraic F E :=
    Algebra.IsAlgebraic.extendScalars (IsFractionRing.injective A F)
  have : CharZero F := by
    constructor
    intro m n h
    exact Nat.cast_injective (R := E)
      ((map_natCast σ m).symm.trans ((congrArg σ h).trans (map_natCast σ n)))
  have : Algebra.EssFiniteType F E := Algebra.EssFiniteType.of_comp ℚ F E
  have : FiniteDimensional F E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let polyAlg : Algebra (MvPolynomial ι ℤ) F :=
    ((algebraMap A F).comp e.toRingHom).toAlgebra
  have : IsFractionRing (MvPolynomial ι ℤ) F :=
    IsFractionRing.of_ringEquiv_left e (fun _ => rfl)
  exact embed_generators (ι := ι) (Field.powerBasisOfFiniteOfSeparable F E) schur S N

/-- Reduce the general embedding statement to Schur's prime-divisor theorem. -/
public theorem embed_of_schur
    (schur : ∀ f : ℤ[X], 0 < f.natDegree →
      {p : ℕ | p.Prime ∧ ∃ z : ℤ, f.eval z ≠ 0 ∧ (p : ℤ) ∣ f.eval z}.Infinite)
    (R : Subalgebra ℤ E) (hR : R.FG) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ ∃ _ : Fact p.Prime, ∃ φ : E →+* ℚ_[p], ∀ r ∈ R, ‖φ r‖ ≤ 1 := by
  obtain ⟨t, ht⟩ := exists_finset_isTranscendenceBasis ℚ E
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have h : IsTranscendenceBasis ℤ ((↑) : t → E) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ ℚ).mpr ht
  have := h.isAlgebraic
  obtain ⟨S, rfl⟩ := hR
  obtain ⟨p, hp, inst, ψ, hψ⟩ := embed_algebraic (E := E)
    h.1.aevalEquiv.toRingEquiv (fun _ _ h => Subtype.ext h) schur S N
  exact ⟨p, hp, inst, ψ, integral_on_adjoin ψ S hψ⟩

end DenseOrbit
