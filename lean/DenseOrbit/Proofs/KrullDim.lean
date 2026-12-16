-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Lemma 3.1, smoothness step

A surjective ring map from a domain of finite Krull dimension onto a ring of the same Krull dimension is
injective. A nonzero kernel element `x` is a non-zero-divisor of the domain, so
`dim B + 1 ≤ dim A` (`ringKrullDim_succ_le_of_surjective`), contradicting `dim B = dim A < ⊤`.
-/

@[expose] public section

namespace DenseOrbit

/-- In `WithBot ℕ∞`, no value `d` with `⊥ < d < ⊤` satisfies `d + 1 ≤ d`. -/
theorem withBotENat_not_add_one_le_self {d : WithBot ℕ∞} (hbot : d ≠ ⊥) (htop : d < ⊤) :
    ¬ d + 1 ≤ d := by
  induction d using WithBot.recBotCoe with
  | bot => exact absurd rfl hbot
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd htop (lt_irrefl _)
    | coe n =>
      intro h
      have h' : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast h
      have h'' : n + 1 ≤ n := by exact_mod_cast h'
      omega

theorem lem3_1_surjection_injective_proof {A B : Type*} [CommRing A] [CommRing B] [IsDomain A]
    (φ : A →+* B) (hφ : Function.Surjective φ)
    (hdim : ringKrullDim B = ringKrullDim A) (hfin : ringKrullDim A < ⊤) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hsucc := ringKrullDim_succ_le_of_surjective φ hφ (mem_nonZeroDivisors_of_ne_zero hx0) hx
  rw [hdim] at hsucc
  have hbot : ringKrullDim A ≠ ⊥ := fun h => by
    rw [ringKrullDim_eq_bot_iff_subsingleton] at h
    exact not_subsingleton A h
  exact withBotENat_not_add_one_le_self hbot hfin hsucc

end DenseOrbit
