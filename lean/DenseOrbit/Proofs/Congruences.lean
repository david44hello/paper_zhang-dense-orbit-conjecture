-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

namespace DenseOrbit

public theorem sec7_crt_class_proof {ι : Type*} [Fintype ι] {n : ℕ} (p : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (a : ι → Fin n → ℤ) :
    ∃ (a₀ : Fin n → ℤ) (M : ℕ), 1 ≤ M ∧
      ∀ t : Fin n → ℤ, (∀ k, (M : ℤ) ∣ t k - a₀ k) → ∀ i k, (p i : ℤ) ∣ t k - a i k := by
  classical
  have hn : ∀ i ∈ (Finset.univ : Finset ι), p i ≠ 0 := fun i _ => (hp i).ne_zero
  have hc : Set.Pairwise (↑(Finset.univ : Finset ι) : Set ι)
      (fun i j => Nat.Coprime (p i) (p j)) :=
    fun i _ j _ hij => (Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)
  let rep (k : Fin n) (i : ι) := (a i k % (p i : ℤ)).toNat
  let crt (k : Fin n) := Nat.chineseRemainderOfFinset (rep k) p Finset.univ hn hc
  refine ⟨fun k => (crt k).val, ∏ i, p i,
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr hn), ?_⟩
  intro t ht i k
  have hdiv : (p i : ℤ) ∣ ((∏ j, p j : ℕ) : ℤ) := by
    exact_mod_cast Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  have hrep : ((rep k i : ℕ) : ℤ) = a i k % (p i : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (hp i).ne_zero))
  have congr := Int.natCast_modEq_iff.mpr ((crt k).property i (Finset.mem_univ i))
  rw [hrep] at congr
  apply Int.modEq_iff_dvd.mp
  exact ((congr.trans (Int.emod_emod _ _ : a i k % (p i : ℤ) ≡ a i k [ZMOD p i])).symm).trans
    (Int.ModEq.of_dvd hdiv (Int.modEq_iff_dvd.mpr (ht k)))

public theorem sec7_image_transitive_proof {Γ Y X : Type*} [Group Γ] [MulAction Γ Y] [MulAction Γ X]
    [MulAction.IsPretransitive Γ Y] (q : Y → X) (hq : ∀ (γ : Γ) (y : Y), q (γ • y) = γ • q y)
    (hsurj : Function.Surjective q) :
    MulAction.IsPretransitive Γ X := by
  constructor
  intro x₁ x₂
  obtain ⟨y₁, rfl⟩ := hsurj x₁
  obtain ⟨y₂, rfl⟩ := hsurj x₂
  obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq Γ y₁ y₂
  exact ⟨γ, by rw [← hq, hγ]⟩

public theorem sec7_stabilizer_transitive_proof {Γ Y X : Type*} [Group Γ] [MulAction Γ Y] [MulAction Γ X]
    [MulAction.IsPretransitive Γ Y] (q : Y → X) (hq : ∀ (γ : Γ) (y : Y), q (γ • y) = γ • q y)
    (y₁ y₂ : Y) (h12 : q y₁ = q y₂) :
    ∃ γ ∈ MulAction.stabilizer Γ (q y₁), γ • y₁ = y₂ := by
  obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq Γ y₁ y₂
  refine ⟨γ, ?_, hγ⟩
  rw [MulAction.mem_stabilizer_iff, ← hq, hγ, h12]

public theorem lem3_1_transitive_fiber_no_fixed_point_proof {Γ S : Type*} [Group Γ] [MulAction Γ S]
    [MulAction.IsPretransitive Γ S] [Nontrivial S] (s : S) :
    ∃ γ : Γ, γ • s ≠ s := by
  obtain ⟨t, ht⟩ := exists_ne s
  obtain ⟨γ, hγ⟩ := MulAction.exists_smul_eq Γ s t
  exact ⟨γ, hγ ▸ ht⟩

end DenseOrbit
