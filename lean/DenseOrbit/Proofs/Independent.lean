-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.CompleteMetrizable

open Filter Topology

namespace DenseOrbit

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

private theorem infinite_disk (z : ℤ_[p]) {s : Set ℤ_[p]} (hs : s ∈ 𝓝 z) :
    s.Infinite := by
  apply Set.Infinite.of_image ((↑) : ℤ_[p] → ℚ_[p])
  exact infinite_of_mem_nhds (z : ℚ_[p]) (PadicInt.isOpenEmbedding_coe.isOpenMap.image_mem_nhds hs)

private theorem dense_unequal (f g : MvPolynomial ι ℤ_[p]) (hne : f ≠ g) :
    Dense {x : ι → ℤ_[p] | MvPolynomial.eval x f ≠ MvPolynomial.eval x g} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  have h := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi'] at h
  obtain ⟨I, t, ht, hsub⟩ := h
  by_contra hempty
  apply hne
  apply MvPolynomial.funext_set t (fun i => infinite_disk (x i) (ht i))
  intro y hy
  by_contra hneq
  exact hempty ⟨y, hsub (fun i _ => hy i (Set.mem_univ i)), hneq⟩

/-- Every residue box contains an algebraically independent tuple.
Each polynomial inequality holds on a dense open by polynomial
extensionality on infinite boxes. Apply Baire to all of them. -/
public theorem independent_in_box [Finite ι] (t : ι → ℤ) (p : ℕ) [Fact p.Prime] :
    ∃ φ : MvPolynomial ι ℤ →+* ℤ_[p], Function.Injective φ ∧
      PadicInt.toZMod.comp φ = (Int.castRingHom (ZMod p)).comp (MvPolynomial.eval t) := by
  classical
  let polys := MvPolynomial ι ℤ
  have : Countable polys := by
    have inj : Function.Injective (fun f : polys => AddMonoidAlgebra.coeff f) := by
      rintro ⟨f⟩ ⟨g⟩ h
      exact congrArg AddMonoidAlgebra.ofCoeff h
    exact inj.countable
  let pairs := {q : polys × polys // q.1 ≠ q.2}
  let changeRing := MvPolynomial.map (σ := ι) (Int.castRingHom ℤ_[p])
  let U (q : pairs) := {x : ι → ℤ_[p] |
    MvPolynomial.eval x (changeRing q.val.1) ≠ MvPolynomial.eval x (changeRing q.val.2)}
  have hU : Dense (⋂ q, U q) := by
    apply dense_iInter_of_isOpen
    · intro q
      exact isOpen_ne_fun (MvPolynomial.continuous_eval _) (MvPolynomial.continuous_eval _)
    · intro q
      apply dense_unequal
      exact (MvPolynomial.map_injective _ (Int.cast_injective (α := ℤ_[p]))).ne q.property
  let B := {x : ι → ℤ_[p] | ∀ i, ‖x i - (t i : ℤ_[p])‖ < 1}
  have op : IsOpen B := by
    unfold B
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt
      (((continuous_apply i).sub continuous_const).norm) continuous_const
  obtain ⟨x, hb, hx⟩ := hU.inter_open_nonempty B op ⟨fun i => (t i : ℤ_[p]), by simp [B]⟩
  refine ⟨(MvPolynomial.eval x).comp changeRing, ?_, ?_⟩
  · intro f g heq
    by_contra hne
    exact (Set.mem_iInter.mp hx ⟨(f, g), hne⟩) heq
  · apply MvPolynomial.ringHom_ext
    · intro n
      rw [show (MvPolynomial.C n : MvPolynomial ι ℤ) = n by simp]
      simp
    · intro i
      have hd : x i - (t i : ℤ_[p]) ∈ RingHom.ker PadicInt.toZMod := by
        rw [PadicInt.ker_toZMod]
        exact (PadicInt.not_isUnit_iff).mpr (hb i)
      rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_intCast] at hd
      simpa [changeRing] using hd

end DenseOrbit
