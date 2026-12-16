-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import DenseOrbit.Proofs.Parameters
public import DenseOrbit.Proofs.Schur

namespace DenseOrbit

/-- The integral embedding lemma. The finite set of generators of the
specified ring contributes only finitely many denominators. -/
public theorem lem4_2_proof {E : Type*} [Field E] [CharZero E] (hE : (⊤ : IntermediateField ℚ E).FG)
    (R : Subalgebra ℤ E) (hR : R.FG) (N : ℕ) :
    ∃ p : ℕ, N < p ∧ ∃ _ : Fact p.Prime, ∃ φ : E →+* ℚ_[p], ∀ r ∈ R, ‖φ r‖ ≤ 1 := by
  have : Algebra.EssFiniteType ℚ E := IntermediateField.fg_top_iff.mp hE
  exact embed_of_schur lem4_2_schur_proof R hR N

end DenseOrbit
