-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import Mathlib.Data.Set.Finite.Lattice

namespace DenseOrbit

/-- An infinite set of observation times contains infinitely many terms
of one progression of any given positive modulus. -/
public theorem lem3_1_residue_class_proof {S : Set ℕ} (hS : S.Infinite) {m : ℕ} (hm : 1 ≤ m) :
    ∃ j < m, {s ∈ S | s % m = j}.Infinite := by
  by_contra h
  have fin (j : Fin m) : {s ∈ S | s % m = j.val}.Finite := by
    by_contra hn
    exact h ⟨j, j.isLt, hn⟩
  apply hS
  apply (Set.finite_iUnion fin).subset
  intro s hs
  exact Set.mem_iUnion.mpr ⟨⟨s % m, Nat.mod_lt s hm⟩, hs, rfl⟩

end DenseOrbit
