-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Order.LiminfLimsup

/-!
# Definitions

The one definition used by the statements: the exponential growth rate of a sequence of real numbers,
`limsup_{s → ∞} a(s)^{1/s}`, taken in `ℝ≥0∞` so that it is defined for every sequence (no junk value
from an unbounded `limsup` in `ℝ`). For the intersection numbers `a_j(s)` of §2 this is the dynamical
degree `λ_j(f)`.
-/

@[expose] public section

namespace DenseOrbit

open scoped ENNReal

/-- The growth rate `limsup_{s → ∞} a(s)^{1/s}` of a real sequence, computed in `ℝ≥0∞`
(negative terms count as `0`). With `a = a_j` the mixed intersection numbers of §2 of the paper,
this is the dynamical degree `λ_j(f)`. -/
noncomputable def growthRate (a : ℕ → ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun s : ℕ => ENNReal.ofReal (a s) ^ ((s : ℝ)⁻¹)) Filter.atTop

end DenseOrbit
