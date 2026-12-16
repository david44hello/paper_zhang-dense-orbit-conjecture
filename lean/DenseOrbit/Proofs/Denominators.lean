-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.LinearCombination

/-! Clear denominators in a primitive equation, a separability identity
and the expressions for a finite set of elements in a power basis. -/

open Polynomial
open scoped nonZeroDivisors

namespace DenseOrbit

variable (A : Type*) [CommRing A] [IsDomain A]
variable {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]

public theorem clear_polynomial (f : F[X]) :
    ∃ (P : A[X]) (d : A), d ≠ 0 ∧ P.map (algebraMap A F) = C (algebraMap A F d) * f := by
  obtain ⟨d, hd, he⟩ := IsLocalization.integerNormalization_spec A⁰ f
  refine ⟨IsLocalization.integerNormalization A⁰ f, d, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
  rw [← smul_eq_C_mul, IsScalarTower.algebraMap_smul F]
  exact he

variable {A}

/-- Clear a Bézout identity over the fraction field, producing a nonzero
constant in the original coefficient ring. -/
public theorem clear_bezout (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    (P Q : A[X]) (h : IsCoprime (P.map (algebraMap A F)) (Q.map (algebraMap A F))) :
    ∃ (a b : A[X]) (d : A), d ≠ 0 ∧ a * P + b * Q = C d := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨U, s, hs, hU⟩ := clear_polynomial A u
  obtain ⟨V, t, ht, hV⟩ := clear_polynomial A v
  refine ⟨C t * U, C s * V, s*t, mul_ne_zero hs ht, ?_⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective A F)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, map_C, map_C, hU, hV, map_C, map_mul, map_mul]
  linear_combination C (algebraMap A F s) * C (algebraMap A F t) * huv

/-- One nonzero base element controls both specialization of the primitive
equation and simplicity of all its roots. Extra factors can be included. -/
public theorem primitive_equation (A : Type*) [CommRing A] [IsDomain A]
    {F : Type*} [Field F] [Algebra A F] [IsFractionRing A F]
    (f : F[X]) (hdeg : 0 < f.natDegree) (hsep : f.Separable) (e : A) (he : e ≠ 0) :
    ∃ (P a b : A[X]) (d s : A), 0 < P.natDegree ∧ d ≠ 0 ∧
      a * P + b * derivative P = C d ∧ e ∣ d ∧ s ≠ 0 ∧
      P.map (algebraMap A F) = C (algebraMap A F s) * f := by
  obtain ⟨P, s, hs, hP⟩ := clear_polynomial A f
  have hs' : algebraMap A F s ≠ 0 := mt IsFractionRing.to_map_eq_zero_iff.mp hs
  have hsep' : (P.map (algebraMap A F)).Separable := by
    rw [hP, mul_comm]
    exact hsep.mul_unit ((isUnit_iff_ne_zero.mpr hs').map C)
  obtain ⟨a, b, d, hd, hbez⟩ := clear_bezout F P (derivative P) (by
    rw [← derivative_map]
    exact hsep')
  refine ⟨P, C e * a, C e * b, e*d, s, ?_, mul_ne_zero he hd, ?_, dvd_mul_right _ _, hs, hP⟩
  · apply lt_of_lt_of_le _ (natDegree_map_le (f := algebraMap A F))
    rwa [hP, natDegree_C_mul hs']
  · rw [mul_assoc, mul_assoc, ← mul_add, hbez, map_mul]

public theorem common_denominator (A : Type*) [CommRing A] [IsDomain A]
    {F E : Type*} [Field F] [Field E] [Algebra A F] [IsFractionRing A F]
    [Algebra F E] (basis : PowerBasis F E) (S : Finset E) :
    ∃ e : A, e ≠ 0 ∧ ∀ r ∈ S, ∃ (d : A) (Q : A[X]) (g : F[X]),
      d ∣ e ∧ Q.map (algebraMap A F) = C (algebraMap A F d) * g ∧
        r = aeval basis.gen g := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert x S _ ih =>
    obtain ⟨e, he, he'⟩ := ih
    obtain ⟨g, hg⟩ := basis.exists_eq_aeval' x
    obtain ⟨Q, d, hd, hQ⟩ := clear_polynomial A g
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨d, Q, g, dvd_mul_right _ _, hQ, hg⟩
    · obtain ⟨c, R, f, hc, hR, hf⟩ := he' r hr
      exact ⟨c, R, f, hc.trans (dvd_mul_left _ _), hR, hf⟩

end DenseOrbit
