-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Data.Nat.Choose.Sum

/-! Exponential separation for iterated degree and for periodic cycles. -/

open Filter Topology

namespace DenseOrbit

/-- Any positive multiple of the larger exponential eventually dominates
a fixed polynomial factor times the smaller exponential. -/
public theorem growth_gap {B D c : ℝ} (hB : 0 ≤ B) (hlt : B < D)
    (hc : 0 < c) (C : ℝ) (k : ℕ) :
    ∀ᶠ s : ℕ in atTop, C * (s : ℝ) ^ k * B ^ s < c * D ^ s := by
  have hD := hB.trans_lt hlt
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one k
    (div_nonneg hB hD.le) ((div_lt_one hD).mpr hlt)).const_mul C
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds hc)] with s hs
  change C * ((s : ℝ) ^ k * (B / D) ^ s) < c at hs
  rwa [div_pow, ← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, div_lt_iff₀ (pow_pos hD s)] at hs

/-- The full return degree cannot be bounded by a cut of smaller
exponential rate, even just on large multiples of a return time. -/
public theorem no_full_degree_cut {B D c : ℝ} (hB : 0 ≤ B) (hlt : B < D)
    (hc : 0 < c) (C : ℝ) {m : ℕ} (hm : 0 < m)
    (bounds : ∀ᶠ s : ℕ in atTop, c * D ^ (m*s) ≤ C * B ^ (m*s)) :
    False := by
  have big : Tendsto (fun s : ℕ => m*s) atTop atTop :=
    tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_left s hm) tendsto_id
  obtain ⟨s, hs, hgap⟩ := (bounds.and (big.eventually (growth_gap hB hlt hc C 0))).exists
  exact (not_lt_of_ge hs) (by simpa only [pow_zero, mul_one] using hgap)

/-- If the count of repelling fixed points is asymptotic to the full degree,
a loss of at most the period times a smaller exponential cannot exhaust it. -/
public theorem repelling_surplus {B D : ℝ} (hB : 0 ≤ B) (hlt : B < D) (C : ℝ)
    (count : ℕ → ℝ) (hcount : Tendsto (fun s => count s / D ^ s) atTop (𝓝 1)) :
    ∀ᶠ s : ℕ in atTop, C * s * B ^ s < count s := by
  have half : (0 : ℝ) < 1 / 2 := one_half_pos
  filter_upwards [growth_gap hB hlt half C 1,
      hcount.eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 from one_half_lt_one))]
    with s hgap hlarge
  rw [pow_one] at hgap
  exact hgap.trans ((lt_div_iff₀ (pow_pos (hB.trans_lt hlt) s)).mp hlarge)

open scoped ENNReal

/-- Turning an upper bound on the limsup of roots into a bound on all
sufficiently high degrees. Negative terms require no extra assumption. -/
public theorem eventually_lt_pow_of_growthRate_lt {a : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (h : growthRate a < ENNReal.ofReal B) : ∀ᶠ s : ℕ in atTop, a s < B ^ s := by
  unfold growthRate at h
  filter_upwards [eventually_lt_of_limsup_lt h, eventually_gt_atTop 0] with s hs hpos
  apply (ENNReal.ofReal_lt_ofReal_iff (pow_pos hB s)).mp
  rw [ENNReal.ofReal_pow hB.le, ← ENNReal.rpow_inv_natCast_pow hpos.ne' (ENNReal.ofReal (a s))]
  exact (ENNReal.pow_lt_pow_left_iff hpos.ne').mpr hs

/-- A constant factor in an exponential upper bound does not affect the
growth-rate estimate. This also covers the zero base. -/
public theorem growthRate_le_of_bound {a : ℕ → ℝ} {B C : ℝ} (hB : 0 ≤ B)
    (bound : ∀ᶠ s : ℕ in atTop, a s ≤ C * B ^ s) : growthRate a ≤ ENNReal.ofReal B := by
  unfold growthRate
  apply (limsup_le_iff' (by isBoundedDefault) (by isBoundedDefault)).mpr
  intro y hy
  obtain ⟨z, hz, hzy⟩ := exists_between hy
  have hz' : z ≠ ∞ := hzy.ne_top
  have hzB : B < z.toReal := by
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hB).mp
    rwa [ENNReal.ofReal_toReal hz']
  filter_upwards [bound, growth_gap hB hzB zero_lt_one C 0, eventually_gt_atTop 0]
    with s hs hgap hpos
  simp only [pow_zero, mul_one, one_mul] at hgap
  apply le_trans _ hzy.le
  have hp := ENNReal.ofReal_le_ofReal (hs.trans hgap.le)
  rw [ENNReal.ofReal_pow (hB.trans hzB.le), ENNReal.ofReal_toReal hz'] at hp
  exact (ENNReal.rpow_le_rpow hp (inv_nonneg.mpr (Nat.cast_nonneg s))).trans_eq
    (ENNReal.pow_rpow_inv_natCast hpos.ne' z)

open Asymptotics

public theorem lem3_1_growth_contradiction_proof {B D d : ℝ} {m : ℕ} (hB : 0 ≤ B) (hBD : B < D) (hm : 1 ≤ m)
    (hd : 0 < d) (a : ℕ → ℝ) (hlow : ∀ s : ℕ, 1 ≤ s → D ^ (m * s) * d ≤ a s) :
    ¬ a =O[atTop] (fun s : ℕ => B ^ (m * s)) := by
  intro h
  obtain ⟨C, hC⟩ := h.bound
  apply no_full_degree_cut hB hBD hd C hm
  filter_upwards [hC, eventually_ge_atTop 1] with s hs hs1
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hB _)] at hs
  rw [mul_comm d]
  exact (hlow s hs1).trans ((le_abs_self _).trans hs)

public theorem lem4_1_count_proof {N b : ℕ → ℝ} {B D : ℝ} (hB : 0 < B) (hBD : B < D)
    (hN : (fun s : ℕ => N s - D ^ s) =o[atTop] (fun s : ℕ => D ^ s))
    (hb : b =O[atTop] (fun s : ℕ => (s : ℝ) * B ^ s)) :
    ∀ᶠ s in atTop, b s < N s := by
  have hD := hB.trans hBD
  have tend : Tendsto (fun s => N s / D ^ s) atTop (𝓝 1) := by
    have lim := hN.tendsto_div_nhds_zero.add_const 1
    rw [zero_add] at lim
    refine lim.congr' (Eventually.of_forall fun s => ?_)
    simp only [sub_div, div_self (pow_ne_zero s hD.ne'), sub_add_cancel]
  obtain ⟨C, hC⟩ := hb.bound
  filter_upwards [hC, repelling_surplus hB.le hBD C N tend] with s hs hgap
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB.le _))] at hs
  rw [mul_assoc] at hgap
  exact (le_abs_self _).trans_lt (hs.trans_lt hgap)

public theorem sec2_bigO_of_growthRate_lt_proof {a : ℕ → ℝ} {B : ℝ} (ha : ∀ s : ℕ, 0 ≤ a s) (hB : 0 < B)
    (hlt : growthRate a < ENNReal.ofReal B) :
    a =O[atTop] (fun s : ℕ => B ^ s) := by
  apply IsBigO.of_bound'
  filter_upwards [eventually_lt_pow_of_growthRate_lt hB hlt] with s hs
  simpa only [Real.norm_eq_abs, abs_of_nonneg (ha s), abs_of_nonneg (pow_nonneg hB.le s)]
    using hs.le

public theorem sec2_dynamical_degree_bound_proof {a : ℕ → ℝ} {K c D : ℝ} {n j : ℕ}
    (hK : 0 < K) (hc : 1 < c) (hD : 0 < D) (hjn : j < n)
    (ha : ∀ s : ℕ, a s ≤ K * ((c ^ s)⁻¹) ^ (n - j) * D ^ s) :
    growthRate a ≤ ENNReal.ofReal ((c ^ (n - j))⁻¹ * D) ∧ (c ^ (n - j))⁻¹ * D < D := by
  have hpow := one_lt_pow₀ hc (Nat.sub_ne_zero_of_lt hjn)
  have hpos := zero_lt_one.trans hpow
  constructor
  · apply growthRate_le_of_bound (C := |K|) (mul_nonneg (inv_pos.mpr hpos).le hD.le)
    exact Eventually.of_forall fun s => by
      rw [abs_of_pos hK, mul_pow, inv_pow, ← pow_mul, Nat.mul_comm, pow_mul, ← inv_pow, ← mul_assoc]
      exact ha s
  · exact mul_lt_of_lt_one_left hD (inv_lt_one_of_one_lt₀ hpow)

public theorem lem2_1_expansion_proof {R : Type*} [CommSemiring R] (x y : R) {n : ℕ} (hn : 1 ≤ n) :
    x * (x + y) ^ (n - 1) =
      ∑ j ∈ Finset.range n, ((n - 1).choose j : R) * (x ^ (n - j) * y ^ j) := by
  rw [add_comm x y, add_pow, Nat.sub_add_cancel hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Finset.mem_range.mp hj
  rw [show n - j = n - 1 - j + 1 by omega, pow_succ]
  ac_rfl

public theorem lem2_1_segre_sum_proof {n : ℕ} {B : ℝ} (h : ℝ) (a : ℕ → ℕ → ℝ)
    (ha : ∀ j < n, (fun s : ℕ => a j s) =O[atTop] (fun s : ℕ => B ^ s)) :
    (fun s : ℕ => h * ∑ j ∈ Finset.range n, ((n - 1).choose j : ℝ) * a j s)
      =O[atTop] (fun s : ℕ => B ^ s) := by
  have hsum := IsBigO.sum (s := Finset.range n)
    (A := fun j s => ((n - 1).choose j : ℝ) * a j s)
    (fun j hj => (ha j (Finset.mem_range.mp hj)).const_mul_left ((n - 1).choose j : ℝ))
  simpa only [Finset.sum_apply] using hsum.const_mul_left h

end DenseOrbit
