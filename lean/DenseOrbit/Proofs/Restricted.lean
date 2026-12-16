-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import DenseOrbit.Defs
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Ring

/-! A restricted power series on the closed unit disk cannot vanish at
infinitely many points unless all its coefficients vanish. Divide out a
linear factor at a zero and induct on the length of the initial segment
outside which the coefficients have a given small norm bound. -/

namespace DenseOrbit

open Filter Topology

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {c : ℕ → K} {x : K}

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem disk_bound {x : K} (hx : ‖x‖ ≤ 1) (a : K) (n : ℕ) :
    ‖a * x ^ n‖ ≤ ‖a‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

private theorem disk_summable (hc : Tendsto c atTop (𝓝 0)) (hx : ‖x‖ ≤ 1) :
    Summable (fun n => c n * x ^ n) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (fun n => disk_bound hx _ n)
    (tendsto_zero_iff_norm_tendsto_zero.mp hc)

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem shifted (hc : Tendsto c atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun i => c (k + i)) atTop (𝓝 0) :=
  hc.comp (tendsto_atTop_mono (fun i => Nat.le_add_left i k) tendsto_id)

private noncomputable def tailAt (c : ℕ → K) (x : K) (k : ℕ) : K :=
  ∑' i : ℕ, c (k+i) * x ^ i

private theorem tail_bound (hc : Tendsto c atTop (𝓝 0)) (hx : ‖x‖ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) {k : ℕ} (h : ∀ n ≥ k, ‖c n‖ ≤ B) :
    ‖tailAt c x k‖ ≤ B := by
  have lim := (disk_summable (shifted hc k) hx).hasSum
  apply le_of_tendsto lim.norm
  exact Eventually.of_forall fun s =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB (fun i _ =>
      (disk_bound hx _ i).trans (h _ (Nat.le_add_right k i)))

private theorem tail_limit (hc : Tendsto c atTop (𝓝 0)) (hx : ‖x‖ ≤ 1) :
    Tendsto (tailAt c x) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_zero_iff_norm_tendsto_zero.mp hc).eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [dist_zero_right]
  exact (tail_bound hc hx (half_pos hε).le
    (fun n hn => (hN n (hk.trans hn)).le)).trans_lt (half_lt_self hε)

private theorem tail_step (hc : Tendsto c atTop (𝓝 0)) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    tailAt c x k = c k + x * tailAt c x (k+1) := by
  unfold tailAt
  rw [(disk_summable (shifted hc k) hx).tsum_eq_zero_add, Nat.add_zero, pow_zero, mul_one,
    ← (disk_summable (shifted hc (k+1)) hx).tsum_mul_left]
  congr 1
  apply tsum_congr
  intro i
  rw [show k + (i+1) = k+1+i by omega, pow_succ]
  ring

private theorem series_decomposition (hc : Tendsto c atTop (𝓝 0)) (hx : ‖x‖ ≤ 1)
    {y : K} (hy : ‖y‖ ≤ 1) :
    (∑' n : ℕ, c n * y ^ n) =
      tailAt c x 0 + (y - x) * ∑' n : ℕ, tailAt c x (n+1) * y ^ n := by
  have ht := tail_limit hc hx
  have hsum := disk_summable ht hy
  have hshift : Tendsto (fun n => tailAt c x (n+1)) atTop (𝓝 0) :=
    ht.comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  have hs := disk_summable hshift hy
  calc
    _ = ∑' n : ℕ, (tailAt c x n * y ^ n - x * (tailAt c x (n+1) * y ^ n)) := by
      apply tsum_congr
      intro n
      rw [tail_step hc hx n]
      ring
    _ = _ := by
      rw [hsum.tsum_sub (hs.mul_left x), hs.tsum_mul_left x, hsum.tsum_eq_zero_add,
        pow_zero, mul_one]
      have he : (∑' n : ℕ, tailAt c x (n+1) * y ^ (n+1)) =
          y * ∑' n : ℕ, tailAt c x (n+1) * y ^ n := by
        rw [← hs.tsum_mul_left y]
        apply tsum_congr
        intro n
        rw [pow_succ]
        ring
      rw [he]
      ring

/-- Removing a root decreases by one the number of possibly large
coefficients, and preserves infinitely many other roots. -/
private theorem bound_all {B : ℝ} (hB : 0 ≤ B) (k : ℕ)
    (hc : Tendsto c atTop (𝓝 0))
    (hz : {x : K | ‖x‖ ≤ 1 ∧ (∑' n : ℕ, c n * x ^ n) = 0}.Infinite)
    (hbound : ∀ n ≥ k, ‖c n‖ ≤ B) : ∀ n, ‖c n‖ ≤ B := by
  induction k generalizing c with
  | zero => exact fun n => hbound n (Nat.zero_le n)
  | succ k ih =>
    obtain ⟨x, hx, hx0⟩ := hz.nonempty
    have hzero : tailAt c x 0 = 0 := by simpa [tailAt] using hx0
    let d (n : ℕ) := tailAt c x (n+1)
    have hd : Tendsto d atTop (𝓝 0) :=
      (tail_limit hc hx).comp (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
    have hdzeros : {y : K | ‖y‖ ≤ 1 ∧ (∑' n : ℕ, d n * y ^ n) = 0}.Infinite := by
      apply (hz.sdiff (Set.finite_singleton x)).mono
      rintro y ⟨⟨hy, hy0⟩, hne⟩
      rw [series_decomposition hc hx hy, hzero, zero_add] at hy0
      exact ⟨hy, (mul_eq_zero.mp hy0).resolve_left (sub_ne_zero.mpr hne)⟩
    have hdsmall : ∀ n, ‖d n‖ ≤ B :=
      ih hd hdzeros (fun n hn => tail_bound hc hx hB (fun i hi =>
        hbound i ((Nat.succ_le_succ hn).trans hi)))
    have ht (n : ℕ) : ‖tailAt c x n‖ ≤ B := by
      cases n with
      | zero => rwa [hzero, norm_zero]
      | succ n => exact hdsmall n
    intro n
    have hcn : c n = tailAt c x n + -(x * d n) := by
      rw [tail_step hc hx n]
      exact (add_neg_cancel_right _ _).symm
    rw [hcn]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    refine max_le (ht n) ?_
    rw [norm_neg, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hdsmall n)

end

public theorem lem5_1_restricted_series_proof {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (c : ℕ → K) (hc : Filter.Tendsto c Filter.atTop (nhds 0))
    (hz : {x : K | ‖x‖ ≤ 1 ∧ (∑' n : ℕ, c n * x ^ n) = 0}.Infinite) :
    ∀ n : ℕ, c n = 0 := by
  intro n
  by_contra hne
  have hp := norm_pos_iff.mpr hne
  obtain ⟨k, hk⟩ := eventually_atTop.1
    ((tendsto_zero_iff_norm_tendsto_zero.mp hc).eventually (gt_mem_nhds (half_pos hp)))
  exact (not_le_of_gt (half_lt_self hp))
    (bound_all (half_pos hp).le k hc hz (fun i hi => (hk i hi).le) n)

public theorem lem5_1_interpolated_zeros_proof {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (c : ℕ → K) (hc : Filter.Tendsto c Filter.atTop (nhds 0))
    (hz : {j : ℕ | (∑' n : ℕ, c n * (j : K) ^ n) = 0}.Infinite) :
    ∀ j : ℕ, (∑' n : ℕ, c n * (j : K) ^ n) = 0 := by
  have hzero : ∀ n, c n = 0 := by
    apply lem5_1_restricted_series_proof c hc
    apply (hz.image (Nat.cast_injective (R := K)).injOn).mono
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨IsUltrametricDist.norm_natCast_le_one K j, hj⟩
  intro j
  simp [hzero]

end DenseOrbit
