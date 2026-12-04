import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTruncatedBackwardKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# The temporal cutoff as an approximate identity

The negative derivative of the backward time cutoff is a nonnegative unit-mass weight.
-/

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace QSH

/-- The temporal weight associated with the backward cutoff. -/
def backwardKernelTimeWeight (τ ε s : ℝ) : ℝ :=
  -deriv (backwardKernelTimeCutoff τ ε) s

/-- The temporal weight is nonnegative. -/
theorem backwardKernelTimeWeight_nonneg (τ ε s : ℝ) (hε : 0 < ε) :
    0 ≤ backwardKernelTimeWeight τ ε s := by
  have h : Antitone (backwardKernelTimeCutoff τ ε) := by
    intro a b hab
    unfold backwardKernelTimeCutoff
    have harg : (a - (τ - ε)) / (ε / 2) ≤ (b - (τ - ε)) / (ε / 2) := by
      apply div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [Real.smoothTransition.monotone harg]
  exact neg_nonneg.mpr h.deriv_nonpos

/-- The temporal weight is zero outside the closed transition interval. -/
theorem backwardKernelTimeWeight_eq_zero (τ ε s : ℝ) (hε : 0 < ε)
    (hs : s ∉ Icc (τ - ε) (τ - ε / 2)) : backwardKernelTimeWeight τ ε s = 0 := by
  have hd : deriv (backwardKernelTimeCutoff τ ε) s = 0 := by
    rcases not_and_or.mp hs with hl | hr
    · have hl : s < τ - ε := lt_of_not_ge hl
      have he : backwardKernelTimeCutoff τ ε =ᶠ[𝓝 s] (fun _ => (1 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hl] with t ht
        exact backwardKernelTimeCutoff_eq_one τ ε t hε ht.le
      simpa using he.deriv_eq
    · have hr : τ - ε / 2 < s := lt_of_not_ge hr
      have he : backwardKernelTimeCutoff τ ε =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
        filter_upwards [Ioi_mem_nhds hr] with t ht
        exact backwardKernelTimeCutoff_eq_zero τ ε t hε ht.le
      simpa using he.deriv_eq
  simp [backwardKernelTimeWeight, hd]

/-- The temporal weight is continuous. -/
theorem continuous_backwardKernelTimeWeight (τ ε : ℝ) :
    Continuous (backwardKernelTimeWeight τ ε) := by
  exact ((contDiff_backwardKernelTimeCutoff τ ε).continuous_deriv (by simp)).neg

/-- The temporal weight is integrable. -/
theorem integrable_backwardKernelTimeWeight (τ ε : ℝ) (hε : 0 < ε) :
    Integrable (backwardKernelTimeWeight τ ε) := by
  apply (continuous_backwardKernelTimeWeight τ ε).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro s hs
  by_contra h
  exact hs (backwardKernelTimeWeight_eq_zero τ ε s hε h)

/-- The temporal weight has unit mass on its transition interval. -/
theorem integral_backwardKernelTimeWeight (τ ε : ℝ) (hε : 0 < ε) :
    ∫ s in (τ - ε)..(τ - ε / 2), backwardKernelTimeWeight τ ε s = 1 := by
  have hab : τ - ε ≤ τ - ε / 2 := by linarith
  have h := intervalIntegral.integral_deriv_of_contDiffOn_Icc
    (contDiff_backwardKernelTimeCutoff τ ε |>.of_le (by simp) |>.contDiffOn) hab
  rw [backwardKernelTimeCutoff_eq_one τ ε _ hε le_rfl,
    backwardKernelTimeCutoff_eq_zero τ ε _ hε le_rfl] at h
  simp only [backwardKernelTimeWeight, intervalIntegral.integral_neg, h, zero_sub,
    neg_neg]

/-- The temporal weight has unit mass on the real line. -/
theorem integral_backwardKernelTimeWeight_univ (τ ε : ℝ) (hε : 0 < ε) :
    ∫ s, backwardKernelTimeWeight τ ε s = 1 := by
  have hs : Function.support (backwardKernelTimeWeight τ ε) ⊆
      Icc (τ - ε) (τ - ε / 2) := by
    intro s h
    by_contra hn
    exact h (backwardKernelTimeWeight_eq_zero τ ε s hε hn)
  have hi : (Icc (τ - ε) (τ - ε / 2)).indicator (backwardKernelTimeWeight τ ε) =
      backwardKernelTimeWeight τ ε := Set.indicator_eq_self.mpr hs
  have hab : τ - ε ≤ τ - ε / 2 := by linarith
  calc
    ∫ s, backwardKernelTimeWeight τ ε s =
        ∫ s in Icc (τ - ε) (τ - ε / 2), backwardKernelTimeWeight τ ε s := by
          rw [← integral_indicator measurableSet_Icc, hi]
    _ = ∫ s in (τ - ε)..(τ - ε / 2), backwardKernelTimeWeight τ ε s := by
          rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
    _ = 1 := integral_backwardKernelTimeWeight τ ε hε

/-- A modulus bound controls the error of the weighted time average. -/
theorem abs_integral_backwardKernelTimeWeight_sub_le (τ ε δ : ℝ) (F : ℝ → ℝ)
    (hε : 0 < ε) (hF : ContinuousOn F (Icc (τ - ε) (τ - ε / 2)))
    (hδ : ∀ s ∈ Icc (τ - ε) (τ - ε / 2), |F s - F τ| ≤ δ) :
    |(∫ s in (τ - ε)..(τ - ε / 2), backwardKernelTimeWeight τ ε s * F s) - F τ| ≤ δ := by
  have hab : τ - ε ≤ τ - ε / 2 := by linarith
  have hw : IntervalIntegrable (backwardKernelTimeWeight τ ε) volume (τ - ε) (τ - ε / 2) :=
    (integrable_backwardKernelTimeWeight τ ε hε).intervalIntegrable
  have hF' : ContinuousOn F (uIcc (τ - ε) (τ - ε / 2)) := by
    simpa [uIcc_of_le hab] using hF
  have hprod : IntervalIntegrable (fun s => backwardKernelTimeWeight τ ε s * F s)
      volume (τ - ε) (τ - ε / 2) :=
    ((continuous_backwardKernelTimeWeight τ ε).continuousOn.mul hF').intervalIntegrable
  have hconst : IntervalIntegrable (fun s => backwardKernelTimeWeight τ ε s * F τ)
      volume (τ - ε) (τ - ε / 2) := hw.mul_const _
  have heq : (∫ s in (τ - ε)..(τ - ε / 2), backwardKernelTimeWeight τ ε s * F s) - F τ =
      ∫ s in (τ - ε)..(τ - ε / 2),
        (backwardKernelTimeWeight τ ε s * F s - backwardKernelTimeWeight τ ε s * F τ) := by
    rw [intervalIntegral.integral_sub hprod hconst, intervalIntegral.integral_mul_const,
      integral_backwardKernelTimeWeight τ ε hε, one_mul]
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖∫ s in (τ - ε)..(τ - ε / 2),
      (backwardKernelTimeWeight τ ε s * F s - backwardKernelTimeWeight τ ε s * F τ)‖ ≤
        ∫ s in (τ - ε)..(τ - ε / 2), backwardKernelTimeWeight τ ε s * δ := by
      apply intervalIntegral.norm_integral_le_of_norm_le hab _ (hw.mul_const δ)
      filter_upwards with s hs
      have hs' : s ∈ Icc (τ - ε) (τ - ε / 2) := ⟨hs.1.le, hs.2⟩
      rw [← mul_sub, norm_mul, Real.norm_eq_abs,
        abs_of_nonneg (backwardKernelTimeWeight_nonneg τ ε s hε), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hδ s hs') (backwardKernelTimeWeight_nonneg τ ε s hε)
    _ = δ := by rw [intervalIntegral.integral_mul_const, integral_backwardKernelTimeWeight τ ε hε, one_mul]

/-- The weighted time average converges to the left-hand boundary value at the pole. -/
theorem tendsto_integral_backwardKernelTimeWeight (τ : ℝ) (F : ℝ → ℝ)
    (hF : ContinuousOn F (Iio τ)) (hτ : ContinuousWithinAt F (Iio τ) τ) :
    Tendsto (fun ε : ℝ => ∫ s in (τ - ε)..(τ - ε / 2),
      backwardKernelTimeWeight τ ε s * F s) (𝓝[>] 0) (𝓝 (F τ)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨δ, hδ, hmod⟩ := Metric.continuousWithinAt_iff.mp hτ (η / 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  have heps := hε.1
  have hinc : Icc (τ - ε) (τ - ε / 2) ⊆ Iio τ := by
    intro s hs
    simp only [mem_Icc, mem_Iio] at *
    linarith
  have hbound : ∀ s ∈ Icc (τ - ε) (τ - ε / 2), |F s - F τ| ≤ η / 2 := by
    intro s hs
    apply le_of_lt
    apply hmod (hinc hs)
    rw [Real.dist_eq, abs_of_nonpos]
    · linarith [hs.1, hε.2]
    · have := hinc hs
      simp only [mem_Iio] at this
      linarith
  have h := abs_integral_backwardKernelTimeWeight_sub_le τ ε (η / 2) F heps
    (hF.mono hinc) hbound
  rw [Real.dist_eq]
  linarith

end QSH
