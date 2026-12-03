import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaLocal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The heat-Hessian window at intermediate times

A bound for Gaussian averages gives logarithmic control of the time-truncated heat Hessian.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace QSH

variable {d : ℕ}

/-- A Gaussian absolute average bound at a fixed center controls its intermediate Hessian window. -/
theorem HasGaussianMoments.abs_heatHessianWindow_le_log_at {f : Vec d → ℝ}
    (hf : HasGaussianMoments f) (hfm : Measurable f) {a b B : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (_hB : 0 ≤ B) (x : Vec d)
    (havg : ∀ t ∈ Icc a b, (∫ y, euclideanHeatKernel (2 * t) (x - y) * |f y|) ≤ B)
    (i j : Fin d) :
    IntegrableOn (fun t => heatHessianConv t i j f x) (Icc a b) volume ∧
    |heatHessianWindow a b i j f x| ≤
      ((2 : ℝ) ^ ((d : ℝ) / 2) * 2) * B * (Real.log b - Real.log a) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb0 : 0 < b := ha0.trans_le hab
  refine ⟨hf.integrableOn_heatHessianConv ha0 i j hfm x, ?_⟩
  have hconv (t : ℝ) (ht : t ∈ Icc a b) :
      |heatHessianConv t i j f x| ≤
        (((2 : ℝ) ^ ((d : ℝ) / 2) * 2) * B) * t⁻¹ := by
    have ht0 : 0 < t := ha0.trans_le ht.1
    obtain ⟨D, hD⟩ := hf (2 * t) (by positivity) (euclideanNorm x)
    have hint := (hD x le_rfl).1
    have hc : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / t) := by positivity
    calc |heatHessianConv t i j f x|
        ≤ ∫ y, ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / t)) *
            (euclideanHeatKernel (2 * t) (x - y) * |f y|) := by
          refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun y => abs_nonneg _) (hint.const_mul _)
            (Filter.Eventually.of_forall fun y => ?_))
          simp only
          rw [abs_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (abs_heatHessian_le ht0 i j _) (abs_nonneg _)
      _ ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / t)) * B := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (havg t ht) hc
      _ = (((2 : ℝ) ^ ((d : ℝ) / 2) * 2) * B) * t⁻¹ := by ring
  have hint : IntegrableOn (fun t : ℝ => (((2 : ℝ) ^ ((d : ℝ) / 2) * 2) * B) * t⁻¹)
      (Icc a b) volume := by
    have hc : ContinuousOn (fun t : ℝ => (((2 : ℝ) ^ ((d : ℝ) / 2) * 2) * B) * t⁻¹)
        (Icc a b) := fun t ht =>
      (continuousAt_const.mul (continuousAt_inv₀ (ha0.trans_le ht.1).ne')).continuousWithinAt
    exact hc.integrableOn_Icc
  unfold heatHessianWindow
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    exact hconv t ht
  · rw [integral_const_mul, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      _root_.integral_inv_of_pos ha0 hb0, Real.log_div hb0.ne' ha0.ne']

/-- Gaussian control on the unit ball bounds the intermediate heat-Hessian window. -/
theorem HasGaussianMoments.abs_heatHessianWindow_le_log {f : Vec d → ℝ}
    (hf : HasGaussianMoments f) (hfm : AEMeasurable f volume) {a b B : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hB : 0 ≤ B)
    (havg : ∀ t ∈ Icc a b, ∀ x ∈ ball (0 : Vec d) 1,
      (∫ y, euclideanHeatKernel (2 * t) (x - y) * |f y|) ≤ B)
    (i j : Fin d) {x : Vec d} (hx : x ∈ ball (0 : Vec d) 1) :
    IntegrableOn (fun t => heatHessianConv t i j f x) (Icc a b) volume ∧
    |heatHessianWindow a b i j f x| ≤
      ((2 : ℝ) ^ ((d : ℝ) / 2) * 2) * B * (Real.log b - Real.log a) := by
  let g := hfm.mk f
  have hfg : f =ᵐ[volume] g := hfm.ae_eq_mk
  have hg : HasGaussianMoments g := by
    intro s hs ρ
    obtain ⟨D, hD⟩ := hf s hs ρ
    refine ⟨D, fun x hx => ?_⟩
    have he : (fun y => euclideanHeatKernel s (x - y) * |f y|) =ᵐ[volume]
        (fun y => euclideanHeatKernel s (x - y) * |g y|) := by
      filter_upwards [hfg] with y hy
      rw [hy]
    refine ⟨(hD x hx).1.congr he, ?_⟩
    rw [← integral_congr_ae he]
    exact (hD x hx).2
  have havgg : ∀ t ∈ Icc a b, ∀ x ∈ ball (0 : Vec d) 1,
      (∫ y, euclideanHeatKernel (2 * t) (x - y) * |g y|) ≤ B := by
    intro t ht x hx
    have he : (fun y => euclideanHeatKernel (2 * t) (x - y) * |f y|) =ᵐ[volume]
        (fun y => euclideanHeatKernel (2 * t) (x - y) * |g y|) := by
      filter_upwards [hfg] with y hy
      rw [hy]
    rw [← integral_congr_ae he]
    exact havg t ht x hx
  have hconv (t : ℝ) : heatHessianConv t i j f x = heatHessianConv t i j g x := by
    unfold heatHessianConv
    apply integral_congr_ae
    filter_upwards [hfg] with y hy
    rw [hy]
  have hwindow : heatHessianWindow a b i j f x = heatHessianWindow a b i j g x := by
    unfold heatHessianWindow
    simp_rw [hconv]
  have h := hg.abs_heatHessianWindow_le_log_at hfm.measurable_mk ha hab hB x
    (fun t ht => havgg t ht x hx) i j
  rw [hwindow]
  exact ⟨by simpa only [hconv] using h.1, h.2⟩

end QSH
