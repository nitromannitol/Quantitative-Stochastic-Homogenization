import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianSemigroup

/-!
# Heat smoothing of a finite Hessian window

Heat smoothing commutes with integration of the heat Hessian over a positive finite time window.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The Gaussian majorant for a Hessian window remains integrable after heat smoothing. -/
theorem integrable_heatKernel_mul_gaussianConvolution {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    {f : Vec d → ℝ} (hfm : Measurable f) (hf : HasGaussianMoments f) (x : Vec d) :
    Integrable (fun y => euclideanHeatKernel s (x - y) *
      ∫ z, euclideanHeatKernel b (y - z) * |f z|) := by
  obtain ⟨B, hB⟩ := hf (s + b) (by positivity) (euclideanNorm x)
  have hF := (hB x le_rfl).1
  set G : Vec d × Vec d → ℝ := fun p => |f p.1| *
    (euclideanHeatKernel s (x - p.2) * euclideanHeatKernel b (p.2 - p.1)) with hG
  have hΦc : ∀ τ : ℝ, Continuous (euclideanHeatKernel (d := d) τ) := fun τ =>
    (contDiff_euclideanHeatKernel τ).continuous
  have hGm : AEStronglyMeasurable G ((volume : Measure (Vec d)).prod volume) :=
    (hfm.aestronglyMeasurable.norm.comp_fst).mul
      (((hΦc s).comp (continuous_const.sub continuous_snd)).mul
        ((hΦc b).comp (continuous_snd.sub continuous_fst))).aestronglyMeasurable
  have hG0 : ∀ p, 0 ≤ G p := fun p => mul_nonneg (abs_nonneg _)
    (mul_nonneg (euclideanHeatKernel_nonneg hs.le _) (euclideanHeatKernel_nonneg hb.le _))
  have hGi : Integrable G ((volume : Measure (Vec d)).prod volume) := by
    refine (integrable_prod_iff hGm).mpr ⟨Eventually.of_forall fun z => by
      simp only [hG]
      exact (integrable_euclideanHeatKernel_mul hs hb x z).const_mul _, ?_⟩
    refine hF.congr (Eventually.of_forall fun z => ?_)
    simp only [hG, Real.norm_eq_abs]
    have h1 : ∀ y, |(|f z| * (euclideanHeatKernel s (x - y) *
        euclideanHeatKernel b (y - z)))| = |f z| * (euclideanHeatKernel s (x - y) *
        euclideanHeatKernel b (y - z)) := fun y => abs_of_nonneg (hG0 (z, y))
    simp_rw [h1]
    rw [integral_const_mul, integral_euclideanHeatKernel_mul hs hb x z]
    ring
  refine hGi.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
  simp only [hG]
  rw [← integral_const_mul]
  congr 1
  funext z
  ring

/-- Smoothing adds its time parameter to each Hessian in a finite time window. -/
theorem heatConv_heatHessianWindow {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s)
    (i j : Fin d) {f : Vec d → ℝ} (hfm : Measurable f) (hf : HasGaussianMoments f)
    (x : Vec d) :
    heatConv s (heatHessianWindow a b i j f) x =
      ∫ t in Icc a b, heatHessianConv (t + s) i j f x := by
  have hfin : IsFiniteMeasure (volume.restrict (Icc a b)) := isFiniteMeasure_restrict_Icc a b
  have hb : 0 < 2 * b := by linarith
  set W := windowHessianConst d a b with hW
  set h : ℝ × Vec d → ℝ := fun p => ∫ z, heatHessianKernel p.1 i j (p.2 - z) * f z with hh
  have hhm : StronglyMeasurable h := stronglyMeasurable_heatHessianKernelConv i j hfm
  have hbound : ∀ t ∈ Icc a b, ∀ y, |h (t, y)| ≤ W *
      ∫ z, euclideanHeatKernel (2 * b) (y - z) * |f z| := by
    intro t ht y
    obtain ⟨B, hB⟩ := hf (2 * b) hb (euclideanNorm y)
    have hint := (hB y le_rfl).1
    calc |h (t, y)| ≤ ∫ z, |heatHessianKernel t i j (y - z) * f z| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z, W * (euclideanHeatKernel (2 * b) (y - z) * |f z|) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
            (hint.const_mul W) (Eventually.of_forall fun z => ?_)
          simp only
          rw [abs_mul, ← mul_assoc]
          have hk := abs_heatHessian_le_window ha ht i j (y - z)
          rw [heatHessian_eq (lt_of_lt_of_le ha ht.1)] at hk
          exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  set G : Vec d × ℝ → ℝ := fun p => euclideanHeatKernel s (x - p.1) * h (p.2, p.1) with hG
  have hGm : StronglyMeasurable G :=
    (((contDiff_euclideanHeatKernel s).continuous.comp
      (continuous_const.sub continuous_fst)).measurable.stronglyMeasurable).mul
      (hhm.comp_measurable (measurable_snd.prodMk measurable_fst))
  have hGi : Integrable G (volume.prod (volume.restrict (Icc a b))) := by
    refine (integrable_prod_iff hGm.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · refine (integrable_const (euclideanHeatKernel s (x - y) * (W *
        ∫ z, euclideanHeatKernel (2 * b) (y - z) * |f z|))).mono'
        (hGm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [hG, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]
      exact mul_le_mul_of_nonneg_left (hbound t ht y) (euclideanHeatKernel_nonneg hs.le _)
    · refine ((integrable_heatKernel_mul_gaussianConvolution hs hb hfm hf x).const_mul
        ((volume.restrict (Icc a b)).real univ * W)).mono'
        (hGm.norm.integral_prod_right').aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun t => norm_nonneg _)]
      calc ∫ t in Icc a b, ‖G (y, t)‖ ≤ ∫ t in Icc a b,
          euclideanHeatKernel s (x - y) * (W *
            ∫ z, euclideanHeatKernel (2 * b) (y - z) * |f z|) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
              (integrable_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            simp only [hG, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]
            exact mul_le_mul_of_nonneg_left (hbound t ht y) (euclideanHeatKernel_nonneg hs.le _)
        _ = _ := by rw [integral_const, smul_eq_mul]; ring
  unfold heatConv heatHessianWindow
  calc ∫ y, euclideanHeatKernel s (x - y) * ∫ t in Icc a b, heatHessianConv t i j f y
      = ∫ y, ∫ t in Icc a b, G (y, t) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        simp only [hG, hh]
        rw [heatHessianConv_eq_kernel (lt_of_lt_of_le ha ht.1)]
    _ = ∫ t in Icc a b, ∫ y, G (y, t) := integral_integral_swap hGi
    _ = _ := by
        refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
        have heq := heatConv_heatHessianConv ht0 hs i j hfm.aestronglyMeasurable hf x
        unfold heatConv at heq
        rw [← heq]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hG, hh]
        rw [heatHessianConv_eq_kernel ht0]

end QSH
