import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTruncatedKernelBound
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTerminalPoleFubini

/-!
# Testing the truncated backward heat kernel

A compact spatial test permits integration of the truncated kernel against an
integrable spacetime function.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The tested truncated kernel is integrable on the product measure. -/
theorem integrable_truncatedBackwardHeatKernel_product
    {μ : Measure (Vec d × ℝ)} {τ ε : ℝ} (hε : 0 < ε)
    (hτ : ∀ᵐ z ∂μ, z.2 < τ) {F : Vec d × ℝ → ℝ} (hF : Integrable F μ)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    Integrable (fun p : (Vec d × ℝ) × Vec d =>
      F p.1 * ψ p.2 * truncatedBackwardHeatKernel p.2 τ ε p.1) (μ.prod volume) := by
  have hψi : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2
  have hp := hF.mul_prod hψi
  have hk : Measurable (fun p : (Vec d × ℝ) × Vec d =>
      truncatedBackwardHeatKernel p.2 τ ε p.1) := by
    unfold truncatedBackwardHeatKernel backwardHeatKernel
    exact (((contDiff_backwardKernelTimeCutoff τ ε).continuous.measurable.comp
      (measurable_snd.comp measurable_fst)).mul
      (measurable_euclideanHeatKernel_joint.comp
        ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).sub measurable_snd))))
  refine hp.mul_bdd (c := (4 * Real.pi * (ε / 2)) ^ (-(d : ℝ) / 2))
    hk.aestronglyMeasurable ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Vec d)))).ae hτ] with p hp
  rw [Real.norm_eq_abs]
  exact abs_truncatedBackwardHeatKernel_le p.2 p.1.1 τ ε p.1.2 hε hp

/-- Integrating the tested truncated kernel in space gives a heat convolution. -/
theorem integral_truncatedBackwardHeatKernel_mul
    (y : Vec d) (τ ε s : ℝ) (ψ : Vec d → ℝ) :
    (∫ x, ψ x * truncatedBackwardHeatKernel x τ ε (y, s)) =
      backwardKernelTimeCutoff τ ε s * heatConv (τ - s) ψ y := by
  rw [heatConv, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  dsimp [truncatedBackwardHeatKernel, backwardHeatKernel]
  ring

/-- For an s-finite spacetime measure, the tested kernel integrals commute. -/
theorem integral_truncatedBackwardHeatKernel_test_of_sFinite
    {μ : Measure (Vec d × ℝ)} [SFinite μ] {τ ε : ℝ} (hε : 0 < ε)
    (hτ : ∀ᵐ z ∂μ, z.2 < τ) {F : Vec d × ℝ → ℝ} (hF : Integrable F μ)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    Integrable (fun x : Vec d => ψ x * ∫ z, F z * truncatedBackwardHeatKernel x τ ε z ∂μ) ∧
    Integrable (fun z : Vec d × ℝ => F z *
      (backwardKernelTimeCutoff τ ε z.2 * heatConv (τ - z.2) ψ z.1)) μ ∧
    (∫ x : Vec d, ψ x * ∫ z, F z * truncatedBackwardHeatKernel x τ ε z ∂μ) =
      ∫ z, F z * (backwardKernelTimeCutoff τ ε z.2 * heatConv (τ - z.2) ψ z.1) ∂μ := by
  let G : (Vec d × ℝ) × Vec d → ℝ := fun p =>
    F p.1 * ψ p.2 * truncatedBackwardHeatKernel p.2 τ ε p.1
  have hi : Integrable G (μ.prod volume) :=
    integrable_truncatedBackwardHeatKernel_product hε hτ hF hψ
  have hleft (x : Vec d) : (∫ z, G (z, x) ∂μ) =
      ψ x * ∫ z, F z * truncatedBackwardHeatKernel x τ ε z ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp [G]
    ring
  have hright (z : Vec d × ℝ) : (∫ x, G (z, x)) =
      F z * (backwardKernelTimeCutoff τ ε z.2 * heatConv (τ - z.2) ψ z.1) := by
    rw [← integral_truncatedBackwardHeatKernel_mul z.1 τ ε z.2 ψ, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [G]
    ring
  refine ⟨hi.integral_prod_right.congr (Eventually.of_forall hleft),
    hi.integral_prod_left.congr (Eventually.of_forall hright), ?_⟩
  have h := integral_integral_swap (f := fun x z => G (z, x)) hi.swap
  change (∫ x, ∫ z, G (z, x) ∂μ) = ∫ z, (∫ x, G (z, x)) ∂μ at h
  simpa only [hleft, hright] using h

/-- Testing the truncated kernel exchanges the spatial and spacetime integrals. -/
theorem integral_truncatedBackwardHeatKernel_test
    {μ : Measure (Vec d × ℝ)} {τ ε : ℝ} (hε : 0 < ε)
    (hτ : ∀ᵐ z ∂μ, z.2 < τ) {F : Vec d × ℝ → ℝ} (hF : Integrable F μ)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    Integrable (fun x : Vec d => ψ x * ∫ z, F z * truncatedBackwardHeatKernel x τ ε z ∂μ) ∧
    Integrable (fun z : Vec d × ℝ => F z *
      (backwardKernelTimeCutoff τ ε z.2 * heatConv (τ - z.2) ψ z.1)) μ ∧
    (∫ x : Vec d, ψ x * ∫ z, F z * truncatedBackwardHeatKernel x τ ε z ∂μ) =
      ∫ z, F z * (backwardKernelTimeCutoff τ ε z.2 * heatConv (τ - z.2) ψ z.1) ∂μ := by
  let s := hF.aefinStronglyMeasurable.sigmaFiniteSet
  have hs : MeasurableSet s := hF.aefinStronglyMeasurable.measurableSet
  have : SigmaFinite (μ.restrict s) := hF.aefinStronglyMeasurable.sigmaFinite_restrict
  have hz : ∀ᵐ z ∂μ, z ∉ s → F z = 0 := by
    have h := hF.aefinStronglyMeasurable.ae_eq_zero_compl
    change ∀ᵐ z ∂(μ.restrict sᶜ), F z = 0 at h
    rw [ae_restrict_iff' hs.compl] at h
    simpa only [Set.mem_compl_iff, Pi.zero_apply] using h
  have h := integral_truncatedBackwardHeatKernel_test_of_sFinite (μ := μ.restrict s) hε
    (ae_restrict_of_ae hτ) hF.restrict hψ
  have hleft (x : Vec d) : (∫ z, F z * truncatedBackwardHeatKernel x τ ε z ∂(μ.restrict s)) =
      ∫ z, F z * truncatedBackwardHeatKernel x τ ε z ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hz] with z hz' hzs
    rw [hz' hzs, zero_mul]
  have hright : (∫ z, F z * (backwardKernelTimeCutoff τ ε z.2 *
      heatConv (τ - z.2) ψ z.1) ∂(μ.restrict s)) =
      ∫ z, F z * (backwardKernelTimeCutoff τ ε z.2 * heatConv (τ - z.2) ψ z.1) ∂μ := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hz] with z hz' hzs
    rw [hz' hzs, zero_mul]
  have hint : Integrable (fun z : Vec d × ℝ => F z *
      (backwardKernelTimeCutoff τ ε z.2 * heatConv (τ - z.2) ψ z.1)) μ := by
    have hi : IntegrableOn (fun z : Vec d × ℝ => F z *
        (backwardKernelTimeCutoff τ ε z.2 * heatConv (τ - z.2) ψ z.1)) s μ := h.2.1
    apply (hi.integrable_indicator hs).congr
    filter_upwards [hz] with z hz'
    by_cases hzs : z ∈ s
    · simp only [Set.indicator_of_mem hzs]
    · simp only [Set.indicator_of_notMem hzs, hz' hzs, zero_mul]
  exact ⟨by simpa only [hleft] using h.1, hint, by simpa only [hleft, hright] using h.2.2⟩

/-- Testing the spatial gradient transfers the derivative to the spatial test. -/
theorem integral_parSpaceGrad_truncatedBackwardHeatKernel_mul
    (y : Vec d) (τ ε s : ℝ) (hs : s < τ) (i : Fin d)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    (∫ x, ψ x * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) (y, s) i) =
      backwardKernelTimeCutoff τ ε s * heatConv (τ - s) (coordinateDerivative i ψ) y := by
  calc
    _ = ∫ x, backwardKernelTimeCutoff τ ε s *
        (PDE.parSpaceGrad (backwardHeatKernel x τ) (y, s) i * ψ x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [parSpaceGrad_truncatedBackwardHeatKernel x τ ε (y, s) hs i]
      ring
    _ = _ := by rw [integral_const_mul, integral_parSpaceGrad_backwardHeatKernel_mul y τ s hs i hψ]

end QSH
