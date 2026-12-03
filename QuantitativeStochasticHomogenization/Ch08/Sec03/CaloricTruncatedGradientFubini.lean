import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTruncatedKernelFubini

/-!
# Testing the truncated backward heat kernel gradient

A compact spatial test permits exchanging the integrals of the spatial gradient
of the truncated kernel against an integrable spacetime function.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The tested truncated kernel gradient is integrable on the product measure. -/
theorem integrable_parSpaceGrad_truncatedBackwardHeatKernel_product
    {μ : Measure (Vec d × ℝ)} {τ ε : ℝ} (hε : 0 < ε)
    (hτ : ∀ᵐ z ∂μ, z.2 < τ) {F : Vec d × ℝ → ℝ} (hF : Integrable F μ)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) (i : Fin d) :
    Integrable (fun p : (Vec d × ℝ) × Vec d =>
      F p.1 * ψ p.2 * PDE.parSpaceGrad (truncatedBackwardHeatKernel p.2 τ ε) p.1 i)
      (μ.prod volume) := by
  have hψi : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2
  have hp := hF.mul_prod hψi
  have hk : Measurable (fun p : (Vec d × ℝ) × Vec d =>
      backwardKernelTimeCutoff τ ε p.1.2 * heatGradKernel (τ - p.1.2) i (p.1.1 - p.2)) := by
    exact ((contDiff_backwardKernelTimeCutoff τ ε).continuous.measurable.comp
      (measurable_snd.comp measurable_fst)).mul
      ((measurable_heatGradKernel i).comp
        ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
          ((measurable_fst.comp measurable_fst).sub measurable_snd)))
  have hae := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Vec d)))).ae hτ
  have hm : AEStronglyMeasurable (fun p : (Vec d × ℝ) × Vec d =>
      PDE.parSpaceGrad (truncatedBackwardHeatKernel p.2 τ ε) p.1 i) (μ.prod volume) := by
    apply hk.aestronglyMeasurable.congr
    filter_upwards [hae] with p hp
    rcases p with ⟨⟨y, s⟩, x⟩
    change backwardKernelTimeCutoff τ ε s * heatGradKernel (τ - s) i (y - x) = _
    rw [parSpaceGrad_truncatedBackwardHeatKernel x τ ε (y, s) hp i,
      parSpaceGrad_backwardHeatKernel x y τ s hp i, heatGrad_eq]
  refine hp.mul_bdd (c := (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt (ε / 2)) *
    (4 * Real.pi * (ε / 2)) ^ (-(d : ℝ) / 2)) hm ?_
  filter_upwards [hae] with p hp
  rw [Real.norm_eq_abs]
  exact abs_parSpaceGrad_truncatedBackwardHeatKernel_le p.2 p.1.1 τ ε p.1.2 hε hp i

/-- Testing the truncated kernel gradient exchanges spatial and spacetime integrals. -/
theorem integral_parSpaceGrad_truncatedBackwardHeatKernel_test
    {μ : Measure (Vec d × ℝ)} [SFinite μ] {τ ε : ℝ} (hε : 0 < ε)
    (hτ : ∀ᵐ z ∂μ, z.2 < τ) {F : Vec d × ℝ → ℝ} (hF : Integrable F μ)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) (i : Fin d) :
    Integrable (fun x : Vec d => ψ x * ∫ z, F z *
      PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i ∂μ) ∧
    Integrable (fun z : Vec d × ℝ => F z *
      (backwardKernelTimeCutoff τ ε z.2 * heatConv (τ - z.2) (coordinateDerivative i ψ) z.1)) μ ∧
    (∫ x : Vec d, ψ x * ∫ z, F z *
      PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i ∂μ) =
      ∫ z, F z * (backwardKernelTimeCutoff τ ε z.2 *
        heatConv (τ - z.2) (coordinateDerivative i ψ) z.1) ∂μ := by
  let G : (Vec d × ℝ) × Vec d → ℝ := fun p =>
    F p.1 * ψ p.2 * PDE.parSpaceGrad (truncatedBackwardHeatKernel p.2 τ ε) p.1 i
  have hi : Integrable G (μ.prod volume) :=
    integrable_parSpaceGrad_truncatedBackwardHeatKernel_product hε hτ hF hψ i
  have hleft (x : Vec d) : (∫ z, G (z, x) ∂μ) = ψ x * ∫ z, F z *
      PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp [G]
    ring
  have hright : ∀ᵐ z ∂μ, (∫ x, G (z, x)) = F z *
      (backwardKernelTimeCutoff τ ε z.2 * heatConv (τ - z.2) (coordinateDerivative i ψ) z.1) := by
    filter_upwards [hτ] with z hz
    rw [← integral_parSpaceGrad_truncatedBackwardHeatKernel_mul z.1 τ ε z.2 hz i hψ,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [G]
    ring
  refine ⟨hi.integral_prod_right.congr (Eventually.of_forall hleft),
    hi.integral_prod_left.congr hright, ?_⟩
  have h := integral_integral_swap (f := fun x z => G (z, x)) hi.swap
  change (∫ x, ∫ z, G (z, x) ∂μ) = ∫ z, (∫ x, G (z, x)) ∂μ at h
  rw [integral_congr_ae hright] at h
  simpa only [hleft] using h

end QSH
