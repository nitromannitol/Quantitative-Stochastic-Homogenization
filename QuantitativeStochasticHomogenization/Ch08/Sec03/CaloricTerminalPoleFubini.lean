import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPoleTestedLimit
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTerminalTruncatedIdentity

/-!
# Testing the terminal caloric pole

The positive pole term can be tested in space by exchanging the Gaussian and
spacetime integrations on a slab separated from the pole time.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- The tested pole integrand is integrable on the product of the slab and space. -/
theorem integrable_parH1_terminal_pole_product
    {d : ℕ} {r t₀ τ ε : ℝ} (hε : 0 < ε) (hεt : ε < τ - t₀)
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    {χ ψ : Vec d → ℝ} (hχ : IsSmoothCompact χ) (hψ : IsSmoothCompact ψ) :
    Integrable (fun p : (Vec d × ℝ) × Vec d =>
      (backwardKernelTimeWeight τ ε p.1.2 * χ p.1.1 * w.toFun p.1 * ψ p.2) *
        backwardHeatKernel p.2 τ p.1)
      ((volume.restrict (ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2))).prod volume) := by
  have hsub : Icc (τ - ε) (τ - ε / 2) ⊆ Ioc t₀ τ := by
    intro s hs
    simp only [mem_Icc, mem_Ioc] at *
    constructor <;> linarith [hε, hεt]
  have hw : IntegrableOn w.toFun
      (ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2)) := by
    have h := integrableOn_parH1_ball_time_slab (a := τ - ε) (b := τ - ε / 2) w
    rwa [inter_eq_right.mpr hsub] at h
  obtain ⟨C, hC⟩ := hχ.1.continuous.bounded_above_of_compact_support hχ.2
  have hwχ := hw.mul_bdd (hχ.1.continuous.comp continuous_fst).aestronglyMeasurable
    (c := C) (Eventually.of_forall fun z => hC z.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_backwardKernelTimeWeight τ ε).continuousOn
  have hwχb : IntegrableOn (fun z : Vec d × ℝ =>
      backwardKernelTimeWeight τ ε z.2 * (w.toFun z * χ z.1))
      (ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2)) := by
    refine hwχ.bdd_mul ((continuous_backwardKernelTimeWeight τ ε).comp
      continuous_snd).aestronglyMeasurable (c := M) ?_
    filter_upwards [ae_restrict_mem ((isOpen_ball (0 : Vec d) r).measurableSet.prod measurableSet_Icc)] with z hz
    exact hM z.2 hz.2
  have hψi : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2
  have hp := hwχb.mul_prod hψi
  have hk : Measurable (fun p : (Vec d × ℝ) × Vec d => backwardHeatKernel p.2 τ p.1) := by
    unfold backwardHeatKernel
    exact measurable_euclideanHeatKernel_joint.comp
      ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_fst.comp measurable_fst).sub measurable_snd))
  have hbound : ∀ᵐ p ∂((volume.restrict
      (ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2))).prod volume),
      ‖backwardHeatKernel p.2 τ p.1‖ ≤ (4 * Real.pi * (ε / 2)) ^ (-(d : ℝ) / 2) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Vec d)))).ae (ae_restrict_mem
      ((isOpen_ball (0 : Vec d) r).measurableSet.prod measurableSet_Icc))] with p hp
    have ht : ε / 2 ≤ τ - p.1.2 := by linarith [hp.2.2]
    rw [backwardHeatKernel, Real.norm_eq_abs,
      abs_of_nonneg (euclideanHeatKernel_nonneg (by linarith : 0 ≤ τ - p.1.2) _)]
    exact euclideanHeatKernel_le_of_le (by linarith : 0 < ε / 2) ht _
  have hp' := hp.mul_bdd hk.aestronglyMeasurable hbound
  refine hp'.congr (Eventually.of_forall fun p => ?_)
  dsimp
  ring

/-- Testing the positive pole term exchanges the spatial and spacetime integrals. -/
theorem integral_parH1_terminal_pole_test
    {d : ℕ} {r t₀ τ ε : ℝ} (hε : 0 < ε) (hεt : ε < τ - t₀)
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    {χ ψ : Vec d → ℝ} (hχ : IsSmoothCompact χ) (hψ : IsSmoothCompact ψ) :
    Integrable (fun x : Vec d => ψ x * ∫ z in
      ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2),
      (χ z.1 * w.toFun z) * (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z)) ∧
    IntegrableOn (fun z : Vec d × ℝ => backwardKernelTimeWeight τ ε z.2 * χ z.1 *
      w.toFun z * heatConv (τ - z.2) ψ z.1)
      (ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2)) ∧
    (∫ x : Vec d, ψ x * ∫ z in ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2),
      (χ z.1 * w.toFun z) * (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z)) =
    ∫ z in ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2),
      backwardKernelTimeWeight τ ε z.2 * χ z.1 * w.toFun z * heatConv (τ - z.2) ψ z.1 := by
  let μ : Measure (Vec d × ℝ) := volume.restrict
    (ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2))
  let F : (Vec d × ℝ) × Vec d → ℝ := fun p =>
    (backwardKernelTimeWeight τ ε p.1.2 * χ p.1.1 * w.toFun p.1 * ψ p.2) *
      backwardHeatKernel p.2 τ p.1
  have hi : Integrable F (μ.prod volume) :=
    integrable_parH1_terminal_pole_product hε hεt w hχ hψ
  have hleft (x : Vec d) : (∫ z, F (z, x) ∂μ) = ψ x * ∫ z,
      (χ z.1 * w.toFun z) * (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z) ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp [F]
    ring
  have hright (z : Vec d × ℝ) : (∫ x, F (z, x)) =
      backwardKernelTimeWeight τ ε z.2 * χ z.1 * w.toFun z * heatConv (τ - z.2) ψ z.1 := by
    rw [heatConv, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [F, backwardHeatKernel]
    ring
  refine ⟨?_, ?_, ?_⟩
  · exact hi.integral_prod_right.congr (Eventually.of_forall hleft)
  · exact hi.integral_prod_left.congr (Eventually.of_forall hright)
  · have h := integral_integral_swap (f := fun x z => F (z, x)) hi.swap
    change (∫ x, ∫ z, F (z, x) ∂μ) = ∫ z, (∫ x, F (z, x)) ∂μ at h
    simpa only [hleft, hright, μ] using h

end QSH
