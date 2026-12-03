import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTerminalTestSupport
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTimeCutoffLimit

/-!
# Finite terminal cutoff identity

Testing with a truncated backward Gaussian gives a positive terminal time weight.
-/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The finite-cutoff identity for a weak caloric function and a spacetime cutoff. -/
theorem integral_constant_caloric_terminal_truncated
    {U : Set (Vec d)} {t₀ τ ε : ℝ} (w : PDE.ParH1Function U (Ioc t₀ τ))
    (hw : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d)) U (Ioc t₀ τ) w)
    (χ : Vec d × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ U ×ˢ Ioi t₀)
    (x : Vec d) (hε : 0 < ε) :
    IntegrableOn (fun z => (χ z * w.toFun z) *
      (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z)) (U ×ˢ Ioc t₀ τ) ∧
    IntegrableOn (fun z => w.toFun z *
      (truncatedBackwardHeatKernel x τ ε z * caloricOp (1 : PDE.Mat d) χ z +
        ∑ i : Fin d, ∑ j : Fin d, (1 : PDE.Mat d) i j *
          (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z j +
           PDE.parSpaceGrad χ z j * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i)))
      (U ×ˢ Ioc t₀ τ) ∧
    (∫ z in U ×ˢ Ioc t₀ τ, (χ z * w.toFun z) *
      (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z)) =
    ∫ z in U ×ˢ Ioc t₀ τ, w.toFun z *
      (truncatedBackwardHeatKernel x τ ε z * caloricOp (1 : PDE.Mat d) χ z +
        ∑ i : Fin d, ∑ j : Fin d, (1 : PDE.Mat d) i j *
          (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z j +
           PDE.parSpaceGrad χ z j * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i)) := by
  have h := integral_constant_caloric_cutoff_of_product_support 1 w hw χ
    (truncatedBackwardHeatKernel x τ ε) hχ (contDiff_truncatedBackwardHeatKernel x τ ε hε)
    hχc (tsupport_mul_truncatedBackwardHeatKernel_subset x χ hε hχs)
  have hmeas : volume.restrict ((univ : Set (Vec d)) ×ˢ Ioo t₀ τ) =
      volume.restrict ((univ : Set (Vec d)) ×ˢ Ioc t₀ τ) := by
    apply Measure.restrict_congr_set
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEq.rfl Ioo_ae_eq_Ioc
  have ht : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioc t₀ τ)), z.2 < τ := by
    apply ae_restrict_of_ae_restrict_of_subset (show U ×ˢ Ioc t₀ τ ⊆
      (univ : Set (Vec d)) ×ˢ Ioc t₀ τ from prod_mono (subset_univ _) (Subset.rfl))
    rw [← hmeas]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with z hz
    exact hz.2.2
  have heq : (fun z => (χ z * w.toFun z) *
      caloricOp (1 : PDE.Mat d) (truncatedBackwardHeatKernel x τ ε) z) =ᵐ[
        volume.restrict (U ×ˢ Ioc t₀ τ)]
      (fun z => -((χ z * w.toFun z) *
        (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z))) := by
    filter_upwards [ht] with z hz
    rw [show z = (z.1, z.2) from (Prod.eta z).symm,
      caloricOp_truncatedBackwardHeatKernel x z.1 τ ε z.2 hz]
    simp only [backwardKernelTimeWeight]
    ring
  have hi := h.1.congr heq
  refine ⟨?_, h.2.1, ?_⟩
  · apply hi.neg.congr
    exact Filter.Eventually.of_forall (fun z => by simp only [Pi.neg_apply, neg_neg])
  · have hh := h.2.2
    rw [integral_congr_ae heq, integral_neg] at hh
    linarith

end QSH
