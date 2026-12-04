import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTestedTruncatedIdentity
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTerminalPoleTestedConvergence

/-!
# Tested terminal caloric representation

Removing the temporal cutoff gives the compact-test representation of the terminal trace.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable section

namespace QSH

/-- A compact spatial test represents the terminal trace by the tested caloric commutator. -/
theorem integral_tested_constant_caloric_terminal_representation
    {d : ℕ} {r t₀ τ : ℝ} (ht : t₀ < τ)
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    (hw : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d))
      (ball (0 : Vec d) r) (Ioc t₀ τ) w)
    (χ : Vec d × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ ball (0 : Vec d) r ×ˢ Ioi t₀)
    {χ₀ ψ : Vec d → ℝ} (hχ₀ : IsSmoothCompact χ₀)
    (hχU : tsupport χ₀ ⊆ ball (0 : Vec d) r)
    (hχb : ∀ y, |χ₀ y| ≤ 1) (hψ : IsSmoothCompact ψ)
    (hχt : ∃ η > 0, ∀ y s, s ∈ Icc (τ - η) τ → χ (y, s) = χ₀ y) :
    IntegrableOn (fun z : Vec d × ℝ => w.toFun z *
      (caloricOp (1 : PDE.Mat d) χ z * heatConv (τ - z.2) ψ z.1 +
        2 * ∑ i : Fin d, PDE.parSpaceGrad χ z i *
          heatConv (τ - z.2) (coordinateDerivative i ψ) z.1))
      (ball (0 : Vec d) r ×ˢ Ioc t₀ τ) ∧
    (∫ y in ball (0 : Vec d) r, w.toFun (y, τ) * χ₀ y * ψ y) =
    ∫ z in ball (0 : Vec d) r ×ˢ Ioc t₀ τ, w.toFun z *
      (caloricOp (1 : PDE.Mat d) χ z * heatConv (τ - z.2) ψ z.1 +
        2 * ∑ i : Fin d, PDE.parSpaceGrad χ z i *
          heatConv (τ - z.2) (coordinateDerivative i ψ) z.1) := by
  let μ : Measure (Vec d × ℝ) := volume.restrict (ball (0 : Vec d) r ×ˢ Ioc t₀ τ)
  let F : Vec d × ℝ → ℝ := fun z => w.toFun z *
    (caloricOp (1 : PDE.Mat d) χ z * heatConv (τ - z.2) ψ z.1 +
      2 * ∑ i : Fin d, PDE.parSpaceGrad χ z i *
        heatConv (τ - z.2) (coordinateDerivative i ψ) z.1)
  have hF : Integrable F μ := integrableOn_parH1_tested_caloric_commutator w χ hχ hχc hψ
  refine ⟨hF, ?_⟩
  have hp := tendsto_integral_parH1_terminal_pole_test ht w χ hχ₀ hχU hχb hψ hχt
  have hcut := tendsto_integral_backwardKernelTimeCutoff_mul μ F hF τ
    (ae_lt_terminal_of_cylinder r t₀ τ)
  have heq : (fun ε : ℝ => ∫ x : Vec d, ψ x * ∫ z in
      ball (0 : Vec d) r ×ˢ Ioc t₀ τ, (χ z * w.toFun z) *
        (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => ∫ z, backwardKernelTimeCutoff τ ε z.2 * F z ∂μ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    calc
      _ = ∫ z in ball (0 : Vec d) r ×ˢ Ioc t₀ τ,
          backwardKernelTimeCutoff τ ε z.2 * w.toFun z *
            (caloricOp (1 : PDE.Mat d) χ z * heatConv (τ - z.2) ψ z.1 +
              2 * ∑ i : Fin d, PDE.parSpaceGrad χ z i *
                heatConv (τ - z.2) (coordinateDerivative i ψ) z.1) :=
        (integral_tested_constant_caloric_terminal_truncated w hw χ hχ hχc hχs hψ hε).2.2
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with z
        dsimp [F]
        ring
  exact tendsto_nhds_unique hp.2 (hcut.congr' heq.symm)

end QSH
