import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTerminalTruncatedIdentity
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTerminalPoleTestedConvergence

/-!
# Spatially tested truncated caloric identity

The tested truncated cutoff commutator converges to the terminal spatial trace.
-/

open MeasureTheory Set Filter
open scoped BigOperators Topology

noncomputable section

namespace QSH

/-- The tested truncated cutoff commutator converges to the terminal trace. -/
theorem tendsto_integral_constant_caloric_terminal_truncated_test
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
    (∀ᶠ ε : ℝ in 𝓝[>] 0, Integrable (fun x : Vec d => ψ x * ∫ z in
      ball (0 : Vec d) r ×ˢ Ioc t₀ τ, w.toFun z *
        (truncatedBackwardHeatKernel x τ ε z * caloricOp (1 : PDE.Mat d) χ z +
          ∑ i : Fin d, ∑ j : Fin d, (1 : PDE.Mat d) i j *
            (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z j +
             PDE.parSpaceGrad χ z j * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i)))) ∧
    Tendsto (fun ε : ℝ => ∫ x : Vec d, ψ x * ∫ z in
      ball (0 : Vec d) r ×ˢ Ioc t₀ τ, w.toFun z *
        (truncatedBackwardHeatKernel x τ ε z * caloricOp (1 : PDE.Mat d) χ z +
          ∑ i : Fin d, ∑ j : Fin d, (1 : PDE.Mat d) i j *
            (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z j +
             PDE.parSpaceGrad χ z j * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i)))
      (𝓝[>] 0) (𝓝 (∫ y in ball (0 : Vec d) r, w.toFun (y, τ) * χ₀ y * ψ y)) := by
  have hp := tendsto_integral_parH1_terminal_pole_test ht w χ hχ₀ hχU hχb hψ hχt
  have heq : ∀ ε > 0, ∀ x : Vec d,
      (∫ z in ball (0 : Vec d) r ×ˢ Ioc t₀ τ, (χ z * w.toFun z) *
        (backwardKernelTimeWeight τ ε z.2 * backwardHeatKernel x τ z)) =
      ∫ z in ball (0 : Vec d) r ×ˢ Ioc t₀ τ, w.toFun z *
        (truncatedBackwardHeatKernel x τ ε z * caloricOp (1 : PDE.Mat d) χ z +
          ∑ i : Fin d, ∑ j : Fin d, (1 : PDE.Mat d) i j *
            (PDE.parSpaceGrad χ z i * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z j +
             PDE.parSpaceGrad χ z j * PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) z i)) := by
    intro ε hε x
    exact (integral_constant_caloric_terminal_truncated w hw χ hχ hχc hχs x hε).2.2
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  constructor
  · filter_upwards [hp.1, hpos] with ε hi hε
    apply hi.congr
    exact Eventually.of_forall (fun x => congrArg (ψ x * ·) (heq ε hε x))
  · apply hp.2.congr'
    filter_upwards [hpos] with ε hε
    congr 1
    funext x
    exact congrArg (ψ x * ·) (heq ε hε x)

end QSH
