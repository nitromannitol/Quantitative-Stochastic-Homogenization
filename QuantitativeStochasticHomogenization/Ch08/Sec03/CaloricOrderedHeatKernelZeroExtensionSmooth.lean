import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOrderedHeatKernelZeroExtensionFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness of the ordered heat kernel zero extension

Every ordered heat kernel derivative, extended by zero for nonpositive time,
is smooth away from the space-time origin.
-/

open scoped ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The domain away from the space-time origin. -/
def heatKernelZeroExtensionDomain (d : ℕ) : Set (ℝ × Vec d) :=
  {p | 0 < p.1 ∨ p.1 < 0 ∨ 0 < euclideanNorm p.2}

/-- The domain of smoothness of the zero extension is open. -/
theorem isOpen_heatKernelZeroExtensionDomain :
    IsOpen (heatKernelZeroExtensionDomain d) := by
  have hn : Continuous (fun p : ℝ × Vec d => euclideanNorm p.2) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact (isOpen_lt continuous_const continuous_fst).union
    ((isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_const hn))

/-- Every ordered zero extension is differentiable away from the origin. -/
theorem differentiableOn_heatKernelDerivZeroExtension (l : List (Fin d)) :
    DifferentiableOn ℝ (heatKernelDerivZeroExtension l) (heatKernelZeroExtensionDomain d) := by
  intro p hp
  exact (hasFDerivAt_heatKernelDerivZeroExtension l p.1 p.2 hp).differentiableAt.differentiableWithinAt

/-- Every ordered zero extension is smooth away from the origin. -/
theorem contDiffOn_heatKernelDerivZeroExtension (l : List (Fin d)) :
    ContDiffOn ℝ ∞ (heatKernelDerivZeroExtension l) (heatKernelZeroExtensionDomain d) := by
  rw [contDiffOn_infty]
  intro n
  have h : ∀ (n : ℕ) (l : List (Fin d)),
      ContDiffOn ℝ n (heatKernelDerivZeroExtension l) (heatKernelZeroExtensionDomain d) := by
    intro n
    induction n with
    | zero =>
        intro l
        exact contDiffOn_zero.mpr (differentiableOn_heatKernelDerivZeroExtension l).continuousOn
    | succ n ih =>
        intro l
        rw [Nat.cast_succ]
        apply (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_heatKernelZeroExtensionDomain).2
        refine ⟨differentiableOn_heatKernelDerivZeroExtension l, by simp, ?_⟩
        have hformula : ContDiffOn ℝ n (heatKernelDerivZeroExtensionFDeriv l)
            (heatKernelZeroExtensionDomain d) := by
          unfold heatKernelDerivZeroExtensionFDeriv
          apply ContDiffOn.add
          · exact (ContDiffOn.sum fun i _ => ih (l ++ [i, i])).smul_const _
          · exact ContDiffOn.sum fun i _ => (ih (i :: l)).smul_const _
        apply hformula.congr
        intro p hp
        exact (hasFDerivAt_heatKernelDerivZeroExtension l p.1 p.2 hp).fderiv
  exact h n l

end QSH
