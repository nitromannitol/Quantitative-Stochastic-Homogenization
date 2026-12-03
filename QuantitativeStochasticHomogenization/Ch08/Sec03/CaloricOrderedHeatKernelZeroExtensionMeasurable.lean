import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOrderedHeatKernelZeroExtension
import QuantitativeStochasticHomogenization.AppD.LemmaD3

/-!
# Measurability of zero-extended heat kernel derivatives

The zero extension of an ordered spatial derivative is jointly measurable, as is its
pullback by the space-time difference map.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The zero-extended ordered derivative is jointly measurable in time and space. -/
theorem measurable_heatKernelDerivZeroExtension (l : List (Fin d)) :
    Measurable (heatKernelDerivZeroExtension l) := by
  have heq : heatKernelDerivZeroExtension l =
      {p : ℝ × Vec d | 0 < p.1}.indicator (heatKernelDerivFormula l) := by
    funext p
    by_cases hp : 0 < p.1
    · rw [heatKernelDerivZeroExtension_of_pos l p hp,
        Set.indicator_of_mem (show p ∈ {p : ℝ × Vec d | 0 < p.1} from hp)]
      exact heatKernelDeriv_eq_formula hp l p.2
    · rw [heatKernelDerivZeroExtension_of_nonpos l p (le_of_not_gt hp),
        Set.indicator_of_not_mem (show p ∉ {p : ℝ × Vec d | 0 < p.1} from hp)]
  rw [heq]
  exact (measurable_heatKernelDerivFormula l).indicator
    (measurableSet_lt measurable_const measurable_fst)

/-- The kernel evaluated at the difference of two space-time points is jointly measurable. -/
theorem measurable_heatKernelDerivZeroExtension_sub (l : List (Fin d)) :
    Measurable (fun q : (Vec d × ℝ) × (Vec d × ℝ) =>
      heatKernelDerivZeroExtension l (q.1.2 - q.2.2, q.2.1 - q.1.1)) := by
  exact (measurable_heatKernelDerivZeroExtension l).comp
    (((measurable_snd.comp measurable_fst).sub (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst)))

end QSH
