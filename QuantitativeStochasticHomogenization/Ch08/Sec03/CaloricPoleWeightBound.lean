import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTimeCutoffLimit
import Homogenization.Sobolev.Foundations.Cutoff.Profile

/-!
# Quantitative bound for the temporal pole weight

The derivative of the transition profile is bounded uniformly, and the temporal
weight scales inversely with the width of the transition interval.
-/

noncomputable section

namespace QSH

/-- The derivative of the smooth transition has a finite global bound. -/
theorem exists_smoothTransition_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M := by
  obtain ⟨M, hM, hbound⟩ := Homogenization.smoothTransitionProfile.exists_deriv_bound
  change ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M at hbound
  exact ⟨M, hM, fun t => by simpa only [Real.norm_eq_abs] using hbound t⟩

/-- The temporal weight is the scaled derivative of the transition profile. -/
theorem backwardKernelTimeWeight_eq_scaled_deriv (τ ε s : ℝ) (hε : 0 < ε) :
    backwardKernelTimeWeight τ ε s =
      (2 / ε) * deriv Real.smoothTransition ((s - (τ - ε)) / (ε / 2)) := by
  have ha : HasDerivAt (fun t : ℝ => (t - (τ - ε)) / (ε / 2)) (1 / (ε / 2)) s := by
    convert ((hasDerivAt_id s).sub_const (τ - ε)).div_const (ε / 2) using 1; simp
  have ht : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((s - (τ - ε)) / (ε / 2)))
      ((s - (τ - ε)) / (ε / 2)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt
  have hd := (hasDerivAt_const s (1 : ℝ)).sub (ht.comp s ha)
  unfold backwardKernelTimeWeight backwardKernelTimeCutoff
  change -deriv ((fun _ : ℝ => (1 : ℝ)) - Real.smoothTransition ∘
    (fun t : ℝ => (t - (τ - ε)) / (ε / 2))) s = _
  rw [hd.deriv]
  simp only [zero_sub, neg_neg]
  have hinv : 1 / (ε / 2) = 2 / ε := by
    field_simp
  rw [hinv, mul_comm]

/-- A deterministic constant controls the temporal weight at every positive scale. -/
theorem exists_backwardKernelTimeWeight_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ε s : ℝ, 0 < ε →
      0 ≤ backwardKernelTimeWeight τ ε s ∧ backwardKernelTimeWeight τ ε s ≤ C / ε := by
  obtain ⟨M, hM, hbound⟩ := exists_smoothTransition_deriv_bound
  refine ⟨2 * M, by positivity, fun τ ε s hε => ⟨backwardKernelTimeWeight_nonneg τ ε s hε, ?_⟩⟩
  rw [backwardKernelTimeWeight_eq_scaled_deriv τ ε s hε]
  have h := (le_abs_self (deriv Real.smoothTransition ((s - (τ - ε)) / (ε / 2)))).trans
    (hbound _)
  calc
    (2 / ε) * deriv Real.smoothTransition ((s - (τ - ε)) / (ε / 2)) ≤ (2 / ε) * M :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (2 * M) / ε := by ring

end QSH
