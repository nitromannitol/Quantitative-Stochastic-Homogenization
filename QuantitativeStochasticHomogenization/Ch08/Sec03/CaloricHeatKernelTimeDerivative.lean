import QuantitativeStochasticHomogenization.AppD.HeatEquation
import QuantitativeStochasticHomogenization.AppD.LemmaD3

/-!
# Time derivative of the Euclidean heat kernel

At positive time the time derivative of the heat kernel is the sum of its ordered
second coordinate derivatives.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The heat equation expressed using ordered coordinate derivatives. -/
theorem hasDerivAt_euclideanHeatKernel_time_eq_sum_heatKernelDeriv {t : ℝ} (ht : 0 < t)
    (x : Vec d) :
    HasDerivAt (fun s => euclideanHeatKernel s x)
      (∑ i : Fin d, heatKernelDeriv t [i, i] x) t := by
  have h := hasDerivAt_euclideanHeatKernel_time ht x
  rw [← coordLaplacian_euclideanHeatKernel ht x, coordLaplacian] at h
  simpa only [heatKernelDeriv, List.foldr_cons, List.foldr_nil] using h

/-- Ordered spatial derivatives of the heat kernel are jointly smooth at positive times. -/
theorem contDiffOn_heatKernelDeriv (l : List (Fin d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec d => heatKernelDeriv p.1 l p.2)
      {p | 0 < p.1} := by
  let U : Set (ℝ × Vec d) := {p | 0 < p.1}
  have hτ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec d => 2 * p.1) U :=
    (contDiff_const.mul contDiff_fst).contDiffOn
  have hτ₂ : ∀ p ∈ U, 0 < 2 * p.1 := fun p hp => mul_pos two_pos hp
  have hroot := hτ.sqrt (fun p hp => (hτ₂ p hp).ne')
  have hinv := hroot.inv (fun p hp => (Real.sqrt_pos.mpr (hτ₂ p hp)).ne')
  have hscale : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec d => (4 * Real.pi * p.1) ^ (-(1 : ℝ) / 2)) U := by
    refine (contDiff_const.mul contDiff_fst).contDiffOn.rpow_const_of_ne ?_
    intro p hp
    exact (mul_pos (by positivity) (show 0 < p.1 from hp)).ne'
  have hγ (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv n stdGaussian1) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero] using contDiff_stdGaussian1
    | succ n hn =>
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp hn).2
  have hformula : ContDiffOn ℝ (⊤ : ℕ∞) (heatKernelDerivFormula l) U := by
    unfold heatKernelDerivFormula
    refine contDiffOn_prod fun i _ => ?_
    have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec d => p.2 i) U :=
      ((ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn
    exact hscale.mul ((hinv.pow _).mul ((hγ _).comp_contDiffOn (hinv.mul hc)))
  exact hformula.congr fun p hp => heatKernelDeriv_eq_formula hp l p.2

end QSH
