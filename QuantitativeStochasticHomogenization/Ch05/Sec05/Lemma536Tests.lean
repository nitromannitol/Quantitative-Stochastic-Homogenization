import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus
import QuantitativeStochasticHomogenization.Ch04.Sec03.ExpectedAveragesFromRate

/-!
# The nonzero test condition in corrected Lemma 5.36

For a decaying C¹ test, the gradient weight is finite. Its positivity is equivalent
to the test being nonzero. This accounts for the positive scale in the Oₛ bound.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {K : ℝ} {ψ : Vec d → ℝ}

/-- Finiteness of the gradient weight in the corrected (5.130). -/
theorem DecaysAtInfinity.integrable_gradient_norm (hK : DecaysAtInfinity ψ K)
    (hψ : ContDiff ℝ 1 ψ) :
    Integrable (fun x => euclideanNorm (gradient ψ x)) := by
  obtain ⟨B, _, hB⟩ := hK.exists_gradient_le hψ
  have hc : Continuous fun x => euclideanNorm (gradient ψ x) :=
    (Real.continuous_sqrt.comp (by unfold euclideanSq dot; fun_prop)).comp
      (continuous_gradient_of_contDiff hψ)
  refine (integrable_lemma536Weight.const_mul B).mono' hc.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ euclideanNorm (gradient ψ x) from
      Real.sqrt_nonneg _)]
    exact hB x

/-- A decaying C¹ function of zero gradient weight vanishes. -/
theorem DecaysAtInfinity.integral_gradient_pos_iff [NeZero d] (hK : DecaysAtInfinity ψ K)
    (hψ : ContDiff ℝ 1 ψ) :
    0 < (∫ x, euclideanNorm (gradient ψ x)) ↔ ψ ≠ 0 := by
  constructor
  · rintro h rfl
    simp [gradient, coordinateDerivative, euclideanNorm, euclideanSq, dot] at h
  · intro hn
    by_contra! hle
    have hnn : ∀ x, 0 ≤ euclideanNorm (gradient ψ x) := fun _ => Real.sqrt_nonneg _
    have hc : Continuous fun x => euclideanNorm (gradient ψ x) :=
      (Real.continuous_sqrt.comp (by unfold euclideanSq dot; fun_prop)).comp
        (continuous_gradient_of_contDiff hψ)
    have hae : (fun x => euclideanNorm (gradient ψ x)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn (hK.integrable_gradient_norm hψ)).mp
        (le_antisymm hle (integral_nonneg hnn))
    have hg (x : Vec d) : gradient ψ x = 0 :=
      eq_zero_of_euclideanNorm_eq_zero
        (congrFun ((hc.ae_eq_iff_eq volume continuous_const).mp hae) x)
    have hd (x : Vec d) : fderiv ℝ ψ x = 0 := by
      ext v
      rw [fderiv_apply_eq_dot_gradient, hg]
      simp [dot]
    have hconst := is_const_of_fderiv_eq_zero (hψ.differentiable one_ne_zero) hd
    apply hn
    funext y
    change ψ y = 0
    by_contra hy
    have hy' := abs_pos.mpr hy
    let r := max 1 (K / |ψ y| + 1)
    let x : Vec d := fun _ => r
    have hr : 1 ≤ r := le_max_left _ _
    have hx : r ≤ ‖x‖ := by
      have ht := norm_le_pi_norm x (Classical.arbitrary (Fin d))
      simpa only [x, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hr)] using ht
    have hk := hK.pow_mul_abs_le (hr.trans hx)
    rw [hconst x y] at hk
    have hl : K / |ψ y| < r :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    exact ((div_lt_iff₀ hy').mp hl).not_ge
      ((mul_le_mul_of_nonneg_right (hx.trans (le_self_pow₀ (hr.trans hx) (NeZero.ne d)))
        hy'.le).trans hk)

end QSH
