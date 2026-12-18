import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536Split
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSquareFunction

/-!
# Rescaling the pairing estimate of Lemma 5.36

The change-of-variables and dilation argument is independent of the
ellipticity range of the input bound. It serves both the original
strict-ellipticity lemma and its unit-ellipticity extension.
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace QSH
variable {d : ℕ} {Λ : ℝ}
open BaseExponent

theorem lemma_5_36_rescaled_of_bound {s : ℝ}
    (H :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 → ∀ r : ℝ, 1 ≤ r →
      ∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ → (∃ K : ℝ, DecaysAtInfinity ψ K) →
        0 < ∫ x, euclideanNorm (gradient ψ x) →
        AEOsBound P (fun a => |lemma536Pairing S e r ψ a|) s
          (C * (∫ x, euclideanNorm (gradient ψ x)) *
            r ^ (-(d : ℝ) / 2 - lemma536Kappa d s))) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ η : ℝ, 0 < η → ∀ r : ℝ, 1 ≤ r →
      ∀ h : Vec d → ℝ, ContDiff ℝ 1 h → (∃ K : ℝ, DecaysAtInfinity h K) →
        0 < ∫ x, euclideanNorm (gradient h x) →
        AEOsBound P (fun a => r ^ (1 - (d : ℝ) / 2) *
            |lemma536Pairing S e (r ^ η) (fun y => h (r⁻¹ • y)) a|) s
          (C * (∫ x, euclideanNorm (gradient h x)) *
            r ^ ((d : ℝ) / 2 - η * ((d : ℝ) / 2 + lemma536Kappa d s))) := by
  obtain ⟨C, hC, h536⟩ := H
  refine ⟨C, hC, fun P hP S e he η hη r hr h hh ⟨K, hK⟩ hh0 => ?_⟩
  have hr0 : 0 < r := by linarith
  have hrη : 1 ≤ r ^ η := Real.one_le_rpow hr hη.le
  have hdiff : Differentiable ℝ h := hh.differentiable one_ne_zero
  set ψ : Vec d → ℝ := fun y => h (r⁻¹ • y) with hψdef
  have hψ : ContDiff ℝ 1 ψ := hh.comp (contDiff_const_smul _)
  have hgrad : ∀ y, gradient ψ y = r⁻¹ • gradient h (r⁻¹ • y) := fun y => by
    funext i
    simp only [gradient, coordinateDerivative, Pi.smul_apply, smul_eq_mul, hψdef]
    exact fderiv_comp_smul_apply hdiff r⁻¹ y (unitVector i)
  have hgn : ∀ y, euclideanNorm (gradient ψ y) = r⁻¹ * euclideanNorm (gradient h (r⁻¹ • y)) :=
    fun y => by
      rw [hgrad, euclideanNorm_smul_eq_abs_mul, abs_of_pos (inv_pos.mpr hr0)]
  have hint : ∫ y, euclideanNorm (gradient ψ y) =
      r⁻¹ * (r ^ d * ∫ y, euclideanNorm (gradient h y)) := by
    simp only [hgn]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
      (fun y => euclideanNorm (gradient h y)) hr0.le, Module.finrank_fin_fun, smul_eq_mul]
  have hψ0 : 0 < ∫ y, euclideanNorm (gradient ψ y) := by
    rw [hint]
    positivity
  -- the decay of `ψ`
  have hdecay : ∃ K', DecaysAtInfinity ψ K' := by
    have hc : Continuous fun y => |h y| + euclideanNorm (gradient h y) :=
      continuous_abs.comp hh.continuous |>.add
        ((Real.continuous_sqrt.comp (by unfold euclideanSq dot; fun_prop)).comp
          (continuous_gradient_of_contDiff hh))
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d)
      (1 : ℝ)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨r ^ d * (|K| + |M|), fun y hy => ?_⟩
    set z := r⁻¹ • y with hz
    have hyz : euclideanNorm y = r * euclideanNorm z := by
      rw [hz, euclideanNorm_smul_eq_abs_mul, abs_of_pos (inv_pos.mpr hr0), ← mul_assoc,
        mul_inv_cancel₀ hr0.ne', one_mul]
    have hS : euclideanNorm y ^ d * |ψ y| +
        euclideanNorm y ^ (d + 1) * euclideanNorm (gradient ψ y) =
        r ^ d * (euclideanNorm z ^ d * |h z| +
          euclideanNorm z ^ (d + 1) * euclideanNorm (gradient h z)) := by
      have hψy : ψ y = h z := rfl
      rw [hgn y, hψy, ← hz, hyz]
      field_simp
      ring
    rw [hS]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hz0 : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
    rcases le_or_gt 1 (euclideanNorm z) with hz1 | hz1
    · have := hK z hz1
      linarith [le_abs_self K, abs_nonneg M]
    · have hzb : z ∈ Metric.closedBall (0 : Vec d) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_euclideanNorm z).trans hz1.le
      have h1 := hM z hzb
      have hg0 : 0 ≤ euclideanNorm (gradient h z) := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      have hp1 : euclideanNorm z ^ d ≤ 1 := pow_le_one₀ hz0 hz1.le
      have hp2 : euclideanNorm z ^ (d + 1) ≤ 1 := pow_le_one₀ hz0 hz1.le
      calc euclideanNorm z ^ d * |h z| + euclideanNorm z ^ (d + 1) * euclideanNorm (gradient h z)
          ≤ 1 * |h z| + 1 * euclideanNorm (gradient h z) := by gcongr
        _ ≤ |M| := by linarith [le_abs_self M]
        _ ≤ |K| + |M| := by linarith [abs_nonneg K]
  have hb := h536 P hP S e he (r ^ η) hrη ψ hψ hdecay hψ0
  have hc0 : 0 < r ^ (1 - (d : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
  refine (hb.const_mul hc0).mono_scale (le_of_eq ?_)
  rw [hint, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast, ← Real.rpow_neg_one]
  have e1 : r ^ (1 - (d : ℝ) / 2) * (C * (r ^ (-1 : ℝ) * (r ^ (d : ℝ) *
      ∫ y, euclideanNorm (gradient h y))) * r ^ (η * (-(d : ℝ) / 2 - lemma536Kappa d s))) =
      C * (∫ y, euclideanNorm (gradient h y)) * (r ^ (1 - (d : ℝ) / 2) * r ^ (-1 : ℝ) *
        r ^ (d : ℝ) * r ^ (η * (-(d : ℝ) / 2 - lemma536Kappa d s))) := by ring
  rw [e1, ← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
  congr 2
  ring

end QSH
