import QuantitativeStochasticHomogenization.Ch03.Sec04.VectorHatHalfBallRestriction
import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletDeviationMeyers

/-!
# Hatted restriction for affine Dirichlet deviations

The gradient and flux deviations satisfy a uniform half-ball restriction estimate.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section

namespace QSH

/-- Uniform half-ball restriction with an explicit cutoff thickness. -/
theorem affine_dirichlet_deviations_hat_restriction {d : ℕ} (hd : 2 ≤ d)
    {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ p C K : ℝ, 2 < p ∧ 0 ≤ C ∧ 0 ≤ K ∧
      ∀ (r t : ℝ), 0 < r → 0 < t → t < 1 →
      ∀ (a : CoefficientField d Λ) (e : Vec d), euclideanNorm e = 1 →
      ∀ (A : Mat d), A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H01 (ball 0 r) (fun x => u x - dot e x) (fun x => g x - e) →
      HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      (vectorHatNegativeSobolevNorm (ball 0 (r / 2)) (fun x => g x - e) ≤
        vectorHatNegativeSobolevNorm (ball 0 r) (fun x => g x - e) * ENNReal.ofReal (C / t) +
        ENNReal.ofReal (C * r * ((d : ℝ) * t) ^ (1 / 2 - 1 / p) * K)) ∧
      (vectorHatNegativeSobolevNorm (ball 0 (r / 2))
          (fun x => (a x).mulVec (g x) - A.mulVec e) ≤
        vectorHatNegativeSobolevNorm (ball 0 r)
          (fun x => (a x).mulVec (g x) - A.mulVec e) * ENNReal.ofReal (C / t) +
        ENNReal.ofReal (C * r * ((d : ℝ) * t) ^ (1 / 2 - 1 / p) * K)) := by
  obtain ⟨p, K, L, hp, hK, hL, hm⟩ := affine_dirichlet_deviation_meyers hd hΛ
  obtain ⟨C, hC, hr⟩ := affine_deviations_vectorHatNegativeSobolevNorm_half_ball_le_dimension
    (by omega : 0 < d)
  refine ⟨p, C, max K L, hp, hC, le_trans hK (le_max_left _ _), ?_⟩
  intro r t hr0 ht ht1 a e he A hsymm hA u g hu hdiv
  obtain ⟨hg, hf, hgb, hfb⟩ := hm r hr0 a e he A hsymm hA u g hu hdiv
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hp.le
  obtain ⟨hg', hf'⟩ := hr hr0 ht ht1 g a A e hp2 hg hf
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] at hg' hf'
  have hcoef : 0 ≤ C * r * ((d : ℝ) * t) ^ (1 / 2 - 1 / p) := by positivity
  constructor
  · refine hg'.trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul hcoef]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hgb.trans (le_max_left _ _)) hcoef)
  · refine hf'.trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul hcoef]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (hfb.trans (le_max_right _ _)) hcoef)

end QSH
