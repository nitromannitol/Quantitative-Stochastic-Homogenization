import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletMeyers
import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletPhysicalScale

/-!
# Meyers estimate on physical balls

Affine Dirichlet solutions have a uniform normalized higher-integrability bound
on every ball centered at the origin.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The global Meyers estimate for affine Dirichlet data is uniform in the radius. -/
theorem affine_dirichlet_meyers_physicalBall (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ p C : ℝ, 2 < p ∧ 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      ∀ (a : CoefficientField d Λ) (e : Vec d), euclideanNorm e = 1 →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H01 (ball 0 r) (fun x => u x - dot e x) (fun x => g x - e) →
      HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      MemLp (fun x => euclideanNorm (g x)) (ENNReal.ofReal p) (volume.restrict (ball 0 r)) ∧
        PDE.eLpMeanNormOn (ball 0 r) (ENNReal.ofReal p)
          (fun x => euclideanNorm (g x)) ≤ ENNReal.ofReal C := by
  obtain ⟨p, C, hp, hC, hM⟩ := affine_dirichlet_meyers_referenceBall hd hΛ
  refine ⟨p, C, hp, hC, fun r hr a e he u g hu hdiv => ?_⟩
  let R : ℝ := 2 * r
  have hR : 0 < R := by dsimp [R]; positivity
  have hball : R • ball (0 : Vec d) (1 / 2) = ball 0 r := by
    rw [smul_ball_zero hR]
    congr 1
    dsimp [R]
    ring
  obtain ⟨hu', hdiv'⟩ := affine_dirichlet_pullback hr a e u g hu hdiv
  have hdiv'' : HasWeakDivergence (ball 0 (1 / 2))
      (fun y => ((rescaledCoefficientField a (inv_ne_zero hR.ne')) y).mulVec (g (R • y)))
      (fun _ => 0) := by
    simpa only [rescaledCoefficientField_apply, inv_inv] using hdiv'
  obtain ⟨hmem, hbound⟩ := hM (rescaledCoefficientField a (inv_ne_zero hR.ne')) e he
    (fun y => R⁻¹ * u (R • y)) (fun y => g (R • y)) hu' hdiv''
  have hnorm := PDE.eLpMeanNormOn_comp_inv_smul_smul_set hR
    (ball (0 : Vec d) (1 / 2)) (ENNReal.ofReal p)
    (fun y => euclideanNorm (g (R • y))) (hmem.aestronglyMeasurable.smul_measure _)
  rw [hball] at hnorm
  simp only [smul_inv_smul₀ hR.ne'] at hnorm
  have hbound' : PDE.eLpMeanNormOn (ball 0 r) (ENNReal.ofReal p)
      (fun x => euclideanNorm (g x)) ≤ ENNReal.ofReal C := hnorm.le.trans hbound
  exact ⟨memLp_of_eLpMeanNormOn_ne_top (volume_ball_pos_of_pos 0 hr).ne'
    (volume_ball_ne_top_of_pos 0 hr) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound'), hbound'⟩

end QSH
