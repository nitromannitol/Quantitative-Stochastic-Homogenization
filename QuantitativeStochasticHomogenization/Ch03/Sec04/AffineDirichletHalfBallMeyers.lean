import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletPhysicalMeyers

/-!
# Higher integrability on the physical half ball

The normalized gradient estimate for affine Dirichlet solutions restricts uniformly
from a ball to its concentric half ball.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The affine Dirichlet Meyers bound on a concentric half ball. -/
theorem affine_dirichlet_meyers_physicalHalfBall (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ p C : ℝ, 2 < p ∧ 0 ≤ C ∧ ∀ r : ℝ, 0 < r →
      ∀ (a : CoefficientField d Λ) (e : Vec d), euclideanNorm e = 1 →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H01 (ball 0 r) (fun x => u x - dot e x) (fun x => g x - e) →
      HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      MemLp (fun x => euclideanNorm (g x)) (ENNReal.ofReal p)
          (volume.restrict (ball 0 (r / 2))) ∧
        PDE.eLpMeanNormOn (ball 0 (r / 2)) (ENNReal.ofReal p)
          (fun x => euclideanNorm (g x)) ≤ ENNReal.ofReal C := by
  obtain ⟨p, C, hp, hC, hM⟩ := affine_dirichlet_meyers_physicalBall hd hΛ
  refine ⟨p, (2 : ℝ) ^ d * C, hp, mul_nonneg (by positivity) hC, ?_⟩
  intro r hr a e he u g hu hdiv
  obtain ⟨hm, hb⟩ := hM r hr a e he u g hu hdiv
  have hsub : ball (0 : Vec d) (r / 2) ⊆ ball 0 r :=
    fun x hx => lt_of_lt_of_le hx (show r / 2 ≤ r by linarith)
  have hvol : volume (ball (0 : Vec d) r) =
      ENNReal.ofReal ((2 : ℝ) ^ d) * volume (ball (0 : Vec d) (r / 2)) := by
    have h := volume_ball_mul_eq (0 : Vec d) 0 (ρ := r / 2) (k := 2)
      (by positivity) (by norm_num)
    simpa only [show (2 : ℝ) * (r / 2) = r by ring] using h
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨hm.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
  calc PDE.eLpMeanNormOn (ball (0 : Vec d) (r / 2)) (ENNReal.ofReal p)
        (fun x => euclideanNorm (g x)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ d) *
        PDE.eLpMeanNormOn (ball 0 r) (ENNReal.ofReal p) (fun x => euclideanNorm (g x)) :=
      eLpMeanNormOn_le_of_volume_le hsub (volume_ball_ne_zero' 0 (by positivity))
        (volume_ball_ne_top' 0 r) (by exact one_le_pow₀ (by norm_num)) hvol.le hp1 _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d) * ENNReal.ofReal C := by gcongr
    _ = ENNReal.ofReal ((2 : ℝ) ^ d * C) := by rw [ENNReal.ofReal_mul (by positivity)]

end QSH
