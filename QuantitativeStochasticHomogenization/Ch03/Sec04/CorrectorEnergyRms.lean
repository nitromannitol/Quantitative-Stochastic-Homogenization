import QuantitativeStochasticHomogenization.Ch01.Sec05.Theorem117
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorDirichletQuantitative
import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletGradientBound

/-!
# Half-ball gradient bounds

The affine minimizer and its comparison with a corrected plane control both
root-mean-square gradients on the half ball.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Restriction to a concentric half ball costs the square root of its volume ratio. -/
theorem vectorRms_half_ball_le {r : ℝ} (hr : 0 < r) (g : Vec d → Vec d)
    (hg : MemLp g 2 (volume.restrict (ball 0 r))) :
    vectorRms volume (ball 0 (r / 2)) g ≤
      Real.sqrt ((2 : ℝ) ^ d) * vectorRms volume (ball 0 r) g := by
  have hsub : ball (0 : Vec d) (r / 2) ⊆ ball 0 r := by
    intro x hx
    change euclideanNorm (x - 0) < r / 2 at hx
    change euclideanNorm (x - 0) < r
    linarith
  have hvol : volume.real (ball (0 : Vec d) r) =
      (2 : ℝ) ^ d * volume.real (ball (0 : Vec d) (r / 2)) := by
    rw [volume_real_euclideanBall r hr, volume_real_euclideanBall (r / 2) (by positivity), div_pow]
    field_simp
  have hv : 0 < volume.real (ball (0 : Vec d) (r / 2)) :=
    ball_volume_pos_finite d (r / 2) (by positivity)
  have hi := setIntegral_mono_set (integrable_euclideanSq_of_memLp hg)
    (Eventually.of_forall fun x => euclideanSq_nonneg (g x)) (Eventually.of_forall hsub)
  have havg : (⨍ x in ball 0 (r / 2), euclideanSq (g x)) ≤
      (2 : ℝ) ^ d * (⨍ x in ball 0 r, euclideanSq (g x)) := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hvol]
    have hp : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp
    exact hi
  unfold vectorRms
  exact (Real.sqrt_le_sqrt havg).trans_eq (Real.sqrt_mul (by positivity) _)

/-- A comparison bound controls the corrected gradient in terms of the affine gradient. -/
theorem corrected_gradient_rms_le {r : ℝ} (hr : 0 < r) (g G : Vec d → Vec d)
    (hg : MemLp g 2 (volume.restrict (ball 0 (r / 2))))
    (hG : MemLp G 2 (volume.restrict (ball 0 (r / 2)))) :
    vectorRms volume (ball 0 (r / 2)) G ≤
      vectorRms volume (ball 0 (r / 2)) (fun x => g x - G x) +
        vectorRms volume (ball 0 (r / 2)) g := by
  have h := TwoScale.vectorRms_le_sub_add (volume_ball_ne_zero' 0 (by positivity : 0 < r / 2))
    (volume_ball_ne_top' 0 (r / 2)) (fun i => hG.eval i) (fun i => hg.eval i)
  have heq : (fun x => euclideanSq (G x - g x)) =
      (fun x => euclideanSq (g x - G x)) := funext fun x => euclideanSq_sub_comm _ _
  simpa only [vectorRms, heq] using h

end QSH
