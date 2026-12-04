import QuantitativeStochasticHomogenization.Ch03.Sec04.NegativeTwoNormRestriction
import QuantitativeStochasticHomogenization.Ch03.Sec04.NegativeTwoNormEnergyError
import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineCorrectorEnergyDifference

/-!
# Transfer of the affine energy estimate

The energy difference is controlled by the gradient comparison on the half ball.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The half-ball volume factor in the endpoint norm is quadratic in the radius. -/
theorem half_ball_volume_rpow (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    (volume (ball (0 : Vec d) (r / 2))).toReal ^ ((2 : ℝ) / d) =
      (r / 2) ^ 2 * (volume (ball (0 : Vec d) 1)).toReal ^ ((2 : ℝ) / d) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  change (volume.real (ball (0 : Vec d) (r / 2))) ^ ((2 : ℝ) / d) = _
  rw [volume_real_euclideanBall (r / 2) (by positivity),
    Real.mul_rpow (by positivity) (le_of_lt (ball_volume_pos_finite d 1 one_pos)),
    ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity : 0 ≤ r / 2)]
  have he : (d : ℝ) * ((2 : ℝ) / d) = 2 := by field_simp
  rw [he, Real.rpow_two]
  rfl

/-- Transfer an affine quadratic energy estimate to a corrected gradient on the half ball. -/
theorem negativeSobolevTwoNorm_corrector_energy_le (hd : 0 < d) {r : ℝ} (hr : 0 < r)
    (a : CoefficientField d Λ) (hΛ : 1 ≤ Λ) (g G : Vec d → Vec d) (e : Vec d)
    (A : Mat d)
    (hg : MemLp g 2 (volume.restrict (ball 0 (r / 2))))
    (hG : MemLp (fun x => e + G x) 2 (volume.restrict (ball 0 (r / 2))))
    (haff : LocallyIntegrableOn (fun x => (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)))
      (ball 0 r) volume) :
    negativeSobolevTwoNorm 1 (ball 0 (r / 2)) (fun x =>
      (1 / 2 : ℝ) * dot (e + G x) ((a x).mulVec (e + G x)) -
        (1 / 2 : ℝ) * dot e (A.mulVec e)) ≤
    (2 : ℝ≥0∞) ^ d * negativeSobolevTwoNorm 1 (ball 0 r) (fun x =>
      (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) -
        (1 / 2 : ℝ) * dot e (A.mulVec e)) +
      ENNReal.ofReal (((r / 2) ^ 2 *
        (volume (ball (0 : Vec d) 1)).toReal ^ ((2 : ℝ) / d)) *
        (Λ / 2 * vectorRms volume (ball 0 (r / 2)) (fun x => g x - (e + G x)) *
          (vectorRms volume (ball 0 (r / 2)) g +
            vectorRms volume (ball 0 (r / 2)) (fun x => e + G x)))) := by
  let U : Set (Vec d) := ball 0 (r / 2)
  let f : Vec d → ℝ := fun x => (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) -
    (1 / 2 : ℝ) * dot e (A.mulVec e)
  let k : Vec d → ℝ := fun x => (1 / 2 : ℝ) * dot (e + G x) ((a x).mulVec (e + G x)) -
    (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x))
  have hU0 : volume U ≠ 0 := by
    intro hz
    have hp := ball_volume_pos_finite d (r / 2) (by positivity)
    change 0 < (volume U).toReal at hp
    rw [hz, ENNReal.toReal_zero] at hp
    exact lt_irrefl _ hp
  have hUt : volume U ≠ ⊤ := (volume_ball_lt_top _ _).ne
  have hf : LocallyIntegrableOn f (ball 0 r) volume :=
    haff.sub (continuous_const.locallyIntegrable.locallyIntegrableOn _)
  have hsub : U ⊆ ball 0 r := by
    intro x hx
    change euclideanNorm (x - 0) < r / 2 at hx
    change euclideanNorm (x - 0) < r
    linarith
  have hk : Integrable k (volume.restrict U) := integrable_energy_difference a hG hg
  have hfin := eLpMeanNormOn_ne_top_of_memLp hU0 hUt (memLp_one_iff_integrable.mpr hk)
  have hrms : vectorRms volume U (fun x => (e + G x) - g x) =
      vectorRms volume U (fun x => g x - (e + G x)) := by
    have heq : (fun x => euclideanSq ((e + G x) - g x)) =
        (fun x => euclideanSq (g x - (e + G x))) :=
      funext fun x => euclideanSq_sub_comm _ _
    simp only [vectorRms, heq]
  have henergy := eLpMeanNormOn_energy_difference_le a hΛ hU0 hUt hG hg
  rw [hrms] at henergy
  have hnorm := negativeSobolevTwoNorm_one_le hU0 hUt hk
  have hscale : 0 ≤ (volume U).toReal ^ ((2 : ℝ) / d) := by positivity
  have herror : negativeSobolevTwoNorm 1 U k ≤
      ENNReal.ofReal ((volume U).toReal ^ ((2 : ℝ) / d) *
        (Λ / 2 * vectorRms volume U (fun x => g x - (e + G x)) *
          (vectorRms volume U (fun x => e + G x) + vectorRms volume U g))) := by
    calc
      _ ≤ ENNReal.ofReal ((volume U).toReal ^ ((2 : ℝ) / d)) * PDE.eLpMeanNormOn U 1 k := hnorm
      _ = ENNReal.ofReal ((volume U).toReal ^ ((2 : ℝ) / d) *
          (PDE.eLpMeanNormOn U 1 k).toReal) := by
        rw [ENNReal.ofReal_mul hscale, ENNReal.ofReal_toReal hfin]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left henergy hscale)
  have hsplit : (fun x => (1 / 2 : ℝ) * dot (e + G x) ((a x).mulVec (e + G x)) -
      (1 / 2 : ℝ) * dot e (A.mulVec e)) = fun x => f x + k x := by
    funext x
    dsimp [f, k]
    ring
  rw [hsplit]
  calc
    _ ≤ negativeSobolevTwoNorm 1 U f + negativeSobolevTwoNorm 1 U k :=
      negativeSobolevTwoNorm_add_le 1 (hf.mono_set hsub) (IntegrableOn.locallyIntegrableOn (show IntegrableOn k U volume from hk))
    _ ≤ (2 : ℝ≥0∞) ^ d * negativeSobolevTwoNorm 1 (ball 0 r) f +
        ENNReal.ofReal ((volume U).toReal ^ ((2 : ℝ) / d) *
        (Λ / 2 * vectorRms volume U (fun x => g x - (e + G x)) *
          (vectorRms volume U (fun x => e + G x) + vectorRms volume U g))) :=
      add_le_add (negativeSobolevTwoNorm_half_ball_le hr f hf) herror
    _ = _ := by rw [half_ball_volume_rpow hd hr, add_comm (vectorRms volume U _)]

end QSH
