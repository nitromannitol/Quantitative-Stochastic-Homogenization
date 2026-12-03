import QuantitativeStochasticHomogenization.AppB.TheoremB8
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrector

/-!
# Normalized bounds for flux-corrector gradients

A bound for each unnormalized coordinate `L²` norm controls the normalized vector
root mean square. The constant depends only on the dimension on the unit ball.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Coordinate `L²` bounds control the normalized vector root mean square on a set of
finite positive volume. -/
theorem vectorRms_le_of_eLpNorm_coord_le {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {g : Vec d → Vec d} {W : ℝ} (hW : 0 ≤ W)
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U))
    (hbound : ∀ i, eLpNorm (fun x => g x i) 2 (volume.restrict U) ≤ ENNReal.ofReal W) :
    vectorRms volume U g ≤ ((volume U).toReal ^ (1 / 2 : ℝ))⁻¹ * ((d : ℝ) * W) := by
  have hsum : eLpNorm (fun x => euclideanNorm (g x)) 2 (volume.restrict U) ≤
      ∑ i : Fin d, eLpNorm (fun x => g x i) 2 (volume.restrict U) :=
    eLpNorm_euclideanNorm_le_sum one_le_two (memLp_pi_iff.mpr hg).aestronglyMeasurable
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => (hg i).eLpNorm_ne_top) hsum
  rw [ENNReal.toReal_sum fun i _ => (hg i).eLpNorm_ne_top] at hreal
  have hcoords : ∑ i : Fin d, (eLpNorm (fun x => g x i) 2 (volume.restrict U)).toReal ≤
      (d : ℝ) * W := by
    calc
      _ ≤ ∑ _i : Fin d, W := Finset.sum_le_sum fun i _ => by
        simpa only [ENNReal.toReal_ofReal hW] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound i)
      _ = (d : ℝ) * W := by simp
  have hnorm : vectorRms volume U g =
      ((volume U).toReal ^ (1 / 2 : ℝ))⁻¹ *
        (eLpNorm (fun x => euclideanNorm (g x)) 2 (volume.restrict U)).toReal := by
    have h := congrArg ENNReal.toReal (eLpMeanNormOn_two_euclideanNorm_eq hU0 hg)
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hUt.lt_top,
      ENNReal.toReal_mul, ENNReal.inv_rpow, ENNReal.toReal_inv, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (show 0 ≤ vectorRms volume U g from Real.sqrt_nonneg _)] at h
    norm_num [PDE.eLpNormOn, PDE.volumeOn] at h
    exact h.symm
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (hreal.trans hcoords)
    (inv_nonneg.mpr (Real.rpow_nonneg ENNReal.toReal_nonneg _))

/-- The dimension-dependent constant in the unit-ball comparison. -/
def unitBallVectorRmsConstant (d : ℕ) : ℝ :=
  ((volume (ball (0 : Vec d) 1)).toReal ^ (1 / 2 : ℝ))⁻¹ * d

/-- The unit-ball comparison constant is positive in positive dimension. -/
theorem unitBallVectorRmsConstant_pos (hd : 0 < d) : 0 < unitBallVectorRmsConstant d := by
  unfold unitBallVectorRmsConstant
  have hv : 0 < (volume (ball (0 : Vec d) 1)).toReal :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 (by norm_num)) (volume_ball_ne_top' 0 1)
  exact mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hv _)) (by exact_mod_cast hd)

/-- Coordinate bounds on the unit ball control the vector root mean square. -/
theorem vectorRms_unitBall_le_of_eLpNorm_coord_le {g : Vec d → Vec d} {W : ℝ}
    (hW : 0 ≤ W) (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 1)))
    (hbound : ∀ i, eLpNorm (fun x => g x i) 2 (volume.restrict (ball 0 1)) ≤
      ENNReal.ofReal W) :
    vectorRms volume (ball 0 1) g ≤ unitBallVectorRmsConstant d * W := by
  simpa only [unitBallVectorRmsConstant, mul_assoc] using
    vectorRms_le_of_eLpNorm_coord_le (volume_ball_ne_zero' 0 (by norm_num))
      (volume_ball_ne_top' 0 1) hW hg hbound

/-- The unit-ball estimate applies to any square-integrable flux-corrector gradient. -/
theorem FluxCorrector.vectorRms_grad_unitBall_le {K : ℝ}
    {P : Measure (CoefficientField d K)} {e : Vec d} {φ : Corrector P e}
    (σ : FluxCorrector φ) (a : CoefficientField d K) (j k : Fin d) {W : ℝ}
    (hW : 0 ≤ W) (hlocal : MemLp (σ.grad a j k) 2 (volume.restrict (ball 0 1)))
    (hbound : ∀ i, eLpNorm (fun x => σ.grad a j k x i) 2
      (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal W) :
    vectorRms volume (ball 0 1) (σ.grad a j k) ≤ unitBallVectorRmsConstant d * W :=
  vectorRms_unitBall_le_of_eLpNorm_coord_le hW (fun i => hlocal.eval i) hbound

end QSH
