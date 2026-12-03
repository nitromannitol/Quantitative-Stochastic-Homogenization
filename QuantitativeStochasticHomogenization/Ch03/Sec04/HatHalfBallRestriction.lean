import QuantitativeStochasticHomogenization.Ch03.Sec04.HatHalfBallCutoffBound
import QuantitativeStochasticHomogenization.Ch03.Sec04.NormalizedHalfBallShell
import QuantitativeStochasticHomogenization.Ch02.Sec03.HatNormAlgebra

/-!
# Hatted restriction to a half ball

A cutoff and its shell complement bound the hatted norm on a half ball.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- The half-ball hatted norm is controlled by the full-ball hatted norm and the
normalized `Lᵖ` norm on the cutoff shell. -/
theorem hatNegativeSobolevNorm_half_ball_le {d : ℕ} {r t K : ℝ} {f η : Vec d → ℝ}
    (hr : 0 < r) (ht : 0 < t) (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ ball 0 (r / 2))
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hK : 0 ≤ K)
    (hηK : ∀ x ∈ ball (0 : Vec d) (r / 2), euclideanNorm (gradient η x) ≤ K)
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hf : MemLp f p (volume.restrict (ball 0 (r / 2))))
    (hs : volume.real {x ∈ ball (0 : Vec d) (r / 2) | η x ≠ 1} ≤
      (d : ℝ) * t * volume.real (ball (0 : Vec d) (r / 2))) :
    hatNegativeSobolevNorm (ball 0 (r / 2)) f ≤
      hatNegativeSobolevNorm (ball 0 r) f * ENNReal.ofReal
        ((2 : ℝ) ^ d * ((1 + ((volume.real (ball (0 : Vec d) r)) ^ ((-1 : ℝ) / d) + K) *
          (volume.real (ball (0 : Vec d) (r / 2))) ^ ((1 : ℝ) / d)) /
            Real.sqrt ((2 : ℝ) ^ d))) +
      ENNReal.ofReal ((volume.real (ball (0 : Vec d) (r / 2))) ^ ((1 : ℝ) / d) *
        (((d : ℝ) * t) ^ (1 / 2 - 1 / p.toReal) *
          (PDE.eLpMeanNormOn (ball 0 (r / 2)) p f).toReal)) := by
  let U : Set (Vec d) := ball 0 (r / 2)
  have hU0 : volume U ≠ 0 := (volume_ball_pos 0 (by positivity : 0 < r / 2)).ne'
  have hUt : volume U ≠ ⊤ := (volume_ball_lt_top 0 (r / 2)).ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hf₂ : MemLp f 2 (volume.restrict U) := hf.mono_exponent hp
  have hcut : MemLp (fun x => η x * f x) 2 (volume.restrict U) := by
    apply memLp_mul_of_ae_abs_le hη.continuous.aestronglyMeasurable hf₂ zero_le_one
    exact Filter.Eventually.of_forall fun x => by rw [abs_of_nonneg (hη01 x).1]; exact (hη01 x).2
  obtain ⟨hcomp, _, _, hshell⟩ :=
    TwoScale.normalized_half_ball_cutoff_complement hr ht hη.continuous hη01 hp hf hs
  have hrms : scalarRms volume U (fun x => (1 - η x) * f x) ≤
      ((d : ℝ) * t) ^ (1 / 2 - 1 / p.toReal) * (PDE.eLpMeanNormOn U p f).toReal := by
    rw [eLpMeanNormOn_two_eq_ofReal_scalarRms hU0 hcomp,
      ENNReal.toReal_ofReal (show 0 ≤ scalarRms volume U (fun x => (1 - η x) * f x) from
        Real.sqrt_nonneg _)] at hshell
    exact hshell
  have heq : f = (fun x => η x * f x + (1 - η x) * f x) := by
    funext x
    ring
  calc
    hatNegativeSobolevNorm U f =
        hatNegativeSobolevNorm U (fun x => η x * f x + (1 - η x) * f x) :=
      congrArg (hatNegativeSobolevNorm U) heq
    _ ≤ hatNegativeSobolevNorm U (fun x => η x * f x) +
        hatNegativeSobolevNorm U (fun x => (1 - η x) * f x) :=
      hatNegativeSobolevNorm_add_le hcut hcomp
    _ ≤ _ := add_le_add
      (hatNegativeSobolevNorm_half_ball_cutoff_le hr hη hηc hηU hK
        (fun x _ => by rw [abs_of_nonneg (hη01 x).1]; exact (hη01 x).2) hηK)
      ((hatNegativeSobolevNorm_le_rms hU0 hUt hcomp).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrms
          (Real.rpow_nonneg measureReal_nonneg _))))

end QSH
