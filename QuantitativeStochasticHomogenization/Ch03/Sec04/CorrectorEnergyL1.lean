import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEndpointEnergyIntegrability
import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineCorrectorEnergyDifference

/-!
# Normalized integrable bound for corrector energy

Ellipticity bounds the normalized energy deviation by the corrected-gradient
mean square and the homogenized energy of the slope.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- The energy deviation is bounded by the actual corrected-gradient mean square. -/
theorem corrector_energy_l1_le {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {r : ℝ} (hr : 0 < r) (e : Vec d) (he : euclideanNorm e = 1)
    (G : Vec d → Vec d) (hG : MemLp G 2 (volume.restrict (ball 0 r))) :
    (PDE.eLpMeanNormOn (ball 0 r) 1 (fun x =>
      (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) -
        (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e))).toReal ≤
      Λ / 2 * (vectorRms volume (ball 0 r) G ^ 2 + 1) := by
  let U := ball (0 : Vec d) r
  have hU0 : volume U ≠ 0 := volume_ball_ne_zero' 0 hr
  have hUt : volume U ≠ ⊤ := volume_ball_ne_top' 0 r
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  let : IsProbabilityMeasure (PDE.normalizedVolumeOn U) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hU0)
      (lt_top_iff_ne_top.2 hUt)
  let k : ℝ := (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)
  have hk : 0 ≤ k := by
    dsimp [k]
    have h := (homogenizedMatrix_dot_bounds hP (by linarith) e).1
    positivity
  have hkbound : k ≤ Λ / 2 := by
    have h := (homogenizedMatrix_dot_bounds hP (by linarith) e).2
    have he' : euclideanSq e = 1 := by
      have hh : euclideanNorm e ^ 2 = euclideanSq e := Real.sq_sqrt (euclideanSq_nonneg e)
      rw [he] at hh
      linarith
    rw [he'] at h
    dsimp [k]
    linarith
  have hzero : vectorRms volume U (fun _ : Vec d => (0 : Vec d)) = 0 := by
    simp [vectorRms, euclideanSq, dot]
  have henergy := eLpMeanNormOn_energy_difference_le a hΛ hU0 hUt hG
    (memLp_const (0 : Vec d))
  have hdot : dot (0 : Vec d) 0 = 0 := by simp [dot]
  have henergy' : (PDE.eLpMeanNormOn U 1 (fun x =>
      (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)))).toReal ≤
      Λ / 2 * vectorRms volume U G ^ 2 := by
    simpa only [Matrix.mulVec_zero, hdot, mul_zero, sub_zero, hzero, add_zero,
      pow_two, mul_assoc] using henergy
  have hI := (integrable_dot_mulVec a U hG).const_mul (1 / 2 : ℝ)
  have hsum := toReal_eLpMeanNormOn_add_le hU0 hUt (r := 1) (by norm_num)
    (memLp_one_iff_integrable.mpr hI) (memLp_const (-k))
  have hconst : (PDE.eLpMeanNormOn U 1 (fun _ : Vec d => -k)).toReal = k := by
    rw [PDE.eLpMeanNormOn, eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _),
      measure_univ]
    simp [abs_of_nonneg hk]
  rw [hconst] at hsum
  change (PDE.eLpMeanNormOn U 1 (fun x =>
      (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) - k)).toReal ≤ _
  have hsum' : (PDE.eLpMeanNormOn U 1 (fun x =>
      (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) - k)).toReal ≤
      (PDE.eLpMeanNormOn U 1 (fun x =>
        (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)))).toReal + k := by
    simpa only [sub_eq_add_neg] using hsum
  nlinarith

end QSH
