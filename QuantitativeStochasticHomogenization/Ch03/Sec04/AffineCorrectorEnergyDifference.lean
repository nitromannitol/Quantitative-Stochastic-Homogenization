import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition115
import QuantitativeStochasticHomogenization.Ch04.Sec03.AveragesFromEnergy

/-!
# Differences of elliptic energy densities

A normalized L¹ estimate for the difference of two quadratic energy densities.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The difference of two square-integrable elliptic energies is integrable. -/
theorem integrable_energy_difference (a : CoefficientField d Λ) {U : Set (Vec d)}
    {G H : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U))
    (hH : MemLp H 2 (volume.restrict U)) :
    Integrable (fun x => (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) -
      (1 / 2 : ℝ) * dot (H x) ((a x).mulVec (H x))) (volume.restrict U) :=
  ((integrable_dot_mulVec a U hG).const_mul _).sub
    ((integrable_dot_mulVec a U hH).const_mul _)

/-- The normalized L¹ energy difference retains the L² distance between the fields. -/
theorem eLpMeanNormOn_energy_difference_le (a : CoefficientField d Λ) (hΛ : 1 ≤ Λ)
    {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    {G H : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U))
    (hH : MemLp H 2 (volume.restrict U)) :
    (PDE.eLpMeanNormOn U 1 (fun x =>
      (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) -
      (1 / 2 : ℝ) * dot (H x) ((a x).mulVec (H x)))).toReal ≤
      Λ / 2 * vectorRms volume U (fun x => G x - H x) *
        (vectorRms volume U G + vectorRms volume U H) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hD := memLp_two_euclideanNorm (hG.sub hH)
  have hGn := memLp_two_euclideanNorm hG
  have hHn := memLp_two_euclideanNorm hH
  have hS := hGn.add hHn
  have hprod := toReal_eLpMeanNormOn_mul_le (r := 1) hU0 hUt hD hS
  have hadd := toReal_eLpMeanNormOn_add_le hU0 hUt (r := 2) (by norm_num) hGn hHn
  have hpoint (x : Vec d) :
      |(1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) -
        (1 / 2 : ℝ) * dot (H x) ((a x).mulVec (H x))| ≤
      (Λ / 2) * |euclideanNorm (G x - H x) *
        (euclideanNorm (G x) + euclideanNorm (H x))| := by
    have hs := BaseExponent.dot_mulVec_comm (a.symmetric x) (G x) (H x)
    have heq : (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) -
        (1 / 2 : ℝ) * dot (H x) ((a x).mulVec (H x)) =
        (1 / 2 : ℝ) * dot (G x - H x) ((a x).mulVec (G x + H x)) := by
      simp only [Matrix.mulVec_add, dot, Pi.sub_apply, Pi.add_apply, sub_mul, mul_add,
        Finset.sum_sub_distrib, Finset.sum_add_distrib] at hs ⊢
      linarith
    rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hb := BaseExponent.abs_dot_le (G x - H x) ((a x).mulVec (G x + H x))
    have hc := euclideanNorm_coefficient_mulVec_le a hΛ0 x (G x + H x)
    have ht := BaseExponent.euclideanNorm_add_le (G x) (H x)
    have hd := BaseExponent.euclideanNorm_nonneg (G x - H x)
    rw [abs_of_nonneg (mul_nonneg hd (add_nonneg
      (BaseExponent.euclideanNorm_nonneg _) (BaseExponent.euclideanNorm_nonneg _)))]
    nlinarith [mul_nonneg hd (sub_nonneg.mpr hc),
      mul_nonneg (mul_nonneg hΛ0 hd) (sub_nonneg.mpr ht)]
  have hmain := toReal_eLpMeanNormOn_le_mul (r := 1) hU0 hUt (show 0 ≤ Λ / 2 by positivity)
    (integrable_energy_difference a hG hH).aestronglyMeasurable
    (hD.mul hS) hpoint
  have hR (F : Vec d → Vec d) (hF : MemLp F 2 (volume.restrict U)) :
      (PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (F x))).toReal =
        vectorRms volume U F := by
    rw [eLpMeanNormOn_two_euclideanNorm_eq_vectorRms hU0 hF,
      ENNReal.toReal_ofReal (show 0 ≤ vectorRms volume U F from Real.sqrt_nonneg _)]
  rw [hR _ (hG.sub hH)] at hprod
  rw [hR _ hG, hR _ hH] at hadd
  have hD0 : 0 ≤ vectorRms volume U (fun x => G x - H x) := Real.sqrt_nonneg _
  calc
    _ ≤ (Λ / 2) * (PDE.eLpMeanNormOn U 1 (fun x =>
        euclideanNorm ((G x - H x)) * (euclideanNorm (G x) + euclideanNorm (H x)))).toReal := hmain
    _ ≤ (Λ / 2) * (vectorRms volume U (fun x => G x - H x) *
        (PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (G x) + euclideanNorm (H x))).toReal) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ _ := by
      have hm : 0 ≤ Λ / 2 * vectorRms volume U (fun x => G x - H x) :=
        mul_nonneg (by positivity) hD0
      nlinarith [mul_nonneg hm (sub_nonneg.mpr hadd)]

end QSH
