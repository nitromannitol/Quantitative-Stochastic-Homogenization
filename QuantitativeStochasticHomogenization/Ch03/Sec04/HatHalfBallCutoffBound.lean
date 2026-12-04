import QuantitativeStochasticHomogenization.Ch03.Sec04.HalfBallCutoffH1Bound
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113

/-!
# Hatted negative Sobolev norms of half-ball cutoffs

A smooth cutoff transfers the dual pairing from a half ball to its parent ball.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Multiplication by a smooth cutoff bounds the half-ball hatted norm by the
full-ball hatted norm. -/
theorem hatNegativeSobolevNorm_half_ball_cutoff_le {r K : ℝ} {f χ : Vec d → ℝ}
    (hr : 0 < r) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ ball 0 (r / 2)) (hK : 0 ≤ K)
    (hχ1 : ∀ x ∈ ball (0 : Vec d) (r / 2), |χ x| ≤ 1)
    (hχK : ∀ x ∈ ball (0 : Vec d) (r / 2), euclideanNorm (gradient χ x) ≤ K) :
    hatNegativeSobolevNorm (ball 0 (r / 2)) (fun x => χ x * f x) ≤
      hatNegativeSobolevNorm (ball 0 r) f * ENNReal.ofReal
        ((2 : ℝ) ^ d * ((1 + ((volume.real (ball (0 : Vec d) r)) ^ ((-1 : ℝ) / d) + K) *
          (volume.real (ball (0 : Vec d) (r / 2))) ^ ((1 : ℝ) / d)) /
            Real.sqrt ((2 : ℝ) ^ d))) := by
  let U : Set (Vec d) := ball 0 (r / 2)
  let V : Set (Vec d) := ball 0 r
  let A : ℝ := (volume.real V) ^ ((-1 : ℝ) / d) + K
  let B : ℝ := (volume.real U) ^ ((1 : ℝ) / d)
  let T : ℝ := (1 + A * B) / Real.sqrt ((2 : ℝ) ^ d)
  have hUvol : 0 < volume.real U :=
    ENNReal.toReal_pos (volume_ball_zero_pos (by positivity : 0 < r / 2)).ne'
      (volume_ball_zero_lt_top (r / 2)).ne
  have hB : 0 < B := Real.rpow_pos_of_pos hUvol _
  have hA : 0 ≤ A := add_nonneg (Real.rpow_nonneg measureReal_nonneg _) hK
  have hT : 0 < T := div_pos (by positivity) (Real.sqrt_pos.2 (by positivity))
  have hsub : U ⊆ V := by
    intro x hx
    change euclideanNorm (x - 0) < r / 2 at hx
    change euclideanNorm (x - 0) < r
    linarith
  have hvol : volume.real V = (2 : ℝ) ^ d * volume.real U :=
    volume_real_ball_eq_two_pow_mul_half r hr
  unfold hatNegativeSobolevNorm at ⊢
  refine iSup_le fun w => ?_
  let v := w.1.1
  let G := w.1.2
  have hv : H1 U v G := w.2.1
  have hvn : h1Norm U v G ≤ 1 := w.2.2
  have hn0 : 0 ≤ vectorRms volume U G := Real.sqrt_nonneg _
  have hs0 : 0 ≤ scalarRms volume U v := Real.sqrt_nonneg _
  have hinv : (volume.real U) ^ ((-1 : ℝ) / d) = B⁻¹ := by
    dsimp [B]
    rw [neg_div, Real.rpow_neg hUvol.le]
  change (volume.real U) ^ ((-1 : ℝ) / d) * scalarRms volume U v +
    vectorRms volume U G ≤ 1 at hvn
  rw [hinv] at hvn
  have hs : scalarRms volume U v ≤ B := by
    have h := mul_le_mul_of_nonneg_left hvn hB.le
    have hh : B * (B⁻¹ * scalarRms volume U v) = scalarRms volume U v := by
      rw [← mul_assoc, mul_inv_cancel₀ hB.ne', one_mul]
    nlinarith [mul_nonneg hB.le hn0]
  have hg : vectorRms volume U G ≤ 1 := by
    have : 0 ≤ B⁻¹ * scalarRms volume U v := mul_nonneg (inv_nonneg.mpr hB.le) hs0
    linarith
  have hcut := h01_zero_extend_half_ball_cutoff_h1Norm_le hr hv hχ hχc hχU hK hχ1 hχK
  have hnorm : h1Norm V (U.indicator (fun x => χ x * v x))
      (U.indicator (fun x => χ x • G x + v x • gradient χ x)) ≤ T := by
    apply hcut.2.trans
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact add_le_add hg (mul_le_mul_of_nonneg_left hs hA)
  have hpair := ofReal_abs_setAverage_mul_le (f := f) hcut.1.h1 hT hnorm
  have hint : (∫ x in V, f x * U.indicator (fun x => χ x * v x) x) =
      ∫ x in U, (χ x * f x) * v x := by
    have heq : (fun x => f x * U.indicator (fun x => χ x * v x) x) =
        U.indicator (fun x => (χ x * f x) * v x) := by
      funext x
      by_cases hx : x ∈ U <;> simp [hx, mul_assoc, mul_comm]
    rw [heq, setIntegral_indicator (measurableSet_ball_zero _), inter_eq_right.mpr hsub]
  have havg : (⨍ x in U, (χ x * f x) * v x) =
      (2 : ℝ) ^ d * (⨍ x in V, f x * U.indicator (fun x => χ x * v x) x) := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hint, hvol]
    field_simp
  rw [havg, abs_mul, abs_of_pos (show (0 : ℝ) < (2 : ℝ) ^ d by positivity),
    ENNReal.ofReal_mul (by positivity)]
  calc
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ d) *
        (hatNegativeSobolevNorm V f * ENNReal.ofReal T) := mul_le_mul' le_rfl hpair
    _ = hatNegativeSobolevNorm V f * ENNReal.ofReal ((2 : ℝ) ^ d * T) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      ac_rfl

end QSH
