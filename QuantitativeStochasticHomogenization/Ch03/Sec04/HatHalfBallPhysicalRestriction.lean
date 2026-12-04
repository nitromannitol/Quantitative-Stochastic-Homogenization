import QuantitativeStochasticHomogenization.Ch03.Sec04.HatHalfBallRestriction
import QuantitativeStochasticHomogenization.Ch03.Sec04.HalfBallShellCutoff

/-!
# Hatted restriction using physical half-ball cutoffs

A smooth physical cutoff gives a scalar half-ball restriction estimate with an explicit
volume-dependent multiplier.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- The physical cutoff has a dimension-dependent Euclidean gradient bound. -/
theorem exists_halfBall_shell_cutoff_gradient {d : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ t : ℝ, 0 < t → t < 1 →
      ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ ball 0 (r / 2) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
        (∀ x, euclideanNorm (gradient χ x) ≤ (d : ℝ) * C / (r * t)) ∧
        volume.real {x ∈ ball 0 (r / 2) | χ x ≠ 1} ≤
          (d : ℝ) * t * volume.real (ball (0 : Vec d) (r / 2)) := by
  obtain ⟨C, hC, hcut⟩ := exists_halfBall_shell_cutoff (d := d)
  refine ⟨C, hC, fun r hr t ht ht1 => ?_⟩
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχd, hχv⟩ := hcut r hr t ht ht1
  refine ⟨χ, hχ, hχc, hχs, hχ01, ?_, hχv⟩
  intro x
  calc
    euclideanNorm (gradient χ x) ≤ ∑ i, |gradient χ x i| :=
      euclideanNorm_le_sum_abs_apply _
    _ ≤ ∑ _i : Fin d, C / (r * t) := Finset.sum_le_sum fun i _ => hχd i x
    _ = (d : ℝ) * C / (r * t) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- A scalar restriction estimate with a physical cutoff and explicit ball volumes. -/
theorem hatNegativeSobolevNorm_half_ball_le_physical {d : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r t : ℝ}, 0 < r → 0 < t → t < 1 →
      ∀ {p : ℝ≥0∞} {f : Vec d → ℝ}, 2 ≤ p →
      MemLp f p (volume.restrict (ball 0 (r / 2))) →
      hatNegativeSobolevNorm (ball 0 (r / 2)) f ≤
        hatNegativeSobolevNorm (ball 0 r) f * ENNReal.ofReal
          ((2 : ℝ) ^ d * ((1 + ((volume.real (ball (0 : Vec d) r)) ^ ((-1 : ℝ) / d) +
            (d : ℝ) * C / (r * t)) *
            (volume.real (ball (0 : Vec d) (r / 2))) ^ ((1 : ℝ) / d)) /
              Real.sqrt ((2 : ℝ) ^ d))) +
        ENNReal.ofReal ((volume.real (ball (0 : Vec d) (r / 2))) ^ ((1 : ℝ) / d) *
          (((d : ℝ) * t) ^ (1 / 2 - 1 / p.toReal) *
            (PDE.eLpMeanNormOn (ball 0 (r / 2)) p f).toReal)) := by
  obtain ⟨C, hC, hcut⟩ := exists_halfBall_shell_cutoff_gradient (d := d)
  refine ⟨C, hC, ?_⟩
  intro r t hr ht ht1 p f hp hf
  obtain ⟨χ, hχ, hχc, hχs, hχ01, hχd, hχv⟩ := hcut r hr t ht ht1
  exact hatNegativeSobolevNorm_half_ball_le hr ht hχ hχc hχs hχ01
    (by positivity) (fun x _ => hχd x) hp hf hχv

private theorem ball_volume_rpow_scale {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    (volume.real (ball (0 : Vec d) r)) ^ ((1 : ℝ) / d) =
      r * (volume.real (ball (0 : Vec d) 1)) ^ ((1 : ℝ) / d) := by
  have hvol : volume.real (ball (0 : Vec d) r) =
      r ^ d * volume.real (ball (0 : Vec d) 1) := by
    rw [ball_eq_euclideanBall 0 hr, ball_eq_euclideanBall 0 one_pos, measureReal_def,
      measureReal_def]
    exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 hr
  rw [hvol, Real.mul_rpow (pow_nonneg hr.le _) measureReal_nonneg, one_div,
    Real.pow_rpow_inv_natCast hr.le hd.ne']

private theorem ball_volume_neg_rpow_scale {d : ℕ} (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    (volume.real (ball (0 : Vec d) r)) ^ ((-1 : ℝ) / d) =
      r⁻¹ * (volume.real (ball (0 : Vec d) 1)) ^ ((-1 : ℝ) / d) := by
  rw [show ((-1 : ℝ) / d) = -((1 : ℝ) / d) by ring,
    Real.rpow_neg (measureReal_nonneg), ball_volume_rpow_scale hd hr,
    mul_inv_rev, ← Real.rpow_neg (measureReal_nonneg),
    show -((1 : ℝ) / d) = (-1 : ℝ) / d by ring, mul_comm]

/-- The half-ball restriction bound with constants depending only on the dimension. -/
theorem hatNegativeSobolevNorm_half_ball_le_dimension {d : ℕ} (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r t : ℝ}, 0 < r → 0 < t → t < 1 →
      ∀ {p : ℝ≥0∞} {f : Vec d → ℝ}, 2 ≤ p →
      MemLp f p (volume.restrict (ball 0 (r / 2))) →
      hatNegativeSobolevNorm (ball 0 (r / 2)) f ≤
        hatNegativeSobolevNorm (ball 0 r) f * ENNReal.ofReal (C / t) +
        ENNReal.ofReal (C * r * (((d : ℝ) * t) ^ (1 / 2 - 1 / p.toReal) *
          (PDE.eLpMeanNormOn (ball 0 (r / 2)) p f).toReal)) := by
  obtain ⟨K, hK, hphys⟩ := hatNegativeSobolevNorm_half_ball_le_physical (d := d)
  let A : ℝ := (volume.real (ball (0 : Vec d) 1)) ^ ((-1 : ℝ) / d)
  let B : ℝ := (volume.real (ball (0 : Vec d) 1)) ^ ((1 : ℝ) / d)
  let D : ℝ := (d : ℝ) * K
  let P : ℝ := (2 : ℝ) ^ d / Real.sqrt ((2 : ℝ) ^ d)
  have hunit : 0 < volume.real (ball (0 : Vec d) 1) := ball_volume_pos_finite d 1 one_pos
  have hA : 0 ≤ A := (Real.rpow_pos_of_pos hunit _).le
  have hB : 0 ≤ B := (Real.rpow_pos_of_pos hunit _).le
  have hD : 0 ≤ D := mul_nonneg (Nat.cast_nonneg d) hK
  have hP : 0 ≤ P := div_nonneg (by positivity) (Real.sqrt_nonneg _)
  let C : ℝ := P * (1 + (A + D) * B / 2) + B / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r t hr ht ht1 p f hp hf
  have h := hphys hr ht ht1 hp hf
  rw [ball_volume_rpow_scale hd (show 0 < r / 2 by positivity),
    ball_volume_neg_rpow_scale hd hr] at h
  have hsqrt : Real.sqrt ((2 : ℝ) ^ d) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hscale : (2 : ℝ) ^ d * ((1 + (r⁻¹ * A + D / (r * t)) * (r / 2 * B)) /
      Real.sqrt ((2 : ℝ) ^ d)) = P * (1 + A * B / 2 + D * B / (2 * t)) := by
    dsimp [P]
    field_simp [hr.ne', ht.ne', hsqrt]
    ring
  have hfac : (2 : ℝ) ^ d * ((1 + (r⁻¹ * A + D / (r * t)) * (r / 2 * B)) /
      Real.sqrt ((2 : ℝ) ^ d)) ≤ C / t := by
    rw [hscale]
    have htm : 0 ≤ 1 - t := by linarith
    have hz : 0 ≤ (1 - t) * P * (1 + A * B / 2) := by positivity
    calc
      P * (1 + A * B / 2 + D * B / (2 * t)) =
          (P * (t * (1 + A * B / 2) + D * B / 2)) / t := by
            field_simp
      _ ≤ C / t := by
        apply div_le_div_of_nonneg_right _ ht.le
        dsimp [C]
        nlinarith
  have herror : r / 2 * B ≤ C * r := by
    have : B / 2 ≤ C := by
      dsimp [C]
      exact le_add_of_nonneg_left (by positivity)
    nlinarith
  refine h.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hfac) _
  · apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right herror
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) ENNReal.toReal_nonneg)

end QSH
