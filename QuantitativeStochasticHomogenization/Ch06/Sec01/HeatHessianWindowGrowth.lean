import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianAbsoluteAverage
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianTruncationBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPairingUniform

/-!
# Polynomial growth of truncated heat Hessians

A uniform RMS bound on the input and a large-scale pairing bound yield a
polynomial bound on the truncated Hessian window at every radius.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Uniform local input energy and large-scale pairing control the growth of every truncation. -/
theorem exists_eLpNorm_heatHessianWindow_poly_bound {f : Vec d → ℝ}
    (hfm : Measurable f) (hf : HasGaussianMoments f)
    (hlocal : ∀ R, MemLp f 2 (volume.restrict (ball 0 R)))
    {U R₀ A κ : ℝ} (hU : 0 ≤ U) (hR₀ : 1 ≤ R₀) (hA : 0 ≤ A) (hκ : 0 < κ)
    (henergy : ∀ R : ℝ, 1 ≤ R → eLpNorm f 2 (volume.restrict (ball 0 R)) ≤
      volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) * ENNReal.ofReal U)
    (hpair : HasScalePairingBound f R₀ A κ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 1 ≤ R → ∀ {ε T : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ T →
      ∀ i j : Fin d, eLpNorm (heatHessianWindow ε T i j f) 2 (volume.restrict (ball 0 R)) ≤
        volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) * ENNReal.ofReal (D * R ^ (d + 2)) := by
  obtain ⟨C₀, C, hC₀, hC, hwindow⟩ :=
    exists_eLpNorm_heatHessianWindow_ball_truncation_le_of_one_le d
  obtain ⟨G, hG, hgauss⟩ := gaussian_absolute_average_le_of_le_radius d
  let N : ℝ := 2 * (2 : ℝ) ^ d * U
  let D := N + C₀ * (G * U) + C * (G * U) * R₀ ^ 2 + C / κ * A
  have hN : 0 ≤ N := by dsimp [N]; positivity
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro R hR ε T hε hε₁ hT i j
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let L := max R₀ R
  have hL₁ : 1 ≤ L := hR₀.trans (le_max_left _ _)
  have hLpos : 0 < L := zero_lt_one.trans_le hL₁
  have hL : L ≤ R₀ * R := max_le (le_mul_of_one_le_right (by linarith) hR)
    (le_mul_of_one_le_left (by linarith) hR₀)
  have hlog : Real.log (L ^ 2) ≤ R₀ ^ 2 * R ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < L ^ 2 by positivity)
    have hsq := pow_le_pow_left₀ hLpos.le hL 2
    rw [mul_pow] at hsq
    linarith
  have hpair' := hpair.mono (zero_lt_one.trans_le hR₀) (le_max_left R₀ R) hA le_rfl hκ.le
  let B := G * R ^ d * U
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hg (t : ℝ) (ht : 1 ≤ t) := hgauss f hfm U hU henergy t R ht hR
  have hh := hwindow R hR hfm (hlocal (R + 1)) hf hB hB (le_max_right R₀ R) hA hκ
    (hg 4 (by norm_num)) (fun t ht x hx => hg (2 * t) (by linarith [ht.1]) x
      (le_of_lt (by simpa [ball] using hx))) hpair' hε hε₁ hT i j
  let V := volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ)
  have hnear : 2 * eLpNorm f 2 (volume.restrict (ball 0 (R + 1))) ≤
      ENNReal.ofReal N * V := by
    have hvol : volume (ball (0 : Vec d) (R + 1)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ d) * volume (ball (0 : Vec d) R) := by
      rw [← volume_ball_zero_mul (d := d) (show (0 : ℝ) < 2 by norm_num)]
      exact measure_mono fun y (hy : euclideanNorm (y - 0) < R + 1) =>
        (hy.trans_le (by linarith) : euclideanNorm (y - 0) < 2 * R)
    have hp : ENNReal.ofReal ((2 : ℝ) ^ d) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal ((2 : ℝ) ^ d) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by norm_num))
    have hVr := ENNReal.rpow_le_rpow hvol (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ (1 / 2 : ℝ) by norm_num)] at hVr
    calc
      _ ≤ 2 * (volume (ball (0 : Vec d) (R + 1)) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) :=
        mul_le_mul_right (henergy (R + 1) (by linarith)) _
      _ ≤ 2 * ((ENNReal.ofReal ((2 : ℝ) ^ d) * V) * ENNReal.ofReal U) :=
        mul_le_mul_right (mul_le_mul_left (hVr.trans (mul_le_mul_left hp _)) _) _
      _ = _ := by
        dsimp only [N]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat]
        ac_rfl
  have hCp : 0 ≤ C * B * Real.log (L ^ 2) :=
    mul_nonneg (mul_nonneg hC hB) (Real.log_nonneg (by nlinarith))
  have hb : C * B * Real.log (L ^ 2) ≤ (C * (G * U) * R₀ ^ 2) * R ^ (d + 2) := by
    calc _ ≤ C * B * (R₀ ^ 2 * R ^ 2) := mul_le_mul_of_nonneg_left hlog (mul_nonneg hC hB)
      _ = _ := by dsimp [B]; rw [pow_add]; ring
  have hpow : 1 ≤ R ^ (d + 2) := one_le_pow₀ hR
  have hpow' : R ^ d ≤ R ^ (d + 2) := by
    rw [pow_add]
    exact le_mul_of_one_le_right (pow_nonneg hRpos.le _) (one_le_pow₀ hR)
  have hscale : N + C₀ * B + C * B * Real.log (L ^ 2) + C / κ * A ≤ D * R ^ (d + 2) := by
    have h₁ := le_mul_of_one_le_right hN hpow
    have h₂ : C₀ * B ≤ (C₀ * (G * U)) * R ^ (d + 2) := by
      calc _ = (C₀ * (G * U)) * R ^ d := by dsimp [B]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow' (by positivity)
    have h₄ := le_mul_of_one_le_right (show 0 ≤ C / κ * A by positivity) hpow
    dsimp only [D]
    linarith only [h₁, h₂, hb, h₄]
  refine hh.trans ((add_le_add_right (add_le_add_right (add_le_add_right hnear _) _) _).trans ?_)
  change ENNReal.ofReal N * V + ENNReal.ofReal (C₀ * B) * V +
    ENNReal.ofReal (C * B * Real.log (L ^ 2)) * V + ENNReal.ofReal (C / κ * A) * V ≤ _
  rw [← add_mul, ← add_mul, ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hCp,
    ← ENNReal.ofReal_add (by positivity) (by positivity), mul_comm V]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hscale) _

end QSH
