import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxHessianBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.NegativeSobolevBallComparison
import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorStageB
import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorFrac

/-!
# The `O_{2+δ}` branch of (6.11)

Lemma 6.1, the `O_{2+δ}` branch of (6.11) (AKM 15426-15433) by Theorem 4.24 at `α = 1` (`d ≥ 3`)
and `α = 3/4` (`d = 2`).

* `exists_negativeSobolevCorrectorRate_below`: `d ≥ 3`, Theorem 4.24 at `α = m = 1 < d/2`
  (`negativeSobolevCorrectorBelow_holds`), the rate `O_{2+δ}(C ε)` in `H̲^{-1}(B₁)`;
* `exists_negativeSobolevCorrectorRate_threeQuarters`: Theorem 4.24 at `α = 3/4`
  (`negativeSobolevCorrectorFracBelow_holds`, norm (B.4) of `W^{-3/4,2}(B₁)`) and the comparison
  `negativeIntegerSobolevNorm_one_le_negativeSobolevNormBall`, the rate `O_{2+δ}(C ε^{3/4})` in
  `H̲^{-1}(B₁)`;
* `exists_corrector_flux_strong_heatHessian_bound`: the filled gap between (4.126) and (6.11)
  (`exists_corrector_flux_heatHessian_bound_of_rate`, `m = 1`) and `t^{-1-α/2} ≤ t^{-1-1/4}` for
  `t ≥ 1`.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **`d ≥ 3`: Theorem 4.24 at `α = m = 1 < d/2`** (`negativeSobolevCorrectorBelow_holds`): the
rate `O_{2+δ}(C ε)` in the normalized `H^{-1}(B₁)` norm (0.29). -/
theorem exists_negativeSobolevCorrectorRate_below (d : ℕ) (hd : 3 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ NegativeSobolevCorrectorRate d K 1 (2 + δ) 1 C := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨δ, C, hδ, hC, hB⟩ :=
    negativeSobolevCorrectorBelow_holds d (by omega) K hK 1 one_pos (by push_cast; linarith)
  refine ⟨δ, C, hδ, hC, fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := hB P hP
  refine ⟨S, fun e he ε hε hε₂ => ?_⟩
  obtain ⟨Z, hZm, hZ, hae⟩ := hS e he ε hε hε₂
  exact ⟨Z, hZm, by simpa only [pow_one, Real.rpow_one] using hZ, hae⟩

/-- The order `3/4` is admissible in `NegativeSobolevCorrectorFracBelow` for every `d ≥ 2`:
`3/4 ∉ ℕ`, `3/4 − ⌊3/4⌋ ≠ 1/2` and `3/4 < d/2`. -/
private theorem threeQuarters_admissible (d : ℕ) (hd : 2 ≤ d) :
    (0 : ℝ) < 3 / 4 ∧ (∀ k : ℕ, (3 / 4 : ℝ) ≠ k) ∧ (3 / 4 : ℝ) - ⌊(3 / 4 : ℝ)⌋ ≠ 1 / 2 ∧
      (3 / 4 : ℝ) < (d : ℝ) / 2 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hfl : ⌊(3 / 4 : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨by norm_num, fun k hk => ?_, by rw [hfl]; norm_num, by linarith⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · norm_num at hk
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    linarith

/-- **Theorem 4.24 at `α = 3/4`** (`negativeSobolevCorrectorFracBelow_holds`, the norm (B.4) of
`W^{-3/4,2}(B₁)`, componentwise) with the comparison of norms
`negativeIntegerSobolevNorm_one_le_negativeSobolevNormBall`: the rate `O_{2+δ}(C ε^{3/4})` in the
normalized `H^{-1}(B₁)` norm (0.29), for every `d ≥ 2`. -/
theorem exists_negativeSobolevCorrectorRate_threeQuarters (d : ℕ) (hd : 2 ≤ d) (K : ℝ)
    (hK : 1 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ NegativeSobolevCorrectorRate d K 1 (2 + δ) (3 / 4) C := by
  obtain ⟨h0, hn, hfr, hdα⟩ := threeQuarters_admissible d hd
  obtain ⟨δ, C₀, hδ, hC₀, hB⟩ :=
    negativeSobolevCorrectorFracBelow_holds d hd K hK (3 / 4) h0 hn hfr hdα
  obtain ⟨Cc, hCc, hc⟩ :=
    negativeIntegerSobolevNorm_one_le_negativeSobolevNormBall (d := d) (by omega) h0
      (by norm_num)
  refine ⟨δ, Cc * C₀, hδ, mul_pos hCc hC₀, fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := hB P hP
  refine ⟨S, fun e he ε hε hε₂ => ?_⟩
  obtain ⟨Z, hZm, hZ, hae⟩ := hS e he ε hε hε₂
  refine ⟨fun a => Cc * Z a, measurable_const.mul hZm, ?_, ?_⟩
  · simpa only [mul_assoc] using hZ.const_mul hCc
  · filter_upwards [hae] with a ha
    have hv : ∀ F : Vec d → Vec d, vectorNegativeIntegerSobolevNorm 1 (originBall d 1) F ≤
        ENNReal.ofReal Cc * ∑ j : Fin d, negativeSobolevNormBall (3 / 4) 2 (fun x => F x j) := by
      intro F
      rw [vectorNegativeIntegerSobolevNorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hc _
    calc _ ≤ ENNReal.ofReal Cc * _ + ENNReal.ofReal Cc * _ := add_le_add (hv _) (hv _)
      _ = ENNReal.ofReal Cc * (_ + _) := (mul_add _ _ _).symm
      _ ≤ ENNReal.ofReal Cc * ENNReal.ofReal (Z a) := by gcongr
      _ = ENNReal.ofReal (Cc * Z a) := (ENNReal.ofReal_mul hCc.le).symm

/-- **The `O_{2+δ}` branch of (6.11)** (AKM 15426-15433, "According to Theorem 4.24"), for each
scalar component of the centered flux and all times `t ≥ 1`.
(6.11), O_{2+δ} branch: Theorem 4.24 at α = 1 (d ⩾ 3, `negativeSobolevCorrectorBelow_holds`) and at
α = 3/4 (d = 2, `negativeSobolevCorrectorFracBelow_holds`); the print does not name α; both give
O_{2+δ}(C t^{−1−α/2}) ⩽ O_{2+δ}(C t^{−1−1/4}) for t ⩾ 1, so (6.11) holds as printed (α = 1/2, the
natural reading, is the order excluded at p = 2 by D6-frac).
Filled gap between (4.126) and (6.11), as for the `O_s` branch:
`exists_corrector_flux_heatHessian_bound_of_rate` at `m = 1`; for `d = 2` the norm (B.4) of
`W^{-3/4,2}(B₁)` bounds the normalized `H^{-1}(B₁)` norm
(`negativeIntegerSobolevNorm_one_le_negativeSobolevNormBall`, `H¹₀(B₁) ⊆ W^{3/4,2}(B₁)`). -/
theorem exists_corrector_flux_strong_heatHessian_bound (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
          (i j k : Fin d) (x : Vec d) (T : ℝ), 1 ≤ T →
            OsBound P (fun a => |heatHessianConv T i j (fun y => representativeFlux φ a y k) x|)
              (2 + δ) (C * T ^ (-(5 / 4) : ℝ)) := by
  obtain ⟨β, δ, C₁, hβ, hδ, hC₁, hrate⟩ : ∃ β δ C₁ : ℝ, 1 / 2 ≤ β ∧ 0 < δ ∧ 0 < C₁ ∧
      NegativeSobolevCorrectorRate d K 1 (2 + δ) β C₁ := by
    rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | hd3
    · obtain ⟨δ, C₁, hδ, hC₁, h⟩ := exists_negativeSobolevCorrectorRate_threeQuarters 2 le_rfl K hK
      exact ⟨3 / 4, δ, C₁, by norm_num, hδ, hC₁, h⟩
    · obtain ⟨δ, C₁, hδ, hC₁, h⟩ := exists_negativeSobolevCorrectorRate_below d hd3 K hK
      exact ⟨1, δ, C₁, by norm_num, hδ, hC₁, h⟩
  obtain ⟨C, hC, hb⟩ := exists_corrector_flux_heatHessian_bound_of_rate d hd K hK 1
    (by linarith) (by linarith) hC₁ hrate
  refine ⟨δ, C, hδ, hC, fun P hP e he φ i j k x T hT => ?_⟩
  refine (hb P hP e he φ i j k x T hT).mono_scale (mul_le_mul_of_nonneg_left ?_ hC.le)
  exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)

end QSH
