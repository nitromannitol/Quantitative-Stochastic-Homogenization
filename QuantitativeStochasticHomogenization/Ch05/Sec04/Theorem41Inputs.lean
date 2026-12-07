import QuantitativeStochasticHomogenization.Ch05.Sec04.UniformExpectationJ1
import QuantitativeStochasticHomogenization.Ch05.Sec04.Lemma425
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore

/-!
# Theorem 4.1, Step 1: the inputs (4.127) and (4.128)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.1, Step 1: "Fix `s ∈ (0, 2)`. According to Theorem 4.6,
`|J₁(Φ_r, p, q) − (½ p·āp + ½ q·ā⁻¹q − p·q)| ≤ O_s(C r^{-d/2})` (4.127). Theorem 4.6 also implies
that `Fluc(s, d/2)` holds and thus we may use Lemma 4.17 to obtain that, for every `r ≥ 1` and
`p, q ∈ B₁`, `‖∇v(·, Φ_r, p, q) − ∇φ_{(−p + ā⁻¹q)}‖_{L²(Φ_r)} ≤ O_s(C r^{-d/2})` (4.128)."

* (4.127) (`J1Heat_sub_homogenizedJ1`): Theorem 4.6 (iii) (`uniformFluctuationJ1_holds`,
  `|J₁ − E J₁| ≤ O_s(C r^{-d/2})`) and Theorem 4.6 (ii) (`uniformExpectationJ1_holds`,
  `|E J₁ − (½ p·āp + ½ q·ā⁻¹q − p·q)| ≤ C r^{-d} ≤ C r^{-d/2}`), with the triangle inequality for
  `O_s` at every exponent (`osBound_add_le_sum`).
* (4.128) at `(p, q) = (−e, 0)` (`maximizer_distance_corrector_l41`): the slope `−p + ā⁻¹q` is `e`,
  so the corrected field of `lemma_4_25_maximizer_distance` (Lemma 4.17 at `α = d/2` with
  `Fluc(s, d/2)`) is `e + ∇φ_e`.

As in `lemma_4_17`, the constant `C(s, d, Λ)` is chosen before the law and holds for every
homogenization datum `S`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The input (4.127): Theorem 4.6 (ii) + (iii) for every `S` -/

/-- **(4.127)** (Theorem 4.6 (ii) and (iii) together, every `S`): for `s ∈ (0, 2)`,
`|J₁(Φ_{x,r}, p, q) − (½ p·āp + ½ q·ā⁻¹q − p·q)| ≤ O_s(C r^{-d/2})`. -/
theorem J1Heat_sub_homogenizedJ1 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        AEOsBound P (fun a => |J1Heat a x r p q - homogenizedJ1 S.homogenized p q|)
          s (C * r ^ (-(d : ℝ) / 2)) := by
  obtain ⟨C₁, hC₁, hF⟩ := uniformFluctuationJ1_holds d hd Λ s hΛ hs0 hs2
  obtain ⟨C₂, hC₂, hE⟩ := uniformExpectationJ1_holds d hd Λ hΛ
  have hL : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨2 * (2 : ℝ) ^ s⁻¹ * (C₁ + C₂ / Real.log 2 ^ s⁻¹), by positivity,
    fun P hP S x r hr p q hp hq => ?_⟩
  have := hP.1
  obtain ⟨hI, hX⟩ := hF P hP x r hr p q hp hq
  obtain ⟨-, hm⟩ := hE P hP S x r hr p q hp hq
  have hρ : 0 < r ^ (-((d : ℝ) / 2)) := Real.rpow_pos_of_pos (by linarith) _
  have hdd : r ^ (-(d : ℝ)) ≤ r ^ (-((d : ℝ) / 2)) := by
    refine Real.rpow_le_rpow_of_exponent_le hr ?_
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    linarith
  obtain ⟨Y, hXY, hY⟩ := hX.exists_osBound
  have hc : OsBound P (fun _ => C₂ * r ^ (-((d : ℝ) / 2))) s
      (C₂ * r ^ (-((d : ℝ) / 2)) / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs0 (mul_pos hC₂ hρ)
      (Filter.Eventually.of_forall fun _ => le_rfl)
  have hsum := osBound_add_le_sum hY hc
  have hscale : 2 * (2 : ℝ) ^ s⁻¹ * (C₁ * r ^ (-((d : ℝ) / 2)) +
      C₂ * r ^ (-((d : ℝ) / 2)) / Real.log 2 ^ s⁻¹) =
      2 * (2 : ℝ) ^ s⁻¹ * (C₁ + C₂ / Real.log 2 ^ s⁻¹) * r ^ (-(d : ℝ) / 2) := by
    rw [neg_div]
    ring
  rw [hscale] at hsum
  refine (hsum.aeOsBound_of_ae_eq (Filter.EventuallyEq.refl _ _)).of_le_ae
    ((hI.aemeasurable.sub_const _).norm) ?_
  filter_upwards [hXY] with a ha
  rw [← ha]
  have h1 := abs_sub_le (J1Heat a x r p q) (∫ a', J1Heat a' x r p q ∂P)
    (homogenizedJ1 S.homogenized p q)
  have h2 := hm.trans (mul_le_mul_of_nonneg_left hdd hC₂.le)
  linarith

/-! ## The input (4.128) at `(p, q) = (−e, 0)` -/

/-- **(4.128) at `(p, q) = (−e, 0)`**, every `S`: for `s ∈ (0, 2)` there is `C` with
`‖∇v(·, Φ_{x,r}, −e, 0) − (e + ∇φ_e)‖_{L²(Φ_{x,r})} ≤ O_s(C r^{-d/2})` for every law, every family
`v` of maximizers of `J₁(Φ_{x,r}, −e, 0)`, `e ∈ B₁` and `r ≥ 1`. The slope `−p + ā⁻¹q` of
`lemma_4_25_maximizer_distance` is `e`. -/
theorem maximizer_distance_corrector_l41 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
          (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) (-e) 0 (v a)) →
          AEOsBound P (fun a => Real.sqrt (∫ y, heatKernel x r y *
              euclideanNorm ((v a).grad y - (e + (S.corrector e).grad a y)) ^ 2))
            s (C * r ^ (-(d : ℝ) / 2)) := by
  obtain ⟨C, hC, h⟩ := lemma_4_25_maximizer_distance hd hΛ hs0 hs2
  refine ⟨C, hC, fun P hP S e he x r hr v hv => ?_⟩
  have h0 : euclideanNorm (0 : Vec d) < 1 := by
    simp [euclideanNorm, euclideanSq, dot]
  have h1 := h P hP S x r hr (-e) 0 (by rwa [BaseExponent.euclideanNorm_neg]) h0 v hv
  have hslope : homogenizedSlope S.homogenized (-e) 0 = e := by
    simp [homogenizedSlope]
  simp only [lemma425Field] at h1
  rw [hslope] at h1
  rwa [neg_div]

end QSH

end
