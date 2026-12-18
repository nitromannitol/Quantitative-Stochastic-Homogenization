import QuantitativeStochasticHomogenization.Ch06.Sec04.Section64InputTwo
import QuantitativeStochasticHomogenization.Ch07.Sec03.RandomForms
import QuantitativeStochasticHomogenization.Ch07.Sec03.Theorem716Final

/-!
# The stochastic input of Section 7.3 for `d = 2`, and the random forms of 7.16, 7.17, 7.18

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.3: (6.25) on a bounded set `V` "as explained in Remark 6.5" (used in the
proofs of Proposition 7.17 and Theorem 7.16), and (6.46)-(6.47) on the boundary layer of `U` "as in
the proof of Lemma 6.13" (used in the proofs of Lemma 7.18 and Theorem 7.16), for `d = 2`, from
the two printed inputs (4.7) with `log^{1/2}` (p. 124) and (6.16) (p. 250).

The input `section73StochasticInputAt 2 Λ` for `Λ ≥ 1` is assembled exactly as the Section 6.3
input `section63StochasticInputAt_two_of`, with one choice of planar corrector fields `F`
(`exists_planarCorrectorFields`, at `s₁ = max s 1`); the only change is that the two-scale
majorant `F.twoScaleBound` of `X_{ε,p}(V)` uses a coordinate bound `R₀` of `V` (from
`Bornology.IsBounded V`), while the layer majorants of `X¹_ε`, of the flux layer norm and of
`X²_ε` are those of the layer of `U`.

* `section73StochasticInputAt_two_of`: the input for `d = 2`.
* `proposition_7_17_random_d2_of`, `lemma_7_18_random_d2_of`: the random forms of
  Proposition 7.17 and Lemma 7.18 for `d = 2`, from the two printed inputs.
* `theorem_7_16_random_d2_of`: the random form of Theorem 7.16 for `d = 2`, from the two printed
  inputs and the boundary scale `boundaryLipschitzScale_exists_statement` (Theorem 3.26 with
  Remark 3.13, not formalized), as `theorem716RandomAt_of_section73StochasticInputAt`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-- **The stochastic input of Section 7.3 for `d = 2`** (Remark 6.5, (6.25) on `V`, and
(6.46)-(6.47) on the layer of `U`), from (4.7) with `log^{1/2}` and (6.16): `δ` and the planar
corrector fields are those of `exists_planarCorrectorFields` (at `s₁ = max s 1`); `X ε` is the sum
of the majorants of `X_{ε,p}(V)`, `X¹_ε` and of the flux layer norm, `O_s(C |log ε|^{1/2})`;
`Y ε` the majorant of `X²_ε`, `O_{2+δ}(C)`; the constants depend on `Λ, U, V, s, p` only. -/
theorem section73StochasticInputAt_two_of (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    section73StochasticInputAt 2 Λ := by
  obtain ⟨δ, hδ, hF⟩ := exists_planarCorrectorFields h47 h616 hΛ
  refine ⟨δ, hδ, fun s p hs0 hs2 hp U V hU hUb hVb => ?_⟩
  have hs₁ : 1 ≤ max s 1 := le_max_right s 1
  obtain ⟨C, hC, hFC⟩ := hF (max s 1) (one_pos.trans_le hs₁) (max_lt hs2 one_lt_two)
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hVb
  have hV' : ∀ x ∈ V, ∀ i, |x i| ≤ max R₁ 0 := fun x hx i =>
    (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans ((hR₁ x hx).trans (le_max_left _ _))
  have hκ : 0 < (2 * Real.exp 1 - 1) ^ s⁻¹ :=
    Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  obtain ⟨K₀, hK₀, h₀⟩ := exists_osBound_planarTwoScaleBound (Λ := Λ) (δ := δ)
    (le_max_right R₁ 0) hs₁ hC hp
  obtain ⟨K₁, hK₁, h₁⟩ := exists_osBound_planarLayerMajorants (Λ := Λ) (δ := δ) hU hUb hs₁ hC hp
  obtain ⟨K₂, hK₂, h₂⟩ := exists_osBound_planarLayerGradMajorant (Λ := Λ) hU hUb hδ hC hp
  have hc₃ : (0 : ℝ) < 3 ^ (1 / dualExponent p) := by positivity
  refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * (K₀ + 3 ^ (1 / dualExponent p) * K₁ +
      3 ^ (1 / dualExponent p) * K₁) + 3 ^ (1 / dualExponent p) * K₂, by positivity,
    fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨F⟩ := hFC P hP
  refine ⟨fun ε a => F.twoScaleBound (max R₁ 0) p ε a +
      3 ^ (1 / dualExponent p) * layerMajorant U (3 * boundaryLayerWidth 2 ε) ε
        (dualExponent p) (F.corrCubeBound ε) a +
      3 ^ (1 / dualExponent p) * layerMajorant U (3 * boundaryLayerWidth 2 ε) ε
        (dualExponent p) (F.fluxCubeBound ε) a,
    fun ε a => 3 ^ (1 / dualExponent p) * layerMajorant U (3 * boundaryLayerWidth 2 ε) ε
        (dualExponent p) (gradFieldCubeBound F.Dφ) a,
    fun ε hε hε2 => ?_, ?_⟩
  · -- (6.25) on `V` and (6.47) on the layer of `U`: `O_s(C |log ε|^{1/2})` and `O_{2+δ}(C)`
    have h3 : boundaryLayerWidth 2 ε ≤ 3 * boundaryLayerWidth 2 ε := by
      linarith [boundaryLayerWidth_pos (d := 2) hε hε2]
    have hA := h₀ P hP F ε hε hε2
    have hB := (h₁ P hP F ε _ hε hε2 h3).1.const_mul hc₃
    have hS := (h₁ P hP F ε _ hε hε2 h3).2.const_mul hc₃
    have hG := (h₂ P hP (max s 1) F ε _ hε hε2 h3).const_mul hc₃
    have hL := mul_nonneg (mul_nonneg hc₃.le hK₂.le) (Real.sqrt_nonneg |Real.log ε|)
    have hκK := mul_nonneg hκ.le (add_nonneg (add_nonneg hK₀.le (mul_nonneg hc₃.le hK₁.le))
      (mul_nonneg hc₃.le hK₁.le))
    simp only [twoScaleIntegrabilityExponent, correctorSizeFactor, ↓reduceIte]
    refine ⟨((osBound_add (osBound_add hA hB hs₁) hS hs₁).mono_exponent hs0
      (le_max_left s 1)).mono_scale (by linarith), hG.mono_scale ?_⟩
    linarith
  · -- one event and one `D` for every `ε`: the five almost sure bounds
    beta_reduce
    filter_upwards [F.ae_correctorData, F.ae_twoScaleXOn_le hV',
      F.ae_boundaryLayerCorrectorX_le hUb, F.ae_boundaryLayerFluxX_le hUb,
      F.ae_boundaryLayerCorrectorGradX_le hP hUb] with a hD hX hX₁ hXS hX₂
    obtain ⟨D, hDφ, hDDφ, hDS, -⟩ := hD
    refine ⟨D, fun ε hε hε2 => ?_⟩
    have hw : 0 ≤ 3 * boundaryLayerWidth 2 ε := by
      linarith [boundaryLayerWidth_pos (d := 2) hε hε2]
    have n0 := F.twoScaleBound_nonneg (max R₁ 0) p hε.le a
    have n1 := mul_nonneg hc₃.le (layerMajorant_nonneg U hw hε.le (dualExponent p)
      (F.corrCubeBound_nonneg ε) a)
    have n2 := mul_nonneg hc₃.le (layerMajorant_nonneg U hw hε.le (dualExponent p)
      (F.fluxCubeBound_nonneg ε) a)
    refine ⟨(hX D.φ D.S hDφ hDS p hp ε hε hε2).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hX₁ D hDφ p hp ε hε hε2).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hXS D hDS p hp ε hε hε2).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      hX₂ D hDDφ p hp ε hε hε2⟩

/-- **Proposition 7.17, the random form, for `d = 2`**, from (4.7) with `log^{1/2}`
(p. 124) and (6.16) (p. 250). -/
theorem proposition_7_17_random_d2_of (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    proposition717RandomAt 2 Λ :=
  proposition717RandomAt_of_section73StochasticInputAt proposition_7_17 le_rfl hΛ
    (section73StochasticInputAt_two_of h47 h616 hΛ)

/-- **Lemma 7.18, the random form, for `d = 2`**, from (4.7) with `log^{1/2}` and (6.16). -/
theorem lemma_7_18_random_d2_of (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    lemma718RandomAt 2 Λ :=
  lemma718RandomAt_of_section73StochasticInputAt lemma_7_18 le_rfl
    (section73StochasticInputAt_two_of h47 h616 hΛ)

/-- **Theorem 7.16, the random form, for `d = 2`**, from (4.7) with `log^{1/2}` and (6.16), given
the boundary scale `boundaryLipschitzScale_exists_statement` (Theorem 3.26 with Remark 3.13, not
formalized). -/
theorem theorem_7_16_random_d2_of (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement)
    (hscale : boundaryLipschitzScale_exists_statement) {Λ : ℝ} (hΛ : 1 < Λ) :
    theorem716RandomAt 2 Λ :=
  theorem716RandomAt_of_section73StochasticInputAt theorem_7_16 hscale le_rfl hΛ
    (section73StochasticInputAt_two_of h47 h616 hΛ.le)

end QSH
