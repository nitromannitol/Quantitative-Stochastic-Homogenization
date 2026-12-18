import QuantitativeStochasticHomogenization.Ch06.Sec04.PlanarLayerBounds
import QuantitativeStochasticHomogenization.Ch06.Sec04.Section63InputThreeLe
import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomFormsConvex

/-!
# The stochastic inputs of Sections 6.3 and 6.4 for `d = 2`, and the random forms at `d = 2`

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6: Remark 6.5, (6.25) ("By Theorem 4.1, Proposition 6.2 and Lemma A.4"), (6.46)-(6.47)
("By Theorem 4.1, (3.87) and Lemma A.4") and the layer norms of width `ρ ≥ R(ε)` of (6.63), for
`d = 2`, from the two printed inputs (4.7) with `log^{1/2}` (p. 124) and (6.16)
(p. 250).

The inputs `section64StochasticInputAt 2 Λ` and `section63StochasticInputAt 2 Λ` for `Λ ≥ 1` are
assembled as for `d ≥ 3` (`Section64InputThreeLe`, `Section63InputThreeLe`), with one choice of
planar corrector fields `F` (`exists_planarCorrectorFields`; the zero fields for `Λ = 1`):

* `δ` is the exponent of (3.87), chosen before `s`; for `s ∈ (0, 2)` the fields are taken at
  `s₁ = max s 1 ∈ [1, 2)`, the bounds of order `s₁` are added by `osBound_add`, and
  `OsBound.mono_exponent` returns to `s` at the end (the factor `(2e - 1)^{1/s}` enters `C p`);
* `X_{ε,p}(U)` of (6.23) is bounded by `F.twoScaleBound` (`ae_twoScaleXOn_le`,
  `exists_osBound_planarTwoScaleBound`): `O_s(K |log ε|^{1/2})`;
* `X¹_ε` and the flux layer norm by `3^{1/q}` times the layer majorants of width `3R(ε)` of the
  cube bounds of `φ` and `S`, the layer norm of width `ρ` of `φ^ε` by the majorant of width `ρ`
  (`exists_osBound_planarLayerMajorants`): `O_s(K |log ε|^{1/2})`;
* `X²_ε` and the layer norm of width `ρ` of `(∇φ)(·/ε)` by the majorants of the gradient cube
  bounds (`exists_osBound_planarLayerGradMajorant`): `O_{2+δ}(K)`, no logarithm;
* at `d = 2`, `twoScaleIntegrabilityExponent 2 s δ = s` and `correctorSizeFactor 2 ε = √|log ε|`.

The constants of all majorants are chosen before the law.

* `section64StochasticInputAt_two_of`, `section63StochasticInputAt_two_of`: the inputs at `d = 2`.
* `theorem_6_17_random_d2_of`, `proposition_6_19_random_d2_of`, `lemma_6_13_random_d2_of`,
  `theorem_6_11_random_d2_of`, `theorem_6_15_random_d2_of`: the random forms at `d = 2`, from
  the two printed inputs.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-- The majorant `twoScaleBound` of `X_{ε,p}` at `d = 2` is nonnegative. -/
theorem PlanarCorrectorFields.twoScaleBound_nonneg {Λ : ℝ} {P : Measure (CoefficientField 2 Λ)}
    {δ s C : ℝ} (F : PlanarCorrectorFields P δ s C) (R₀ : ℝ) (p : ℝ≥0∞) {ε : ℝ} (hε : 0 ≤ ε)
    (a : CoefficientField 2 Λ) : 0 ≤ F.twoScaleBound R₀ p ε a :=
  Real.rpow_nonneg (Finset.sum_nonneg fun n _ => mul_nonneg (pow_nonneg hε 2)
    (Real.rpow_nonneg (F.twoScaleCubeBound_nonneg ε n a) _)) _

/-- **The stochastic input of Section 6.4 for `d = 2`** (Remark 6.5, (6.25), (6.46)-(6.47) and
the layer norms of (6.63)), from (4.7) with `log^{1/2}` and (6.16): `δ` and the planar corrector
fields are those of `exists_planarCorrectorFields` (at `s₁ = max s 1`); `X p ε ρ` is the sum of
the majorants of `X_{ε,p}(U)`, `X¹_ε` and of the layer norm of width `ρ` of `φ^ε`, `O_s` of size
`C p |log ε|^{1/2}`; `Y p ε ρ` the sum of the majorants of `X²_ε` and of the layer norm of width
`ρ` of `(∇φ)(·/ε)`, `O_{2+δ}(C p)`. -/
theorem section64StochasticInputAt_two_of (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    section64StochasticInputAt 2 Λ := by
  obtain ⟨δ, hδ, hF⟩ := exists_planarCorrectorFields h47 h616 hΛ
  refine ⟨δ, hδ, fun s hs0 hs2 U hU hUb => ?_⟩
  have hs₁ : 1 ≤ max s 1 := le_max_right s 1
  obtain ⟨C, hC, hFC⟩ := hF (max s 1) (one_pos.trans_le hs₁) (max_lt hs2 one_lt_two)
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hUb
  have hU' : ∀ x ∈ U, ∀ i, |x i| ≤ max R₁ 0 := fun x hx i =>
    (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans ((hR₁ x hx).trans (le_max_left _ _))
  have hκ : 0 < (2 * Real.exp 1 - 1) ^ s⁻¹ :=
    Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  have hδ1 : (1 : ℝ) ≤ 2 + δ := by linarith
  -- for each `p > 2`, one constant for the five majorants, chosen before the law
  have hK : ∀ p : ℝ≥0∞, ∃ K : ℝ, 0 < K ∧ (2 < p →
      ∀ (P : Measure (CoefficientField 2 Λ)) (F : PlanarCorrectorFields P δ (max s 1) C),
      LawHypotheses P → ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth 2 ε ≤ ρ →
      OsBound P (fun a => F.twoScaleBound (max R₁ 0) p ε a +
          3 ^ (1 / dualExponent p) * layerMajorant U (3 * boundaryLayerWidth 2 ε) ε
            (dualExponent p) (F.corrCubeBound ε) a +
          layerMajorant U ρ ε (dualExponent p) (F.corrCubeBound ε) a) s
          (K * Real.sqrt |Real.log ε|) ∧
        OsBound P (fun a => 3 ^ (1 / dualExponent p) *
            layerMajorant U (3 * boundaryLayerWidth 2 ε) ε (dualExponent p)
              (gradFieldCubeBound F.Dφ) a +
          layerMajorant U ρ ε (dualExponent p) (gradFieldCubeBound F.Dφ) a) (2 + δ) K) := by
    intro p
    by_cases hp : 2 < p
    · obtain ⟨K₀, hK₀, h₀⟩ := exists_osBound_planarTwoScaleBound (Λ := Λ) (δ := δ)
        (le_max_right R₁ 0) hs₁ hC hp
      obtain ⟨K₁, hK₁, h₁⟩ :=
        exists_osBound_planarLayerMajorants (Λ := Λ) (δ := δ) hU hUb hs₁ hC hp
      obtain ⟨K₂, hK₂, h₂⟩ := exists_osBound_planarLayerGradMajorant (Λ := Λ) hU hUb hδ hC hp
      have hc₃ : (0 : ℝ) < 3 ^ (1 / dualExponent p) := by positivity
      refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * (K₀ + 3 ^ (1 / dualExponent p) * K₁ + K₁) +
          3 ^ (1 / dualExponent p) * K₂ + K₂, by positivity,
        fun _ P F hP ε ρ hε hε2 hρ => ?_⟩
      have : IsProbabilityMeasure P := hP.1
      have h3 : boundaryLayerWidth 2 ε ≤ 3 * boundaryLayerWidth 2 ε := by
        linarith [boundaryLayerWidth_pos (d := 2) hε hε2]
      have hA := h₀ P hP F ε hε hε2
      have hB := (h₁ P hP F ε _ hε hε2 h3).1.const_mul hc₃
      have hB' := (h₁ P hP F ε ρ hε hε2 hρ).1
      have hG := (h₂ P hP (max s 1) F ε _ hε hε2 h3).const_mul hc₃
      have hG' := h₂ P hP (max s 1) F ε ρ hε hε2 hρ
      have hL := mul_nonneg (add_nonneg (mul_nonneg hc₃.le hK₂.le) hK₂.le)
        (Real.sqrt_nonneg |Real.log ε|)
      have hκK := mul_nonneg hκ.le (add_nonneg (add_nonneg hK₀.le (mul_nonneg hc₃.le hK₁.le))
        hK₁.le)
      refine ⟨((osBound_add (osBound_add hA hB hs₁) hB' hs₁).mono_exponent hs0
        (le_max_left s 1)).mono_scale (by linarith), (osBound_add hG hG' hδ1).mono_scale ?_⟩
      linarith
    · exact ⟨1, one_pos, fun h => absurd h hp⟩
  choose K hK0 hK using hK
  refine ⟨K, hK0, fun P hP => ?_⟩
  obtain ⟨F⟩ := hFC P hP
  refine ⟨fun p ε ρ a => F.twoScaleBound (max R₁ 0) p ε a +
      3 ^ (1 / dualExponent p) * layerMajorant U (3 * boundaryLayerWidth 2 ε) ε
        (dualExponent p) (F.corrCubeBound ε) a +
      layerMajorant U ρ ε (dualExponent p) (F.corrCubeBound ε) a,
    fun p ε ρ a => 3 ^ (1 / dualExponent p) *
        layerMajorant U (3 * boundaryLayerWidth 2 ε) ε (dualExponent p)
          (gradFieldCubeBound F.Dφ) a +
      layerMajorant U ρ ε (dualExponent p) (gradFieldCubeBound F.Dφ) a,
    fun p hp ε ρ hε hε2 hρ => ?_, ?_⟩
  · -- (6.25), (6.47) and the layer norms of width `ρ`: `O_s(C p |log ε|^{1/2})`, `O_{2+δ}(C p)`
    simp only [twoScaleIntegrabilityExponent, correctorSizeFactor, ↓reduceIte]
    exact hK p hp P F hP ε ρ hε hε2 hρ
  · -- one event and one `D` for every `p`, `ε`, `ρ`: the six almost sure bounds
    beta_reduce
    filter_upwards [F.ae_correctorData, F.ae_twoScaleXOn_le hU',
      F.ae_boundaryLayerCorrectorX_le hUb, F.ae_layerCorrectorX_le hUb,
      F.ae_boundaryLayerCorrectorGradX_le hP hUb, F.ae_layerCorrectorGradX_le hP hUb]
      with a hD hX hX₁ hL hX₂ hLG
    obtain ⟨D, hDφ, hDDφ, hDS, -⟩ := hD
    refine ⟨D, fun p hp ε ρ hε hε2 hρ => ?_⟩
    have hw := boundaryLayerWidth_pos (d := 2) hε hε2
    have hρ0 : 0 < ρ := hw.trans_le hρ
    have hw3 : 0 ≤ 3 * boundaryLayerWidth 2 ε := by linarith
    have hc₃ : (0 : ℝ) ≤ 3 ^ (1 / dualExponent p) := by positivity
    have n0 := F.twoScaleBound_nonneg (max R₁ 0) p hε.le a
    have n1 := mul_nonneg hc₃ (layerMajorant_nonneg U hw3 hε.le (dualExponent p)
      (F.corrCubeBound_nonneg ε) a)
    have n2 := layerMajorant_nonneg U hρ0.le hε.le (dualExponent p) (F.corrCubeBound_nonneg ε) a
    have m1 := mul_nonneg hc₃ (layerMajorant_nonneg U hw3 hε.le (dualExponent p)
      (gradFieldCubeBound_nonneg F.Dφ) a)
    have m2 := layerMajorant_nonneg U hρ0.le hε.le (dualExponent p)
      (gradFieldCubeBound_nonneg F.Dφ) a
    refine ⟨(hX D.φ D.S hDφ hDS p hp ε hε hε2).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hX₁ D hDφ p hp ε hε hε2).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hL D hDφ p hp ρ ε hε hε2 hρ0).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hX₂ D hDDφ p hp ε hε hε2).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hLG D hDDφ p hp ρ ε hε hε2 hρ0).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- **The stochastic input of Section 6.3 for `d = 2`** (Remark 6.5, (6.25) and (6.46)-(6.47)),
from (4.7) with `log^{1/2}` and (6.16): `δ` and the planar corrector fields are those of
`exists_planarCorrectorFields` (at `s₁ = max s 1`); `X ε` is the sum of the majorants of
`X_{ε,p}(U)`, `X¹_ε` and of the flux layer norm, `O_s(C |log ε|^{1/2})`; `Y ε` the majorant of
`X²_ε`, `O_{2+δ}(C)`. -/
theorem section63StochasticInputAt_two_of (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    section63StochasticInputAt 2 Λ := by
  obtain ⟨δ, hδ, hF⟩ := exists_planarCorrectorFields h47 h616 hΛ
  refine ⟨δ, hδ, fun s p hs0 hs2 hp U hU hUb => ?_⟩
  have hs₁ : 1 ≤ max s 1 := le_max_right s 1
  obtain ⟨C, hC, hFC⟩ := hF (max s 1) (one_pos.trans_le hs₁) (max_lt hs2 one_lt_two)
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hUb
  have hU' : ∀ x ∈ U, ∀ i, |x i| ≤ max R₁ 0 := fun x hx i =>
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
  · -- (6.25) and (6.47): `O_s(C |log ε|^{1/2})` and `O_{2+δ}(C)`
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
    filter_upwards [F.ae_correctorData, F.ae_twoScaleXOn_le hU',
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

/-- **Theorem 6.17, random form, `d = 2`** (pp. 273–274), from (4.7) with `log^{1/2}`
(p. 124) and (6.16) (p. 250). -/
theorem theorem_6_17_random_d2_of (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    theorem617RandomAt 2 Λ :=
  theorem617RandomAt_of_section64StochasticInputAt le_rfl hΛ
    (section64StochasticInputAt_two_of h47 h616 hΛ)

/-- **Proposition 6.19, random form, `d = 2`** (pp. 272–273), from the same
two inputs. -/
theorem proposition_6_19_random_d2_of (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    proposition619RandomAt 2 Λ :=
  proposition619RandomAt_of_section64StochasticInputAt le_rfl hΛ
    (section64StochasticInputAt_two_of h47 h616 hΛ)

/-- **Lemma 6.13, random form, `d = 2`**, from (4.7) with `log^{1/2}` and (6.16). -/
theorem lemma_6_13_random_d2_of (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    lemma613RandomAt 2 Λ :=
  lemma613RandomAt_of_section63StochasticInputAt le_rfl
    (section63StochasticInputAt_two_of h47 h616 hΛ)

/-- **Theorem 6.11, random form, `d = 2`**, from (4.7) with `log^{1/2}` and (6.16). -/
theorem theorem_6_11_random_d2_of (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    theorem611RandomAt 2 Λ :=
  theorem611RandomAt_of_section63StochasticInputAt le_rfl hΛ
    (section63StochasticInputAt_two_of h47 h616 hΛ)

/-- **Theorem 6.15, random form, `d = 2`**, from (4.7) with `log^{1/2}` and (6.16). -/
theorem theorem_6_15_random_d2_of (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    theorem615RandomAt 2 Λ :=
  theorem615RandomAt_of_section63StochasticInputAt le_rfl hΛ
    (section63StochasticInputAt_two_of h47 h616 hΛ)

end QSH
