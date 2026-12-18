import QuantitativeStochasticHomogenization.Ch06.Sec04.Section63InputThreeLe
import QuantitativeStochasticHomogenization.Ch07.Sec03.RandomForms
import QuantitativeStochasticHomogenization.Ch07.Sec03.Theorem716Final

/-!
# The stochastic input of Section 7.3 for `d ≥ 3`, and the random forms of 7.16, 7.17, 7.18

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.3: (6.25) on a bounded set `V` "as explained in Remark 6.5" (used in the
proofs of Proposition 7.17 and Theorem 7.16), and (6.46)-(6.47) on the boundary layer of `U` "as in
the proof of Lemma 6.13" (used in the proofs of Lemma 7.18 and Theorem 7.16), for `d > 2`.

The input `section73StochasticInputAt d Λ` for `d ≥ 3` and `Λ ≥ 1` is assembled exactly as the
Section 6.3 input `section63StochasticInputAt_of_three_le`, with one choice of stationary
correctors `R` (`exists_stationaryCorrectorFields`); the only change is that the two-scale
majorant `R.twoScaleBound` of `X_{ε,p}(V)` uses a coordinate bound `R₀` of `V` (from
`Bornology.IsBounded V`), while the layer majorants of `X¹_ε`, of the flux layer norm and of
`X²_ε` are those of the layer of `U`.

* `section73StochasticInputAt_of_three_le`: the input for `d ≥ 3`.
* `section63StochasticInputAt_of_section73StochasticInputAt`: the Section 6.3 input is the case
  `V = U` of the Section 7.3 input.
* `proposition717RandomAt_of_three_le`, `lemma718RandomAt_of_three_le`: the random forms of
  Proposition 7.17 and Lemma 7.18 for `d ≥ 3`.
* `theorem716RandomAt_of_three_le`: the random form of Theorem 7.16 for `d ≥ 3`, given the
  boundary scale `boundaryLipschitzScale_exists_statement` (Theorem 3.26 with Remark 3.13, not
  formalized), as `theorem716RandomAt_of_section73StochasticInputAt`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The stochastic input of Section 7.3 for `d ≥ 3`** (Remark 6.5, (6.25) on `V`, and
(6.46)-(6.47) on the layer of `U`): `δ` and the stationary correctors are those of
`exists_stationaryCorrectorFields`; `X ε` is the sum of the majorants of `X_{ε,p}(V)`, `X¹_ε` and
of the flux layer norm, `Y ε` the majorant of `X²_ε`; all are `O_{2+δ}` with constants depending
on `d, Λ, U, V, p` only. -/
theorem section73StochasticInputAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    section73StochasticInputAt d Λ := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  have hd2 : d ≠ 2 := by omega
  obtain ⟨δ, C, hδ, hC, hR⟩ := exists_stationaryCorrectorFields hd hΛ
  refine ⟨δ, hδ, fun s p _ _ hp U V hU hUb hVb => ?_⟩
  have hq : 0 < dualExponent p := dualExponent_pos hp
  have hs : (1 : ℝ) ≤ 2 + δ := by linarith
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hVb
  have hV' : ∀ x ∈ V, ∀ i, |x i| ≤ max R₁ 0 := fun x hx i => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans ((hR₁ x hx).trans (le_max_left _ _))
  -- the scales of the cube bounds of `φ`, `S` and `∇φ`, independent of the law
  have hθφ : 0 < cubeCellScale d (2 + δ) C := by
    have hκ : 0 < lemmaA4Const (2 + δ) :=
      one_pos.trans_le (one_le_lemmaA4Const (by linarith))
    unfold cubeCellScale
    exact mul_pos (add_pos (pow_pos (by norm_num) d) (mul_pos hκ heatCellWeight_pos)) hC
  have hθS : 0 < ∑ _i : Fin d, ∑ _j : Fin d, cubeCellScale d (2 + δ) C :=
    Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => hθφ) Finset.univ_nonempty)
      Finset.univ_nonempty
  have hθD : 0 < (3 : ℝ) ^ d * C := mul_pos (pow_pos (by norm_num) d) hC
  obtain ⟨K₁, hK₁, h₁⟩ := exists_osBound_layerMajorant_uniform hU hUb hs hθφ hq
  obtain ⟨K₂, hK₂, h₂⟩ := exists_osBound_layerMajorant_uniform hU hUb hs hθS hq
  obtain ⟨K₃, hK₃, h₃⟩ := exists_osBound_layerMajorant_uniform hU hUb hs hθD hq
  have hc₃ : (0 : ℝ) < 3 ^ (1 / dualExponent p) := by positivity
  have hT : 0 < twoScaleBoundConstant d δ C (max R₁ 0) (dualExponent p) :=
    twoScaleBoundConstant_pos hd0 hC (le_max_right R₁ 0) _
  refine ⟨twoScaleBoundConstant d δ C (max R₁ 0) (dualExponent p) +
      3 ^ (1 / dualExponent p) * K₁ + 3 ^ (1 / dualExponent p) * K₂ +
      3 ^ (1 / dualExponent p) * K₃,
    by linarith [mul_pos hc₃ hK₁, mul_pos hc₃ hK₂, mul_pos hc₃ hK₃], fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨R⟩ := hR P hP
  refine ⟨fun ε a => R.twoScaleBound (max R₁ 0) p ε a +
      3 ^ (1 / dualExponent p) * layerMajorant U (3 * boundaryLayerWidth d ε) ε
        (dualExponent p) (R.corrCubeBound ε) a +
      3 ^ (1 / dualExponent p) * layerMajorant U (3 * boundaryLayerWidth d ε) ε
        (dualExponent p) (R.fluxCubeBound ε) a,
    fun ε a => 3 ^ (1 / dualExponent p) * layerMajorant U (3 * boundaryLayerWidth d ε) ε
        (dualExponent p) R.gradCubeBound a,
    fun ε hε hε2 => ?_, ?_⟩
  · -- the `O_{2+δ}` bounds: (6.25) on `V` and (6.47) on the layer of `U`
    have hw : ε ≤ 3 * boundaryLayerWidth d ε := by
      rw [boundaryLayerWidth_eq_of_three_le hd]
      linarith
    have hA := R.osBound_twoScaleBound hP hd0 hδ.le (le_max_right R₁ 0) hp hε (by linarith)
    have hB := (h₁ P hP.1 _ ε hε hε2 hw _ (R.corrCubeBound_nonneg ε) fun k n =>
      R.osBound_corrCubeBound hP hδ hε k n).const_mul hc₃
    have hF := (h₂ P hP.1 _ ε hε hε2 hw _ (R.fluxCubeBound_nonneg ε) fun k n =>
      R.osBound_fluxCubeBound hP hδ hε k n).const_mul hc₃
    have hG := (h₃ P hP.1 _ ε hε hε2 hw _ R.gradCubeBound_nonneg fun k n =>
      R.osBound_gradCubeBound hP hδ k n).const_mul hc₃
    have h1 : 0 < 3 ^ (1 / dualExponent p) * K₁ := mul_pos hc₃ hK₁
    have h2 : 0 < 3 ^ (1 / dualExponent p) * K₂ := mul_pos hc₃ hK₂
    have h3 : 0 < 3 ^ (1 / dualExponent p) * K₃ := mul_pos hc₃ hK₃
    simp only [twoScaleIntegrabilityExponent, correctorSizeFactor, hd2, ↓reduceIte, mul_one]
    exact ⟨(osBound_add (osBound_add hA hB hs) hF hs).mono_scale (by linarith),
      hG.mono_scale (by linarith)⟩
  · -- one event and one `D` for every `ε`: the five almost sure bounds
    beta_reduce
    filter_upwards [R.ae_correctorData, R.ae_twoScaleXOn_le hP hV',
      R.ae_boundaryLayerCorrectorX_le hP hd hUb, R.ae_boundaryLayerFluxX_le hP hd hUb,
      R.ae_boundaryLayerCorrectorGradX_le hP hd hUb] with a hD hX hX₁ hXS hX₂
    obtain ⟨D, hDφ, hDDφ, hDS, -⟩ := hD
    refine ⟨D, fun ε hε hε2 => ?_⟩
    have hw : 0 ≤ 3 * boundaryLayerWidth d ε := by
      rw [boundaryLayerWidth_eq_of_three_le hd]
      linarith
    have n0 := R.twoScaleBound_nonneg (max R₁ 0) p hε.le a
    have n1 := mul_nonneg hc₃.le (layerMajorant_nonneg U hw hε.le (dualExponent p)
      (R.corrCubeBound_nonneg ε) a)
    have n2 := mul_nonneg hc₃.le (layerMajorant_nonneg U hw hε.le (dualExponent p)
      (R.fluxCubeBound_nonneg ε) a)
    refine ⟨(hX D.φ D.S hDφ hDS p hp ε hε hε2).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hX₁ D hDφ p hp ε hε hε2).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hXS D hDS p hp ε hε hε2).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      hX₂ D hDDφ p hp ε hε hε2⟩

/-- The stochastic input of Section 6.3 is the case `V = U` of the stochastic input of
Section 7.3. -/
theorem section63StochasticInputAt_of_section73StochasticInputAt {Λ : ℝ}
    (h : section73StochasticInputAt d Λ) : section63StochasticInputAt d Λ := by
  obtain ⟨δ, hδ, h⟩ := h
  exact ⟨δ, hδ, fun s p hs0 hs2 hp U hU hUb => h s p hs0 hs2 hp U U hU hUb hUb⟩

/-- **Proposition 7.17, the random form, for `d ≥ 3`**. -/
theorem proposition717RandomAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    proposition717RandomAt d Λ :=
  proposition717RandomAt_of_section73StochasticInputAt proposition_7_17 (by omega) hΛ
    (section73StochasticInputAt_of_three_le hd hΛ)

/-- **Lemma 7.18, the random form, for `d ≥ 3`**. -/
theorem lemma718RandomAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    lemma718RandomAt d Λ :=
  lemma718RandomAt_of_section73StochasticInputAt lemma_7_18 (by omega)
    (section73StochasticInputAt_of_three_le hd hΛ)

/-- **Theorem 7.16, the random form, for `d ≥ 3`**, given the boundary scale
`boundaryLipschitzScale_exists_statement` (Theorem 3.26 with Remark 3.13, not formalized). -/
theorem theorem716RandomAt_of_three_le (hscale : boundaryLipschitzScale_exists_statement)
    {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 < Λ) : theorem716RandomAt d Λ :=
  theorem716RandomAt_of_section73StochasticInputAt theorem_7_16 hscale (by omega) hΛ
    (section73StochasticInputAt_of_three_le hd hΛ.le)

end QSH
