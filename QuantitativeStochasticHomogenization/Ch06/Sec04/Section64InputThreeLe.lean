import QuantitativeStochasticHomogenization.Ch06.Sec04.Section63InputThreeLe
import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomFormsConvex

/-!
# The stochastic input of Section 6.4 for `d ≥ 3`, and the random forms of 6.17, 6.18, 6.19

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4: Remark 6.5, (6.25), (6.46)-(6.47) and the layer norms of width `ρ ≥ R(ε)`
of (6.63) ("By Theorem 4.1, (3.87) and Lemma A.4"), for `d > 2`.

The stochastic input `section64StochasticInputAt d Λ` for `d ≥ 3` and `Λ ≥ 1` is assembled from
proved pieces, with one choice of stationary correctors `R` (`exists_stationaryCorrectorFields`):

* `X_{ε,p}(U)` of (6.23) is bounded by `R.twoScaleBound` (`ae_twoScaleXOn_le`,
  `osBound_twoScaleBound`, Remark 6.5);
* `X¹_ε` and `X²_ε` of (6.46) by `3^{1/q}` times the layer majorants of width `3R(ε)` of the cube
  bounds of `φ` and `∇φ` (`ae_boundaryLayerCorrectorX_le`, `ae_boundaryLayerCorrectorGradX_le`);
* the layer norms of width `ρ` of `φ^ε` and `(∇φ)(·/ε)` by the layer majorants of width `ρ`
  (`ae_layerCorrectorX_le`, `ae_layerCorrectorGradX_le`);
* `X p ε ρ` is the sum of the three majorants of the correctors and `Y p ε ρ` the sum of the two
  majorants of the gradients; the almost sure event is the intersection of the six events, all
  for the corrector data `D` of `R.ae_correctorData`.

For `d ≠ 2`, `twoScaleIntegrabilityExponent d s δ = 2 + δ`, `correctorSizeFactor d ε = 1` and
`R(ε) = ε`, so all bounds are `O_{2+δ}`, both widths `3R(ε)` and `ρ` are at least `ε`, and the
constants of `exists_osBound_layerCorrMajorant_uniform` and
`exists_osBound_layerGradMajorant_uniform` (chosen before the law) serve for both widths. The
constant `C p` is chosen for each `p > 2` (`choose`).

* `section64StochasticInputAt_of_three_le`: the input for `d ≥ 3`.
* `proposition618RandomAt_of_three_le`, `proposition619RandomAt_of_three_le`,
  `theorem617RandomAt_of_three_le`: the random forms of Propositions 6.18, 6.19 and Theorem 6.17
  for `d ≥ 3`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The stochastic input of Section 6.4 for `d ≥ 3`** (Remark 6.5, (6.25), (6.46)-(6.47) and the
layer norms of (6.63)): `δ` and the stationary correctors are those of
`exists_stationaryCorrectorFields`; `X p ε ρ` is the sum of the majorants of `X_{ε,p}(U)`, `X¹_ε`
and of the layer norm of width `ρ` of `φ^ε`, `Y p ε ρ` the sum of the majorants of `X²_ε` and of
the layer norm of width `ρ` of `(∇φ)(·/ε)`; all are `O_{2+δ}` with constants depending on
`d, Λ, U, p` only. -/
theorem section64StochasticInputAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    section64StochasticInputAt d Λ := by
  have hd0 : 0 < d := by omega
  have hd2 : d ≠ 2 := by omega
  obtain ⟨δ, C, hδ, hC, hR⟩ := exists_stationaryCorrectorFields hd hΛ
  refine ⟨δ, hδ, fun s _ _ U hU hUb => ?_⟩
  have hs : (1 : ℝ) ≤ 2 + δ := by linarith
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hUb
  have hU' : ∀ x ∈ U, ∀ i, |x i| ≤ max R₁ 0 := fun x hx i => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans ((hR₁ x hx).trans (le_max_left _ _))
  -- for each `p > 2`, one constant for the five majorants, chosen before the law
  have hK : ∀ p : ℝ≥0∞, ∃ K : ℝ, 0 < K ∧ (2 < p →
      ∀ (P : Measure (CoefficientField d Λ)) (R : StationaryCorrectorFields P δ C),
      LawHypotheses P → ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ ρ →
      OsBound P (fun a => R.twoScaleBound (max R₁ 0) p ε a +
          3 ^ (1 / dualExponent p) * layerMajorant U (3 * boundaryLayerWidth d ε) ε
            (dualExponent p) (R.corrCubeBound ε) a +
          layerMajorant U ρ ε (dualExponent p) (R.corrCubeBound ε) a) (2 + δ) K ∧
        OsBound P (fun a => 3 ^ (1 / dualExponent p) *
            layerMajorant U (3 * boundaryLayerWidth d ε) ε (dualExponent p) R.gradCubeBound a +
          layerMajorant U ρ ε (dualExponent p) R.gradCubeBound a) (2 + δ) K) := by
    intro p
    by_cases hp : 2 < p
    · obtain ⟨K₁, hK₁, h₁⟩ :=
        StationaryCorrectorFields.exists_osBound_layerCorrMajorant_uniform (Λ := Λ) hδ hC hd hU
          hUb hp
      obtain ⟨K₂, hK₂, h₂⟩ :=
        StationaryCorrectorFields.exists_osBound_layerGradMajorant_uniform (Λ := Λ) hδ hC hd hU
          hUb hp
      have hc₃ : (0 : ℝ) < 3 ^ (1 / dualExponent p) := by positivity
      have hT : 0 < twoScaleBoundConstant d δ C (max R₁ 0) (dualExponent p) :=
        twoScaleBoundConstant_pos hd0 hC (le_max_right R₁ 0) _
      have h1 := mul_pos hc₃ hK₁
      have h2 := mul_pos hc₃ hK₂
      refine ⟨twoScaleBoundConstant d δ C (max R₁ 0) (dualExponent p) +
          3 ^ (1 / dualExponent p) * K₁ + K₁ + 3 ^ (1 / dualExponent p) * K₂ + K₂,
        by linarith, fun _ P R hP ε ρ hε hε2 hρ => ?_⟩
      have h3 : boundaryLayerWidth d ε ≤ 3 * boundaryLayerWidth d ε := by
        rw [boundaryLayerWidth_eq_of_three_le hd]
        linarith
      have hA := R.osBound_twoScaleBound hP hd0 hδ.le (le_max_right R₁ 0) hp hε (by linarith)
      have hB := (h₁ P R hP ε _ hε hε2 h3).const_mul hc₃
      have hB' := h₁ P R hP ε ρ hε hε2 hρ
      have hG := (h₂ P R hP ε _ hε hε2 h3).const_mul hc₃
      have hG' := h₂ P R hP ε ρ hε hε2 hρ
      exact ⟨(osBound_add (osBound_add hA hB hs) hB' hs).mono_scale (by linarith),
        (osBound_add hG hG' hs).mono_scale (by linarith)⟩
    · exact ⟨1, one_pos, fun h => absurd h hp⟩
  choose K hK0 hK using hK
  refine ⟨K, hK0, fun P hP => ?_⟩
  obtain ⟨R⟩ := hR P hP
  refine ⟨fun p ε ρ a => R.twoScaleBound (max R₁ 0) p ε a +
      3 ^ (1 / dualExponent p) * layerMajorant U (3 * boundaryLayerWidth d ε) ε
        (dualExponent p) (R.corrCubeBound ε) a +
      layerMajorant U ρ ε (dualExponent p) (R.corrCubeBound ε) a,
    fun p ε ρ a => 3 ^ (1 / dualExponent p) *
        layerMajorant U (3 * boundaryLayerWidth d ε) ε (dualExponent p) R.gradCubeBound a +
      layerMajorant U ρ ε (dualExponent p) R.gradCubeBound a,
    fun p hp ε ρ hε hε2 hρ => ?_, ?_⟩
  · -- the `O_{2+δ}` bounds: (6.25), (6.47) and the layer norms of width `ρ`
    simp only [twoScaleIntegrabilityExponent, correctorSizeFactor, hd2, ↓reduceIte, mul_one]
    exact hK p hp P R hP ε ρ hε hε2 hρ
  · -- one event and one `D` for every `p`, `ε`, `ρ`: the six almost sure bounds
    beta_reduce
    filter_upwards [R.ae_correctorData, R.ae_twoScaleXOn_le hP hU',
      R.ae_boundaryLayerCorrectorX_le hP hd hUb, R.ae_layerCorrectorX_le hP hUb,
      R.ae_boundaryLayerCorrectorGradX_le hP hd hUb, R.ae_layerCorrectorGradX_le hP hUb]
      with a hD hX hX₁ hL hX₂ hLG
    obtain ⟨D, hDφ, hDDφ, hDS, -⟩ := hD
    refine ⟨D, fun p hp ε ρ hε hε2 hρ => ?_⟩
    rw [boundaryLayerWidth_eq_of_three_le hd] at hρ
    have hρ0 : 0 < ρ := hε.trans_le hρ
    have hw : 0 ≤ 3 * boundaryLayerWidth d ε := by
      rw [boundaryLayerWidth_eq_of_three_le hd]
      linarith
    have hc₃ : (0 : ℝ) ≤ 3 ^ (1 / dualExponent p) := by positivity
    have n0 := R.twoScaleBound_nonneg (max R₁ 0) p hε.le a
    have n1 := mul_nonneg hc₃ (layerMajorant_nonneg U hw hε.le (dualExponent p)
      (R.corrCubeBound_nonneg ε) a)
    have n2 := layerMajorant_nonneg U hρ0.le hε.le (dualExponent p) (R.corrCubeBound_nonneg ε) a
    have m1 := mul_nonneg hc₃ (layerMajorant_nonneg U hw hε.le (dualExponent p)
      R.gradCubeBound_nonneg a)
    have m2 := layerMajorant_nonneg U hρ0.le hε.le (dualExponent p) R.gradCubeBound_nonneg a
    refine ⟨(hX D.φ D.S hDφ hDS p hp ε hε hε2).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hX₁ D hDφ p hp ε hε hε2).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hL D hDφ p hp ρ ε hε hε2 hρ0).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hX₂ D hDDφ p hp ε hε hε2).trans (ENNReal.ofReal_le_ofReal (by linarith)),
      (hLG D hDDφ p hp ρ ε hε hε2 hρ0).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩

/-- **Proposition 6.18, the random form, for `d ≥ 3`**. -/
theorem proposition618RandomAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    proposition618RandomAt d Λ :=
  proposition618RandomAt_of_section64StochasticInputAt (by omega) hΛ
    (section64StochasticInputAt_of_three_le hd hΛ)

/-- **Proposition 6.19, the random form, for `d ≥ 3`**. -/
theorem proposition619RandomAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    proposition619RandomAt d Λ :=
  proposition619RandomAt_of_section64StochasticInputAt (by omega) hΛ
    (section64StochasticInputAt_of_three_le hd hΛ)

/-- **Theorem 6.17, the random form, for `d ≥ 3`**. -/
theorem theorem617RandomAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    theorem617RandomAt d Λ :=
  theorem617RandomAt_of_section64StochasticInputAt (by omega) hΛ
    (section64StochasticInputAt_of_three_le hd hΛ)

end QSH
