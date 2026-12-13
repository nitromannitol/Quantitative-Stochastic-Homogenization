import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomTwoScaleX
import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomLayerBounds
import QuantitativeStochasticHomogenization.Ch06.Sec03.RandomForms

/-!
# The stochastic input of Section 6.3 for `d ≥ 3`, and the random forms of 6.11, 6.13, 6.15

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3: Remark 6.5, (6.25) ("By Theorem 4.1, Proposition 6.2 and Lemma A.4") and
(6.46)-(6.47) ("By Theorem 4.1, (3.87) and Lemma A.4"), for `d > 2`.

The stochastic input `section63StochasticInputAt d Λ` for `d ≥ 3` and `Λ ≥ 1` is assembled from
proved pieces, with one choice of stationary correctors `R` (`exists_stationaryCorrectorFields`):

* `X_{ε,p}(U)` of (6.23) is bounded by `R.twoScaleBound` (`ae_twoScaleXOn_le`,
  `osBound_twoScaleBound`, Remark 6.5);
* `X¹_ε` and the flux layer norm of (6.46) by `3^{1/q}` times the layer majorants of width
  `3R(ε)` of the cube bounds of `φ` and `S`, and `X²_ε` by the one of `∇φ`
  (`ae_boundaryLayerCorrectorX_le`, `ae_boundaryLayerFluxX_le`,
  `ae_boundaryLayerCorrectorGradX_le`, (6.47));
* `X ε` is the sum of the first three majorants and `Y ε` the last one; the almost sure event is
  the intersection of the five events, all for the corrector data `D` of `R.ae_correctorData`.

For `d ≠ 2`, `twoScaleIntegrabilityExponent d s δ = 2 + δ` and `correctorSizeFactor d ε = 1`, so
all bounds are `O_{2+δ}` and the triangle inequality `osBound_add` (`2 + δ ≥ 1`) adds them.

The constants of the layer majorants are those of `exists_osBound_layerMajorant_uniform`
(Lemma A.4 for the layer sums with the constant chosen before the probability space), as the
statement of the input needs one constant for every law.

* `section63StochasticInputAt_of_three_le`: the input for `d ≥ 3`.
* `lemma613RandomAt_of_three_le`, `theorem611RandomAt_of_three_le`,
  `theorem615RandomAt_of_three_le`: the random forms of Lemma 6.13, Theorem 6.11 and
  Theorem 6.15 for `d ≥ 3`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The layer majorant of nonnegative per-cube bounds is nonnegative. -/
theorem layerMajorant_nonneg {Ω : Type*} (U : Set (Vec d)) {ρ ε : ℝ} (hρ : 0 ≤ ρ)
    (hε : 0 ≤ ε) (q : ℝ) {B : Fin d → LatticeIndex d → Ω → ℝ} (hB : ∀ k n ω, 0 ≤ B k n ω)
    (ω : Ω) : 0 ≤ layerMajorant U ρ ε q B ω :=
  Finset.sum_nonneg fun k _ => Real.rpow_nonneg (mul_nonneg
    (mul_nonneg (inv_nonneg.2 hρ) (pow_nonneg hε d))
    (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (hB k n ω) q)) _

namespace StationaryCorrectorFields

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {δ C : ℝ}

/-- The majorant `twoScaleBound` of `X_{ε,p}` is nonnegative. -/
theorem twoScaleBound_nonneg (R : StationaryCorrectorFields P δ C) (R₀ : ℝ) (p : ℝ≥0∞)
    {ε : ℝ} (hε : 0 ≤ ε) (a : CoefficientField d Λ) : 0 ≤ R.twoScaleBound R₀ p ε a :=
  Real.rpow_nonneg (Finset.sum_nonneg fun n _ => mul_nonneg (pow_nonneg hε d)
    (Real.rpow_nonneg (R.twoScaleCubeBound_nonneg ε n a) _)) _

end StationaryCorrectorFields

/-- **The stochastic input of Section 6.3 for `d ≥ 3`** (Remark 6.5, (6.25), and (6.46)-(6.47)):
`δ` and the stationary correctors are those of `exists_stationaryCorrectorFields`; `X ε` is the
sum of the majorants of `X_{ε,p}(U)`, `X¹_ε` and of the flux layer norm, `Y ε` the majorant of
`X²_ε`; all are `O_{2+δ}` with constants depending on `d, Λ, U, p` only. -/
theorem section63StochasticInputAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    section63StochasticInputAt d Λ := by
  have : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  have hd2 : d ≠ 2 := by omega
  obtain ⟨δ, C, hδ, hC, hR⟩ := exists_stationaryCorrectorFields hd hΛ
  refine ⟨δ, hδ, fun s p _ _ hp U hU hUb => ?_⟩
  have hq : 0 < dualExponent p := dualExponent_pos hp
  have hs : (1 : ℝ) ≤ 2 + δ := by linarith
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hUb
  have hU' : ∀ x ∈ U, ∀ i, |x i| ≤ max R₁ 0 := fun x hx i => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans ((hR₁ x hx).trans (le_max_left _ _))
  -- the scales of the cube bounds of `φ`, `S` and `∇φ` (R3), independent of the law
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
  · -- the `O_{2+δ}` bounds: (6.25) and (6.47)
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
    filter_upwards [R.ae_correctorData, R.ae_twoScaleXOn_le hP hU',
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

/-- **Lemma 6.13, the random form, for `d ≥ 3`**. -/
theorem lemma613RandomAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    lemma613RandomAt d Λ :=
  lemma613RandomAt_of_section63StochasticInputAt (by omega)
    (section63StochasticInputAt_of_three_le hd hΛ)

/-- **Theorem 6.11, the random form, for `d ≥ 3`**. -/
theorem theorem611RandomAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    theorem611RandomAt d Λ :=
  theorem611RandomAt_of_section63StochasticInputAt (by omega) hΛ
    (section63StochasticInputAt_of_three_le hd hΛ)

/-- **Theorem 6.15, the random form, for `d ≥ 3`**. -/
theorem theorem615RandomAt_of_three_le {Λ : ℝ} (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    theorem615RandomAt d Λ :=
  theorem615RandomAt_of_section63StochasticInputAt (by omega) hΛ
    (section63StochasticInputAt_of_three_le hd hΛ)

end QSH
