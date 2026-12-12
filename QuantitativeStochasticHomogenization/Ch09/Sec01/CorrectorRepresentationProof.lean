import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationProbability
import QuantitativeStochasticHomogenization.AppE.PropositionE1Holds
import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationStatement

/-!
# The representation (9.3) of the corrector: proof of b23 (piece E9 of P4)

Filled gap: the derivation of (9.3), which the book gives only formally (AKM.txt 21580–21595,
"can be written formally"), in the form used at AKM.txt 23256 and restated as b23r
(`correctorRepresentation_9_3_statement`, convergence in probability). Following
the route sketched in batches/b23r-chk2.md (c) (lc-team-c), assembled as follows, with
`K = P̄(s', x − ·) − P̄(s, x − ·)`, its flux `F` (`kernelFlux`, `|F(y)| ≤ B e^{-c|y − x|²}`) and
`v_T = P(T)φ_e`.

* Integrability conjuncts: `corrector_ae_integrable_mul_kernelDiff` (Gaussian moments of `φ_e`)
  and `intervalIntegrable_integral_semigroupSolution_mul` (the bound `t^{-1/2}` of `u_e`).
* `(I_T)` (`corrector_ae_integral_semigroupSolution_eq`): almost surely, for every `T > 0`,
  `∫_0^T ∫ u_e(t, ·) K − ∫ φ_e K = −∫ φ_e P(T)K`.
* E1–E3 (`pairing_eq_neg_integral_kernelFlux_dot`): `∫ φ_e P(T)K = −∫ F · ∇v_T`, with `∇_yP` in
  its measurable version `gradYVersion`; hence
  `|∫_0^T ∫ u_e K − ∫ φ_e K| ≤ B ∫ e^{-c|y − x|²}|∇v_T(y)| dy`.
* E5–E8b (`tendsto_measure_lintegral_gradSemigroup`): the right side tends to `0` in probability.

Change of detail against sketch (c) item 3: see the module `CorrectorRepresentationScale` (the
`√T`-scale bound on `∇v_T` from (9.9) under the integral, no caloric extension of `v_T`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

open CorrectorRepresentation

/-- **The representation (9.3) of the corrector** (named input b23, restated form b23r): proof
of `correctorRepresentation_9_3_statement` by route b23r-chk2 (c); see the module docstring. -/
theorem correctorRepresentation_9_3 {d : ℕ} {Λ : ℝ} :
    correctorRepresentation_9_3_statement d Λ := by
  intro hd2 hΛ P G DxG DyG hdata e φ
  have hE1 := propositionE1_holds d Λ
  have hd : 0 < d := by omega
  obtain ⟨hsymm, hA⟩ := Estimate970.homogenizedMatrix_symm_bounds hdata.law hΛ
  refine ⟨?_, ?_⟩
  · filter_upwards [corrector_ae_integrable_mul_kernelDiff hdata.law hΛ φ] with a ha x s s' hs hs'
    refine ⟨ha x s s' hs hs', fun T hT => ?_⟩
    obtain ⟨CK, hCK, hKb⟩ := exists_kernelDiff_gaussBound hsymm hΛ hA x hs hs'
    exact intervalIntegrable_integral_semigroupSolution_mul hE1 hΛ a (hdata.family.green a)
      (hdata.family.sliceGradY a) e
      (integrable_of_gaussBound (continuous_kernelDiff _ x s s').aestronglyMeasurable hCK hKb)
      hT.le
  intro x s s' hs hs' ε hε
  have hne : min ε 1 ≠ ⊤ := ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
  set ε₀ : ℝ := (min ε 1).toReal with hε₀
  have hε0 : 0 < ε₀ := ENNReal.toReal_pos (lt_min hε one_pos).ne' hne
  have hle : ENNReal.ofReal ε₀ ≤ ε := by
    rw [hε₀, ENNReal.ofReal_toReal hne]
    exact min_le_left _ _
  obtain ⟨B, c, hB, hc, hF⟩ := exists_kernelFlux_gaussBound hsymm hΛ hA x hs hs'
  have hB1 : 0 < B + 1 := by linarith
  obtain ⟨CG, α, hCG, hα, hGa⟩ := exists_hasGaussianBound_cr hE1 hΛ
  have hmain := tendsto_measure_lintegral_gradSemigroup hE1 hΛ hd hdata φ x hc
    (div_pos hε0 hB1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmain
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  refine measure_mono_ae ?_
  filter_upwards [corrector_ae_integral_semigroupSolution_eq hE1 hΛ hdata e φ,
    corrector_ae_expWeight hΛ φ] with a hI hφ
  intro ha
  change ε ≤ edist _ _ at ha
  rw [edist_dist] at ha
  replace ha := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).1 (hle.trans ha)
  change ENNReal.ofReal (ε₀ / (B + 1)) ≤ _
  obtain ⟨hD, hDm, hDY⟩ := gradYVersion_data (hdata.family.green a) (hdata.family.sliceGradY a)
  have hpair := pairing_eq_neg_integral_kernelFlux_dot hsymm hA hE1 hΛ hD hDm hDY
    (hGa _ _ _ _ hD) hCG hα hφ.1 hφ.2 hT x hs hs'
  unfold kernelDiff at hpair
  rw [hI x s s' hs hs' T hT, Real.dist_eq, sub_sub_cancel_left, abs_neg, hpair, abs_neg] at ha
  have h1 : ENNReal.ofReal ε₀ ≤ (∫⁻ y, ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) *
      euclideanNorm (gradSemigroup (GreenGradientVersion.gradYVersion (G a))
        (φ.potential a) T y))) * ENNReal.ofReal (B + 1) := by
    calc ENNReal.ofReal ε₀
        ≤ ‖∫ y, dot (kernelFlux (homogenizedMatrix P) x s s' y) (gradSemigroup
            (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y)‖ₑ := by
          rw [← ofReal_norm, Real.norm_eq_abs]
          exact ENNReal.ofReal_le_ofReal ha
      _ ≤ ∫⁻ y, ‖dot (kernelFlux (homogenizedMatrix P) x s s' y) (gradSemigroup
            (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y)‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, ENNReal.ofReal (B + 1) * ENNReal.ofReal (Real.exp (-c * euclideanSq (y - x)) *
            euclideanNorm (gradSemigroup (GreenGradientVersion.gradYVersion (G a))
              (φ.potential a) T y)) := by
          refine lintegral_mono fun y => ?_
          rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul hB1.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hn := zero_le_euclideanNorm (gradSemigroup
            (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y)
          have he := (Real.exp_pos (-c * euclideanSq (y - x))).le
          refine (abs_dot_le_euclideanNorm_mul _ _).trans ?_
          calc _ ≤ (B * Real.exp (-c * euclideanSq (y - x))) * euclideanNorm (gradSemigroup
                (GreenGradientVersion.gradYVersion (G a)) (φ.potential a) T y) :=
                mul_le_mul_of_nonneg_right (hF y) hn
            _ ≤ _ := by nlinarith [mul_nonneg he hn]
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
  rw [ENNReal.ofReal_div_of_pos hB1]
  exact ENNReal.div_le_of_le_mul h1

end QSH
