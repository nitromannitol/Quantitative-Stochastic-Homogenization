import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxShortPotential
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatPotentialShortTimeProduct
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialTimeProduct
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialStationaryRepresentative
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPrinted

/-!
# The full-time stationary flux corrector

The local flux energy controls small times and the sharp large-time decay
gives almost-sure integrability over the remaining times.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- Under the full law hypotheses in dimensions at least three, the
heat-gradient formula of the given flux is locally absolutely integrable
over all positive times. -/
theorem Corrector.ae_integrable_prod_heatGradConv {d : ℕ} (hd : 3 ≤ d)
    {K : ℝ} (hK : 1 < K) {P : Measure (CoefficientField d K)} (hP : LawHypotheses P)
    {e : Vec d} (he : euclideanNorm e = 1) (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ (r : ℝ) (i k : Fin d),
      Integrable (fun p : Vec d × ℝ => heatGradConv p.2 i (fun y => representativeFlux φ a y k) p.1)
        ((volume.restrict (ball 0 r)).prod (volume.restrict (Ioi 0))) := by
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨_, _, _, _, hgrowth⟩ := exists_corrector_flux_quadratic_growth d hd₂ K hK
  obtain ⟨Y, _, hY⟩ := hgrowth P hP
  let μ (n : ℕ) : Measure (Vec d) := volume.restrict (ball 0 ((n : ℝ) + 2))
  have hlarge : ∀ᵐ a ∂P, ∀ (n : ℕ) (i k : Fin d),
      Integrable (fun p : Vec d × ℝ =>
        heatGradConv p.2 i (fun y => representativeFlux φ a y k) p.1)
        ((μ n).prod (volume.restrict (Ioi 2))) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
    let : IsFiniteMeasure (μ n) := isFiniteMeasure_restrict.mpr
      (volume_ball_zero_lt_top (d := d) _).ne
    have hm : 0 < (μ n).real univ := by
      change 0 < (volume.restrict (ball (0 : Vec d) ((n : ℝ) + 2))).real univ
      rw [measureReal_def, Measure.restrict_apply_univ]
      exact ENNReal.toReal_pos (volume_ball_zero_pos (d := d) (by positivity)).ne'
        (volume_ball_zero_lt_top (d := d) _).ne
    exact φ.ae_integrable_prod_largeTime_heatGradConv hd hK hP he i k le_rfl (μ n) hm
  filter_upwards [hlarge, hY e he φ, ae_heatFormulaHypotheses_representativeFlux_printed hd₂ hK hP he φ]
    with a ha hya hm
  intro r i k
  obtain ⟨n, hn⟩ := exists_nat_ge r
  let F : Vec d → ℝ := fun y => representativeFlux φ a y k
  let f : Vec d → ℝ := fun y => F y + (meanFlux φ) k
  have hf : Measurable f := (hm.measurable k).add_const _
  let M := volume.real (ball (0 : Vec d) 1) * (K * (1 + Y a)) ^ 2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hball (R : ℝ) (hR : 1 ≤ R) :
      ∫⁻ y in ball 0 R, ‖f y‖ₑ ^ 2 ≤ ENNReal.ofReal (M * R ^ d) := by
    simpa [M, f, F, representativeFlux] using hya.2 k R hR
  have hr : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have htr : (2 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let ν : Measure ℝ := volume.restrict (Ioc 0 2)
  have hshort : Integrable (fun p : Vec d × ℝ => heatGradConv p.2 i F p.1) ((μ n).prod ν) := by
    apply (integrable_prod_shortTime_heatGradConv hf hM (by norm_num) hball i hr
      (by norm_num) htr).congr
    have ht : ∀ᵐ p ∂(μ n).prod ν, p.2 ∈ Ioc (0 : ℝ) 2 :=
      (Measure.quasiMeasurePreserving_snd (μ := μ n)).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ht] with p hp
    exact heatGradConv_add_const hp.1 i p.1
      ((hm.moments k).integrable_heatGrad_mul hp.1 i (hm.measurable k) p.1) (meanFlux φ k)
  have hu : Ioc (0 : ℝ) 2 ∪ Ioi 2 = Ioi 0 := by
    ext t
    constructor
    · rintro (ht | ht)
      · exact ht.1
      · exact lt_trans (by norm_num : (0 : ℝ) < 2) ht
    · intro ht
      by_cases h : t ≤ 2
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hdis : Disjoint (Ioc (0 : ℝ) 2) (Ioi 2) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂
  have hfull : Integrable (fun p : Vec d × ℝ => heatGradConv p.2 i F p.1)
      ((μ n).prod (volume.restrict (Ioi 0))) := by
    rw [← hu, Measure.restrict_union hdis measurableSet_Ioi, Measure.prod_add]
    exact hshort.add_measure (ha n i k)
  exact hfull.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (ball_subset_ball_of_le (by linarith)) le_rfl) le_rfl)

/-- In dimensions at least three, the stationary heat formula defines a flux
corrector with the prescribed corrector's gradient. -/
def FluxCorrector.fullHeatRepresentative {d : ℕ} (hd : 3 ≤ d)
    {K : ℝ} (hK : 1 < K) {P : Measure (CoefficientField d K)} (hP : LawHypotheses P)
    {e : Vec d} (he : euclideanNorm e = 1) {φ : Corrector P e} (S : FluxCorrector φ) :
    FluxCorrector φ :=
  S.stationaryHeatRepresentative (by omega)
    (ae_heatFormulaHypotheses_representativeFlux_printed (by omega) hK hP he φ)
    (φ.ae_integrable_prod_heatGradConv hd hK hP he)

end QSH
