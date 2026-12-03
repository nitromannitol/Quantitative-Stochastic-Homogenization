import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof
import QuantitativeStochasticHomogenization.Ch06.Sec01.HighContrastEnergyBounds
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxLinear

/-!
# A stochastic radius for corrector flux pairings

For each law, a single high-contrast homogenization scale controls the pairings of the flux
of every unit-slope corrector. The center is the homogenized flux, and the heat-selected
gradient is unchanged when the representative is shifted to this center.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

open _root_.Homogenization hiding euclideanBall Vec Mat euclideanNorm
open _root_.Homogenization.HighContrast

/-- A law admits a common stretched-exponential radius for the centered flux pairings. -/
theorem exists_corrector_flux_pairing_radius (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ κ A Cab T : ℝ, 0 < κ ∧ 0 ≤ A ∧ 0 ≤ Cab ∧ 0 < T ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ R : CoefficientField d K → ℝ, Measurable R ∧ (∀ a, 1 ≤ R a) ∧
          OsBound P R d T ∧ ∀ (e : Vec d), euclideanNorm e = 1 →
            ∀ (φ : Corrector P e) (S : FluxCorrector φ), ∃ c : Vec d,
              (∀ k, |c k| ≤ Cab) ∧ ∀ᵐ a ∂P,
                (∀ k, HasScalePairingBound
                  (fun y => ((coefficientRepresentative a y).mulVec (e + φ.grad a y)) k - c k)
                  (R a) A κ) ∧
                HeatFormulaHypotheses (fun y =>
                  (coefficientRepresentative a y).mulVec (e + φ.grad a y) - c) ∧
                IsHeatSelectedFluxGradient (fun y =>
                  (coefficientRepresentative a y).mulVec (e + φ.grad a y) - c) (S.grad a) := by
  have hK1 : 1 ≤ K := hK.le
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨κ, C₀, hκ, hC₀, hpk⟩ := exists_highContrastCorrectorPackage d hd
  obtain ⟨A, Cab, hA, hCab, hpair⟩ := exists_uniform_flux_pairing d hd K hK1 hκ hC₀.le
  have hC1 : 0 < 2 * (C₀ * (2 + K / 1) ^ C₀) := by positivity
  refine ⟨κ, A, Cab, (8 : ℝ) ^ (d : ℝ)⁻¹ * (2 * (C₀ * (2 + K / 1) ^ C₀)),
    hκ, hA, hCab, mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC1, ?_⟩
  intro P hP
  have hprob : IsProbabilityMeasure P := hP.1
  obtain ⟨pk⟩ := hpk K hK1 P hP
  let R : CoefficientField d K → ℝ := fun a => 2 * pk.X (toHighContrast hK1 a)
  have hRm : Measurable R := (pk.measurable_X.comp (measurable_toHighContrast hK1)).const_mul 2
  refine ⟨R, hRm, (fun a => by dsimp [R]; have := pk.one_le_X (toHighContrast hK1 a); linarith), ?_, ?_⟩
  · apply osBound_of_tail hRm hdpos le_rfl hC1
    intro t ht
    simpa only [R, Real.rpow_one, div_one] using
      (pk.measure_scaledX_le hP (B := 2) (p := 1) (by norm_num) (by norm_num) hC₀.le ht)
  intro e he φ S
  let c : Vec d := matVecMul pk.abar e
  have hpa := hpair P pk hP e he φ
  have hc : ∀ k, |c k| ≤ Cab := by
    obtain ⟨a, ha⟩ := hpa.exists
    exact ha.2.1
  refine ⟨c, hc, ?_⟩
  filter_upwards [hpa, ae_heatFormulaHypotheses_representativeFlux hd hK hP he φ,
    S.heat_selected] with a ha hg hS
  let δ : Vec d := c - meanFlux φ
  let f : Vec d → Vec d := fun y => (coefficientRepresentative a y).mulVec (e + φ.grad a y) - c
  have hf : ∀ k, (fun y => f y k) = fun y => representativeFlux φ a y k - δ k := by
    intro k
    funext y
    simp only [f, δ, c, representativeFlux, Pi.sub_apply]
    ring
  have hpairf : ∀ k, HasScalePairingBound (fun y => f y k) (R a) A κ := ha.2.2
  have hm : ∀ k, Measurable (fun y => f y k) := by
    intro k
    rw [hf k]
    exact (hg.measurable k).sub_const _
  have hmoment : ∀ k, HasGaussianMoments (fun y => f y k) := by
    intro k
    rw [hf k]
    exact (hg.moments k).sub_const (hg.measurable k) _
  have hRpos : 0 < R a := lt_of_lt_of_le one_pos (by dsimp [R]; have := pk.one_le_X (toHighContrast hK1 a); linarith)
  refine ⟨hpairf, ⟨hm, ?_, hmoment, fun k i j =>
    (hpairf k).hasHeatHessianDecay hRpos hA hκ (hm k) (hmoment k) i j⟩, ?_⟩
  · intro k r
    rw [hf k]
    exact (hg.memLp_ball k r).sub (memLp_const _)
  · apply hS.of_ae_eq_add_const (meanFlux φ - c)
    filter_upwards [representativeFlux_ae_eq φ a] with y hy
    ext k
    have hk := congrFun hy k
    simp only [representativeFlux, Pi.add_apply, Pi.sub_apply] at hk ⊢
    linarith

end QSH
