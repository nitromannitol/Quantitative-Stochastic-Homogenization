import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxPairingRadius
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxWindowInputs
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedGradientUnitBallBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxLogarithmicTail

/-!
# Scalar gradient bounds for flux correctors

The local heat estimate combines a common flux energy bound with the common
pairing radius for all unit-slope correctors.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- A common random flux amplitude and pairing radius bound every scalar component
of the gradient of each given unit-slope flux corrector on the unit ball. -/
theorem exists_fluxCorrector_gradient_component_bound (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ ε C Kg κ A Cab T C₀ C₁ : ℝ,
      0 < ε ∧ 0 < C ∧ 0 ≤ Kg ∧ 0 < κ ∧ 0 ≤ A ∧ 0 ≤ Cab ∧ 0 < T ∧
      0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ (Y R : CoefficientField d K → ℝ),
          OsBound P Y (2 + ε) C ∧ (∀ a, 1 ≤ R a) ∧ OsBound P R d T ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
            (S : FluxCorrector φ), ∀ᵐ a ∂P,
              0 ≤ Y a ∧ ∀ i j k : Fin d,
                eLpNorm (fun x => S.grad a i j x k) 2 (volume.restrict (ball 0 1)) ≤
                  2 * (2 * (volume (ball (0 : Vec d) 2) ^ (1 / 2 : ℝ) *
                      ENNReal.ofReal (K * (1 + Y a) + Cab)) +
                    ENNReal.ofReal (C₀ * (Kg * (K * (1 + Y a) + Cab))) *
                      volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ) +
                    ENNReal.ofReal (C₁ * (Kg * (K * (1 + Y a) + Cab)) *
                      Real.log (R a ^ 2)) * volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ) +
                    ENNReal.ofReal (C₁ / κ * A) *
                      volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ)) := by
  obtain ⟨ε, C, Kg, hε, hC, hKg, hwindow⟩ :=
    exists_corrector_flux_window_bounds d hd K hK
  obtain ⟨κ, A, Cab, T, hκ, hA, hCab, hT, hpair⟩ :=
    exists_corrector_flux_pairing_radius d hd K hK
  obtain ⟨C₀, C₁, hC₀, hC₁, hheat⟩ :=
    exists_eLpNorm_heatSelectedGradient_unitBall_le d
  refine ⟨ε, C, Kg, κ, A, Cab, T, C₀, C₁, hε, hC, hKg, hκ, hA, hCab, hT,
    hC₀, hC₁, ?_⟩
  intro P hP
  obtain ⟨Y, hY, hwindow⟩ := hwindow P hP
  obtain ⟨R, _hRm, hR, hRo, hpair⟩ := hpair P hP
  refine ⟨Y, R, hY, hR, hRo, ?_⟩
  intro e he φ S
  obtain ⟨c, hc, hpair⟩ := hpair e he φ S
  filter_upwards [hwindow e he φ, hpair] with a hw hp
  let g : Vec d → Vec d := fun y =>
    (coefficientRepresentative a y).mulVec (e + φ.grad a y) - c
  let U : ℝ := K * (1 + Y a) + Cab
  have hU : 0 ≤ U := by
    dsimp [U]
    exact add_nonneg (mul_nonneg (zero_le_one.trans hK.le) (add_nonneg zero_le_one hw.1)) hCab
  have hM : 0 ≤ Kg * U := mul_nonneg hKg hU
  have hgauss : ∀ k x, euclideanNorm x ≤ 1 →
      Integrable (fun y => euclideanHeatKernel 4 (x - y) * |g y k|) ∧
        ∫ y, euclideanHeatKernel 4 (x - y) * |g y k| ≤ Kg * U := by
    intro k x hx
    exact (hw.2 Cab hCab c hc k).2 4 (by norm_num) x hx
  have hmid : ∀ k, ∀ t ∈ Icc (1 : ℝ) (R a ^ 2), ∀ x ∈ ball (0 : Vec d) 1,
      Integrable (fun y => euclideanHeatKernel (2 * t) (x - y) * |g y k|) ∧
        ∫ y, euclideanHeatKernel (2 * t) (x - y) * |g y k| ≤ Kg * U := by
    intro k t ht x hx
    have hx' : euclideanNorm x ≤ 1 := by
      have hx₀ : euclideanNorm (x - 0) < 1 := hx
      simpa only [sub_zero] using hx₀.le
    exact (hw.2 Cab hCab c hc k).2 (2 * t) (by linarith [ht.1]) x hx'
  have hb (k : Fin d) : eLpNorm (fun y => g y k) 2 (volume.restrict (ball 0 2)) ≤
      volume (ball (0 : Vec d) 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal U :=
    (hw.2 Cab hCab c hc k).1 2 (by norm_num)
  refine ⟨hw.1, ?_⟩
  intro i j k
  have h := hheat hp.2.1 hp.2.2 hM hM (hR a) hA hκ hgauss hmid hp.1 i j k
  refine h.trans ?_
  calc
    _ ≤ (2 * (volume (ball (0 : Vec d) 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) +
          ENNReal.ofReal (C₀ * (Kg * U)) * volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₁ * (Kg * U) * Real.log (R a ^ 2)) *
            volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₁ / κ * A) * volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ)) +
        (2 * (volume (ball (0 : Vec d) 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) +
          ENNReal.ofReal (C₀ * (Kg * U)) * volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₁ * (Kg * U) * Real.log (R a ^ 2)) *
            volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₁ / κ * A) * volume (ball (0 : Vec d) 1) ^ (1 / 2 : ℝ)) := by
              gcongr <;> exact hb _
    _ = _ := by dsimp [U]; ring

end QSH
