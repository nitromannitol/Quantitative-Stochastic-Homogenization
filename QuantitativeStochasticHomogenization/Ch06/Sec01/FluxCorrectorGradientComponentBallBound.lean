import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxPairingRadius
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxWindowInputs
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedGradientBallBound

/-!
# Scalar gradient bounds on balls for flux correctors

The local energy and pairing bounds control every scalar component of the
heat-selected flux corrector gradient on a ball of positive integer radius.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- A common flux amplitude and pairing radius control each component of the
selected gradient on the ball of radius `n + 1`. -/
theorem exists_fluxCorrector_gradient_component_ball_bound (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) (n : ℕ) :
    ∃ ε C G κ A Cab T C₀ C₁ : ℝ,
      0 < ε ∧ 0 < C ∧ 0 ≤ G ∧ 0 < κ ∧ 0 ≤ A ∧ 0 ≤ Cab ∧ 0 < T ∧
      0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ (Y R : CoefficientField d K → ℝ),
          OsBound P Y (2 + ε) C ∧ (∀ a, 1 ≤ R a) ∧ OsBound P R d T ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
            (S : FluxCorrector φ), ∀ᵐ a ∂P,
              0 ≤ Y a ∧ ∀ i j k : Fin d,
                eLpNorm (fun x => S.grad a i j x k) 2
                    (volume.restrict (ball 0 ((n : ℝ) + 1))) ≤
                  2 * (2 * (volume (ball (0 : Vec d) (((n : ℝ) + 1) + 1)) ^
                        (1 / 2 : ℝ) * ENNReal.ofReal (K * (1 + Y a) + Cab)) +
                    ENNReal.ofReal (C₀ * (G * ((n : ℝ) + 1) ^ d *
                      (K * (1 + Y a) + Cab))) *
                      volume (ball (0 : Vec d) ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) +
                    ENNReal.ofReal (C₁ * (G * ((n : ℝ) + 1) ^ d *
                      (K * (1 + Y a) + Cab)) *
                      Real.log ((max ((n : ℝ) + 1) (R a)) ^ 2)) *
                      volume (ball (0 : Vec d) ((n : ℝ) + 1)) ^ (1 / 2 : ℝ) +
                    ENNReal.ofReal (C₁ / κ * A) *
                      volume (ball (0 : Vec d) ((n : ℝ) + 1)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨ε, C, _, hε, hC, _, hwindow⟩ :=
    exists_corrector_flux_window_bounds d hd K hK
  obtain ⟨κ, A, Cab, T, hκ, hA, hCab, hT, hpair⟩ :=
    exists_corrector_flux_pairing_radius d hd K hK
  obtain ⟨G, hG, hgaussian⟩ := gaussian_absolute_average_le_of_le_radius d
  obtain ⟨C₀, C₁, hC₀, hC₁, hheat⟩ :=
    exists_eLpNorm_heatSelectedGradient_ball_le d
  refine ⟨ε, C, G, κ, A, Cab, T, C₀, C₁, hε, hC, hG, hκ, hA, hCab, hT,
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
  let ρ : ℝ := (n : ℝ) + 1
  let R₀ : ℝ := max ρ (R a)
  have hρ : 1 ≤ ρ := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hR₀ : ρ ≤ R₀ := le_max_left _ _
  have hU : 0 ≤ U := by
    dsimp [U]
    exact add_nonneg (mul_nonneg (zero_le_one.trans hK.le) (add_nonneg zero_le_one hw.1)) hCab
  have hM : 0 ≤ G * ρ ^ d * U :=
    mul_nonneg (mul_nonneg hG (pow_nonneg (zero_le_one.trans hρ) d)) hU
  have hb (k : Fin d) : ∀ r : ℝ, 1 ≤ r →
      eLpNorm (fun y => g y k) 2 (volume.restrict (ball 0 r)) ≤
        volume (ball (0 : Vec d) r) ^ (1 / 2 : ℝ) * ENNReal.ofReal U :=
    (hw.2 Cab hCab c hc k).1
  have hgauss : ∀ k x, euclideanNorm x ≤ ρ →
      Integrable (fun y => euclideanHeatKernel 4 (x - y) * |g y k|) ∧
        ∫ y, euclideanHeatKernel 4 (x - y) * |g y k| ≤ G * ρ ^ d * U := by
    intro k x hx
    exact hgaussian (fun y => g y k) (hp.2.1.measurable k) U hU (hb k)
      4 ρ (by norm_num) hρ x hx
  have hmid : ∀ k, ∀ t ∈ Icc (1 : ℝ) (R₀ ^ 2), ∀ x ∈ ball (0 : Vec d) ρ,
      Integrable (fun y => euclideanHeatKernel (2 * t) (x - y) * |g y k|) ∧
        ∫ y, euclideanHeatKernel (2 * t) (x - y) * |g y k| ≤ G * ρ ^ d * U := by
    intro k t ht x hx
    have hx' : euclideanNorm x ≤ ρ := by
      have hx₀ : euclideanNorm (x - 0) < ρ := hx
      simpa only [sub_zero] using hx₀.le
    exact hgaussian (fun y => g y k) (hp.2.1.measurable k) U hU (hb k)
      (2 * t) ρ (by linarith [ht.1]) hρ x hx'
  have hpair' : ∀ k, HasScalePairingBound (fun y => g y k) R₀ A κ := by
    intro k
    exact (hp.1 k).mono (zero_lt_one.trans_le (hR a)) (le_max_right _ _) hA le_rfl hκ.le
  refine ⟨hw.1, ?_⟩
  intro i j k
  have h := hheat hp.2.1 hp.2.2 n hM hM hR₀ hA hκ hgauss hmid hpair' i j k
  refine h.trans ?_
  calc
    _ ≤ (2 * (volume (ball (0 : Vec d) (ρ + 1)) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) +
          ENNReal.ofReal (C₀ * (G * ρ ^ d * U)) * volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₁ * (G * ρ ^ d * U) * Real.log (R₀ ^ 2)) *
            volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₁ / κ * A) * volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ)) +
        (2 * (volume (ball (0 : Vec d) (ρ + 1)) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) +
          ENNReal.ofReal (C₀ * (G * ρ ^ d * U)) * volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₁ * (G * ρ ^ d * U) * Real.log (R₀ ^ 2)) *
            volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (C₁ / κ * A) * volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ)) := by
              gcongr <;> exact hb _ _ (hρ.trans (le_add_of_nonneg_right zero_le_one))
    _ = _ := by dsimp [U, ρ, R₀]; ring

end QSH
