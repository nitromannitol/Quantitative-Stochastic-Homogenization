import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxHeatGradientBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxHeatGradientEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxGradientDecayInterpolation
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticHeatTimeTail

/-!
# Large-time potential of the corrector flux

In dimensions at least three, the heat gradient has an integrable time decay
with a stochastic exponent above two.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

/-- The sharp and energy bounds interpolate to an integrable time rate in
dimensions at least three. -/
theorem exists_corrector_flux_heatGrad_bound_above_two (d : ℕ) (hd : 3 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
          (i k : Fin d) (x : Vec d) (T : ℝ), 2 ≤ T →
            OsBound P (fun a => |heatGradConv T i (fun y => representativeFlux φ a y k) x|)
              s (C * T ^ (-(1 / 2 + 3 * (d : ℝ) / 16))) := by
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨ε, A, hε, hA, henergy⟩ := exists_corrector_flux_heatGrad_energy_bound d hd₂ K hK
  let p := 2 + ε
  have hp : 2 < p := by dsimp [p]; linarith
  obtain ⟨q, hq₁, hq₂, hpq⟩ := exists_subquadratic_exponent_for_weighted_interpolation hp
  obtain ⟨B, hB, hsharp⟩ := exists_corrector_flux_heatGrad_bound d hd₂ K q hK
    (zero_lt_one.trans_le hq₁) hq₂
  let s := (q / (3 / 4)) * (p / (1 / 4)) / (q / (3 / 4) + p / (1 / 4))
  let C := B ^ (3 / 4 : ℝ) * A ^ (1 / 4 : ℝ)
  refine ⟨s, C, hpq, by dsimp [C]; positivity, ?_⟩
  intro P hP e he φ i k x T hT
  have hT₁ : 1 ≤ T := by linarith
  have hT₀ : 0 < T := zero_lt_one.trans_le hT₁
  have h := (hsharp P hP e he φ i k x T hT).weighted_geometric_mean
    (henergy P hP e he φ i k x T hT₁) (fun _ => abs_nonneg _)
    (show (0 : ℝ) < 3 / 4 by norm_num) (show (3 / 4 : ℝ) < 1 by norm_num)
  have hquarter : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
  rw [hquarter, Real.sqrt_eq_rpow, ← Real.rpow_neg hT₀.le] at h
  have hscale :
      (B * T ^ (-(1 / 2 + (d : ℝ) / 4))) ^ (3 / 4 : ℝ) *
        (A * T ^ (-(1 / 2) : ℝ)) ^ (1 / 4 : ℝ) =
      C * T ^ (-(1 / 2 + 3 * (d : ℝ) / 16)) := by
    rw [Real.mul_rpow hB.le (Real.rpow_nonneg hT₀.le _),
      Real.mul_rpow hA.le (Real.rpow_nonneg hT₀.le _), ← Real.rpow_mul hT₀.le,
      ← Real.rpow_mul hT₀.le]
    calc
      _ = C * (T ^ (-(1 / 2 + (d : ℝ) / 4) * (3 / 4)) *
          T ^ (-(1 / 2 : ℝ) * (1 / 4))) := by dsimp [C]; ring
      _ = _ := by rw [← Real.rpow_add hT₀]; ring_nf
  rw [hscale] at h
  exact h

/-- The time integral of the actual smoothed flux gradient has a tail above
two, and is well defined almost surely at each prescribed center. -/
theorem exists_corrector_flux_integrated_heatGrad_bound (d : ℕ) (hd : 3 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
          (i k : Fin d) (x : Vec d) (T : ℝ), 2 ≤ T →
            (∀ᵐ a ∂P, IntegrableOn
              (fun t => heatGradConv t i (fun y => representativeFlux φ a y k) x) (Ioi T)) ∧
            OsBound P (fun a => |∫ t in Ioi T,
              heatGradConv t i (fun y => representativeFlux φ a y k) x|)
              s (C * T ^ (1 / 2 - 3 * (d : ℝ) / 16)) := by
  obtain ⟨s, C, hs, hC, hbound⟩ := exists_corrector_flux_heatGrad_bound_above_two d hd K hK
  let p : ℝ := 3 * (d : ℝ) / 16 - 1 / 2
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < p := by dsimp [p]; linarith
  refine ⟨s, C / p, hs, div_pos hC hp, ?_⟩
  intro P hP e he φ i k x T hT
  let : IsProbabilityMeasure P := hP.1
  have hm := measurable_representativeFlux_heatGradKernel φ i k x
  have hpow : -(1 + p) = -(1 / 2 + 3 * (d : ℝ) / 16) := by dsimp [p]; ring
  have hamp : -p = 1 / 2 - 3 * (d : ℝ) / 16 := by dsimp [p]; ring
  simp only [heatGradConv_eq_kernel]
  have h := osBound_abs_integral_Ioi_of_rpow hm (show 1 ≤ s by linarith) hp hC
    (show 0 < T by linarith) fun t ht => by
      simpa only [heatGradConv_eq_kernel, hpow] using hbound P hP e he φ i k x t (hT.trans ht)
  simpa only [hamp] using h

end QSH
