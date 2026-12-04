import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialLargeTimeL2

/-!
# Absolute time integrability of the large-time flux potential

The stochastic tail estimate also controls the integral of the absolute
heat gradient. This supplies spatial domination for the truncation limit.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

/-- At each prescribed center the absolute time integral of the actual
smoothed flux gradient has a stochastic tail above two. -/
theorem exists_corrector_flux_integrated_abs_heatGrad_bound (d : ℕ) (hd : 3 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
          (i k : Fin d) (x : Vec d) (T : ℝ), 2 ≤ T →
            OsBound P (fun a => ∫ t in Ioi T,
              |heatGradConv t i (fun y => representativeFlux φ a y k) x|)
              s (C * T ^ (1 / 2 - 3 * (d : ℝ) / 16)) := by
  obtain ⟨s, C, hs, hC, hbound⟩ := exists_corrector_flux_heatGrad_bound_above_two d hd K hK
  let p : ℝ := 3 * (d : ℝ) / 16 - 1 / 2
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < p := by dsimp [p]; linarith
  refine ⟨s, C / p, hs, div_pos hC hp, ?_⟩
  intro P hP e he φ i k x T hT
  let : IsProbabilityMeasure P := hP.1
  let F (t : ℝ) (a : CoefficientField d K) :=
    |heatGradConv t i (fun y => representativeFlux φ a y k) x|
  have hm : Measurable (Function.uncurry F) := by
    simpa only [F, Function.uncurry_def, heatGradConv_eq_kernel] using
      (measurable_representativeFlux_heatGradKernel φ i k x).abs
  have hpow : -(1 + p) = -(1 / 2 + 3 * (d : ℝ) / 16) := by dsimp [p]; ring
  have hamp : -p = 1 / 2 - 3 * (d : ℝ) / 16 := by dsimp [p]; ring
  have h := (osBound_abs_integral_Ioi_of_rpow (F := F) hm (show 1 ≤ s by linarith) hp hC
    (show 0 < T by linarith) fun t ht => by
      simpa only [F, abs_abs, hpow] using
        hbound P hP e he φ i k x t (hT.trans ht)).2
  have hn (a : CoefficientField d K) :
      0 ≤ ∫ t in Ioi T, |heatGradConv t i (fun y => representativeFlux φ a y k) x| :=
    integral_nonneg fun _ => abs_nonneg _
  simpa only [F, abs_of_nonneg (hn _), hamp] using h

end QSH
