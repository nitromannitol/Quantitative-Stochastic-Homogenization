import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxHeatTimeTail
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxStrongHeatHessian
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPrinted

/-!
# Vector bounds for the corrector flux heat Hessian

Summing the scalar estimates gives both stochastic decay bounds of (6.11)
for the gradient of a coordinate derivative of the Gaussian-smoothed flux.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- The actual centered flux Hessian vector has the sharp dimension-dependent
decay and the superquadratic tail bound for every time at least one. -/
theorem exists_corrector_flux_heatHessian_vector_bounds (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
          (j k : Fin d) (x : Vec d) (T : ℝ), 1 ≤ T →
            (∀ᵐ a ∂P, ∀ i : Fin d, Integrable (fun y =>
              coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel T)) (x - y) *
                representativeFlux φ a y k)) ∧
            OsBound P (fun a => euclideanNorm (fun i =>
              heatHessianConv T i j (fun y => representativeFlux φ a y k) x))
              s (C₁ * T ^ (-(1 + (d : ℝ) / 4))) ∧
            OsBound P (fun a => euclideanNorm (fun i =>
              heatHessianConv T i j (fun y => representativeFlux φ a y k) x))
              (2 + δ) (C₂ * T ^ (-(5 / 4) : ℝ)) := by
  obtain ⟨δ, B, hδ, hB, hstrong⟩ := exists_corrector_flux_strong_heatHessian_bound d hd K hK
  refine ⟨δ, hδ, ?_⟩
  intro s hs hs₂
  let q := max 1 s
  have hq : 1 ≤ q := le_max_left _ _
  obtain ⟨A, hA, hsharp⟩ := exists_corrector_flux_heatHessian_bound_of_one_le d hd K q hK hq
    (max_lt (by norm_num) hs₂)
  let E := (2 * Real.exp 1 - 1) ^ s⁻¹
  have hE : 0 < E := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨E * (d * A), d * B, by positivity, by positivity, ?_⟩
  intro P hP e he φ j k x T hT
  let : IsProbabilityMeasure P := hP.1
  let V : CoefficientField d K → Vec d := fun a i =>
    heatHessianConv T i j (fun y => representativeFlux φ a y k) x
  have hm (i : Fin d) : Measurable (fun a => V a i) := by
    simp only [V, heatHessianConv_eq_kernel (zero_lt_one.trans_le hT)]
    exact (measurable_representativeFlux_heatHessianKernel φ i j k x).comp
      (measurable_const.prodMk measurable_id)
  have hnorm : Measurable (fun a => euclideanNorm (V a)) :=
    continuous_euclideanNorm_vec.measurable.comp (measurable_pi_iff.mpr hm)
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsumSharp := osBound_finset_sum Finset.univ hne hq
    (fun i _ => hsharp P hP e he φ i j k x T hT)
  have hvecSharp := hsumSharp.of_le hnorm (fun a => euclideanNorm_le_sum_abs_apply (V a))
  have hsSharp := hvecSharp.mono_exponent hs (le_max_right 1 s)
  have hqStrong : 1 ≤ 2 + δ := by linarith
  have hsumStrong := osBound_finset_sum Finset.univ hne hqStrong
    (fun i _ => hstrong P hP e he φ i j k x T hT)
  have hvecStrong := hsumStrong.of_le hnorm (fun a => euclideanNorm_le_sum_abs_apply (V a))
  have hInt : ∀ᵐ a ∂P, ∀ i : Fin d, Integrable (fun y =>
      coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel T)) (x - y) *
        representativeFlux φ a y k) :=
    (ae_heatFormulaHypotheses_representativeFlux_printed hd hK hP he φ).mono fun a ha i =>
      (ha.moments k).integrable_heatHessian_mul (zero_lt_one.trans_le hT) i j
        (ha.measurable k) x
  refine ⟨hInt, ?_, ?_⟩
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, E, mul_assoc]
      using hsSharp
  · simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      using hvecStrong

end QSH
