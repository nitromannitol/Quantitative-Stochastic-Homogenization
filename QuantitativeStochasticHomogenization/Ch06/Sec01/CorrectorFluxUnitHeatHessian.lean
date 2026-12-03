import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatScaleSummation
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitGradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxShortHeatHessian

/-!
# Heat Hessians at unit ellipticity

The centered flux of the supplied first-order corrector vanishes, so the
heat Hessian inherits both stochastic bounds with a zero observable.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

/-- The heat Hessian of every component of the actual centered flux vanishes
at unit ellipticity, on one event for all coordinates, centers, and times. -/
theorem Corrector.ae_heatHessianConv_eq_zero_of_unit_ellipticity {d : ℕ} (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} [IsProbabilityMeasure P]
    {e : Vec d} (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ (i j k : Fin d) (x : Vec d) (T : ℝ),
      Integrable (fun y =>
        coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel T)) (x - y) *
          representativeFlux φ a y k) ∧
      heatHessianConv T i j (fun y => representativeFlux φ a y k) x = 0 := by
  filter_upwards [φ.ae_centeredFlux_eq_zero_of_unit_ellipticity hd] with a ha
  intro i j k x T
  have hzero : (fun y =>
      coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel T)) (x - y) *
        representativeFlux φ a y k) =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [representativeFlux_ae_eq φ a, ha] with y hy hz
    rw [hy, hz, Pi.zero_apply, mul_zero]
  refine ⟨(integrable_zero _ _ _).congr hzero.symm, ?_⟩
  unfold heatHessianConv
  rw [integral_congr_ae hzero, integral_zero]

/-- At unit ellipticity both vector flux Hessian estimates hold, with any
positive exponents in the stochastic bounds. -/
theorem exists_corrector_flux_heatHessian_vector_bounds_of_unit_ellipticity
    (d : ℕ) (hd : 2 ≤ d) (s p : ℝ) (hs : 0 < s) (hp : 0 < p) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (P : Measure (CoefficientField d 1)), IsProbabilityMeasure P →
        ∀ (e : Vec d) (φ : Corrector P e) (j k : Fin d) (x : Vec d) (T : ℝ), 1 ≤ T →
          (∀ᵐ a ∂P, ∀ i : Fin d, Integrable (fun y =>
            coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel T)) (x - y) *
              representativeFlux φ a y k)) ∧
          OsBound P (fun a => euclideanNorm (fun i =>
            heatHessianConv T i j (fun y => representativeFlux φ a y k) x))
            s (C₁ * T ^ (-(1 + (d : ℝ) / 4))) ∧
          OsBound P (fun a => euclideanNorm (fun i =>
            heatHessianConv T i j (fun y => representativeFlux φ a y k) x))
            p (C₂ * T ^ (-(5 / 4) : ℝ)) := by
  refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
  intro P hP e φ j k x T hT
  let : IsProbabilityMeasure P := hP
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  let V : CoefficientField d 1 → Vec d := fun a i =>
    heatHessianConv T i j (fun y => representativeFlux φ a y k) x
  have hm (i : Fin d) : Measurable (fun a => V a i) := by
    simp only [V, heatHessianConv_eq_kernel hT0]
    exact (measurable_representativeFlux_heatHessianKernel φ i j k x).comp
      (measurable_const.prodMk measurable_id)
  have hnorm : Measurable (fun a => euclideanNorm (V a)) :=
    continuous_euclideanNorm_vec.measurable.comp (measurable_pi_iff.mpr hm)
  have hzero := φ.ae_heatHessianConv_eq_zero_of_unit_ellipticity hd
  have hz : ∀ᵐ a ∂P, euclideanNorm (V a) ≤ 0 := by
    filter_upwards [hzero] with a ha
    have hv : V a = 0 := by ext i; exact (ha i j k x T).2
    rw [hv]
    simp [euclideanNorm, euclideanSq, dot]
  exact ⟨hzero.mono (fun a ha i => (ha i j k x T).1),
    (osBound_zero hs (mul_pos zero_lt_one (Real.rpow_pos_of_pos hT0 _))).of_le_ae hnorm hz,
    (osBound_zero hp (mul_pos zero_lt_one (Real.rpow_pos_of_pos hT0 _))).of_le_ae hnorm hz⟩

end QSH
