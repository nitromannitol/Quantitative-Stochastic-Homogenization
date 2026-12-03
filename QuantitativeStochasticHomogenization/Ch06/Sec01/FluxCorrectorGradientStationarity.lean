import QuantitativeStochasticHomogenization.Ch03.Sec04.StationaryFields
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialIdentification
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxTranslation
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaMeasurability

/-!
# Stationarity of the flux-corrector gradient

The heat selection and uniqueness imply lattice stationarity of the gradient.
-/

open MeasureTheory

namespace QSH

/-- The gradient of a heat-selected flux corrector is lattice stationary. -/
theorem FluxCorrector.grad_stationary {d : ℕ} {K : ℝ}
    {P : Measure (CoefficientField d K)} (hP : LawHypotheses P) {e : Vec d}
    {φ : Corrector P e} (S : FluxCorrector φ) (z : LatticeIndex d) :
    ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i j,
      S.grad a i j (x + latticeShift z) = S.grad (translate (latticeShift z) a) i j x := by
  have htranslated : ∀ᵐ a ∂P,
      IsHeatSelectedFluxGradient (centeredFlux φ (translate (latticeShift z) a))
        (S.grad (translate (latticeShift z) a)) :=
    ae_of_ae_map (measurable_translateCoefficient (latticeShift z)).aemeasurable
      (by rw [hP.2.1 z]; exact S.heat_selected)
  filter_upwards [S.heat_selected, htranslated, φ.stationary z] with a ha hat hstat
  have hflux : (fun x => centeredFlux φ a (x + latticeShift z)) =ᵐ[volume]
      centeredFlux φ (translate (latticeShift z) a) := by
    filter_upwards [hstat] with x hx
    simp only [centeredFlux, translate, hx, add_comm]
  have hsel := isHeatSelectedFluxGradient_congr_ae hflux (ha.translate (latticeShift z))
  have huniq := isHeatSelectedFluxGradient_ae_unique hsel hat
  filter_upwards [huniq] with x hx i j
  ext k
  exact hx i j k

/-- Each entry gradient of a flux corrector is a stationary potential field. -/
theorem FluxCorrector.isStationaryPotentialField_grad {d : ℕ} {K : ℝ}
    {P : Measure (CoefficientField d K)} (hP : LawHypotheses P) {e : Vec d}
    {φ : Corrector P e} (S : FluxCorrector φ) (i j : Fin d) :
    IsStationaryPotentialField P (fun a => S.grad a i j) := by
  refine ⟨⟨S.measurable_grad i j, fun z => ?_⟩, ?_⟩
  · exact (S.grad_stationary hP z).mono fun _ ha => ha.mono fun _ hx => hx i j
  · filter_upwards [S.weak_gradient, S.locally_square_integrable] with a hg hlocal
    exact ⟨fun x => S.potential a x i j, hg i j, fun R hR => hlocal R hR i j⟩

end QSH
