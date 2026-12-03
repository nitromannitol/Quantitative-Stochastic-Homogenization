import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHarmonicGradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialIdentification
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxLinear

/-!
# Flux correctors at unit ellipticity

At unit ellipticity the mean flux is the slope, the centered flux vanishes, and heat selection
forces the flux corrector gradient to vanish almost everywhere.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {P : Measure (CoefficientField d 1)} [IsProbabilityMeasure P]
variable {e : Vec d}

private theorem volume_unitCell_eq_one : volume (unitCell d) = 1 := by
  rw [unitCell, Real.volume_pi_Ico]
  norm_num

/-- At unit ellipticity the annealed flux equals the slope. -/
theorem Corrector.meanFlux_eq_of_unit_ellipticity (hd : 2 ≤ d) (φ : Corrector P e) :
    meanFlux φ = e := by
  have hgrad := φ.ae_grad_eq_zero_of_unit_ellipticity hd
  unfold meanFlux
  calc
    (∫ a, ∫ x in unitCell d, (a x).mulVec (e + φ.grad a x) ∂volume ∂P) =
        ∫ _a : CoefficientField d 1, e ∂P := by
      apply integral_congr_ae
      filter_upwards [hgrad] with a ha
      have hflux : (fun x => (a x).mulVec (e + φ.grad a x)) =ᵐ[volume]
          fun _ => e := by
        filter_upwards [ha] with x hx
        simp only [hx, add_zero, a.eq_one_of_unit_ellipticity x, Matrix.one_mulVec]
      rw [integral_congr_ae (ae_restrict_of_ae hflux), setIntegral_const,
        measureReal_def, volume_unitCell_eq_one, ENNReal.toReal_one, one_smul]
    _ = e := by rw [integral_const, probReal_univ, one_smul]

/-- The centered flux vanishes almost everywhere at unit ellipticity. -/
theorem Corrector.ae_centeredFlux_eq_zero_of_unit_ellipticity (hd : 2 ≤ d)
    (φ : Corrector P e) :
    ∀ᵐ a ∂P, centeredFlux φ a =ᵐ[volume] fun _ => 0 := by
  have hm := φ.meanFlux_eq_of_unit_ellipticity hd
  filter_upwards [φ.ae_grad_eq_zero_of_unit_ellipticity hd] with a ha
  filter_upwards [ha] with x hx
  simp only [centeredFlux, hx, add_zero, a.eq_one_of_unit_ellipticity x,
    Matrix.one_mulVec, hm, sub_self]

/-- Heat selection forces the flux corrector gradient to vanish at unit ellipticity. -/
theorem FluxCorrector.ae_grad_eq_zero_of_unit_ellipticity (hd : 2 ≤ d)
    {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i j, S.grad a i j x = 0 := by
  filter_upwards [S.heat_selected, φ.ae_centeredFlux_eq_zero_of_unit_ellipticity hd]
    with a hs hflux
  have hs0 := isHeatSelectedFluxGradient_congr_ae hflux hs
  have hz := isHeatSelectedFluxGradient_ae_unique hs0 (isHeatSelectedFluxGradient_const (0 : Vec d))
  filter_upwards [hz] with x hx
  intro i j
  funext k
  exact hx i j k

end QSH
