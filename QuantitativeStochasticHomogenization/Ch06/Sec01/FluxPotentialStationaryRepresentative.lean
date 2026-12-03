import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialHeatIntegral
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatPotentialIntegralIdentification
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialIdentification

/-!
# A stationary representative of the given flux corrector

Absolute local space-time integrability identifies the stationary heat integral
with the given potential up to a spatially constant matrix.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}
  {φ : Corrector P e}

/-- The stationary time integral agrees with each entry of the supplied flux
potential up to an additive spatial constant. -/
theorem FluxCorrector.ae_potential_eq_fluxHeatPotential_add_const (hd : 2 ≤ d)
    (S : FluxCorrector φ)
    (hφ : ∀ᵐ a ∂P, HeatFormulaHypotheses (representativeFlux φ a))
    (hInt : ∀ᵐ a ∂P, ∀ (r : ℝ) (i k : Fin d),
      Integrable (fun p : Vec d × ℝ => heatGradConv p.2 i (fun y => representativeFlux φ a y k) p.1)
        ((volume.restrict (ball 0 r)).prod (volume.restrict (Ioi 0)))) :
    ∀ᵐ a ∂P, ∀ i j : Fin d, ∃ c : ℝ,
      (fun x => S.potential a x i j) =ᵐ[volume] fun x => φ.fluxHeatPotential a x i j + c := by
  filter_upwards [S.ae_potential_eq_add_const hd, hφ, hInt] with a hS hFa hi
  intro i j
  obtain ⟨c, hc⟩ := hS hFa i j
  let m := ⨍ x in ball (0 : Vec d) 1, heatPotentialIntegral (representativeFlux φ a) i j x
  have hloc (n : ℕ) : ∀ᵐ x ∂(volume.restrict (ball 0 ((n : ℝ) + 1))),
      heatSelectedPotential (representativeFlux φ a) x i j = φ.fluxHeatPotential a x i j - m :=
    hFa.ae_heatSelectedPotential_eq_integral hd i j hi _
  have hfull : ∀ᵐ x ∂volume,
      heatSelectedPotential (representativeFlux φ a) x i j = φ.fluxHeatPotential a x i j - m := by
    have h := (ae_restrict_iUnion_iff _ _).mpr hloc
    simpa only [iUnion_ball_natCast_add_one, Measure.restrict_univ] using h
  refine ⟨c - m, ?_⟩
  filter_upwards [hc, hfull] with x hx hfx
  rw [hx, hfx]
  ring

/-- When the full heat potential is locally integrable, it is a flux corrector
with the same heat-selected gradient and a lattice-stationary potential. -/
def FluxCorrector.stationaryHeatRepresentative (hd : 2 ≤ d) (S : FluxCorrector φ)
    (hφ : ∀ᵐ a ∂P, HeatFormulaHypotheses (representativeFlux φ a))
    (hInt : ∀ᵐ a ∂P, ∀ (r : ℝ) (i k : Fin d),
      Integrable (fun p : Vec d × ℝ => heatGradConv p.2 i (fun y => representativeFlux φ a y k) p.1)
        ((volume.restrict (ball 0 r)).prod (volume.restrict (Ioi 0)))) : FluxCorrector φ where
  potential := φ.fluxHeatPotential
  grad := S.grad
  measurable_potential := φ.measurable_fluxHeatPotential
  measurable_grad := S.measurable_grad
  weak_gradient := by
    filter_upwards [S.ae_potential_eq_fluxHeatPotential_add_const hd hφ hInt, S.weak_gradient]
      with a ha hw
    intro i j
    obtain ⟨c, hc⟩ := ha i j
    apply hasWeakGradient_congr_ae isOpen_univ (hasWeakGradient_sub_const univ (hw i j) c)
      ?_ (ae_eq_refl _)
    rw [Measure.restrict_univ]
    filter_upwards [hc] with x hx
    rw [hx, add_sub_cancel_right]
  locally_square_integrable := by
    filter_upwards [S.ae_potential_eq_fluxHeatPotential_add_const hd hφ hInt,
      S.locally_square_integrable] with a ha hs
    intro R hR i j
    obtain ⟨c, hc⟩ := ha i j
    refine ⟨MemLp.ae_eq ?_ ((hs R hR i j).1.sub (memLp_const c)), (hs R hR i j).2⟩
    filter_upwards [ae_restrict_of_ae hc] with x hx
    change S.potential a x i j - c = φ.fluxHeatPotential a x i j
    rw [hx, add_sub_cancel_right]
  heat_selected := S.heat_selected

end QSH
