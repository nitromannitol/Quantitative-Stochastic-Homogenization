import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxCellMean

/-!
# Centering the stationary heat potential

A deterministic spatial constant preserves the heat-selected gradient and
local square integrability of a flux corrector.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}
  {φ : Corrector P e}

/-- Subtracting a deterministic matrix preserves the flux corrector gradient. -/
def FluxCorrector.subConstant (S : FluxCorrector φ) (c : Mat d) : FluxCorrector φ where
  potential := fun a x => S.potential a x - c
  grad := S.grad
  measurable_potential := S.measurable_potential.sub measurable_const
  measurable_grad := S.measurable_grad
  weak_gradient := by
    filter_upwards [S.weak_gradient] with a ha
    intro i j
    exact hasWeakGradient_sub_const univ (ha i j) (c i j)
  locally_square_integrable := by
    filter_upwards [S.locally_square_integrable] with a ha
    intro R hR i j
    exact ⟨(ha R hR i j).1.sub (memLp_const (c i j)), (ha R hR i j).2⟩
  heat_selected := S.heat_selected

/-- The deterministic matrix of expected signed cell integrals. -/
def Corrector.fluxHeatCellMean (φ : Corrector P e) : Mat d :=
  fun i j => ∫ a, ∫ x in unitCell d, φ.fluxHeatPotential a x i j ∂volume ∂P

/-- The centered heat representative retains lattice stationarity. -/
theorem FluxCorrector.ae_subConstant_fullHeatRepresentative_translate
    (hd : 3 ≤ d) (hK : 1 < K) (hP : LawHypotheses P)
    (he : euclideanNorm e = 1) (S : FluxCorrector φ) (c : Mat d) :
    ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
      ((S.fullHeatRepresentative hd hK hP he).subConstant c).potential a (x + latticeShift z) =
        ((S.fullHeatRepresentative hd hK hP he).subConstant c).potential
          (translate (latticeShift z) a) x := by
  filter_upwards [φ.ae_fluxHeatPotential_translate] with a ha
  intro z x
  change φ.fluxHeatPotential a (x + latticeShift z) - c =
    φ.fluxHeatPotential (translate (latticeShift z) a) x - c
  rw [ha z x]

/-- The signed cell integral of the centered heat potential has mean zero. -/
theorem Corrector.integral_fluxHeatPotential_sub_cellMean_eq_zero
    (hP : LawHypotheses P) (i j : Fin d)
    (hcell : ∀ᵐ a ∂P, IntegrableOn (fun x => φ.fluxHeatPotential a x i j)
      (unitCell d) volume)
    (hmean : Integrable (fun a => ∫ x in unitCell d, φ.fluxHeatPotential a x i j) P) :
    (∫ a, ∫ x in unitCell d, (φ.fluxHeatPotential a x i j - φ.fluxHeatCellMean i j)
      ∂volume ∂P) = 0 := by
  let : IsProbabilityMeasure P := hP.1
  let μ : Measure (Vec d) := volume.restrict (unitCell d)
  let : IsProbabilityMeasure μ := ⟨by
    change (volume.restrict (unitCell d)) Set.univ = 1
    rw [Measure.restrict_apply_univ]
    have h := volume_latticeCell_one (0 : LatticeIndex d)
    rw [latticeCell_one_eq_translate_unitCell] at h
    have hz : latticeShift (0 : LatticeIndex d) = 0 := by
      ext i
      simp [latticeShift]
    simpa only [hz, sub_zero, Set.ofPred_mem_eq] using h⟩
  have heq : (fun a => ∫ x in unitCell d,
      (φ.fluxHeatPotential a x i j - φ.fluxHeatCellMean i j)) =ᵐ[P]
      fun a => (∫ x in unitCell d, φ.fluxHeatPotential a x i j) - φ.fluxHeatCellMean i j := by
    filter_upwards [hcell] with a ha
    rw [integral_sub ha (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [integral_congr_ae heq, integral_sub hmean (integrable_const _),
    integral_const, probReal_univ, one_smul]
  simp only [Corrector.fluxHeatCellMean, sub_self]

end QSH
