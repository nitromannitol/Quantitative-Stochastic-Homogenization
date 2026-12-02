import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrector
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxLinear

/-!
# Linear families of heat-selected flux correctors

Coordinate flux correctors combine to give a heat-selected flux corrector for each slope
of the linearized homogenization data. The construction uses one common almost-sure event.
-/

open MeasureTheory Set

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)}

/-- The centered flux of linearized data is the linear combination of the basis fluxes,
up to a spatially constant vector. -/
theorem HomogenizationData.centeredFlux_linearize (H : HomogenizationData P)
    (e : Vec d) (a : CoefficientField d K) (x : Vec d) :
    centeredFlux (H.linearize.corrector e) a x =
      (∑ i : Fin d, e i • centeredFlux (H.corrector (unitVector i)) a x) +
        ((∑ i : Fin d, e i • meanFlux (H.corrector (unitVector i))) -
          meanFlux (H.linearize.corrector e)) := by
  classical
  have he : e + (H.linearize.corrector e).grad a x =
      ∑ i : Fin d, e i • (unitVector i + (H.corrector (unitVector i)).grad a x) := by
    rw [HomogenizationData.linearize_grad]
    simp only [smul_add, Finset.sum_add_distrib, sum_smul_unitVector_eq]
  simp only [centeredFlux, he, Matrix.mulVec_sum, Matrix.mulVec_smul, smul_sub,
    Finset.sum_sub_distrib]
  abel

private theorem ae_linearizedFluxCorrector_properties
    (H : HomogenizationData P) (S : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i))) :
    ∀ᵐ a ∂P, ∀ e : Vec d,
      (∀ j k, HasWeakGradient univ
        (fun x => (∑ i : Fin d, e i • (S i).potential a x) j k)
        (fun x => ∑ i : Fin d, e i • (S i).grad a j k x)) ∧
      (∀ R : ℝ, 0 < R → ∀ j k,
        MemLp (fun x => (∑ i : Fin d, e i • (S i).potential a x) j k) 2
          (volume.restrict (ball 0 R)) ∧
        MemLp (fun x => ∑ i : Fin d, e i • (S i).grad a j k x) 2
          (volume.restrict (ball 0 R))) ∧
      IsHeatSelectedFluxGradient (centeredFlux (H.linearize.corrector e) a)
        (fun j k x => ∑ i : Fin d, e i • (S i).grad a j k x) := by
  classical
  filter_upwards [ae_all_iff.mpr (fun i => (S i).weak_gradient),
    ae_all_iff.mpr (fun i => (S i).locally_square_integrable),
    ae_all_iff.mpr (fun i => (S i).heat_selected)] with a hw hl hh
  intro e
  refine ⟨?_, ?_, ?_⟩
  · intro j k
    have h := HasWeakGradient.finsetSum Finset.univ (fun i : Fin d => e i)
      (fun i _ => hw i j k)
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  · intro R hR j k
    constructor
    · have h := memLp_finsetSum Finset.univ (fun i _ => ((hl i R hR j k).1.const_mul (e i)))
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
    · exact memLp_finsetSum Finset.univ (fun i _ => ((hl i R hR j k).2.const_smul (e i)))
  · have h := isHeatSelectedFluxGradient_finset_sum_add_const Finset.univ
      (fun i : Fin d => e i) (fun i => centeredFlux (H.corrector (unitVector i)) a)
      (fun i => (S i).grad a) (fun i _ => hh i)
      ((∑ i : Fin d, e i • meanFlux (H.corrector (unitVector i))) -
        meanFlux (H.linearize.corrector e))
    have heq : (fun x => (∑ i : Fin d, e i • centeredFlux (H.corrector (unitVector i)) a x) +
        ((∑ i : Fin d, e i • meanFlux (H.corrector (unitVector i))) -
          meanFlux (H.linearize.corrector e))) = centeredFlux (H.linearize.corrector e) a := by
      funext x
      exact (H.centeredFlux_linearize e a x).symm
    rw [heq] at h
    exact h

/-- The coordinate flux correctors extend linearly to all slopes of the linearized data. -/
noncomputable def HomogenizationData.linearizedFluxCorrector (H : HomogenizationData P)
    (S : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i))) (e : Vec d) :
    FluxCorrector (H.linearize.corrector e) where
  potential a x := ∑ i : Fin d, e i • (S i).potential a x
  grad a j k x := ∑ i : Fin d, e i • (S i).grad a j k x
  measurable_potential := by
    apply measurable_borel_mat
    refine measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun k => ?_
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.measurable_sum _ fun i _ => ?_
    have hm : @Measurable (CoefficientField d K × Vec d) (Mat d) _
        (borel (Mat d)) (fun p => (S i).potential p.1 p.2) := (S i).measurable_potential
    have hm' : @Measurable (CoefficientField d K × Vec d) (Fin d → Fin d → ℝ) _
        MeasurableSpace.pi (fun p => (S i).potential p.1 p.2) := by
      rw [(Pi.borelSpace (X := fun _ : Fin d => Fin d → ℝ)).measurable_eq]
      exact hm
    exact ((measurable_pi_iff.mp (measurable_pi_iff.mp hm' j) k)).const_mul (e i)
  measurable_grad j k := Finset.measurable_fun_sum _ fun i _ =>
    ((S i).measurable_grad j k).const_smul (e i)
  weak_gradient := (ae_linearizedFluxCorrector_properties H S).mono fun _ h => (h e).1
  locally_square_integrable := (ae_linearizedFluxCorrector_properties H S).mono fun _ h => (h e).2.1
  heat_selected := (ae_linearizedFluxCorrector_properties H S).mono fun _ h => (h e).2.2

/-- The potential of the linear family is the pointwise sum of the basis potentials. -/
theorem HomogenizationData.linearizedFluxCorrector_potential (H : HomogenizationData P)
    (S : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i))) (e : Vec d)
    (a : CoefficientField d K) (x : Vec d) :
    (H.linearizedFluxCorrector S e).potential a x =
      ∑ i : Fin d, e i • (S i).potential a x := rfl

/-- The gradient of the linear family is the pointwise sum of the basis gradients. -/
theorem HomogenizationData.linearizedFluxCorrector_grad (H : HomogenizationData P)
    (S : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i))) (e : Vec d)
    (a : CoefficientField d K) (j k : Fin d) (x : Vec d) :
    (H.linearizedFluxCorrector S e).grad a j k x =
      ∑ i : Fin d, e i • (S i).grad a j k x := rfl

/-- The weak gradients, local square integrability, and heat selection of the constructed
family hold simultaneously for all slopes. -/
theorem HomogenizationData.ae_linearizedFluxCorrector (H : HomogenizationData P)
    (S : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i))) :
    ∀ᵐ a ∂P, ∀ e : Vec d,
      (∀ j k, HasWeakGradient univ
        (fun x => (H.linearizedFluxCorrector S e).potential a x j k)
        ((H.linearizedFluxCorrector S e).grad a j k)) ∧
      (∀ R : ℝ, 0 < R → ∀ j k,
        MemLp (fun x => (H.linearizedFluxCorrector S e).potential a x j k) 2
          (volume.restrict (ball 0 R)) ∧
        MemLp ((H.linearizedFluxCorrector S e).grad a j k) 2
          (volume.restrict (ball 0 R))) ∧
      IsHeatSelectedFluxGradient (centeredFlux (H.linearize.corrector e) a)
        ((H.linearizedFluxCorrector S e).grad a) :=
  ae_linearizedFluxCorrector_properties H S

end QSH
