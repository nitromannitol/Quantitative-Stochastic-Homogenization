import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxPairingRadius
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaMeasurability

/-!
# The flux corrector of Lemma 6.1 from Lemmas 3.16 and 3.17

The printed flux pairing bounds and Gaussian moments give the heat
formula (6.7) for every corrector before any flux corrector is chosen.
The constant used to center the flux does not affect heat Hessian decay.
-/

open MeasureTheory Filter

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}

/-- The heat formula is unaffected by a change of constant center. -/
theorem HeatFormulaHypotheses.add_const {g : Vec d → Vec d}
    (hg : HeatFormulaHypotheses g) (c : Vec d) :
    HeatFormulaHypotheses (fun y => g y + c) := by
  refine ⟨fun k => (hg.measurable k).add_const (c k), ?_, ?_, ?_⟩
  · intro k R
    let := isFiniteMeasure_restrict_ball (d := d) R
    exact (hg.memLp_ball k R).add (memLp_const (c k))
  · intro k
    simpa only [Pi.add_apply, sub_neg_eq_add] using
      (hg.moments k).sub_const (hg.measurable k) (-(c k))
  · intro k i j
    exact (hg.decay k i j).add_const (hg.moments k) (hg.measurable k) (c k)

/-- Heat formula hypotheses for the measurable representative of the
centered flux, from the printed corrector estimates. -/
theorem ae_heatFormulaHypotheses_representativeFlux_printed (hd : 2 ≤ d) (hK : 1 < K)
    (hP : LawHypotheses P) (he : euclideanNorm e = 1) (φ : Corrector P e) :
    ∀ᵐ a ∂P, HeatFormulaHypotheses (representativeFlux φ a) := by
  obtain ⟨β, A, Cab, -, -, -, h⟩ := exists_corrector_flux_pairing_data d hd K hK
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  obtain ⟨T, -, h⟩ := h 1 one_pos hd1
  obtain ⟨R, -, -, -, h⟩ := h P hP
  obtain ⟨c, -, h⟩ := h e he φ
  filter_upwards [h] with a ha
  have heq : representativeFlux φ a = fun y =>
      ((coefficientRepresentative a y).mulVec (e + φ.grad a y) - c) + (c - meanFlux φ) := by
    funext y k
    simp only [representativeFlux, Pi.add_apply, Pi.sub_apply]
    ring
  rw [heq]
  exact ha.2.add_const (c - meanFlux φ)

/-- Construct a flux corrector from its heat formula hypotheses, using
exactly the heat-selected potentials and gradients of (6.7). -/
theorem nonempty_fluxCorrector_of_heatFormulaHypotheses (hd : 2 ≤ d)
    (φ : Corrector P e)
    (hgood : ∀ᵐ a ∂P, HeatFormulaHypotheses (representativeFlux φ a)) :
    Nonempty (FluxCorrector φ) := by
  refine ⟨{
    potential := fun a x => heatSelectedPotential (representativeFlux φ a) x
    grad := fun a j k x => heatSelectedGradient (representativeFlux φ a) j k x
    measurable_potential := ?_
    measurable_grad := ?_
    weak_gradient := ?_
    locally_square_integrable := ?_
    heat_selected := ?_ }⟩
  · exact measurable_heatSelectedPotential_param (G := representativeFlux φ)
      (measurable_representativeFlux φ)
  · exact fun j k => measurable_heatSelectedGradient_param (G := representativeFlux φ)
      (measurable_representativeFlux φ) j k
  · filter_upwards [hgood] with a hg
    exact fun j k => hg.hasWeakGradient_heatSelectedPotential hd j k
  · filter_upwards [hgood] with a hg
    exact fun R _ j k => ⟨hg.memLp_heatSelectedPotential hd j k R,
      memLp_pi_iff.mpr fun l => hg.memLp_heatSelectedGradient j k l R⟩
  · filter_upwards [hgood] with a hg
    exact isHeatSelectedFluxGradient_congr_ae (representativeFlux_ae_eq φ a)
      hg.isHeatSelectedFluxGradient

/-- **Lemma 6.1 (existence)** from the printed route of Lemmas 3.16 and 3.17. -/
theorem nonempty_fluxCorrector_printed (hd : 2 ≤ d) (hK : 1 < K) (hP : LawHypotheses P)
    (he : euclideanNorm e = 1) (φ : Corrector P e) : Nonempty (FluxCorrector φ) :=
  nonempty_fluxCorrector_of_heatFormulaHypotheses hd φ
    (ae_heatFormulaHypotheses_representativeFlux_printed hd hK hP he φ)

end QSH
