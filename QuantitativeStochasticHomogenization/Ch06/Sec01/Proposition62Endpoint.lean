import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62Oscillation
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorStationaryUniqueness
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitGradient
import QuantitativeStochasticHomogenization.Ch03.Sec04.HomogenizationDataUnitEllipticity

/-!
# Proposition 6.2 with unit ellipticity

At unit ellipticity the centered flux vanishes. For the selected family in
(6.13), the zero correctors and flux potentials give simultaneous pointwise
identities for every slope. For (6.14), any supplied flux corrector has zero
gradient almost everywhere. Retain its gradient representative when taking
the zero potential, and use the existing uniqueness theorem.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {P : Measure (CoefficientField d 1)}

/-- The zero potential and gradient are a flux corrector at unit ellipticity. -/
def unitFluxCorrector (hd : 2 ≤ d) [IsProbabilityMeasure P] {e : Vec d} (φ : Corrector P e) :
    FluxCorrector φ where
  potential _ _ := 0
  grad _ _ _ _ := 0
  measurable_potential := measurable_const
  measurable_grad _ _ := measurable_const
  weak_gradient := Eventually.of_forall fun _ _ _ => hasWeakGradient_const 0
  locally_square_integrable := Eventually.of_forall fun _ _ _ _ _ =>
    ⟨(MemLp.zero : MemLp (0 : Vec d → ℝ) 2 _), (MemLp.zero : MemLp (0 : Vec d → Vec d) 2 _)⟩
  heat_selected := (φ.ae_centeredFlux_eq_zero_of_unit_ellipticity hd).mono fun _ ha =>
    isHeatSelectedFluxGradient_congr_ae ha.symm (isHeatSelectedFluxGradient_const (0 : Vec d))

/-- The selected family of (6.13), also at K=1. -/
theorem proposition_6_2_oscillation_of_one_le (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 ≤ K) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧
      ∃ Cs : Set.Ioo (0 : ℝ) (d : ℝ) → ℝ, (∀ s, 0 < Cs s) ∧
        ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∃ H : HomogenizationData P,
        ∃ S : ∀ e : Vec d, FluxCorrector (H.linearize.corrector e),
        ∀ s : Set.Ioo (0 : ℝ) (d : ℝ),
        ∃ X : CoefficientField d K → ℝ, Measurable X ∧ OsBound P X s (Cs s) ∧
          ∀ᵐ a ∂P, 1 ≤ X a ∧
            (∀ e : Vec d, IsHeatSelectedFluxGradient
              (centeredFlux (H.linearize.corrector e) a) ((S e).grad a)) ∧
            ∀ e : Vec d, euclideanNorm e = 1 → ∀ r : ℝ, X a ≤ r →
              Real.sqrt (⨍ x in ball 0 r,
                frobeniusNorm ((S e).potential a x -
                  (Matrix.of fun j k => ⨍ y in ball 0 r, (S e).potential a y j k)) ^ 2) ≤
                    C * r ^ (1 - β * ((d : ℝ) - s)) := by
  rcases hK.eq_or_lt with hK | hK
  · subst K
    refine ⟨1, 1, one_pos, one_pos, fun s => 1 / Real.log 2 ^ (s : ℝ)⁻¹,
      fun s => div_pos one_pos (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _), ?_⟩
    intro P hLaw
    have : IsProbabilityMeasure P := hLaw.1
    let H := unitHomogenizationData P hLaw
    let S : ∀ e : Vec d, FluxCorrector (H.linearize.corrector e) :=
      fun e => unitFluxCorrector hd (H.linearize.corrector e)
    refine ⟨H, S, fun s => ⟨fun _ => 1, measurable_const,
      osBound_of_le_const measurable_const s.property.1 one_pos (Eventually.of_forall fun _ => le_rfl),
      Eventually.of_forall fun a => ?_⟩⟩
    refine ⟨le_rfl, fun e => ?_, fun e he r hr => ?_⟩
    · have hzero : centeredFlux (H.linearize.corrector e) a = fun _ => 0 := by
        funext x
        rw [centeredFlux, (H.linearize.corrector e).meanFlux_eq_of_unit_ellipticity hd,
          H.linearize_grad]
        simp [H, unitHomogenizationData, zeroCorrectorOne, a.eq_one_of_unit_ellipticity]
      rw [hzero]
      exact isHeatSelectedFluxGradient_const (0 : Vec d)
    · have hr0 : 0 < r := zero_lt_one.trans_le hr
      simp [S, unitFluxCorrector, average, frobeniusNorm, frobeniusSq, Matrix.of_apply]
      positivity
  · exact proposition_6_2_oscillation d hd K hK

/-- The stationary flux potential of (6.14), including K=1 and keeping the original gradient
representative. -/
theorem proposition_6_2_stationary_of_one_le (d : ℕ) (hd : 3 ≤ d) (K : ℝ) (hK : 1 ≤ K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ),
        ∃ T : FluxCorrector φ,
        T.grad = S.grad ∧
        (∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
          T.potential a (x + latticeShift z) = T.potential (translate (latticeShift z) a) x) ∧
        (∀ i j : Fin d, Integrable (fun a => ∫ x in unitCell d, T.potential a x i j) P ∧
          (∫ a, ∫ x in unitCell d, T.potential a x i j ∂volume ∂P) = 0) ∧
        (∀ᵐ a ∂P, IntegrableOn (fun x => frobeniusSq (T.potential a x)) (unitCell d) volume) ∧
        OsBound P (fun a => Real.sqrt (∫ x in unitCell d, frobeniusSq (T.potential a x))) s C ∧
        ∀ T' : FluxCorrector φ,
          (∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
            T'.potential a (x + latticeShift z) = T'.potential (translate (latticeShift z) a) x) →
          (∀ i j : Fin d, Integrable (fun a => ∫ x in unitCell d, T'.potential a x i j) P ∧
            (∫ a, ∫ x in unitCell d, T'.potential a x i j ∂volume ∂P) = 0) →
          ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)), T'.potential a x = T.potential a x := by
  rcases hK.eq_or_lt with hK | hK
  · subst K
    refine ⟨3, 1 / Real.log 2 ^ (3 : ℝ)⁻¹, by norm_num,
      div_pos one_pos (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _), ?_⟩
    intro P hLaw e he φ S
    have : NeZero d := ⟨by omega⟩
    have : IsProbabilityMeasure P := hLaw.1
    let T : FluxCorrector φ := {
      potential := fun _ _ => 0
      grad := S.grad
      measurable_potential := measurable_const
      measurable_grad := S.measurable_grad
      weak_gradient := by
        filter_upwards [S.ae_grad_eq_zero_of_unit_ellipticity (by omega)] with a ha i j
        refine HasWeakGradient.congr_ae (hasWeakGradient_const (d := d) 0)
          (Filter.EventuallyEq.refl _ _) ?_
        rw [Measure.restrict_univ]
        exact ha.mono fun x hx => (hx i j).symm
      locally_square_integrable := S.locally_square_integrable.mono fun a ha R hR i j =>
        ⟨(MemLp.zero : MemLp (0 : Vec d → ℝ) 2 _), (ha R hR i j).2⟩
      heat_selected := S.heat_selected }
    have hstat : ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (x : Vec d),
        T.potential a (x + latticeShift z) = T.potential (translate (latticeShift z) a) x :=
      Eventually.of_forall fun _ _ _ => rfl
    have hmean : ∀ i j : Fin d, Integrable (fun a => ∫ x in unitCell d, T.potential a x i j) P ∧
        (∫ a, ∫ x in unitCell d, T.potential a x i j ∂volume ∂P) = 0 := by
      intro i j
      simp [T]
    have hnorm : (fun a => Real.sqrt (∫ x in unitCell d, frobeniusSq (T.potential a x))) =
        fun _ => 0 := by
      funext a
      simp [T, frobeniusSq]
    refine ⟨T, rfl, hstat, hmean, Eventually.of_forall fun a => ?_, ?_, ?_⟩
    · simp [T, frobeniusSq]
    · rw [hnorm]
      exact osBound_of_le_const measurable_const (by norm_num) one_pos
        (Eventually.of_forall fun _ => zero_le_one)
    · intro T' hst hm
      exact FluxCorrector.ae_potential_eq_of_stationary (by omega) hLaw T' T hst hstat hm hmean
  · exact proposition_6_2_stationary d hd K hK

end QSH
