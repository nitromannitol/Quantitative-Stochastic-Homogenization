import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUniformOscillation
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorLinearFamily
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorSlopeBounds
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Corrector

/-!
# Uniform oscillation of the flux corrector

The normalized matrix oscillation estimate (6.13) holds for all unit slopes on one
almost-sure event above a common random scale, with the convention that the scale is at least one.
-/

open MeasureTheory

namespace QSH

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08T20:37Z): (6.13) by the argument of Lemma 6.1 with Proposition 3.21 (AKM 15618-15620) replaced by (6.13) by the high-contrast homogenization at a polynomial scale; the printed step is correct. (6.14) (`proposition_6_2_stationary`) and (6.15) (`proposition_6_2_planar_oscillation`) follow the print.

**Proposition 6.2, (6.13).** The heat-selected flux correctors of the linearized
homogenization data are selected as in (6.7) independently of `s`. For each `s ∈ (0, d)`
they have a common scale, at least one, with stretched-exponential moments. Above that scale
their normalized `L²` oscillations obey the same bound at every unit slope. -/
theorem proposition_6_2_oscillation (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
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
  classical
  obtain ⟨β, C₀, hβ, hC₀, hbasis⟩ := exists_basis_fluxCorrector_common_scale d hd K hK
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hbasis' (s : Set.Ioo (0 : ℝ) (d : ℝ)) := hbasis s s.property.1 s.property.2
  choose Cs hCs hscale using hbasis'
  refine ⟨β, Real.sqrt d * C₀, hβ, mul_pos (Real.sqrt_pos.mpr hdpos) hC₀, Cs, hCs, ?_⟩
  intro P hP
  obtain ⟨H⟩ := homogenizationDataExists d hd K hK P hP
  have hunit (i : Fin d) : euclideanNorm (unitVector i) = 1 := by
    simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  let T : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i)) := fun i =>
    Classical.choice (nonempty_fluxCorrector hd hK hP (hunit i) (H.corrector (unitVector i)))
  refine ⟨H, H.linearizedFluxCorrector T, ?_⟩
  intro s
  obtain ⟨X, hXm, hXos, hX⟩ := hscale s P hP (fun i => H.corrector (unitVector i)) T
  refine ⟨X, hXm, hXos, ?_⟩
  filter_upwards [hX, ae_all_iff.mpr (fun i => (T i).locally_square_integrable),
    H.ae_linearizedFluxCorrector T] with a ha hl hheat
  refine ⟨ha.1, fun e => (hheat e).2.2, ?_⟩
  intro e he r hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (ha.1.trans hr)
  have hB : 0 ≤ C₀ * r ^ (1 - β * ((d : ℝ) - s)) :=
    mul_nonneg hC₀.le (Real.rpow_nonneg hr0.le _)
  have hbound := sqrt_setAverage_frobeniusNorm_sum_smul_oscillation_le
    (fun i x => (T i).potential a x) e hr0 he hB
    (fun i j k => (hl i r hr0 j k).1) (fun i => ha.2.2 i r hr)
  simpa only [HomogenizationData.linearizedFluxCorrector_potential, mul_assoc] using hbound

end QSH
