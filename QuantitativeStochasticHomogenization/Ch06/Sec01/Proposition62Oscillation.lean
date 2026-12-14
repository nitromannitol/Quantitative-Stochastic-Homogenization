import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62OscillationAssembly
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorExistence
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorLinearFamily
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorSlopeBounds

/-!
# Uniform oscillation of the flux corrector

The normalized matrix oscillation estimate (6.13) holds for all unit slopes on one
almost-sure event above a common random scale, with the convention that the scale is at least one.
The bound at each basis slope is `exists_fluxCorrector_oscillation_rate`
(`Proposition62OscillationAssembly`), from the rate of the printed proof of Proposition 3.21
(`proposition_3_21_printed_rate`).
-/

open MeasureTheory

namespace QSH

/-- Filled gap (fill (3) of rw09d, approved lc-coord2 9 Dec 19:56Z; route (A), approved lc-coord2
2026-12-12): (6.13) by the argument of Lemma 6.1 with Proposition 3.21 (AKM 15618-15620), the
oscillation through Lemma 4.19 as for (6.14) and (6.15) (AKM 15612-15613): the heat averages of
`∇S` at the rate of Proposition 3.21 above an enlarged random scale
(`exists_fluxCorrector_heatGradient_rate_far`, fill (2)), the small scales by Lemma 6.1 Step 2
(deterministic) with Prop 3.21 / (3.103) in place of (3.87)
(`exists_fluxCorrector_smallScale_bound`), the rate itself from the printed proof of
Proposition 3.21 (`proposition_3_21_printed_rate`, fill (1)); the assembly is
`exists_fluxCorrector_oscillation_rate`. `β ≤ 1/(4d)` once for the whole of (6.13) (C1 of
fc-rw613b2): at `β = 1/(2d)` the margin of the `X'²` term vanishes; the exponent of the statement
is `β_in/2`, the factor 2 absorbing the constants that depend on `s` into the scale (R1 of
fc-rw613b2: the constants depending on `s` are absorbed into the scale `X_s`). (6.14)
(`proposition_6_2_stationary`) and (6.15) (`proposition_6_2_planar_oscillation`) follow the print.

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
  obtain ⟨c, hc, Cr, hCr, hrate⟩ := proposition_3_21_printed_rate d hd K hK
  obtain ⟨β, C₀, hβ, hC₀, Cs, hCs, hosc⟩ := exists_fluxCorrector_oscillation_rate d hd K hK hc hCr
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨β, Real.sqrt d * C₀, hβ, mul_pos (Real.sqrt_pos.mpr hdpos) hC₀, fun s => Cs s,
    fun s => hCs s s.property.1 s.property.2, ?_⟩
  intro P hP
  obtain ⟨H, hH⟩ := hrate P hP
  have hunit (i : Fin d) : euclideanNorm (unitVector i) = 1 := by
    simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  let T : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i)) := fun i =>
    Classical.choice (nonempty_fluxCorrector hd hK hP (hunit i) (H.corrector (unitVector i)))
  refine ⟨H, H.linearizedFluxCorrector T, ?_⟩
  intro s
  obtain ⟨X, hXos, hX1, hX⟩ := hosc P hP H hH s s.property.1 s.property.2
  refine ⟨X, hXos.1, hXos, ?_⟩
  filter_upwards [hX1, ae_all_iff.mpr fun i =>
      hX (unitVector i) (hunit i) (H.linearizedFluxCorrector T (unitVector i)),
    ae_all_iff.mpr (fun i => (T i).locally_square_integrable),
    H.ae_linearizedFluxCorrector T] with a ha1 ha hl hheat
  refine ⟨ha1, fun e => (hheat e).2.2, ?_⟩
  intro e he r hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (ha1.trans hr)
  have hB : 0 ≤ C₀ * r ^ (1 - β * ((d : ℝ) - s)) :=
    mul_nonneg hC₀.le (Real.rpow_nonneg hr0.le _)
  have hpot (i : Fin d) (x : Vec d) :
      (H.linearizedFluxCorrector T (unitVector i)).potential a x = (T i).potential a x := by
    rw [HomogenizationData.linearizedFluxCorrector_potential]
    simp [unitVector, Pi.single_apply]
  have hbound := sqrt_setAverage_frobeniusNorm_sum_smul_oscillation_le
    (fun i x => (T i).potential a x) e hr0 he hB (fun i j k => (hl i r hr0 j k).1)
    (fun i => by simpa only [hpot] using ha i r hr)
  simpa only [HomogenizationData.linearizedFluxCorrector_potential, mul_assoc] using hbound

end QSH
