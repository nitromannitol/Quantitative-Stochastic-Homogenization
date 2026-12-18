import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317Endpoint
import QuantitativeStochasticHomogenization.Ch04.Sec01.UnitEllipticityEnergy

/-!
# Lemma 4.17 at all allowed ellipticities

At unit ellipticity all maximizing gradients equal the homogenized slope,
and every corrector datum has zero weak gradient almost everywhere. Thus
the discrepancy vanishes for arbitrary data and maximizing representatives.
-/

open MeasureTheory Filter
noncomputable section
namespace QSH
variable {d : ℕ}

/-- Lemma 4.17 with the full bootstrap range, including unit ellipticity. -/
theorem lemma_4_17_ext_of_one_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {s α CF : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            AEOsBound P (fun a => Real.sqrt (∫ y, heatKernel x r y *
                euclideanNorm ((v a).grad y -
                  (homogenizedSlope S.homogenized p q +
                    (S.corrector (homogenizedSlope S.homogenized p q)).grad a y)) ^ 2))
              s (C * r ^ (-α)) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP S J hJ hF x r hr p q hp hq v hv => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    have hslope : homogenizedSlope S.homogenized p q = q-p := by
      simp [homogenizedSlope, S.homogenized_eq_one_of_unit_ellipticity]
    refine (osBound_zero (P := P) hs0 (by positivity : 0 < 1 * r ^ (-α))).aeOsBound_of_ae_eq ?_
    filter_upwards [hv] with a ha
    have hg := ha.grad_ae_eq_of_unit_ellipticity hd hP hr0
    have hz := ((S.corrector (homogenizedSlope S.homogenized p q)).const_and_zero_at_unit_ellipticity hd a).1
    have hzero : (fun y => heatKernel x r y *
        euclideanNorm ((v a).grad y -
          (homogenizedSlope S.homogenized p q +
            (S.corrector (homogenizedSlope S.homogenized p q)).grad a y)) ^ 2)
        =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hg,hz] with y hy hz'
      simp [hy, hz', hslope, euclideanNorm, euclideanSq, dot]
    rw [integral_congr_ae hzero, integral_zero, Real.sqrt_zero]
  · exact lemma_4_17_ext hd hΛ hs0 hs2 hα0 hαs hCF

end QSH
