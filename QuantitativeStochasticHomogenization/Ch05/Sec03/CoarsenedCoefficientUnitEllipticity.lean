import QuantitativeStochasticHomogenization.Ch04.Sec01.UnitEllipticityEnergy
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimatesAll

/-!
# Lemma 5.24 at unit ellipticity

At unit ellipticity the energy is its homogenized quadratic form. The
polarization in Definition 5.23 cancels and every flux is already the
homogenized flux. Both defects therefore vanish at every centre and
positive scale.
-/

open MeasureTheory Set Filter
noncomputable section
namespace QSH
variable {d : ℕ}

/-- The homogenized unit energy is half the squared difference of the two slopes. -/
theorem homogenizedJ1_one_eq (p q : Vec d) :
    homogenizedJ1 1 p q = (1 / 2 : ℝ) * euclideanSq (p - q) := by
  rw [homogenizedJ1, inv_one, Matrix.one_mulVec, Matrix.one_mulVec, euclideanSq,
    TwoScale.dot_sub_left', dot_sub_right_eq, dot_sub_right_eq, dot_comm' q p]
  ring

/-- The polarization of the unit energy in Definition 5.23 vanishes. -/
theorem coarsenedCoefficient_eq_zero_of_unit_ellipticity (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P)
    (a : CoefficientField d 1) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    coarsenedCoefficient a 1 z r = 0 := by
  ext j k
  simp only [coarsenedCoefficient, Matrix.one_mulVec,
    J1Heat_eq_homogenized_of_unit_ellipticity hd hP a z hr, homogenizedJ1_one_eq,
    Matrix.zero_apply]
  have hp : unitVector j + unitVector k - unitVector j = unitVector k := by abel
  have hm : unitVector j - unitVector k - unitVector j = -unitVector k := by abel
  rw [hp, hm]
  simp only [euclideanSq, dot, Pi.neg_apply, neg_mul_neg, sub_self, zero_div]

/-- The supremum of the unit flux defects is zero. -/
theorem coarseFluxDefect_eq_zero_of_unit_ellipticity (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P)
    (a : CoefficientField d 1) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    coarseFluxDefect a 1 z r = 0 := by
  unfold coarseFluxDefect
  simp only [coarsenedCoefficient_eq_zero_of_unit_ellipticity hd hP a z hr,
    add_zero, a.eq_one_of_unit_ellipticity, Matrix.one_mulVec, sub_self]
  have hz : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
  rw [hz]
  have he : {e : ℝ | ∃ w : HarmonicA1 a,
      Integrable (fun x => heatKernel z r x * euclideanNorm (w.grad x) ^ 2) ∧
      Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (w.grad x) ^ 2) ≤ 1 ∧ e = 0} =
      {0} := by
    ext e
    constructor
    · rintro ⟨w, -, -, hw⟩
      exact hw
    · intro he
      refine ⟨zeroHarmonicA1 a, ?_, ?_, he⟩
      · simp [zeroHarmonicA1, hz]
      · simp [zeroHarmonicA1, hz]
  rw [he, csSup_singleton]

/-- Lemma 5.24, including unit ellipticity and every exponent 0<s<2. -/
theorem lemma_5_24_of_one_le {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
        AEOsBound P (fun a => matrixSize (coarsenedCoefficient a S.homogenized z r)) s
            (C * r ^ (-(d : ℝ) / 2)) ∧
          AEOsBound P (fun a => coarseFluxDefect a S.homogenized z r) (s / 2)
            (C * r ^ (-(d : ℝ))) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP S z r hr => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    rw [S.homogenized_eq_one_of_unit_ellipticity]
    refine ⟨aeOsBound_zero_of_forall (fun a => ?_) hs0 (by positivity),
      aeOsBound_zero_of_forall (fun a => coarseFluxDefect_eq_zero_of_unit_ellipticity hd hP a z hr0)
        (by linarith) (by positivity)⟩
    simp [coarsenedCoefficient_eq_zero_of_unit_ellipticity hd hP a z hr0, matrixSize]
  · exact lemma_5_24 hd hΛ hs0 hs2

end QSH
