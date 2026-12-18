import QuantitativeStochasticHomogenization.Ch03.Sec04.HomogenizationDataUnitEllipticity
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma323

/-!
# Gaussian corrector estimates including unit ellipticity

The unit homogenization datum has zero corrector and identity coefficient and
homogenized matrices. Gaussian averages of its corrected fields therefore
agree exactly with their homogenized values. This proves the endpoint of the
Gaussian rate and expectation estimates.
-/

open MeasureTheory Filter Set
noncomputable section
namespace QSH
open BaseExponent
variable {d : ℕ} {Λ : ℝ}

/-- The corrected field of the unit datum is the constant slope. -/
theorem correctedField_unitHomogenizationData {P : Measure (CoefficientField d 1)}
    (hP : LawHypotheses P) (a : CoefficientField d 1) (e x : Vec d) :
    correctedField (unitHomogenizationData P hP) a e x = e := by
  simp only [correctedField, correctedCoordinate, unitHomogenizationData, zeroCorrectorOne,
    add_zero, sum_smul_unitVector_eq]

/-- Proposition 3.21, including unit ellipticity. -/
theorem proposition_3_21_printed_of_one_le (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C μ : ℝ → ℝ, (∀ τ : ℝ, 0 < τ → τ < d → 0 < C τ ∧ 0 < μ τ) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
        ∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P S τ (C τ) (μ τ) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨fun _ => 1, fun _ => 1, fun _ _ _ => ⟨one_pos, one_pos⟩, fun P hP => ?_⟩
    have := hP.1
    refine ⟨unitHomogenizationData P hP, fun τ hτ _ => ?_⟩
    refine ⟨fun _ _ => 0, measurable_const, fun z => ⟨?_, ?_⟩⟩
    · refine ⟨measurable_const, hτ, one_pos, ?_⟩
      simp [Real.zero_rpow hτ.ne']
    · refine Eventually.of_forall fun a r hr _ e => ?_
      have hr0 : 0 < r := by linarith
      have hi := integrable_heatKernel z hr0
      have h1 := integral_heatKernel z hr0
      simp only [correctedField_unitHomogenizationData]
      simp only [a.eq_one_of_unit_ellipticity, unitHomogenizationData, Matrix.one_mulVec,
        integral_smul_const, integral_mul_const, h1, one_smul, one_mul, sub_self, abs_zero]
      refine ⟨hi.smul_const e, hi.smul_const e, hi.mul_const (dot e e), ?_, ?_, by positivity⟩
      all_goals
        rw [show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot]]
        exact mul_nonneg (Real.rpow_nonneg hr0.le _) (Real.sqrt_nonneg _)
  · exact proposition_3_21_printed d hd Λ hΛ

/-- The uniform formulation of the same Gaussian corrector rate. -/
theorem uniformGaussianCorrectorRate_of_one_le (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C μ : ℝ → ℝ, (∀ τ : ℝ, 0 < τ → τ < d → 0 < C τ ∧ 0 < μ τ) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
        ∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P S τ (C τ) (μ τ) :=
  proposition_3_21_printed_of_one_le d hd Λ hΛ

/-- Lemma 3.23, including unit ellipticity. -/
theorem lemma_3_23_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ e : Vec d,
        euclideanNorm e = 1 →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • (correctedField S a e y - e)) ∧
          Integrable (fun y => heatKernel x r y •
            ((a y).mulVec (correctedField S a e y) - S.homogenized.mulVec e)) ∧
          Integrable (fun y => heatKernel x r y *
            ((1 / 2) * dot (correctedField S a e y) ((a y).mulVec (correctedField S a e y)) -
              (1 / 2) * dot e (S.homogenized.mulVec e)))) ∧
        Integrable (fun a => ∫ y, heatKernel x r y • (correctedField S a e y - e)) P ∧
        Integrable (fun a => ∫ y, heatKernel x r y •
          ((a y).mulVec (correctedField S a e y) - S.homogenized.mulVec e)) P ∧
        Integrable (fun a => ∫ y, heatKernel x r y *
          ((1 / 2) * dot (correctedField S a e y) ((a y).mulVec (correctedField S a e y)) -
            (1 / 2) * dot e (S.homogenized.mulVec e))) P ∧
        euclideanNorm (∫ a, (∫ y, heatKernel x r y • (correctedField S a e y - e)) ∂P) ≤
          C * Real.exp (-(c * r ^ 2)) ∧
        euclideanNorm (∫ a, (∫ y, heatKernel x r y •
          ((a y).mulVec (correctedField S a e y) - S.homogenized.mulVec e)) ∂P) ≤
          C * Real.exp (-(c * r ^ 2)) ∧
        |∫ a, (∫ y, heatKernel x r y *
          ((1 / 2) * dot (correctedField S a e y) ((a y).mulVec (correctedField S a e y)) -
            (1 / 2) * dot e (S.homogenized.mulVec e))) ∂P| ≤
          C * Real.exp (-(c * r ^ 2)) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, 1, one_pos, one_pos, fun P hP => ?_⟩
    have := hP.1
    refine ⟨unitHomogenizationData P hP, fun x r hr e he => ?_⟩
    simp only [correctedField_unitHomogenizationData]
    simp only [CoefficientField.eq_one_of_unit_ellipticity, unitHomogenizationData, Matrix.one_mulVec,
      sub_self, smul_zero, mul_zero, integral_zero, one_mul, abs_zero]
    simp [euclideanNorm, euclideanSq, dot]; positivity
  · exact lemma_3_23 hd hΛ

end QSH
