import QuantitativeStochasticHomogenization.Ch04.Sec06.CorrectorHalf
import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorEndpoint

/-!
# Unmollified corrector estimates (4.126) on the closed upper scale range

The estimates with ε < 1/2 hold with precisely the same constants at ε = 1/2
by lower semicontinuity. This includes the logarithmic critical rate. The
fractional order restriction from Remark D.6 remains in the fractional forms.
-/

open MeasureTheory
open scoped ENNReal

namespace QSH

/-- Estimate (4.126) for ε up to and including 1/2. -/
def NegativeSobolevCorrectorBelowLeHalf : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ m : ℕ, 0 < m → (m : ℝ) < (d : ℝ) / 2 →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z (2 + δ) (C * ε ^ m) ∧
          ∀ᵐ a ∂P,
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) ≤
            ENNReal.ofReal (Z a)

/-- Passage to ε = 1/2 for (4.126). -/
theorem negativeSobolevCorrectorBelowLeHalf : NegativeSobolevCorrectorBelowLeHalf := by
  intro d hd Λ hΛ m hm0 hmd
  obtain ⟨δ, C, hδ, hC, h⟩ :=
    negativeSobolevCorrectorBelow_of_one_le d hd Λ hΛ m hm0 hmd
  refine ⟨δ, C, hδ, hC, fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := h P hP
  refine ⟨S, fun e he => ?_⟩
  exact CorrectorHalf.extend (negativeIntegerSobolevNorm m (originBall d 1))
    (fun hf u hu ht => CorrectorHalf.integer_le_liminf hf m (ε := u) hu ht)
    S e (2 + δ) (fun ε => C * ε ^ m)
    (by fun_prop (disch := norm_num)) (by positivity) (hS e he)

/-- Estimate (4.126) for ε up to and including 1/2. -/
def NegativeSobolevCorrectorCriticalLeHalf : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 ≤ Λ → 0 < s → s < 2 → ∀ m : ℕ, (m : ℝ) = (d : ℝ) / 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) ∧
          ∀ᵐ a ∂P,
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) ≤
            ENNReal.ofReal (Z a)

/-- Passage to ε = 1/2 for (4.126). -/
theorem negativeSobolevCorrectorCriticalLeHalf : NegativeSobolevCorrectorCriticalLeHalf := by
  intro d hd Λ s hΛ hs0 hs2 m hmd
  obtain ⟨C, hC, h⟩ :=
    negativeSobolevCorrectorCritical_of_one_le d hd Λ s hΛ hs0 hs2 m hmd
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := h P hP
  refine ⟨S, fun e he => ?_⟩
  have hlog : 0 < |Real.log (1 / 2)| :=
    abs_pos.mpr (Real.log_neg (by norm_num) (by norm_num)).ne
  exact CorrectorHalf.extend (negativeIntegerSobolevNorm m (originBall d 1))
    (fun hf u hu ht => CorrectorHalf.integer_le_liminf hf m (ε := u) hu ht)
    S e s (fun ε => C * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2))
    (by fun_prop (disch := norm_num)) (by positivity) (hS e he)

/-- Estimate (4.126) for ε up to and including 1/2. -/
def NegativeSobolevCorrectorAtLeHalf : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 ≤ Λ → 0 < s → s < 2 → ∀ m : ℕ, (d : ℝ) / 2 < m →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P,
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) ≤
            ENNReal.ofReal (Z a)

/-- Passage to ε = 1/2 for (4.126). -/
theorem negativeSobolevCorrectorAtLeHalf : NegativeSobolevCorrectorAtLeHalf := by
  intro d hd Λ s hΛ hs0 hs2 m hm
  obtain ⟨C, hC, h⟩ :=
    negativeSobolevCorrectorAt_of_one_le d hd Λ s hΛ hs0 hs2 m hm
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := h P hP
  refine ⟨S, fun e he => ?_⟩
  exact CorrectorHalf.extend (negativeIntegerSobolevNorm m (originBall d 1))
    (fun hf u hu ht => CorrectorHalf.integer_le_liminf hf m (ε := u) hu ht)
    S e s (fun ε => C * ε ^ ((d : ℝ) / 2))
    (by fun_prop (disch := norm_num)) (by positivity) (hS e he)

/-- Estimate (4.126) for ε up to and including 1/2. -/
def NegativeSobolevCorrectorFracBelowLeHalf : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ α : ℝ, 0 < α → (∀ k : ℕ, α ≠ k) →
    α - ⌊α⌋ ≠ 1 / 2 → α < (d : ℝ) / 2 →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z (2 + δ) (C * ε ^ α) ∧
          ∀ᵐ a ∂P,
            (∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)) +
            ∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) j) ≤
            ENNReal.ofReal (Z a)

/-- Passage to ε = 1/2 for (4.126). -/
theorem negativeSobolevCorrectorFracBelowLeHalf : NegativeSobolevCorrectorFracBelowLeHalf := by
  intro d hd Λ hΛ α hα hαint hfrac hαd
  obtain ⟨δ, C, hδ, hC, h⟩ :=
    negativeSobolevCorrectorFracBelow_of_one_le d hd Λ hΛ α hα hαint hfrac hαd
  refine ⟨δ, C, hδ, hC, fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := h P hP
  refine ⟨S, fun e he => ?_⟩
  exact CorrectorHalf.extend (negativeSobolevNormBall α 2)
    (fun hf u hu ht => CorrectorHalf.fractional_le_liminf hf α (ε := u) hu ht)
    S e (2 + δ) (fun ε => C * ε ^ α)
    (by fun_prop (disch := norm_num)) (by positivity) (hS e he)

/-- Estimate (4.126) for ε up to and including 1/2. -/
def NegativeSobolevCorrectorFracAboveLeHalf : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 ≤ Λ → 0 < s → s < 2 → ∀ α : ℝ, (∀ k : ℕ, α ≠ k) →
    α - ⌊α⌋ ≠ 1 / 2 → (d : ℝ) / 2 < α →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P,
            (∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)) +
            ∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) j) ≤
            ENNReal.ofReal (Z a)

/-- Passage to ε = 1/2 for (4.126). -/
theorem negativeSobolevCorrectorFracAboveLeHalf : NegativeSobolevCorrectorFracAboveLeHalf := by
  intro d hd Λ s hΛ hs0 hs2 α hαint hfrac hαd
  obtain ⟨C, hC, h⟩ :=
    negativeSobolevCorrectorFracAbove_of_one_le d hd Λ s hΛ hs0 hs2 α hαint hfrac hαd
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := h P hP
  refine ⟨S, fun e he => ?_⟩
  exact CorrectorHalf.extend (negativeSobolevNormBall α 2)
    (fun hf u hu ht => CorrectorHalf.fractional_le_liminf hf α (ε := u) hu ht)
    S e s (fun ε => C * ε ^ ((d : ℝ) / 2))
    (by fun_prop (disch := norm_num)) (by positivity) (hS e he)

/-- Estimate (4.126) for ε up to and including 1/2. -/
def NegativeSobolevCorrectorLeHalf : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ m : ℕ, (d : ℝ) / 2 < m →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z 1 (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P,
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) ≤
            ENNReal.ofReal (Z a)

/-- Passage to ε = 1/2 for (4.126). -/
theorem negativeSobolevCorrectorLeHalf : NegativeSobolevCorrectorLeHalf :=
  fun d hd Λ hΛ m hm => negativeSobolevCorrectorAtLeHalf d hd Λ 1 hΛ one_pos one_lt_two m hm

end QSH
