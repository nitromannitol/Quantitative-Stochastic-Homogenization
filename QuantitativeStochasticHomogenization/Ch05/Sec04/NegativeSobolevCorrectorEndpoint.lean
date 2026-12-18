import QuantitativeStochasticHomogenization.Ch05.Sec04.MollifiedNegativeSobolevCorrectorHolds
import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorStageB
import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorAt
import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorFrac
import QuantitativeStochasticHomogenization.Ch03.Sec04.HomogenizationDataUnitEllipticity
import QuantitativeStochasticHomogenization.Ch06.Sec02.MollifierConv
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatScaleSummation

/-!
# Theorem 4.24 at unit ellipticity

The condition `1 ≤ Λ` is sufficient. At the endpoint all correctors of
the selected unit datum vanish pointwise. Constant flux and energy
are preserved by the mollifier, so each error in (4.125) and (4.126)
vanishes. For `Λ > 1` the existing proofs apply.
-/
open MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace QSH

variable {d : ℕ}

/-- The zero field has zero dual norm at every tested order. -/
private theorem negativeSobolevNormBall_zero_424 (α p : ℝ) :
    negativeSobolevNormBall (d := d) α p (fun _ => 0) = 0 := by
  simp [negativeSobolevNormBall]

private theorem vectorNegativeIntegerSobolevNorm_zero_424 (m : ℕ) (U : Set (Vec d)) :
    vectorNegativeIntegerSobolevNorm m U (fun _ => 0) = 0 := by
  simp [vectorNegativeIntegerSobolevNorm, negativeIntegerSobolevNorm]

/-- The unit homogenization datum gives no mollified gradient, flux or
energy error at any positive scale. -/
theorem mollifiedCorrector_unit_zero {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P)
    (α p : ℝ) (e : Vec d) {ε : ℝ} (hε : 0 < ε) (a : CoefficientField d 1) :
    mollifiedCorrectorGradFlux (unitHomogenizationData P hP) α p e ε a = 0 ∧
    mollifiedCorrectorEnergy (unitHomogenizationData P hP) α p e ε a = 0 := by
  have hzero : mollifierConv (d := d) ε (fun _ => 0) = fun _ => 0 :=
    funext (mollifierConv_const hε 0)
  constructor
  · simp [mollifiedCorrectorGradFlux, unitHomogenizationData, zeroCorrectorOne,
      a.eq_one_of_unit_ellipticity, Matrix.one_mulVec, mollifierConv_const hε, hzero,
      negativeSobolevNormBall_zero_424]
  · simp [mollifiedCorrectorEnergy, unitHomogenizationData, zeroCorrectorOne,
      a.eq_one_of_unit_ellipticity, Matrix.one_mulVec, mollifierConv_const hε,
      negativeSobolevNormBall_zero_424]

/-- The unit homogenization datum also has no unmollified integer-order error. -/
theorem negativeIntegerCorrector_unit_zero {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P)
    (m : ℕ) (e : Vec d) (ε : ℝ) (a : CoefficientField d 1) :
    vectorNegativeIntegerSobolevNorm m (originBall d 1)
      (fun x => ((unitHomogenizationData P hP).corrector e).grad a (ε⁻¹ • x)) +
    vectorNegativeIntegerSobolevNorm m (originBall d 1)
      (fun x => (a (ε⁻¹ • x)).mulVec
        (e + ((unitHomogenizationData P hP).corrector e).grad a (ε⁻¹ • x)) -
          (unitHomogenizationData P hP).homogenized.mulVec e) = 0 := by
  simp [unitHomogenizationData, zeroCorrectorOne, a.eq_one_of_unit_ellipticity,
    Matrix.one_mulVec, vectorNegativeIntegerSobolevNorm_zero_424]

/-- The corresponding unmollified error in the norm (B.4). -/
theorem negativeFractionalCorrector_unit_zero {P : Measure (CoefficientField d 1)}
    (hP : LawHypotheses P) (α p : ℝ) (e : Vec d) (ε : ℝ) (a : CoefficientField d 1) :
    (∑ j : Fin d, negativeSobolevNormBall α p
      (fun x => ((unitHomogenizationData P hP).corrector e).grad a (ε⁻¹ • x) j)) +
    ∑ j : Fin d, negativeSobolevNormBall α p
      (fun x => ((a (ε⁻¹ • x)).mulVec
        (e + ((unitHomogenizationData P hP).corrector e).grad a (ε⁻¹ • x)) -
          (unitHomogenizationData P hP).homogenized.mulVec e) j) = 0 := by
  simp [unitHomogenizationData, zeroCorrectorOne, a.eq_one_of_unit_ellipticity,
    Matrix.one_mulVec, negativeSobolevNormBall_zero_424]

private theorem zero_majorant_424 {P : Measure (CoefficientField d 1)} [IsProbabilityMeasure P]
    {F : CoefficientField d 1 → ℝ≥0∞} {s Θ : ℝ} (hs : 0 < s) (hΘ : 0 < Θ)
    (hF : ∀ a, F a = 0) :
    ∃ Z : CoefficientField d 1 → ℝ, Measurable Z ∧ OsBound P Z s Θ ∧
      ∀ᵐ a ∂P, F a ≤ ENNReal.ofReal (Z a) := by
  exact ⟨fun _ => 0, measurable_const, osBound_zero hs hΘ,
    Eventually.of_forall fun a => by simp [hF a]⟩

/-- MollifiedNegativeSobolevCorrectorBelowLeHalf with the unit ellipticity endpoint included. -/
def MollifiedNegativeSobolevCorrectorBelowLeHalfOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ α : ℝ, 0 < α → α < (d : ℝ) / 2 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        (∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z (2 + δ) (C * ε ^ α) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorGradFlux S α p e ε a ≤ ENNReal.ofReal (Z a)) ∧
        (∃ W : CoefficientField d Λ → ℝ, Measurable W ∧ OsBound P W (1 + δ) (C * ε ^ α) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorEnergy S α p e ε a ≤ ENNReal.ofReal (W a))

/-- The corresponding estimate including unit ellipticity. -/
theorem mollifiedNegativeSobolevCorrectorBelowLeHalf_of_one_le : MollifiedNegativeSobolevCorrectorBelowLeHalfOfOneLe := by
  intro d hd Λ hΛ α hα hαd
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact mollifiedNegativeSobolevCorrectorBelowLeHalf_holds d hd Λ hlt α hα hαd
  refine ⟨1, one_pos, fun p _ _ => ⟨1, one_pos, fun P hP => ?_⟩⟩
  have := hP.1
  refine ⟨unitHomogenizationData P hP, fun e _ ε hε _ => ⟨?_, ?_⟩⟩
  · exact zero_majorant_424 (by norm_num) (by positivity)
      (fun a => (mollifiedCorrector_unit_zero hP α p e hε a).1)
  · exact zero_majorant_424 (by norm_num) (by positivity)
      (fun a => (mollifiedCorrector_unit_zero hP α p e hε a).2)

/-- MollifiedNegativeSobolevCorrectorCriticalLeHalf with the unit ellipticity endpoint included. -/
def MollifiedNegativeSobolevCorrectorCriticalLeHalfOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 ≤ Λ → 0 < s → s < 2 → ∀ α : ℝ, α = (d : ℝ) / 2 →
    ∀ p : ℝ, 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        (∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorGradFlux S α p e ε a ≤ ENNReal.ofReal (Z a)) ∧
        (s < 1 → ∃ W : CoefficientField d Λ → ℝ, Measurable W ∧
          OsBound P W s (C * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorEnergy S α p e ε a ≤ ENNReal.ofReal (W a))

/-- The corresponding estimate including unit ellipticity. -/
theorem mollifiedNegativeSobolevCorrectorCriticalLeHalf_of_one_le : MollifiedNegativeSobolevCorrectorCriticalLeHalfOfOneLe := by
  intro d hd Λ s hΛ hs0 hs2 α hαd p hp hfrac
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact mollifiedNegativeSobolevCorrectorCriticalLeHalf_holds d hd Λ s hlt hs0 hs2 α hαd p hp hfrac
  refine ⟨1, one_pos, fun P hP => ?_⟩
  have := hP.1
  refine ⟨unitHomogenizationData P hP, fun e _ ε hε hε2 => ?_⟩
  have hlog : 0 < |Real.log ε| := abs_pos.mpr (Real.log_neg hε (by linarith)).ne
  refine ⟨?_, fun _ => ?_⟩
  · exact zero_majorant_424 hs0 (by positivity)
      (fun a => (mollifiedCorrector_unit_zero hP α p e hε a).1)
  · exact zero_majorant_424 hs0 (by positivity)
      (fun a => (mollifiedCorrector_unit_zero hP α p e hε a).2)

/-- MollifiedNegativeSobolevCorrectorAboveLeHalf with the unit ellipticity endpoint included. -/
def MollifiedNegativeSobolevCorrectorAboveLeHalfOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 ≤ Λ → 0 < s → s < 2 → ∀ α : ℝ, (d : ℝ) / 2 < α →
    ∀ p : ℝ, 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        (∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorGradFlux S α p e ε a ≤ ENNReal.ofReal (Z a)) ∧
        (s < 1 → ∃ W : CoefficientField d Λ → ℝ, Measurable W ∧
          OsBound P W s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorEnergy S α p e ε a ≤ ENNReal.ofReal (W a))

/-- The corresponding estimate including unit ellipticity. -/
theorem mollifiedNegativeSobolevCorrectorAboveLeHalf_of_one_le : MollifiedNegativeSobolevCorrectorAboveLeHalfOfOneLe := by
  intro d hd Λ s hΛ hs0 hs2 α hαd p hp hfrac
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact mollifiedNegativeSobolevCorrectorAboveLeHalf_holds d hd Λ s hlt hs0 hs2 α hαd p hp hfrac
  refine ⟨1, one_pos, fun P hP => ?_⟩
  have := hP.1
  refine ⟨unitHomogenizationData P hP, fun e _ ε hε _ => ?_⟩
  refine ⟨?_, fun _ => ?_⟩
  · exact zero_majorant_424 hs0 (by positivity)
      (fun a => (mollifiedCorrector_unit_zero hP α p e hε a).1)
  · exact zero_majorant_424 hs0 (by positivity)
      (fun a => (mollifiedCorrector_unit_zero hP α p e hε a).2)

/-- NegativeSobolevCorrectorBelow with the unit ellipticity endpoint included. -/
def NegativeSobolevCorrectorBelowOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ m : ℕ, 0 < m → (m : ℝ) < (d : ℝ) / 2 →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z (2 + δ) (C * ε ^ m) ∧
          ∀ᵐ a ∂P,
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) ≤
            ENNReal.ofReal (Z a)

/-- The corresponding estimate including unit ellipticity. -/
theorem negativeSobolevCorrectorBelow_of_one_le : NegativeSobolevCorrectorBelowOfOneLe := by
  intro d hd Λ hΛ m hm0 hmd
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact negativeSobolevCorrectorBelow_holds d hd Λ hlt m hm0 hmd
  refine ⟨1, 1, one_pos, one_pos, fun P hP => ?_⟩
  have := hP.1
  exact ⟨unitHomogenizationData P hP, fun e _ ε hε _ =>
    zero_majorant_424 (by norm_num) (by positivity) (negativeIntegerCorrector_unit_zero hP m e ε)⟩

/-- NegativeSobolevCorrectorCritical with the unit ellipticity endpoint included. -/
def NegativeSobolevCorrectorCriticalOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 ≤ Λ → 0 < s → s < 2 → ∀ m : ℕ, (m : ℝ) = (d : ℝ) / 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) ∧
          ∀ᵐ a ∂P,
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) ≤
            ENNReal.ofReal (Z a)

/-- The corresponding estimate including unit ellipticity. -/
theorem negativeSobolevCorrectorCritical_of_one_le : NegativeSobolevCorrectorCriticalOfOneLe := by
  intro d hd Λ s hΛ hs0 hs2 m hmd
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact negativeSobolevCorrectorCritical_holds d hd Λ s hlt hs0 hs2 m hmd
  refine ⟨1, one_pos, fun P hP => ?_⟩
  have := hP.1
  refine ⟨unitHomogenizationData P hP, fun e _ ε hε hε2 => ?_⟩
  have hlog : 0 < |Real.log ε| := abs_pos.mpr (Real.log_neg hε (by linarith)).ne
  exact zero_majorant_424 hs0 (by positivity) (negativeIntegerCorrector_unit_zero hP m e ε)

/-- NegativeSobolevCorrectorAt with the unit ellipticity endpoint included. -/
def NegativeSobolevCorrectorAtOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 ≤ Λ → 0 < s → s < 2 → ∀ m : ℕ, (d : ℝ) / 2 < m →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P,
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) ≤
            ENNReal.ofReal (Z a)

/-- The corresponding estimate including unit ellipticity. -/
theorem negativeSobolevCorrectorAt_of_one_le : NegativeSobolevCorrectorAtOfOneLe := by
  intro d hd Λ s hΛ hs0 hs2 m hm
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact negativeSobolevCorrectorAt_holds d hd Λ s hlt hs0 hs2 m hm
  refine ⟨1, one_pos, fun P hP => ?_⟩
  have := hP.1
  exact ⟨unitHomogenizationData P hP, fun e _ ε hε _ =>
    zero_majorant_424 hs0 (by positivity) (negativeIntegerCorrector_unit_zero hP m e ε)⟩

/-- NegativeSobolevCorrectorFracBelow with the unit ellipticity endpoint included. -/
def NegativeSobolevCorrectorFracBelowOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ α : ℝ, 0 < α → (∀ k : ℕ, α ≠ k) →
    α - ⌊α⌋ ≠ 1 / 2 → α < (d : ℝ) / 2 →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z (2 + δ) (C * ε ^ α) ∧
          ∀ᵐ a ∂P,
            (∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)) +
            ∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) j) ≤
            ENNReal.ofReal (Z a)

/-- The corresponding estimate including unit ellipticity. -/
theorem negativeSobolevCorrectorFracBelow_of_one_le : NegativeSobolevCorrectorFracBelowOfOneLe := by
  intro d hd Λ hΛ α hα hαint hfrac hαd
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact negativeSobolevCorrectorFracBelow_holds d hd Λ hlt α hα hαint hfrac hαd
  refine ⟨1, 1, one_pos, one_pos, fun P hP => ?_⟩
  have := hP.1
  exact ⟨unitHomogenizationData P hP, fun e _ ε hε _ =>
    zero_majorant_424 (by norm_num) (by positivity) (negativeFractionalCorrector_unit_zero hP α 2 e ε)⟩

/-- NegativeSobolevCorrectorFracAbove with the unit ellipticity endpoint included. -/
def NegativeSobolevCorrectorFracAboveOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 ≤ Λ → 0 < s → s < 2 → ∀ α : ℝ, (∀ k : ℕ, α ≠ k) →
    α - ⌊α⌋ ≠ 1 / 2 → (d : ℝ) / 2 < α →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P,
            (∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)) +
            ∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) j) ≤
            ENNReal.ofReal (Z a)

/-- The corresponding estimate including unit ellipticity. -/
theorem negativeSobolevCorrectorFracAbove_of_one_le : NegativeSobolevCorrectorFracAboveOfOneLe := by
  intro d hd Λ s hΛ hs0 hs2 α hαint hfrac hαd
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact negativeSobolevCorrectorFracAbove_holds d hd Λ s hlt hs0 hs2 α hαint hfrac hαd
  refine ⟨1, one_pos, fun P hP => ?_⟩
  have := hP.1
  exact ⟨unitHomogenizationData P hP, fun e _ ε hε _ =>
    zero_majorant_424 hs0 (by positivity) (negativeFractionalCorrector_unit_zero hP α 2 e ε)⟩

/-- E7 with unit ellipticity included, and the original scale range. -/
def NegativeSobolevCorrectorOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ m : ℕ, (d : ℝ) / 2 < m →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z 1 (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P,
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) ≤
            ENNReal.ofReal (Z a)

/-- The E7 sibling is the case s=1. -/
theorem negativeSobolevCorrector_of_one_le : NegativeSobolevCorrectorOfOneLe :=
  fun d hd Λ hΛ m hm => negativeSobolevCorrectorAt_of_one_le d hd Λ 1 hΛ one_pos one_lt_two m hm

end QSH
