import QuantitativeStochasticHomogenization.Ch01.Sec04.SubcubeAveragesCore
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity
import QuantitativeStochasticHomogenization.Ch04.Sec01.Lemma44Endpoint
import QuantitativeStochasticHomogenization.Ch03.Sec04.HomogenizationDataUnitEllipticity
import QuantitativeStochasticHomogenization.Ch05.Sec04.UniformExpectationJ1
import QuantitativeStochasticHomogenization.Ch04.Sec04.Proposition411Endpoint

/-!
# Energy quantities at unit ellipticity

All unit-elliptic coefficient fields are identical pointwise. Their corrected
affine fields give the identity Gram matrix and the load q-p for every
normalized heat mask. Hence the energy is its exact homogenized value.
This supplies the endpoint of the localization, additivity, expectation and
fluctuation estimates without changing their strict-bound interfaces.
-/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace QSH
variable {d : ℕ}

/-- Every function of a unit coefficient field is constant. -/
theorem integral_eq_apply_of_unit_ellipticity {P : Measure (CoefficientField d 1)}
    [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : CoefficientField d 1 → E) (a : CoefficientField d 1) : ∫ b, f b ∂P = f a := by
  have he : f = fun _ => f a := funext fun b => congrArg f (b.eq_of_unit_ellipticity a)
  rw [he, integral_const, probReal_univ, one_smul]

/-- Structure and heat-kernel Gram and load at unit ellipticity. -/
theorem unitJ1Heat_structure (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P) (a : CoefficientField d 1)
    (z : Vec d) {r : ℝ} (hr : 0 < r) :
    let S := unitHomogenizationData P hP
    J1Structure S a ∧ J1Mask S a (heatKernel z r) ∧
      J1Gram S a (heatKernel z r) = 1 ∧
      ∀ p q : Vec d, J1Load S a (heatKernel z r) p q = q-p := by
  have := hP.1
  let S := unitHomogenizationData P hP
  obtain ⟨a', ha'⟩ := (ae_j1Structure_of_one_le hd le_rfl hP S).exists
  have hS : J1Structure S a := a'.eq_of_unit_ellipticity a ▸ ha'
  have hcol (i : Fin d) (x : Vec d) : correctorColumn S a i x = unitVector i := by
    simp [correctorColumn, S, unitHomogenizationData, zeroCorrectorOne]
  have hgram : J1Gram S a (heatKernel z r) = 1 := by
    ext i j
    simp only [J1Gram, hcol, a.eq_one_of_unit_ellipticity, Matrix.one_mulVec,
      integral_mul_const, integral_heatKernel z hr, one_mul, Matrix.one_apply]
    rw [dot_unitVector_left_eq_apply]
    simp [unitVector, Pi.single_apply]
  have hload (p q : Vec d) : J1Load S a (heatKernel z r) p q = q-p := by
    funext i
    simp only [J1Load, hcol, a.eq_one_of_unit_ellipticity, Matrix.one_mulVec,
      integral_mul_const, integral_heatKernel z hr, one_mul, Pi.sub_apply]
    rw [dot_comm' p, dot_comm' q, dot_unitVector_left_eq_apply, dot_unitVector_left_eq_apply]
    ring
  have hmask : J1Mask S a (heatKernel z r) := by
    refine ⟨heatKernel_nonneg z r, integrable_heatKernel z hr, integral_heatKernel z hr,
      fun i => ?_, ?_⟩
    · simp only [hcol]
      exact (integrable_heatKernel z hr).mul_const _
    · rw [hgram]; exact isUnit_one
  exact ⟨hS, hmask, hgram, hload⟩

/-- The energy at every positive heat scale is its homogenized value at unit
ellipticity. -/
theorem J1Heat_eq_homogenized_of_unit_ellipticity (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P) (a : CoefficientField d 1)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (p q : Vec d) : J1Heat a z r p q = homogenizedJ1 1 p q := by
  obtain ⟨hS, hmask, hgram, hload⟩ := unitJ1Heat_structure hd hP a z hr
  simp only [J1Heat, hS.J1_eq_half_dot_slope hmask, J1Slope, hgram, hload, inv_one, Matrix.one_mulVec,
    homogenizedJ1, TwoScale.dot_sub_left', dot_sub_right_eq]
  rw [dot_comm' q p]
  ring

/-- All maximizing gradients, with arbitrary representative, equal the
homogenized slope at unit ellipticity. -/
theorem IsJ1Maximizer.grad_ae_eq_of_unit_ellipticity (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P) {a : CoefficientField d 1}
    {z : Vec d} {r : ℝ} (hr : 0 < r) {p q : Vec d} {v : HarmonicA1 a}
    (hv : IsJ1Maximizer a (heatKernel z r) p q v) :
    v.grad =ᵐ[volume] fun _ => q-p := by
  obtain ⟨hS, hmask, hgram, hload⟩ := unitJ1Heat_structure hd hP a z hr
  filter_upwards [hv.grad_ae_eq hS hmask] with y hy
  rw [hy, J1Slope, hgram, hload, inv_one, Matrix.one_mulVec]
  simp [correctedAffineGrad, unitHomogenizationData, zeroCorrectorOne]

/-- A random variable which is identically zero has the required stochastic
bound at every positive scale and exponent. -/
theorem aeOsBound_zero_of_forall {P : Measure (CoefficientField d 1)}
    [IsProbabilityMeasure P] {X : CoefficientField d 1 → ℝ} (hX : ∀ a, X a = 0)
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C) : AEOsBound P X s C := by
  have h0 : OsBound P (fun _ => 0) s C := by
    refine ⟨measurable_const, hs, hC, ?_⟩
    simp [Real.zero_rpow hs.ne']
  exact h0.aeOsBound_of_ae_eq (Eventually.of_forall hX)

/-- The localization estimate of Theorem 4.6, including unit ellipticity. -/
theorem uniformLocalizationJ1Full_of_one_le (d : ℕ) (hd : 2 ≤ d) (Λ s δ ε : ℝ)
    (hΛ : 1 ≤ Λ) (hs : 0 < s) (hs2 : s < 2) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ Jδ : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ,
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
          euclideanNorm p < 1 → euclideanNorm q < 1 →
          @Measurable (CoefficientField d Λ) ℝ (localSigma (ball z (r ^ (1 + δ))))
            inferInstance (fun a => Jδ a z r p q) ∧
          AEOsBound P (fun a => |J1Heat a z r p q - Jδ a z r p q|) s
            (C * r ^ (-(min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε))) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun _ _ _ p q => homogenizedJ1 1 p q,
      fun P hP z r hr p q _ _ => ⟨measurable_const, ?_⟩⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    exact aeOsBound_zero_of_forall (fun a => by simp [J1Heat_eq_homogenized_of_unit_ellipticity hd hP a z hr0])
      hs (by positivity)
  · exact uniformLocalizationJ1Full_holds d hd Λ s δ ε hΛ hs hs2 hδ hε

/-- The additivity estimate of Theorem 4.6, including unit ellipticity. -/
theorem uniformAdditivityJ1_of_one_le (d : ℕ) (hd : 2 ≤ d) (Λ s : ℝ)
    (hΛ : 1 ≤ Λ) (hs : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ (z : Vec d) (r R : ℝ), 1 ≤ r → r < R → ∀ p q : Vec d,
      euclideanNorm p < 1 → euclideanNorm q < 1 →
      (∀ᵐ a ∂P, Integrable
        (fun x => heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) x * J1Heat a x r p q)) ∧
      AEOsBound P (fun a => |J1Heat a z R p q -
        ∫ x, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) x * J1Heat a x r p q|)
        (s / 2) (C * r ^ (-(d : ℝ))) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP z r R hr hR p q _ _ => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    have hR0 : 0 < R := by linarith
    have ht : 0 < Real.sqrt (R^2-r^2) := Real.sqrt_pos.2 (by nlinarith)
    refine ⟨Eventually.of_forall fun a => ?_, ?_⟩
    · simp only [J1Heat_eq_homogenized_of_unit_ellipticity hd hP a _ hr0]
      exact (integrable_heatKernel z ht).mul_const _
    · refine aeOsBound_zero_of_forall (fun a => ?_) (by linarith) (by positivity)
      simp only [J1Heat_eq_homogenized_of_unit_ellipticity hd hP a _ hr0,
        J1Heat_eq_homogenized_of_unit_ellipticity hd hP a z hR0, integral_mul_const,
        integral_heatKernel z ht, one_mul, sub_self, abs_zero]
  · exact uniformAdditivityJ1_holds d hd Λ s hΛ hs hs2

/-- The fluctuation estimate of Theorem 4.6, including unit ellipticity. -/
theorem uniformFluctuationJ1_of_one_le (d : ℕ) (hd : 2 ≤ d) (Λ s : ℝ)
    (hΛ : 1 ≤ Λ) (hs : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
      euclideanNorm p < 1 → euclideanNorm q < 1 →
      Integrable (fun a => J1Heat a z r p q) P ∧
      AEOsBound P (fun a => |J1Heat a z r p q - ∫ a', J1Heat a' z r p q ∂P|) s
        (C * r ^ (-((d : ℝ) / 2))) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP z r hr p q _ _ => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    refine ⟨?_, aeOsBound_zero_of_forall (fun a => ?_) hs (by positivity)⟩
    · simp only [J1Heat_eq_homogenized_of_unit_ellipticity hd hP _ z hr0]
      exact integrable_const _
    · rw [integral_eq_apply_of_unit_ellipticity _ a, sub_self, abs_zero]
  · exact uniformFluctuationJ1_holds d hd Λ s hΛ hs hs2

/-- The expectation estimate of Theorem 4.6, including unit ellipticity. -/
theorem uniformExpectationJ1_of_one_le (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ S : HomogenizationData P, ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
      euclideanNorm p < 1 → euclideanNorm q < 1 →
      Integrable (fun a => J1Heat a z r p q) P ∧
      |(∫ a, J1Heat a z r p q ∂P) - homogenizedJ1 S.homogenized p q| ≤ C * r ^ (-(d : ℝ)) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP S z r hr p q _ _ => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    simp only [J1Heat_eq_homogenized_of_unit_ellipticity hd hP _ z hr0,
      S.homogenized_eq_one_of_unit_ellipticity, integral_const, probReal_univ,
      one_smul, sub_self, abs_zero]
    exact ⟨integrable_const _, by positivity⟩
  · exact uniformExpectationJ1_holds d hd Λ hΛ

/-- An arbitrary bounded heat-energy version has exactly zero additivity
error at unit ellipticity. -/
theorem AddEstimateAt.of_unit_ellipticity (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P)
    {J : CoefficientField d 1 → Vec d → ℝ → Vec d → Vec d → ℝ}
    (hJ : IsBoundedJointVersion P J) {s α : ℝ} (hs : 0 < s) : AddEstimateAt P J s α 1 := by
  have := hP.1
  obtain ⟨a₀, ha₀⟩ := hJ.2.2.exists
  have hJe (a : CoefficientField d 1) (z : Vec d) {r : ℝ} (hr : 0 < r) (p q : Vec d) :
      J a z r p q = homogenizedJ1 1 p q := by
    rw [a.eq_of_unit_ellipticity a₀, ha₀]
    exact J1Heat_eq_homogenized_of_unit_ellipticity hd hP a₀ z hr p q
  intro z r R hr hR p q _ _
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have ht : 0 < Real.sqrt (R^2-r^2) := Real.sqrt_pos.2 (by nlinarith)
  refine ⟨Eventually.of_forall fun a => ?_, ?_⟩
  · simp only [hJe a _ hr0]
    exact (integrable_heatKernel z ht).mul_const _
  · have he : (fun a => |J a z R p q - ∫ x, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) x *
        J a x r p q|) = fun _ => 0 := by
      funext a
      simp only [hJe a z hR0, hJe a _ hr0, integral_mul_const, integral_heatKernel z ht,
        one_mul, sub_self, abs_zero]
    rw [he]
    refine ⟨measurable_const, hs, by positivity, ?_⟩
    simp [Real.zero_rpow hs.ne']

/-- Proposition 4.10 with the original exponent ranges and including unit ellipticity. -/
theorem uniformImprovementOfAdditivity_of_one_le {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    UniformImprovementOfAdditivity d Λ := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    intro s hs hs2
    refine ⟨1, one_pos, fun α C hα hαd hC => ⟨1, one_pos, fun P hP J hJ _ => ?_⟩⟩
    exact ⟨AddEstimateAt.of_unit_ellipticity hd hP hJ hs,
      AddEstimateAt.of_unit_ellipticity hd hP hJ (by linarith)⟩
  · exact uniformImprovementOfAdditivity_holds hd hΛ

/-- The bootstrap form of Proposition 4.11 obtained from the corrected full range. -/
theorem uniformLocalizationEstimates_of_one_le {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    UniformLocalizationEstimates d Λ := by
  intro s α δ η C hs hs2 hα hαd hδ hη hC
  have hs0 : 0 < s := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hαs : α < (d : ℝ) / s := hαd.trans_lt (div_lt_div_of_pos_left hd0 hs0 hs2)
  exact uniformLocalizationEstimates_sLtTwo_of_one_le hd hΛ hs0 hs2 hα hαs hδ hη hC

/-- The expectation estimates (4.70) of Proposition 4.10 with non-strict ellipticity. -/
theorem uniformExpectationEstimates_of_one_le {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    UniformExpectationEstimates d Λ := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    intro s α C hs hs2 hα hαd hC
    refine ⟨1, one_pos, fun P hP S J hJ hF z r hr p q hp hq => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    simp only [J1Heat_eq_homogenized_of_unit_ellipticity hd hP _ z hr0,
      S.homogenized_eq_one_of_unit_ellipticity, integral_const, probReal_univ,
      one_smul, sub_self, abs_zero]
    positivity
  · exact uniformExpectationEstimates_holds hd hΛ

end QSH
