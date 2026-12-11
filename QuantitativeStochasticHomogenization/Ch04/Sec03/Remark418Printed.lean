import QuantitativeStochasticHomogenization.Ch04.Sec03.Proposition410PrintedUniform
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma323

/-!
# Remark 4.18, (4.70), by the printed route

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Remark 4.18 (AKM 9698-9706): Lemma 4.17 with quadratic response estimates
`J₁(Φ_{x,r}, p, q)` by the value of (4.8) at the corrected field of slope `ξ* = −p + ā⁻¹q`
(`trialGapEstimateAt_of_lemma_4_17`); taking the expectation and combining with Lemma 3.23 gives
`|E[J₁(Φ_{x,r}, p, q)] − (½ p·āp + ½ q·ā⁻¹q − p·q)| ≤ C r^{-2α}` (4.70).

Lemma 3.23 bounds the expectations of `∫ Φ_{x,r}(∇φ_e − e)`, `∫ Φ_{x,r}(a∇φ_e − āe)` and
`∫ Φ_{x,r}(½∇φ_e·a∇φ_e − ½e·āe)` by `C exp(−c r²)` for unit `e`. By homogeneity of the corrected
fields in the slope (`correctedField_smul`) and `exp(−c r²) ≤ K r^{-β}`
(`exists_exp_neg_mul_sq_le`), this is the estimate of the expected averages at every rate
(`expectedAveragesEstimateAt_of_lemma_3_23`); the expectation of the value of (4.8) at the
corrected field follows by the algebra of `trialObjectiveExpectationAt_of_expectedAverages`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `exp(−c r²) ≤ K r^{-β}` for `r ≥ 1` (fill), with `K = N!/c^N`, `N = ⌈β⌉`. -/
theorem exists_exp_neg_mul_sq_le {c β : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ r : ℝ, 1 ≤ r → Real.exp (-(c * r ^ 2)) ≤ K * r ^ (-β) := by
  set N := Nat.ceil β with hN
  refine ⟨(N.factorial : ℝ) / c ^ N, by positivity, fun r hr => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hx : 0 ≤ c * r ^ 2 := by positivity
  have hexp := Real.pow_div_factorial_le_exp (c * r ^ 2) hx N
  rw [mul_pow, ← pow_mul] at hexp
  have hrb : r ^ β ≤ r ^ (2 * N) := by
    rw [← Real.rpow_natCast]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le hr (by have := Nat.le_ceil β; linarith)
  have hpos : 0 < c ^ N * r ^ (2 * N) / (N.factorial : ℝ) := by positivity
  rw [Real.exp_neg, Real.rpow_neg hr0.le]
  calc (Real.exp (c * r ^ 2))⁻¹ ≤ (c ^ N * r ^ (2 * N) / (N.factorial : ℝ))⁻¹ :=
        inv_anti₀ hpos hexp
    _ = (N.factorial : ℝ) / c ^ N * (r ^ (2 * N))⁻¹ := by
        have : (0 : ℝ) < c ^ N := by positivity
        have : (0 : ℝ) < r ^ (2 * N) := by positivity
        field_simp
    _ ≤ (N.factorial : ℝ) / c ^ N * (r ^ β)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (Real.rpow_pos_of_pos hr0 _) hrb) (by positivity)

private theorem euclideanNorm_pos_of_ne_zero {ξ : Vec d} (h : ξ ≠ 0) : 0 < euclideanNorm ξ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have hi' : ξ i ≠ 0 := by simpa using hi
  unfold euclideanNorm
  refine Real.sqrt_pos.mpr ?_
  unfold euclideanSq dot
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi'⟩

/-- Bilinearity of `dot` under scalars. -/
theorem dot_smul_smul_r418 (t u : ℝ) (x y : Vec d) : dot (t • x) (u • y) = t * u * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

section Fields

variable {P : Measure (CoefficientField d Λ)}

/-- The corrected fields are linear in the slope. -/
theorem correctedField_smul (S : HomogenizationData P) (a : CoefficientField d Λ) (t : ℝ)
    (e x : Vec d) : correctedField S a (t • e) x = t • correctedField S a e x := by
  simp only [correctedField, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

end Fields

/-- Expectation of a heat kernel average minus a constant (vector case). -/
theorem integral_avg_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Φ : Vec d → ℝ} (hΦi : Integrable Φ) (hΦ1 : ∫ x, Φ x = 1)
    {F : Ω → Vec d → Vec d} {v : Vec d} (hF : ∀ᵐ a ∂P, Integrable fun x => Φ x • F a x)
    (hI : Integrable (fun a => ∫ x, Φ x • (F a x - v)) P) :
    Integrable (fun a => ∫ x, Φ x • F a x) P ∧
      (∫ a, (∫ x, Φ x • F a x) ∂P) - v = ∫ a, (∫ x, Φ x • (F a x - v)) ∂P := by
  have hc : Integrable fun x => Φ x • v := hΦi.smul_const v
  have heq : (fun a => ∫ x, Φ x • F a x) =ᵐ[P] fun a => (∫ x, Φ x • (F a x - v)) + v := by
    filter_upwards [hF] with a ha
    rw [show (fun x => Φ x • (F a x - v)) = fun x => Φ x • F a x - Φ x • v from
      funext fun x => smul_sub _ _ _, integral_sub ha hc, integral_smul_const, hΦ1, one_smul,
      sub_add_cancel]
  refine ⟨(hI.add (integrable_const v)).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_add hI (integrable_const v)]
  simp

/-- Expectation of a heat kernel average minus a constant (energy case, with the factor `½`). -/
theorem integral_avg_sub_const_half {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Φ : Vec d → ℝ} (hΦi : Integrable Φ) (hΦ1 : ∫ x, Φ x = 1)
    {f : Ω → Vec d → ℝ} {w : ℝ} (hF : ∀ᵐ a ∂P, Integrable fun x => Φ x * f a x)
    (hI : Integrable (fun a => ∫ x, Φ x * (1 / 2 * f a x - 1 / 2 * w)) P) :
    Integrable (fun a => ∫ x, Φ x * f a x) P ∧
      (∫ a, (∫ x, Φ x * f a x) ∂P) - w =
        2 * ∫ a, (∫ x, Φ x * (1 / 2 * f a x - 1 / 2 * w)) ∂P := by
  have heq : (fun a => ∫ x, Φ x * f a x) =ᵐ[P]
      fun a => 2 * (∫ x, Φ x * (1 / 2 * f a x - 1 / 2 * w)) + w := by
    filter_upwards [hF] with a ha
    rw [show (fun x => Φ x * (1 / 2 * f a x - 1 / 2 * w)) =
        fun x => 1 / 2 * (Φ x * f a x) - Φ x * (1 / 2 * w) from funext fun x => by ring,
      integral_sub (ha.const_mul _) (hΦi.mul_const _), integral_const_mul, integral_mul_const, hΦ1]
    ring
  refine ⟨((hI.const_mul 2).add (integrable_const w)).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_add (hI.const_mul 2) (integrable_const w),
    integral_const_mul]
  simp

/-- **The expected averages from Lemma 3.23** (Remark 4.18, AKM 9698-9703): the bounds
`C exp(−c r²)` of Lemma 3.23 at unit slopes, with `exp(−c r²) ≤ K r^{-β}` and homogeneity in the
slope, give `|E ∫ Φ_{z,r} ∇φ_ξ − ξ|, |E ∫ Φ_{z,r} a∇φ_ξ − āξ| ≤ 2CK |ξ| r^{-β}` and
`|E ∫ Φ_{z,r} ∇φ_ξ·a∇φ_ξ − ξ·āξ| ≤ 2CK |ξ|² r^{-β}`. -/
theorem expectedAveragesEstimateAt_of_lemma_3_23 {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] (S : HomogenizationData P) (hint : AveragesIntegrable P S)
    {c C K β : ℝ} (hC : 0 < C) (hK : 0 < K)
    (hexp : ∀ r : ℝ, 1 ≤ r → Real.exp (-(c * r ^ 2)) ≤ K * r ^ (-β))
    (h323 : ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
      (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • (correctedField S a e y - e)) ∧
        Integrable (fun y => heatKernel x r y •
          ((a.field y).mulVec (correctedField S a e y) - S.homogenized.mulVec e)) ∧
        Integrable (fun y => heatKernel x r y *
          (1 / 2 * dot (correctedField S a e y) ((a.field y).mulVec (correctedField S a e y)) -
            1 / 2 * dot e (S.homogenized.mulVec e)))) ∧
      Integrable (fun a => ∫ y, heatKernel x r y • (correctedField S a e y - e)) P ∧
      Integrable (fun a => ∫ y, heatKernel x r y •
        ((a.field y).mulVec (correctedField S a e y) - S.homogenized.mulVec e)) P ∧
      Integrable (fun a => ∫ y, heatKernel x r y *
        (1 / 2 * dot (correctedField S a e y) ((a.field y).mulVec (correctedField S a e y)) -
          1 / 2 * dot e (S.homogenized.mulVec e))) P ∧
      euclideanNorm (∫ a, (∫ y, heatKernel x r y • (correctedField S a e y - e)) ∂P) ≤
        C * Real.exp (-(c * r ^ 2)) ∧
      euclideanNorm (∫ a, (∫ y, heatKernel x r y •
        ((a.field y).mulVec (correctedField S a e y) - S.homogenized.mulVec e)) ∂P) ≤
        C * Real.exp (-(c * r ^ 2)) ∧
      |∫ a, (∫ y, heatKernel x r y *
        (1 / 2 * dot (correctedField S a e y) ((a.field y).mulVec (correctedField S a e y)) -
          1 / 2 * dot e (S.homogenized.mulVec e))) ∂P| ≤ C * Real.exp (-(c * r ^ 2))) :
    ExpectedAveragesEstimateAt P S β (2 * (C * K)) := by
  intro z r hr ξ
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hΦi := integrable_heatKernel z hr0
  have hΦ1 := integral_heatKernel z hr0
  have hB : C * Real.exp (-(c * r ^ 2)) ≤ C * K * r ^ (-β) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hexp r hr) hC.le
  have hB0 : 0 ≤ C * K * r ^ (-β) :=
    mul_nonneg (mul_pos hC hK).le (Real.rpow_nonneg hr0.le _)
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : ∀ a x, correctedField S a 0 x = 0 := fun a x => by simp [correctedField]
    simp [h0, dot, euclideanNorm, euclideanSq]
  obtain ⟨t, e, ht, he, rfl⟩ : ∃ (t : ℝ) (e : Vec d), 0 < t ∧ euclideanNorm e = 1 ∧ ξ = t • e := by
    have ht := euclideanNorm_pos_of_ne_zero hξ
    exact ⟨euclideanNorm ξ, (euclideanNorm ξ)⁻¹ • ξ, ht,
      by rw [euclideanNorm_smul, abs_inv, abs_of_pos ht, inv_mul_cancel₀ ht.ne'],
      by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
  obtain ⟨-, hI1, hI2, hI3, hb1, hb2, hb3⟩ := h323 z r hr e he
  have hz := hint z
  obtain ⟨i1, e1⟩ := integral_avg_sub_const (P := P) hΦi hΦ1
    (F := fun a y => correctedField S a e y) (v := e)
    (by filter_upwards [hz] with a ha; exact (ha r hr e).1) hI1
  obtain ⟨i2, e2⟩ := integral_avg_sub_const (P := P) hΦi hΦ1
    (F := fun a y => (a.field y).mulVec (correctedField S a e y)) (v := S.homogenized.mulVec e)
    (by filter_upwards [hz] with a ha; exact (ha r hr e).2.1) hI2
  obtain ⟨i3, e3⟩ := integral_avg_sub_const_half (P := P) hΦi hΦ1
    (f := fun a y => dot (correctedField S a e y) ((a.field y).mulVec (correctedField S a e y)))
    (w := dot e (S.homogenized.mulVec e))
    (by filter_upwards [hz] with a ha; exact (ha r hr e).2.2) hI3
  -- homogeneity in the slope
  have hs1 : ∀ a : CoefficientField d Λ, ∫ y, heatKernel z r y • correctedField S a (t • e) y =
      t • ∫ y, heatKernel z r y • correctedField S a e y := fun a => by
    rw [show (fun y => heatKernel z r y • correctedField S a (t • e) y) =
      fun y => t • (heatKernel z r y • correctedField S a e y) from
        funext fun y => by rw [correctedField_smul, smul_comm], integral_smul]
  have hs2 : ∀ a : CoefficientField d Λ,
      ∫ y, heatKernel z r y • (a.field y).mulVec (correctedField S a (t • e) y) =
        t • ∫ y, heatKernel z r y • (a.field y).mulVec (correctedField S a e y) := fun a => by
    rw [show (fun y => heatKernel z r y • (a.field y).mulVec (correctedField S a (t • e) y)) =
      fun y => t • (heatKernel z r y • (a.field y).mulVec (correctedField S a e y)) from
        funext fun y => by rw [correctedField_smul, Matrix.mulVec_smul, smul_comm], integral_smul]
  have hs3 : ∀ a : CoefficientField d Λ,
      ∫ y, heatKernel z r y * dot (correctedField S a (t • e) y)
        ((a.field y).mulVec (correctedField S a (t • e) y)) =
      t ^ 2 * ∫ y, heatKernel z r y * dot (correctedField S a e y)
        ((a.field y).mulVec (correctedField S a e y)) := fun a => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [correctedField_smul, Matrix.mulVec_smul, dot_smul_smul_r418]
    ring
  have hā : S.homogenized.mulVec (t • e) = t • S.homogenized.mulVec e := Matrix.mulVec_smul _ _ _
  have hdot : dot (t • e) (S.homogenized.mulVec (t • e)) =
      t ^ 2 * dot e (S.homogenized.mulVec e) := by
    rw [hā, dot_smul_smul_r418]
    ring
  have hsq : euclideanSq (t • e) = t ^ 2 := by
    have h0 : 0 ≤ euclideanSq e := by
      unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (e i)
    have h1 : euclideanSq e = 1 := by
      rw [← Real.sq_sqrt h0]; unfold euclideanNorm at he; rw [he]; norm_num
    unfold euclideanSq at h1 ⊢
    rw [dot_smul_smul_r418, h1]; ring
  have hnorm : euclideanNorm (t • e) = t := by rw [euclideanNorm_smul, he, abs_of_pos ht, mul_one]
  have htB : 0 ≤ t * (C * K * r ^ (-β)) := mul_nonneg ht.le hB0
  have ht2B : 0 ≤ t ^ 2 * (C * K * r ^ (-β)) := mul_nonneg (sq_nonneg t) hB0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hs1]; exact i1.smul t
  · simp only [hs2]; exact i2.smul t
  · simp only [hs3]; exact i3.const_mul _
  · simp only [hs1, hnorm]
    rw [integral_smul, ← smul_sub, euclideanNorm_smul, abs_of_pos ht, e1]
    have := mul_le_mul_of_nonneg_left (hb1.trans hB) ht.le
    linarith
  · simp only [hs2, hnorm, hā]
    rw [integral_smul, ← smul_sub, euclideanNorm_smul, abs_of_pos ht, e2]
    have := mul_le_mul_of_nonneg_left (hb2.trans hB) ht.le
    linarith
  · simp only [hs3, hdot, hsq]
    rw [integral_const_mul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg t), e3, abs_mul,
      abs_two]
    have := mul_le_mul_of_nonneg_left (hb3.trans hB) (sq_nonneg t)
    linarith

/-- **(4.70) with constants chosen before the law, by the printed route** (Remark 4.18,
AKM 9698-9706): under `Fluc(s, α)`, for every homogenization data,
`|E[J₁(Φ_{z,r}, p, q)] − (½ p·āp + ½ q·ā⁻¹q − p·q)| ≤ D r^{-2α}`. Lemma 4.17 and quadratic
response give the trial gap `O_{s/2}(C r^{-2α})` (`trialGapEstimateAt_of_lemma_4_17`); its
expectation, and Lemma 3.23 for the expectation of the trial
(`expectedAveragesEstimateAt_of_lemma_3_23`), give (4.70). -/
theorem uniformExpectationEstimates_printed (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    UniformExpectationEstimates d Λ := by
  intro s α CF hs0 hs2 hα0 hα hCF
  obtain ⟨c, C, hc, hC, h323⟩ := lemma_3_23 hd hΛ
  obtain ⟨K, hK, hexp⟩ := exists_exp_neg_mul_sq_le (β := 2 * α) hc
  obtain ⟨Cg, hCg, hTG⟩ := trialGapEstimateAt_of_lemma_4_17 hd hΛ hs0 hs2 hα0 hα hCF
  have hCK : 0 < C * K := mul_pos hC hK
  refine ⟨(1 + 2 * ((Nat.ceil (s / 2)⁻¹).factorial : ℝ)) * Cg + 5 * (2 * (2 * (C * K))),
    add_pos (mul_pos (by positivity) hCg) (by linarith),
    fun P hP S' J hJ hF z r hr p q hp hq => ?_⟩
  have := hP.1
  obtain ⟨S, hS⟩ := h323 P hP
  have hspan := ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville hd hΛ hP S
  have hA := S.homogenizedMatrixBounds (by linarith : (0 : ℝ) ≤ Λ)
  have hint := averagesIntegrable_of_lawHypotheses hd hΛ hP S
  have hE := expectedAveragesEstimateAt_of_lemma_3_23 S hint hC hK hexp hS
  have hobj := trialObjectiveExpectationAt_of_expectedAverages S hint (by linarith) hE
  have hexpT := trialExpectationEstimateAt_of_objective S hA (by linarith) hobj
  rw [S'.homogenized_eq S]
  exact abs_integral_J1Heat_sub_le_of_trialGap S hspan hJ.2.2 (hTG P hP S hspan J hJ hF) hexpT
    z r hr p q hp hq

end QSH
