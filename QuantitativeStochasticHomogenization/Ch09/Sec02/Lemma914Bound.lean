import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914Derivative
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSquareFunction
import QuantitativeStochasticHomogenization.Ch04.Opening.Theorem41

/-!
# Lemma 9.14, the estimate (9.65) on `m` for `d > 2`

AKM.txt 23166–23256. For `t ≥ 1`, `m(t, y) = m(1, y) + ∫₁ᵗ ∂ₜm(s, y) ds`; the first term is
deterministic by (9.63), and by (9.64) and Lemma A.4 the integral is
`O_σ(C ∫₁^∞ s^{-1/2-d/4} ds) = O_σ(C)` for `d > 2`.

| book step | Lean | status |
|---|---|---|
| `m(t) − m(1) = ∫₁ᵗ ∂ₜm` | `greenMoment_coord_sub_eq` | proved from Proposition E.1 |
| `∫₁ᵗ O_σ(s^{-1/2-d/4}) ds` (Lemma A.4) | `osBound_integral_lemmaA4` | proved (library) |
| (9.65), `d > 2` | `estimate_9_65_three_le` | printed step proved; inputs open (E.1, Theorem 9.1) |
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma914

open SemigroupRegularity GreenGradientVersion

variable {d : ℕ} {Λ : ℝ}

theorem measurable_greenFirstMoment {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    (hG : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d =>
      G p.1 p.2.1 p.2.2.1 p.2.2.2)) (t : ℝ) (y : Vec d) :
    Measurable (fun a => greenFirstMoment (G a) t y) := by
  have hm : Measurable (fun q : CoefficientField d Λ × Vec d => G q.1 t q.2 y • (q.2 - y)) :=
    (hG.comp (measurable_fst.prodMk (measurable_const.prodMk
      (measurable_snd.prodMk measurable_const)))).smul (measurable_snd.sub measurable_const)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable

/-- **(9.67), integrated**: `m_k(t₂) − m_k(t₁) = ∫_{t₁}^{t₂} Λ u_k(s, y) ds`. -/
theorem greenMoment_coord_sub_eq (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hF : IsGreenFamily G DxG DyG) (a : CoefficientField d Λ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (h12 : t₁ < t₂) (y : Vec d) (k : Fin d) :
    greenFirstMoment (G a) t₂ y k - greenFirstMoment (G a) t₁ y k =
      ∫ s in Ioc t₁ t₂, Λ * momentSolution G k a s y := by
  obtain ⟨C, α, hα, hb⟩ := exists_bounds_gradYVersion hE1 hΛ
  obtain ⟨hC, hGa, hB⟩ := hb a (G a) (DxG a) (DyG a) (hF.green a) (hF.sliceGradY a)
  have hG' := isParabolicGreenFunction_gradYVersion (hF.green a) (hF.sliceGradY a)
  have hY' : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x)
      (gradYVersion (G a) t x) := fun t ht x =>
    GreenGradientVersion.hasWeakGradient_congr_ae (hF.sliceGradY a t ht x)
      (gradYVersion_ae_eq (hF.sliceGradY a) ht x).symm
  have hm := measurable_gradYVersion (hF.green a).continuousOn
  rw [greenFirstMoment_apply hG' hGa hC hα (ht₁.trans h12) y k,
    greenFirstMoment_apply hG' hGa hC hα ht₁ y k,
    moment_sub_eq_integral hG' hY' hm hGa hB hC hα (by linarith) ht₁ h12 y k]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [kernelSolution_colFieldMeas_eq]
  rfl

private theorem abs_apply_le_euclideanNorm914 (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  have h : v i ^ 2 ≤ euclideanSq v := by
    unfold euclideanSq dot
    rw [sq]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  calc |v i| = Real.sqrt (v i ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (euclideanSq v) := Real.sqrt_le_sqrt h

/-- `∫₁ᵗ s^e ds ≤ (−(e+1))⁻¹` for `e < −1`. -/
theorem integral_Ioc_rpow_le {e t : ℝ} (he : e + 1 < 0) (ht : 1 < t) :
    ∫ s in Ioc 1 t, s ^ e ≤ (-(e + 1))⁻¹ := by
  rw [← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inr ⟨by linarith, fun h => by
      rw [uIcc_of_le ht.le] at h; linarith [h.1]⟩), Real.one_rpow]
  rw [div_le_iff_of_neg he]
  have h1 : (-(e + 1))⁻¹ * (e + 1) = -1 := by
    have hne : e + 1 ≠ 0 := he.ne
    field_simp
  rw [h1]
  linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ t) (e + 1)]

/-- The integrand `Λ |u_k(max(s, 1), y)|` of `∫₁ᵗ |∂ₜm|`. -/
def momentIntegrand (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ) (k : Fin d) (y : Vec d)
    (s : ℝ) (a : CoefficientField d Λ) : ℝ :=
  Λ * |momentSolution G k a (max s 1) y|

theorem measurable_momentIntegrand (hΛ : 0 < Λ) {P : Measure (CoefficientField d Λ)}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsGreenFunctionData P G DxG DyG) (k : Fin d) (y : Vec d) :
    Measurable (Function.uncurry (momentIntegrand G k y)) := by
  have h1 := (measurable_momentSolution hΛ hD k).comp
    ((measurable_snd (α := ℝ) (β := CoefficientField d Λ)).prodMk
      ((measurable_fst.max (measurable_const (a := (1 : ℝ)))).prodMk (measurable_const (a := y))))
  have h2 := (continuous_abs.measurable.comp h1).const_mul Λ
  exact h2

/-- **(9.65) for `d > 2` from Proposition E.1 and Theorem 9.1**: for `t ≥ 1`,
`|m(t, y)| ≤ O_σ(C)`. Printed step proved; inputs (Proposition E.1, Theorem 9.1) open. -/
theorem estimate_9_65_three_le (hE1 : propositionE1_statement d Λ)
    (h91 : theorem_9_1_statement) (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 2) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG → ∀ t : ℝ, 1 ≤ t → ∀ y : Vec d,
        AEOsBound P (fun a => euclideanNorm (greenFirstMoment (G a) t y)) σ
          (C * dimLog d (1 + t)) := by
  obtain ⟨C0, hC0⟩ := estimate_9_63_of hE1 hΛ
  obtain ⟨C1, hC1⟩ := aeOsBound_momentSolution (d := d) (Λ := Λ) h91 (by omega) hΛ hσ
  set e : ℝ := -(1 / 2 : ℝ) - (d : ℝ) / 4 with he_def
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have he : e + 1 < 0 := by rw [he_def]; linarith
  set K : ℝ := Λ * |C1| * (-(e + 1))⁻¹ with hK
  set c0 : ℝ := |C0| * d + 1 with hc0
  set A : ℝ := c0 / Real.log 2 ^ σ⁻¹ with hA
  set L : ℝ := lemmaA4Const σ * K + 1 with hL
  set B : ℝ := (2 * (2 : ℝ) ^ σ⁻¹) ^ d * L with hB
  refine ⟨2 * (2 : ℝ) ^ σ⁻¹ * (A + B), fun P G DxG DyG hD t ht y => ?_⟩
  have : IsProbabilityMeasure P := hD.law.1
  have hΛ0 : 0 < Λ := by linarith
  have hlog : dimLog d (1 + t) = 1 := by simp [dimLog, show 2 < d by omega]
  rw [hlog, mul_one]
  have hσ0 : 0 < σ := hσ.1
  have h2 : 1 ≤ (2 : ℝ) ^ σ⁻¹ := Real.one_le_rpow (by norm_num) (inv_nonneg.2 hσ0.le)
  have hc0pos : 0 < c0 := by rw [hc0]; positivity
  have hApos : 0 < A := div_pos hc0pos (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) (inv_nonneg.2 (by linarith))
  have hL0 : 0 < L := by
    rw [hL]; have := one_le_lemmaA4Const hσ0; positivity
  have hB0 : 0 < B := by rw [hB]; positivity
  have hmm : Measurable (fun a => euclideanNorm (greenFirstMoment (G a) t y)) :=
    continuous_euclideanNorm_vec.measurable.comp
      (measurable_greenFirstMoment hD.family.measurable_green t y)
  -- the deterministic part: `|m(1, y)| ≤ c0`
  have hm1 : ∀ a, euclideanNorm (greenFirstMoment (G a) 1 y) ≤ |C0| := fun a => by
    have h := (hC0 G DxG DyG hD.family a 1 one_pos y).2
    rw [Real.one_rpow, mul_one] at h
    have : 0 ≤ 1 * euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) 1) := by
      rw [one_mul]; exact Real.sqrt_nonneg _
    linarith [le_abs_self C0]
  have hconst : AEOsBound P (fun _ => c0) σ A :=
    (osBound_of_le_const measurable_const hσ0 hc0pos
      (Eventually.of_forall fun _ => le_rfl)).aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)
  rcases ht.eq_or_lt with rfl | ht1
  · -- `t = 1`
    refine (hconst.of_le_ae hmm.aemeasurable (Eventually.of_forall fun a => ?_)).mono_scale ?_
    · have h3 : |C0| ≤ |C0| * d := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      linarith [hm1 a]
    · have h4 := mul_le_mul_of_nonneg_right h2 (add_pos hApos hB0).le
      linarith
  -- `t > 1`
  set θ : ℝ → ℝ := fun s => Λ * (C1 * max s 1 ^ e) with hθ
  have hC1pos : 0 < C1 := by
    have h := (hC1 P G DxG DyG hD 1 le_rfl y ⟨0, by omega⟩).2.2.1
    rwa [Real.one_rpow, mul_one] at h
  have hθc : Continuous θ :=
    continuous_const.mul (continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      fun s => Or.inl (lt_of_lt_of_le one_pos (le_max_right s 1)).ne'))
  have hθint : ∫ s in Ioc 1 t, θ s ≤ K := by
    have e1 : ∫ s in Ioc 1 t, θ s = Λ * C1 * ∫ s in Ioc 1 t, s ^ e := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp only [hθ, max_eq_left hs.1.le]
      ring
    rw [e1, hK, abs_of_pos hC1pos]
    exact mul_le_mul_of_nonneg_left (integral_Ioc_rpow_le he ht1) (by positivity)
  have hθpos : 0 < ∫ s in Ioc 1 t, θ s := by
    rw [← intervalIntegral.integral_of_le ht1.le]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hθc.intervalIntegrable 1 t)
      (fun s _ => ?_) ht1
    have := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right s 1)) e
    simp only [hθ]
    positivity
  have hXm : ∀ k, Measurable (Function.uncurry (momentIntegrand G k y)) := fun k =>
    measurable_momentIntegrand hΛ0 hD k y
  have hXos : ∀ k s, OsBound P (momentIntegrand G k y s) σ (θ s) := fun k s => by
    have h := (hC1 P G DxG DyG hD (max s 1) (le_max_right s 1) y k).const_mul hΛ0
    have hm := (continuous_abs.measurable.comp
      (measurable_momentSolution_apply hΛ0 hD k (max s 1) y)).const_mul Λ
    exact h.osBound_of_measurable hm
  have hI : ∀ k, AEOsBound P (fun a => ∫ s in Ioc 1 t, momentIntegrand G k y s a) σ L := fun k => by
    have h := (osBound_integral_lemmaA4 (P := P) (μ := volume.restrict (Ioc 1 t)) (hXm k)
      (fun s a => mul_nonneg hΛ0.le (abs_nonneg _)) hθc.measurable
      (hθc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hθpos (hXos k)).2
    refine (h.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)).mono_scale ?_
    have h1 := one_le_lemmaA4Const hσ0
    have h2 := mul_le_mul_of_nonneg_left hθint (by linarith : (0 : ℝ) ≤ lemmaA4Const σ)
    rw [hL]
    linarith
  have hsum := aeOsBound_finset_sum_of_pos Finset.univ hσ0 hL0 fun k _ => hI k
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have htot := hconst.add_le_sum hsum
  refine htot.of_le_ae hmm.aemeasurable (Eventually.of_forall fun a => ?_)
  show euclideanNorm (greenFirstMoment (G a) t y) ≤
    c0 + ∑ k ∈ Finset.univ, ∫ s in Ioc 1 t, momentIntegrand G k y s a
  have hk : ∀ k, |greenFirstMoment (G a) t y k| ≤
      |C0| + ∫ s in Ioc 1 t, momentIntegrand G k y s a := fun k => by
    have e1 := greenMoment_coord_sub_eq hE1 hΛ hD.family a one_pos ht1 y k
    have e2 : ∫ s in Ioc 1 t, momentIntegrand G k y s a = ∫ s in Ioc 1 t,
        ‖Λ * momentSolution G k a s y‖ :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs => by
        simp only [momentIntegrand, max_eq_left hs.1.le, Real.norm_eq_abs, abs_mul, abs_of_pos hΛ0]
    have h3 := norm_integral_le_integral_norm (μ := volume.restrict (Ioc 1 t))
      (fun s => Λ * momentSolution G k a s y)
    beta_reduce at h3
    rw [← e1, ← e2, Real.norm_eq_abs] at h3
    have h4 : |greenFirstMoment (G a) 1 y k| ≤ |C0| :=
      (abs_apply_le_euclideanNorm914 _ k).trans (hm1 a)
    have h5 := abs_le.1 h3
    have h6 := abs_le.1 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  calc euclideanNorm (greenFirstMoment (G a) t y)
      ≤ ∑ k, |greenFirstMoment (G a) t y k| := PDE.vecEuclideanNorm_le_sum_abs _
    _ ≤ ∑ k : Fin d, (|C0| + ∫ s in Ioc 1 t, momentIntegrand G k y s a) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = |C0| * d + ∑ k, ∫ s in Ioc 1 t, momentIntegrand G k y s a := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
    _ ≤ c0 + ∑ k ∈ Finset.univ, ∫ s in Ioc 1 t, momentIntegrand G k y s a := by rw [hc0]; linarith

/-- **Lemma 9.14 for `d > 2`, from Proposition E.1 and Theorem 9.1**: the body of
`lemma_9_14_statement` at a dimension `d ≥ 3`, with `dimLog d = 1`. Printed steps proved; inputs
(Proposition E.1, Theorem 9.1) open. -/
theorem lemma_9_14_three_le_of (hE1 : propositionE1_statement d Λ)
    (h91 : theorem_9_1_statement) (hd : 3 ≤ d) (hΛ : 1 ≤ Λ) :
    (∃ C : ℝ, ∀ (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFamily G DxG DyG → ∀ a, ∀ t : ℝ, 0 < t → ∀ y : Vec d,
        DifferentiableAt ℝ (fun τ => greenFirstMoment (G a) τ y) t ∧
        euclideanNorm (greenFirstMoment (G a) t y) +
            t * euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t) ≤
          C * t ^ (1 / 2 : ℝ)) ∧
    ∀ σ ∈ Ioo (0 : ℝ) 2, ∃ C : ℝ,
      ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
        IsGreenFunctionData P G DxG DyG → ∀ t : ℝ, 1 ≤ t → ∀ y : Vec d,
          AEOsBound P (fun a => euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t)) σ
              (C * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) ∧
            AEOsBound P (fun a => euclideanNorm (greenFirstMoment (G a) t y)) σ
              (C * dimLog d (1 + t)) := by
  refine ⟨estimate_9_63_of hE1 hΛ, fun σ hσ => ?_⟩
  obtain ⟨C4, h4⟩ := estimate_9_64_of hE1 h91 (by omega) hΛ hσ
  obtain ⟨C5, h5⟩ := estimate_9_65_three_le hE1 h91 hd hΛ hσ
  refine ⟨max C4 C5, fun P G DxG DyG hD t ht y => ⟨?_, ?_⟩⟩
  · exact (h4 P G DxG DyG hD t ht y).mono_scale (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith) _))
  · have hlog : dimLog d (1 + t) = 1 := by simp [dimLog, show 2 < d by omega]
    have h := h5 P G DxG DyG hD t ht y
    rw [hlog] at h ⊢
    exact h.mono_scale (by rw [mul_one, mul_one]; exact le_max_right _ _)

end Lemma914

end QSH
