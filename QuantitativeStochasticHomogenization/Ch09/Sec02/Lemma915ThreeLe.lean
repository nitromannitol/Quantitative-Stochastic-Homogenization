import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma915Local
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma917Of
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationLogSteps
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability

/-!
# Lemma 9.15 in dimensions `d ≥ 3` (and `Λ = 1`), and the conclusion from (9.70)

Armstrong–Kuusi–Mourrat, Lemma 9.15 (AKM.txt 23271-23312): printed step proved; inputs open
((9.70) via Lemma 9.14). The case `d = 2` (with `Λ > 1`) is in `Lemma915Two.lean`.

## Route table (AKM.txt 23291-23312)

* "`K − Q = ∑_k (φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y)) ∂_{x_k}Q`": `twoScaleFirstMoment_sub`.
* "In dimensions `d > 2`, Theorem 4.1 and Remark 3.19 imply ... `⩽ O_{2+δ}(C)`": the bound
  `O_s(C(1 + |x − y|/√t))` for `s < 2` of `|φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y)|`
  (`corrector_bound_three_le`). Filled gap (the book does not write the step): the split
  `φ(x) − (φ ∗ Φ_{y,ρ})` = `[φ(x) − (φ ∗ Φ_{x,1})]` (Remark 3.19, `local_term`)
  `+ [(φ ∗ Φ_{x,1}) − (φ ∗ Φ_{y,ρ})]` (Theorem 4.1, `scale_centre_three_le`), `ρ = √t`; the
  second bracket through the large-scale limit `(φ)_∞` of Theorem 4.1 in `d ≥ 3`
  (`theorem_4_1_largeScaleLimit`, the limit at dyadic radii `2^m ≤ ρ < 2^{m+1}`), two steps
  `2^m → ρ₁ → ρ` with `ρ₁² ≤ 2·4^m`, `ρ² ≤ 2ρ₁²` (`aeOsBound_abs_heatAverage_step`, with (4.2)
  `theorem_4_1_gradient`), and the change of centre by (4.133) and (4.2) (`osBound_segmentGrad`).
  The Theorem 4.1 results are for slopes in `B₁`: they are applied to `φ_{e_k}/2`
  (`halfCorrector`), whose gradient agrees almost surely with that of the correctors of
  homogenization data (`Corrector.ae_grad_eq`).
  The printed exponent `2 + δ` is not needed: the statement asks for `σ < 2`.
* "Combining this with the bound (9.70) for `∂_{x_k}Q` yields the result": `assemble`, with
  (9.70) at `α' = (α + Λ⁻¹)/2`; Filled gap: the factor `1 + |x − y|/√t` of the change of centre
  is absorbed by `exp(−(α' − α)|x − y|²/(4t))` (`one_add_mul_exp_le`); the measurability of
  `|K − Q|` in `a` (`Lemma917.measurable_green_Q_K`).
* `Λ = 1` (Filled gap): the corrector gradients vanish
  (`Corrector.ae_grad_eq_zero_of_unit_ellipticity`), the potentials are constant (continuous
  version), so `K = Q` almost surely (`corrector_bound_one`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

namespace Lemma915

variable {d : ℕ}

/-! ## The corrector of slope `e/2` -/

section Half

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {e : Vec d}

/-- `φ_e/2`, a corrector of slope `e/2`. -/
def halfCorrector (φ : Corrector P e) : Corrector P ((1 / 2 : ℝ) • e) :=
  (Corrector.linearCombination (ι := Unit) (fun _ => φ) (fun _ => (1 / 2 : ℝ))).ofEq (by simp)

theorem halfCorrector_potential (φ : Corrector P e) (a : CoefficientField d Λ) (x : Vec d) :
    (halfCorrector φ).potential a x = 1 / 2 * φ.potential a x := by
  simp [halfCorrector, Corrector.ofEq, Corrector.linearCombination]

/-- `∫ Φ_{x,r}(φ_e/2) = ½ ∫ Φ_{x,r} φ_e`. -/
theorem integral_halfCorrector (φ : Corrector P e) (a : CoefficientField d Λ) (x : Vec d)
    (r : ℝ) :
    ∫ z, heatKernel x r z * (halfCorrector φ).potential a z =
      1 / 2 * ∫ z, heatKernel x r z * φ.potential a z := by
  simp_rw [halfCorrector_potential, ← integral_const_mul]
  congr 1
  funext z
  ring

end Half

/-! ## (4.2) for every corrector -/

/-- **(4.2) for every corrector of a slope in `B₁`** (`theorem_4_1_gradient`, which is stated for
the correctors of homogenization data, with `Corrector.ae_grad_eq`), in the form
`|∇φ_e ∗ Φ_{p,ρ}| ≤ O_s(C ρ⁻¹)` (`ρ^{-d/2} ≤ ρ⁻¹` for `ρ ≥ 1`). -/
theorem grad_bound (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ (ψ : Corrector P e) (p : Vec d) (ρ : ℝ), 1 ≤ ρ →
        AEOsBound P (fun a => euclideanNorm (∫ z, heatKernel p ρ z • ψ.grad a z)) s
          (C * ρ⁻¹) := by
  obtain ⟨C, hC, h⟩ := theorem_4_1_gradient hd hΛ hs0 hs2
  refine ⟨C, hC, fun P hP e he ψ p ρ hρ => ?_⟩
  obtain ⟨S⟩ := homogenizationDataExists d hd Λ hΛ P hP
  have hb := (h P hP S e he p ρ hρ).2
  have hg := Corrector.ae_grad_eq hd hΛ.le hP ψ (S.corrector e)
  have heq : (fun a => euclideanNorm (∫ z, heatKernel p ρ z • ψ.grad a z)) =ᵐ[P]
      fun a => euclideanNorm (∫ z, heatKernel p ρ z • (S.corrector e).grad a z) := by
    filter_upwards [hg] with a ha
    exact congrArg euclideanNorm (integral_congr_ae (ha.mono fun z hz => by simp only [hz]))
  obtain ⟨Y, hY, hYos⟩ := hb.exists_osBound
  have h' := hYos.aeOsBound_of_ae_eq (heq.trans hY)
  refine h'.mono_scale (mul_le_mul_of_nonneg_left ?_ hC.le)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  calc ρ ^ (-(d : ℝ) / 2) ≤ ρ ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hρ (by rw [neg_div, neg_le_neg_iff]; linarith)
    _ = ρ⁻¹ := Real.rpow_neg_one ρ

/-! ## The scale and centre terms in `d ≥ 3` -/

theorem abs_sub_le_five (A L B D E F : ℝ) :
    |A - F| ≤ |L - A| + |L - B| + |D - B| + |E - D| + |F - E| := by
  have h1 := abs_sub_le A L F
  have h2 := abs_sub_le L B F
  have h3 := abs_sub_le B D F
  have h4 := abs_sub_le D E F
  rw [abs_sub_comm A L] at h1
  rw [abs_sub_comm B D] at h3
  rw [abs_sub_comm D E] at h4
  rw [abs_sub_comm E F] at h4
  linarith

/-- **Theorem 4.1 in `d ≥ 3` for the change of scale and of centre**: for `s ∈ [1, 2)` there is
`C` such that for every corrector `ψ` of a slope in `B₁`, `x, y` and `ρ ≥ 1`,
`|(ψ ∗ Φ_{x,1})(x) − (ψ ∗ Φ_{y,ρ})(y)| ≤ O_s(C(1 + |x − y|/ρ))`. Filled gap (see the module
docstring): through `(ψ)_∞` at the dyadic radius `2^m ≤ ρ < 2^{m+1}`, two steps to `ρ`, and
(4.133) for the centres. -/
theorem scale_centre_three_le (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ (ψ : Corrector P e) (x y : Vec d) (ρ : ℝ), 1 ≤ ρ →
        AEOsBound P (fun a => |(∫ z, heatKernel x 1 z * ψ.potential a z) -
            ∫ z, heatKernel y ρ z * ψ.potential a z|) s
          (C * (1 + euclideanNorm (x - y) / ρ)) := by
  obtain ⟨ε, hε, hε2, hL⟩ := theorem_4_1_largeScaleLimit hd hΛ
  have hss : s < (2 + ε) ^ 2 / (2 * (2 + ε - 1)) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg ε, mul_pos hε (by linarith : (0 : ℝ) < 2 - s)]
  obtain ⟨CL, hCL, hL'⟩ := hL s (by linarith) hss
  obtain ⟨Cg, hCg, hg⟩ := grad_bound (by omega : 2 ≤ d) hΛ (by linarith) hs2
  set K : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 2 * Cg with hK
  have hK0 : 0 < K := by positivity
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ : 1 - (d : ℝ) / (2 + ε) < 0 := by
    rw [sub_neg, one_lt_div (by linarith)]
    linarith
  refine ⟨2 * CL + 2 * K + Cg, by positivity, fun P hP e he ψ x y ρ hρ => ?_⟩
  have := hP.1
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near hρ one_lt_two
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
  have h2m0 : (0 : ℝ) < 2 ^ m := by positivity
  set ρ₁ : ℝ := min ρ (Real.sqrt 2 * 2 ^ m) with hρ₁
  have hs2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq1 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hm₁ : 2 ^ m ≤ ρ₁ := le_min hm1 (le_mul_of_one_le_left h2m0.le hsq1)
  have hρ₁ρ : ρ₁ ≤ ρ := min_le_left _ _
  have hρ₁sq : ρ₁ ^ 2 ≤ 2 * (2 ^ m) ^ 2 := by
    have h := min_le_right ρ (Real.sqrt 2 * 2 ^ m)
    have h0 : 0 ≤ ρ₁ := by linarith
    calc ρ₁ ^ 2 ≤ (Real.sqrt 2 * 2 ^ m) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = 2 * (2 ^ m) ^ 2 := by rw [mul_pow, hs2']
  have hρsq : ρ ^ 2 ≤ 2 * ρ₁ ^ 2 := by
    rcases le_total ρ (Real.sqrt 2 * 2 ^ m) with h | h
    · rw [hρ₁, min_eq_left h]; nlinarith
    · rw [hρ₁, min_eq_right h, mul_pow, hs2']
      have hm2' : ρ ≤ 2 * 2 ^ m := by rw [pow_succ] at hm2; linarith
      have : ρ ^ 2 ≤ (2 * 2 ^ m : ℝ) ^ 2 := pow_le_pow_left₀ hρ0.le hm2' 2
      nlinarith
  have hρ₁1 : 1 ≤ ρ₁ := h2m.trans hm₁
  -- the five terms
  have T1 := (hL' P hP e he ψ x).2 0
  have T2 := (hL' P hP e he ψ x).2 m
  simp only [pow_zero, Real.one_rpow, mul_one] at T1
  have hpow : ((2 : ℝ) ^ m) ^ (1 - (d : ℝ) / (2 + ε)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h2m hκ.le
  have T2' := T2.mono_scale (mul_le_of_le_one_right hCL.le hpow)
  have T3 := aeOsBound_abs_heatAverage_step hΛ.le ψ hs1 h2m0 hm₁ hρ₁sq
    (fun p => hg P hP e he ψ p (2 ^ m) h2m) x
  have T4 := aeOsBound_abs_heatAverage_step hΛ.le ψ hs1 (by linarith) hρ₁ρ hρsq
    (fun p => hg P hP e he ψ p ρ₁ hρ₁1) x
  set u := euclideanNorm (x - y) with hu
  have hu0 : 0 ≤ u := euclideanNorm_nonneg_915 _
  have hRu : 0 < ρ + u := by linarith
  have T5 : OsBound P (fun a => (ρ + u) * ψ.segmentGrad ρ x y a) s (Cg * (1 + u / ρ)) := by
    have h := (ψ.osBound_segmentGrad hs1 (fun p => (hg P hP e he ψ p ρ hρ).osBound_of_measurable
      (measurable_euclideanNorm_integral_heatKernel_grad ψ p ρ)) x y).const_mul hRu
    rwa [show (ρ + u) * (Cg * ρ⁻¹) = Cg * (1 + u / ρ) by field_simp] at h
  have hsum := (((T1.add T2' hs1).add T3 hs1).add T4 hs1).add
    (T5.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)) hs1
  have hD := continuous_abs.measurable.comp_aemeasurable
    (ψ.aemeasurable_heatAverage_sub hΛ.le x y one_pos hρ0)
  refine (hsum.of_le_ae hD ?_).mono_scale ?_
  · filter_upwards [ψ.ae_abs_heatAverage_sub_le hΛ.le] with a ha
    have h5 := ha ρ hρ0 x y
    have hyx : euclideanNorm (y - x) ≤ ρ + u := by
      rw [euclideanNorm_sub_comm_915]; linarith
    have h5' := h5.trans (mul_le_mul_of_nonneg_right hyx (ψ.segmentGrad_nonneg _ _ _ _))
    have h0 := abs_sub_le_five (∫ z, heatKernel x 1 z * ψ.potential a z) (ψ.largeScaleLimit a)
      (∫ z, heatKernel x (2 ^ m) z * ψ.potential a z)
      (∫ z, heatKernel x ρ₁ z * ψ.potential a z) (∫ z, heatKernel x ρ z * ψ.potential a z)
      (∫ z, heatKernel y ρ z * ψ.potential a z)
    have h5'' : |(∫ z, heatKernel y ρ z * ψ.potential a z) -
        ∫ z, heatKernel x ρ z * ψ.potential a z| ≤ (ρ + u) * ψ.segmentGrad ρ x y a := h5'
    exact h0.trans (by linarith)
  · have h1u : 1 ≤ 1 + u / ρ := le_add_of_nonneg_right (div_nonneg hu0 hρ0.le)
    nlinarith [mul_le_mul_of_nonneg_left h1u (by positivity : (0 : ℝ) ≤ 2 * CL + 2 * K)]

/-! ## The corrector term -/

/-- `|φ(x) − (φ ∗ Φ(t, ·))(y)| ≤ |φ(x) − (φ ∗ Φ_{x,1})(x)| + 2 |(ψ ∗ Φ_{x,1})(x) − (ψ ∗ Φ_{y,√t})(y)|`
with `ψ = φ/2`. -/
theorem corrector_split {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {e : Vec d}
    (φ : Corrector P e) (a : CoefficientField d Λ) (x y : Vec d) {t : ℝ} (ht : 0 ≤ t) :
    |φ.potential a x - correctorHeatAverage (φ.potential a) t y| ≤
      |φ.potential a x - ∫ z, heatKernel x 1 z * φ.potential a z| +
        2 * |(∫ z, heatKernel x 1 z * (halfCorrector φ).potential a z) -
          ∫ z, heatKernel y (Real.sqrt t) z * (halfCorrector φ).potential a z| := by
  rw [correctorHeatAverage_eq _ ht, integral_halfCorrector, integral_halfCorrector,
    ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := abs_sub_le (φ.potential a x) (∫ z, heatKernel x 1 z * φ.potential a z)
    (∫ z, heatKernel y (Real.sqrt t) z * φ.potential a z)
  linarith

/-- **The corrector term in `d ≥ 3`** (`Λ > 1`): for `s ∈ [1, 2)` there is `M` with
`|φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y)| ≤ O_s(M(1 + |x − y|/√t))` for `t ≥ 1`. -/
theorem corrector_bound_three_le (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s)
    (hs2 : s < 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ (φ : (k : Fin d) → Corrector P (unitVector k)),
      (∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (k : Fin d) (x y : Vec d) (t : ℝ), 1 ≤ t →
        AEOsBound P (fun a => |(φ k).potential a x -
          correctorHeatAverage ((φ k).potential a) t y|) s
          (M * (1 + euclideanNorm (x - y) / Real.sqrt t)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₁, hC₁, h1⟩ := local_term (by omega : 2 ≤ d) hΛ.le (by linarith : (0 : ℝ) < s)
    (by linarith : s < (d : ℝ))
  obtain ⟨C₂, hC₂, h2⟩ := scale_centre_three_le hd hΛ hs1 hs2
  refine ⟨C₁ + 2 * C₂, by positivity, fun P hP φ hφm hφc k x y t ht => ?_⟩
  have := hP.1
  have hst : 1 ≤ Real.sqrt t := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt ht
  have A := h1 P hP φ hφm hφc k x
  have B := (h2 P hP _ (euclideanNorm_half_smul_unitVector_lt_one k) (halfCorrector (φ k)) x y
    (Real.sqrt t) hst).const_mul (by norm_num : (0 : ℝ) < 2)
  have hsum := A.add B hs1
  have hmeas : AEMeasurable (fun a => |(φ k).potential a x -
      correctorHeatAverage ((φ k).potential a) t y|) P := by
    have h1 : Measurable (fun a => (φ k).potential a x) :=
      (hφm k).comp (measurable_id.prodMk measurable_const)
    have h2 : Measurable (fun a => correctorHeatAverage ((φ k).potential a) t y) := by
      unfold correctorHeatAverage
      exact (((hφm k).mul ((continuous_euclideanHeatKernel t).measurable.comp
        (measurable_const.sub measurable_snd))).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure (Vec d)))).measurable
    exact (h1.sub h2).abs.aemeasurable
  refine (hsum.of_le_ae hmeas (Eventually.of_forall fun a =>
    corrector_split (φ k) a x y (by linarith))).mono_scale ?_
  have h1u : 1 ≤ 1 + euclideanNorm (x - y) / Real.sqrt t :=
    le_add_of_nonneg_right (div_nonneg (euclideanNorm_nonneg_915 _) (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left h1u hC₁.le]

/-- **The corrector term for `Λ = 1`**: the potentials are almost surely constant, so
`φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y) = 0` almost surely. -/
theorem corrector_zero_one (hd : 2 ≤ d) {P : Measure (CoefficientField d 1)}
    (φ : (k : Fin d) → Corrector P (unitVector k))
    (hφc : ∀ k, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) (k : Fin d) (x y : Vec d) {t : ℝ}
    (ht : 0 < t) :
    (fun a => |(φ k).potential a x - correctorHeatAverage ((φ k).potential a) t y|) =ᵐ[P] 0 := by
  filter_upwards [(φ k).ae_grad_eq_zero_of_unit_ellipticity hd, (φ k).weak_gradient, hφc k]
    with a h1 h2 hc
  obtain ⟨c, hc'⟩ := exists_ae_eq_comp_sub_add_const (by omega) h2
    Remark319Stationary.hasWeakGradient_zero 0 (h1.mono fun x hx => by simp [hx])
  have hcont : Continuous (fun x : Vec d => (fun _ : Vec d => (0 : ℝ)) (x - 0) + c) :=
    continuous_const
  have heq : (φ k).potential a = fun x => (fun _ : Vec d => (0 : ℝ)) (x - 0) + c :=
    (Continuous.ae_eq_iff_eq volume hc hcont).1 hc'
  show |(φ k).potential a x - correctorHeatAverage ((φ k).potential a) t y| = 0
  have hK : ∀ z, euclideanHeatKernel t (y - z) = euclideanHeatKernel t (z - y) := fun z => by
    rw [← euclideanHeatKernel_neg, neg_sub]
  rw [heq]
  unfold correctorHeatAverage
  simp only [zero_add]
  simp_rw [hK]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z => euclideanHeatKernel t z) y,
    integral_euclideanHeatKernel ht, mul_one, sub_self, abs_zero]

/-! ## The conclusion from (9.70) -/

/-- `(1 + |v|/√t) e^{−α'|v|²/(4t)} ≤ c e^{−α|v|²/(4t)}` with `c = max 2 (α' − α)⁻¹`. -/
theorem one_add_mul_exp_le {α α' t : ℝ} (hαα : α < α') (ht : 0 < t) (v : Vec d) :
    (1 + euclideanNorm v / Real.sqrt t) * Real.exp (-α' * euclideanSq v / (4 * t)) ≤
      max 2 (α' - α)⁻¹ * Real.exp (-α * euclideanSq v / (4 * t)) := by
  set q := euclideanSq v with hq
  have hq0 : 0 ≤ q := by
    rw [hq]; unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set w := q / (4 * t) with hw
  have hw0 : 0 ≤ w := by positivity
  set δ := α' - α with hδ
  have hδ0 : 0 < δ := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hu : euclideanNorm v / Real.sqrt t = 2 * Real.sqrt w := by
    rw [hw, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 4 * t), Real.sqrt_mul' _ ht.le,
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    unfold euclideanNorm
    field_simp
    rw [hq]
  have hsw : 2 * Real.sqrt w ≤ 1 + w := by
    nlinarith [sq_nonneg (Real.sqrt w - 1), Real.sq_sqrt hw0]
  have hc : 2 + w ≤ max 2 δ⁻¹ * (1 + δ * w) := by
    have h1 : 2 ≤ max 2 δ⁻¹ := le_max_left _ _
    have h2 : δ⁻¹ ≤ max 2 δ⁻¹ := le_max_right _ _
    have h3 : w ≤ max 2 δ⁻¹ * δ * w := by
      have : 1 ≤ max 2 δ⁻¹ * δ := by
        calc (1 : ℝ) = δ⁻¹ * δ := (inv_mul_cancel₀ hδ0.ne').symm
          _ ≤ max 2 δ⁻¹ * δ := mul_le_mul_of_nonneg_right h2 hδ0.le
      nlinarith
    nlinarith
  have hexp : 1 + δ * w ≤ Real.exp (δ * w) := by linarith [Real.add_one_le_exp (δ * w)]
  have he : Real.exp (-α * q / (4 * t)) =
      Real.exp (δ * w) * Real.exp (-α' * q / (4 * t)) := by
    rw [← Real.exp_add, hw, hδ]
    congr 1
    ring
  rw [hu, he]
  have hm : 0 ≤ max 2 δ⁻¹ := le_trans (by norm_num) (le_max_left _ _)
  have hE : 0 < Real.exp (-α' * q / (4 * t)) := Real.exp_pos _
  calc (1 + 2 * Real.sqrt w) * Real.exp (-α' * q / (4 * t))
      ≤ (max 2 δ⁻¹ * Real.exp (δ * w)) * Real.exp (-α' * q / (4 * t)) := by
        refine mul_le_mul_of_nonneg_right ?_ hE.le
        calc 1 + 2 * Real.sqrt w ≤ 2 + w := by linarith
          _ ≤ max 2 δ⁻¹ * (1 + δ * w) := hc
          _ ≤ max 2 δ⁻¹ * Real.exp (δ * w) := mul_le_mul_of_nonneg_left hexp hm
    _ = max 2 δ⁻¹ * (Real.exp (δ * w) * Real.exp (-α' * q / (4 * t))) := by ring

/-- **The conclusion of Lemma 9.15 from a bound of the corrector term** (the last sentence of the
printed proof, AKM.txt 23310-23312): if `|φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y)| ≤
O_{s₁}(M L(t)(1 + |x − y|/√t))` with `s₁ = max σ 1`, then (9.70) for `∂_{x_k}Q` gives (9.71) with
the factor `L(t)`. -/
theorem assemble (h970 : estimate_9_70_statement) (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) {L : ℝ → ℝ}
    (hL : ∀ t : ℝ, 1 ≤ t → 0 < L t) {M : ℝ} (hM : 0 < M)
    (hD : ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (k : Fin d) (x y : Vec d) (t : ℝ), 1 ≤ t →
        AEOsBound P (fun a => |(φ k).potential a x -
          correctorHeatAverage ((φ k).potential a) t y|) (max σ 1)
          (M * L t * (1 + euclideanNorm (x - y) / Real.sqrt t))) :
    ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ x y : Vec d, ∀ t : ℝ, 1 ≤ t →
        AEOsBound P (fun a =>
            |twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t x y -
              firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y|) σ
          (C * L t * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
  obtain ⟨hσ0, hσ2⟩ := hσ
  obtain ⟨hα0, hα1⟩ := hα
  set α' : ℝ := (α + Λ⁻¹) / 2 with hα'
  have hαα : α < α' := by rw [hα']; linarith
  obtain ⟨C9, hC9⟩ := h970 d hd Λ hΛ α' ⟨by linarith, by rw [hα']; linarith⟩
  set C9' := max C9 1 with hC9'
  have hC9'0 : 0 < C9' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c := max 2 (α' - α)⁻¹ with hc
  have hc0 : 0 < c := lt_of_lt_of_le two_pos (le_max_left _ _)
  have hs1 : 1 ≤ max σ 1 := le_max_right _ _
  set κ := (2 * Real.exp 1 - 1) ^ σ⁻¹ with hκ
  have he1 : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos he1 _
  refine ⟨κ * (C9' * (d * M) * c), fun P G DxG DyG φ hdata hφm hφc x y t ht => ?_⟩
  have := hdata.law.1
  have ht0 : 0 < t := by linarith
  set A := homogenizedMatrix P with hA
  set E' := Real.exp (-α' * euclideanSq (x - y) / (4 * t)) with hE'
  set B := C9' * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * E' with hB
  have hB0 : 0 < B := by positivity
  set u := 1 + euclideanNorm (x - y) / Real.sqrt t with hu
  -- (9.70) for `∂_{x_k}Q`
  have hQ : ∀ a (k : Fin d), |coordinateDerivative k
      (fun x' => firstMomentHeatKernel A (G a) t x' y) x| ≤ B := by
    intro a k
    have h := hC9 P G DxG DyG hdata a t ht0 x y
    set g := gradient (fun x' => firstMomentHeatKernel A (G a) t x' y) x with hg
    rw [← hE'] at h
    have hk : |g k| ≤ euclideanNorm g := by
      unfold euclideanNorm euclideanSq dot
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      rw [sq]
      exact Finset.single_le_sum (f := fun i => g i * g i) (fun i _ => mul_self_nonneg _)
        (Finset.mem_univ k)
    have h1 : 0 ≤ t * |deriv (fun τ => firstMomentHeatKernel A (G a) τ x y) t| := by positivity
    have h2 : 0 ≤ t * hessianNorm (fun x' => firstMomentHeatKernel A (G a) t x' y) x :=
      mul_nonneg ht0.le (Real.sqrt_nonneg _)
    have h3 : 0 ≤ |firstMomentHeatKernel A (G a) t x y| := abs_nonneg _
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have hng : Real.sqrt t * euclideanNorm g ≤ C9' * t ^ (-(d : ℝ) / 2) * E' := by
      have : C9 * t ^ (-(d : ℝ) / 2) * E' ≤ C9' * t ^ (-(d : ℝ) / 2) * E' := by
        gcongr; exact le_max_left _ _
      linarith
    have hpow : t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) = t ^ (-(d : ℝ) / 2) / Real.sqrt t := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub ht0]
      congr 1
      ring
    show |g k| ≤ B
    rw [hB, hpow]
    calc |g k| ≤ euclideanNorm g := hk
      _ = Real.sqrt t * euclideanNorm g / Real.sqrt t := by field_simp
      _ ≤ C9' * t ^ (-(d : ℝ) / 2) * E' / Real.sqrt t :=
          (div_le_div_iff_of_pos_right hst).2 hng
      _ = C9' * (t ^ (-(d : ℝ) / 2) / Real.sqrt t) * E' := by ring
  -- the sum of the corrector terms
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hsum := aeOsBound_finset_sum Finset.univ hne hs1
    (X := fun k a => |(φ k).potential a x - correctorHeatAverage ((φ k).potential a) t y|)
    (θ := fun _ => M * L t * u) fun k _ => hD P G DxG DyG φ hdata hφm hφc k x y t ht
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hprod := hsum.const_mul hB0
  -- measurability of `|K − Q|`
  obtain ⟨-, hQm, hKm⟩ := Lemma917.measurable_green_Q_K A hdata.family.measurable_green hφm t y
  have hmeas : AEMeasurable (fun a =>
      |twoScaleFirstMoment A (G a) (fun k => (φ k).potential a) t x y -
        firstMomentHeatKernel A (G a) t x y|) P :=
    ((hKm.comp (measurable_id.prodMk measurable_const)).sub
      (hQm.comp (measurable_id.prodMk measurable_const))).abs.aemeasurable
  have hle : ∀ᵐ a ∂P, |twoScaleFirstMoment A (G a) (fun k => (φ k).potential a) t x y -
      firstMomentHeatKernel A (G a) t x y| ≤
      B * ∑ k : Fin d, |(φ k).potential a x - correctorHeatAverage ((φ k).potential a) t y| :=
    Eventually.of_forall fun a => by
      rw [twoScaleFirstMoment_sub, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hQ a k) (abs_nonneg _)
  have hfin := (hprod.of_le_ae hmeas hle).mono_exponent hσ0 (le_max_left σ 1)
  refine hfin.mono_scale ?_
  -- the scale
  have hLt := hL t ht
  have hexp := one_add_mul_exp_le hαα ht0 (x - y)
  rw [← hu, ← hE'] at hexp
  have htp : 0 < t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
  have hdM : 0 < (d : ℝ) * M := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  calc κ * (B * ((d : ℝ) * (M * L t * u)))
      = κ * (C9' * ((d : ℝ) * M) * L t * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2)) * (u * E') := by
        rw [hB]; ring
    _ ≤ κ * (C9' * ((d : ℝ) * M) * L t * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2)) *
        (c * Real.exp (-α * euclideanSq (x - y) / (4 * t))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = κ * (C9' * ((d : ℝ) * M) * c) * L t * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by ring

/-! ## Lemma 9.15 for `d ≥ 3` and for `Λ = 1` -/

/-- **Lemma 9.15 for `d ≥ 3`, `Λ > 1`**, from (9.70). -/
theorem lemma_9_15_three_le (h970 : estimate_9_70_statement) (hd : 3 ≤ d) {Λ : ℝ}
    (hΛ : 1 < Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ x y : Vec d, ∀ t : ℝ, 1 ≤ t →
        AEOsBound P (fun a =>
            |twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t x y -
              firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y|) σ
          (C * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
  have hdl : ∀ t : ℝ, dimLog d (1 + t) = 1 := fun t => by
    unfold dimLog
    split_ifs with h
    · rfl
    · omega
  obtain ⟨M, hM, hb⟩ := corrector_bound_three_le hd hΛ (le_max_right σ 1)
    (max_lt hσ.2 (by norm_num))
  refine assemble h970 (by omega) hΛ.le hσ hα (L := fun t => dimLog d (1 + t))
    (fun t _ => by simp [hdl]) hM ?_
  intro P G DxG DyG φ hdata hφm hφc k x y t ht
  simpa only [hdl, mul_one] using hb P hdata.law φ hφm hφc k x y t ht

/-- **Lemma 9.15 for `Λ = 1`** (every `d ≥ 2`), from (9.70): `K = Q` almost surely. -/
theorem lemma_9_15_one (h970 : estimate_9_70_statement) (hd : 2 ≤ d) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) (1 : ℝ)⁻¹) :
    ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d 1)) (G : CoefficientField d 1 → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d 1 → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d 1 × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ x y : Vec d, ∀ t : ℝ, 1 ≤ t →
        AEOsBound P (fun a =>
            |twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t x y -
              firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y|) σ
          (C * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
  have hL : ∀ t : ℝ, 1 ≤ t → 0 < dimLog d (1 + t) := by
    intro t ht
    unfold dimLog
    split_ifs
    · exact one_pos
    · exact Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  refine assemble h970 hd le_rfl hσ hα (L := fun t => dimLog d (1 + t)) hL one_pos ?_
  intro P G DxG DyG φ hdata hφm hφc k x y t ht
  have := hdata.law.1
  have hpos : 0 < 1 * dimLog d (1 + t) * (1 + euclideanNorm (x - y) / Real.sqrt t) := by
    have := hL t ht
    have : 0 ≤ euclideanNorm (x - y) / Real.sqrt t :=
      div_nonneg (euclideanNorm_nonneg_915 _) (Real.sqrt_nonneg _)
    positivity
  exact aeOsBound_of_ae_eq_zero (corrector_zero_one hd φ hφc k x y (by linarith))
    (lt_of_lt_of_le one_pos (le_max_right σ 1)) hpos

end Lemma915

end QSH
