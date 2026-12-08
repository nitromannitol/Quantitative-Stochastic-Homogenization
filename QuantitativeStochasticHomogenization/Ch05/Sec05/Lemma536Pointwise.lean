import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimatesAll
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Inputs
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536Joint

/-!
# Lemma 5.36: the bound at one centre

Armstrong–Kuusi–Mourrat, Section 5.5, proof of Lemma 5.36, (5.131)–(5.132), with the fill of the
ruling on Chapter 5 (item 1, last section (b)).

For a centre `x` and `r ≥ 1`, with `N(x) = ‖e + ∇φ_e‖_{L²(Φ_{x,r})}` (`lemma536Norm`) and the flux
defect `H_r(x)` of (5.64):

* `N(x) ≤ √2 (√(2Λ) + ‖∇v_x - (e + ∇φ_e)‖_{L²(Φ_{x,r})})`, where `v_x` is the maximizer of
  `J₁(Φ_{x,r}, -e, 0)`, since `∫ Φ_{x,r} |∇v_x|² ≤ 2 J₁ ≤ 2Λ` (`ae_lemma536Norm_le`); the last
  norm is `O_{s'}(C r^{-d/2})` by (4.128) (`maximizer_distance_corrector_l41`), `s' = (s + 2)/2`;
* `H_r(x) ≤ O_s(C r^{-d/2-κ})` from (5.64) at `s'` (`lemma_5_24`), with `H_r(x) ≤ C`
  (`coarseFluxDefect_le_const`) and Lemma A.3 (i) (`lemma536_coarseFluxDefect`);
* `N(x) H_r(x) ≤ √2 √(2Λ) H_r + √2 C^{1-λ} D H_r^λ`, `λ = (2 - s)/(2 + s)`, and Lemma A.3 (ii)
  gives `N(x) H_r(x) ≤ O_s(C r^{-d/2-κ})` (`lemma536_centre`);
* `E N(x) ≤ C` uniformly in `x` and `r ≥ 1` (`lemma536Norm_lintegral_le`).
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## Measurable versions in an interval -/

section Versions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A variable that is almost surely in `[0, c]` and `O_s(θ)` has a measurable version with
values in `[0, c]`. -/
theorem AEOsBound.exists_mem_Icc {X : Ω → ℝ} {s θ c : ℝ} (h : AEOsBound P X s θ) (hc : 0 ≤ c)
    (hX : ∀ᵐ ω ∂P, 0 ≤ X ω ∧ X ω ≤ c) :
    ∃ Y : Ω → ℝ, X =ᵐ[P] Y ∧ (∀ ω, 0 ≤ Y ω ∧ Y ω ≤ c) ∧ OsBound P Y s θ := by
  obtain ⟨Y, hXY, hY⟩ := h.exists_osBound
  have hae : X =ᵐ[P] fun ω => max 0 (min (Y ω) c) := by
    filter_upwards [hXY, hX] with ω h1 h2
    rw [← h1, min_eq_left h2.2, max_eq_right h2.1]
  refine ⟨fun ω => max 0 (min (Y ω) c), hae,
    fun ω => ⟨le_max_left _ _, max_le hc (min_le_right _ _)⟩, ?_⟩
  obtain ⟨-, hs, hθ, hint⟩ := hY.aeOsBound_of_ae_eq (hae.symm.trans hXY)
  exact ⟨measurable_const.max (hY.1.min measurable_const), hs, hθ, hint⟩

/-- A variable that is almost surely nonnegative and `O_s(θ)` has a nonnegative measurable
version. -/
theorem AEOsBound.exists_nonneg {X : Ω → ℝ} {s θ : ℝ} (h : AEOsBound P X s θ)
    (hX : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    ∃ Y : Ω → ℝ, X =ᵐ[P] Y ∧ (∀ ω, 0 ≤ Y ω) ∧ OsBound P Y s θ := by
  obtain ⟨Y, hXY, hY⟩ := h.exists_osBound
  have hae : X =ᵐ[P] fun ω => max 0 (Y ω) := by
    filter_upwards [hXY, hX] with ω h1 h2
    rw [← h1, max_eq_right h2]
  refine ⟨fun ω => max 0 (Y ω), hae, fun ω => le_max_left _ _, ?_⟩
  obtain ⟨-, hs, hθ, hint⟩ := hY.aeOsBound_of_ae_eq (hae.symm.trans hXY)
  exact ⟨measurable_const.max hY.1, hs, hθ, hint⟩

end Versions

/-! ## The norm `N(x)` -/

section Norm

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)

/-- `N(x) = ‖e + ∇φ_e‖_{L²(Φ_{x,r})}`. -/
def lemma536Norm (e x : Vec d) (r : ℝ) (a : CoefficientField d Λ) : ℝ :=
  Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (e + (S.corrector e).grad a y) ^ 2)

theorem measurable_lemma536Norm (e x : Vec d) (r : ℝ) : Measurable (lemma536Norm S e x r) := by
  have hK : Measurable fun p : CoefficientField d Λ × Vec d => heatKernel x r p.2 :=
    (measurable_heatKernel_center_radius (d := d)).comp
      ((measurable_const : Measurable fun _ : CoefficientField d Λ × Vec d => (x, r)).prodMk
        measurable_snd)
  have hW : Measurable fun p : CoefficientField d Λ × Vec d =>
      euclideanNorm (e + (S.corrector e).grad p.1 p.2) ^ 2 :=
    (continuous_euclideanNorm'.measurable.comp
      (measurable_const.add (S.corrector e).measurable_grad)).pow_const 2
  exact Real.continuous_sqrt.measurable.comp
    ((hK.mul hW).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable

/-- **`N(x) ≤ √2 (√(2Λ) + ‖∇v - (e + ∇φ_e)‖_{L²(Φ_{x,r})})`** for the maximizer `v` of
`J₁(Φ_{x,r}, -e, 0)`: `∫ Φ_{x,r} |∇v|² ≤ 2 J₁(Φ_{x,r}, -e, 0) ≤ 2Λ|e|²`. -/
theorem lemma536Norm_le_of_isJ1Maximizer (hΛ0 : 0 ≤ Λ) {e : Vec d} (he : euclideanNorm e < 1)
    {x : Vec d}
    {r : ℝ} (hr : 0 < r) {a : CoefficientField d Λ} {v : HarmonicA1 a}
    (hv : IsJ1Maximizer a (heatKernel x r) (-e) 0 v) (hS : J1Structure S a)
    (hM : J1Mask S a (heatKernel x r))
    (hW : Integrable fun y =>
      heatKernel x r y * euclideanNorm (e + (S.corrector e).grad a y) ^ 2) :
    lemma536Norm S e x r a ≤ Real.sqrt 2 * (Real.sqrt (2 * Λ) + Real.sqrt (∫ y, heatKernel x r y *
      euclideanNorm (v.grad y - (e + (S.corrector e).grad a y)) ^ 2)) := by
  obtain ⟨hvi, hv1, hv2⟩ := hv.bounds hS hM
  have he2 : euclideanSq (-e) ≤ 1 := by
    have h0 : euclideanSq (-e) = euclideanNorm e ^ 2 := by
      rw [← euclideanNorm_sq, euclideanNorm_neg]
    have h1 : 0 ≤ euclideanNorm e := Real.sqrt_nonneg _
    rw [h0]
    nlinarith
  have hz : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
  have hE : ∫ y, heatKernel x r y * euclideanSq (v.grad y) ≤ 2 * Λ := by
    have := mul_le_mul_of_nonneg_left he2 hΛ0
    rw [hz] at hv2
    linarith
  set W : Vec d → Vec d := fun y => e + (S.corrector e).grad a y with hWdef
  have hWm : AEStronglyMeasurable W volume :=
    (measurable_const.add
      ((S.corrector e).measurable_grad.comp measurable_prodMk_left)).aestronglyMeasurable
  have hf : Integrable fun y => heatKernel x r y * euclideanNorm (v.grad y) ^ 2 := by
    simpa only [euclideanNorm_sq] using hvi
  have hg : Integrable fun y => heatKernel x r y * euclideanNorm (-(v.grad y - W y)) ^ 2 := by
    refine ((hf.add hW).const_mul 2).mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact (integrable_heatKernel x hr).aestronglyMeasurable.mul
        ((continuous_euclideanNorm'.comp_aestronglyMeasurable
          ((v.aemeasurable_grad.sub hWm.aemeasurable).neg.aestronglyMeasurable)).pow 2)
    · have hk := heatKernel_nonneg x r y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (sq_nonneg _)), euclideanNorm_neg]
      have h1 := euclideanNorm_sub_le (v.grad y) (W y)
      have h2 := Real.sqrt_nonneg (euclideanSq (v.grad y))
      have h3 := Real.sqrt_nonneg (euclideanSq (W y))
      have h4 : euclideanNorm (v.grad y - W y) ^ 2 ≤
          2 * (euclideanNorm (v.grad y) ^ 2 + euclideanNorm (W y) ^ 2) := by
        have h0 := Real.sqrt_nonneg (euclideanSq (v.grad y - W y))
        unfold euclideanNorm at h1 ⊢
        nlinarith [sq_nonneg (Real.sqrt (euclideanSq (v.grad y)) -
          Real.sqrt (euclideanSq (W y)))]
      calc heatKernel x r y * euclideanNorm (v.grad y - W y) ^ 2
          ≤ heatKernel x r y * (2 * (euclideanNorm (v.grad y) ^ 2 + euclideanNorm (W y) ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 hk
        _ = 2 * (heatKernel x r y * euclideanNorm (v.grad y) ^ 2 +
            heatKernel x r y * euclideanNorm (W y) ^ 2) := by ring
  have htri := sqrt_integral_heatKernel_add_le_l417 x r hf hg
  have hsum : (fun y => heatKernel x r y * euclideanNorm (v.grad y + -(v.grad y - W y)) ^ 2) =
      fun y => heatKernel x r y * euclideanNorm (W y) ^ 2 := by
    funext y
    congr 3
    abel
  have hneg : (fun y => heatKernel x r y * euclideanNorm (-(v.grad y - W y)) ^ 2) =
      fun y => heatKernel x r y * euclideanNorm (v.grad y - W y) ^ 2 := by
    funext y
    rw [euclideanNorm_neg]
  rw [hsum, hneg] at htri
  have hv' : Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (v.grad y) ^ 2) ≤
      Real.sqrt (2 * Λ) := by
    refine Real.sqrt_le_sqrt ?_
    simpa only [euclideanNorm_sq] using hE
  unfold lemma536Norm
  refine htri.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  linarith

/-- **The bound on `N(x)`, almost surely**, for a family of maximizers of `J₁(Φ_{x,r}, -e, 0)`. -/
theorem ae_lemma536Norm_le (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P) {e : Vec d}
    (he : euclideanNorm e < 1) (x : Vec d) {r : ℝ} (hr : 0 < r)
    (v : (a : CoefficientField d Λ) → HarmonicA1 a)
    (hv : ∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) (-e) 0 (v a)) :
    ∀ᵐ a ∂P, lemma536Norm S e x r a ≤ Real.sqrt 2 * (Real.sqrt (2 * Λ) +
      Real.sqrt (∫ y, heatKernel x r y *
        euclideanNorm ((v a).grad y - (e + (S.corrector e).grad a y)) ^ 2)) := by
  filter_upwards [hv, ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S,
    hasGaussianCorrectorEnergy_of_lawHypotheses hd hΛ hP S,
    ae_corrector_ae_eq_correctedField_l417 hd hΛ hP S S e] with a h1 h2 h3 h4 h5
  refine lemma536Norm_le_of_isJ1Maximizer S (by linarith) he hr h1 h2 (h3 x r hr) ?_
  refine (integrable_heatKernel_mul_euclideanSq_correctedField S x hr (fun i => h4 i x r hr)
    e).congr (h5.mono fun y hy => ?_)
  simp only at hy
  simp only [euclideanNorm_sq, hy]

/-- **`E N(x) ≤ C`**, uniformly in the law, `e ∈ B₁`, the centre and `r ≥ 1`. -/
theorem lemma536Norm_lintegral_le (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 → ∀ (x : Vec d) (r : ℝ),
        1 ≤ r → ∫⁻ a, ENNReal.ofReal (lemma536Norm S e x r a) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨CD, hCD, hD⟩ := maximizer_distance_corrector_l41 hd hΛ one_pos one_lt_two
  set M : ℝ := 1 + 2 * ((Nat.ceil (1 : ℝ)⁻¹).factorial : ℝ) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨Real.sqrt 2 * (Real.sqrt (2 * Λ) + M * CD), mul_pos (by positivity)
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (mul_pos hM0 hCD)),
    fun P hP S e he x r hr => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  obtain ⟨v, hv⟩ := exists_maximizer_family_l425 hd hΛ hP S x hr0 (-e) 0
  obtain ⟨D, hDD, hD0, hDb⟩ := (hD P hP S e he x r hr v hv).exists_nonneg
    (Eventually.of_forall fun a => Real.sqrt_nonneg _)
  obtain ⟨hDi, hDl⟩ := hDb.integral_le_factorial_mul hD0
  have hrd : r ^ (-(d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hr (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
  have hi : Integrable (fun a => Real.sqrt 2 * (Real.sqrt (2 * Λ) + D a)) P :=
    ((integrable_const _).add hDi).const_mul _
  calc ∫⁻ a, ENNReal.ofReal (lemma536Norm S e x r a) ∂P
      ≤ ∫⁻ a, ENNReal.ofReal (Real.sqrt 2 * (Real.sqrt (2 * Λ) + D a)) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_lemma536Norm_le S hd hΛ hP he x hr0 v hv, hDD] with a h1 h2
        exact ENNReal.ofReal_le_ofReal (by rw [← h2]; exact h1)
    _ = ENNReal.ofReal (∫ a, Real.sqrt 2 * (Real.sqrt (2 * Λ) + D a) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hi
          (Eventually.of_forall fun a => mul_nonneg (Real.sqrt_nonneg _)
            (add_nonneg (Real.sqrt_nonneg _) (hD0 a)))).symm
    _ ≤ ENNReal.ofReal (Real.sqrt 2 * (Real.sqrt (2 * Λ) + M * CD)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_const_mul, integral_add (integrable_const _) hDi, integral_const,
          probReal_univ, one_smul]
        refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (hDl.trans ?_)) (Real.sqrt_nonneg _)
        calc M * (CD * r ^ (-(d : ℝ) / 2)) ≤ M * (CD * 1) := by gcongr
          _ = M * CD := by ring

end Norm

/-! ## The flux defect and the product at one centre -/

/-- **`H_r(x) ≤ O_s(C r^{-d/2-κ})`**: (5.64) at `s' = (s + 2)/2` gives `O_{s'/2}(C r^{-d})`; for
`s ≤ s'/2` lower the exponent, otherwise Lemma A.3 (i) with `H_r(x) ≤ C`. -/
theorem lemma536_coarseFluxDefect (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        AEOsBound P (fun a => coarseFluxDefect a S.homogenized x r) s
          (K * r ^ (-(d : ℝ) / 2 - lemma536Kappa d s)) := by
  set t : ℝ := (s + 2) / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have ht2 : t < 2 := by rw [ht]; linarith
  obtain ⟨C5, hC5, h5⟩ := lemma_5_24 hd hΛ ht0 ht2
  obtain ⟨Cb, hCb, hb⟩ := coarseFluxDefect_le_const hd hΛ
  have hκ1 : lemma536Kappa d s ≤ (d : ℝ) / 2 := min_le_left _ _
  have hκ2 : lemma536Kappa d s ≤ (d : ℝ) * (2 - s) / (4 * s) := min_le_right _ _
  by_cases hst : s ≤ t / 2
  · refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * C5, ?_, fun P hP S x r hr => ?_⟩
    · have : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      positivity
    have := hP.1
    refine ((h5 P hP S x r hr).2.mono_exponent hs0 hst).mono_scale ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) hC5.le) ?_
    have : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    positivity
  · replace hst : t / 2 < s := lt_of_not_ge hst
    set q : ℝ := t / 2 / s with hq
    refine ⟨Cb * (Cb⁻¹ * C5) ^ q, by positivity, fun P hP S x r hr => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    obtain ⟨Y, hXY, hY01, hY⟩ := (h5 P hP S x r hr).2.exists_mem_Icc hCb.le
      (Eventually.of_forall fun a => hb P hP S a x r hr)
    have h1 := (hY.const_mul (inv_pos.mpr hCb)).of_mem_Icc
      (fun a => mul_nonneg (inv_nonneg.mpr hCb.le) (hY01 a).1)
      (fun a => by rw [inv_mul_le_iff₀ hCb, mul_one]; exact (hY01 a).2) hst
    have h3 : AEOsBound P (fun a => coarseFluxDefect a S.homogenized x r) s
        (Cb * (Cb⁻¹ * (C5 * r ^ (-(d : ℝ)))) ^ q) :=
      (h1.const_mul hCb).aeOsBound_of_ae_eq (hXY.mono fun a ha => by
        simp only at ha ⊢
        rw [ha, ← mul_assoc, mul_inv_cancel₀ hCb.ne', one_mul])
    refine h3.mono_scale ?_
    rw [← mul_assoc Cb⁻¹, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hr0.le, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr ?_) (by positivity)
    have hq' : (d : ℝ) * q - (d : ℝ) / 2 = (d : ℝ) * (2 - s) / (4 * s) := by
      have : s ≠ 0 := hs0.ne'
      rw [hq, ht]
      field_simp
      ring
    linarith

/-- `r^{-d/2} (r^{-d/2-κ})^λ ≤ r^{-d/2-κ}` for `λ = (2 - s)/(2 + s)` and `r ≥ 1`. -/
theorem lemma536_rpow_le {s r : ℝ} (hs0 : 0 < s) (hr : 1 ≤ r) :
    r ^ (-(d : ℝ) / 2) * (r ^ (-(d : ℝ) / 2 - lemma536Kappa d s)) ^ ((2 - s) / (2 + s)) ≤
      r ^ (-(d : ℝ) / 2 - lemma536Kappa d s) := by
  have hr0 : 0 < r := by linarith
  rw [← Real.rpow_mul hr0.le, ← Real.rpow_add hr0]
  refine Real.rpow_le_rpow_of_exponent_le hr ?_
  have hκ2 : lemma536Kappa d s ≤ (d : ℝ) * (2 - s) / (4 * s) := min_le_right _ _
  have hl1 : 0 ≤ 1 - (2 - s) / (2 + s) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have key : (d : ℝ) * (2 - s) / (4 * s) * (1 - (2 - s) / (2 + s)) =
      (d : ℝ) / 2 * ((2 - s) / (2 + s)) := by
    have : s ≠ 0 := hs0.ne'
    have : (2 : ℝ) + s ≠ 0 := by linarith
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_right hκ2 hl1]

/-- **Lemma 5.36 at one centre**: `N(x) H_r(x) ≤ O_s(C r^{-d/2-κ})`. -/
theorem lemma536_centre (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 → ∀ (x : Vec d) (r : ℝ),
        1 ≤ r → AEOsBound P (fun a => lemma536Norm S e x r a * coarseFluxDefect a S.homogenized x r)
          s (C * r ^ (-(d : ℝ) / 2 - lemma536Kappa d s)) := by
  set t : ℝ := (s + 2) / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  have ht2 : t < 2 := by rw [ht]; linarith
  obtain ⟨CD, hCD, hD⟩ := maximizer_distance_corrector_l41 hd hΛ ht0 ht2
  obtain ⟨Cb, hCb, hb⟩ := coarseFluxDefect_le_const hd hΛ
  obtain ⟨KH, hKH, hH⟩ := lemma536_coarseFluxDefect hd hΛ hs0 hs2
  set l : ℝ := (2 - s) / (2 + s) with hl
  have hl0 : 0 < l := div_pos (by linarith) (by linarith)
  have hl1 : l ≤ 1 := by
    rw [hl, div_le_one (by linarith)]
    linarith
  set c₁ : ℝ := Real.sqrt 2 * Real.sqrt (2 * Λ) with hc₁
  set c₂ : ℝ := Real.sqrt 2 * Cb ^ (1 - l) with hc₂
  have hc₁0 : 0 < c₁ := by
    have : 0 < 2 * Λ := by linarith
    rw [hc₁]
    positivity
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  refine ⟨2 * (2 : ℝ) ^ s⁻¹ * (c₁ * KH + c₂ * (CD * KH ^ l)), by positivity,
    fun P hP S e he x r hr => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  set ρ : ℝ := r ^ (-(d : ℝ) / 2 - lemma536Kappa d s) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hr0 _
  obtain ⟨v, hv⟩ := exists_maximizer_family_l425 hd hΛ hP S x hr0 (-e) 0
  obtain ⟨D, hDD, hD0, hDb⟩ := (hD P hP S e he x r hr v hv).exists_nonneg
    (Eventually.of_forall fun a => Real.sqrt_nonneg _)
  obtain ⟨H, hHH, hH01, hHb⟩ := (hH P hP S x r hr).exists_mem_Icc hCb.le
    (Eventually.of_forall fun a => hb P hP S a x r hr)
  have hHl := hHb.rpow (fun a => (hH01 a).1) hl0
  have hprod := hDb.mul hHl hD0 (fun a => Real.rpow_nonneg (hH01 a).1 _)
  have hexp : t * (s / l) / (t + s / l) = s := by
    have h1 : (2 : ℝ) - s ≠ 0 := by linarith
    have h2 : (2 : ℝ) + s ≠ 0 := by linarith
    have h3 : s / l = s * (2 + s) / (2 - s) := by
      rw [hl]
      field_simp
    have h4 : t + s / l ≠ 0 := by
      rw [h3, ht]
      have : 0 < s * (2 + s) / (2 - s) := div_pos (by positivity) (by linarith)
      linarith
    rw [div_eq_iff h4, h3, ht]
    field_simp
    ring
  rw [hexp] at hprod
  have hsum := osBound_add_le_sum (hHb.const_mul hc₁0) (hprod.const_mul hc₂0)
  have hmeas : AEMeasurable (fun a => lemma536Norm S e x r a *
      coarseFluxDefect a S.homogenized x r) P :=
    (measurable_lemma536Norm S e x r).aemeasurable.mul (hH P hP S x r hr).1
  refine ((hsum.aeOsBound_of_ae_eq EventuallyEq.rfl).of_le_ae hmeas ?_).mono_scale ?_
  · filter_upwards [ae_lemma536Norm_le S hd hΛ hP he x hr0 v hv, hDD, hHH] with a h1 h2 h3
    rw [h2] at h1
    rw [h3]
    have hHa := hH01 a
    have hN0 : 0 ≤ lemma536Norm S e x r a := Real.sqrt_nonneg _
    have hsplit : H a ≤ Cb ^ (1 - l) * H a ^ l := by
      have hH1 : H a ^ (1 - l) ≤ Cb ^ (1 - l) :=
        Real.rpow_le_rpow hHa.1 hHa.2 (by linarith)
      calc H a = H a ^ l * H a ^ (1 - l) := by
            rw [← Real.rpow_add' hHa.1 (by norm_num), add_sub_cancel, Real.rpow_one]
        _ ≤ H a ^ l * Cb ^ (1 - l) :=
            mul_le_mul_of_nonneg_left hH1 (Real.rpow_nonneg hHa.1 _)
        _ = Cb ^ (1 - l) * H a ^ l := by ring
    have hD' : 0 ≤ D a := hD0 a
    calc lemma536Norm S e x r a * H a
        ≤ Real.sqrt 2 * (Real.sqrt (2 * Λ) + D a) * H a := mul_le_mul_of_nonneg_right h1 hHa.1
      _ = c₁ * H a + Real.sqrt 2 * (D a * H a) := by rw [hc₁]; ring
      _ ≤ c₁ * H a + Real.sqrt 2 * (D a * (Cb ^ (1 - l) * H a ^ l)) := by
          gcongr
      _ = c₁ * H a + c₂ * (D a * H a ^ l) := by rw [hc₂]; ring
  · have hlr := lemma536_rpow_le (d := d) hs0 hr
    rw [Real.mul_rpow hKH.le hρ0.le]
    have hKl : 0 ≤ KH ^ l := Real.rpow_nonneg hKH.le _
    have h2 : CD * r ^ (-(d : ℝ) / 2) * (KH ^ l * ρ ^ l) ≤ CD * KH ^ l * ρ := by
      calc CD * r ^ (-(d : ℝ) / 2) * (KH ^ l * ρ ^ l)
          = CD * KH ^ l * (r ^ (-(d : ℝ) / 2) * ρ ^ l) := by ring
        _ ≤ CD * KH ^ l * ρ := mul_le_mul_of_nonneg_left hlr (by positivity)
    have h3 : 2 * (2 : ℝ) ^ s⁻¹ * (c₁ * (KH * ρ) + c₂ * (CD * r ^ (-(d : ℝ) / 2) *
        (KH ^ l * ρ ^ l))) ≤ 2 * (2 : ℝ) ^ s⁻¹ * (c₁ * (KH * ρ) + c₂ * (CD * KH ^ l * ρ)) := by
      gcongr
    refine h3.trans (le_of_eq ?_)
    ring

end QSH
