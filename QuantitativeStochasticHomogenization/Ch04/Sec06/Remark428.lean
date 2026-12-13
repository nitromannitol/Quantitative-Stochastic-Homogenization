import QuantitativeStochasticHomogenization.Ch04.Sec06.Remark428PieceTwo
import QuantitativeStochasticHomogenization.Ch04.Sec06.Remark428Measurable
import QuantitativeStochasticHomogenization.Ch04.Sec06.Remark428Statement

/-!
# Remark 4.28, (4.169): the assembly

Armstrong–Kuusi–Mourrat, Section 4.6, Remark 4.28, AKM.txt 12097–12180, in `d = 2`, with
`g = f_r(x − ·) − Φ_{x,r}` (`kernelDiff f r x`) and `F_t = Φ(t) ∗ φ_e`. The difference in (4.169)
is almost surely `−∫ g φ_e`, and the printed identity (AKM.txt 12104–12115) splits the time
integral; "Combining the above yields (4.169)" (AKM.txt 12178) is the sum of the pieces:

* `I₀ = ∫ g (φ_e − F₁)` (times `t ∈ (0, 1]`): `exists_aeOsBound_smallTimes`, filled gap
  (E-4.28-f; lc-chk2 rulings qa-368 Q2 and qa-368d R1);
* `∫ g F₁` (times `t > 1`): `aeOsBound_kernelDiff_heatSmooth_one`, with the cut point
  `T = max(r², 4)`: the piece `(1, T)` (filled gap E-4.28-f, qa-368c, window `(r², T)`) and the
  piece `(T, ∞)` (filled gap E-4.28-f, limit `T' → ∞`); the exercise estimate is used in its `L¹`
  form (erratum E-4.28-f). At `Λ = 1`, `∇φ_e = 0` almost surely, `F₁` is constant and
  `∫ g F₁ = 0` (mass zero).

The pieces are summed at the exponent `max s 1 ≥ 1` (`AEOsBound.add`) and brought back to
`s ∈ (0, 2)` by `OsBound.mono_exponent`.

* `ae_abs_remark428_le`: almost surely `|D| ≤ |I₀| + |∫ g F₁|`.
* `ae_integral_kernelDiff_mul_heatSmooth_one_eq_zero`: at `Λ = 1`, `∫ g F₁ = 0` almost surely.
* `remark_4_28`: `remark_4_28_statement`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Remark428

variable {Λ : ℝ} {P : Measure (CoefficientField 2 Λ)} {e : Vec 2}

/-- **The decomposition of the difference in (4.169)**: almost surely
`(φ_e ∗ Φ_r)(x) − (φ_e ∗ f_r)(x) = −∫ g φ_e = −(∫ g (φ_e − F₁) + ∫ g F₁)`, so its absolute value
is at most `|I₀| + |∫ g F₁|`. -/
theorem ae_abs_remark428_le (hΛ : 1 ≤ Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (he : euclideanNorm e < 1) {f : Vec 2 → ℝ}
    {g : List (Fin 2) → Vec 2 → ℝ} (hw : HasWeakGradient univ f (fun y i => g [i] y))
    (hf : Integrable f) (hf2 : MemLp f 2 volume) (hg : ∀ i : Fin 2, Integrable (g [i]))
    (hm : Integrable (fun y => euclideanNorm y * |f y|)) {r : ℝ} (hr : 1 ≤ r) (x : Vec 2) :
    ∀ᵐ a ∂P, |(∫ z, heatKernel x r z * (S.corrector e).potential a z) -
        ∫ z, r ^ (-2 : ℝ) * f (r⁻¹ • (x - z)) * (S.corrector e).potential a z| ≤
      |∫ z, kernelDiff f r x z * ((S.corrector e).potential a z -
          heatSmooth 1 ((S.corrector e).potential a) z)| +
        |∫ z, kernelDiff f r x z * heatSmooth 1 ((S.corrector e).potential a) z| := by
  have hr0 : 0 < r := by linarith
  filter_upwards [ae_integrable_kernelDiff_mul_potential hΛ hP S he hw hf hf2 hg hm hr x,
    (S.corrector e).ae_heatCalculusData hΛ] with a ha H
  have h2 := H.integrable_heatKernel_mul x hr0
  have hI0 := ha.2.2 1 one_pos le_rfl
  have hF : Integrable (fun z => kernelDiff f r x z *
      heatSmooth 1 ((S.corrector e).potential a) z) :=
    (ha.1.sub hI0).congr (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring)
  have e1 : (fun z => r ^ (-2 : ℝ) * f (r⁻¹ • (x - z)) * (S.corrector e).potential a z) =
      fun z => kernelDiff f r x z * (S.corrector e).potential a z +
        heatKernel x r z * (S.corrector e).potential a z := by
    funext z
    simp only [kernelDiff, rescaledKernel]
    ring
  have e2 : (fun z => kernelDiff f r x z * (S.corrector e).potential a z) = fun z =>
      kernelDiff f r x z * ((S.corrector e).potential a z -
          heatSmooth 1 ((S.corrector e).potential a) z) +
        kernelDiff f r x z * heatSmooth 1 ((S.corrector e).potential a) z := by
    funext z
    ring
  rw [e1, integral_add ha.1 h2, e2, integral_add hI0 hF]
  have key : ∀ A B c : ℝ, |A - ((B + c) + A)| ≤ |B| + |c| := fun A B c => by
    rw [show A - ((B + c) + A) = -(B + c) by ring, abs_neg]
    exact abs_add_le B c
  exact key _ _ _

/-- **At `Λ = 1`, `∫ g F₁ = 0` almost surely**: `∇φ_e = 0` almost surely, so (4.133) makes
`F₁ = φ_e ∗ Φ(1)` constant, and `∫ g = 0` (both kernels have mass one). -/
theorem ae_integral_kernelDiff_mul_heatSmooth_one_eq_zero (hΛ : Λ = 1) (hP : LawHypotheses P)
    (S : HomogenizationData P) {f : Vec 2 → ℝ} (hf : Integrable f) (hf1 : ∫ y, f y = 1)
    {r : ℝ} (hr : 0 < r) (x : Vec 2) :
    ∀ᵐ a ∂P, ∫ z, kernelDiff f r x z * heatSmooth 1 ((S.corrector e).potential a) z = 0 := by
  subst hΛ
  have := hP.1
  filter_upwards [(S.corrector e).ae_grad_eq_zero_of_unit_ellipticity le_rfl,
    (S.corrector e).ae_heatCalculusData le_rfl] with a ha H
  have hz : ∀ p : Vec 2, ∫ y, heatKernel p 1 y • (S.corrector e).grad a y = 0 := fun p => by
    rw [integral_congr_ae (g := fun _ => (0 : Vec 2)) (by
      filter_upwards [ha] with y hy
      rw [hy, smul_zero]), integral_zero]
  have hc : ∀ z, heatSmooth 1 ((S.corrector e).potential a) z =
      heatSmooth 1 ((S.corrector e).potential a) x := fun z => by
    have h1 := H.abs_heatAverage_sub_le one_pos x z
    rw [integral_heatKernel_mul_eq_heatSmooth, integral_heatKernel_mul_eq_heatSmooth,
      one_pow] at h1
    have h0 : (∫ t in (0 : ℝ)..1, euclideanNorm
        (∫ y, heatKernel (t • z + (1 - t) • x) 1 y • (S.corrector e).grad a y)) = 0 := by
      simp [hz, euclideanNorm, euclideanSq, dot]
    rw [h0, mul_zero] at h1
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  simp only [hc]
  rw [integral_mul_const, integral_kernelDiff hf hf1 hr x, zero_mul]

end Remark428

open Remark428 in
/-- **Remark 4.28, (4.169)** (`d = 2`), AKM.txt 12097–12180: `remark_4_28_statement`.

As printed ("we argue as in the proof of Proposition 4.27"; "Combining the above yields
(4.169)", AKM.txt 12178): the difference is almost surely `−(I₀ + ∫ g F₁)`
(`ae_abs_remark428_le`), with the cut points `1` and `T = max(r², 4)`:
* `I₀ = ∫ g (φ_e − F₁)` on `(0, 1]`, filled gap (E-4.28-f; lc-chk2 rulings qa-368 Q2 and
  qa-368d R1): `exists_aeOsBound_smallTimes`;
* `∫ g F₁` on `(1, T)` (filled gap E-4.28-f, qa-368c, window `(r², T)`) and `(T, ∞)` (filled gap
  E-4.28-f, limit `T' → ∞`), with the exercise estimate in its `L¹` form (erratum E-4.28-f):
  `aeOsBound_kernelDiff_heatSmooth_one`, with (4.2) at the exponent `max s 1` from
  `theorem_4_1_gradient` (`exists_gradBound`); at `Λ = 1`, `∫ g F₁ = 0` almost surely
  (`ae_integral_kernelDiff_mul_heatSmooth_one_eq_zero`).
The first conjunct and the measurability: `ae_integrable_remark428`, `aemeasurable_remark428`.
The two pieces are summed at `max s 1` (`AEOsBound.add`), then `OsBound.mono_exponent` to `s`.

Constants (ruling D5-unif): `C₁(s, Λ)` of `I₀` and `C₀(s, Λ)` of (4.2) are chosen before `f` and
the law; `f` enters only through `‖f‖_{L¹} ≤ |B₁|^{1/2}‖f‖_{L²} + ∫ |z||f|`
(`integral_abs_le_of_memLp`), `Σⱼ‖∂ⱼf‖_{L¹}` and `∫ |z||f|`, each `≤ |M|`, so
`C = (2e − 1)^{1/s} (C₁ ((|B₁|^{1/2} + 2)|M| + 9) + C₀ (4(|M| + 9) + 64(12(|M| + 4) + 1)))`. -/
theorem remark_4_28 : remark_4_28_statement := by
  intro Λ hΛ M s hs0 hs2
  have hs1 : 1 ≤ max s 1 := le_max_right s 1
  have hs'2 : max s 1 < 2 := max_lt hs2 one_lt_two
  have hs'0 : 0 < max s 1 := by linarith
  obtain ⟨C₁, hC₁, hI0⟩ := exists_aeOsBound_smallTimes hΛ hs'0 hs'2
  obtain ⟨C₀, hC₀, hgb⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ (1 < Λ → ∀ P : Measure (CoefficientField 2 Λ),
      LawHypotheses P → ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        GradBound (S.corrector e) (max s 1) C₀) := by
    rcases hΛ.eq_or_lt with h | h
    · exact ⟨1, one_pos, fun h' => absurd h' (by rw [← h]; exact lt_irrefl 1)⟩
    · obtain ⟨C₀, hC₀, hG⟩ := exists_gradBound h hs'0 hs'2
      exact ⟨C₀, hC₀, fun _ => hG⟩
  set cB := Real.sqrt (volume (ball (0 : Vec 2) 1)).toReal with hcB
  have hcB0 : 0 ≤ cB := Real.sqrt_nonneg _
  set K := C₁ * (cB * |M| + |M| + |M| + 9) +
    C₀ * (4 * (|M| + 9) + 64 * (12 * (|M| + 4) + 1)) with hK
  have hK0 : 0 < K := by positivity
  have hκ : 0 < (2 * Real.exp 1 - 1) ^ s⁻¹ :=
    Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * K, mul_pos hκ hK0, ?_⟩
  intro f g hS hf1 hg hm' hM P hP S e he r hr x
  have := hP.1
  have hr0 : 0 < r := by linarith
  -- The hypotheses of the pieces from the statement's.
  have hw : HasWeakGradient univ f (fun y i => g [i] y) := fun i => by
    have h := hS.weak [] i (by simp)
    rwa [hS.nil] at h
  have hf2 : MemLp f 2 volume := by
    have h := hS.memLp [] (by simp)
    rwa [hS.nil] at h
  have hf : Integrable f := Integrable.of_integral_ne_zero (by rw [hf1]; exact one_ne_zero)
  have hm : Integrable (fun y => euclideanNorm y * |f y|) :=
    hm'.abs.congr (Eventually.of_forall fun y => by
      simp only [abs_mul, abs_of_nonneg (euclideanNorm_nonneg y)])
  -- The quantities through which `f` enters, each at most `|M|`.
  rw [hS.nil] at hM
  have hN2 : 0 ≤ (eLpNorm f 2 volume).toReal := ENNReal.toReal_nonneg
  have hN1 : 0 ≤ ∑ i : Fin 2, (eLpNorm (g [i]) 2 volume).toReal :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hN11 : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, (eLpNorm (g [i, j]) 2 volume).toReal :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hG0 : 0 ≤ ∑ i : Fin 2, ∫ z, |g [i] z| :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  have hm0 : 0 ≤ ∫ z, euclideanNorm z * |f z| :=
    integral_nonneg fun _ => mul_nonneg (euclideanNorm_nonneg _) (abs_nonneg _)
  have hMa := le_abs_self M
  have hL1 := integral_abs_le_of_memLp hf2 hm
  have hA0 : (∫ y, |f y|) + (∑ i : Fin 2, ∫ y, |g [i] y|) + 9 ≤ cB * |M| + |M| + |M| + 9 := by
    have := mul_le_mul_of_nonneg_left (show (eLpNorm f 2 volume).toReal ≤ |M| by linarith) hcB0
    linarith
  have hA12 : 4 * ((∑ i : Fin 2, ∫ y, |g [i] y|) + 9) +
      64 * (12 * ((∫ y, euclideanNorm y * |f y|) + 4) + 1) ≤
      4 * (|M| + 9) + 64 * (12 * (|M| + 4) + 1) := by linarith
  refine ⟨ae_integrable_remark428 hΛ hP S he hw hf hf2 hg hm hr x, ?_⟩
  have hmeas := continuous_abs.measurable.comp_aemeasurable
    (aemeasurable_remark428 hΛ hP S he hw hf hf1 hf2 hg hm hr x)
  have h0 := hI0 P hP S e he f g hw hf hf1 hf2 hg hm r hr x
  have hdec := ae_abs_remark428_le hΛ hP S he hw hf hf2 hg hm hr x
  -- The sum of the pieces at the exponent `max s 1`.
  have hD : AEOsBound P (fun a => |(∫ z, heatKernel x r z * (S.corrector e).potential a z) -
      ∫ z, r ^ (-2 : ℝ) * f (r⁻¹ • (x - z)) * (S.corrector e).potential a z|) (max s 1)
      (C₁ * ((∫ y, |f y|) + (∑ i : Fin 2, ∫ y, |g [i] y|) + 9) +
        C₀ * (4 * ((∑ i : Fin 2, ∫ y, |g [i] y|) + 9) +
          64 * (12 * ((∫ y, euclideanNorm y * |f y|) + 4) + 1))) := by
    rcases hΛ.eq_or_lt with h | h
    · refine (h0.of_le_ae hmeas ?_).mono_scale (le_add_of_nonneg_right
        (mul_nonneg hC₀.le (by linarith)))
      filter_upwards [hdec, ae_integral_kernelDiff_mul_heatSmooth_one_eq_zero h.symm hP S hf
        hf1 hr0 x] with a h1 h2
      rwa [h2, abs_zero, add_zero] at h1
    · exact (h0.add (aeOsBound_kernelDiff_heatSmooth_one h hP S he hs1
        (hgb h P hP S e he) hw hf hf1 hg hm hr x).2 hs1).of_le_ae hmeas hdec
  -- Back to the exponent `s`.
  obtain ⟨Y, hXY, hY⟩ := hD.exists_osBound
  refine ((hY.mono_exponent hs0 (le_max_left s 1)).aeOsBound_of_ae_eq hXY).mono_scale
    (mul_le_mul_of_nonneg_left ?_ hκ.le)
  exact add_le_add (mul_le_mul_of_nonneg_left hA0 hC₁.le)
    (mul_le_mul_of_nonneg_left hA12 hC₀.le)

end QSH

end
