import QuantitativeStochasticHomogenization.Ch04.Sec06.Remark428Rough

/-!
# Remark 4.28, (4.169): the integrability, the a.e. measurability and the bound of `I₀`

Armstrong–Kuusi–Mourrat, Section 4.6, Remark 4.28, in `d = 2`, with `g = f_r(x − ·) − Φ_{x,r}`
(`kernelDiff f r x`) and `F_t = Φ(t) ∗ φ_e`. The print takes for granted that the two
convolutions of (4.169) exist and that their difference is a random variable; these are the
first conjunct of the statement and the `AEMeasurable` part of `AEOsBound`.

Filled gap (E-4.28-f; lc-chk2 rulings qa-368 Q2 and qa-368d R1): the printed bound on
t ∈ (0, r²) uses (4.2) at scale √t, valid only for √t ⩾ 1 (AKM 12118-12130, 8250). The piece
t < 1, ∫ g(φ − φ ∗ Φ(1)), is bounded on unit balls B₁(w):
- the Gaussian Poincaré inequality at time 2 around (Φ(2) ∗ φ)(w), with Jensen and
  Φ(s) ∗ 1_{B₁(w)} ⩽ CΦ(2, · − w) for s ∈ (0, 1], gives ∫_{B₁(w)}(φ − Φ(s) ∗ φ)² ⩽
  C∫Φ(2, · − w)|∇φ|², bounded by (4.4) at radius √2;
- then the d = 2 Sobolev inequality W^{1,1} ⊂ L² on unit balls and Lemma A.4 over the centres.

The same estimate, uniform in s, gives the a.s. integrability and the a.e. measurability
(limit s → 0).

* `ae_integrable_kernelDiff_mul_heatSmooth_sub`: `g (F₁ − F₁(x))` is integrable almost surely,
  by (4.133) at radius `1` (`|F₁(z) − F₁(x)| ≤ |z − x| segmentGrad`), (4.2) at radius `1` and
  Lemma A.4 in `z` on `|g(z)||z − x|`; at `Λ = 1`, `∇φ_e = 0` almost surely.
* `ae_integrable_kernelDiff_mul_potential`: `g φ_e = g(φ_e − F₁) + g(F₁ − F₁(x)) + F₁(x) g`.
* `integral_mul_gradHeatIncrement_eq`, `measurable_integral_mul_gradHeatIncrement`:
  `∫ g F_s = ∫ g (F_s − F_{s/2}(0))` (mass zero) is a measurable function of the field.
* `aemeasurable_integral_kernelDiff_mul_potential`: `∫ g φ_e = lim ∫ g F_{sₙ}`, `sₙ → 0`.
* `ae_integrable_remark428`, `aemeasurable_remark428`: the first conjunct and the measurability
  of the difference in (4.169).
* `exists_aeOsBound_smallTimes`: `|I₀| = |∫ g (φ_e − F₁)| ≤ O_s(C A)`,
  `A = ‖f‖_{L¹} + Σⱼ‖∂ⱼf‖_{L¹} + 9`, with `C(s, Λ)` chosen before the law and `f`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace QSH

namespace Remark428

/-! ## The mass-zero identity and the measurable increments -/

section Increment

/-- **The mass-zero identity for the increment**: if `∫ k = 0`, then
`∫ k · gradHeatIncrement ∇u (s/2) s = ∫ k u − ∫ k (u − Φ(s) ∗ u)`. -/
theorem integral_mul_gradHeatIncrement_eq {d : ℕ} {u : Vec d → ℝ} {G : Vec d → Vec d}
    (H : HeatCalculusData u G) {k : Vec d → ℝ} (hk : Integrable k) (hk0 : ∫ z, k z = 0)
    (hku : Integrable (fun z => k z * u z)) {s : ℝ} (hs : 0 < s)
    (hks : Integrable (fun z => k z * (u z - heatSmooth s u z))) :
    ∫ z, k z * gradHeatIncrement G (s / 2) s z =
      (∫ z, k z * u z) - ∫ z, k z * (u z - heatSmooth s u z) := by
  have e : (fun z => k z * gradHeatIncrement G (s / 2) s z) = fun z =>
      (k z * u z - k z * (u z - heatSmooth s u z)) - heatSmooth (s / 2) u 0 * k z := by
    funext z
    rw [← H.heatSmooth_sub_heatSmooth_eq (half_pos hs) (half_lt_self hs) z]
    ring
  have hi : Integrable (fun z => k z * u z - k z * (u z - heatSmooth s u z)) := hku.sub hks
  rw [e, integral_sub hi (hk.const_mul _), integral_sub hku hks, integral_const_mul, hk0,
    mul_zero, sub_zero]

variable {Λ : ℝ} {P : Measure (CoefficientField 2 Λ)} {e : Vec 2}

/-- `a ↦ ∫ k · gradHeatIncrement ∇φ_e(a) t₀ t` is measurable for a measurable `k`. -/
theorem measurable_integral_mul_gradHeatIncrement (φ : Corrector P e) {k : Vec 2 → ℝ}
    (hk : StronglyMeasurable k) (t₀ t : ℝ) :
    Measurable (fun a => ∫ z, k z * gradHeatIncrement (φ.grad a) t₀ t z) := by
  have hM := measurable_gradHeatIncrement φ.measurable_grad t₀ t
  have h : StronglyMeasurable (Function.uncurry fun (a : CoefficientField 2 Λ) (z : Vec 2) =>
      k z * gradHeatIncrement (φ.grad a) t₀ t z) :=
    ((hk.measurable.comp measurable_snd).mul hM).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume)).measurable

end Increment

/-! ## The almost sure integrability -/

section Integrability

variable {Λ : ℝ} {P : Measure (CoefficientField 2 Λ)} {e : Vec 2}

/-- **`g (F₁ − F₁(x))` is integrable almost surely**: (4.133) at radius `1` gives
`|F₁(z) − F₁(x)| ≤ |z − x| ∫₀¹ |∇φ_e ∗ Φ₁(τz + (1 − τ)x)| dτ`; (4.2) at radius `1` and Lemma A.4
in `z` with the weight `|z − x||g(z)| + Φ(1, z − x)` (integrable by `∫ |z||f| < ∞`) make the
right side integrable against `|g|`. At `Λ = 1`, `∇φ_e = 0` almost surely. -/
theorem ae_integrable_kernelDiff_mul_heatSmooth_sub (hΛ : 1 ≤ Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (he : euclideanNorm e < 1) {f : Vec 2 → ℝ} (hf : Integrable f)
    (hm : Integrable (fun y => euclideanNorm y * |f y|)) {r : ℝ} (hr : 0 < r) (x : Vec 2) :
    ∀ᵐ a ∂P, Integrable (fun z => kernelDiff f r x z *
      (heatSmooth 1 ((S.corrector e).potential a) z -
        heatSmooth 1 ((S.corrector e).potential a) x)) := by
  have := hP.1
  set φ := S.corrector e with hφ
  set kd := kernelDiff f r x with hkd
  have hkdm : AEStronglyMeasurable kd volume := (integrable_kernelDiff hf hr x).aestronglyMeasurable
  set k := hkdm.mk kd with hk
  have hkm : StronglyMeasurable k := hkdm.stronglyMeasurable_mk
  set θ₀ : Vec 2 → ℝ := fun z => euclideanNorm (z - x) * |k z| + heatKernel x 1 z with hθ₀
  have hθ₀m : Measurable θ₀ :=
    ((measurable_euclideanNorm.comp (measurable_id.sub measurable_const)).mul
      (continuous_abs.measurable.comp hkm.measurable)).add (measurable_heatKernel x 1)
  have hθ₀pos : ∀ z, 0 < θ₀ z := fun z =>
    add_pos_of_nonneg_of_pos (mul_nonneg (euclideanNorm_nonneg _) (abs_nonneg _))
      (heatKernel_pos x one_pos z)
  have hθ₀i : Integrable θ₀ := by
    refine Integrable.add ?_ (integrable_heatKernel x one_pos)
    refine (integral_moment_kernelDiff_le hf hm hr x).1.congr ?_
    filter_upwards [hkdm.ae_eq_mk] with z hz
    rw [show kernelDiff f r x z = k z from hz]
  -- Almost surely the segment term is integrable against `θ₀`.
  have hint : ∀ᵐ a ∂P, Integrable (fun z => θ₀ z * φ.segmentGrad 1 x z a) := by
    rcases hΛ.eq_or_lt with h | h
    · subst h
      filter_upwards [φ.ae_grad_eq_zero_of_unit_ellipticity le_rfl] with a ha
      have h0 : ∀ z, φ.segmentGrad 1 x z a = 0 := fun z => by
        have hz : ∀ p : Vec 2, ∫ y, heatKernel p 1 y • φ.grad a y = 0 := fun p => by
          rw [integral_congr_ae (g := fun _ => (0 : Vec 2)) (by
            filter_upwards [ha] with y hy
            rw [hy, smul_zero]), integral_zero]
        simp [Corrector.segmentGrad, hz, euclideanNorm, euclideanSq, dot]
      simp only [h0, mul_zero]
      exact integrable_zero _ _ _
    · obtain ⟨C, hC, hgrad⟩ := theorem_4_1_gradient (d := 2) le_rfl h (s := 1) one_pos
        one_lt_two
      have hb : ∀ p : Vec 2, OsBound P
          (fun a => euclideanNorm (∫ y, heatKernel p 1 y • φ.grad a y)) 1 C := fun p => by
        have h1 := (hgrad P hP S e he p 1 le_rfl).2
        rw [Real.one_rpow, mul_one] at h1
        exact h1.osBound_of_measurable (measurable_euclideanNorm_integral_heatKernel_grad φ p 1)
      have hseg := φ.osBound_segmentGrad le_rfl hb x
      have hXm : Measurable (Function.uncurry fun (z : Vec 2) (a : CoefficientField 2 Λ) =>
          θ₀ z * φ.segmentGrad 1 x z a) :=
        (hθ₀m.comp measurable_fst).mul (φ.measurable_segmentGrad 1 x)
      have hX0 : ∀ z a, 0 ≤ θ₀ z * φ.segmentGrad 1 x z a := fun z a =>
        mul_nonneg (hθ₀pos z).le (φ.segmentGrad_nonneg 1 x z a)
      have hθpos : 0 < ∫ z, θ₀ z * C := by
        rw [integral_mul_const]
        refine mul_pos ?_ hC
        have hmi : Integrable (fun z => euclideanNorm (z - x) * |k z|) := by
          refine (integral_moment_kernelDiff_le hf hm hr x).1.congr ?_
          filter_upwards [hkdm.ae_eq_mk] with z hz
          rw [show kernelDiff f r x z = k z from hz]
        have e1 : ∫ z, θ₀ z = (∫ z, euclideanNorm (z - x) * |k z|) + 1 := by
          simp only [hθ₀]
          rw [integral_add hmi (integrable_heatKernel x one_pos), integral_heatKernel x one_pos]
        rw [e1]
        exact add_pos_of_nonneg_of_pos (integral_nonneg fun z =>
          mul_nonneg (euclideanNorm_nonneg _) (abs_nonneg _)) one_pos
      exact (osBound_integral le_rfl hXm hX0 (hθ₀m.mul_const C) (hθ₀i.mul_const C) hθpos
        fun z => (hseg z).const_mul (hθ₀pos z)).1
  filter_upwards [hint, φ.ae_heatCalculusData hΛ] with a ha H
  have hc := (H.differentiable_heatSmooth one_pos).continuous
  refine ha.mono' (hkdm.mul (hc.sub continuous_const).aestronglyMeasurable) ?_
  filter_upwards [hkdm.ae_eq_mk] with z hz
  have h1 := H.abs_heatAverage_sub_le one_pos x z
  rw [integral_heatKernel_mul_eq_heatSmooth, integral_heatKernel_mul_eq_heatSmooth, one_pow] at h1
  have h2 : |heatSmooth 1 (φ.potential a) z - heatSmooth 1 (φ.potential a) x| ≤
      euclideanNorm (z - x) * φ.segmentGrad 1 x z a := h1
  have hs0 := φ.segmentGrad_nonneg 1 x z a
  rw [Real.norm_eq_abs, abs_mul, hz]
  calc |k z| * |heatSmooth 1 (φ.potential a) z - heatSmooth 1 (φ.potential a) x|
      ≤ |k z| * (euclideanNorm (z - x) * φ.segmentGrad 1 x z a) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ ≤ θ₀ z * φ.segmentGrad 1 x z a := by
        simp only [hθ₀]
        nlinarith [heatKernel_nonneg x 1 z, mul_nonneg (heatKernel_nonneg x 1 z) hs0]

/-- **`g φ_e` is integrable almost surely**, with the finite majorant over the centres and the
integrability of `g (φ_e − F_t)` for `t ∈ (0, 1]` (`exists_osBound_rough` at `s = 1`):
`g φ_e = g (φ_e − F₁) + g (F₁ − F₁(x)) + F₁(x) g`. -/
theorem ae_integrable_kernelDiff_mul_potential (hΛ : 1 ≤ Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (he : euclideanNorm e < 1) {f : Vec 2 → ℝ}
    {g : List (Fin 2) → Vec 2 → ℝ} (hw : HasWeakGradient univ f (fun y i => g [i] y))
    (hf : Integrable f) (hf2 : MemLp f 2 volume) (hg : ∀ i : Fin 2, Integrable (g [i]))
    (hm : Integrable (fun y => euclideanNorm y * |f y|)) {r : ℝ} (hr : 1 ≤ r) (x : Vec 2) :
    ∀ᵐ a ∂P, Integrable (fun z => kernelDiff f r x z * (S.corrector e).potential a z) ∧
      (∫⁻ w, eLpNorm (kernelDiff f r x) 2 (volume.restrict (ball w 1)) *
          ENNReal.ofReal (Real.sqrt (roughConst * gaussEnergy ((S.corrector e).grad a) w)) ≠ ⊤) ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → Integrable (fun z => kernelDiff f r x z *
        ((S.corrector e).potential a z - heatSmooth t ((S.corrector e).potential a) z)) := by
  have := hP.1
  have hr0 : 0 < r := by linarith
  obtain ⟨c, -, hE⟩ := exists_osBound_sqrt_gaussEnergy hΛ le_rfl one_lt_two
  obtain ⟨Z, -, hZ⟩ := exists_osBound_rough hΛ (S.corrector e) le_rfl (hE P hP S e he) hw hf hf2
    hg hr x
  filter_upwards [hZ, ae_integrable_kernelDiff_mul_heatSmooth_sub hΛ hP S he hf hm hr0 x]
    with a ha hb
  refine ⟨?_, ha.1, fun t ht ht1 => (ha.2 t ht ht1).1⟩
  have hsum := ((ha.2 1 one_pos le_rfl).1.add hb).add
    ((integrable_kernelDiff hf hr0 x).const_mul
      (heatSmooth 1 ((S.corrector e).potential a) x))
  refine hsum.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  ring

end Integrability

/-! ## The a.e. measurability -/

section Measurability

variable {Λ : ℝ} {P : Measure (CoefficientField 2 Λ)} {e : Vec 2}

/-- **`a ↦ ∫ g φ_e` is almost everywhere measurable**: with `sₙ = 1/(n + 1)`, almost surely
`∫ g F_{sₙ} = ∫ g · gradHeatIncrement ∇φ_e (sₙ/2) sₙ` (mass zero), a measurable function of the
field, and `|∫ g φ_e − ∫ g F_{sₙ}| ≤ ∫ |g||φ_e − F_{sₙ}| → 0`
(`tendsto_lintegral_mul_sub_heatSmooth`, dominated convergence over the centres). -/
theorem aemeasurable_integral_kernelDiff_mul_potential (hΛ : 1 ≤ Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (he : euclideanNorm e < 1) {f : Vec 2 → ℝ}
    {g : List (Fin 2) → Vec 2 → ℝ} (hw : HasWeakGradient univ f (fun y i => g [i] y))
    (hf : Integrable f) (hf1 : ∫ y, f y = 1) (hf2 : MemLp f 2 volume)
    (hg : ∀ i : Fin 2, Integrable (g [i])) (hm : Integrable (fun y => euclideanNorm y * |f y|))
    {r : ℝ} (hr : 1 ≤ r) (x : Vec 2) :
    AEMeasurable (fun a => ∫ z, kernelDiff f r x z * (S.corrector e).potential a z) P := by
  have hr0 : 0 < r := by linarith
  set φ := S.corrector e with hφ
  set kd := kernelDiff f r x with hkd
  have hkdi := integrable_kernelDiff hf hr0 x
  have hkdm : AEStronglyMeasurable kd volume := hkdi.aestronglyMeasurable
  have hk0 := integral_kernelDiff hf hf1 hr0 x
  set s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hs
  have hs0 : ∀ n, 0 < s n := fun n => by simp only [hs]; positivity
  have hs1 : ∀ n, s n ≤ 1 := fun n => by
    simp only [hs]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hst : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set M : ℕ → CoefficientField 2 Λ → ℝ := fun n a =>
    ∫ z, hkdm.mk kd z * gradHeatIncrement (φ.grad a) (s n / 2) (s n) z with hM
  have hMm : ∀ n, AEMeasurable (M n) P := fun n =>
    (measurable_integral_mul_gradHeatIncrement φ hkdm.stronglyMeasurable_mk _ _).aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae' hMm ?_
  filter_upwards [ae_integrable_kernelDiff_mul_potential hΛ hP S he hw hf hf2 hg hm hr x,
    φ.ae_heatCalculusData hΛ, φ.locally_square_integrable,
    ae_integrable_heatKernel_mul_euclideanSq_correctorGrad hΛ φ] with a ha H hloc hEa
  obtain ⟨hkφ, hfin, hkt⟩ := ha
  have hMe : ∀ n, M n a = (∫ z, kd z * φ.potential a z) -
      ∫ z, kd z * (φ.potential a z - heatSmooth (s n) (φ.potential a) z) := fun n => by
    rw [← integral_mul_gradHeatIncrement_eq H hkdi hk0 hkφ (hs0 n) (hkt _ (hs0 n) (hs1 n))]
    refine integral_congr_ae ?_
    filter_upwards [hkdm.ae_eq_mk] with z hz
    rw [show kernelDiff f r x z = hkdm.mk kd z from hz]
  have hGm : Measurable (φ.grad a) :=
    φ.measurable_grad.comp (measurable_const.prodMk measurable_id)
  have hL := tendsto_lintegral_mul_sub_heatSmooth H (fun R hR => (hloc R hR).2) hGm
    (fun w => hEa w _ (Real.sqrt_pos.2 two_pos)) hkdm (memLp_kernelDiff hf hf2 hr0 x) hfin hs0
    hs1 hst
  have hT : Tendsto (fun n => ∫ z, kd z * (φ.potential a z - heatSmooth (s n) (φ.potential a) z))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL)
    have hdm : AEStronglyMeasurable (fun z => kd z *
        (φ.potential a z - heatSmooth (s n) (φ.potential a) z)) volume :=
      (hkt _ (hs0 n) (hs1 n)).aestronglyMeasurable
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    rw [integral_norm_eq_lintegral_enorm hdm]
    simp only [enorm_mul, Function.comp_apply]
  simp only [hMe]
  simpa using tendsto_const_nhds.sub hT

/-- **The first conjunct of (4.169)**: almost surely `Φ_{x,r} φ_e` and `f_r(x − ·) φ_e` are
integrable (`f_r(x − ·) = g + Φ_{x,r}`). -/
theorem ae_integrable_remark428 (hΛ : 1 ≤ Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (he : euclideanNorm e < 1) {f : Vec 2 → ℝ}
    {g : List (Fin 2) → Vec 2 → ℝ} (hw : HasWeakGradient univ f (fun y i => g [i] y))
    (hf : Integrable f) (hf2 : MemLp f 2 volume) (hg : ∀ i : Fin 2, Integrable (g [i]))
    (hm : Integrable (fun y => euclideanNorm y * |f y|)) {r : ℝ} (hr : 1 ≤ r) (x : Vec 2) :
    ∀ᵐ a ∂P, Integrable (fun z => heatKernel x r z * (S.corrector e).potential a z) volume ∧
      Integrable (fun z => r ^ (-2 : ℝ) * f (r⁻¹ • (x - z)) * (S.corrector e).potential a z)
        volume := by
  have hr0 : 0 < r := by linarith
  filter_upwards [ae_integrable_kernelDiff_mul_potential hΛ hP S he hw hf hf2 hg hm hr x,
    (S.corrector e).ae_heatCalculusData hΛ] with a ha H
  have h2 := H.integrable_heatKernel_mul x hr0
  refine ⟨h2, (ha.1.add h2).congr (Eventually.of_forall fun z => ?_)⟩
  simp only [Pi.add_apply, kernelDiff, rescaledKernel]
  ring

/-- **The difference in (4.169) is almost everywhere measurable**: almost surely it is
`−∫ g φ_e` (`aemeasurable_integral_kernelDiff_mul_potential`). -/
theorem aemeasurable_remark428 (hΛ : 1 ≤ Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (he : euclideanNorm e < 1) {f : Vec 2 → ℝ}
    {g : List (Fin 2) → Vec 2 → ℝ} (hw : HasWeakGradient univ f (fun y i => g [i] y))
    (hf : Integrable f) (hf1 : ∫ y, f y = 1) (hf2 : MemLp f 2 volume)
    (hg : ∀ i : Fin 2, Integrable (g [i])) (hm : Integrable (fun y => euclideanNorm y * |f y|))
    {r : ℝ} (hr : 1 ≤ r) (x : Vec 2) :
    AEMeasurable (fun a => (∫ z, heatKernel x r z * (S.corrector e).potential a z) -
      ∫ z, r ^ (-2 : ℝ) * f (r⁻¹ • (x - z)) * (S.corrector e).potential a z) P := by
  have hr0 : 0 < r := by linarith
  refine (aemeasurable_integral_kernelDiff_mul_potential hΛ hP S he hw hf hf1 hf2 hg hm hr
    x).neg.congr ?_
  filter_upwards [ae_integrable_kernelDiff_mul_potential hΛ hP S he hw hf hf2 hg hm hr x,
    (S.corrector e).ae_heatCalculusData hΛ] with a ha H
  have h2 := H.integrable_heatKernel_mul x hr0
  have e1 : (fun z => r ^ (-2 : ℝ) * f (r⁻¹ • (x - z)) * (S.corrector e).potential a z) =
      fun z => kernelDiff f r x z * (S.corrector e).potential a z +
        heatKernel x r z * (S.corrector e).potential a z := by
    funext z
    simp only [kernelDiff, rescaledKernel]
    ring
  simp only [Pi.neg_apply]
  rw [e1, integral_add ha.1 h2]
  ring

end Measurability

/-! ## `I₀` with a constant chosen before the law -/

section SmallTimes

variable {Λ : ℝ}

theorem roughKernelConst_pos : 0 < roughKernelConst := by
  have hV : 0 < (volume (ball (0 : Vec 2) 1)).toReal :=
    ENNReal.toReal_pos (volume_ball_pos 0 one_pos).ne' (volume_ball_ne_top' 0 1)
  exact mul_pos (mul_pos (inv_pos.mpr hV) (Real.sqrt_pos.2 roughConst_pos))
    (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg one_pos)

/-- **`I₀ = ∫ g (φ_e − F₁)` with a constant chosen before the law and `f`** (filled gap E-4.28-f,
rulings qa-368 Q2 and qa-368d R1): for `s ∈ (0, 2)` there is `C(s, Λ)` with
`|∫ g (φ_e − φ_e ∗ Φ(1))| ≤ O_s(C (‖f‖_{L¹} + Σⱼ‖∂ⱼf‖_{L¹} + 9))` for every admissible law, `S`,
`e ∈ B₁`, `f`, `r ≥ 1` and `x`: `exists_osBound_rough` at `t = 1` and the exponent `max s 1`,
with (4.4) at radius `√2` (`exists_osBound_sqrt_gaussEnergy`), then `mono_exponent`. -/
theorem exists_aeOsBound_smallTimes (hΛ : 1 ≤ Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
      ∀ (f : Vec 2 → ℝ) (g : List (Fin 2) → Vec 2 → ℝ),
      HasWeakGradient univ f (fun y i => g [i] y) → Integrable f → ∫ y, f y = 1 →
      MemLp f 2 volume → (∀ i : Fin 2, Integrable (g [i])) →
      Integrable (fun y => euclideanNorm y * |f y|) →
      ∀ r : ℝ, 1 ≤ r → ∀ x : Vec 2,
        AEOsBound P (fun a => |∫ z, kernelDiff f r x z * ((S.corrector e).potential a z -
            heatSmooth 1 ((S.corrector e).potential a) z)|) s
          (C * ((∫ y, |f y|) + (∑ i : Fin 2, ∫ y, |g [i] y|) + 9)) := by
  obtain ⟨c, hc, hE⟩ := exists_osBound_sqrt_gaussEnergy hΛ (le_max_right s 1)
    (max_lt hs2 one_lt_two)
  refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * (roughKernelConst * c),
    mul_pos (Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _)
      (mul_pos roughKernelConst_pos hc),
    fun P hP S e he f g hw hf hf1 hf2 hg hm r hr x => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  set φ := S.corrector e with hφ
  set kd := kernelDiff f r x with hkd
  have hkdi := integrable_kernelDiff hf hr0 x
  have hkdm : AEStronglyMeasurable kd volume := hkdi.aestronglyMeasurable
  obtain ⟨Z, hZ, hZae⟩ := exists_osBound_rough hΛ φ (le_max_right s 1) (hE P hP S e he) hw hf
    hf2 hg hr x
  have hZs := (hZ.mono_exponent hs0 (le_max_left s 1)).aeOsBound_of_ae_eq (EventuallyEq.refl _ _)
  -- Measurability: `∫ g (φ_e − F₁) = ∫ g φ_e − ∫ g · gradHeatIncrement ∇φ_e (1/2) 1`.
  have hmeas : AEMeasurable (fun a => |∫ z, kd z * (φ.potential a z -
      heatSmooth 1 (φ.potential a) z)|) P := by
    have h1 := aemeasurable_integral_kernelDiff_mul_potential hΛ hP S he hw hf hf1 hf2 hg hm hr x
    have h2 := (measurable_integral_mul_gradHeatIncrement φ hkdm.stronglyMeasurable_mk (1 / 2)
      1).aemeasurable (μ := P)
    refine continuous_abs.measurable.comp_aemeasurable ((h1.sub h2).congr ?_)
    filter_upwards [ae_integrable_kernelDiff_mul_potential hΛ hP S he hw hf hf2 hg hm hr x,
      φ.ae_heatCalculusData hΛ] with a ha H
    have h := integral_mul_gradHeatIncrement_eq H hkdi (integral_kernelDiff hf hf1 hr0 x) ha.1
      one_pos (ha.2.2 1 one_pos le_rfl)
    have h' : ∫ z, hkdm.mk kd z * gradHeatIncrement (φ.grad a) (1 / 2) 1 z =
        ∫ z, kd z * gradHeatIncrement (φ.grad a) (1 / 2) 1 z := by
      refine integral_congr_ae ?_
      filter_upwards [hkdm.ae_eq_mk] with z hz
      rw [hz]
    simp only [Pi.sub_apply]
    rw [h', h]
    ring
  refine (hZs.of_le_ae hmeas ?_).mono_scale (le_of_eq (by ring))
  filter_upwards [hZae] with a ha
  exact abs_integral_le_integral_abs.trans (ha.2 1 one_pos le_rfl).2

end SmallTimes

end Remark428

end QSH

end
