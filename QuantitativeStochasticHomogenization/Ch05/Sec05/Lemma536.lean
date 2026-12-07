import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536Split

/-!
# Lemma 5.36, corrected and rescaled

Armstrong–Kuusi–Mourrat, Section 5.5, Lemma 5.36, in the corrected form of the ruling on
Chapter 5 (item 1, last section (b): the fill (4.128), `s < 2`, the book's `κ`).

`lemma_5_36`: on the almost sure event of the split (`Lemma536Event`) and where
`(1 + ‖x‖)^{-(d+1)} N(x)` is integrable (almost surely, since `E N(x) ≤ C`),
`|pairing| ≤ ∫ |∇ψ(x)| N(x) H_r(x) dx` (`Lemma536Event.abs_lemma536Pairing_le`); the integrand is
`O_s(C r^{-d/2-κ})` at every centre (`lemma536_centre`), and Lemma A.4 with the measure
`|∇ψ| dx` (`osBound_integral`, `osBound_integral_of_lt_one`) integrates the bound.

`lemma_5_36_rescaled`: `lemma_5_36` at the scale `r^η` for `ψ = h(·/r)`, with
`∫ |∇ψ| = r^{d-1} ∫ |∇h|`.
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## Lemma A.4 for every exponent -/

/-- The constant of Lemma A.4: `1` for `s ≥ 1`, `(1 + (1 - s)/(s log 2))^{1/s}` for `s < 1`. -/
def lemma536IntegralConstant (s : ℝ) : ℝ :=
  if 1 ≤ s then 1 else (1 + (1 - s) / (s * Real.log 2)) ^ s⁻¹

theorem lemma536IntegralConstant_pos {s : ℝ} (hs0 : 0 < s) : 0 < lemma536IntegralConstant s := by
  unfold lemma536IntegralConstant
  split_ifs with hs1
  · exact one_pos
  · have : 0 < (1 - s) / (s * Real.log 2) :=
      div_pos (by linarith) (mul_pos hs0 (Real.log_pos one_lt_two))
    positivity

/-- **Lemma A.4 for every `s > 0`.** -/
theorem osBound_integral_lemma536 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {X : E → Ω → ℝ} {θ : E → ℝ} {s : ℝ} (hXm : Measurable (Function.uncurry X))
    (hX0 : ∀ x ω, 0 ≤ X x ω) (hθm : Measurable θ) (hθi : Integrable θ μ)
    (hθ : 0 < ∫ x, θ x ∂μ) (hX : ∀ x, OsBound P (X x) s (θ x)) :
    OsBound P (fun ω => ∫ x, X x ω ∂μ) s (lemma536IntegralConstant s * ∫ x, θ x ∂μ) := by
  unfold lemma536IntegralConstant
  split_ifs with hs1
  · rw [one_mul]
    exact (osBound_integral hs1 hXm hX0 hθm hθi hθ hX).2
  · exact (osBound_integral_of_lt_one (lt_of_not_ge hs1) hXm hX0 hθm hθi hθ hX).2

/-- **Lemma A.4 against the measure `G dx`**, `G ≥ 0` integrable with `∫ G > 0`:
`∫ G(x) X(x) dx ≤ O_s(c_s θ ∫ G)` if `X(x) ≤ O_s(θ)` for every `x`. -/
theorem osBound_integral_mul_lemma536 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Vec d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G) (hGp : 0 < ∫ x, G x) {X : Vec d → Ω → ℝ}
    (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ x ω, 0 ≤ X x ω) {s θ : ℝ} (hθ : 0 < θ)
    (hX : ∀ x, OsBound P (X x) s θ) :
    OsBound P (fun ω => ∫ x, G x * X x ω) s (lemma536IntegralConstant s * (θ * ∫ x, G x)) := by
  have hμuniv : (volume.withDensity fun x => ((G x).toNNReal : ℝ≥0∞)) Set.univ =
      ENNReal.ofReal (∫ x, G x) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall hG0)]
    rfl
  have : IsFiniteMeasure (volume.withDensity fun x => ((G x).toNNReal : ℝ≥0∞)) :=
    ⟨by rw [hμuniv]; exact ENNReal.ofReal_lt_top⟩
  have hθint : ∫ _x, θ ∂(volume.withDensity fun x => ((G x).toNNReal : ℝ≥0∞)) =
      θ * ∫ x, G x := by
    rw [integral_const, smul_eq_mul, measureReal_def, hμuniv,
      ENNReal.toReal_ofReal (integral_nonneg hG0)]
    ring
  have hθpos : 0 < ∫ _x, θ ∂(volume.withDensity fun x => ((G x).toNNReal : ℝ≥0∞)) := by
    rw [hθint]
    positivity
  have h := osBound_integral_lemma536 hXm hX0 measurable_const (integrable_const _) hθpos hX
  rw [hθint] at h
  have hXμ : ∀ ω, ∫ x, X x ω ∂(volume.withDensity fun x => ((G x).toNNReal : ℝ≥0∞)) =
      ∫ x, G x * X x ω := fun ω => by
    rw [integral_withDensity_eq_integral_smul hGm.real_toNNReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hG0 x)]
  simpa only [hXμ] using h

/-! ## Measurability -/

theorem measurable_lemma536Weight : Measurable (lemma536Weight (d := d)) := by
  unfold lemma536Weight
  exact (continuous_const.add continuous_norm).measurable.pow_const _

/-- Almost surely, `(1 + ‖x‖)^{-(d+1)} N(x)` is integrable: `E ∫ (1 + ‖x‖)^{-(d+1)} N(x) dx < ∞`. -/
theorem ae_integrable_lemma536Weight_mul_normVersion (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    {e : Vec d} (he : euclideanNorm e < 1) {r : ℝ} (hr : 1 ≤ r) :
    ∀ᵐ a ∂P, Integrable fun x => lemma536Weight x * lemma536NormVersion S e r x a := by
  obtain ⟨CN, -, hmom⟩ := lemma536Norm_lintegral_le hd hΛ
  have hr0 : 0 < r := by linarith
  have := hP.1
  have hNm := measurable_lemma536NormVersion_uncurry S e r
  have hm : Measurable fun p : CoefficientField d Λ × Vec d =>
      ENNReal.ofReal (lemma536Weight p.2 * lemma536NormVersion S e r p.2 p.1) :=
    ENNReal.measurable_ofReal.comp ((measurable_lemma536Weight.comp measurable_snd).mul hNm)
  have hev := ae_lemma536Event S e hd hΛ hP
  have hbd : ∀ x, ∫⁻ a, ENNReal.ofReal (lemma536NormVersion S e r x a) ∂P ≤ ENNReal.ofReal CN :=
    fun x => by
      refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hmom P hP S e he x r hr)
      filter_upwards [hev] with a ha
      rw [ha.normVersion_eq hr0 x]
  have hlt : ∫⁻ a, (∫⁻ x, ENNReal.ofReal (lemma536Weight x * lemma536NormVersion S e r x a)) ∂P
      ≠ ⊤ := by
    have hswap : ∫⁻ a, (∫⁻ x, ENNReal.ofReal (lemma536Weight x *
        lemma536NormVersion S e r x a)) ∂P = ∫⁻ x, (∫⁻ a, ENNReal.ofReal (lemma536Weight x *
        lemma536NormVersion S e r x a) ∂P) :=
      lintegral_lintegral_swap hm.aemeasurable
    rw [hswap]
    refine (lt_of_le_of_lt
      (b := ∫⁻ x : Vec d, ENNReal.ofReal (lemma536Weight x) * ENNReal.ofReal CN) ?_ ?_).ne
    · refine lintegral_mono fun x => ?_
      have hw := (lemma536Weight_pos x).le
      simp only [ENNReal.ofReal_mul hw]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      gcongr
      exact hbd x
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top integrable_lemma536Weight.lintegral_lt_top ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hm.lintegral_prod_right' hlt] with a ha
  refine ⟨(measurable_lemma536Weight.mul
    (hNm.comp measurable_prodMk_left)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal ?_).mpr ha⟩
  exact Eventually.of_forall fun x => mul_nonneg (lemma536Weight_pos x).le (Real.sqrt_nonneg _)

/-- The pairing of (5.130) is almost surely measurable. -/
theorem aemeasurable_lemma536Pairing (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    (e : Vec d) {r : ℝ} (hr : 0 < r) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    AEMeasurable (lemma536Pairing S e r ψ) P := by
  have hgc := continuous_gradient_of_contDiff hψ
  have hm : Measurable fun w : CoefficientField d Λ × Vec d => dot (gradient ψ w.2)
      ((S.homogenized + coarsenedCoefficientVersion S S.homogenized w.2 r w.1).mulVec
        (lemma536AverageVersion S e r w.2 w.1)) := by
    have h1 := (measurable_mulVec_version_uncurry S e r S.homogenized)
    have h2 : Measurable fun w : CoefficientField d Λ × Vec d => gradient ψ w.2 :=
      hgc.measurable.comp measurable_snd
    simp only [dot]
    exact Finset.measurable_fun_sum _ fun k _ =>
      (measurable_pi_iff.mp h2 k).mul (measurable_pi_iff.mp h1 k)
  refine ⟨_, (hm.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable, ?_⟩
  filter_upwards [ae_lemma536Event S e hd hΛ hP] with a ha
  exact ha.lemma536Pairing_eq hr ψ

/-! ## Lemma 5.36 -/

/-- **Lemma 5.36, corrected** (ruling R3, item 1): for `s ∈ (0, 2)` there is `C(s, d, Λ)` such that,
for every law, every `S`, `e ∈ B₁`, `r ≥ 1` and `ψ ∈ C¹(ℝ^d)` with the bounds (5.129) for
`|x| ≥ 1` (nothing near `0`) and `∇ψ ≢ 0`,
`|∫ ∇ψ·(ā + b_r)[e + ∇(φ_e ∗ Φ_r)]| ≤ O_s(C ‖∇ψ‖_{L¹} r^{-d/2-κ})`, `κ = min(d/2, d(2-s)/(4s))`.

Proof (the book's, with the fills of R3): the pairing is at most
`|∫ ∇(ψ ∗ Φ_r)·a(e + ∇φ_e)| + ∫ |∇ψ(x)| N(x) H_r(x) dx`, `N(x) = ‖e + ∇φ_e‖_{L²(Φ_{x,r})}`.
The first term vanishes almost surely ((5.133): the cut-off `χ(·/R)` and a dyadic sum over
`|x| > 2R`, with `E|e + ∇φ_e|² < ∞` only). For the second, (5.131) at `s' = (s+2)/2`
(`lemma_5_24`) and Lemma A.3 (i) give `H_r ≤ O_s(C r^{-d/2-κ})`; and
`N ≤ √2 Λ + ‖∇v_x - (e + ∇φ_e)‖`
with `v_x` the maximizer of `J₁(Φ_{x,r}, -e, 0)` (`∫ Φ |∇v_x|² ≤ 2J₁ ≤ 2Λ`), where the last norm
is `O_{s'}(C r^{-d/2})` by (4.128) (`maximizer_distance_corrector_l41`); so
`N H_r ≤ √2Λ H_r + D H_r^λ C^{1-λ}` with `λ = (2-s)/(2+s)`, and Lemma A.3 (ii) gives
`N H_r ≤ O_s(C r^{-d/2-κ})`. Lemma A.4 integrates against `|∇ψ|`. No (4.4) is used. -/
theorem lemma_5_36 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 → ∀ r : ℝ, 1 ≤ r →
      ∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ → (∃ K : ℝ, DecaysAtInfinity ψ K) →
        0 < ∫ x, euclideanNorm (gradient ψ x) →
        AEOsBound P (fun a => |lemma536Pairing S e r ψ a|) s
          (C * (∫ x, euclideanNorm (gradient ψ x)) *
            r ^ (-(d : ℝ) / 2 - lemma536Kappa d s)) := by
  obtain ⟨C₂, hC₂, hcentre⟩ := lemma536_centre hd hΛ hs0 hs2
  obtain ⟨Cb, -, hb⟩ := coarseFluxDefect_le_const hd hΛ
  have hcs := lemma536IntegralConstant_pos hs0
  refine ⟨lemma536IntegralConstant s * C₂, mul_pos hcs hC₂,
    fun P hP S e he r hr ψ hψ ⟨K, hK⟩ hψ0 => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  have hρ0 : 0 < r ^ (-(d : ℝ) / 2 - lemma536Kappa d s) := Real.rpow_pos_of_pos hr0 _
  have hGc : Continuous fun x => euclideanNorm (gradient ψ x) :=
    (Real.continuous_sqrt.comp (by unfold euclideanSq dot; fun_prop)).comp
      (continuous_gradient_of_contDiff hψ)
  have hGi : Integrable fun x => euclideanNorm (gradient ψ x) :=
    Integrable.of_integral_ne_zero hψ0.ne'
  -- the versions of `N(x) H_r(x)` at every centre
  have hN := measurable_lemma536NormVersion_uncurry S e r
  have hH := measurable_coarseFluxDefectVersion_uncurry S S.homogenized r
  have hXm' : Measurable fun p : Vec d × CoefficientField d Λ =>
      lemma536NormVersion S e r p.1 p.2 * coarseFluxDefectVersion S S.homogenized p.1 r p.2 :=
    by simpa only [Function.comp_def, Pi.mul_apply, Prod.fst_swap, Prod.snd_swap] using
      (hN.mul hH).comp measurable_swap
  have hXm : Measurable (Function.uncurry fun x a =>
      lemma536NormVersion S e r x a * coarseFluxDefectVersion S S.homogenized x r a) := hXm'
  have hev := ae_lemma536Event S e hd hΛ hP
  have hXb : ∀ x, OsBound P (fun a =>
      lemma536NormVersion S e r x a * coarseFluxDefectVersion S S.homogenized x r a) s
      (C₂ * r ^ (-(d : ℝ) / 2 - lemma536Kappa d s)) := fun x => by
    obtain ⟨Y, hY, hYb⟩ := (hcentre P hP S e he x r hr).exists_osBound
    have h2 : (fun a => lemma536NormVersion S e r x a *
        coarseFluxDefectVersion S S.homogenized x r a) =ᵐ[P] Y := by
      filter_upwards [hev, hY] with a ha hya
      rw [ha.normVersion_eq hr0 x, ← ha.coarseFluxDefect_eq hr0 S.homogenized x]
      exact hya
    obtain ⟨-, hs, hθ, hint⟩ := hYb.aeOsBound_of_ae_eq h2
    refine ⟨?_, hs, hθ, hint⟩
    simpa only [Function.comp_def] using hXm'.comp (measurable_prodMk_left (x := x))
  -- Lemma A.4 against `|∇ψ| dx`
  have hA4 := osBound_integral_mul_lemma536 hGc.measurable (fun x => Real.sqrt_nonneg _) hGi
    hψ0 hXm (fun x a => mul_nonneg (Real.sqrt_nonneg _)
      (coarseFluxDefectVersion_nonneg S S.homogenized x r a)) (mul_pos hC₂ hρ0) hXb
  -- the pairing is bounded by the integral
  have hle : ∀ᵐ a ∂P, |lemma536Pairing S e r ψ a| ≤ ∫ x, euclideanNorm (gradient ψ x) *
      (lemma536NormVersion S e r x a * coarseFluxDefectVersion S S.homogenized x r a) := by
    filter_upwards [hev, ae_integrable_lemma536Weight_mul_normVersion hd hΛ hP S he hr]
      with a ha hNa
    exact ha.abs_lemma536Pairing_le hΛ hr0 hψ hK (fun x => (hb P hP S a x r hr).2) hNa
  refine ((hA4.aeOsBound_of_ae_eq EventuallyEq.rfl).of_le_ae
    (aemeasurable_lemma536Pairing hd hΛ hP S e hr0 hψ).abs hle).mono_scale (le_of_eq ?_)
  ring

/-- **Lemma 5.36 in the proof of Theorem 5.32** ((5.143), corrected scaling): with `ψ = h(·/r)` and
coarsening scale `r^η`, `‖∇ψ‖_{L¹} = r^{d-1} ‖∇h‖_{L¹}`, so
`r^{1-d/2} |∫ ∇[h(·/r)]·(ā + b_{r^η})[e + ∇(φ_e ∗ Φ_{r^η})]| ≤ O_s(C ‖∇h‖_{L¹} r^{d/2 - η(d/2+κ)})`,
which tends to `0` for `η > d/(d + 2κ)`. The factor `r^{1-d/2}` is the change of variables
`r^{d/2} ∫ ā∇h(x)·∇w(rx) dx = r^{1-d/2} ∫ ā∇[h(·/r)]·∇w`. -/
theorem lemma_5_36_rescaled (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ η : ℝ, 0 < η → ∀ r : ℝ, 1 ≤ r →
      ∀ h : Vec d → ℝ, ContDiff ℝ 1 h → (∃ K : ℝ, DecaysAtInfinity h K) →
        0 < ∫ x, euclideanNorm (gradient h x) →
        AEOsBound P (fun a => r ^ (1 - (d : ℝ) / 2) *
            |lemma536Pairing S e (r ^ η) (fun y => h (r⁻¹ • y)) a|) s
          (C * (∫ x, euclideanNorm (gradient h x)) *
            r ^ ((d : ℝ) / 2 - η * ((d : ℝ) / 2 + lemma536Kappa d s))) := by
  obtain ⟨C, hC, h536⟩ := lemma_5_36 hd hΛ hs0 hs2
  refine ⟨C, hC, fun P hP S e he η hη r hr h hh ⟨K, hK⟩ hh0 => ?_⟩
  have hr0 : 0 < r := by linarith
  have hrη : 1 ≤ r ^ η := Real.one_le_rpow hr hη.le
  have hdiff : Differentiable ℝ h := hh.differentiable one_ne_zero
  set ψ : Vec d → ℝ := fun y => h (r⁻¹ • y) with hψdef
  have hψ : ContDiff ℝ 1 ψ := hh.comp (contDiff_const_smul _)
  have hgrad : ∀ y, gradient ψ y = r⁻¹ • gradient h (r⁻¹ • y) := fun y => by
    funext i
    simp only [gradient, coordinateDerivative, Pi.smul_apply, smul_eq_mul, hψdef]
    exact fderiv_comp_smul_apply hdiff r⁻¹ y (unitVector i)
  have hgn : ∀ y, euclideanNorm (gradient ψ y) = r⁻¹ * euclideanNorm (gradient h (r⁻¹ • y)) :=
    fun y => by
      rw [hgrad, euclideanNorm_smul_eq_abs_mul, abs_of_pos (inv_pos.mpr hr0)]
  have hint : ∫ y, euclideanNorm (gradient ψ y) =
      r⁻¹ * (r ^ d * ∫ y, euclideanNorm (gradient h y)) := by
    simp only [hgn]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
      (fun y => euclideanNorm (gradient h y)) hr0.le, Module.finrank_fin_fun, smul_eq_mul]
  have hψ0 : 0 < ∫ y, euclideanNorm (gradient ψ y) := by
    rw [hint]
    positivity
  -- the decay of `ψ`
  have hdecay : ∃ K', DecaysAtInfinity ψ K' := by
    have hc : Continuous fun y => |h y| + euclideanNorm (gradient h y) :=
      continuous_abs.comp hh.continuous |>.add
        ((Real.continuous_sqrt.comp (by unfold euclideanSq dot; fun_prop)).comp
          (continuous_gradient_of_contDiff hh))
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d)
      (1 : ℝ)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨r ^ d * (|K| + |M|), fun y hy => ?_⟩
    set z := r⁻¹ • y with hz
    have hyz : euclideanNorm y = r * euclideanNorm z := by
      rw [hz, euclideanNorm_smul_eq_abs_mul, abs_of_pos (inv_pos.mpr hr0), ← mul_assoc,
        mul_inv_cancel₀ hr0.ne', one_mul]
    have hS : euclideanNorm y ^ d * |ψ y| +
        euclideanNorm y ^ (d + 1) * euclideanNorm (gradient ψ y) =
        r ^ d * (euclideanNorm z ^ d * |h z| +
          euclideanNorm z ^ (d + 1) * euclideanNorm (gradient h z)) := by
      have hψy : ψ y = h z := rfl
      rw [hgn y, hψy, ← hz, hyz]
      field_simp
      ring
    rw [hS]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hz0 : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
    rcases le_or_gt 1 (euclideanNorm z) with hz1 | hz1
    · have := hK z hz1
      linarith [le_abs_self K, abs_nonneg M]
    · have hzb : z ∈ Metric.closedBall (0 : Vec d) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_euclideanNorm z).trans hz1.le
      have h1 := hM z hzb
      have hg0 : 0 ≤ euclideanNorm (gradient h z) := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      have hp1 : euclideanNorm z ^ d ≤ 1 := pow_le_one₀ hz0 hz1.le
      have hp2 : euclideanNorm z ^ (d + 1) ≤ 1 := pow_le_one₀ hz0 hz1.le
      calc euclideanNorm z ^ d * |h z| + euclideanNorm z ^ (d + 1) * euclideanNorm (gradient h z)
          ≤ 1 * |h z| + 1 * euclideanNorm (gradient h z) := by gcongr
        _ ≤ |M| := by linarith [le_abs_self M]
        _ ≤ |K| + |M| := by linarith [abs_nonneg K]
  have hb := h536 P hP S e he (r ^ η) hrη ψ hψ hdecay hψ0
  have hc0 : 0 < r ^ (1 - (d : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
  refine (hb.const_mul hc0).mono_scale (le_of_eq ?_)
  rw [hint, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast, ← Real.rpow_neg_one]
  have e1 : r ^ (1 - (d : ℝ) / 2) * (C * (r ^ (-1 : ℝ) * (r ^ (d : ℝ) *
      ∫ y, euclideanNorm (gradient h y))) * r ^ (η * (-(d : ℝ) / 2 - lemma536Kappa d s))) =
      C * (∫ y, euclideanNorm (gradient h y)) * (r ^ (1 - (d : ℝ) / 2) * r ^ (-1 : ℝ) *
        r ^ (d : ℝ) * r ^ (η * (-(d : ℝ) / 2 - lemma536Kappa d s))) := by ring
  rw [e1, ← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
  congr 2
  ring

end QSH
