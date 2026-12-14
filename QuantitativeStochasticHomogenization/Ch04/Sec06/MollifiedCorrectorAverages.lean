import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSquareFunction
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Gradient
import QuantitativeStochasticHomogenization.Ch06.Sec02.Mollifier

/-!
# Section 4.6: Gaussian averages of a mollified field

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.24, (4.142). The Gaussian average of the mollified field `f_ε = g ∗ ζ_ε` is the
average over `ζ_ε` of the Gaussian averages of `g` at the shifted centres:
`(f_ε ∗ Φ(t))(u) = ∫ ζ_ε(w) (g ∗ Φ(t))(u - w) dw` (`heatAverage_mollifierConv`), so that
`|(f_ε ∗ Φ(t))(u)| ≤ ∫ ζ_ε(w) |(g ∗ Φ(t))(u - w)| dw` (`abs_heatAverage_mollifierConv_le`). With
(4.2) at each centre and Lemma A.4 in `w`, this is the book's derivation of (4.142)
(`osBound_abs_heatAverage_mollifierConv_rescaled`). The integrability of the identity holds almost
surely for `t ≥ ε²`: on the support of `ζ_ε`, `Φ(t, · + w) ≤ 2^{d/2} e^{1/4} Φ(2t, ·)`, and the
field is integrable against `Φ(2t, · - u)` by the integrability in (4.2) at the radius `√(2t)/ε`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `∫ ζ_ε(x - y) g(y) dy = ∫ ζ_ε(w) g(x - w) dw`. -/
private theorem mollifierConv_eq_integral_shift (ε : ℝ) (g : Vec d → ℝ) (x : Vec d) :
    mollifierConv ε g x = ∫ w, scaledMollifier ε w * g (x - w) := by
  unfold mollifierConv
  have h := integral_sub_left_eq_self (μ := (volume : Measure (Vec d)))
    (fun w => scaledMollifier ε w * g (x - w)) x
  simp only [sub_sub_cancel] at h
  exact h

/-- `∫ g(x - w) Φ(t, x - u) dx = (g ∗ Φ(t))(u - w)`. -/
private theorem integral_shift_mul_euclideanHeatKernel (t : ℝ) (g : Vec d → ℝ) (u w : Vec d) :
    ∫ x, g (x - w) * euclideanHeatKernel t (x - u) = heatAverage t g (u - w) := by
  unfold heatAverage
  have h := integral_sub_right_eq_self (μ := (volume : Measure (Vec d)))
    (fun y => g y * euclideanHeatKernel t (y - (u - w))) w
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  congr 2
  abel

/-- **The Gaussian average of a mollified field** (the identity behind (4.142)):
`(f_ε ∗ Φ(t))(u) = ∫ ζ_ε(w) (g ∗ Φ(t))(u - w) dw`, for `f_ε = g ∗ ζ_ε`, when
`(x, w) ↦ ζ_ε(w) g(x - w) Φ(t, x - u)` is integrable. -/
theorem heatAverage_mollifierConv {ε t : ℝ} {g : Vec d → ℝ} {u : Vec d}
    (hi : Integrable (Function.uncurry fun x w =>
      scaledMollifier ε w * g (x - w) * euclideanHeatKernel t (x - u))
      ((volume : Measure (Vec d)).prod volume)) :
    heatAverage t (mollifierConv ε g) u =
      ∫ w, scaledMollifier ε w * heatAverage t g (u - w) := by
  have e1 : heatAverage t (mollifierConv ε g) u =
      ∫ x, ∫ w, scaledMollifier ε w * g (x - w) * euclideanHeatKernel t (x - u) := by
    unfold heatAverage
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [mollifierConv_eq_integral_shift, ← integral_mul_const]
  rw [e1, integral_integral_swap hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_shift_mul_euclideanHeatKernel, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  ring

/-- `|(f_ε ∗ Φ(t))(u)| ≤ ∫ ζ_ε(w) |(g ∗ Φ(t))(u - w)| dw`, under the integrability of
`heatAverage_mollifierConv`. -/
theorem abs_heatAverage_mollifierConv_le {ε t : ℝ} (hε : 0 < ε) {g : Vec d → ℝ} {u : Vec d}
    (hi : Integrable (Function.uncurry fun x w =>
      scaledMollifier ε w * g (x - w) * euclideanHeatKernel t (x - u))
      ((volume : Measure (Vec d)).prod volume)) :
    |heatAverage t (mollifierConv ε g) u| ≤
      ∫ w, scaledMollifier ε w * |heatAverage t g (u - w)| := by
  rw [heatAverage_mollifierConv hi]
  refine (abs_integral_le_integral_abs).trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only
  rw [abs_mul, abs_of_nonneg (scaledMollifier_nonneg hε w)]

/-! ## (4.142) -/

section Estimate

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The Gaussian weight at the time `2t` dominates the shifted Gaussian weight at the time `t`
on the support of `ζ_ε`, `ε² ≤ t`: `ζ_ε(w) Φ(t, y + w) ≤ 2^{d/2} e^{1/4} ζ_ε(w) Φ(2t, y)`. -/
theorem mollifiedCorrector_scaledMollifier_mul_euclideanHeatKernel_add_le {ε t : ℝ} (hε : 0 < ε)
    (ht : ε ^ 2 ≤ t) (y w : Vec d) :
    scaledMollifier ε w * euclideanHeatKernel t (y + w) ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / 4) *
        (scaledMollifier ε w * euclideanHeatKernel (2 * t) y) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hζ0 := scaledMollifier_nonneg hε w
  by_cases hw : scaledMollifier ε w = 0
  · rw [hw]
    simp
  have hwε : euclideanNorm w < ε := by
    by_contra h
    exact hw (scaledMollifier_eq_zero_of_le hε (not_lt.mp h))
  have hsq : euclideanSq w ≤ t := by
    have h := (Real.sqrt_lt' hε).mp hwε
    linarith
  have hK := euclideanHeatKernel_add_le ht0 y w
  have he : Real.exp (euclideanSq w / (4 * t)) ≤ Real.exp (1 / 4) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hK2 := euclideanHeatKernel_nonneg (by linarith : (0 : ℝ) ≤ 2 * t) y
  calc scaledMollifier ε w * euclideanHeatKernel t (y + w)
      ≤ scaledMollifier ε w * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (euclideanSq w / (4 * t)) *
          euclideanHeatKernel (2 * t) y) := mul_le_mul_of_nonneg_left hK hζ0
    _ ≤ scaledMollifier ε w * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / 4) *
          euclideanHeatKernel (2 * t) y) := by gcongr
    _ = _ := by ring

/-- From the integrability in (4.2) at the centre `u/ε` and the radius `√(2t)/ε`: the field
`G(·/ε)_j` is integrable against `Φ(2t, · - u)`. -/
theorem mollifiedCorrector_integrable_abs_rescaled_mul_euclideanHeatKernel {G : Vec d → Vec d}
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (hGm : Measurable G) (j : Fin d) (u : Vec d)
    (hint : Integrable (fun y => heatKernel (ε⁻¹ • u) (ε⁻¹ * Real.sqrt (2 * t)) y • G y)) :
    Integrable (fun x => |G (ε⁻¹ • x) j| * euclideanHeatKernel (2 * t) (x - u)) := by
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  have hst : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by linarith)
  have h2 := (hint.comp_smul (μ := volume) hεi.ne').norm.const_mul ((ε⁻¹) ^ (-(d : ℝ)))⁻¹
  refine h2.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · have hc : Continuous (euclideanHeatKernel (d := d) (2 * t)) :=
      (contDiff_euclideanHeatKernel (2 * t)).continuous
    exact (((measurable_pi_apply j).comp (hGm.comp (measurable_const_smul ε⁻¹))).abs.mul
      (hc.measurable.comp (measurable_id.sub_const u))).aestronglyMeasurable
  · have hK : heatKernel (ε⁻¹ • u) (ε⁻¹ * Real.sqrt (2 * t)) (ε⁻¹ • x) =
        (ε⁻¹) ^ (-(d : ℝ)) * euclideanHeatKernel (2 * t) (x - u) := by
      rw [heatKernel_smul u x hεi hst, heatKernel, Real.sq_sqrt (by linarith)]
    have hp : 0 < (ε⁻¹) ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hεi _
    have hK0 := euclideanHeatKernel_nonneg (by linarith : (0 : ℝ) ≤ 2 * t) (x - u)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hK0), norm_smul, hK,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.le hK0), ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ hp.ne', one_mul, mul_comm]
    gcongr
    exact norm_le_pi_norm (G (ε⁻¹ • x)) j

/-- The integrability of `heatAverage_mollifierConv` for `t ≥ ε²`, from the integrability of the
field against `Φ(2t, · - u)`. -/
theorem mollifiedCorrector_integrable_mollifier_shift_heatKernel {ε t : ℝ} (hε : 0 < ε)
    (ht : ε ^ 2 ≤ t) {g : Vec d → ℝ} (hgm : Measurable g) {u : Vec d}
    (hg : Integrable (fun x => |g x| * euclideanHeatKernel (2 * t) (x - u))) :
    Integrable (Function.uncurry fun x w =>
      scaledMollifier ε w * g (x - w) * euclideanHeatKernel t (x - u))
      ((volume : Measure (Vec d)).prod volume) := by
  have hc := (contDiff_euclideanHeatKernel (d := d) t).continuous
  have hζc : Continuous (scaledMollifier ε : Vec d → ℝ) := contDiff_scaledMollifier.continuous
  have hconv := (integrable_scaledMollifier hε).convolution_integrand
    (ContinuousLinearMap.mul ℝ ℝ) hg (μ := volume) (ν := volume)
  refine (hconv.const_mul ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / 4))).mono' ?_
    (Filter.Eventually.of_forall fun p => ?_)
  · exact (((hζc.measurable.comp measurable_snd).mul
      (hgm.comp (measurable_fst.sub measurable_snd))).mul
      (hc.measurable.comp (measurable_fst.sub_const u))).aestronglyMeasurable
  · obtain ⟨x, w⟩ := p
    have hζ0 := scaledMollifier_nonneg hε w
    have h := mollifiedCorrector_scaledMollifier_mul_euclideanHeatKernel_add_le hε ht (x - w - u) w
    have e : x - w - u + w = x - u := by abel
    rw [e] at h
    have hK0 := euclideanHeatKernel_nonneg (lt_of_lt_of_le (by positivity) ht).le (x - u)
    simp only [Function.uncurry_apply_pair, ContinuousLinearMap.mul_apply', Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_of_nonneg hζ0, abs_of_nonneg hK0]
    calc scaledMollifier ε w * |g (x - w)| * euclideanHeatKernel t (x - u)
        = |g (x - w)| * (scaledMollifier ε w * euclideanHeatKernel t (x - u)) := by ring
      _ ≤ |g (x - w)| * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / 4) *
          (scaledMollifier ε w * euclideanHeatKernel (2 * t) (x - w - u))) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring

/-- **(4.142)**, Theorem 4.24: if a jointly measurable random field `G` satisfies (4.2) at radii
`r ≥ 1` with the stochastic exponent `s`, then for `f_ε = G(·/ε)_j ∗ ζ_ε`, every `u` and `t ≥ ε²`,
`|(f_ε ∗ Φ(t))(u)| ≤ O_s(C_s C ε^{d/2} t^{-d/4})`. Following the printed proof: the identity
`(f_ε ∗ Φ(t))(u) = ∫ ζ_ε(w) (G(·/ε)_j ∗ Φ(t))(u - w) dw` (`heatAverage_mollifierConv`), (4.2) at
each centre `(u - w)/ε` and the radius `√t/ε ≥ 1` (`osBound_abs_heatAverage_rescaled_at`), and
Lemma A.4 for the average against `ζ_ε(w) dw` (`osBound_integral_lemmaA4`); `C_s` is the constant
of Lemma A.4 (`lemmaA4Const`). The book writes the average against `ζ(z) dz`, `w = εz`. -/
theorem osBound_abs_heatAverage_mollifierConv_rescaled [IsProbabilityMeasure P] {s : ℝ}
    {G : Ω → Vec d → Vec d} (hGm : Measurable (fun p : Ω × Vec d => G p.1 p.2)) {C : ℝ}
    (hC : 0 < C)
    (hE : ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
      (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • G a y)) ∧
      OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • G a y)) s
        (C * r ^ (-(d : ℝ) / 2)))
    {ε : ℝ} (hε : 0 < ε) (j : Fin d) {t : ℝ} (ht : ε ^ 2 ≤ t) (u : Vec d) :
    OsBound P (fun a => |heatAverage t (mollifierConv ε (fun x => G a (ε⁻¹ • x) j)) u|) s
      (lemmaA4Const s * (C * ε ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 4))) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  set K : ℝ := C * ε ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 4) with hKdef
  have hK : 0 < K := by positivity
  have hc := (contDiff_euclideanHeatKernel (d := d) t).continuous
  have hζc : Continuous (scaledMollifier ε : Vec d → ℝ) := contDiff_scaledMollifier.continuous
  -- the field `g_a = G_a(·/ε)_j`, jointly measurable
  have hgm : Measurable (fun p : Ω × Vec d => G p.1 (ε⁻¹ • p.2) j) :=
    (measurable_pi_apply j).comp (hGm.comp (measurable_fst.prodMk
      (measurable_snd.const_smul ε⁻¹)))
  have hga : ∀ a, Measurable (fun x => G a (ε⁻¹ • x) j) := fun a =>
    hgm.comp (measurable_const.prodMk measurable_id)
  -- the measure `ζ_ε(w) dw`
  set ρ : Vec d → NNReal := fun w => (scaledMollifier ε w).toNNReal with hρ
  have hρm : Measurable ρ := hζc.measurable.real_toNNReal
  set μ : Measure (Vec d) := volume.withDensity (fun w => (ρ w : ENNReal)) with hμ
  have hμint : ∀ f : Vec d → ℝ, ∫ w, f w ∂μ = ∫ w, scaledMollifier ε w * f w := fun f => by
    rw [hμ, integral_withDensity_eq_integral_smul hρm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [hρ, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (scaledMollifier_nonneg hε w)]
  have hμ1 : μ Set.univ = 1 := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h := ofReal_integral_eq_lintegral_ofReal (integrable_scaledMollifier (d := d) hε)
      (Filter.Eventually.of_forall fun w => scaledMollifier_nonneg hε w)
    rw [integral_scaledMollifier hε, ENNReal.ofReal_one] at h
    rw [h]
    rfl
  have : IsProbabilityMeasure μ := ⟨hμ1⟩
  -- Lemma A.4 in `w`, with (4.2) at each centre `(u - w)/ε`
  set X : Vec d → Ω → ℝ := fun w a => |heatAverage t (fun x => G a (ε⁻¹ • x) j) (u - w)|
  have hXm : Measurable (Function.uncurry X) := by
    have h : StronglyMeasurable (fun q : (Vec d × Ω) × Vec d =>
        G q.1.2 (ε⁻¹ • q.2) j * euclideanHeatKernel t (q.2 - (u - q.1.1))) :=
      ((hgm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (hc.measurable.comp (measurable_snd.sub
          (measurable_const.sub (measurable_fst.comp measurable_fst))))).stronglyMeasurable
    exact h.integral_prod_right'.measurable.abs
  obtain ⟨-, hA4⟩ := osBound_integral_lemmaA4 (P := P) (μ := μ) (X := X) (θ := fun _ => K) hXm
    (fun w a => abs_nonneg _) measurable_const (integrable_const K)
    (by simpa [integral_const] using hK)
    (fun w => osBound_abs_heatAverage_rescaled_at hGm hE hε j ht (u - w))
  have hθ : ∫ _w, K ∂μ = K := by simp [integral_const]
  rw [hθ] at hA4
  -- the identity, almost surely
  have hr1 : 1 ≤ ε⁻¹ * Real.sqrt (2 * t) := by
    rw [inv_mul_eq_div, le_div_iff₀ hε, one_mul]
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ Real.sqrt (2 * t) := Real.sqrt_le_sqrt (by nlinarith)
  have hint := (hE (ε⁻¹ • u) _ hr1).1
  have hmeas : Measurable
      (fun a => |heatAverage t (mollifierConv ε (fun x => G a (ε⁻¹ • x) j)) u|) := by
    have hm : Measurable
        (Function.uncurry fun a x => mollifierConv ε (fun x => G a (ε⁻¹ • x) j) x) := by
      have h : StronglyMeasurable (fun q : (Ω × Vec d) × Vec d =>
          scaledMollifier ε (q.1.2 - q.2) * G q.1.1 (ε⁻¹ • q.2) j) :=
        ((hζc.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
          (hgm.comp ((measurable_fst.comp measurable_fst).prodMk
            measurable_snd))).stronglyMeasurable
      exact h.integral_prod_right'.measurable
    exact (measurable_heatAverage_apply hm t u).abs
  refine hA4.of_le_ae hmeas ?_
  filter_upwards [hint] with a ha
  have hg := mollifiedCorrector_integrable_abs_rescaled_mul_euclideanHeatKernel hε ht0 (hGm.comp
    (measurable_const.prodMk measurable_id)) j u ha
  have hi := mollifiedCorrector_integrable_mollifier_shift_heatKernel hε ht (hga a) hg
  refine (abs_heatAverage_mollifierConv_le hε hi).trans (le_of_eq ?_)
  rw [hμint]

end Estimate

end QSH
