import QuantitativeStochasticHomogenization.Ch04.Sec06.MollifiedCorrectorAverages
import QuantitativeStochasticHomogenization.Ch04.Sec06.RescaledGaussianAverages
import QuantitativeStochasticHomogenization.Ch04.Opening.Theorem41

/-!
# Section 4.6: Gaussian averages of a mollified scalar field, general decay

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.24, (4.142) (AKM.txt 11406-11431), for a scalar random field `F` and a general
decay exponent `b` in place of `d/2`. If `F` is jointly measurable and, at every centre `z` and
radius `r ≥ 1`, `F` is integrable against `Φ_{z,r}` almost surely and
`|∫ Φ_{z,r} F| ≤ O_σ(A r^{-b})`, then for `t ≥ ε²`:
* `|(F(·/ε) ∗ Φ(t))(u)| ≤ O_σ(A ε^b t^{-b/2})` (`osBound_abs_heatAverage_rescaled_decay`): the
  average at the centre `u/ε` and the radius `√t/ε ≥ 1`;
* `|(f_ε ∗ Φ(t))(u)| ≤ O_σ(C_σ A ε^b t^{-b/2})` for `f_ε = F(·/ε) ∗ ζ_ε`
  (`osBound_abs_heatAverage_mollifierConv_decay`): the identity
  `(f_ε ∗ Φ(t))(u) = ∫ ζ_ε(w) (F(·/ε) ∗ Φ(t))(u - w) dw` (`abs_heatAverage_mollifierConv_le`), the
  bound above at each centre `u - w`, and Lemma A.4 for the average against `ζ_ε(w) dw`
  (`osBound_integral_lemmaA4`, `C_σ = lemmaA4Const σ`).

The decay `b = d/2` is the printed (4.142) from (4.2)–(4.4); a smaller `b = λd/2` serves the extra
`δ` below `d/2` (AKM 11503-11504, 11600-11603), and the scalar form serves the components of the
gradient and of the flux and the energy density. The vector form with `b = d/2` is
`osBound_abs_heatAverage_mollifierConv_rescaled` (`MollifiedCorrectorAverages.lean`); its
integrability steps are used here, with the scalar form of the rescaling step
(`integrable_abs_rescaled_mul_euclideanHeatKernel_scalar`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- From the integrability of a scalar field `g` against `Φ_{u/ε, √(2t)/ε}`: the field `g(·/ε)` is
integrable against `Φ(2t, · - u)`. -/
theorem integrable_abs_rescaled_mul_euclideanHeatKernel_scalar {g : Vec d → ℝ}
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (hgm : Measurable g) (u : Vec d)
    (hint : Integrable (fun y => heatKernel (ε⁻¹ • u) (ε⁻¹ * Real.sqrt (2 * t)) y * g y)) :
    Integrable (fun x => |g (ε⁻¹ • x)| * euclideanHeatKernel (2 * t) (x - u)) := by
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  have hst : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by linarith)
  have h2 := (hint.comp_smul (μ := volume) hεi.ne').norm.const_mul ((ε⁻¹) ^ (-(d : ℝ)))⁻¹
  refine h2.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · have hc : Continuous (euclideanHeatKernel (d := d) (2 * t)) :=
      (contDiff_euclideanHeatKernel (2 * t)).continuous
    exact ((hgm.comp (measurable_const_smul ε⁻¹)).abs.mul
      (hc.measurable.comp (measurable_id.sub_const u))).aestronglyMeasurable
  · have hK : heatKernel (ε⁻¹ • u) (ε⁻¹ * Real.sqrt (2 * t)) (ε⁻¹ • x) =
        (ε⁻¹) ^ (-(d : ℝ)) * euclideanHeatKernel (2 * t) (x - u) := by
      rw [heatKernel_smul u x hεi hst, heatKernel, Real.sq_sqrt (by linarith)]
    have hp : 0 < (ε⁻¹) ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hεi _
    have hK0 := euclideanHeatKernel_nonneg (by linarith : (0 : ℝ) ≤ 2 * t) (x - u)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hK0), Real.norm_eq_abs, hK,
      abs_mul, abs_of_nonneg (mul_nonneg hp.le hK0), ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ hp.ne', one_mul, mul_comm]

/-- The Gaussian average `a ↦ |∫ Φ_{z,r} F_a|` of a jointly measurable random field is
measurable. -/
theorem measurable_abs_integral_heatKernel_mul {F : Ω → Vec d → ℝ}
    (hFm : Measurable (Function.uncurry F)) (z : Vec d) (r : ℝ) :
    Measurable (fun a => |∫ y, heatKernel z r y * F a y|) := by
  have hK : Continuous (heatKernel (d := d) z r) :=
    (contDiff_euclideanHeatKernel (r ^ 2)).continuous.comp (continuous_id.sub continuous_const)
  have h : StronglyMeasurable (fun p : Ω × Vec d => heatKernel z r p.2 * F p.1 p.2) :=
    ((hK.measurable.comp measurable_snd).mul hFm).stronglyMeasurable
  exact h.integral_prod_right'.measurable.abs

/-- **Gaussian averages of a rescaled scalar field with the decay `b`**: if
`|∫ Φ_{z,r} F| ≤ O_σ(A r^{-b})` at every centre `z` and radius `r ≥ 1` (almost surely measurable
form), then `|(F(·/ε) ∗ Φ(t))(u)| ≤ O_σ(A ε^b t^{-b/2})` for `t ≥ ε²`: the left side is the
average of `F` at the centre `u/ε` and the radius `√t/ε ≥ 1`. -/
theorem osBound_abs_heatAverage_rescaled_decay {σ b A : ℝ} {F : Ω → Vec d → ℝ}
    (hFm : Measurable (Function.uncurry F))
    (hE : ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
      AEOsBound P (fun a => |∫ y, heatKernel z r y * F a y|) σ (A * r ^ (-b)))
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : ε ^ 2 ≤ t) (u : Vec d) :
    OsBound P (fun a => |heatAverage t (fun x => F a (ε⁻¹ • x)) u|) σ
      (A * ε ^ b * t ^ (-b / 2)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  set r := ε⁻¹ * Real.sqrt t with hr
  have hr1 : 1 ≤ r := by
    rw [hr, inv_mul_eq_div, le_div_iff₀ hε, one_mul]
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
  have hos := (hE (ε⁻¹ • u) r hr1).osBound_of_measurable
    (measurable_abs_integral_heatKernel_mul hFm _ _)
  have hF : Measurable (Function.uncurry fun (a : Ω) (x : Vec d) => F a (ε⁻¹ • x)) :=
    hFm.comp (measurable_fst.prodMk (measurable_snd.const_smul ε⁻¹))
  have hm : Measurable (fun a => |heatAverage t (fun x => F a (ε⁻¹ • x)) u|) :=
    (measurable_heatAverage_apply hF t u).abs
  refine (hos.of_le_ae hm (Filter.Eventually.of_forall fun a => le_of_eq ?_)).mono_scale
    (le_of_eq ?_)
  · have h1 : heatAverage t (fun x => F a (ε⁻¹ • x)) u =
        ∫ y, heatKernel u (Real.sqrt t) y • F a (ε⁻¹ • y) := by
      unfold heatAverage
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul, heatKernel, Real.sq_sqrt ht0.le]
      ring
    rw [h1, integral_heatKernel_rescale (fun y => F a y) u hε hst]
    simp only [smul_eq_mul, hr]
  · rw [hr, Real.mul_rpow hεi.le hst.le, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le, neg_neg,
      Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le, show (1 : ℝ) / 2 * -b = -b / 2 by ring]
    ring

/-- **(4.142) with the decay `b`, for a scalar field**, Theorem 4.24: under the hypotheses of
`osBound_abs_heatAverage_rescaled_decay` and the almost sure integrability of `F` against
`Φ_{z,r}`, `r ≥ 1`, the mollified field `f_ε = F(·/ε) ∗ ζ_ε` satisfies
`|(f_ε ∗ Φ(t))(u)| ≤ O_σ(C_σ A ε^b t^{-b/2})` for every `u` and `t ≥ ε²`. Following the printed
proof (AKM 11406-11431): the identity `(f_ε ∗ Φ(t))(u) = ∫ ζ_ε(w) (F(·/ε) ∗ Φ(t))(u - w) dw`
(`abs_heatAverage_mollifierConv_le`), the bound at each centre `(u - w)/ε` and the radius
`√t/ε ≥ 1`, and Lemma A.4 for the average against `ζ_ε(w) dw` (`osBound_integral_lemmaA4`);
`C_σ = lemmaA4Const σ`. The book writes the average against `ζ(z) dz`, `w = εz`. -/
theorem osBound_abs_heatAverage_mollifierConv_decay [IsProbabilityMeasure P] {σ b A : ℝ}
    {F : Ω → Vec d → ℝ} (hFm : Measurable (Function.uncurry F))
    (hI : ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
      ∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y * F a y))
    (hE : ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
      AEOsBound P (fun a => |∫ y, heatKernel z r y * F a y|) σ (A * r ^ (-b)))
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : ε ^ 2 ≤ t) (u : Vec d) :
    OsBound P (fun a => |heatAverage t (mollifierConv ε (fun x => F a (ε⁻¹ • x))) u|) σ
      (lemmaA4Const σ * (A * ε ^ b * t ^ (-b / 2))) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  set K : ℝ := A * ε ^ b * t ^ (-b / 2) with hKdef
  have hA : 0 < A := by
    have h := (hE 0 1 le_rfl).2.2.1
    rwa [Real.one_rpow, mul_one] at h
  have hK : 0 < K := by positivity
  have hc := (contDiff_euclideanHeatKernel (d := d) t).continuous
  have hζc : Continuous (scaledMollifier ε : Vec d → ℝ) := contDiff_scaledMollifier.continuous
  -- the field `g_a = F_a(·/ε)`, jointly measurable
  have hgm : Measurable (fun p : Ω × Vec d => F p.1 (ε⁻¹ • p.2)) :=
    hFm.comp (measurable_fst.prodMk (measurable_snd.const_smul ε⁻¹))
  have hga : ∀ a, Measurable (fun x => F a (ε⁻¹ • x)) := fun a =>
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
  -- Lemma A.4 in `w`, with the bound at each centre `(u - w)/ε`
  set X : Vec d → Ω → ℝ := fun w a => |heatAverage t (fun x => F a (ε⁻¹ • x)) (u - w)|
  have hXm : Measurable (Function.uncurry X) := by
    have h : StronglyMeasurable (fun q : (Vec d × Ω) × Vec d =>
        F q.1.2 (ε⁻¹ • q.2) * euclideanHeatKernel t (q.2 - (u - q.1.1))) :=
      ((hgm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
        (hc.measurable.comp (measurable_snd.sub
          (measurable_const.sub (measurable_fst.comp measurable_fst))))).stronglyMeasurable
    exact h.integral_prod_right'.measurable.abs
  obtain ⟨-, hA4⟩ := osBound_integral_lemmaA4 (P := P) (μ := μ) (X := X) (θ := fun _ => K) hXm
    (fun w a => abs_nonneg _) measurable_const (integrable_const K)
    (by simpa [integral_const] using hK)
    (fun w => osBound_abs_heatAverage_rescaled_decay hFm hE hε ht (u - w))
  have hθ : ∫ _w, K ∂μ = K := by simp [integral_const]
  rw [hθ] at hA4
  -- the identity, almost surely
  have hr1 : 1 ≤ ε⁻¹ * Real.sqrt (2 * t) := by
    rw [inv_mul_eq_div, le_div_iff₀ hε, one_mul]
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ Real.sqrt (2 * t) := Real.sqrt_le_sqrt (by nlinarith)
  have hint := hI (ε⁻¹ • u) _ hr1
  have hmeas : Measurable
      (fun a => |heatAverage t (mollifierConv ε (fun x => F a (ε⁻¹ • x))) u|) := by
    have hm : Measurable
        (Function.uncurry fun a x => mollifierConv ε (fun x => F a (ε⁻¹ • x)) x) := by
      have h : StronglyMeasurable (fun q : (Ω × Vec d) × Vec d =>
          scaledMollifier ε (q.1.2 - q.2) * F q.1.1 (ε⁻¹ • q.2)) :=
        ((hζc.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
          (hgm.comp ((measurable_fst.comp measurable_fst).prodMk
            measurable_snd))).stronglyMeasurable
      exact h.integral_prod_right'.measurable
    exact (measurable_heatAverage_apply hm t u).abs
  refine hA4.of_le_ae hmeas ?_
  filter_upwards [hint] with a ha
  have hg := integrable_abs_rescaled_mul_euclideanHeatKernel_scalar hε ht0
    (hFm.comp (measurable_const.prodMk measurable_id)) u ha
  have hi := mollifiedCorrector_integrable_mollifier_shift_heatKernel hε ht (hga a) hg
  refine (abs_heatAverage_mollifierConv_le hε hi).trans (le_of_eq ?_)
  rw [hμint]

end QSH
