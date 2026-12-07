import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem46Localization
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus

/-!
# Theorem 4.1, (4.148): the corrector heat averages across scales in `O_s`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.7, the suboptimal estimate (4.148) (AKM 11660-11690), for the theorem
`theorem_4_1_oscillation_log` (`Theorem41OscillationLog.lean`).

* One scale (`aeOsBound_abs_heatAverage_step`): for `ρ ≤ ρ' ≤ √2 ρ`, the semigroup
  property writes `(φ ∗ Φ_{ρ'})(x) − (φ ∗ Φ_ρ)(x)` as `∫ Φ(ρ'² − ρ², z) ((φ ∗ Φ_ρ)(x − z) −
  (φ ∗ Φ_ρ)(x)) dz`; (4.133) bounds the difference by `|z|` times the average of `|∇φ ∗ Φ_ρ|`
  along the segment, which is `O_s(C ρ^{-1})` by (4.2) at radius `ρ` (in `d = 2`) and Lemma A.4
  over the segment; Lemma A.4 over `z` with the Gaussian moment
  `∫ Φ(t, z) e^{|z|/ρ} dz ≤ 2^{d/2} e^{2t/ρ²}` gives `O_s(C)`.
* All scales (`aeOsBound_abs_heatAverage_sub_log`): the radii `ρ_k = r q^k`,
  `q = (R/r)^{1/N}`, `N = ⌈2 log(R/r)/log 2⌉ + 1`, split `[r, R]` into `N` steps with
  `ρ_{k+1}² ≤ 2ρ_k²`, each `O_s(C)`: the dyadic scales of the book, `O_s(C log(R/r))` in all.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-! ## The average of the smoothed gradient along a segment -/

section Segment

variable {d : ℕ}

/-- The average of `|∇f ∗ Φ_ρ|` along the segment from `x` to `y`, the factor of `|y − x|` in
(4.133). -/
def segmentGradAverage (g : Vec d → Vec d) (ρ : ℝ) (x y : Vec d) : ℝ :=
  ∫ τ in (0 : ℝ)..1, euclideanNorm (∫ z, heatKernel (τ • y + (1 - τ) • x) ρ z • g z)

theorem segmentGradAverage_nonneg (g : Vec d → Vec d) (ρ : ℝ) (x y : Vec d) :
    0 ≤ segmentGradAverage g ρ x y :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => euclideanNorm_nonneg' _

variable {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Vec d → Vec d}

/-- `(p, ω) ↦ |∫ Φ_{p,ρ} G(ω)|` is measurable. -/
theorem measurable_norm_integral_heatKernel_smul
    (hG : Measurable (fun q : Ω × Vec d => G q.1 q.2)) (ρ : ℝ) :
    Measurable (fun q : Vec d × Ω => euclideanNorm (∫ z, heatKernel q.1 ρ z • G q.2 z)) := by
  have hk0 : Measurable (fun w : Vec d × Vec d => heatKernel w.1 ρ w.2) :=
    (continuous_heatKernel_uncurry ρ).measurable
  have hm : Measurable (fun q : (Vec d × Ω) × Vec d => (q.1.1, q.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hk := hk0.comp hm
  have hm' : Measurable (fun q : (Vec d × Ω) × Vec d => (q.1.2, q.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  have hg := hG.comp hm'
  have hf := (hk.smul hg).stronglyMeasurable
  have hI := hf.integral_prod_right' (ν := (volume : Measure (Vec d)))
  have h := measurable_euclideanNorm.comp hI.measurable
  exact h

/-- The segment map `(τ, y) ↦ τ y + (1 − τ) x` is measurable. -/
theorem measurable_segmentPoint (x : Vec d) :
    Measurable (fun p : ℝ × Vec d => p.1 • p.2 + (1 - p.1) • x) :=
  ((continuous_fst.smul continuous_snd).add
    ((continuous_const.sub continuous_fst).smul continuous_const)).measurable

/-- `(z, ω) ↦ segmentGradAverage (G ω) ρ x (ψ z)` is measurable for `ψ` measurable. -/
theorem measurable_segmentGradAverage (hG : Measurable (fun q : Ω × Vec d => G q.1 q.2))
    (ρ : ℝ) (x : Vec d) {ψ : Vec d → Vec d} (hψ : Measurable ψ) :
    Measurable (fun q : Vec d × Ω => segmentGradAverage (G q.2) ρ x (ψ q.1)) := by
  have hψ' : Measurable (fun q : (Vec d × Ω) × ℝ => ψ q.1.1) := hψ.comp measurable_fst.fst
  have hτ : Measurable (fun q : (Vec d × Ω) × ℝ => (q.2, ψ q.1.1)) := measurable_snd.prodMk hψ'
  have hseg := (measurable_segmentPoint x).comp hτ
  have hp := hseg.prodMk (measurable_fst.snd : Measurable (fun q : (Vec d × Ω) × ℝ => q.1.2))
  have hF := (measurable_norm_integral_heatKernel_smul hG ρ).comp hp
  have h := hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) 1))
  have he : (fun q : Vec d × Ω => segmentGradAverage (G q.2) ρ x (ψ q.1)) = fun q =>
      ∫ τ in Ioc (0 : ℝ) 1, euclideanNorm
        (∫ z, heatKernel (τ • ψ q.1 + (1 - τ) • x) ρ z • G q.2 z) :=
    funext fun q => intervalIntegral.integral_of_le zero_le_one
  rw [he]
  exact h.measurable

/-- **Lemma A.4 along a segment**: if `|∫ Φ_{p,ρ} G| ≤ O_s(θ)` at every centre `p`, then the
average along any segment is `O_s(θ)`. -/
theorem osBound_segmentGradAverage {P : Measure Ω} [IsProbabilityMeasure P]
    (hG : Measurable (fun q : Ω × Vec d => G q.1 q.2)) {s θ ρ : ℝ} (hs : 1 ≤ s)
    (hb : ∀ p : Vec d, AEOsBound P (fun ω => euclideanNorm (∫ z, heatKernel p ρ z • G ω z)) s θ)
    (x y : Vec d) :
    OsBound P (fun ω => segmentGradAverage (G ω) ρ x y) s θ := by
  have hm := measurable_norm_integral_heatKernel_smul hG ρ
  have hθ : 0 < θ := (hb x).2.2.1
  have hτ : Measurable (fun q : ℝ × Ω => (q.1, y)) := measurable_fst.prodMk measurable_const
  have hseg0 := (measurable_segmentPoint x).comp hτ
  have hseg := hseg0.prodMk (measurable_snd : Measurable (fun q : ℝ × Ω => q.2))
  have hXm := hm.comp hseg
  have hX : ∀ τ : ℝ, OsBound P (fun ω =>
      euclideanNorm (∫ z, heatKernel (τ • y + (1 - τ) • x) ρ z • G ω z)) s θ := fun τ => by
    have hω : Measurable (fun ω : Ω => (τ • y + (1 - τ) • x, ω)) :=
      measurable_const.prodMk measurable_id
    have h := hm.comp hω
    exact (hb _).osBound_of_measurable h
  have hvol : ∫ _ in Ioc (0 : ℝ) 1, θ = θ := by simp
  obtain ⟨-, h⟩ := osBound_integral (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (X := fun τ ω => euclideanNorm (∫ z, heatKernel (τ • y + (1 - τ) • x) ρ z • G ω z))
    (θ := fun _ => θ) hs (by exact hXm) (fun _ _ => euclideanNorm_nonneg' _) measurable_const
    (integrable_const θ) (by rw [hvol]; exact hθ) hX
  rw [hvol] at h
  have he : (fun ω => segmentGradAverage (G ω) ρ x y) = fun ω =>
      ∫ τ in Ioc (0 : ℝ) 1, euclideanNorm (∫ z, heatKernel (τ • y + (1 - τ) • x) ρ z • G ω z) :=
    funext fun ω => intervalIntegral.integral_of_le zero_le_one
  rw [he]
  exact h

end Segment

/-! ## (4.148) over one scale -/

section OneScale

variable {d : ℕ}

theorem euclideanHeatKernel_pos' {t : ℝ} (ht : 0 < t) (z : Vec d) : 0 < euclideanHeatKernel t z :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- `|z| ≤ ρ e^{|z|/ρ}`. -/
theorem euclideanNorm_le_mul_exp {ρ : ℝ} (hρ : 0 < ρ) (z : Vec d) :
    euclideanNorm z ≤ ρ * Real.exp (euclideanNorm z / ρ) := by
  have h := Real.add_one_le_exp (euclideanNorm z / ρ)
  calc euclideanNorm z = ρ * (euclideanNorm z / ρ) := by field_simp
    _ ≤ ρ * Real.exp (euclideanNorm z / ρ) := mul_le_mul_of_nonneg_left (by linarith) hρ.le

/-- **The increment over one scale** (the identity of (4.148) with (4.133)): for `T, ρ > 0`,
`|(f ∗ Φ(T + ρ²))(x) − (f ∗ Φ(ρ²))(x)| ≤ ∫ Φ(T, z) ρ e^{|z|/ρ} A(x, x − z) dz`, where `A(x, y)`
is the average of `|∇f ∗ Φ_ρ|` along `[x, y]`. -/
theorem HeatCalculusData.abs_heatSmooth_add_sub_le {f : Vec d → ℝ} {g : Vec d → Vec d}
    (H : HeatCalculusData f g) {T ρ : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (x : Vec d)
    (hi : Integrable (fun z => euclideanHeatKernel T z * (ρ * Real.exp (euclideanNorm z / ρ)) *
      segmentGradAverage g ρ x (x - z))) :
    |heatSmooth (T + ρ ^ 2) f x - heatSmooth (ρ ^ 2) f x| ≤
      ∫ z, euclideanHeatKernel T z * (ρ * Real.exp (euclideanNorm z / ρ)) *
        segmentGradAverage g ρ x (x - z) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  obtain ⟨hint, hsg⟩ := heatSmooth_add_eq_integral H.aestronglyMeasurable
    (fun s hs x => H.integrable_abs hs x) hT hρ2 x
  have hK := integrable_euclideanHeatKernel_sub hT x
  have h1 : heatSmooth (T + ρ ^ 2) f x - heatSmooth (ρ ^ 2) f x =
      ∫ z, euclideanHeatKernel T z * (heatSmooth (ρ ^ 2) f (x - z) - heatSmooth (ρ ^ 2) f x) := by
    calc heatSmooth (T + ρ ^ 2) f x - heatSmooth (ρ ^ 2) f x
        = (∫ w, euclideanHeatKernel T (x - w) * heatSmooth (ρ ^ 2) f w) -
            (∫ w, euclideanHeatKernel T (x - w)) * heatSmooth (ρ ^ 2) f x := by
          rw [← hsg, integral_euclideanHeatKernel_sub hT x, one_mul]
      _ = ∫ w, euclideanHeatKernel T (x - w) *
            (heatSmooth (ρ ^ 2) f w - heatSmooth (ρ ^ 2) f x) := by
          rw [← integral_mul_const, ← integral_sub hint (hK.mul_const _)]
          congr 1
          funext w
          ring
      _ = _ := by
          rw [← integral_sub_left_eq_self (fun z => euclideanHeatKernel T z *
            (heatSmooth (ρ ^ 2) f (x - z) - heatSmooth (ρ ^ 2) f x)) (μ := volume) x]
          simp only [sub_sub_cancel]
  rw [h1, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hi (Eventually.of_forall fun z => ?_)
  have hK0 := euclideanHeatKernel_nonneg (d := d) hT.le z
  have hseg := H.abs_heatAverage_sub_le hρ x (x - z)
  rw [integral_heatKernel_mul_eq_heatSmooth, integral_heatKernel_mul_eq_heatSmooth,
    sub_sub_cancel_left, BaseExponent.euclideanNorm_neg] at hseg
  have hA := segmentGradAverage_nonneg g ρ x (x - z)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hseg.trans ?_) hK0
  exact mul_le_mul_of_nonneg_right (euclideanNorm_le_mul_exp hρ z) hA

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {e : Vec d}

/-- **(4.148) over one scale, `ρ < ρ'`**. -/
theorem aeOsBound_abs_heatAverage_step_of_lt [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ)
    (φ : Corrector P e) {s C₀ ρ ρ' : ℝ} (hs : 1 ≤ s) (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (hρ'2 : ρ' ^ 2 ≤ 2 * ρ ^ 2)
    (hb : ∀ p : Vec d, AEOsBound P (fun a => euclideanNorm (∫ z, heatKernel p ρ z • φ.grad a z))
      s (C₀ * ρ⁻¹)) (x : Vec d) :
    AEOsBound P (fun a => |(∫ z, heatKernel x ρ' z * φ.potential a z) -
        ∫ z, heatKernel x ρ z * φ.potential a z|) s (2 ^ ((d : ℝ) / 2) * Real.exp 2 * C₀) := by
  have hρ' : 0 < ρ' := hρ.trans hρρ'
  set T := ρ' ^ 2 - ρ ^ 2 with hTdef
  have hT : 0 < T := by rw [hTdef]; nlinarith
  have hTle : T ≤ ρ ^ 2 := by rw [hTdef]; linarith
  have hC₀ : 0 < C₀ * ρ⁻¹ := (hb x).2.2.1
  have hC₀' : 0 < C₀ := by
    have := mul_pos hC₀ hρ
    rwa [mul_assoc, inv_mul_cancel₀ hρ.ne', mul_one] at this
  set E : Vec d → ℝ := fun z => Real.exp (euclideanNorm z / ρ) with hE
  set X : Vec d → CoefficientField d Λ → ℝ := fun z a => euclideanHeatKernel T z * (ρ * E z) *
    segmentGradAverage (φ.grad a) ρ x (x - z) with hXdef
  set θ : Vec d → ℝ := fun z => euclideanHeatKernel T z * E z * C₀ with hθdef
  have hcE : Continuous E := (continuous_euclideanNorm_weight.div_const ρ).rexp
  have hcK : Continuous (euclideanHeatKernel (d := d) T) := continuous_euclideanHeatKernel T
  have hXm : Measurable (Function.uncurry X) := by
    have h0 : Continuous (fun z : Vec d => euclideanHeatKernel T z * (ρ * E z)) :=
      hcK.mul (continuous_const.mul hcE)
    have h1 := h0.measurable
    have h2 := h1.comp (measurable_fst : Measurable (fun q : Vec d × CoefficientField d Λ => q.1))
    have h3 := measurable_segmentGradAverage φ.measurable_grad ρ x
      (measurable_const.sub measurable_id : Measurable (fun z : Vec d => x - z))
    have h4 := h2.mul h3
    exact h4
  have hX0 : ∀ z a, 0 ≤ X z a := fun z a =>
    mul_nonneg (mul_nonneg (euclideanHeatKernel_nonneg hT.le z)
      (mul_nonneg hρ.le (Real.exp_pos _).le)) (segmentGradAverage_nonneg _ _ _ _)
  have hseg := osBound_segmentGradAverage φ.measurable_grad hs hb
  have hX : ∀ z, OsBound P (X z) s (θ z) := by
    intro z
    have hc : 0 < euclideanHeatKernel T z * (ρ * E z) :=
      mul_pos (euclideanHeatKernel_pos' hT z) (mul_pos hρ (Real.exp_pos _))
    refine ((hseg x (x - z)).const_mul hc).mono_scale (le_of_eq ?_)
    have hρρ : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ.ne'
    simp only [hθdef]
    linear_combination (euclideanHeatKernel T z * E z * C₀) * hρρ
  have hθi : Integrable θ := (integrable_euclideanHeatKernel_mul_exp hT hρ).mul_const C₀
  have hKE : 1 ≤ ∫ z, euclideanHeatKernel T z * E z := by
    calc (1 : ℝ) = ∫ z : Vec d, euclideanHeatKernel T z := (integral_euclideanHeatKernel hT).symm
      _ ≤ ∫ z, euclideanHeatKernel T z * E z :=
          integral_mono (integrable_euclideanHeatKernel hT)
            (integrable_euclideanHeatKernel_mul_exp hT hρ) fun z =>
            le_mul_of_one_le_right (euclideanHeatKernel_nonneg hT.le z)
              (Real.one_le_exp (div_nonneg (euclideanNorm_nonneg' z) hρ.le))
  have hθint : ∫ z, θ z = (∫ z, euclideanHeatKernel T z * E z) * C₀ := integral_mul_const _ _
  have hθpos : 0 < ∫ z, θ z := by rw [hθint]; exact mul_pos (by linarith) hC₀'
  obtain ⟨hae, hY⟩ := osBound_integral hs hXm hX0
    ((hcK.mul hcE).measurable.mul_const C₀) hθi hθpos hX
  have hθle : ∫ z, θ z ≤ 2 ^ ((d : ℝ) / 2) * Real.exp 2 * C₀ := by
    rw [hθint]
    refine mul_le_mul_of_nonneg_right ((integral_euclideanHeatKernel_mul_exp_le hT hρ).trans ?_)
      hC₀'.le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hD : AEMeasurable (fun a => |(∫ z, heatKernel x ρ' z * φ.potential a z) -
      ∫ z, heatKernel x ρ z * φ.potential a z|) P :=
    continuous_abs.measurable.comp_aemeasurable (φ.aemeasurable_heatAverage_sub hΛ x x hρ' hρ)
  refine (AEOsBound.of_le_ae ⟨hY.1.aemeasurable, hY.2⟩ hD ?_).mono_scale hθle
  filter_upwards [φ.ae_heatCalculusData hΛ, hae] with a H hi
  rw [integral_heatKernel_mul_eq_heatSmooth, integral_heatKernel_mul_eq_heatSmooth]
  have h := H.abs_heatSmooth_add_sub_le hT hρ x hi
  have hT' : T + ρ ^ 2 = ρ' ^ 2 := by rw [hTdef]; ring
  rwa [hT'] at h

/-- **(4.148) over one scale**: for `0 < ρ ≤ ρ'` with `ρ'² ≤ 2ρ²`, if `|∇φ ∗ Φ_ρ| ≤ O_s(C₀ ρ^{-1})`
at every centre, then `|(φ ∗ Φ_{ρ'})(x) − (φ ∗ Φ_ρ)(x)| ≤ O_s(2^{d/2} e² C₀)`. -/
theorem aeOsBound_abs_heatAverage_step [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ)
    (φ : Corrector P e) {s C₀ ρ ρ' : ℝ} (hs : 1 ≤ s) (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ')
    (hρ'2 : ρ' ^ 2 ≤ 2 * ρ ^ 2)
    (hb : ∀ p : Vec d, AEOsBound P (fun a => euclideanNorm (∫ z, heatKernel p ρ z • φ.grad a z))
      s (C₀ * ρ⁻¹)) (x : Vec d) :
    AEOsBound P (fun a => |(∫ z, heatKernel x ρ' z * φ.potential a z) -
        ∫ z, heatKernel x ρ z * φ.potential a z|) s (2 ^ ((d : ℝ) / 2) * Real.exp 2 * C₀) := by
  rcases hρρ'.lt_or_eq with h | h
  · exact aeOsBound_abs_heatAverage_step_of_lt hΛ φ hs hρ h hρ'2 hb x
  · subst h
    have h4 := aeOsBound_abs_heatAverage_step_of_lt hΛ φ hs hρ
      (by linarith : ρ < 4 / 3 * ρ) (by nlinarith) hb x
    refine h4.of_le_ae ?_ (Eventually.of_forall fun a => ?_)
    · exact continuous_abs.measurable.comp_aemeasurable
        (φ.aemeasurable_heatAverage_sub hΛ x x hρ hρ)
    · simp only [sub_self, abs_zero]
      exact abs_nonneg _

end OneScale

/-! ## (4.148) over all scales -/

section AllScales

variable {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {e : Vec d}

/-- The number of steps `N = ⌈2 log(R/r)/log 2⌉ + 1` from the radius `r` to the radius `R`. -/
def logStepCount (r R : ℝ) : ℕ := ⌈2 * Real.log (R / r) / Real.log 2⌉₊ + 1

theorem logStepCount_le {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (logStepCount r R : ℝ) ≤ 2 * Real.log (R / r) / Real.log 2 + 2 := by
  have h0 : 0 ≤ 2 * Real.log (R / r) / Real.log 2 :=
    div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg ((one_le_div hr).mpr hrR)))
      (Real.log_pos one_lt_two).le
  have := Nat.ceil_lt_add_one h0
  unfold logStepCount
  push_cast
  linarith

/-- **(4.148)**: if `|∇φ ∗ Φ_ρ| ≤ O_s(C₀ ρ^{-1})` at every centre and radius `ρ ≥ 1`, then for
`1 ≤ r ≤ R`, `|(φ ∗ Φ_R)(x) − (φ ∗ Φ_r)(x)| ≤ O_s(N 2^{d/2} e² C₀)` with `N ≤ 2 log(R/r)/log 2 + 2`
steps: the radii `ρ_k = r q^k`, `q = (R/r)^{1/N}`, have `ρ_{k+1}² ≤ 2ρ_k²`. -/
theorem aeOsBound_abs_heatAverage_sub_log [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ)
    (φ : Corrector P e) {s C₀ : ℝ} (hs : 1 ≤ s)
    (hb : ∀ (p : Vec d) (ρ : ℝ), 1 ≤ ρ → AEOsBound P
      (fun a => euclideanNorm (∫ z, heatKernel p ρ z • φ.grad a z)) s (C₀ * ρ⁻¹))
    {r R : ℝ} (hr : 1 ≤ r) (hrR : r ≤ R) (x : Vec d) :
    AEOsBound P (fun a => |(∫ z, heatKernel x R z * φ.potential a z) -
        ∫ z, heatKernel x r z * φ.potential a z|) s
      (logStepCount r R * (2 ^ ((d : ℝ) / 2) * Real.exp 2 * C₀)) := by
  have hr0 : 0 < r := by linarith
  have hN0 : logStepCount r R ≠ 0 := by unfold logStepCount; omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = logStepCount r R := ⟨_, rfl⟩
  rw [← hN] at hN0 ⊢
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hRr : 1 ≤ R / r := (one_le_div hr0).mpr hrR
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (R / r) ^ ((N : ℝ)⁻¹) := ⟨_, rfl⟩
  have hq1 : 1 ≤ q := by rw [hq]; exact Real.one_le_rpow hRr (by positivity)
  have hq2 : q ^ 2 ≤ 2 := by
    have hlog : 2 * Real.log (R / r) ≤ N * Real.log 2 := by
      rw [← div_le_iff₀ (Real.log_pos one_lt_two), hN]
      unfold logStepCount
      push_cast
      linarith [Nat.le_ceil (2 * Real.log (R / r) / Real.log 2)]
    have hq' : q ^ 2 = Real.exp (2 * Real.log (R / r) / N) := by
      rw [hq, Real.rpow_def_of_pos (show 0 < R / r by linarith), ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hq']
    calc Real.exp (2 * Real.log (R / r) / N) ≤ Real.exp (Real.log 2) :=
          Real.exp_le_exp.mpr ((div_le_iff₀ hNpos).mpr (by linarith))
      _ = 2 := Real.exp_log two_pos
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun k => r * q ^ k := ⟨_, rfl⟩
  have hρ1 : ∀ k, 1 ≤ ρ k := fun k => by
    rw [hρ]
    exact one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hq1)
  have hρ0 : ρ 0 = r := by rw [hρ]; simp
  have hρN : ρ N = R := by
    rw [hρ]
    show r * q ^ N = R
    rw [hq, Real.rpow_inv_natCast_pow (by positivity) hN0]
    field_simp
  have hstep : ∀ k, ρ k ≤ ρ (k + 1) ∧ ρ (k + 1) ^ 2 ≤ 2 * ρ k ^ 2 := fun k => by
    have h0 : 0 ≤ r * q ^ k := by positivity
    rw [hρ]
    show r * q ^ k ≤ r * q ^ (k + 1) ∧ (r * q ^ (k + 1)) ^ 2 ≤ 2 * (r * q ^ k) ^ 2
    rw [pow_succ, ← mul_assoc]
    refine ⟨le_mul_of_one_le_right h0 hq1, ?_⟩
    calc (r * q ^ k * q) ^ 2 = (r * q ^ k) ^ 2 * q ^ 2 := by ring
      _ ≤ (r * q ^ k) ^ 2 * 2 := mul_le_mul_of_nonneg_left hq2 (sq_nonneg _)
      _ = 2 * (r * q ^ k) ^ 2 := by ring
  set K := 2 ^ ((d : ℝ) / 2) * Real.exp 2 * C₀ with hK
  have hX : ∀ k ∈ Finset.range N, AEOsBound P
      (fun a => |(∫ z, heatKernel x (ρ (k + 1)) z * φ.potential a z) -
        ∫ z, heatKernel x (ρ k) z * φ.potential a z|) s K := fun k _ =>
    aeOsBound_abs_heatAverage_step hΛ φ hs (by linarith [hρ1 k]) (hstep k).1 (hstep k).2
      (fun p => hb p (ρ k) (hρ1 k)) x
  have hsum := aeOsBound_finset_sum (Finset.range N) (Finset.nonempty_range_iff.mpr hN0) hs
    (X := fun k a => |(∫ z, heatKernel x (ρ (k + 1)) z * φ.potential a z) -
        ∫ z, heatKernel x (ρ k) z * φ.potential a z|) (θ := fun _ => K) hX
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hD : AEMeasurable (fun a => |(∫ z, heatKernel x (ρ N) z * φ.potential a z) -
      ∫ z, heatKernel x (ρ 0) z * φ.potential a z|) P :=
    continuous_abs.measurable.comp_aemeasurable
      (φ.aemeasurable_heatAverage_sub hΛ x x (by linarith [hρ1 N]) (by linarith [hρ1 0]))
  have hle : ∀ᵐ a ∂P, |(∫ z, heatKernel x (ρ N) z * φ.potential a z) -
      ∫ z, heatKernel x (ρ 0) z * φ.potential a z| ≤
      ∑ k ∈ Finset.range N, |(∫ z, heatKernel x (ρ (k + 1)) z * φ.potential a z) -
        ∫ z, heatKernel x (ρ k) z * φ.potential a z| := Eventually.of_forall fun a => by
    rw [← Finset.sum_range_sub (fun k => ∫ z, heatKernel x (ρ k) z * φ.potential a z)]
    exact Finset.abs_sum_le_sum_abs _ _
  have h := hsum.of_le_ae hD hle
  rwa [hρN, hρ0] at h

end AllScales

end QSH

end
