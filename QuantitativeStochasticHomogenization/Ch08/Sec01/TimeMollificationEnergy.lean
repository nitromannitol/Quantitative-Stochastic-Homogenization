import QuantitativeStochasticHomogenization.Ch08.Sec01.TimeMollification

/-!
# The time mollification of an energy function is an energy function

Let `u` be an energy function (`PDE.ParH1Function`) on `B_r × (α, β]`, `κ` a `C¹` kernel supported
in `[0, ε]`, and `ũ` the extension of `u` by zero outside the cylinder. For `t ∈ (α + ε, β]` and
`s ∈ [0, ε]` the point `(x, t - s)` lies in the cylinder when `x ∈ B_{r'}`, so on the smaller
cylinder `B_{r'} × (α + ε, β]` the backward convolution `timeMollify κ ũ` coincides with
`timeMollify κ u`. The main result is `QSH.exists_timeMollify_parH1`: this function, with gradient
`timeMollifyVec κ u.grad`, is an energy function on the smaller cylinder.

The proof works with functions in `L²(ℝ^d × ℝ)` (the extensions by zero) and proves, field by
field, the following statements about `timeMollify κ F`:

* `memLp_timeMollify`, `memLp_timeMollify_slice`: `L²` in space-time, and `L²` of every time slice
  (Cauchy–Schwarz in the convolution variable and translation invariance of Lebesgue measure);
* `hasWeakGradientOn_timeMollify_slice`: weak gradients of slices commute with the convolution
  (Fubini);
* `continuous_integral_timeMollify_mul`: weak continuity in time (convolution of a locally
  integrable function with a continuous compactly supported kernel).
-/

open MeasureTheory Set Convolution
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Reflection, translation and measurability -/

private theorem measurePreserving_timeReflect (t : ℝ) :
    MeasurePreserving (fun p : Vec d × ℝ => (p.1, t - p.2)) volume volume :=
  (MeasurePreserving.id (volume : Measure (Vec d))).prod
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) t)

private theorem memLp_timeReflect {F : Vec d × ℝ → ℝ} (hF : MemLp F 2 volume) (t : ℝ) :
    MemLp (fun p : Vec d × ℝ => F (p.1, t - p.2)) 2 volume :=
  hF.comp_measurePreserving (measurePreserving_timeReflect t)

private theorem lintegral_timeReflect (t : ℝ) (h : Vec d × ℝ → ℝ≥0∞) :
    ∫⁻ p : Vec d × ℝ, h (p.1, t - p.2) = ∫⁻ p, h p :=
  (measurePreserving_timeReflect t).lintegral_comp_emb
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Vec d))
      (MeasurableEquiv.subLeft t)).measurableEmbedding h

private theorem lintegral_timeSub (s : ℝ) (h : Vec d × ℝ → ℝ≥0∞) :
    ∫⁻ p : Vec d × ℝ, h (p.1, p.2 - s) = ∫⁻ p, h p :=
  ((MeasurePreserving.id (volume : Measure (Vec d))).prod
    (measurePreserving_sub_right (volume : Measure ℝ) s)).lintegral_comp_emb
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Vec d))
      (MeasurableEquiv.subRight s)).measurableEmbedding h

private theorem quasiMeasurePreserving_timeSub :
    Measure.QuasiMeasurePreserving (fun q : (Vec d × ℝ) × ℝ => (q.1.1, q.1.2 - q.2))
      volume volume := by
  have h1 : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 - p.2) volume volume :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).comp
      (measurePreserving_sub_prod (volume : Measure ℝ) (volume : Measure ℝ)).quasiMeasurePreserving
  have h2 := QuasiMeasurePreserving.prodMap (MeasurePreserving.id (volume : Measure (Vec d))).quasiMeasurePreserving h1
  exact h2.comp (measurePreserving_prodAssoc (volume : Measure (Vec d)) (volume : Measure ℝ)
    (volume : Measure ℝ)).quasiMeasurePreserving

private theorem aestronglyMeasurable_mollifyIntegrand {F : Vec d × ℝ → ℝ}
    (hF : AEStronglyMeasurable F volume) {κ : ℝ → ℝ} (hκ : Measurable κ) :
    AEStronglyMeasurable (fun q : (Vec d × ℝ) × ℝ => κ q.2 * F (q.1.1, q.1.2 - q.2)) volume :=
  (hκ.comp measurable_snd).aestronglyMeasurable.mul
    (hF.comp_quasiMeasurePreserving quasiMeasurePreserving_timeSub)

private theorem aestronglyMeasurable_timeMollify {F : Vec d × ℝ → ℝ}
    (hF : AEStronglyMeasurable F volume) {κ : ℝ → ℝ} (hκ : Measurable κ) :
    AEStronglyMeasurable (timeMollify κ F) volume :=
  (aestronglyMeasurable_mollifyIntegrand hF hκ).integral_prod_right'

private theorem aestronglyMeasurable_timeMollify_slice {F : Vec d × ℝ → ℝ} (hF : MemLp F 2 volume)
    {κ : ℝ → ℝ} (hκ : Measurable κ) (t : ℝ) :
    AEStronglyMeasurable (fun x : Vec d => timeMollify κ F (x, t)) volume := by
  have h := (hκ.comp measurable_snd).aestronglyMeasurable.mul
    (memLp_timeReflect hF t).aestronglyMeasurable
  exact (h : AEStronglyMeasurable (fun p : Vec d × ℝ => κ p.2 * F (p.1, t - p.2))
    (volume.prod volume)).integral_prod_right'

/-! ### Cauchy–Schwarz for lower integrals -/

private theorem lintegral_sq_le_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) : (∫⁻ x, g x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun _ => (1 : ℝ≥0∞)) (g := g) aemeasurable_const hg
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at h
  calc (∫⁻ x, g x ∂μ) ^ 2
      ≤ ((μ univ) ^ (1 / (2 : ℝ)) * (∫⁻ x, g x ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
    _ = μ univ * ∫⁻ x, g x ^ 2 ∂μ := by
      rw [mul_pow, rpow_half_sq, rpow_half_sq]
      simp

private theorem enorm_integral_mul_sq_le {κ G : ℝ → ℝ} (hκ : Measurable κ)
    (hG : AEStronglyMeasurable G volume) :
    ‖∫ s, κ s * G s‖ₑ ^ 2 ≤ (∫⁻ s, ‖κ s‖ₑ) * ∫⁻ s, ‖κ s‖ₑ * ‖G s‖ₑ ^ 2 := by
  set ν : Measure ℝ := volume.withDensity (fun s => ‖κ s‖ₑ) with hν
  have hνac : ν ≪ volume := withDensity_absolutelyContinuous _ _
  have hGν : AEMeasurable (fun s => ‖G s‖ₑ) ν := hG.enorm.mono_ac hνac
  have hmul : ∀ g : ℝ → ℝ≥0∞, AEMeasurable g volume → ∫⁻ s, g s ∂ν = ∫⁻ s, ‖κ s‖ₑ * g s :=
    fun g hg => lintegral_withDensity_eq_lintegral_mul₀ hκ.enorm.aemeasurable hg
  have h1 : ‖∫ s, κ s * G s‖ₑ ≤ ∫⁻ s, ‖G s‖ₑ ∂ν := by
    rw [hmul _ hG.enorm]
    calc ‖∫ s, κ s * G s‖ₑ ≤ ∫⁻ s, ‖κ s * G s‖ₑ := enorm_integral_le_lintegral_enorm _
      _ = _ := by simp only [enorm_mul]
  have h2 := lintegral_sq_le_mul ν hGν
  have hνuniv : ν univ = ∫⁻ s, ‖κ s‖ₑ := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [hνuniv, hmul (fun s => ‖G s‖ₑ ^ 2) (hG.enorm.pow_const 2)] at h2
  exact (pow_le_pow_left' h1 2).trans h2

private theorem memLp_two_of_lintegral_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞) :
    MemLp f 2 μ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hf]
  simpa [ENNReal.rpow_two] using h

private theorem lintegral_sq_lt_top_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞ := by
  have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hf.aestronglyMeasurable).1 hf
  simpa [ENNReal.rpow_two] using h

private theorem memLp_prod_mul {A : Vec d → ℝ} {B : ℝ → ℝ} (hA : MemLp A 2 volume)
    (hB : MemLp B 2 volume) : MemLp (fun q : Vec d × ℝ => A q.1 * B q.2) 2 volume := by
  refine memLp_two_of_lintegral_lt_top
    (hA.aestronglyMeasurable.comp_fst.mul hB.aestronglyMeasurable.comp_snd) ?_
  have h : ∀ q : Vec d × ℝ, ‖A q.1 * B q.2‖ₑ ^ 2 = ‖A q.1‖ₑ ^ 2 * ‖B q.2‖ₑ ^ 2 := by
    intro q
    rw [enorm_mul, mul_pow]
  simp_rw [h]
  rw [Measure.volume_eq_prod, lintegral_prod_mul (hA.aestronglyMeasurable.enorm.pow_const 2)
    (hB.aestronglyMeasurable.enorm.pow_const 2)]
  exact ENNReal.mul_lt_top (lintegral_sq_lt_top_of_memLp hA) (lintegral_sq_lt_top_of_memLp hB)

/-! ### `L²` bounds for the convolution -/

private theorem kernel_facts {κ : ℝ → ℝ} (hκ : Continuous κ) (hκc : HasCompactSupport κ) :
    Measurable κ ∧ Integrable κ ∧ ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ s, ‖κ s‖ₑ ≤ B := by
  obtain ⟨C, hC⟩ := hκ.bounded_above_of_compact_support hκc
  refine ⟨hκ.measurable, hκ.integrable_of_hasCompactSupport hκc, ENNReal.ofReal C,
    ENNReal.ofReal_ne_top, fun s => ?_⟩
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hC s)

private theorem lintegral_sq_timeMollify_slice_le {F : Vec d × ℝ → ℝ} (hF : MemLp F 2 volume)
    {κ : ℝ → ℝ} (hκ : Measurable κ) {B : ℝ≥0∞} (hB : ∀ s, ‖κ s‖ₑ ≤ B)
    (hm : ∫⁻ s, ‖κ s‖ₑ ≠ ∞) (t : ℝ) :
    ∫⁻ x : Vec d, ‖timeMollify κ F (x, t)‖ₑ ^ 2 ≤
      (∫⁻ s, ‖κ s‖ₑ) * (B * ∫⁻ z, ‖F z‖ₑ ^ 2) := by
  have hmeas := (memLp_timeReflect hF t).aestronglyMeasurable
  have hprod : AEMeasurable
      (fun p : Vec d × ℝ => ‖κ p.2‖ₑ * ‖F (p.1, t - p.2)‖ₑ ^ 2) (volume.prod volume) :=
    (hκ.enorm.comp measurable_snd).aemeasurable.mul (hmeas.enorm.pow_const 2)
  calc ∫⁻ x : Vec d, ‖timeMollify κ F (x, t)‖ₑ ^ 2
      ≤ ∫⁻ x : Vec d, (∫⁻ s, ‖κ s‖ₑ) * ∫⁻ s, ‖κ s‖ₑ * ‖F (x, t - s)‖ₑ ^ 2 := by
        refine lintegral_mono_ae ?_
        filter_upwards [hmeas.prodMk_left] with x hx
        exact enorm_integral_mul_sq_le hκ hx
    _ = (∫⁻ s, ‖κ s‖ₑ) * ∫⁻ p : Vec d × ℝ, ‖κ p.2‖ₑ * ‖F (p.1, t - p.2)‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ hm, Measure.volume_eq_prod, lintegral_prod _ hprod]
    _ ≤ (∫⁻ s, ‖κ s‖ₑ) * ∫⁻ p : Vec d × ℝ, B * ‖F (p.1, t - p.2)‖ₑ ^ 2 :=
        mul_le_mul' le_rfl (lintegral_mono fun p => mul_le_mul' (hB _) le_rfl)
    _ = (∫⁻ s, ‖κ s‖ₑ) * (B * ∫⁻ z, ‖F z‖ₑ ^ 2) := by
        rw [lintegral_const_mul'' _ (hmeas.enorm.pow_const 2),
          lintegral_timeReflect t (fun z => ‖F z‖ₑ ^ 2)]

private theorem lintegral_sq_timeMollify_le {F : Vec d × ℝ → ℝ} (hF : MemLp F 2 volume)
    {κ : ℝ → ℝ} (hκ : Measurable κ) (hm : ∫⁻ s, ‖κ s‖ₑ ≠ ∞) :
    ∫⁻ z, ‖timeMollify κ F z‖ₑ ^ 2 ≤
      (∫⁻ s, ‖κ s‖ₑ) * ((∫⁻ s, ‖κ s‖ₑ) * ∫⁻ z, ‖F z‖ₑ ^ 2) := by
  have hG := hF.aestronglyMeasurable.comp_quasiMeasurePreserving
    quasiMeasurePreserving_timeSub
  have hq : AEMeasurable (fun q : (Vec d × ℝ) × ℝ =>
      ‖κ q.2‖ₑ * ‖F (q.1.1, q.1.2 - q.2)‖ₑ ^ 2) (volume.prod volume) :=
    (hκ.enorm.comp measurable_snd).aemeasurable.mul (hG.enorm.pow_const 2)
  calc ∫⁻ z, ‖timeMollify κ F z‖ₑ ^ 2
      ≤ ∫⁻ z : Vec d × ℝ, (∫⁻ s, ‖κ s‖ₑ) * ∫⁻ s, ‖κ s‖ₑ * ‖F (z.1, z.2 - s)‖ₑ ^ 2 := by
        refine lintegral_mono_ae ?_
        filter_upwards [hG.prodMk_left] with z hz
        exact enorm_integral_mul_sq_le hκ hz
    _ = (∫⁻ s, ‖κ s‖ₑ) * ∫⁻ z : Vec d × ℝ, ∫⁻ s, ‖κ s‖ₑ * ‖F (z.1, z.2 - s)‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ hm]
    _ = (∫⁻ s, ‖κ s‖ₑ) * ∫⁻ s, ∫⁻ z : Vec d × ℝ, ‖κ s‖ₑ * ‖F (z.1, z.2 - s)‖ₑ ^ 2 := by
        rw [lintegral_lintegral_swap (f := fun (z : Vec d × ℝ) (s : ℝ) =>
          ‖κ s‖ₑ * ‖F (z.1, z.2 - s)‖ₑ ^ 2) hq]
    _ = (∫⁻ s, ‖κ s‖ₑ) * ∫⁻ s, ‖κ s‖ₑ * ∫⁻ z, ‖F z‖ₑ ^ 2 := by
        congr 1
        refine lintegral_congr fun s => ?_
        rw [lintegral_const_mul' _ _ enorm_ne_top, lintegral_timeSub s (fun z => ‖F z‖ₑ ^ 2)]
    _ = (∫⁻ s, ‖κ s‖ₑ) * ((∫⁻ s, ‖κ s‖ₑ) * ∫⁻ z, ‖F z‖ₑ ^ 2) := by
        rw [lintegral_mul_const'' _ hκ.enorm.aemeasurable]

private theorem memLp_timeMollify {F : Vec d × ℝ → ℝ} (hF : MemLp F 2 volume) {κ : ℝ → ℝ}
    (hκ : Continuous κ) (hκc : HasCompactSupport κ) : MemLp (timeMollify κ F) 2 volume := by
  obtain ⟨hmeas, hint, -⟩ := kernel_facts hκ hκc
  refine memLp_two_of_lintegral_lt_top
    (aestronglyMeasurable_timeMollify hF.aestronglyMeasurable hmeas) ?_
  refine lt_of_le_of_lt (lintegral_sq_timeMollify_le hF hmeas hint.2.ne) ?_
  exact ENNReal.mul_lt_top hint.2 (ENNReal.mul_lt_top hint.2 (lintegral_sq_lt_top_of_memLp hF))

private theorem memLp_timeMollify_slice {F : Vec d × ℝ → ℝ} (hF : MemLp F 2 volume) {κ : ℝ → ℝ}
    (hκ : Continuous κ) (hκc : HasCompactSupport κ) (t : ℝ) :
    MemLp (fun x : Vec d => timeMollify κ F (x, t)) 2 volume := by
  obtain ⟨hmeas, hint, B, hBtop, hB⟩ := kernel_facts hκ hκc
  refine memLp_two_of_lintegral_lt_top (aestronglyMeasurable_timeMollify_slice hF hmeas t) ?_
  refine lt_of_le_of_lt (lintegral_sq_timeMollify_slice_le hF hmeas hB hint.2.ne t) ?_
  exact ENNReal.mul_lt_top hint.2
    (ENNReal.mul_lt_top hBtop.lt_top (lintegral_sq_lt_top_of_memLp hF))

/-! ### Fubini in the convolution variable -/

private theorem integral_timeMollify_mul_eq {F : Vec d × ℝ → ℝ} {A : Vec d → ℝ} {κ : ℝ → ℝ}
    (hF : MemLp F 2 volume) (hA : MemLp A 2 volume) (hκ : MemLp κ 2 volume) (t : ℝ) :
    ∫ x, timeMollify κ F (x, t) * A x = ∫ s, κ s * ∫ x, F (x, t - s) * A x := by
  have hint := (memLp_prod_mul hA hκ).integrable_mul (memLp_timeReflect hF t)
  have hint' : Integrable (Function.uncurry fun (x : Vec d) (s : ℝ) =>
      κ s * F (x, t - s) * A x) (volume.prod volume) := by
    refine hint.congr (Filter.Eventually.of_forall fun q => ?_)
    show A q.1 * κ q.2 * F (q.1, t - q.2) = κ q.2 * F (q.1, t - q.2) * A q.1
    ring
  calc ∫ x, timeMollify κ F (x, t) * A x = ∫ x, ∫ s, κ s * F (x, t - s) * A x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [timeMollify]
        rw [← integral_mul_const]
    _ = ∫ s, ∫ x, κ s * F (x, t - s) * A x := integral_integral_swap hint'
    _ = ∫ s, κ s * ∫ x, F (x, t - s) * A x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only
        ring

/-! ### Weak gradients of slices -/

private theorem fderiv_apply_eq_zero_of_notMem {φ : Vec d → ℝ} {U : Set (Vec d)}
    (hsub : tsupport φ ⊆ U) {x : Vec d} (hx : x ∉ U) (v : Vec d) : fderiv ℝ φ x v = 0 := by
  have h : fderiv ℝ φ x = 0 :=
    Function.notMem_support.1 fun h => hx (hsub (support_fderiv_subset ℝ h))
  simp [h]

private theorem hasWeakGradientOn_timeMollify_slice {U' : Set (Vec d)} {F : Vec d × ℝ → ℝ}
    {G : Fin d → Vec d × ℝ → ℝ} (hF : MemLp F 2 volume) (hG : ∀ i, MemLp (G i) 2 volume)
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hκc : HasCompactSupport κ)
    (hP : ∀ᵐ τ : ℝ, ∀ (i : Fin d) (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ U' →
        ∫ x, F (x, τ) * fderiv ℝ φ x (PDE.basisVec i) = -∫ x, G i (x, τ) * φ x) (t : ℝ) :
    PDE.HasWeakGradientOn U' (fun x => timeMollify κ F (x, t))
      (fun x i => timeMollify κ (G i) (x, t)) := by
  intro i φ hφ hc hsub
  have hκ2 : MemLp κ 2 volume := hκ.memLp_of_hasCompactSupport hκc
  have hφ2 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hc
  have hDc : Continuous fun x => fderiv ℝ φ x (PDE.basisVec i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hD2 : MemLp (fun x => fderiv ℝ φ x (PDE.basisVec i)) 2 volume :=
    hDc.memLp_of_hasCompactSupport (hc.fderiv_apply ℝ _)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [fderiv_apply_eq_zero_of_notMem hsub hx]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)])]
  show ∫ x, timeMollify κ F (x, t) * fderiv ℝ φ x (PDE.basisVec i) =
    -∫ x, timeMollify κ (G i) (x, t) * φ x
  rw [integral_timeMollify_mul_eq hF hD2 hκ2 t]
  have hae : ∀ᵐ s : ℝ, κ s * ∫ x, F (x, t - s) * fderiv ℝ φ x (PDE.basisVec i) =
      -(κ s * ∫ x, G i (x, t - s) * φ x) := by
    filter_upwards [(Measure.measurePreserving_sub_left (volume : Measure ℝ) t).quasiMeasurePreserving.tendsto_ae.eventually
      hP] with s hs
    have h2 : ∫ x, F (x, t - s) * fderiv ℝ φ x (PDE.basisVec i) =
        -∫ x, G i (x, t - s) * φ x := hs i φ hφ hc hsub
    rw [h2, mul_neg]
  rw [integral_congr_ae hae, integral_neg, integral_timeMollify_mul_eq (hG i) hφ2 hκ2 t]

/-- Almost every time slice of the extension by zero of an energy function has the weak gradient
given by the extension of the gradient, tested on the whole space. -/
private theorem ae_weakGradient_indicator {U : Set (Vec d)} {I : Set ℝ} (hU : MeasurableSet U)
    (hI : MeasurableSet I) (u : PDE.ParH1Function U I) :
    ∀ᵐ τ : ℝ, ∀ (i : Fin d) (φ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
        ∫ x, (U ×ˢ I).indicator u.toFun (x, τ) * fderiv ℝ φ x (PDE.basisVec i) =
          -∫ x, (U ×ˢ I).indicator (fun z => u.grad z i) (x, τ) * φ x := by
  have h := u.sliceWeakGradient
  rw [ae_restrict_iff' hI] at h
  filter_upwards [h] with τ hτ i φ hφ hc hsub
  by_cases hτI : τ ∈ I
  · have key := hτ hτI i φ hφ hc hsub
    have e1 : ∫ x, (U ×ˢ I).indicator u.toFun (x, τ) * fderiv ℝ φ x (PDE.basisVec i) =
        ∫ x in U, u.toFun (x, τ) * fderiv ℝ φ x (PDE.basisVec i) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp [fderiv_apply_eq_zero_of_notMem hsub hx])]
      exact setIntegral_congr_fun hU fun x hx => by
        simp [Set.indicator_of_mem (show (x, τ) ∈ U ×ˢ I from ⟨hx, hτI⟩)]
    have e2 : ∫ x, (U ×ˢ I).indicator (fun z => u.grad z i) (x, τ) * φ x =
        ∫ x in U, u.grad (x, τ) i * φ x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by simp [image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)])]
      exact setIntegral_congr_fun hU fun x hx => by
        simp [Set.indicator_of_mem (show (x, τ) ∈ U ×ˢ I from ⟨hx, hτI⟩)]
    rw [e1, e2]
    exact key
  · have hz : ∀ x : Vec d, (x, τ) ∉ U ×ˢ I := fun x hx => hτI hx.2
    simp [Set.indicator_of_notMem (hz _)]

/-! ### Weak continuity in time -/

private theorem continuous_integral_timeMollify_mul {F : Vec d × ℝ → ℝ} (hF : MemLp F 2 volume)
    {κ : ℝ → ℝ} (hκ : Continuous κ) (hκc : HasCompactSupport κ) {ψ : Vec d → ℝ}
    (hψ : MemLp ψ 2 volume) :
    Continuous fun t => ∫ x, timeMollify κ F (x, t) * ψ x := by
  set g : ℝ → ℝ := fun τ => ∫ x, F (x, τ) * ψ x with hg
  have hloc : LocallyIntegrable g volume := by
    rw [locallyIntegrable_iff]
    intro k hk
    have hkm : MeasurableSet k := hk.isClosed.measurableSet
    have h1k : MemLp (k.indicator (fun _ => (1 : ℝ))) 2 (volume : Measure ℝ) :=
      memLp_indicator_const 2 hkm 1 (Or.inr hk.measure_lt_top.ne)
    have hI := (memLp_prod_mul hψ h1k).integrable_mul hF
    have hI2 : Integrable (fun τ : ℝ => ∫ x : Vec d,
        ψ x * k.indicator (fun _ => (1 : ℝ)) τ * F (x, τ)) volume := hI.integral_prod_right
    have hI3 : Integrable (k.indicator g) volume := by
      refine hI2.congr (Filter.Eventually.of_forall fun τ => ?_)
      by_cases hτ : τ ∈ k
      · show (∫ x : Vec d, ψ x * k.indicator (fun _ => (1 : ℝ)) τ * F (x, τ)) = k.indicator g τ
        rw [Set.indicator_of_mem hτ, Set.indicator_of_mem hτ]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        show ψ x * 1 * F (x, τ) = F (x, τ) * ψ x
        ring
      · show (∫ x : Vec d, ψ x * k.indicator (fun _ => (1 : ℝ)) τ * F (x, τ)) = k.indicator g τ
        simp [Set.indicator_of_notMem hτ]
    exact (integrable_indicator_iff hkm).1 hI3
  have heq : ∀ t, ∫ x, timeMollify κ F (x, t) * ψ x =
      (κ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) t := by
    intro t
    rw [integral_timeMollify_mul_eq hF hψ (hκ.memLp_of_hasCompactSupport hκc) t, convolution_def]
    simp [hg]
  simp_rw [heq]
  exact hκc.continuous_convolution_left (L := ContinuousLinearMap.mul ℝ ℝ) hκ hloc

/-! ### The main result -/

private theorem measurableSet_ball_zero_aux (R : ℝ) : MeasurableSet (ball (0 : Vec d) R) :=
  (isOpen_lt (by unfold euclideanNorm euclideanSq dot; fun_prop) continuous_const).measurableSet

private theorem memLp_of_isL2c {U : Set (Vec d)} (hU : MeasurableSet U) {ψ : Vec d → ℝ}
    (hψ : PDE.IsL2c U ψ) : MemLp ψ 2 volume := by
  obtain ⟨h2, K, -, hKU, hK0⟩ := hψ
  have hind : U.indicator ψ = ψ := by
    funext x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, hK0 x fun h => hx (hKU h)]
  rw [← hind]
  exact (memLp_indicator_iff_restrict hU).2 h2

private theorem timeMollify_indicator_eq {r r' α β ε : ℝ} {κ : ℝ → ℝ} (hr'r : r' ≤ r)
    (hκs : tsupport κ ⊆ Icc 0 ε) (h : Vec d × ℝ → ℝ)
    {z : Vec d × ℝ} (hz : z ∈ ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β) :
    timeMollify κ ((ball (0 : Vec d) r ×ˢ Ioc α β).indicator h) z = timeMollify κ h z := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  by_cases hs : s ∈ Icc 0 ε
  · have hmem : (z.1, z.2 - s) ∈ ball (0 : Vec d) r ×ˢ Ioc α β := by
      refine ⟨lt_of_lt_of_le hz.1 hr'r, ?_, ?_⟩
      · linarith [hz.2.1, hs.2]
      · linarith [hz.2.2, hs.1]
    simp [Set.indicator_of_mem hmem]
  · simp [image_eq_zero_of_notMem_tsupport fun h => hs (hκs h)]

/-- The backward time mollification of an energy function on `B_r × (α, β]` is an energy function
on `B_{r'} × (α + ε, β]`, with gradient the mollified gradient. -/
theorem exists_timeMollify_parH1 (r r' α β ε : ℝ) (κ : ℝ → ℝ) (hr'r : r' ≤ r)
    (hκ : ContDiff ℝ 1 κ) (hκs : tsupport κ ⊆ Icc 0 ε)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc α β)) :
    ∃ w : PDE.ParH1Function (ball (0 : Vec d) r') (Ioc (α + ε) β),
      (∀ z ∈ ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β, w.toFun z = timeMollify κ u.toFun z) ∧
      ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β)),
        w.grad z = timeMollifyVec κ u.grad z := by
  have hκc : Continuous κ := hκ.continuous
  have hκcs : HasCompactSupport κ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport κ) hκs
  have hUm : MeasurableSet (ball (0 : Vec d) r) := measurableSet_ball_zero_aux r
  have hU'm : MeasurableSet (ball (0 : Vec d) r') := measurableSet_ball_zero_aux r'
  have hcyl : MeasurableSet (ball (0 : Vec d) r ×ˢ Ioc α β) := hUm.prod measurableSet_Ioc
  have hcyl' : MeasurableSet (ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β) :=
    hU'm.prod measurableSet_Ioc
  have hf : MemLp ((ball (0 : Vec d) r ×ˢ Ioc α β).indicator u.toFun) 2 volume :=
    (memLp_indicator_iff_restrict hcyl).2 u.memL2
  have hg : ∀ i : Fin d,
      MemLp ((ball (0 : Vec d) r ×ˢ Ioc α β).indicator fun z => u.grad z i) 2 volume :=
    fun i => (memLp_indicator_iff_restrict hcyl).2 (u.gradMemL2 i)
  have hP := ae_weakGradient_indicator hUm measurableSet_Ioc u
  refine ⟨
    { toFun := timeMollify κ ((ball (0 : Vec d) r ×ˢ Ioc α β).indicator u.toFun)
      grad := fun z i => timeMollify κ
        ((ball (0 : Vec d) r ×ˢ Ioc α β).indicator fun z => u.grad z i) z
      memL2 := (memLp_timeMollify hf hκc hκcs).restrict _
      gradMemL2 := fun i => (memLp_timeMollify (hg i) hκc hκcs).restrict _
      sliceWeakGradient := Filter.Eventually.of_forall fun t =>
        hasWeakGradientOn_timeMollify_slice hf hg hκc hκcs
          (hP.mono fun τ hτ i φ hφ hc hsub =>
            hτ i φ hφ hc (hsub.trans fun x hx => lt_of_lt_of_le hx hr'r)) t
      sliceL2loc := fun t _ K _ _ => (memLp_timeMollify_slice hf hκc hκcs t).restrict K
      weakCont := fun ψ hψ => ?_ }, ?_, ?_⟩
  · exact (continuous_integral_timeMollify_mul hf hκc hκcs
      (memLp_of_isL2c hU'm hψ)).continuousOn.congr fun t _ =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        obtain ⟨-, K, -, hKU, hK0⟩ := hψ
        simp [hK0 x fun h => hx (hKU h)]
  · intro z hz
    exact (timeMollify_indicator_eq hr'r hκs u.toFun hz).symm ▸ rfl
  · refine (ae_restrict_iff' hcyl').2 (Filter.Eventually.of_forall fun z hz => ?_)
    funext i
    exact timeMollify_indicator_eq hr'r hκs (fun w => u.grad w i) hz


end QSH
