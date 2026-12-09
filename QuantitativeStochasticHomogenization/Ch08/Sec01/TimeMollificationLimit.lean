import QuantitativeStochasticHomogenization.Ch08.Sec01.TimeMollification

/-!
# The slice bound passes to the limit of the time mollification

Let `G ∈ L²(B_R × (α, β])` and let `G_n` be its backward time mollifications by the kernels
`ε_n⁻¹ ρ₀(· / ε_n)`, `ε_n = 1 / (n + 1)`. If the slices `G_n(·, t)` have normalized `L²(B_R)` norm at
most `c` for almost every `t ∈ (γ, β]` and all large `n`, with `α < γ`, then so do the slices of `G`.

The proof extends `G` by zero outside `B_R × (α, β]`, shows `G_n → G` in `L²(B_R × (γ, β])` (Jensen's
inequality for the kernel and density of continuous compactly supported functions), extracts a
subsequence converging in `L²(B_R)` for almost every `t`, and passes the norm bound to the limit.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A continuous nonnegative time kernel of integral one vanishing outside `[0, ε]`. -/
def IsSupportedTimeKernel (κ : ℝ → ℝ) (ε : ℝ) : Prop :=
  Continuous κ ∧ (∀ s, 0 ≤ κ s) ∧ ∫ s, κ s = 1 ∧ ∀ s, s ∉ Icc 0 ε → κ s = 0

theorem isSupportedTimeKernel_timeMollifierScale {ρ₀ : ℝ → ℝ} (hρ₀ : IsTimeMollifier ρ₀) {ε : ℝ}
    (hε : 0 < ε) : IsSupportedTimeKernel (timeMollifierScale ρ₀ ε) ε := by
  obtain ⟨hc, hnn, hsupp, hint⟩ := hρ₀
  refine ⟨?_, fun s => ?_, ?_, fun s hs => ?_⟩
  · exact continuous_const.mul (hc.continuous.comp (continuous_id.div_const ε))
  · exact mul_nonneg (inv_nonneg.2 hε.le) (hnn _)
  · unfold timeMollifierScale
    rw [integral_const_mul, Measure.integral_comp_div (fun s => ρ₀ s) ε, hint]
    simp [abs_of_pos hε, hε.ne']
  · unfold timeMollifierScale
    have h0 : ρ₀ (s / ε) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have h1 := hsupp h
      have h2 : s = s / ε * ε := by field_simp
      exact hs ⟨by rw [h2]; exact mul_nonneg h1.1 hε.le, (div_le_one hε).1 h1.2⟩
    rw [h0, mul_zero]

private theorem quasiMeasurePreserving_timeShift :
    Measure.QuasiMeasurePreserving (fun p : (Vec d × ℝ) × ℝ => (p.1.1, p.1.2 - p.2))
      (volume : Measure ((Vec d × ℝ) × ℝ)) (volume : Measure (Vec d × ℝ)) := by
  have hA := measurePreserving_prodAssoc (volume : Measure (Vec d)) (volume : Measure ℝ)
    (volume : Measure ℝ)
  have hB := (MeasurePreserving.id (volume : Measure (Vec d))).prod
    (measurePreserving_sub_prod (volume : Measure ℝ) (volume : Measure ℝ))
  have hC := MeasurePreserving.symm _ hA
  have h1 := hC.comp (hB.comp hA)
  exact (Measure.quasiMeasurePreserving_fst).comp h1.quasiMeasurePreserving

private theorem sq_lintegral_weight_le {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκ1 : ∫⁻ s, ENNReal.ofReal (κ s) = 1) {a : ℝ → ℝ≥0∞} (ha : AEMeasurable a volume) :
    (∫⁻ s, ENNReal.ofReal (κ s) * a s) ^ 2 ≤ ∫⁻ s, ENNReal.ofReal (κ s) * a s ^ 2 := by
  have hf : Measurable fun s => ENNReal.ofReal (κ s) ^ (1 / 2 : ℝ) :=
    (ENNReal.measurable_ofReal.comp hκ.measurable).pow_const _
  have key : ∀ x : ℝ≥0∞, x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have key2 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x := fun x => by
    rw [← ENNReal.rpow_mul]; norm_num
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hf.aemeasurable (hf.aemeasurable.mul ha)
  have e1 : ∀ s, ENNReal.ofReal (κ s) ^ (1 / 2 : ℝ) *
      (ENNReal.ofReal (κ s) ^ (1 / 2 : ℝ) * a s) = ENNReal.ofReal (κ s) * a s := fun s => by
    rw [← mul_assoc, key]
  have e2 : ∀ s, (ENNReal.ofReal (κ s) ^ (1 / 2 : ℝ) * a s) ^ (2 : ℝ) =
      ENNReal.ofReal (κ s) * a s ^ 2 := fun s => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), key2, ENNReal.rpow_two]
  simp only [Pi.mul_apply, e1, key2, e2, hκ1, ENNReal.one_rpow, one_mul] at hH
  calc (∫⁻ s, ENNReal.ofReal (κ s) * a s) ^ 2
      ≤ ((∫⁻ s, ENNReal.ofReal (κ s) * a s ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = ∫⁻ s, ENNReal.ofReal (κ s) * a s ^ 2 := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

private theorem aemeasurable_weight_shift {κ : ℝ → ℝ} (hκ : Continuous κ)
    {f : Vec d × ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    AEMeasurable (fun p : (Vec d × ℝ) × ℝ =>
      ENNReal.ofReal (κ p.2) * f (p.1.1, p.1.2 - p.2)) (volume.prod volume) :=
  ((ENNReal.measurable_ofReal.comp (hκ.measurable.comp measurable_snd)).aemeasurable).mul
    (hf.comp_quasiMeasurePreserving quasiMeasurePreserving_timeShift)

private theorem lintegral_weight_shift {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκ1 : ∫⁻ s, ENNReal.ofReal (κ s) = 1) {f : Vec d × ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ z : Vec d × ℝ, ∫⁻ s, ENNReal.ofReal (κ s) * f (z.1, z.2 - s) = ∫⁻ z, f z := by
  rw [lintegral_lintegral_swap (aemeasurable_weight_shift hκ hf)]
  have h : ∀ s, ∫⁻ z : Vec d × ℝ, ENNReal.ofReal (κ s) * f (z.1, z.2 - s) =
      ENNReal.ofReal (κ s) * ∫⁻ z, f z := fun s => by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    have hmp : MeasurePreserving (Prod.map (id : Vec d → Vec d) (fun t : ℝ => t - s))
        (volume : Measure (Vec d × ℝ)) (volume : Measure (Vec d × ℝ)) :=
      (MeasurePreserving.id (volume : Measure (Vec d))).prod
        (measurePreserving_sub_right (volume : Measure ℝ) s)
    have hemb : MeasurableEmbedding (Prod.map (id : Vec d → Vec d) (fun t : ℝ => t - s)) :=
      ((MeasurableEquiv.refl (Vec d)).prodCongr (MeasurableEquiv.subRight s)).measurableEmbedding
    exact hmp.lintegral_comp_emb hemb f
  simp_rw [h]
  have hm : AEMeasurable (fun y => ENNReal.ofReal (κ y)) volume :=
    (ENNReal.measurable_ofReal.comp hκ.measurable).aemeasurable
  rw [lintegral_mul_const'' _ hm, hκ1, one_mul]

private theorem enorm_timeMollify_le {κ : ℝ → ℝ} (hκ0 : ∀ s, 0 ≤ κ s) (f : Vec d × ℝ → ℝ)
    (z : Vec d × ℝ) :
    ‖timeMollify κ f z‖ₑ ≤ ∫⁻ s, ENNReal.ofReal (κ s) * ‖f (z.1, z.2 - s)‖ₑ := by
  unfold timeMollify
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun s => ?_))
  rw [enorm_mul, Real.enorm_of_nonneg (hκ0 s)]

private theorem ae_sq_lintegral_enorm_le {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκ1 : ∫⁻ s, ENNReal.ofReal (κ s) = 1) {f : Vec d × ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    ∀ᵐ z : Vec d × ℝ, (∫⁻ s, ENNReal.ofReal (κ s) * ‖f (z.1, z.2 - s)‖ₑ) ^ 2 ≤
      ∫⁻ s, ENNReal.ofReal (κ s) * ‖f (z.1, z.2 - s)‖ₑ ^ 2 := by
  have hfs := hf.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_timeShift (d := d))
  filter_upwards [hfs.prodMk_left] with z hz
  exact sq_lintegral_weight_le hκ hκ1 hz.enorm

private theorem lintegral_enorm_sq_timeMollify_le {κ : ℝ → ℝ} (hκ : Continuous κ)
    (hκ0 : ∀ s, 0 ≤ κ s) (hκ1 : ∫⁻ s, ENNReal.ofReal (κ s) = 1) {f : Vec d × ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ z : Vec d × ℝ, ‖timeMollify κ f z‖ₑ ^ 2 ≤ ∫⁻ z, ‖f z‖ₑ ^ 2 := by
  calc ∫⁻ z : Vec d × ℝ, ‖timeMollify κ f z‖ₑ ^ 2
      ≤ ∫⁻ z : Vec d × ℝ, ∫⁻ s, ENNReal.ofReal (κ s) * ‖f (z.1, z.2 - s)‖ₑ ^ 2 := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_sq_lintegral_enorm_le hκ hκ1 hf] with z hz
        exact (pow_le_pow_left' (enorm_timeMollify_le hκ0 f z) 2).trans hz
    _ = ∫⁻ z, ‖f z‖ₑ ^ 2 := lintegral_weight_shift hκ hκ1 (hf.enorm.pow_const 2)


private theorem lintegral_ofReal_kernel {κ : ℝ → ℝ} {ε : ℝ} (hk : IsSupportedTimeKernel κ ε) :
    ∫⁻ s, ENNReal.ofReal (κ s) = 1 := by
  obtain ⟨_, hnn, hint, _⟩ := hk
  have hi : Integrable κ := Integrable.of_integral_ne_zero (by rw [hint]; exact one_ne_zero)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn), hint]
  simp

private theorem aestronglyMeasurable_timeMollify {κ : ℝ → ℝ} (hκ : Continuous κ)
    {f : Vec d × ℝ → ℝ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (timeMollify κ f) volume := by
  have h : AEStronglyMeasurable (fun p : (Vec d × ℝ) × ℝ => κ p.2 * f (p.1.1, p.1.2 - p.2))
      (volume.prod volume) :=
    (hκ.comp continuous_snd).aestronglyMeasurable.mul
      (hf.comp_quasiMeasurePreserving quasiMeasurePreserving_timeShift)
  exact h.integral_prod_right'

private theorem ae_integrable_timeMollify {κ : ℝ → ℝ} (hκ : Continuous κ) (hκ0 : ∀ s, 0 ≤ κ s)
    (hκ1 : ∫⁻ s, ENNReal.ofReal (κ s) = 1) {f : Vec d × ℝ → ℝ}
    (hf : AEStronglyMeasurable f volume) (hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 < ⊤) :
    ∀ᵐ z : Vec d × ℝ, Integrable (fun s => κ s * f (z.1, z.2 - s)) := by
  have hfs := hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_timeShift (d := d))
  have hfin : ∀ᵐ z : Vec d × ℝ, ∫⁻ s, ENNReal.ofReal (κ s) * ‖f (z.1, z.2 - s)‖ₑ ^ 2 < ⊤ := by
    refine ae_lt_top' ?_ ?_
    · exact (aemeasurable_weight_shift hκ (hf.enorm.pow_const 2)).lintegral_prod_right'
    · rw [lintegral_weight_shift hκ hκ1 (hf.enorm.pow_const 2)]; exact hf2.ne
  filter_upwards [hfin, ae_sq_lintegral_enorm_le hκ hκ1 hf, hfs.prodMk_left] with z h1 h2 h3
  refine ⟨hκ.aestronglyMeasurable.mul h3, ?_⟩
  have e : ∫⁻ s, ‖κ s * f (z.1, z.2 - s)‖ₑ =
      ∫⁻ s, ENNReal.ofReal (κ s) * ‖f (z.1, z.2 - s)‖ₑ :=
    lintegral_congr fun s => by rw [enorm_mul, Real.enorm_of_nonneg (hκ0 s)]
  rw [hasFiniteIntegral_def, e]
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon] at h2
  simp only [ENNReal.top_pow two_ne_zero, top_le_iff] at h2
  exact h1.ne h2

private theorem enorm_sq_eq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]

private theorem enorm_sq_add_three_le (a b c : ℝ) :
    ‖a + b + c‖ₑ ^ 2 ≤ 3 * ‖a‖ₑ ^ 2 + 3 * ‖b‖ₑ ^ 2 + 3 * ‖c‖ₑ ^ 2 := by
  simp only [enorm_sq_eq]
  have h : (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  calc ENNReal.ofReal ((a + b + c) ^ 2) ≤ ENNReal.ofReal (3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      simp only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 3 by norm_num), ENNReal.ofReal_ofNat]

private theorem lintegral_enorm_sq_eq_eLpNorm {u : Vec d × ℝ → ℝ} (hu : AEStronglyMeasurable u volume) :
    ∫⁻ z, ‖u z‖ₑ ^ 2 = eLpNorm u 2 volume ^ 2 := by
  have := eLpNorm_nnreal_pow_eq_lintegral (μ := (volume : Measure (Vec d × ℝ))) (p := 2)
    (by norm_num) hu
  simpa using this.symm

private theorem abs_timeMollify_sub_le {κ : ℝ → ℝ} {ε δ θ : ℝ} (hk : IsSupportedTimeKernel κ ε)
    (hδ : ε < δ) {h : Vec d × ℝ → ℝ} (hθ : ∀ (z : Vec d × ℝ) (s : ℝ), |s| < δ →
      |h (z.1, z.2 - s) - h z| ≤ θ) (z : Vec d × ℝ)
    (hint : Integrable (fun s => κ s * h (z.1, z.2 - s))) :
    |timeMollify κ h z - h z| ≤ θ := by
  obtain ⟨hc, hnn, hk1, hsupp⟩ := hk
  have hκi : Integrable κ := Integrable.of_integral_ne_zero (by rw [hk1]; exact one_ne_zero)
  have e : timeMollify κ h z - h z = ∫ s, κ s * (h (z.1, z.2 - s) - h z) := by
    have h1 : ∫ s, κ s * (h (z.1, z.2 - s) - h z) =
        (∫ s, κ s * h (z.1, z.2 - s)) - ∫ s, κ s * h z := by
      rw [← integral_sub hint (hκi.mul_const (h z))]
      exact integral_congr_ae (Eventually.of_forall fun s => by simp only [mul_sub])
    rw [h1, integral_mul_const, hk1, one_mul]
    rfl
  rw [e, ← Real.norm_eq_abs]
  have hg : Integrable (fun s => κ s * θ) := hκi.mul_const θ
  refine (norm_integral_le_of_norm_le hg (Eventually.of_forall fun s => ?_)).trans
    (le_of_eq (by rw [integral_mul_const, hk1, one_mul]))
  by_cases hs : s ∈ Icc 0 ε
  · rw [norm_mul, Real.norm_of_nonneg (hnn s), Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (hθ z s ?_) (hnn s)
    rw [abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 hδ
  · rw [hsupp s hs]; simp


/-- **Time mollifications converge in `L²` on sets of finite measure**: for `f ∈ L²(ℝ^d × ℝ)`, a set
`E` of finite measure and continuous nonnegative kernels `κ_n` of integral one supported in
`[0, ε_n]` with `ε_n → 0`, `∫_E |κ_n ∗ₜ f - f|² → 0`, where `∗ₜ` is the backward convolution in
time (`timeMollify`). -/
theorem tendsto_lintegral_timeMollify_sub {f : Vec d × ℝ → ℝ} (hf : MemLp f 2 volume)
    {E : Set (Vec d × ℝ)} (hE : volume E ≠ ⊤) {κ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}
    (hκ : ∀ n, IsSupportedTimeKernel (κ n) (ε n)) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ z in E, ‖timeMollify (κ n) f z - f z‖ₑ ^ 2) atTop (𝓝 0) := by
  have hfm := hf.aestronglyMeasurable
  have hf2 : ∫⁻ z, ‖f z‖ₑ ^ 2 < ⊤ := by
    rw [lintegral_enorm_sq_eq_eLpNorm hfm]
    exact ENNReal.pow_lt_top hf.eLpNorm_lt_top
  rw [ENNReal.tendsto_nhds_zero]
  intro r hr
  by_cases hrtop : r = ⊤
  · exact Eventually.of_forall fun _ => hrtop ▸ le_top
  set r' := r.toReal with hr'
  have hr'pos : 0 < r' := ENNReal.toReal_pos hr.ne' hrtop
  have hrr : r = ENNReal.ofReal r' := (ENNReal.ofReal_toReal hrtop).symm
  set V := (volume E).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hEV : volume E = ENNReal.ofReal V := (ENNReal.ofReal_toReal hE).symm
  set θ : ℝ := min 1 (r' / (6 * (V + 1))) with hθdef
  have hθpos : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθV : 3 * θ ^ 2 * V ≤ r' / 2 := by
    have h1 : θ ≤ r' / (6 * (V + 1)) := min_le_right _ _
    have h2 : θ * (6 * (V + 1)) ≤ r' := (le_div_iff₀ (by positivity)).1 h1
    have h3 : θ ^ 2 ≤ θ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h3 hV0]
  set σ : ℝ := min 1 (r' / 12) with hσdef
  have hσpos : 0 < σ := lt_min one_pos (by positivity)
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσr : 6 * σ ^ 2 ≤ r' / 2 := by
    have h1 : σ ≤ r' / 12 := min_le_right _ _
    have h3 : σ ^ 2 ≤ σ := by nlinarith
    linarith
  obtain ⟨h, hhc, hhσ, hhcont, hhmem⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le
    (p := 2) (by norm_num) (ε := ENNReal.ofReal σ) (by simpa using hσpos)
  have hhm := hhmem.aestronglyMeasurable
  have hh2 : ∫⁻ z, ‖h z‖ₑ ^ 2 < ⊤ := by
    rw [lintegral_enorm_sq_eq_eLpNorm hhm]
    exact ENNReal.pow_lt_top hhmem.eLpNorm_lt_top
  have hfhm : AEStronglyMeasurable (fun z => f z - h z) volume := hfm.sub hhm
  have hS : ∫⁻ z, ‖f z - h z‖ₑ ^ 2 ≤ ENNReal.ofReal (σ ^ 2) := by
    rw [lintegral_enorm_sq_eq_eLpNorm hfhm, ENNReal.ofReal_pow hσpos.le]
    exact pow_le_pow_left' hhσ 2
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.1
    (hhc.uniformContinuous_of_continuous hhcont) θ hθpos
  have hθ : ∀ (z : Vec d × ℝ) (s : ℝ), |s| < δ → |h (z.1, z.2 - s) - h z| ≤ θ := by
    intro z s hs
    have hd : dist (z.1, z.2 - s) z < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg]
      exact max_lt hδpos hs
    have := hδ hd
    rw [Real.dist_eq] at this
    exact this.le
  filter_upwards [(hε.eventually (gt_mem_nhds hδpos))] with n hn
  have hk := hκ n
  have hk1 := lintegral_ofReal_kernel hk
  have hkc := (hκ n).1
  have hknn := (hκ n).2.1
  have hAEf := ae_integrable_timeMollify hkc hknn hk1 hfm hf2
  have hAEh := ae_integrable_timeMollify hkc hknn hk1 hhm hh2
  have hpt : ∀ᵐ z : Vec d × ℝ, ‖timeMollify (κ n) f z - f z‖ₑ ^ 2 ≤
      3 * ‖timeMollify (κ n) (fun w => f w - h w) z‖ₑ ^ 2 + 3 * ENNReal.ofReal (θ ^ 2) +
      3 * ‖f z - h z‖ₑ ^ 2 := by
    filter_upwards [hAEf, hAEh] with z hz1 hz2
    have hlin : timeMollify (κ n) (fun w => f w - h w) z =
        timeMollify (κ n) f z - timeMollify (κ n) h z := by
      unfold timeMollify
      rw [← integral_sub hz1 hz2]
      exact integral_congr_ae (Eventually.of_forall fun s => by simp only [mul_sub])
    have hb := abs_timeMollify_sub_le hk hn hθ z hz2
    have e : timeMollify (κ n) f z - f z = timeMollify (κ n) (fun w => f w - h w) z +
        (timeMollify (κ n) h z - h z) + (h z - f z) := by rw [hlin]; ring
    rw [e]
    refine (enorm_sq_add_three_le _ _ _).trans ?_
    have hb2 : ‖timeMollify (κ n) h z - h z‖ₑ ^ 2 ≤ ENNReal.ofReal (θ ^ 2) := by
      rw [enorm_sq_eq]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg (timeMollify (κ n) h z - h z), sq_abs (timeMollify (κ n) h z - h z)])
    rw [enorm_sub_rev (h z) (f z)]
    gcongr
  have hA : AEMeasurable (fun z => ‖timeMollify (κ n) (fun w => f w - h w) z‖ₑ ^ 2)
      (volume.restrict E) :=
    ((aestronglyMeasurable_timeMollify hkc hfhm).enorm.pow_const 2).restrict
  have hC : AEMeasurable (fun z => ‖f z - h z‖ₑ ^ 2) (volume.restrict E) :=
    (hfhm.enorm.pow_const 2).restrict
  have hAle : ∫⁻ z in E, ‖timeMollify (κ n) (fun w => f w - h w) z‖ₑ ^ 2 ≤
      ENNReal.ofReal (σ ^ 2) :=
    (setLIntegral_le_lintegral _ _).trans
      ((lintegral_enorm_sq_timeMollify_le hkc hknn hk1 hfhm).trans hS)
  have hCle : ∫⁻ z in E, ‖f z - h z‖ₑ ^ 2 ≤ ENNReal.ofReal (σ ^ 2) :=
    (setLIntegral_le_lintegral _ _).trans hS
  calc ∫⁻ z in E, ‖timeMollify (κ n) f z - f z‖ₑ ^ 2
      ≤ ∫⁻ z in E, (3 * ‖timeMollify (κ n) (fun w => f w - h w) z‖ₑ ^ 2 +
          3 * ENNReal.ofReal (θ ^ 2) + 3 * ‖f z - h z‖ₑ ^ 2) :=
        lintegral_mono_ae (ae_restrict_of_ae hpt)
    _ = 3 * (∫⁻ z in E, ‖timeMollify (κ n) (fun w => f w - h w) z‖ₑ ^ 2) +
          3 * ENNReal.ofReal (θ ^ 2) * volume E + 3 * (∫⁻ z in E, ‖f z - h z‖ₑ ^ 2) := by
        rw [lintegral_add_right' _ (hC.const_mul 3), lintegral_add_right' _ aemeasurable_const,
          lintegral_const_mul'' 3 hA, lintegral_const_mul'' 3 hC, setLIntegral_const]
    _ ≤ 3 * ENNReal.ofReal (σ ^ 2) + 3 * ENNReal.ofReal (θ ^ 2) * ENNReal.ofReal V +
          3 * ENNReal.ofReal (σ ^ 2) := by rw [hEV]; gcongr
    _ = ENNReal.ofReal (6 * σ ^ 2 + 3 * θ ^ 2 * V) := by
        have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
        rw [h3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ r := by
        rw [hrr]; exact ENNReal.ofReal_le_ofReal (by linarith)


private theorem ofReal_euclideanSq (v : Vec d) :
    ENNReal.ofReal (euclideanSq v) = ∑ i, ‖v i‖ₑ ^ 2 := by
  unfold euclideanSq dot
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_self_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [enorm_sq_eq, sq]

private theorem euclideanSq_nonneg_timeSlice (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem aestronglyMeasurable_euclideanSq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {v : α → Vec d} (hv : ∀ i, AEStronglyMeasurable (fun x => v x i) μ) :
    AEStronglyMeasurable (fun x => euclideanSq (v x)) μ := by
  unfold euclideanSq dot
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hv i).mul (hv i)

private theorem euclideanSq_le_mul_add {η : ℝ} (hη : 0 < η) (u v : Vec d) :
    euclideanSq u ≤ (1 + η) * euclideanSq v + (1 + η⁻¹) * euclideanSq (v - u) := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have key : η * (v i - η⁻¹ * (u i - v i)) ^ 2 =
      η * v i ^ 2 - 2 * v i * (u i - v i) + η⁻¹ * (u i - v i) ^ 2 := by
    field_simp
    ring
  have h := mul_nonneg hη.le (sq_nonneg (v i - η⁻¹ * (u i - v i)))
  rw [key] at h
  simp only [Pi.sub_apply]
  nlinarith [h]

private theorem vectorRms_congr_on {B : Set (Vec d)} (hB : MeasurableSet B) {f g : Vec d → Vec d}
    (h : ∀ x ∈ B, f x = g x) : vectorRms volume B f = vectorRms volume B g := by
  unfold vectorRms
  congr 1
  exact setAverage_congr_fun hB (Eventually.of_forall fun x hx => by rw [h x hx])

private theorem vectorRms_eq (B : Set (Vec d)) (f : Vec d → Vec d) :
    vectorRms volume B f =
      Real.sqrt ((volume B).toReal⁻¹ * ∫ x in B, euclideanSq (f x)) := by
  unfold vectorRms
  rw [average_eq]
  simp [Measure.real]

private theorem vectorRms_le_of_tendsto {B : Set (Vec d)} (u : Vec d → Vec d)
    (w : ℕ → Vec d → Vec d) {c : ℝ}
    (hum : ∀ i, AEStronglyMeasurable (fun x => u x i) (volume.restrict B))
    (hwm : ∀ k i, AEStronglyMeasurable (fun x => w k x i) (volume.restrict B))
    (hw : ∀ᶠ k in atTop, ∫⁻ x in B, ENNReal.ofReal (euclideanSq (w k x)) < ⊤)
    (hq : Tendsto (fun k => ∫⁻ x in B, ENNReal.ofReal (euclideanSq (w k x - u x))) atTop (𝓝 0))
    (hbd : ∀ᶠ k in atTop, vectorRms volume B (w k) ≤ c) :
    vectorRms volume B u ≤ c := by
  set m := (volume B).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  obtain ⟨k₁, hk₁⟩ := hbd.exists
  have hc : 0 ≤ c := by
    rw [vectorRms_eq] at hk₁
    exact (Real.sqrt_nonneg _).trans hk₁
  by_cases hmz : m = 0
  · rw [vectorRms_eq, ← hm, hmz]
    simpa using hc
  have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hmz)
  have hAu := aestronglyMeasurable_euclideanSq hum
  have hconv : ∀ (v : Vec d → Vec d), (∀ i, AEStronglyMeasurable (fun x => v x i)
      (volume.restrict B)) → ∫ x in B, euclideanSq (v x) =
        (∫⁻ x in B, ENNReal.ofReal (euclideanSq (v x))).toReal := fun v hv =>
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => euclideanSq_nonneg_timeSlice _)
      (aestronglyMeasurable_euclideanSq hv)
  set A := ∫⁻ x in B, ENNReal.ofReal (euclideanSq (u x)) with hAdef
  have hmain : ∀ η : ℝ, 0 < η → A ≤ ENNReal.ofReal (1 + η) * ENNReal.ofReal (m * c ^ 2) := by
    intro η hη
    have hbound : ∀ᶠ k in atTop, A ≤ ENNReal.ofReal (1 + η) * ENNReal.ofReal (m * c ^ 2) +
        ENNReal.ofReal (1 + η⁻¹) * ∫⁻ x in B, ENNReal.ofReal (euclideanSq (w k x - u x)) := by
      filter_upwards [hw, hbd] with k hk1 hk2
      have hwk := hwm k
      have hAk : AEMeasurable (fun x => ENNReal.ofReal (euclideanSq (w k x)))
          (volume.restrict B) :=
        (aestronglyMeasurable_euclideanSq hwk).aemeasurable.ennreal_ofReal
      have hQk : AEMeasurable (fun x => ENNReal.ofReal (euclideanSq (w k x - u x)))
          (volume.restrict B) :=
        (aestronglyMeasurable_euclideanSq (v := fun x => w k x - u x)
          fun i => (hwk i).sub (hum i)).aemeasurable.ennreal_ofReal
      have h1 : A ≤ ENNReal.ofReal (1 + η) *
            (∫⁻ x in B, ENNReal.ofReal (euclideanSq (w k x))) +
          ENNReal.ofReal (1 + η⁻¹) * ∫⁻ x in B, ENNReal.ofReal (euclideanSq (w k x - u x)) := by
        rw [← lintegral_const_mul'' _ hAk, ← lintegral_const_mul'' _ hQk,
          ← lintegral_add_left' (hAk.const_mul _)]
        refine lintegral_mono fun x => ?_
        have h1 : (0 : ℝ) ≤ 1 + η := by positivity
        have h2 : (0 : ℝ) ≤ 1 + η⁻¹ := by positivity
        calc ENNReal.ofReal (euclideanSq (u x))
            ≤ ENNReal.ofReal ((1 + η) * euclideanSq (w k x) +
                (1 + η⁻¹) * euclideanSq (w k x - u x)) :=
              ENNReal.ofReal_le_ofReal (euclideanSq_le_mul_add hη _ _)
          _ = _ := by
            rw [ENNReal.ofReal_add (mul_nonneg h1 (euclideanSq_nonneg_timeSlice _))
              (mul_nonneg h2 (euclideanSq_nonneg_timeSlice _)), ENNReal.ofReal_mul h1,
              ENNReal.ofReal_mul h2]
      refine h1.trans (add_le_add (mul_le_mul' le_rfl ?_) le_rfl)
      have hak := hconv (w k) hwk
      rw [vectorRms_eq, ← hm] at hk2
      obtain ⟨-, hk3⟩ := Real.sqrt_le_iff.1 hk2
      have hk4 : ∫ x in B, euclideanSq (w k x) ≤ m * c ^ 2 := (inv_mul_le_iff₀ hmpos).1 hk3
      rw [hak] at hk4
      calc ∫⁻ x in B, ENNReal.ofReal (euclideanSq (w k x))
          = ENNReal.ofReal (∫⁻ x in B, ENNReal.ofReal (euclideanSq (w k x))).toReal :=
            (ENNReal.ofReal_toReal hk1.ne).symm
        _ ≤ ENNReal.ofReal (m * c ^ 2) := ENNReal.ofReal_le_ofReal hk4
    have hlim : Tendsto (fun k => ENNReal.ofReal (1 + η) * ENNReal.ofReal (m * c ^ 2) +
        ENNReal.ofReal (1 + η⁻¹) * ∫⁻ x in B, ENNReal.ofReal (euclideanSq (w k x - u x)))
        atTop (𝓝 (ENNReal.ofReal (1 + η) * ENNReal.ofReal (m * c ^ 2) +
          ENNReal.ofReal (1 + η⁻¹) * 0)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul hq (Or.inr ENNReal.ofReal_ne_top))
    rw [mul_zero, add_zero] at hlim
    exact ge_of_tendsto hlim hbound
  have hAfin : A ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) (hmain 1 one_pos)
  have ha : ∫ x in B, euclideanSq (u x) ≤ m * c ^ 2 := by
    rw [hconv u hum]
    refine le_of_forall_pos_le_add fun ζ hζ => ?_
    have hM : 0 ≤ m * c ^ 2 := by positivity
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) (hmain (ζ / (m * c ^ 2 + 1)) (by positivity))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal hM] at h1
    refine h1.trans ?_
    have : ζ / (m * c ^ 2 + 1) * (m * c ^ 2) ≤ ζ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [vectorRms_eq, ← hm]
  refine Real.sqrt_le_iff.2 ⟨hc, ?_⟩
  exact (inv_mul_le_iff₀ hmpos).2 ha

private theorem restrict_prod_eq (B : Set (Vec d)) (I : Set ℝ) :
    (volume.restrict B).prod (volume.restrict I) =
      (volume : Measure (Vec d × ℝ)).restrict (B ×ˢ I) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

private theorem lintegral_prod_slices {B : Set (Vec d)} {I : Set ℝ} {H : Vec d × ℝ → ℝ≥0∞}
    (hH : AEMeasurable H volume) :
    ∫⁻ z in B ×ˢ I, H z = ∫⁻ t in I, ∫⁻ x in B, H (x, t) := by
  rw [← restrict_prod_eq]
  exact lintegral_prod_symm _ (by rw [restrict_prod_eq]; exact hH.restrict)

private theorem aemeasurable_slices {B : Set (Vec d)} {I : Set ℝ} {H : Vec d × ℝ → ℝ≥0∞}
    (hH : AEMeasurable H volume) :
    AEMeasurable (fun t => ∫⁻ x in B, H (x, t)) (volume.restrict I) := by
  have : AEMeasurable H ((volume.restrict B).prod (volume.restrict I)) := by
    rw [restrict_prod_eq]; exact hH.restrict
  exact this.lintegral_prod_left'


private theorem exists_subseq_ae_tendsto_slice {g : Fin d → Vec d × ℝ → ℝ}
    (hg : ∀ i, MemLp (g i) 2 volume) {B : Set (Vec d)} {I : Set ℝ} (hBfin : volume B ≠ ⊤)
    (hIfin : volume I ≠ ⊤) {κ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}
    (hκ : ∀ n, IsSupportedTimeKernel (κ n) (ε n)) (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ t ∂(volume.restrict I),
      Tendsto (fun k => ∫⁻ x in B,
        ∑ i, ‖timeMollify (κ (φ k)) (g i) (x, t) - g i (x, t)‖ₑ ^ 2) atTop (𝓝 0) := by
  have hFm : ∀ n i, AEMeasurable (fun z => ‖timeMollify (κ n) (g i) z - g i z‖ₑ ^ 2) volume :=
    fun n i => (((aestronglyMeasurable_timeMollify (hκ n).1 (hg i).aestronglyMeasurable).sub
      (hg i).aestronglyMeasurable).enorm).pow_const 2
  have hFsum : ∀ n, AEMeasurable (fun z => ∑ i, ‖timeMollify (κ n) (g i) z - g i z‖ₑ ^ 2)
      volume := fun n => Finset.aemeasurable_fun_sum _ fun i _ => hFm n i
  have hDm : ∀ n, AEMeasurable (fun t => ∫⁻ x in B,
      ∑ i, ‖timeMollify (κ n) (g i) (x, t) - g i (x, t)‖ₑ ^ 2) (volume.restrict I) :=
    fun n => aemeasurable_slices (hFsum n)
  have hEfin : volume (B ×ˢ I) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hBfin hIfin
  have hD : Tendsto (fun n => ∫⁻ t in I, ∫⁻ x in B,
      ∑ i, ‖timeMollify (κ n) (g i) (x, t) - g i (x, t)‖ₑ ^ 2) atTop (𝓝 0) := by
    have e : ∀ n, ∫⁻ t in I, ∫⁻ x in B,
        ∑ i, ‖timeMollify (κ n) (g i) (x, t) - g i (x, t)‖ₑ ^ 2 =
        ∑ i, ∫⁻ z in B ×ˢ I, ‖timeMollify (κ n) (g i) z - g i z‖ₑ ^ 2 := fun n => by
      rw [← lintegral_prod_slices (hFsum n), lintegral_finsetSum' _ fun i _ =>
        (hFm n i).restrict]
    simp_rw [e]
    have := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_lintegral_timeMollify_sub (hg i) hEfin hκ hε
    simpa using this
  have hev : ∀ k : ℕ, ∀ᶠ n in atTop, ∫⁻ t in I, ∫⁻ x in B,
      ∑ i, ‖timeMollify (κ n) (g i) (x, t) - g i (x, t)‖ₑ ^ 2 ≤ (2⁻¹ : ℝ≥0∞) ^ k := fun k =>
    ENNReal.tendsto_nhds_zero.1 hD _ (pos_iff_ne_zero.2 (by simp))
  obtain ⟨φ, hφ, hφk⟩ := Filter.extraction_forall_of_eventually hev
  refine ⟨φ, hφ, ?_⟩
  have hsum : ∫⁻ t in I, ∑' k, ∫⁻ x in B,
      ∑ i, ‖timeMollify (κ (φ k)) (g i) (x, t) - g i (x, t)‖ₑ ^ 2 ≠ ⊤ := by
    rw [lintegral_tsum fun k => hDm (φ k)]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hφk)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  have hae := ae_lt_top' (AEMeasurable.tsum fun k => hDm (φ k)) hsum
  filter_upwards [hae] with t ht
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne

private theorem ae_slices_good {g : Fin d → Vec d × ℝ → ℝ} (hg : ∀ i, MemLp (g i) 2 volume)
    {B : Set (Vec d)} {I : Set ℝ} {κ : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}
    (hκ : ∀ n, IsSupportedTimeKernel (κ n) (ε n)) :
    ∀ᵐ t ∂(volume.restrict I),
      (∀ n, ∫⁻ x in B, ∑ i, ‖timeMollify (κ n) (g i) (x, t)‖ₑ ^ 2 < ⊤) ∧
      (∀ n i, AEStronglyMeasurable (fun x => timeMollify (κ n) (g i) (x, t)) volume) ∧
      (∀ i, AEStronglyMeasurable (fun x => g i (x, t)) volume) := by
  have hm : ∀ n i, AEStronglyMeasurable (timeMollify (κ n) (g i)) volume := fun n i =>
    aestronglyMeasurable_timeMollify (hκ n).1 (hg i).aestronglyMeasurable
  have h1 : ∀ n, ∀ᵐ t ∂(volume.restrict I),
      ∫⁻ x in B, ∑ i, ‖timeMollify (κ n) (g i) (x, t)‖ₑ ^ 2 < ⊤ := by
    intro n
    have hHm : AEMeasurable (fun z => ∑ i, ‖timeMollify (κ n) (g i) z‖ₑ ^ 2) volume :=
      Finset.aemeasurable_fun_sum _ fun i _ => ((hm n i).enorm).pow_const 2
    refine ae_lt_top' (aemeasurable_slices hHm) ?_
    rw [← lintegral_prod_slices hHm, lintegral_finsetSum' _ fun i _ =>
      (((hm n i).enorm).pow_const 2).restrict]
    refine ne_top_of_le_ne_top ?_ (Finset.sum_le_sum fun i _ =>
      (setLIntegral_le_lintegral _ _).trans
        (lintegral_enorm_sq_timeMollify_le (hκ n).1 (hκ n).2.1 (lintegral_ofReal_kernel (hκ n))
          (hg i).aestronglyMeasurable))
    refine (ENNReal.sum_lt_top.2 fun i _ => ?_).ne
    rw [lintegral_enorm_sq_eq_eLpNorm (hg i).aestronglyMeasurable]
    exact ENNReal.pow_lt_top (hg i).eLpNorm_lt_top
  have h2 : ∀ᵐ t ∂(volume.restrict I), ∀ n i,
      AEStronglyMeasurable (fun x => timeMollify (κ n) (g i) (x, t)) volume := by
    rw [ae_all_iff]; intro n
    rw [ae_all_iff]; intro i
    exact ae_restrict_of_ae (hm n i).prodMk_right
  have h3 : ∀ᵐ t ∂(volume.restrict I), ∀ i, AEStronglyMeasurable (fun x => g i (x, t)) volume := by
    rw [ae_all_iff]; intro i
    exact ae_restrict_of_ae (hg i).aestronglyMeasurable.prodMk_right
  filter_upwards [ae_all_iff.2 h1, h2, h3] with t a b c using ⟨a, b, c⟩


private theorem measurableSet_euclideanBall_zero (R : ℝ) :
    MeasurableSet (ball (0 : Vec d) R) := by
  have hc : Continuous fun x : Vec d => euclideanNorm (x - 0) := by
    simp only [sub_zero, euclideanNorm, euclideanSq, dot]
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul (continuous_apply i))
  exact measurableSet_lt hc.measurable measurable_const

private theorem volume_euclideanBall_zero_ne_top (R : ℝ) : volume (ball (0 : Vec d) R) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Vec d)) (r := R)).ne
    (measure_mono fun x hx => ?_)
  have hx' : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at hx'
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg ((Real.sqrt_nonneg _).trans hx'.le)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact (abs_apply_le_euclideanNorm x i).trans hx'.le

/-- **Passage of the slice bound to the limit of the time mollification.** If the backward time
mollifications `ε⁻¹ ρ₀(· / ε) ⋆ₜ G`, `ε = 1 / (n + 1)`, of a square-integrable field `G` on
`B_R × (α, β]` have normalized `L²(B_R)` slice norm at most `c` for almost every `t ∈ (γ, β]` and
all large `n`, where `α < γ`, then so does `G`. This is the strong `L²(B_R × (γ, β])` convergence of
the mollifications, a subsequence converging for almost every `t` in `L²(B_R)`. -/
theorem timeMollify_slice_limit (ρ₀ : ℝ → ℝ) (hρ₀ : IsTimeMollifier ρ₀) (R α γ β : ℝ)
    (hαγ : α < γ) (G : Vec d × ℝ → Vec d)
    (hG : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc α β)))
    (c : ℝ)
    (hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂(volume.restrict (Ioc γ β)),
      vectorRms volume (ball (0 : Vec d) R)
        (fun x => timeMollifyVec (timeMollifierScale ρ₀ (1 / ((n : ℝ) + 1))) G (x, t)) ≤ c) :
    ∀ᵐ t ∂(volume.restrict (Ioc γ β)),
      vectorRms volume (ball (0 : Vec d) R) (fun x => G (x, t)) ≤ c := by
  set B : Set (Vec d) := ball (0 : Vec d) R with hBdef
  set I : Set ℝ := Ioc γ β with hIdef
  have hBm : MeasurableSet B := measurableSet_euclideanBall_zero R
  have hBfin : volume B ≠ ⊤ := volume_euclideanBall_zero_ne_top R
  have hIfin : volume I ≠ ⊤ := measure_Ioc_lt_top.ne
  have hSm : MeasurableSet (B ×ˢ Ioc α β) := hBm.prod measurableSet_Ioc
  set g : Fin d → Vec d × ℝ → ℝ := fun i => (B ×ˢ Ioc α β).indicator (fun z => G z i) with hgdef
  have hg : ∀ i, MemLp (g i) 2 volume := fun i => (memLp_indicator_iff_restrict hSm).2 (hG i)
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  set κ : ℕ → ℝ → ℝ := fun n => timeMollifierScale ρ₀ (ε n) with hκdef
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hκ : ∀ n, IsSupportedTimeKernel (κ n) (ε n) := fun n =>
    isSupportedTimeKernel_timeMollifierScale hρ₀ (hεpos n)
  have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ, hφ, hlim⟩ := exists_subseq_ae_tendsto_slice hg hBfin hIfin hκ hε
  have hgood := ae_slices_good (B := B) (I := I) hg hκ
  have hK : ∀ᶠ k in atTop, ε (φ k) < γ - α :=
    (hε.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (sub_pos.2 hαγ))
  have hbφ : ∀ᶠ k in atTop, ∀ᵐ t ∂(volume.restrict I),
      vectorRms volume B (fun x => timeMollifyVec (κ (φ k)) G (x, t)) ≤ c :=
    hφ.tendsto_atTop.eventually hbound
  obtain ⟨K, hK'⟩ := eventually_atTop.1 (hK.and hbφ)
  have hall : ∀ᵐ t ∂(volume.restrict I), ∀ k, K ≤ k →
      vectorRms volume B (fun x => timeMollifyVec (κ (φ k)) G (x, t)) ≤ c := by
    rw [ae_all_iff]
    intro k
    by_cases hk : K ≤ k
    · filter_upwards [(hK' k hk).2] with t ht _ using ht
    · exact Eventually.of_forall fun t h => absurd h hk
  filter_upwards [hlim, hgood, hall, ae_restrict_mem measurableSet_Ioc] with t ht1 ht2 ht3 htI
  obtain ⟨hfin, hmeas, hmeasg⟩ := ht2
  have htI' : t ∈ I := htI
  -- the extension agrees with `G` on `B × (γ, β]`
  have hgG : ∀ x ∈ B, ∀ i, g i (x, t) = G (x, t) i := fun x hx i =>
    Set.indicator_of_mem (show (x, t) ∈ B ×ˢ Ioc α β from
      ⟨hx, ⟨hαγ.trans htI'.1, htI'.2⟩⟩) _
  have hmoll : ∀ k, ε (φ k) < γ - α → ∀ x ∈ B, ∀ i,
      timeMollify (κ (φ k)) (g i) (x, t) = timeMollify (κ (φ k)) (fun w => G w i) (x, t) := by
    intro k hk x hx i
    unfold timeMollify
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases hs : s ∈ Icc 0 (ε (φ k))
    · have hmem : (x, t - s) ∈ B ×ˢ Ioc α β := by
        refine ⟨hx, ?_, ?_⟩
        · have := hs.2; have := htI'.1; simp only; linarith
        · have := hs.1; have := htI'.2; simp only; linarith
      simp only [hgdef, Set.indicator_of_mem hmem]
    · simp [(hκ (φ k)).2.2.2 s hs]
  have hrmsu : vectorRms volume B (fun x => G (x, t)) = vectorRms volume B (fun x i => g i (x, t)) :=
    vectorRms_congr_on hBm fun x hx => funext fun i => (hgG x hx i).symm
  rw [hrmsu]
  refine vectorRms_le_of_tendsto (u := fun x i => g i (x, t))
    (w := fun k x i => timeMollify (κ (φ k)) (g i) (x, t)) ?_ ?_ ?_ ?_ ?_
  · exact fun i => (hmeasg i).mono_measure Measure.restrict_le_self
  · exact fun k i => (hmeas (φ k) i).mono_measure Measure.restrict_le_self
  · exact Eventually.of_forall fun k => by
      simp_rw [ofReal_euclideanSq]
      exact hfin (φ k)
  · simpa [ofReal_euclideanSq] using ht1
  · filter_upwards [hK, eventually_ge_atTop K] with k hk1 hk2
    calc vectorRms volume B (fun x i => timeMollify (κ (φ k)) (g i) (x, t))
        = vectorRms volume B (fun x => timeMollifyVec (κ (φ k)) G (x, t)) :=
          vectorRms_congr_on hBm fun x hx => funext fun i => hmoll k hk1 x hx i
      _ ≤ c := ht3 k hk2

end QSH
