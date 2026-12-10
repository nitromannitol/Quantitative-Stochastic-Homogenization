import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Law

/-!
# Theorem 5.32, (5.137) ⇐ (5.138) for the heat-kernel part of `F_m`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32 (AKM 15041-15055 and 15127-15137).

Filled gap (AKM 15134-15137, 'elementary to verify'): the arguments for `F_m = F − Φ_m∫F`, verified
by linearity: the compactly supported part by the `C_c^∞` chain, the heat-kernel part by
Theorem 4.1-type bounds.

This file is the heat-kernel part of the reduction (5.137) ⇐ (5.138), whose statement is linear in
the test field: for `v ∈ ℝ^d`, `m ≥ 1`, `|e| < 1` and `η < 1`,

`r^{d/2}∫ Φ_m(x) v·∇φ_e(rx) dx - r^{d/2}∫ Φ_m(x) v·∇(φ_e ∗ Φ_{r^η})(rx) dx → 0` in probability

(`tendstoInMeasure_correctorFluctuation_sub_smoothed_heatKernel`). The inputs are Theorem 4.1,
(4.2), at every centre (`osBound_lemma536AverageVersion_sub`) and Lemma A.4
(`osBound_integral_mul_lemma536`). After the change of variables the difference is
`r^{d/2} v·(∫ Φ_{rm} ∇φ_e - ∫ Φ_{√(r²m² + r^{2η})} ∇φ_e)`, by the semigroup property
(`integral_heatKernel_smul_heatAverage`); with `ρ₀ = rm/2` the semigroup property again writes it as
`r^{d/2} v·∫ (Φ_α - Φ_β)(z) ∇(φ_e ∗ Φ_{ρ₀})(z) dz`, `α² = r²m² - ρ₀²`, `β² = α² + r^{2η}`. By
Theorem 4.1 at every centre and Lemma A.4 this is `O_1(C m^{-d/2} ‖Φ_α - Φ_β‖_{L¹})`, and
`‖Φ_α - Φ_β‖_{L¹} → 0` since `β/α → 1` (`tendsto_integral_abs_heatKernel_sub`).
-/

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ### The semigroup property for heat averages of a field -/

theorem continuous_heatKernel_zero (A : ℝ) : Continuous (heatKernel (0 : Vec d) A) := by
  unfold heatKernel euclideanHeatKernel euclideanSq dot
  fun_prop

/-- **The semigroup property, componentwise**: for `g` integrable against every Gaussian,
`∫ Φ_{0,A}(z) (∫ Φ_{z,σ} g_j) dz = ∫ Φ_{0,√(A²+σ²)} g_j`, the left integrand being integrable. -/
theorem integral_heatKernel_mul_heatAverage_apply {g : Vec d → Vec d} (hgm : Measurable g)
    (hg : ∀ s : ℝ, 0 < s → ∀ (x : Vec d) (j : Fin d),
      Integrable (fun y => euclideanHeatKernel s (x - y) * |g y j|))
    {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) (j : Fin d) :
    Integrable (fun z => heatKernel 0 A z * ∫ w, heatKernel z σ w * g w j) ∧
    ∫ z, heatKernel 0 A z * ∫ w, heatKernel z σ w * g w j =
      ∫ w, heatKernel 0 (Real.sqrt (A ^ 2 + σ ^ 2)) w * g w j := by
  set f : Vec d × Vec d → ℝ := fun p => heatKernel 0 A p.1 * (heatKernel p.1 σ p.2 * g p.2 j)
    with hf
  have hkc : Continuous (fun p : Vec d × Vec d => heatKernel p.1 σ p.2) := by
    unfold heatKernel euclideanHeatKernel euclideanSq dot
    fun_prop
  have hfm : AEStronglyMeasurable f (volume.prod volume) :=
    (((continuous_heatKernel_zero A).measurable.comp measurable_fst).mul (hkc.measurable.mul
      (((measurable_pi_apply j).comp hgm).comp measurable_snd))).aestronglyMeasurable
  have hR : ∀ w : Vec d, ∫ z, heatKernel (0 : Vec d) A z * heatKernel z σ w =
      heatKernel 0 (Real.sqrt (A ^ 2 + σ ^ 2)) w :=
    fun w => integral_heatKernel_mul_heatKernel hA hσ 0 w
  have hRi : ∀ w : Vec d,
      Integrable (fun z => heatKernel (0 : Vec d) A z * heatKernel z σ w) := fun w => by
    refine Integrable.of_integral_ne_zero ?_
    rw [hR w]
    exact (heatKernel_pos 0 (Real.sqrt_pos.mpr (by positivity)) w).ne'
  have hgR : Integrable (fun w => heatKernel 0 (Real.sqrt (A ^ 2 + σ ^ 2)) w * |g w j|) := by
    refine (hg (Real.sqrt (A ^ 2 + σ ^ 2) ^ 2) (by positivity) 0 j).congr
      (Eventually.of_forall fun w => ?_)
    simp only [heatKernel]
    rw [show (0 : Vec d) - w = -(w - 0) by abel, euclideanHeatKernel_neg]
  have hfi : Integrable f (volume.prod volume) := by
    rw [integrable_prod_iff' hfm]
    refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · refine ((hRi w).mul_const (g w j)).congr (Eventually.of_forall fun z => ?_)
      simp only [hf]
      ring
    · refine hgR.congr (Eventually.of_forall fun w => ?_)
      simp only [hf, norm_mul, Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg _ _ _)]
      rw [← hR w, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  have hleft : ∀ z, ∫ w, f (z, w) = heatKernel 0 A z * ∫ w, heatKernel z σ w * g w j :=
    fun z => by simp only [hf]; rw [integral_const_mul]
  have hright : ∀ w, ∫ z, f (z, w) = heatKernel 0 (Real.sqrt (A ^ 2 + σ ^ 2)) w * g w j :=
    fun w => by
      simp only [hf]
      rw [← hR w, ← integral_mul_const]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
  refine ⟨hfi.integral_prod_left.congr (Eventually.of_forall hleft), ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall hleft), integral_integral_swap hfi]
  exact integral_congr_ae (Eventually.of_forall hright)

/-- **The semigroup property for heat averages of a field**: for `g` integrable against every
Gaussian, `∫ Φ_{0,A}(z) (∫ Φ_{z,σ} g) dz = ∫ Φ_{0,√(A²+σ²)} g`, the left integrand being
integrable. -/
theorem integral_heatKernel_smul_heatAverage {g : Vec d → Vec d} (hgm : Measurable g)
    (hg : ∀ s : ℝ, 0 < s → ∀ (x : Vec d) (j : Fin d),
      Integrable (fun y => euclideanHeatKernel s (x - y) * |g y j|))
    {A σ : ℝ} (hA : 0 < A) (hσ : 0 < σ) :
    Integrable (fun z => heatKernel 0 A z • ∫ w, heatKernel z σ w • g w) ∧
    ∫ z, heatKernel 0 A z • ∫ w, heatKernel z σ w • g w =
      ∫ w, heatKernel 0 (Real.sqrt (A ^ 2 + σ ^ 2)) w • g w := by
  have hin : ∀ (x : Vec d) (ρ : ℝ), 0 < ρ → ∀ j : Fin d,
      Integrable (fun w => heatKernel x ρ w * g w j) := by
    intro x ρ hρ j
    refine (hg (ρ ^ 2) (by positivity) x j).mono'
      ((measurable_heatKernel x ρ).aestronglyMeasurable.mul
        ((measurable_pi_apply j).comp hgm).aestronglyMeasurable)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg x ρ w)]
    simp only [heatKernel]
    rw [show x - w = -(w - x) by abel, euclideanHeatKernel_neg]
  have hev : ∀ (x : Vec d) (ρ : ℝ), 0 < ρ → ∀ j : Fin d,
      (∫ w, heatKernel x ρ w • g w) j = ∫ w, heatKernel x ρ w * g w j := by
    intro x ρ hρ j
    rw [eval_integral (f := fun w => heatKernel x ρ w • g w) (fun k => (hin x ρ hρ k)) j]
    rfl
  have hc : ∀ j, (fun z => (heatKernel 0 A z • ∫ w, heatKernel z σ w • g w) j) =
      fun z => heatKernel 0 A z * ∫ w, heatKernel z σ w * g w j := fun j => by
    funext z
    rw [Pi.smul_apply, smul_eq_mul, hev z σ hσ j]
  have hI : Integrable (fun z => heatKernel 0 A z • ∫ w, heatKernel z σ w • g w) := by
    refine integrable_pi_iff.mpr fun j => ?_
    rw [hc j]
    exact (integral_heatKernel_mul_heatAverage_apply hgm hg hA hσ j).1
  refine ⟨hI, ?_⟩
  funext j
  rw [eval_integral (fun k => integrable_pi_iff.mp hI k) j, hc j,
    (integral_heatKernel_mul_heatAverage_apply hgm hg hA hσ j).2,
    hev 0 _ (Real.sqrt_pos.mpr (by positivity)) j]

/-! ### `‖Φ_α - Φ_β‖_{L¹} → 0` as `β/α → 1` -/

/-- `ContinuousAt (s ↦ Φ_{0,s}(u))` at `s = 1`. -/
theorem continuousAt_heatKernel_one (u : Vec d) :
    ContinuousAt (fun s : ℝ => heatKernel (0 : Vec d) s u) 1 := by
  unfold heatKernel euclideanHeatKernel
  refine ContinuousAt.mul (ContinuousAt.rpow_const (by fun_prop) (Or.inl (by positivity)))
    (ContinuousAt.rexp (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)))

/-- For `1 ≤ s ≤ 2`, `Φ_{0,s}(u) ≤ (4π)^{-d/2} e^{-|u|²/16}`. -/
theorem heatKernel_le_of_mem_Icc (u : Vec d) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    heatKernel (0 : Vec d) s u ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq u / 16) := by
  unfold heatKernel euclideanHeatKernel
  rw [sub_zero]
  have hu := euclideanSq_nonneg_gt u
  refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
  · refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
    have hs2' : (1 : ℝ) ≤ s ^ 2 := by nlinarith
    have := Real.pi_pos
    nlinarith
  · refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hu (by positivity) (by nlinarith)

/-- **`‖Φ_α - Φ_{√(α²+t)}‖_{L¹} → 0` when `t/α² → 0`**: by the scaling `Φ_{0,αs}(αu) =
α^{-d} Φ_{0,s}(u)` the norm is `‖Φ_1 - Φ_{√(1+t/α²)}‖_{L¹}`, which tends to `0` by dominated
convergence. -/
theorem tendsto_integral_abs_heatKernel_sub {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {α t : ι → ℝ}
    (hα : ∀ᶠ i in l, 0 < α i) (ht : ∀ i, 0 ≤ t i)
    (hlim : Tendsto (fun i => t i / α i ^ 2) l (𝓝 0)) :
    Tendsto (fun i => ∫ z, |heatKernel (0 : Vec d) (α i) z -
      heatKernel 0 (Real.sqrt (α i ^ 2 + t i)) z|) l (𝓝 0) := by
  set q : ι → ℝ := fun i => t i / α i ^ 2 with hqdef
  have hq0 : ∀ i, 0 ≤ q i := fun i => div_nonneg (ht i) (sq_nonneg _)
  -- the scaling
  have hscale : ∀ i, 0 < α i → ∫ z, |heatKernel (0 : Vec d) (α i) z -
      heatKernel 0 (Real.sqrt (α i ^ 2 + t i)) z| =
      ∫ u, |heatKernel (0 : Vec d) 1 u - heatKernel 0 (Real.sqrt (1 + q i)) u| := by
    intro i ha
    have hsq : Real.sqrt (α i ^ 2 + t i) = α i * Real.sqrt (1 + q i) := by
      rw [show α i ^ 2 + t i = α i ^ 2 * (1 + q i) by
        simp only [hqdef]; field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
    have hk : ∀ (s : ℝ), 0 < s → ∀ u : Vec d, heatKernel (0 : Vec d) (α i * s) (α i • u) =
        α i ^ (-(d : ℝ)) * heatKernel 0 s u := fun s hs u => by
      have h := heatKernel_smul (0 : Vec d) u ha hs
      rwa [smul_zero] at h
    have h := Measure.integral_comp_smul (volume : Measure (Vec d))
      (fun z => |heatKernel (0 : Vec d) (α i) z - heatKernel 0 (Real.sqrt (α i ^ 2 + t i)) z|)
      (α i)
    rw [Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos ha d)), smul_eq_mul] at h
    have h1 : ∀ u : Vec d, |heatKernel (0 : Vec d) (α i) (α i • u) -
        heatKernel 0 (Real.sqrt (α i ^ 2 + t i)) (α i • u)| =
        α i ^ (-(d : ℝ)) * |heatKernel (0 : Vec d) 1 u -
          heatKernel 0 (Real.sqrt (1 + q i)) u| := fun u => by
      have hk1 : heatKernel (0 : Vec d) (α i) (α i • u) = α i ^ (-(d : ℝ)) * heatKernel 0 1 u := by
        simpa only [mul_one] using hk 1 one_pos u
      rw [hsq, hk _ (Real.sqrt_pos.mpr (by linarith [hq0 i])) u, hk1, ← mul_sub, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos ha _)]
    simp only [h1, integral_const_mul] at h
    have hne : (α i ^ d)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero d ha.ne')
    rw [Real.rpow_neg ha.le, Real.rpow_natCast] at h
    exact (mul_left_cancel₀ hne h).symm
  refine Tendsto.congr' (hα.mono fun i hi => (hscale i hi).symm) ?_
  -- dominated convergence
  set B : Vec d → ℝ := fun u => heatKernel (0 : Vec d) 1 u +
    (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq u / 16) with hBdef
  have hBi : Integrable B :=
    (integrable_heatKernel 0 one_pos).add
      ((integrable_exp_neg_euclideanSq_div_gt (by norm_num : (0 : ℝ) < 16)).const_mul _)
  have hs : Tendsto (fun i => Real.sqrt (1 + q i)) l (𝓝 1) := by
    have hc : Continuous (fun x : ℝ => Real.sqrt (1 + x)) :=
      (continuous_const.add continuous_id).sqrt
    have h := (hc.tendsto 0).comp hlim
    simpa [Function.comp_def, hqdef] using h
  have hle3 : ∀ᶠ i in l, q i ≤ 3 := hlim.eventually (ge_mem_nhds (by norm_num))
  have h0 := tendsto_integral_filter_of_dominated_convergence (μ := volume) B
    (F := fun i u => |heatKernel (0 : Vec d) 1 u - heatKernel 0 (Real.sqrt (1 + q i)) u|)
    (f := fun _ => 0)
    (Eventually.of_forall fun i => (((continuous_heatKernel_zero 1).sub
      (continuous_heatKernel_zero _)).abs).aestronglyMeasurable)
    (hle3.mono fun i hi => Eventually.of_forall fun u => by
      have hs1 : 1 ≤ Real.sqrt (1 + q i) := by
        have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + q i by linarith [hq0 i])
        rwa [Real.sqrt_one] at h
      have hs2 : Real.sqrt (1 + q i) ≤ 2 := by
        have h := Real.sqrt_le_sqrt (show 1 + q i ≤ (2 : ℝ) ^ 2 by linarith)
        rwa [Real.sqrt_sq (by norm_num)] at h
      rw [Real.norm_eq_abs, abs_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (heatKernel_nonneg _ _ _), abs_of_nonneg (heatKernel_nonneg _ _ _)]
      exact add_le_add le_rfl (heatKernel_le_of_mem_Icc u hs1 hs2))
    hBi (Eventually.of_forall fun u => by
      have h := ((continuousAt_heatKernel_one u).tendsto.comp hs).const_sub
        (heatKernel (0 : Vec d) 1 u)
      rw [sub_self] at h
      simpa [Function.comp_def] using h.abs)
  simpa using h0


/-! ### The heat-kernel part, deterministically -/

theorem dot_smul_left_eq_dotCLM (c : ℝ) (v w : Vec d) : dot (c • v) w = dotCLM v (c • w) := by
  rw [dotCLM_apply]
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The change of variables for the test field `Φ_m v`:
`∫ (Φ_m(x) v)·K(rx) dx = v·∫ Φ_{rm} K`, the left integrand being integrable. -/
theorem integral_dot_heatKernel_smul_comp_smul {K : Vec d → Vec d} {r m : ℝ} (hr : 0 < r)
    (hm : 0 < m) (hK : Integrable (fun y => heatKernel 0 (r * m) y • K y)) (v : Vec d) :
    Integrable (fun x => dot (heatKernel 0 m x • v) (K (r • x))) ∧
    ∫ x, dot (heatKernel 0 m x • v) (K (r • x)) = dot v (∫ y, heatKernel 0 (r * m) y • K y) := by
  have hI : Integrable (fun x => heatKernel 0 m x • K (r • x)) := by
    refine ((hK.comp_smul hr.ne').smul (r ^ d)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.smul_apply]
    rw [heatKernel_zero_smul x hr hm, smul_smul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero d hr.ne'), one_mul]
  refine ⟨((dotCLM v).integrable_comp hI).congr (Eventually.of_forall fun x => ?_), ?_⟩
  · simp only [dot_smul_left_eq_dotCLM]
  · simp only [dot_smul_left_eq_dotCLM]
    rw [(dotCLM v).integral_comp_comm hI, integral_heatKernel_smul_comp_smul K hr hm, dotCLM_apply]

/-- **The semigroup identity of the heat-kernel part**: for `0 < ρ₀ < A`, `α = √(A² - ρ₀²)` and
`β = √(α² + ρ²)`, `∫ Φ_{0,A} g - ∫ Φ_{0,A}(y) (∫ Φ_{y,ρ} g) dy =
∫ (Φ_{0,α} - Φ_{0,β})(z) (∫ Φ_{z,ρ₀} g) dz`, the integrands being integrable. -/
theorem integral_heatKernel_smul_sub_heatAverage {g : Vec d → Vec d} (hgm : Measurable g)
    (hg : ∀ s : ℝ, 0 < s → ∀ (x : Vec d) (j : Fin d),
      Integrable (fun y => euclideanHeatKernel s (x - y) * |g y j|))
    {A ρ ρ₀ : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (hρ₀ : 0 < ρ₀) (hρ₀A : ρ₀ < A) :
    Integrable (fun y => heatKernel 0 A y • ∫ w, heatKernel y ρ w • g w) ∧
    Integrable (fun z => (heatKernel 0 (Real.sqrt (A ^ 2 - ρ₀ ^ 2)) z -
        heatKernel 0 (Real.sqrt (Real.sqrt (A ^ 2 - ρ₀ ^ 2) ^ 2 + ρ ^ 2)) z) •
        ∫ w, heatKernel z ρ₀ w • g w) ∧
    (∫ y, heatKernel 0 A y • g y) - (∫ y, heatKernel 0 A y • ∫ w, heatKernel y ρ w • g w) =
      ∫ z, (heatKernel 0 (Real.sqrt (A ^ 2 - ρ₀ ^ 2)) z -
        heatKernel 0 (Real.sqrt (Real.sqrt (A ^ 2 - ρ₀ ^ 2) ^ 2 + ρ ^ 2)) z) •
        ∫ w, heatKernel z ρ₀ w • g w := by
  have hA2 : 0 < A ^ 2 - ρ₀ ^ 2 := by nlinarith
  set α := Real.sqrt (A ^ 2 - ρ₀ ^ 2) with hαdef
  have hα2 : α ^ 2 = A ^ 2 - ρ₀ ^ 2 := Real.sq_sqrt hA2.le
  have hα : 0 < α := Real.sqrt_pos.mpr hA2
  set β := Real.sqrt (α ^ 2 + ρ ^ 2) with hβdef
  have hβ : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hβ2 : β ^ 2 = α ^ 2 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨i1, e1⟩ := integral_heatKernel_smul_heatAverage hgm hg hα hρ₀
  obtain ⟨i2, e2⟩ := integral_heatKernel_smul_heatAverage hgm hg hA hρ
  obtain ⟨i3, e3⟩ := integral_heatKernel_smul_heatAverage hgm hg hβ hρ₀
  have h1 : Real.sqrt (α ^ 2 + ρ₀ ^ 2) = A := by
    rw [hα2, sub_add_cancel, Real.sqrt_sq hA.le]
  have h3 : Real.sqrt (β ^ 2 + ρ₀ ^ 2) = Real.sqrt (A ^ 2 + ρ ^ 2) := by
    rw [hβ2, hα2]
    congr 1
    ring
  rw [h1] at e1
  rw [h3] at e3
  have hsub : (fun z => (heatKernel 0 α z - heatKernel 0 β z) • ∫ w, heatKernel z ρ₀ w • g w) =
      fun z => heatKernel 0 α z • (∫ w, heatKernel z ρ₀ w • g w) -
        heatKernel 0 β z • ∫ w, heatKernel z ρ₀ w • g w := by
    funext z
    rw [sub_smul]
  refine ⟨i2, by rw [hsub]; exact i1.sub i3, ?_⟩
  rw [hsub, integral_sub i1 i3, e1, e2, e3]

/-- `|v·∫ k H| ≤ |v| ∫ G N` when `|k||H| ≤ G N`. -/
theorem abs_dot_integral_smul_le {k : Vec d → ℝ} {H : Vec d → Vec d} {G N : Vec d → ℝ}
    (hkH : Integrable (fun z => k z • H z)) (hGN : Integrable (fun z => G z * N z))
    (hle : ∀ z, |k z| * euclideanNorm (H z) ≤ G z * N z) (v : Vec d) :
    |dot v (∫ z, k z • H z)| ≤ euclideanNorm v * ∫ z, G z * N z := by
  rw [← dotCLM_apply, ← (dotCLM v).integral_comp_comm hkH]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
    (hGN.const_mul _) (Eventually.of_forall fun z => ?_)
  have h : dotCLM v (k z • H z) = k z * dot v (H z) := by
    rw [dotCLM_apply]
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only
  rw [h, abs_mul]
  calc |k z| * |dot v (H z)| ≤ |k z| * (euclideanNorm v * euclideanNorm (H z)) :=
        mul_le_mul_of_nonneg_left (BaseExponent.abs_dot_le _ _) (abs_nonneg _)
    _ = euclideanNorm v * (|k z| * euclideanNorm (H z)) := by ring
    _ ≤ euclideanNorm v * (G z * N z) :=
        mul_le_mul_of_nonneg_left (hle z) (euclideanNorm_nonneg _)

/-! ### The heat-kernel part tends to `0` in probability -/

/-- **(5.137) ⇐ (5.138) for the heat-kernel part `Φ_m v` of `F_m`**: for `|e| < 1`, `m ≥ 1` and
`η < 1`, `r^{d/2}∫ Φ_m(x)v·∇φ_e(rx) dx - r^{d/2}∫ Φ_m(x)v·∇(φ_e ∗ Φ_{r^η})(rx) dx → 0` in
probability. With `ρ₀ = rm/2`, the difference is `r^{d/2} v·∫ (Φ_α - Φ_β) ∇(φ_e ∗ Φ_{ρ₀})`
(`integral_heatKernel_smul_sub_heatAverage`), bounded by
`r^{d/2}(|v| + 1) ∫ G |∇(φ_e ∗ Φ_{ρ₀})|`, `G = |Φ_α - Φ_β| + r^{-1}Φ_1`; this is
`O_1(C (|v| + 1) (m/2)^{-d/2} (‖Φ_α - Φ_β‖_{L¹} + r^{-1}))` by Theorem 4.1 at every centre
(`osBound_lemma536AverageVersion_sub`) and Lemma A.4 (`osBound_integral_mul_lemma536`). -/
theorem tendstoInMeasure_correctorFluctuation_sub_smoothed_heatKernel (hd : 2 ≤ d)
    (hΛ : 1 < Λ) {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (S : HomogenizationData P) {e : Vec d} (he : euclideanNorm e < 1) (v : Vec d) {m : ℝ}
    (hm : 1 ≤ m) {η : ℝ} (hη : η < 1) :
    TendstoInMeasure P (fun r a => correctorFluctuation S e r (fun x => heatKernel 0 m x • v) a -
      smoothedCorrectorFluctuation S e η r (fun x => heatKernel 0 m x • v) a) atTop 0 := by
  have := hP.1
  have hm0 : 0 < m := by linarith
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨C, hC, hOs⟩ := osBound_lemma536AverageVersion_sub hd hΛ one_pos one_lt_two
  set L : ℝ := lemmaA4Const 1 with hLdef
  have hL : 0 < L := lt_of_lt_of_le one_pos (one_le_lemmaA4Const one_pos)
  set ρ₀ : ℝ → ℝ := fun r => r * m / 2 with hρ₀def
  set α : ℝ → ℝ := fun r => Real.sqrt ((r * m) ^ 2 - ρ₀ r ^ 2) with hαdef
  set β : ℝ → ℝ := fun r => Real.sqrt (α r ^ 2 + (r ^ η) ^ 2) with hβdef
  set k : ℝ → Vec d → ℝ := fun r z => heatKernel 0 (α r) z - heatKernel 0 (β r) z with hkdef
  set G : ℝ → Vec d → ℝ := fun r z => |k r z| + r⁻¹ * heatKernel 0 1 z with hGdef
  set N : ℝ → Vec d → CoefficientField d Λ → ℝ :=
    fun r z a => heatGradientNormVersion S e (ρ₀ r) (a, z) with hNdef
  set c : ℝ → ℝ := fun r => r ^ ((d : ℝ) / 2) * (euclideanNorm v + 1) with hcdef
  set Y : ℝ → CoefficientField d Λ → ℝ := fun r a => c r * ∫ z, G r z * N r z a with hYdef
  set θ : ℝ → ℝ := fun r => c r * (L * ((C * ρ₀ r ^ (-(d : ℝ) / 2)) * ∫ z, G r z)) with hθdef
  -- facts for `r ≥ 2`
  have hρ₀1 : ∀ r : ℝ, 2 ≤ r → 1 ≤ ρ₀ r := fun r hr => by
    simp only [hρ₀def]
    nlinarith
  have hα2 : ∀ r : ℝ, α r ^ 2 = 3 / 4 * (r * m) ^ 2 := fun r => by
    simp only [hαdef, hρ₀def]
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg (r * m)])]
    ring
  have hαpos : ∀ r : ℝ, 0 < r → 0 < α r := fun r hr =>
    Real.sqrt_pos.mpr (by simp only [hρ₀def]; nlinarith [mul_pos hr hm0])
  have hβpos : ∀ r : ℝ, 0 < r → 0 < β r := fun r hr =>
    Real.sqrt_pos.mpr (by have := hαpos r hr; positivity)
  have hGc : ∀ r, Continuous (G r) := fun r =>
    ((continuous_heatKernel_zero _).sub (continuous_heatKernel_zero _)).abs.add
      (continuous_const.mul (continuous_heatKernel_zero 1))
  have hG0 : ∀ r : ℝ, 0 < r → ∀ z, 0 ≤ G r z := fun r hr z =>
    add_nonneg (abs_nonneg _) (mul_nonneg (inv_pos.mpr hr).le (heatKernel_nonneg _ _ _))
  have hGi : ∀ r : ℝ, 0 < r → Integrable (G r) := fun r hr =>
    (((integrable_heatKernel 0 (hαpos r hr)).sub (integrable_heatKernel 0 (hβpos r hr))).abs).add
      ((integrable_heatKernel 0 one_pos).const_mul _)
  have hGint : ∀ r : ℝ, 0 < r → ∫ z, G r z = (∫ z, |k r z|) + r⁻¹ := fun r hr => by
    have i1 : Integrable (fun z => |k r z|) :=
      ((integrable_heatKernel 0 (hαpos r hr)).sub (integrable_heatKernel 0 (hβpos r hr))).abs
    simp only [hGdef]
    rw [integral_add i1 ((integrable_heatKernel 0 one_pos).const_mul _),
      integral_const_mul, integral_heatKernel 0 one_pos, mul_one]
  have hGp : ∀ r : ℝ, 0 < r → 0 < ∫ z, G r z := fun r hr => by
    rw [hGint r hr]
    exact add_pos_of_nonneg_of_pos (integral_nonneg fun _ => abs_nonneg _) (inv_pos.mpr hr)
  have hXm : ∀ r, Measurable (Function.uncurry (N r)) := fun r =>
    (measurable_heatGradientNormVersion S e (ρ₀ r)).comp measurable_swap
  have hX0 : ∀ r z a, 0 ≤ N r z a := fun _ _ _ => euclideanNorm_nonneg _
  have hOsN : ∀ r : ℝ, 2 ≤ r → ∀ z, OsBound P (N r z) 1 (C * ρ₀ r ^ (-(d : ℝ) / 2)) :=
    fun r hr z => hOs P hP S e he z (ρ₀ r) (hρ₀1 r hr)
  have hθs : ∀ r : ℝ, 2 ≤ r → 0 < C * ρ₀ r ^ (-(d : ℝ) / 2) := fun r hr =>
    mul_pos hC (Real.rpow_pos_of_pos (by linarith [hρ₀1 r hr]) _)
  have hY : ∀ r : ℝ, 2 ≤ r → AEOsBound P (Y r) 1 (θ r) := fun r hr => by
    have hr0 : 0 < r := by linarith
    have h := (osBound_integral_mul_lemma536 (hGc r).measurable (hG0 r hr0) (hGi r hr0)
      (hGp r hr0) (hXm r) (hX0 r) (hθs r hr) (hOsN r hr)).const_mul
      (show 0 < c r from mul_pos (Real.rpow_pos_of_pos hr0 _)
        (by linarith [euclideanNorm_nonneg v]))
    exact ⟨h.1.aemeasurable, h.2⟩
  refine tendstoInMeasure_of_ae_abs_le_add (Y := Y) (Z := Y) (θ := θ) (θ' := θ) ?_
    ((eventually_ge_atTop 2).mono hY) ((eventually_ge_atTop 2).mono hY) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with r hr
    have hr0 : 0 < r := by linarith
    have hρ₀ : 0 < ρ₀ r := by linarith [hρ₀1 r hr]
    have hρ : 0 < r ^ η := Real.rpow_pos_of_pos hr0 η
    have hrm : 0 < r * m := mul_pos hr0 hm0
    have hρ₀A : ρ₀ r < r * m := by simp only [hρ₀def]; linarith
    filter_upwards [ae_lemma536Event S e hd hΛ hP,
      osBound_integral_mul_lemma536_integrable (hGc r).measurable (hG0 r hr0) (hGi r hr0)
        (hGp r hr0) (hXm r) (hX0 r) (hθs r hr) (hOsN r hr)] with a ha hint
    set g := (S.corrector e).grad a with hgdef
    have hgm : Measurable g :=
      (S.corrector e).measurable_grad.comp (measurable_const.prodMk measurable_id)
    obtain ⟨i2, iK, hid⟩ := integral_heatKernel_smul_sub_heatAverage hgm ha.heat.integrable_grad
      hrm hρ hρ₀ hρ₀A
    have hHc : ∀ y, correctorHeatGradient S e (r ^ η) a y = ∫ w, heatKernel y (r ^ η) w • g w :=
      fun y => correctorHeatGradient_eq_integral S e hρ a ha.heat y
    have hH₀ : ∀ z, euclideanNorm (∫ w, heatKernel z (ρ₀ r) w • g w) = N r z a := fun z => by
      rw [← correctorHeatGradient_eq_integral S e hρ₀ a ha.heat z,
        ha.correctorHeatGradient_eq hρ₀ z]
      rfl
    have hc1 := integral_dot_heatKernel_smul_comp_smul hr0 hm0
      (ha.heat.integrable_heatKernel_smul_grad 0 hrm) v
    have hc2 := integral_dot_heatKernel_smul_comp_smul (K := correctorHeatGradient S e (r ^ η) a)
      hr0 hm0 (by simp only [hHc]; exact i2) v
    have hD : correctorFluctuation S e r (fun x => heatKernel 0 m x • v) a -
        smoothedCorrectorFluctuation S e η r (fun x => heatKernel 0 m x • v) a =
        r ^ ((d : ℝ) / 2) * dot v (∫ z, k r z • ∫ w, heatKernel z (ρ₀ r) w • g w) := by
      unfold correctorFluctuation smoothedCorrectorFluctuation
      rw [hc1.2, hc2.2, ← mul_sub]
      congr 1
      simp only [hHc]
      rw [← dotCLM_apply, ← dotCLM_apply, ← dotCLM_apply, ← map_sub, hid]
    have hb := abs_dot_integral_smul_le (k := k r) iK hint (fun z => by
      rw [hH₀ z]
      have := hX0 r z a
      have : 0 ≤ r⁻¹ * heatKernel 0 1 z := mul_nonneg (inv_pos.mpr hr0).le (heatKernel_nonneg _ _ _)
      simp only [hGdef]
      nlinarith) v
    rw [hD, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
    have hI0 : 0 ≤ ∫ z, G r z * N r z a :=
      integral_nonneg fun z => mul_nonneg (hG0 r hr0 z) (hX0 r z a)
    have hrp : 0 < r ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
    have : r ^ ((d : ℝ) / 2) * |dot v (∫ z, k r z • ∫ w, heatKernel z (ρ₀ r) w • g w)| ≤ Y r a := by
      simp only [hYdef, hcdef]
      calc r ^ ((d : ℝ) / 2) * |dot v (∫ z, k r z • ∫ w, heatKernel z (ρ₀ r) w • g w)|
          ≤ r ^ ((d : ℝ) / 2) * (euclideanNorm v * ∫ z, G r z * N r z a) :=
            mul_le_mul_of_nonneg_left hb hrp.le
        _ ≤ r ^ ((d : ℝ) / 2) * (euclideanNorm v + 1) * ∫ z, G r z * N r z a := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hI0)
              hrp.le
    have hY0 : 0 ≤ Y r a :=
      mul_nonneg (mul_pos hrp (by linarith [euclideanNorm_nonneg v])).le hI0
    linarith
  all_goals
  -- `θ → 0`
  have hk : Tendsto (fun r => ∫ z, |k r z|) atTop (𝓝 0) := by
    refine tendsto_integral_abs_heatKernel_sub (α := α) (t := fun r => (r ^ η) ^ 2)
      ((eventually_gt_atTop 0).mono hαpos) (fun r => sq_nonneg _) ?_
    have hp : Tendsto (fun r : ℝ => r ^ (η - 1)) atTop (𝓝 0) := by
      have h := tendsto_rpow_neg_atTop (show 0 < 1 - η by linarith)
      refine h.congr' (Eventually.of_forall fun r => ?_)
      congr 1
      ring
    have h2 := (hp.pow 2).const_mul (4 / (3 * m ^ 2))
    rw [zero_pow two_ne_zero, mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [hα2 r, Real.rpow_sub_one hr.ne']
    field_simp
  set K : ℝ := (euclideanNorm v + 1) * (L * (C * (m / 2) ^ (-(d : ℝ) / 2))) with hKdef
  have h0 := (hk.add tendsto_inv_atTop_zero).const_mul K
  rw [add_zero, mul_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [hθdef, hcdef, hKdef]
  rw [hGint r hr]
  have hsc : r ^ ((d : ℝ) / 2) * ρ₀ r ^ (-(d : ℝ) / 2) = (m / 2) ^ (-(d : ℝ) / 2) := by
    simp only [hρ₀def]
    rw [show r * m / 2 = r * (m / 2) by ring, Real.mul_rpow hr.le (by positivity),
      ← mul_assoc, ← Real.rpow_add hr, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
  calc (euclideanNorm v + 1) * (L * (C * (m / 2) ^ (-(d : ℝ) / 2))) *
        ((∫ z, |k r z|) + r⁻¹)
      = (euclideanNorm v + 1) * (L * (C * (r ^ ((d : ℝ) / 2) * ρ₀ r ^ (-(d : ℝ) / 2)))) *
        ((∫ z, |k r z|) + r⁻¹) := by rw [hsc]
    _ = _ := by ring

/-! ### (5.137) ⇐ (5.138) for `F_m = F - Φ_m ∫ F` -/

/-- `F_m = F - Φ_m ∫ F` (5.144) has Gaussian tails. -/
theorem hasGaussianTail_meanPart {F : Vec d → Vec d} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) {m : ℝ} (hm : 0 < m) :
    HasGaussianTail (fun x => F x - heatKernel 0 m x • ∫ y, F y) :=
  (hasGaussianTail_of_hasCompactSupport hF hFc).sub (hasGaussianTail_heatKernel_smul hm _)

/-- `F_m = F - Φ_m ∫ F` (5.144) has mean zero. -/
theorem integral_meanPart_apply_eq_zero {F : Vec d → Vec d} (hFi : Integrable F) {m : ℝ}
    (hm : 0 < m) (i : Fin d) :
    ∫ y, (F y - heatKernel 0 m y • ∫ z, F z) i = 0 := by
  have h1 : Integrable fun y => F y i := integrable_pi_iff.mp hFi i
  have h2 : Integrable fun y : Vec d => heatKernel (0 : Vec d) m y * (∫ z, F z) i :=
    (integrable_heatKernel 0 hm).mul_const _
  have h3 : (∫ z, F z) i = ∫ z, F z i := eval_integral (fun k => integrable_pi_iff.mp hFi k) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_sub h1 h2, integral_mul_const, integral_heatKernel 0 hm, one_mul, h3, sub_self]

/-- **(5.137) ⇐ (5.138) for `F_m`** (AKM 15134-15137): for `F ∈ C_c^∞`, `m ≥ 1`, `|e| < 1` and
`0 ≤ η < 1`, `r^{d/2}∫ F_m·∇φ_e(r·) - r^{d/2}∫ F_m·∇(φ_e ∗ Φ_{r^η})(r·) → 0` in probability.
The statement is linear in the test field: the part `F` is the `C_c^∞` chain
(`tendstoInMeasure_correctorFluctuation_sub_smoothed`), the part `Φ_m ∫ F` is
`tendstoInMeasure_correctorFluctuation_sub_smoothed_heatKernel`. -/
theorem tendstoInMeasure_correctorFluctuation_sub_smoothed_meanPart (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    {e : Vec d} (he : euclideanNorm e < 1) {F : Vec d → Vec d} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFc : HasCompactSupport F) {m : ℝ} (hm : 1 ≤ m) {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1) :
    TendstoInMeasure P (fun r a =>
      correctorFluctuation S e r (fun x => F x - heatKernel 0 m x • ∫ y, F y) a -
        smoothedCorrectorFluctuation S e η r (fun x => F x - heatKernel 0 m x • ∫ y, F y) a)
      atTop 0 := by
  have := hP.1
  have hm0 : 0 < m := by linarith
  set v : Vec d := ∫ y, F y with hvdef
  have hA := tendstoInMeasure_correctorFluctuation_sub_smoothed hd hΛ hP S e hF hFc hη
  have hB := tendstoInMeasure_correctorFluctuation_sub_smoothed_heatKernel hd hΛ hP S he v hm hη
  obtain ⟨K₁, hK₁⟩ := exists_euclideanNorm_le_lemma536Weight_of_hasCompactSupport hFc
    hF.continuous
  obtain ⟨K₂, hK₂⟩ := (hasGaussianTail_heatKernel_smul hm0 v).exists_euclideanNorm_le_lemma536Weight
  have hΦc : Continuous fun x : Vec d => heatKernel 0 m x • v :=
    (continuous_heatKernel_zero m).smul continuous_const
  refine (tendstoInMeasure_add_zero_real hA (tendstoInMeasure_const_mul_zero_real hB (-1))).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with r hr
  have hr0 : 0 < r := by linarith
  have hρ : 1 ≤ r ^ η := Real.one_le_rpow hr hη0
  filter_upwards [(S.corrector e).ae_locallyIntegrable_grad,
    ae_integrable_dot_correctorHeatGradient hd hΛ hP S he hρ r hF.continuous hK₁,
    ae_integrable_dot_correctorHeatGradient hd hΛ hP S he hρ r hΦc hK₂,
    ae_lemma536Event S e hd hΛ hP] with a hloc i1 i2 ha
  have c1 := integrable_dot_comp_smul hF.continuous hFc hloc hr0.ne'
  have c2 := (integral_dot_heatKernel_smul_comp_smul hr0 hm0
    (ha.heat.integrable_heatKernel_smul_grad 0 (mul_pos hr0 hm0)) v).1
  have hsplit : ∀ (x w : Vec d),
      dot (F x - heatKernel 0 m x • v) w = dot (F x) w - dot (heatKernel 0 m x • v) w :=
    fun x w => by
      simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  unfold correctorFluctuation smoothedCorrectorFluctuation
  simp only [hsplit]
  rw [integral_sub c1 c2, integral_sub i1 i2]
  ring

end QSH
