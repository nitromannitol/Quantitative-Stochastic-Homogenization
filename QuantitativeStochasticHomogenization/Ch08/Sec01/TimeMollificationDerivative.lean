import QuantitativeStochasticHomogenization.Ch08.Sec01.TimeMollification

/-!
# The weak time derivative of a backward time mollification

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.1, Lemma 8.2 (time mollification step).

* `exists_isTimeMollifier`: time mollifiers exist (a normalized `ContDiffBump` centred at `1/2`);
* `integral_convolution_mul_deriv_eq_neg`: the one-dimensional integration by parts
  `∫ (κ ⋆ f) g' = -∫ (κ' ⋆ f) g`;
* `timeMollify_isWeakTimeDerivative`: for a kernel `κ ∈ C²` supported in `[0, ε]` and `u` in the
  parabolic energy space on `B_r × (α, β]`, the function `(deriv κ) ⋆ₜ u` is the weak time
  derivative of `κ ⋆ₜ u` in `B_{r'} × (α + ε, β]`.

The proof fixes the space variable, uses that for almost every `x` the time slice of `u` is
integrable, and applies the convolution calculus of Mathlib in the time variable only.
-/

open MeasureTheory Set

open scoped Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Time mollifiers exist. -/
theorem exists_isTimeMollifier : ∃ ρ₀ : ℝ → ℝ, IsTimeMollifier ρ₀ := by
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hf : f.rOut = 1 / 2 := rfl
  refine ⟨f.normed volume, f.contDiff_normed, f.nonneg_normed, ?_, f.integral_normed⟩
  rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc, hf]
  intro s hs
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private theorem norm_le_euclideanNorm_aux (x : Vec d) : ‖x‖ ≤ euclideanNorm x := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanSq dot
  apply Real.abs_le_sqrt
  calc x i ^ 2 = x i * x i := sq _
    _ ≤ ∑ j, x j * x j :=
      Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)

private theorem measurableSet_ball_origin (R : ℝ) : MeasurableSet (ball (0 : Vec d) R) := by
  have hU : IsOpen (ball (0 : Vec d) R) := by
    unfold ball euclideanNorm euclideanSq dot
    exact isOpen_lt (by fun_prop) continuous_const
  exact hU.measurableSet

private theorem volume_ball_origin_lt_top_aux (R : ℝ) : volume (ball (0 : Vec d) R) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono fun x hx => ?_)
    (measure_closedBall_lt_top (x := (0 : Vec d)) (r := R))
  have hx' : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at hx'
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_euclideanNorm_aux x).trans hx'.le

/-- Integration by parts for a convolution in one variable:
`∫ (κ ⋆ f) g' = -∫ (κ' ⋆ f) g` for `κ`, `g` of class `C¹` with compact support and `f`
integrable. -/
theorem integral_convolution_mul_deriv_eq_neg (κ f g : ℝ → ℝ) (hκ : ContDiff ℝ 1 κ)
    (hκc : HasCompactSupport κ) (hf : Integrable f) (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    ∫ t, (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) t * deriv g t =
      -∫ t, (deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) t * g t := by
  have hd : ∀ t, HasDerivAt (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f)
      ((deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) t) t := fun t =>
    HasCompactSupport.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hκc hκ
      hf.locallyIntegrable t
  have hcont : Continuous (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) :=
    hκc.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hκ.continuous
      hf.locallyIntegrable
  have hcont' : Continuous (deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) :=
    hκc.deriv.continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hκ.continuous_deriv le_rfl) hf.locallyIntegrable
  have hgd : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    (hg.differentiable one_ne_zero t).hasDerivAt
  have hg' : Continuous (deriv g) := hg.continuous_deriv le_rfl
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (fun t _ => hd t) (fun t _ => hgd t)
    ((hcont.mul hg').integrable_of_hasCompactSupport hgc.deriv.mul_left)
    ((hcont'.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)
    ((hcont.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left)

/-- For `t ∈ (α + ε, β)` the backward convolution in time of `F` with a kernel supported in
`[0, ε]` is the convolution of the kernel with the time slice of `F`, cut off to `(α, β]`. -/
theorem timeMollify_eq_convolution (κ : ℝ → ℝ) (F : Vec d × ℝ → ℝ) (α β ε : ℝ)
    (hκs : tsupport κ ⊆ Icc 0 ε) (x : Vec d) {t : ℝ} (ht : t ∈ Ioo (α + ε) β) :
    timeMollify κ F (x, t) =
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (Ioc α β).indicator (fun τ => F (x, τ))) t := by
  rw [convolution_def]
  show ∫ s, κ s * F (x, t - s) = _
  congr 1
  funext s
  by_cases hs : κ s = 0
  · simp [hs]
  · have hsI : s ∈ Icc 0 ε := hκs (subset_tsupport _ (Function.mem_support.2 hs))
    have hmem : t - s ∈ Ioc α β := ⟨by linarith [ht.1, hsI.2], by linarith [ht.2, hsI.1]⟩
    rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul, indicator_of_mem hmem]

/-- A function with topological support in `S` vanishes, together with its time derivative,
outside `S`. -/
theorem eq_zero_of_notMem_of_tsupport_subset (φ : Vec d × ℝ → ℝ) {S : Set (Vec d × ℝ)}
    (hS : tsupport φ ⊆ S) {z : Vec d × ℝ} (hz : z ∉ S) :
    φ z = 0 ∧ PDE.parTimeDeriv φ z = 0 := by
  have h1 : z ∉ tsupport φ := fun h => hz (hS h)
  have h2 : fderiv ℝ φ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => h1 (tsupport_fderiv_subset ℝ h))
  exact ⟨image_eq_zero_of_notMem_tsupport h1, by simp [PDE.parTimeDeriv, h2]⟩

/-- The product of an energy function with a continuous compactly supported function vanishing
outside the cylinder is integrable on space-time. -/
theorem integrable_toFun_mul {U : Set (Vec d)} {I : Set ℝ} (w : PDE.ParH1Function U I)
    (φ : Vec d × ℝ → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ z, z ∉ U ×ˢ I → φ z = 0) :
    Integrable (fun z => w.toFun z * φ z) := by
  have h : Integrable (w.toFun * φ) (volume.restrict (U ×ˢ I)) :=
    MemLp.integrable_mul (p := 2) (q := 2) w.memL2 (hφ.memLp_of_hasCompactSupport hφc)
  refine (integrableOn_iff_integrable_of_support_subset (s := U ×ˢ I) ?_).1 h
  intro z hz
  by_contra hzs
  exact hz (by simp [hφ0 z hzs])

/-- The integration by parts in time for the backward mollification of a function `F` which is
square integrable on `B_r × (α, β]`, against a `C¹` function `φ` with compact support in
`B_{r'} × (α + ε, β)`. -/
theorem integral_timeMollify_deriv_mul_eq_neg (r r' α β ε : ℝ) (κ : ℝ → ℝ)
    (hr'r : r' ≤ r) (hκ : ContDiff ℝ 2 κ) (hκs : tsupport κ ⊆ Icc 0 ε)
    (F : Vec d × ℝ → ℝ)
    (hF : MemLp F 2 (volume.restrict (ball (0 : Vec d) r ×ˢ Ioc α β)))
    (φ : Vec d × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ ball (0 : Vec d) r' ×ˢ Ioo (α + ε) β)
    (h1 : Integrable (fun z => timeMollify (deriv κ) F z * φ z))
    (h2 : Integrable (fun z => timeMollify κ F z * PDE.parTimeDeriv φ z)) :
    ∫ z, timeMollify (deriv κ) F z * φ z =
      -∫ z, timeMollify κ F z * PDE.parTimeDeriv φ z := by
  have hκ1 : ContDiff ℝ 1 κ := hκ.of_le (by norm_num)
  have hκc : HasCompactSupport κ :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hκs
  have hκ's : tsupport (deriv κ) ⊆ Icc 0 ε := (tsupport_deriv_subset).trans hκs
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r ×ˢ Ioc α β)) :=
    ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (volume_ball_origin_lt_top_aux r) (by simp)⟩
  have hFint : Integrable F (volume.restrict (ball (0 : Vec d) r ×ˢ Ioc α β)) :=
    hF.integrable one_le_two
  have hFint' : Integrable F ((volume.restrict (ball (0 : Vec d) r)).prod
      (volume.restrict (Ioc α β))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ball (0 : Vec d) r →
      Integrable (fun τ => F (x, τ)) (volume.restrict (Ioc α β)) := by
    have := hFint'.prod_right_ae
    rwa [ae_restrict_iff' (measurableSet_ball_origin r)] at this
  have hz : ∀ z, z ∉ ball (0 : Vec d) r' ×ˢ Ioo (α + ε) β →
      φ z = 0 ∧ PDE.parTimeDeriv φ z = 0 := fun z hzn =>
    eq_zero_of_notMem_of_tsupport_subset φ hφs hzn
  rw [Measure.volume_eq_prod] at h1 h2 ⊢
  rw [integral_prod _ h1, integral_prod _ h2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hae] with x hx
  by_cases hxr : x ∈ ball (0 : Vec d) r'
  · have hxint := hx (lt_of_lt_of_le hxr hr'r)
    have hf1 : Integrable ((Ioc α β).indicator (fun τ => F (x, τ))) :=
      (integrable_indicator_iff measurableSet_Ioc).2 hxint
    have hgd : ContDiff ℝ 1 (fun t => φ (x, t)) :=
      hφ.comp (contDiff_const.prodMk contDiff_id)
    have hgc : HasCompactSupport (fun t => φ (x, t)) := by
      refine HasCompactSupport.intro (hφc.image continuous_snd) fun t ht => ?_
      by_contra hne
      exact ht ⟨(x, t), subset_tsupport _ hne, rfl⟩
    have hgderiv : ∀ t, deriv (fun t => φ (x, t)) t = PDE.parTimeDeriv φ (x, t) := by
      intro t
      have h := ((hφ.differentiable one_ne_zero (x, t)).hasFDerivAt).comp_hasDerivAt t
        ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
      exact h.deriv
    have e1 : ∀ t, timeMollify (deriv κ) F (x, t) * φ (x, t) =
        (deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (Ioc α β).indicator (fun τ => F (x, τ))) t * φ (x, t) := by
      intro t
      by_cases ht : t ∈ Ioo (α + ε) β
      · rw [timeMollify_eq_convolution (deriv κ) F α β ε hκ's x ht]
      · have := (hz (x, t) (fun h => ht h.2)).1
        simp [this]
    have e2 : ∀ t, timeMollify κ F (x, t) * PDE.parTimeDeriv φ (x, t) =
        (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (Ioc α β).indicator (fun τ => F (x, τ))) t * deriv (fun t => φ (x, t)) t := by
      intro t
      rw [hgderiv t]
      by_cases ht : t ∈ Ioo (α + ε) β
      · rw [timeMollify_eq_convolution κ F α β ε hκs x ht]
      · have := (hz (x, t) (fun h => ht h.2)).2
        simp [this]
    have key := integral_convolution_mul_deriv_eq_neg κ _ _ hκ1 hκc hf1 hgd hgc
    calc ∫ t, timeMollify (deriv κ) F (x, t) * φ (x, t)
        = ∫ t, (deriv κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
            (Ioc α β).indicator (fun τ => F (x, τ))) t * φ (x, t) := by
          congr 1; funext t; exact e1 t
      _ = -∫ t, (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
            (Ioc α β).indicator (fun τ => F (x, τ))) t * deriv (fun t => φ (x, t)) t := by
          linarith [key]
      _ = -∫ t, timeMollify κ F (x, t) * PDE.parTimeDeriv φ (x, t) := by
          congr 2; funext t; exact (e2 t).symm
  · have h0 : ∀ t, φ (x, t) = 0 ∧ PDE.parTimeDeriv φ (x, t) = 0 := fun t =>
      hz (x, t) (fun h => hxr h.1)
    simp [fun t => (h0 t).1, fun t => (h0 t).2]

/-- The weak time derivative of a backward time mollification: if `κ ∈ C²` is supported in
`[0, ε]`, then `(deriv κ) ⋆ₜ u` is the weak time derivative of `κ ⋆ₜ u` in `B_{r'} × (α + ε, β]`. -/
theorem timeMollify_isWeakTimeDerivative (r r' α β ε : ℝ) (κ : ℝ → ℝ)
    (hr'r : r' ≤ r)
    (hκ : ContDiff ℝ 2 κ) (hκs : tsupport κ ⊆ Icc 0 ε)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc α β))
    (w v : PDE.ParH1Function (ball (0 : Vec d) r') (Ioc (α + ε) β))
    (hw : ∀ z ∈ ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β, w.toFun z = timeMollify κ u.toFun z)
    (hv : ∀ z ∈ ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β,
      v.toFun z = timeMollify (deriv κ) u.toFun z) :
    IsWeakTimeDerivative (ball (0 : Vec d) r') (Ioc (α + ε) β) w v := by
  intro ψ
  have hsub : tsupport ψ.toFun ⊆ ball (0 : Vec d) r' ×ˢ Ioo (α + ε) β := by
    exact ψ.tsupport_subset.trans (prod_mono subset_rfl interior_Ioc.subset)
  have hz : ∀ z, z ∉ ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β →
      ψ.toFun z = 0 ∧ PDE.parTimeDeriv ψ.toFun z = 0 := fun z hzn =>
    eq_zero_of_notMem_of_tsupport_subset ψ.toFun
      (hsub.trans (prod_mono subset_rfl Ioo_subset_Ioc_self)) hzn
  have hψ'cont : Continuous (PDE.parTimeDeriv ψ.toFun) :=
    (ψ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψ'c : HasCompactSupport (PDE.parTimeDeriv ψ.toFun) := by
    refine HasCompactSupport.intro ψ.hasCompactSupport fun z hzn => ?_
    exact (eq_zero_of_notMem_of_tsupport_subset ψ.toFun subset_rfl hzn).2
  have hwint := integrable_toFun_mul w (PDE.parTimeDeriv ψ.toFun) hψ'cont hψ'c
    (fun z hzn => (hz z hzn).2)
  have hvint := integrable_toFun_mul v ψ.toFun ψ.contDiff.continuous ψ.hasCompactSupport
    (fun z hzn => (hz z hzn).1)
  have hv' : (fun z => v.toFun z * ψ.toFun z) =
      fun z => timeMollify (deriv κ) u.toFun z * ψ.toFun z := by
    funext z
    by_cases hzc : z ∈ ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β
    · rw [hv z hzc]
    · simp [(hz z hzc).1]
  have hw' : (fun z => w.toFun z * PDE.parTimeDeriv ψ.toFun z) =
      fun z => timeMollify κ u.toFun z * PDE.parTimeDeriv ψ.toFun z := by
    funext z
    by_cases hzc : z ∈ ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β
    · rw [hw z hzc]
    · simp [(hz z hzc).2]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hzn => by simp [(hz z hzn).1]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hzn => by simp [(hz z hzn).2])]
  show ∫ z, (fun z => v.toFun z * ψ.toFun z) z = -∫ z, (fun z => w.toFun z *
    PDE.parTimeDeriv ψ.toFun z) z
  rw [hv', hw']
  exact integral_timeMollify_deriv_mul_eq_neg r r' α β ε κ hr'r hκ hκs u.toFun u.memL2
    ψ.toFun ψ.contDiff ψ.hasCompactSupport hsub (hv' ▸ hvint) (hw' ▸ hwint)

end QSH
