import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import QuantitativeStochasticHomogenization.AppB.DivergenceRepresentation
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlBounds
import QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedFluxIdentification

/-!
# Section 8.2: the norms of `L²(I; H⁻¹(U))`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2, proofs of Lemmas 8.4 and 8.6: the facts on `parabolicResidualNorm`,
`timeNegativeSobolevNorm` and `timeVectorNegativeSobolevNorm` used there.

* `segmentPrimitive h v`: `x ↦ ∫_0^1 h(x - s v) ds`, with
  `∫ segmentPrimitive h v · ∂_vψ = -∫ h ψ` when `h(y) ψ(y + v) = 0` for every `y`
  (`segmentPrimitive_integral_identity`). It writes an integrable function on `U ⊆ □₀` as a
  divergence, `g = ∂₁ ∫_0^1 g(· - s e₁) ds`.
* `parabolicResidualNorm_le_of_source`: if `∂ₜv - ∇·Φ = g + ∇·F` weakly in `I × U` with
  `g, F ∈ L¹(I × U)`, then `‖∂ₜv - ∇·Φ‖_{L̲²(I; H̲⁻¹(U))} ≤ (⨍_I ‖g(·, t) + ∇·F(·, t)‖²_{H̲⁻¹(U)})^{1/2}`.
  The residual of the two-scale expansion in Lemma 8.4 has this form, with a source `g` which is
  not a divergence (the time derivative and the term `∇(η∂_ku) · (a(e_k + ∇φ_k) - aBar e_k)`).
* `timeMeanL2 I h = (⨍_I h²)^{1/2}`, the form of both time norms
  (`timeNegativeSobolevNorm_eq_timeMeanL2`, `timeVectorNegativeSobolevNorm_eq_timeMeanL2`), with
  the triangle inequality for majorants which are measurable in time (`timeMeanL2_le_sum`), the
  constant case (`timeMeanL2_const`) and the space-time `L²` norm
  (`timeMeanL2_eLpMeanNormOn_eq`). Only the majorants need to be measurable in `t`: the per-time
  `H⁻¹` norms enter through a lower integral.
* At fixed time: `‖∂_i g‖_{H̲⁻¹(U)} ≤ ‖g‖_{L̲²(U)}`
  (`negativeSobolevOneNorm_two_le_of_weakPartial`), and the product bound
  `‖g F‖_{H̲⁻¹(U)} ≤ |U|^{-1/2} (2 sup_U |g| + d sup_U |∇g|) ‖F‖_{H̲⁻¹(□₀)}` for `U ⊆ □₀` and a `C¹`
  multiplier `g` (`negativeSobolevOneNorm_mul_le_cube`), which is how the book bounds
  `‖η∂_ku (a(e_k + ∇φ_k) - aBar e_k)‖_{H⁻¹(U)}` by `E(ε)`.

The domain monotonicity of the `H̲⁻¹` norm is `negativeSobolevOneNorm_le_of_subset`
(`AppC/NegativeSobolevMono.lean`), the triangle inequality at fixed time
`negativeSobolevOneNorm_add_le` (`AppC/GlobalMeyers.lean`), and the bounds by `L²` norms
`negativeSobolevOneNorm_two_le` and `negativeSobolevOneNorm_two_zero_le`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

/-! ## The primitive along a segment -/

section SegmentPrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The primitive of `h` along the segment of direction `v`: `x ↦ ∫_0^1 h(x - s v) ds`. -/
def segmentPrimitive (h : E → ℝ) (v : E) (x : E) : ℝ :=
  ∫ s in Ioc (0 : ℝ) 1, h (x - s • v)

/-- **The derivative of the segment primitive.** For an integrable `h`, a `C¹` compactly supported
`ψ` with `h(y) ψ(y + v) = 0` for every `y`, `∫ segmentPrimitive h v · ∂_vψ = -∫ h ψ`: weakly,
`∂_v segmentPrimitive h v = h - h(· - v)`, and the second term does not meet `ψ`. -/
theorem segmentPrimitive_integral_identity {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    {h : E → ℝ} (hm : StronglyMeasurable h) (hh : Integrable h μ) (v : E)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hvan : ∀ y, h y * ψ (y + v) = 0) :
    Integrable (fun x => segmentPrimitive h v x * fderiv ℝ ψ x v) μ ∧
      ∫ x, segmentPrimitive h v x * fderiv ℝ ψ x v ∂μ = -∫ x, h x * ψ x ∂μ := by
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  set D : E → ℝ := fun x => fderiv ℝ ψ x v with hD
  have hDc : Continuous D := (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDs : HasCompactSupport D := hψc.fderiv_apply (𝕜 := ℝ) v
  obtain ⟨B, hB⟩ := hDc.bounded_above_of_compact_support hDs
  have hDB : ∀ x, ‖D x‖ₑ ≤ ENNReal.ofReal B := fun x => by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB x)
  have hνt : ν univ ≠ ⊤ := by simp [hν]
  have hhfin : ∫⁻ x, ‖h x‖ₑ ∂μ ≠ ⊤ := hh.2.ne
  -- the two kernels
  set K₁ : E × ℝ → ℝ := fun p => h (p.1 - p.2 • v) * D p.1 with hK₁def
  set K₂ : E × ℝ → ℝ := fun p => h p.1 * D (p.1 + p.2 • v) with hK₂def
  have hK₁m : StronglyMeasurable K₁ :=
    (hm.comp_measurable (continuous_fst.sub (continuous_snd.smul continuous_const)).measurable).mul
      (hDc.comp continuous_fst).stronglyMeasurable
  have hK₂m : StronglyMeasurable K₂ :=
    (hm.comp_measurable measurable_fst).mul
      (hDc.comp (continuous_fst.add (continuous_snd.smul continuous_const))).stronglyMeasurable
  have hK₁ : Integrable K₁ (μ.prod ν) := by
    refine ⟨hK₁m.aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖K₁ p‖ₑ ∂(μ.prod ν) < ⊤
    rw [lintegral_prod_symm _ hK₁m.aestronglyMeasurable.enorm]
    calc ∫⁻ s, ∫⁻ x, ‖K₁ (x, s)‖ₑ ∂μ ∂ν
        ≤ ∫⁻ _s, (∫⁻ x, ‖h x‖ₑ ∂μ) * ENNReal.ofReal B ∂ν := by
          refine lintegral_mono fun s => ?_
          calc ∫⁻ x, ‖K₁ (x, s)‖ₑ ∂μ ≤ ∫⁻ x, ‖h (x - s • v)‖ₑ * ENNReal.ofReal B ∂μ :=
                lintegral_mono fun x => by
                  simp only [hK₁def, enorm_mul]
                  gcongr
                  exact hDB x
            _ = (∫⁻ x, ‖h (x - s • v)‖ₑ ∂μ) * ENNReal.ofReal B :=
                lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
            _ = (∫⁻ x, ‖h x‖ₑ ∂μ) * ENNReal.ofReal B := by
                rw [lintegral_sub_right_eq_self (fun x => ‖h x‖ₑ) (s • v)]
      _ < ⊤ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hhfin.lt_top ENNReal.ofReal_lt_top)
            hνt.lt_top
  have hK₂ : Integrable K₂ (μ.prod ν) := by
    refine ⟨hK₂m.aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖K₂ p‖ₑ ∂(μ.prod ν) < ⊤
    rw [lintegral_prod_symm _ hK₂m.aestronglyMeasurable.enorm]
    calc ∫⁻ s, ∫⁻ x, ‖K₂ (x, s)‖ₑ ∂μ ∂ν
        ≤ ∫⁻ _s, (∫⁻ x, ‖h x‖ₑ ∂μ) * ENNReal.ofReal B ∂ν := by
          refine lintegral_mono fun s => ?_
          calc ∫⁻ x, ‖K₂ (x, s)‖ₑ ∂μ ≤ ∫⁻ x, ‖h x‖ₑ * ENNReal.ofReal B ∂μ :=
                lintegral_mono fun x => by
                  simp only [hK₂def, enorm_mul]
                  gcongr
                  exact hDB _
            _ = (∫⁻ x, ‖h x‖ₑ ∂μ) * ENNReal.ofReal B :=
                lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := by
          rw [lintegral_const]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hhfin.lt_top ENNReal.ofReal_lt_top)
            hνt.lt_top
  have hprim : ∀ x, segmentPrimitive h v x * D x = ∫ s, K₁ (x, s) ∂ν := fun x =>
    (integral_mul_const (D x) _).symm
  have hint : Integrable (fun x => segmentPrimitive h v x * D x) μ := by
    have := hK₁.integral_prod_left
    exact this.congr (Eventually.of_forall fun x => (hprim x).symm)
  refine ⟨hint, ?_⟩
  have hFTC : ∀ x, ∫ s, D (x + s • v) ∂ν = ψ (x + v) - ψ x := by
    intro x
    rw [hν, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => ψ (x + s • v)) (D (x + s • v)) s := by
      intro s _
      have hd : HasDerivAt (fun s : ℝ => x + s • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add x
      exact ((hψ.differentiable one_ne_zero) (x + s • v)).hasFDerivAt.comp_hasDerivAt s hd
    have hcont : Continuous fun s : ℝ => D (x + s • v) :=
      hDc.comp (continuous_const.add (continuous_id.smul continuous_const))
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 1)
    simpa using this
  calc ∫ x, segmentPrimitive h v x * D x ∂μ = ∫ x, ∫ s, K₁ (x, s) ∂ν ∂μ :=
        integral_congr_ae (Eventually.of_forall hprim)
    _ = ∫ s, ∫ x, K₁ (x, s) ∂μ ∂ν := integral_integral_swap hK₁
    _ = ∫ s, ∫ x, K₂ (x, s) ∂μ ∂ν := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        simp only [hK₁def, hK₂def]
        rw [← integral_add_right_eq_self (μ := μ) (fun x => h (x - s • v) * D x) (s • v)]
        simp only [add_sub_cancel_right]
    _ = ∫ x, ∫ s, K₂ (x, s) ∂ν ∂μ := (integral_integral_swap hK₂).symm
    _ = ∫ x, -(h x * ψ x) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hK₂def]
        rw [integral_const_mul, hFTC x, mul_sub, hvan x, zero_sub]
    _ = -∫ x, h x * ψ x ∂μ := integral_neg _

end SegmentPrimitive

/-! ## Time norms -/

variable {d : ℕ}

/-- The normalized `L²(I)` norm `(⨍_I h²)^{1/2}` of a function of time with values in `[0, ∞]`
(a lower integral when `h` is not measurable). -/
def timeMeanL2 (I : Set ℝ) (h : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ((volume I)⁻¹ * ∫⁻ t in I, h t ^ 2) ^ (1 / 2 : ℝ)

theorem timeNegativeSobolevNorm_eq_timeMeanL2 (I : Set ℝ) (U : Set (Vec d))
    (F : Vec d × ℝ → Vec d) :
    timeNegativeSobolevNorm I U F =
      timeMeanL2 I (fun t => negativeSobolevOneNorm 2 U (fun _ => 0) (fun x => F (x, t))) :=
  rfl

theorem timeVectorNegativeSobolevNorm_eq_timeMeanL2 (I : Set ℝ) (U : Set (Vec d))
    (G : Vec d × ℝ → Vec d) :
    timeVectorNegativeSobolevNorm I U G =
      timeMeanL2 I (fun t => vectorNegativeSobolevOneNorm 2 U (fun x => G (x, t))) :=
  rfl

theorem timeMeanL2_mono_ae {I : Set ℝ} {h₁ h₂ : ℝ → ℝ≥0∞}
    (h : ∀ᵐ t ∂(volume.restrict I), h₁ t ≤ h₂ t) : timeMeanL2 I h₁ ≤ timeMeanL2 I h₂ := by
  unfold timeMeanL2
  have hint : ∫⁻ t in I, h₁ t ^ 2 ≤ ∫⁻ t in I, h₂ t ^ 2 :=
    lintegral_mono_ae (h.mono fun t ht => pow_le_pow_left' ht 2)
  exact ENNReal.rpow_le_rpow (by gcongr) (by norm_num)

private theorem timeMeanL2_eq_lintegral_rpow (I : Set ℝ) (h : ℝ → ℝ≥0∞) :
    timeMeanL2 I h =
      (∫⁻ t, h t ^ (2 : ℝ) ∂((volume I)⁻¹ • volume.restrict I)) ^ (1 / (2 : ℝ)) := by
  unfold timeMeanL2
  rw [lintegral_smul_measure, smul_eq_mul]
  simp_rw [ENNReal.rpow_two]

/-- The triangle inequality for `timeMeanL2`, for measurable functions of time. -/
theorem timeMeanL2_add_le {I : Set ℝ} {h₁ h₂ : ℝ → ℝ≥0∞}
    (h₁m : AEMeasurable h₁ (volume.restrict I)) (h₂m : AEMeasurable h₂ (volume.restrict I)) :
    timeMeanL2 I (fun t => h₁ t + h₂ t) ≤ timeMeanL2 I h₁ + timeMeanL2 I h₂ := by
  rw [timeMeanL2_eq_lintegral_rpow, timeMeanL2_eq_lintegral_rpow,
    timeMeanL2_eq_lintegral_rpow]
  have := ENNReal.lintegral_Lp_add_le (h₁m.smul_measure (volume I)⁻¹)
    (h₂m.smul_measure (volume I)⁻¹) one_le_two
  simpa only [Pi.add_apply] using this

theorem timeMeanL2_sum_le {ι : Type*} (s : Finset ι) {I : Set ℝ} {h : ι → ℝ → ℝ≥0∞}
    (hm : ∀ j ∈ s, AEMeasurable (h j) (volume.restrict I)) :
    timeMeanL2 I (fun t => ∑ j ∈ s, h j t) ≤ ∑ j ∈ s, timeMeanL2 I (h j) := by
  classical
  revert hm
  induction s using Finset.induction_on with
  | empty => intro _; simp [timeMeanL2]
  | insert a s ha ih =>
    intro hm
    rw [Finset.sum_insert ha]
    simp_rw [Finset.sum_insert ha]
    have hs : ∀ j ∈ s, AEMeasurable (h j) (volume.restrict I) := fun j hj =>
      hm j (Finset.mem_insert_of_mem hj)
    refine (timeMeanL2_add_le (hm a (Finset.mem_insert_self a s))
      (Finset.aemeasurable_fun_sum s hs)).trans ?_
    exact add_le_add le_rfl (ih hs)

/-- **The triangle inequality with majorants.** If at almost every time `N(t) ≤ ∑_j h_j(t)` with
measurable `h_j`, then `(⨍_I N²)^{1/2} ≤ ∑_j (⨍_I h_j²)^{1/2}`; `N` need not be measurable. -/
theorem timeMeanL2_le_sum {ι : Type*} (s : Finset ι) {I : Set ℝ} {N : ℝ → ℝ≥0∞}
    {h : ι → ℝ → ℝ≥0∞} (hm : ∀ j ∈ s, AEMeasurable (h j) (volume.restrict I))
    (hle : ∀ᵐ t ∂(volume.restrict I), N t ≤ ∑ j ∈ s, h j t) :
    timeMeanL2 I N ≤ ∑ j ∈ s, timeMeanL2 I (h j) :=
  (timeMeanL2_mono_ae hle).trans (timeMeanL2_sum_le s hm)

theorem timeMeanL2_const {I : Set ℝ} (hI0 : volume I ≠ 0) (hIt : volume I ≠ ⊤) (c : ℝ≥0∞) :
    timeMeanL2 I (fun _ => c) = c := by
  unfold timeMeanL2
  rw [setLIntegral_const, mul_comm (c ^ 2), ← mul_assoc, ENNReal.inv_mul_cancel hI0 hIt,
    one_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem eLpMeanNormOn_two_eq (U : Set (Vec d)) {φ : Vec d → ℝ}
    (hφ : AEStronglyMeasurable φ (volume.restrict U)) :
    PDE.eLpMeanNormOn U 2 φ =
      ((volume U)⁻¹ * ∫⁻ x in U, ‖φ x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  rw [PDE.eLpMeanNormOn, PDE.normalizedVolumeOn,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hφ.smul_measure _),
    lintegral_smul_measure, smul_eq_mul]
  simp only [ENNReal.toReal_ofNat]

/-- **The space-time `L²` norm as a time norm**: for `f` measurable on `U × I`,
`(⨍_I ‖f(·, t)‖²_{L̲²(U)} dt)^{1/2} = ‖f‖_{L̲²(U × I)}`, and `t ↦ ‖f(·, t)‖_{L̲²(U)}` is measurable. -/
theorem timeMeanL2_eLpMeanNormOn_eq {U : Set (Vec d)} {I : Set ℝ} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {f : Vec d × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (U ×ˢ I))) :
    AEMeasurable (fun t => PDE.eLpMeanNormOn U 2 (fun x => f (x, t))) (volume.restrict I) ∧
      timeMeanL2 I (fun t => PDE.eLpMeanNormOn U 2 (fun x => f (x, t))) =
        spaceTimeMeanLpNorm (U ×ˢ I) 2 f := by
  have hrest : volume.restrict (U ×ˢ I) = (volume.restrict U).prod (volume.restrict I) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hf0 := hf
  rw [hrest] at hf
  have hF : AEMeasurable (fun z => ‖f z‖ₑ ^ (2 : ℝ))
      ((volume.restrict U).prod (volume.restrict I)) := hf.enorm.pow_const _
  have hsl : ∀ᵐ t ∂(volume.restrict I),
      AEStronglyMeasurable (fun x => f (x, t)) (volume.restrict U) := by
    have := (hf.comp_measurePreserving (Measure.measurePreserving_swap
      (μ := volume.restrict I) (ν := volume.restrict U))).prodMk_left
    simpa [Function.comp_def] using this
  set G : ℝ → ℝ≥0∞ := fun t =>
    ((volume U)⁻¹ * ∫⁻ x in U, ‖f (x, t)‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) with hGdef
  have hGeq : (fun t => PDE.eLpMeanNormOn U 2 (fun x => f (x, t))) =ᵐ[volume.restrict I] G :=
    hsl.mono fun t ht => eLpMeanNormOn_two_eq U ht
  have hGm : AEMeasurable G (volume.restrict I) :=
    ((hF.lintegral_prod_left').const_mul _).pow_const _
  refine ⟨hGm.congr hGeq.symm, ?_⟩
  have h1 : timeMeanL2 I (fun t => PDE.eLpMeanNormOn U 2 (fun x => f (x, t))) =
      timeMeanL2 I G := by
    unfold timeMeanL2
    congr 2
    exact lintegral_congr_ae (hGeq.mono fun t ht => by dsimp only at ht ⊢; rw [ht])
  rw [h1]
  unfold timeMeanL2 spaceTimeMeanLpNorm
  have hsq : ∀ a : ℝ≥0∞, (a ^ (1 / (2 : ℝ))) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [hGdef, hsq]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hU0),
    ← lintegral_prod_symm _ hF,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (hf0.smul_measure _),
    lintegral_smul_measure, smul_eq_mul, hrest, Measure.volume_eq_prod (Vec d) ℝ,
    Measure.prod_prod, ENNReal.mul_inv (Or.inl hU0) (Or.inl hUt)]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  ring

/-! ## The residual with a source -/

theorem dot_pi_single_left (i : Fin d) (a : ℝ) (y : Vec d) : dot (Pi.single i a) y = a * y i := by
  simp [dot, Pi.single_apply, ite_mul]

/-- A trivial bound: a field `F` with `∂ₜv - ∇·Φ = ∇·F` bounds the residual norm. -/
theorem parabolicResidualNorm_le {U : Set (Vec d)} {I : Set ℝ} {v : Vec d × ℝ → ℝ}
    {Φ F : Vec d × ℝ → Vec d} (hF : HasTimeDerivativeDivergence U I v (fun z => Φ z + F z)) :
    parabolicResidualNorm U I v Φ ≤ timeNegativeSobolevNorm I U F :=
  iInf₂_le F hF

/-- Slices of an almost-everywhere equality on `U × I` hold for almost every time. -/
private theorem ae_ae_slice_of_ae {U : Set (Vec d)} {I : Set ℝ} {p : Vec d × ℝ → Prop}
    (h : ∀ᵐ z ∂(volume.restrict (U ×ˢ I)), p z) :
    ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict U), p (x, t) := by
  have hrest : volume.restrict (U ×ˢ I) = (volume.restrict U).prod (volume.restrict I) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hrest] at h
  have h2 : ∀ᵐ w ∂((volume.restrict I).prod (volume.restrict U)), p w.swap :=
    (Measure.measurePreserving_swap (μ := volume.restrict I)
      (ν := volume.restrict U)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h2

/-- **The residual norm with a source.** Let `U ⊆ □₀` and suppose that
`∂ₜv - ∇·Φ = g + ∇·F` weakly in `I × U`, with `g` and `F` integrable on `U × I`. Then
`‖∂ₜv - ∇·Φ‖_{L̲²(I; H̲⁻¹(U))} ≤ (⨍_I ‖g(·, t) + ∇·F(·, t)‖²_{H̲⁻¹(U)} dt)^{1/2}`. The source `g`
is written as the divergence of `e₁ ∫_0^1 g(· - s e₁, t) ds` (`segmentPrimitive`), which
has the same pairings with the tests of `U` at almost every time. -/
theorem parabolicResidualNorm_le_of_source (hd : 0 < d) {U : Set (Vec d)} (hUm : MeasurableSet U)
    (hUsub : U ⊆ triadicCube d 0) {I : Set ℝ} (hIm : MeasurableSet I)
    {v : Vec d × ℝ → ℝ} {Φ F : Vec d × ℝ → Vec d} {g : Vec d × ℝ → ℝ}
    (hg : IntegrableOn g (U ×ˢ I)) (hF : ∀ i, IntegrableOn (fun z => F z i) (U ×ˢ I))
    (hid : ∀ φ : PDE.ParTestFunction U (interior I),
      IntegrableOn (fun z => -(v z * PDE.parTimeDeriv φ.toFun z) +
        dot (Φ z + F z) (PDE.parSpaceGrad φ.toFun z)) (U ×ˢ I) ∧
      ∫ z in U ×ˢ I, (-(v z * PDE.parTimeDeriv φ.toFun z) +
        dot (Φ z + F z) (PDE.parSpaceGrad φ.toFun z)) = ∫ z in U ×ˢ I, g z * φ.toFun z) :
    parabolicResidualNorm U I v Φ ≤
      timeMeanL2 I (fun t => negativeSobolevOneNorm 2 U (fun x => g (x, t))
        (fun x => F (x, t))) := by
  set i₀ : Fin d := ⟨0, hd⟩
  set e : Vec d := unitVector i₀ with he
  set V : Set (Vec d × ℝ) := U ×ˢ I with hV
  have hVm : MeasurableSet V := hUm.prod hIm
  have hrest : volume.restrict V = (volume.restrict U).prod (volume.restrict I) := by
    rw [hV, Measure.volume_eq_prod, Measure.prod_restrict]
  -- a strongly measurable version of `g`, extended by zero
  set g' : Vec d × ℝ → ℝ := hg.aestronglyMeasurable.mk g with hg'def
  have hg'm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hgg' : g =ᵐ[volume.restrict V] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg'i : IntegrableOn g' V := hg.congr hgg'
  set h : Vec d × ℝ → ℝ := V.indicator g' with hhdef
  have hhm : StronglyMeasurable h := hg'm.indicator hVm
  have hhint : Integrable h volume := (integrable_indicator_iff hVm).mpr hg'i
  set A : Vec d × ℝ → Vec d := fun z => Pi.single i₀ (segmentPrimitive h (e, 0) z) with hAdef
  -- the translate by `e` leaves the cube
  have hesc : ∀ x ∈ U, x + e ∉ U := by
    intro x hx hxe
    have h1 := (mem_triadicCube_iff.mp (hUsub hx)) i₀
    have h2 := (mem_triadicCube_iff.mp (hUsub hxe)) i₀
    simp only [he, unitVector, Pi.add_apply, Pi.single_eq_same, pow_zero] at h1 h2
    rw [abs_lt] at h1 h2
    linarith [h1.1, h2.2]
  -- the space-time identity
  have hdiv : HasTimeDerivativeDivergence U I v (fun z => Φ z + (F z + A z)) := by
    intro φ
    obtain ⟨hi1, hi2⟩ := hid φ
    have hvan : ∀ y, h y * φ.toFun (y + (e, 0)) = 0 := by
      intro y
      by_cases hy : y ∈ V
      · have h0 : φ.toFun (y + (e, 0)) = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          exact hesc y.1 hy.1 (by simpa using (φ.tsupport_subset hmem).1)
        rw [h0, mul_zero]
      · simp [hhdef, indicator_of_notMem hy]
    have hhint' : Integrable h ((volume : Measure (Vec d)).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact hhint
    obtain ⟨hs1, hs2⟩ := segmentPrimitive_integral_identity hhm hhint' (e, 0)
      φ.contDiff φ.hasCompactSupport hvan
    rw [← Measure.volume_eq_prod] at hs1 hs2
    have hpt : (fun z => -(v z * PDE.parTimeDeriv φ.toFun z) +
          dot (Φ z + (F z + A z)) (PDE.parSpaceGrad φ.toFun z)) =
        fun z => (-(v z * PDE.parTimeDeriv φ.toFun z) +
            dot (Φ z + F z) (PDE.parSpaceGrad φ.toFun z)) +
          segmentPrimitive h (e, 0) z * fderiv ℝ φ.toFun z (e, 0) := by
      funext z
      have hA : dot (A z) (PDE.parSpaceGrad φ.toFun z) =
          segmentPrimitive h (e, 0) z * fderiv ℝ φ.toFun z (e, 0) := by
        rw [hAdef, dot_pi_single_left]
        rfl
      rw [← hA]
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    have hoff : ∫ z in V, segmentPrimitive h (e, 0) z * fderiv ℝ φ.toFun z (e, 0) =
        ∫ z, segmentPrimitive h (e, 0) z * fderiv ℝ φ.toFun z (e, 0) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hz' : z ∉ tsupport φ.toFun := fun hmem =>
        hz ⟨(φ.tsupport_subset hmem).1, interior_subset (φ.tsupport_subset hmem).2⟩
      have hzero : fderiv ℝ φ.toFun z = 0 :=
        Function.notMem_support.mp fun hs => hz' (support_fderiv_subset ℝ hs)
      simp [hzero]
    have hsrc : ∫ z, h z * φ.toFun z = ∫ z in V, g z * φ.toFun z := by
      have e1 : (fun z => h z * φ.toFun z) = V.indicator (fun z => g' z * φ.toFun z) := by
        funext z
        rw [hhdef, ← indicator_mul_left]
      rw [e1, integral_indicator hVm]
      exact integral_congr_ae (hgg'.mono fun z hz => by simp only [hz])
    show IntegrableOn (fun z => -(v z * PDE.parTimeDeriv φ.toFun z) +
          dot (Φ z + (F z + A z)) (PDE.parSpaceGrad φ.toFun z)) (U ×ˢ I) ∧
        ∫ z in U ×ˢ I, (-(v z * PDE.parTimeDeriv φ.toFun z) +
          dot (Φ z + (F z + A z)) (PDE.parSpaceGrad φ.toFun z)) = 0
    rw [hpt]
    refine ⟨hi1.add hs1.integrableOn, ?_⟩
    rw [integral_add hi1 hs1.integrableOn, hi2, hoff, hs2, hsrc, add_neg_cancel]
  refine (parabolicResidualNorm_le (F := fun z => F z + A z) hdiv).trans (le_of_eq ?_)
  rw [timeNegativeSobolevNorm_eq_timeMeanL2]
  unfold timeMeanL2
  congr 2
  refine lintegral_congr_ae ?_
  -- the per-time identity
  have hmem : ∀ᵐ t ∂(volume.restrict I), t ∈ I := ae_restrict_mem hIm
  have hFt : ∀ᵐ t ∂(volume.restrict I), ∀ i, Integrable (fun x => F (x, t) i)
      (volume.restrict U) := by
    rw [ae_all_iff]
    intro i
    have := hF i
    rw [IntegrableOn, hrest] at this
    exact this.prod_left_ae
  have hg't : ∀ᵐ t ∂(volume.restrict I), Integrable (fun x => g' (x, t)) (volume.restrict U) := by
    have := hg'i
    rw [IntegrableOn, hrest] at this
    exact this.prod_left_ae
  have hgt : ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict U), g (x, t) = g' (x, t) :=
    ae_ae_slice_of_ae hgg'
  filter_upwards [hmem, hFt, hg't, hgt] with t ht hFt hg't hgt
  congr 1
  symm
  refine negativeSobolevOneNorm_eq_of_representation fun ψ hψ => ?_
  set kt : Vec d → ℝ := fun x => h (x, t) with hktdef
  have hkt : kt = U.indicator (fun x => g' (x, t)) := by
    funext x
    by_cases hx : x ∈ U
    · simp [hktdef, hhdef, hx, indicator_of_mem (show (x, t) ∈ V from ⟨hx, ht⟩)]
    · simp [hktdef, hhdef, hx, indicator_of_notMem (show (x, t) ∉ V from fun h' => hx h'.1)]
  have hktm : StronglyMeasurable kt := hhm.comp_measurable measurable_prodMk_right
  have hkti : Integrable kt volume := by
    rw [hkt, integrable_indicator_iff hUm]
    exact hg't
  have hψvan : ∀ y, kt y * ψ (y + e) = 0 := by
    intro y
    by_cases hy : y ∈ U
    · rw [image_eq_zero_of_notMem_tsupport (fun hmem => hesc y hy (hψ.2.2 hmem)), mul_zero]
    · rw [hkt, indicator_of_notMem hy, zero_mul]
  obtain ⟨hs1, hs2⟩ := segmentPrimitive_integral_identity (μ := volume) hktm hkti e
    (hψ.1.of_le (by norm_num)) hψ.2.1 hψvan
  have hseg : ∀ x, segmentPrimitive h (e, 0) (x, t) = segmentPrimitive kt e x := by
    intro x
    simp only [segmentPrimitive, hktdef]
    congr 1
    funext s
    congr 1
    ext <;> simp
  set Q : Vec d → ℝ := fun x => segmentPrimitive kt e x * fderiv ℝ ψ x e with hQdef
  have hdotA : ∀ x, dot (A (x, t)) (gradient ψ x) = Q x := by
    intro x
    rw [hAdef, dot_pi_single_left, hseg]
    rfl
  have hQU : ∫ x in U, Q x = ∫ x, Q x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx' : x ∉ tsupport ψ := fun hm => hx (hψ.2.2 hm)
    have hzero : fderiv ℝ ψ x = 0 :=
      Function.notMem_support.mp fun hs => hx' (support_fderiv_subset ℝ hs)
    simp [hQdef, hzero]
  have hsrcU : ∫ x, kt x * ψ x = ∫ x in U, g (x, t) * ψ x := by
    have e1 : (fun x => kt x * ψ x) = U.indicator (fun x => g' (x, t) * ψ x) := by
      funext x
      rw [hkt, ← indicator_mul_left]
    rw [e1, integral_indicator hUm]
    exact integral_congr_ae (hgt.mono fun x hx => by simp only [hx])
  let φw : PDE.WeakTestFunction U := ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩
  have hP : IntegrableOn (fun x => g (x, t) * ψ x - dot (F (x, t)) (gradient ψ x)) U :=
    integrableOn_distributionPairing_integrand (Integrable.congr hg't
      (hgt.mono fun x hx => hx.symm)) hFt φw
  have hG : IntegrableOn (fun x => g (x, t) * ψ x) U := by
    have := integrableOn_distributionPairing_integrand (F := fun _ => 0)
      (Integrable.congr hg't (hgt.mono fun x hx => hx.symm)) (fun _ => integrableOn_zero) φw
    simpa [dot] using this
  have hQi : IntegrableOn Q U := hs1.integrableOn
  have hsplit : (fun x => dot (F (x, t) + A (x, t)) (gradient ψ x)) =
      fun x => (g (x, t) * ψ x + Q x) -
        (g (x, t) * ψ x - dot (F (x, t)) (gradient ψ x)) := by
    funext x
    rw [← hdotA x]
    simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  have hGQ : IntegrableOn (fun x => g (x, t) * ψ x + Q x) U := hG.add hQi
  rw [hsplit, integral_sub hGQ hP, integral_add hG hQi, hQU, hs2, ← hsrcU]
  ring

/-! ## Bounds at a fixed time -/

/-- **A weak derivative of an `L²` function**: if `G = ∂_i g` weakly in `U`, then
`‖G‖_{H̲⁻¹(U)} ≤ ‖g‖_{L̲²(U)}`. -/
theorem negativeSobolevOneNorm_two_le_of_weakPartial {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    {G g : Vec d → ℝ} (i : Fin d) (hg : MemLp g 2 (volume.restrict U))
    (hG : ∀ ψ, IsSpatialTest U ψ →
      ∫ x in U, G x * ψ x = -∫ x in U, g x * coordinateDerivative i ψ x) :
    negativeSobolevOneNorm 2 U G 0 ≤ PDE.eLpMeanNormOn U 2 g := by
  have hrep : ∀ ψ, IsSpatialTest U ψ →
      ∫ x in U, (G x * ψ x - dot ((0 : Vec d → Vec d) x) (gradient ψ x)) =
        -∫ x in U, dot (Pi.single i (g x)) (gradient ψ x) := by
    intro ψ hψ
    simp only [Pi.zero_apply, dot_pi_single_left]
    simp only [dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
    exact hG ψ hψ
  rw [negativeSobolevOneNorm_eq_of_representation hrep]
  refine (negativeSobolevOneNorm_two_zero_le hU0 fun j => ?_).trans (le_of_eq ?_)
  · by_cases hj : j = i
    · subst hj
      simpa using hg
    · simp only [Pi.single_apply, hj, ite_false]
      exact MeasureTheory.MemLp.zero
  · unfold PDE.eLpMeanNormOn
    have hfun : (fun x => euclideanNorm (Pi.single i (g x))) = fun x => ‖g x‖ := by
      funext x
      have hsq : euclideanSq (Pi.single i (g x)) = g x * g x := by
        unfold euclideanSq
        rw [dot_pi_single_left, Pi.single_eq_same]
      rw [Real.norm_eq_abs, euclideanNorm, hsq, Real.sqrt_mul_self_eq_abs]
    rw [hfun]
    exact eLpNorm_norm g (hg.aestronglyMeasurable.smul_measure _)

/-- A pointwise bound `|φ₁| ≤ a |φ₂| + b |φ₃|` passes to the normalized `L²(U)` norms. -/
private theorem toReal_eLpMeanNormOn_le_of_pointwise {U : Set (Vec d)} {φ₁ φ₂ φ₃ : Vec d → ℝ}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : AEStronglyMeasurable φ₁ (PDE.normalizedVolumeOn U))
    (h₂ : MemLp φ₂ 2 (PDE.normalizedVolumeOn U))
    (h₃ : MemLp φ₃ 2 (PDE.normalizedVolumeOn U)) (h : ∀ x, ‖φ₁ x‖ ≤ a * ‖φ₂ x‖ + b * ‖φ₃ x‖) :
    (PDE.eLpMeanNormOn U 2 φ₁).toReal ≤
      a * (PDE.eLpMeanNormOn U 2 φ₂).toReal + b * (PDE.eLpMeanNormOn U 2 φ₃).toReal := by
  unfold PDE.eLpMeanNormOn
  set μ := PDE.normalizedVolumeOn U
  have e2 : eLpNorm (fun x => a * ‖φ₂ x‖) 2 μ = ENNReal.ofReal a * eLpNorm φ₂ 2 μ := by
    rw [show (fun x => a * ‖φ₂ x‖) = a • (fun x => ‖φ₂ x‖) from rfl, eLpNorm_const_smul,
      eLpNorm_norm _ h₂.aestronglyMeasurable, Real.enorm_eq_ofReal ha]
  have e3 : eLpNorm (fun x => b * ‖φ₃ x‖) 2 μ = ENNReal.ofReal b * eLpNorm φ₃ 2 μ := by
    rw [show (fun x => b * ‖φ₃ x‖) = b • (fun x => ‖φ₃ x‖) from rfl, eLpNorm_const_smul,
      eLpNorm_norm _ h₃.aestronglyMeasurable, Real.enorm_eq_ofReal hb]
  have hle : eLpNorm φ₁ 2 μ ≤ ENNReal.ofReal a * eLpNorm φ₂ 2 μ +
      ENNReal.ofReal b * eLpNorm φ₃ 2 μ := by
    rw [← e2, ← e3]
    refine (eLpNorm_mono_real (g := fun x => a * ‖φ₂ x‖ + b * ‖φ₃ x‖) h₁ h).trans ?_
    exact eLpNorm_add_le (f := fun x => a * ‖φ₂ x‖) (g := fun x => b * ‖φ₃ x‖) one_le_two
  have hfin : ENNReal.ofReal a * eLpNorm φ₂ 2 μ + ENNReal.ofReal b * eLpNorm φ₃ 2 μ ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂.eLpNorm_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₃.eLpNorm_ne_top⟩
  refine (ENNReal.toReal_mono hfin hle).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂.eLpNorm_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₃.eLpNorm_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

/-- For a function vanishing off `U ⊆ □₀`, `‖φ‖_{L̲²(□₀)} = |U|^{1/2} ‖φ‖_{L̲²(U)}`. -/
private theorem toReal_eLpMeanNormOn_cube_eq {U : Set (Vec d)} (hUt : volume U ≠ ⊤)
    (hUsub : U ⊆ triadicCube d 0) {φ : Vec d → ℝ} (hφm : AEStronglyMeasurable φ volume)
    (hφ : Function.support φ ⊆ U) :
    (PDE.eLpMeanNormOn (triadicCube d 0) 2 φ).toReal =
      volume.real U ^ (1 / 2 : ℝ) * (PDE.eLpMeanNormOn U 2 φ).toReal := by
  have hQvol : volume (triadicCube d 0) = 1 := by rw [volume_triadicCube]; simp
  rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (by rw [hQvol]; exact ENNReal.one_lt_top),
    PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hUt.lt_top, PDE.eLpNormOn,
    PDE.eLpNormOn, PDE.volumeOn, PDE.volumeOn,
    eLpNorm_restrict_eq_of_support_subset hφm (hφ.trans hUsub),
    eLpNorm_restrict_eq_of_support_subset hφm hφ, hQvol]
  simp only [inv_one, ENNReal.one_rpow, one_mul, ENNReal.toReal_mul]
  have h2 : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
  rw [h2, ← ENNReal.toReal_rpow, ENNReal.toReal_inv, Real.inv_rpow ENNReal.toReal_nonneg, measureReal_def, ← mul_assoc]
  by_cases h0 : (volume U).toReal ^ (1 / 2 : ℝ) = 0
  · rw [h0]
    have : (volume U).toReal = 0 := by
      rcases (Real.rpow_eq_zero_iff_of_nonneg ENNReal.toReal_nonneg).mp h0 with ⟨h, _⟩
      exact h
    have hU0 : volume U = 0 := by
      rcases ENNReal.toReal_eq_zero_iff _ |>.mp this with h | h
      · exact h
      · exact absurd h hUt
    have hz : eLpNorm φ 2 volume = 0 := by
      rw [← eLpNorm_restrict_eq_of_support_subset hφm hφ, Measure.restrict_eq_zero.mpr hU0,
        eLpNorm_measure_zero]
    simp [hz]
  · rw [mul_inv_cancel₀ h0, one_mul]

/-- **The product bound at a fixed time.** For `U ⊆ □₀` of positive measure, a `C¹` function `g`
with `|g| ≤ M₀` and `|∂_i g| ≤ M₁` on `U`, and `F ∈ L²(□₀)`,
`‖g F‖_{H̲⁻¹(U)} ≤ |U|^{-1/2} (2 M₀ + d M₁) ‖F‖_{H̲⁻¹(□₀)}`: the test `ψ` of `U` gives the test
`ψ g ∈ H¹₀(□₀)` of `□₀`. -/
theorem negativeSobolevOneNorm_mul_le_cube {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUsub : U ⊆ triadicCube d 0) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {M₀ M₁ : ℝ}
    (hM₀ : ∀ x ∈ U, |g x| ≤ M₀) (hM₁ : ∀ x ∈ U, ∀ i, |coordinateDerivative i g x| ≤ M₁)
    {F : Vec d → ℝ} (hF : MemLp F 2 (volume.restrict (triadicCube d 0))) :
    negativeSobolevOneNorm 2 U (fun x => g x * F x) 0 ≤
      ENNReal.ofReal (volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M₀ + d * M₁)) *
        negativeSobolevOneNorm 2 (triadicCube d 0) F 0 := by
  set Q := triadicCube d 0 with hQdef
  have hQ : PDE.IsOpenBoundedConvexDomain Q := isOpenBoundedConvexDomain_triadicCube 0
  have hQvol : volume Q = 1 := by rw [hQdef, volume_triadicCube]; simp
  have hQreal : volume.real Q = 1 := by simp [measureReal_def, hQvol]
  have hUle : volume U ≤ 1 := hQvol ▸ measure_mono hUsub
  have hUt : volume U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hUle
  have hUpos : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hUle1 : volume.real U ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hUle)
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hU0
  have hM₀0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ x₀ hx₀)
  have hdM : 0 ≤ (d : ℝ) * M₁ := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [h]
    · exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hM₁ x₀ hx₀ ⟨0, h⟩))
  have hNfin : negativeSobolevOneNorm 2 Q F 0 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (negativeSobolevOneNorm_two_le (volume_triadicCube_ne_zero d 0)
        (volume_triadicCube_ne_top d 0) hF)
  set H := (negativeSobolevOneNorm 2 Q F 0).toReal with hHdef
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  have hHle : negativeSobolevOneNorm 2 Q F 0 ≤ ENNReal.ofReal H := (ENNReal.ofReal_toReal hNfin).ge
  set s := volume.real U ^ (1 / 2 : ℝ) with hsdef
  have hs : 0 < s := Real.rpow_pos_of_pos hUpos _
  have hss : s * s = volume.real U := by
    rw [hsdef, ← Real.rpow_add hUpos]
    norm_num
  have hC : volume.real U ^ (-(1 / 2 : ℝ)) = s⁻¹ := Real.rpow_neg hUpos.le _
  rw [hC]
  have hCnn : 0 ≤ s⁻¹ * (2 * M₀ + d * M₁) := by positivity
  have hq : ENNReal.ofReal ((2 : ℝ) / (2 - 1)) = 2 := by norm_num
  refine iSup_le fun ψ' => ?_
  obtain ⟨ψ, hψ, hψ1⟩ := ψ'
  show ENNReal.ofReal |distributionPairing U (fun x => g x * F x) 0 ψ| ≤ _
  rw [← ENNReal.ofReal_toReal hNfin, ← ENNReal.ofReal_mul hCnn]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hq] at hψ1
  -- the test norm of `ψ`
  have hψv : ∀ x, x ∉ U → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψ.2.2 h)
  have hdψv : ∀ x i, x ∉ U → coordinateDerivative i ψ x = 0 := by
    intro x i hx
    have hx' : x ∉ tsupport ψ := fun h => hx (hψ.2.2 h)
    have hzero : fderiv ℝ ψ x = 0 :=
      Function.notMem_support.mp fun hs => hx' (support_fderiv_subset ℝ hs)
    simp [coordinateDerivative, hzero]
  set L : (Vec d → ℝ) → ℝ := fun φ => (PDE.eLpMeanNormOn U 2 φ).toReal with hLdef
  have hL0 : ∀ φ, 0 ≤ L φ := fun φ => ENNReal.toReal_nonneg
  have hT : (volume U).toReal ^ (-(1 : ℝ) / d) * L ψ +
      ∑ i : Fin d, L (coordinateDerivative i ψ) ≤ 1 := hψ1
  have hc1 : 1 ≤ (volume U).toReal ^ (-(1 : ℝ) / d) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hUpos hUle1
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _))
  have hsum0 : 0 ≤ ∑ i : Fin d, L (coordinateDerivative i ψ) :=
    Finset.sum_nonneg fun i _ => hL0 _
  have hLψ : L ψ ≤ 1 := by nlinarith [hL0 ψ]
  have hLsum : ∑ i : Fin d, L (coordinateDerivative i ψ) ≤ 1 := by nlinarith [hL0 ψ]
  -- the `H¹₀(□₀)` test `ψ g`
  let v : PDE.H10Function Q :=
    (PDE.H1Function.ofContDiffOnIsOpenBoundedConvexDomain hQ hg).mulContDiffHasCompactSupportToH10
      hQ hψ.1 hψ.2.1 (hψ.2.2.trans hUsub)
  have hvf : v.toH1Function.toFun = fun x => ψ x * g x := by
    simp [v]
  have hvx : ∀ x, v.toH1Function.toFun x = ψ x * g x := fun x => by rw [hvf]
  have hvg : ∀ x i, v.toH1Function.grad x i =
      ψ x * coordinateDerivative i g x + g x * coordinateDerivative i ψ x := by
    intro x i
    simp [v, PDE.classicalGradient, coordinateDerivative, basisVec_eq_unitVector]
  have hb := abs_integral_pairing_le_of_h10 (volume_triadicCube_ne_top d 0) hF
    (fun _ => by simp) hH0
    hHle v
  have hvd : ∫ x in Q, PDE.vecDot ((0 : Vec d → Vec d) x) (v.toH1Function.grad x) = 0 := by
    simp [PDE.vecDot]
  rw [hvd, sub_zero, hQreal, one_mul] at hb
  -- the integrals over `U` and over `□₀`
  have hIU : ∫ x in U, (g x * F x * ψ x - dot ((0 : Vec d → Vec d) x) (gradient ψ x)) =
      ∫ x in Q, F x * v.toH1Function x := by
    have h1 : ∫ x in U, (g x * F x * ψ x - dot ((0 : Vec d → Vec d) x) (gradient ψ x)) =
        ∫ x, g x * F x * ψ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [hψv x hx, dot]]
      simp [dot]
    have h2 : ∫ x in Q, F x * v.toH1Function x = ∫ x, g x * F x * ψ x := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        show F x * v.toH1Function.toFun x = 0
        rw [hvx, hψv x (fun h => hx (hUsub h))]; ring]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show F x * v.toH1Function.toFun x = _
      rw [hvx]
      ring
    rw [h1, h2]
  have hpair : distributionPairing U (fun x => g x * F x) 0 ψ =
      (volume.real U)⁻¹ * ∫ x in Q, F x * v.toH1Function x := by
    rw [distributionPairing, setAverage_eq, smul_eq_mul, hIU]
  -- the `H¹(□₀)` norm of the test
  have hmemψ : MemLp ψ 2 (PDE.normalizedVolumeOn U) :=
    ((hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1).restrict U).smul_measure
      (ENNReal.inv_ne_top.mpr hU0)
  have hdcont : ∀ i, Continuous (coordinateDerivative i ψ) := fun i =>
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hmemdψ : ∀ i, MemLp (coordinateDerivative i ψ) 2 (PDE.normalizedVolumeOn U) := fun i =>
    (((hdcont i).memLp_of_hasCompactSupport (hψ.2.1.fderiv_apply (𝕜 := ℝ) _)).restrict
      U).smul_measure (ENNReal.inv_ne_top.mpr hU0)
  have hvc : Continuous v.toH1Function.toFun := by
    rw [hvf]
    exact hψ.1.continuous.mul hg.continuous
  have hvgc : ∀ i, Continuous (fun x => v.toH1Function.grad x i) := fun i => by
    have e1 : (fun x => v.toH1Function.grad x i) = fun x =>
        ψ x * coordinateDerivative i g x + g x * coordinateDerivative i ψ x :=
      funext fun x => hvg x i
    rw [e1]
    exact (hψ.1.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).add (hg.continuous.mul (hdcont i))
  have hsupp : ∀ φ : Vec d → ℝ, (∀ x, x ∉ U → φ x = 0) → Function.support φ ⊆ U :=
    fun φ hφ x hx => by_contra fun h => hx (hφ x h)
  have h0 : (PDE.eLpMeanNormOn Q 2 v.toH1Function.toFun).toReal ≤ s * M₀ := by
    rw [toReal_eLpMeanNormOn_cube_eq hUt hUsub hvc.aestronglyMeasurable
      (hsupp _ fun x hx => by rw [hvx]; simp [hψv x hx])]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    have := toReal_eLpMeanNormOn_le_of_pointwise (U := U) (φ₁ := v.toH1Function.toFun)
      hM₀0 le_rfl hvc.aestronglyMeasurable hmemψ hmemψ (fun x => by
        rw [hvx]
        by_cases hx : x ∈ U
        · rw [norm_mul, Real.norm_eq_abs (g x)]
          nlinarith [hM₀ x hx, norm_nonneg (ψ x)]
        · simp [hψv x hx])
    nlinarith [hL0 ψ]
  have hi : ∀ i, (PDE.eLpMeanNormOn Q 2 (fun x => v.toH1Function.grad x i)).toReal ≤
      s * (M₁ + M₀ * L (coordinateDerivative i ψ)) := by
    intro i
    have hM₁0 : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ x₀ hx₀ i)
    rw [toReal_eLpMeanNormOn_cube_eq hUt hUsub (hvgc i).aestronglyMeasurable (hsupp _ fun x hx => by
      rw [hvg]; simp [hψv x hx, hdψv x i hx])]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    have := toReal_eLpMeanNormOn_le_of_pointwise (U := U)
      (φ₁ := fun x => v.toH1Function.grad x i) hM₁0 hM₀0 (hvgc i).aestronglyMeasurable hmemψ (hmemdψ i)
      (fun x => by
        rw [hvg]
        by_cases hx : x ∈ U
        · refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Real.norm_eq_abs (coordinateDerivative i g x),
            Real.norm_eq_abs (g x)]
          nlinarith [hM₀ x hx, hM₁ x hx i, norm_nonneg (ψ x),
            norm_nonneg (coordinateDerivative i ψ x)]
        · simp [hψv x hx, hdψv x i hx])
    nlinarith [hL0 ψ]
  have hnorm : h10TestNorm Q v ≤ s * (2 * M₀ + d * M₁) := by
    have hpow : (volume Q).toReal ^ (-(1 : ℝ) / d) = 1 := by simp [hQvol]
    unfold h10TestNorm
    rw [hpow, one_mul]
    have hsumi := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hi i
    have hexp : ∑ i : Fin d, s * (M₁ + M₀ * L (coordinateDerivative i ψ)) =
        s * (d * M₁ + M₀ * ∑ i : Fin d, L (coordinateDerivative i ψ)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp
    rw [hexp] at hsumi
    have : M₀ * ∑ i : Fin d, L (coordinateDerivative i ψ) ≤ M₀ := by nlinarith
    nlinarith
  rw [hpair, abs_mul, abs_inv, abs_of_pos hUpos, ← hss]
  calc (s * s)⁻¹ * |∫ x in Q, F x * v.toH1Function x|
      ≤ (s * s)⁻¹ * (H * (s * (2 * M₀ + d * M₁))) := by
        refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hnorm hH0
    _ = s⁻¹ * (2 * M₀ + d * M₁) * H := by
        field_simp

end QSH
