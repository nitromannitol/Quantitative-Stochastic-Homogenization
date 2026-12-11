import QuantitativeStochasticHomogenization.AppE.CauchyDirichletEnergy

/-!
# The Cauchy–Dirichlet problem on `(0, T) × B_R`: the energy dissipation

Library lemmas (no book statement) for the existence input of Lemma E.8, Step 1 (AKM.txt
30656–30667), card 4 of the route of `AppE/CauchyDirichletMollified.lean`. For a solution `u` of
`(∂ₜ - ∇·a∇)u = 0` on `(0, T) × B_R` with slices in `H¹₀(B_R)` for almost every time:
`2 ∫_0^t ∫_{B_R} a∇u·∇u ≤ ∫_{B_R} u(·, 0)²` (`integral_flux_grad_le_initial`). This is
`AppE/CauchyDirichletEnergy.lean` keeping the term `∫∫ F''(u) ζ² a∇u·∇u` that the `L²` bound drops
(`moment_layerCutoff_dissipation_le`, `integral_dissipation_le_initial`), with the profiles
`F_M = quadProfile M`, whose second derivatives tend to `2`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH.CauchyDirichlet

open QSH.MaximumPrinciple

variable {d : ℕ} {Λ : ℝ}

/-- The dissipation integrand `F''(u) ξ a∇u·∇u` is integrable on `U × (0, t]` (the first term of
`integrableOn_remainder`). -/
theorem integrableOn_dissipation (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUfin : volume U < ⊤) {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T)) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C)
    {ξ : Vec d → ℝ} (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) {t : ℝ} (ht : t ≤ T) :
    IntegrableOn (fun z => deriv (deriv F) (u.toFun z) * ξ z.1 *
      PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z)) (u.grad z)) (U ×ˢ Ioc 0 t) := by
  set μ := volume.restrict (U ×ˢ Ioc 0 t)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hUfin (by simp)⟩
  have hsub : U ×ˢ Ioc 0 t ⊆ U ×ˢ Icc 0 T :=
    Set.prod_mono subset_rfl (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht))
  have hμ : μ ≤ volume.restrict (U ×ˢ Icc 0 T) := Measure.restrict_mono hsub le_rfl
  have hflux : ∀ i, MemLp (fun z => PDE.matVecMul (a z.1) (u.grad z) i) 2 μ :=
    fun i => (QSH.MaximumPrinciple.memLp_flux hΛ a u i).mono_measure hμ
  have hgrad : ∀ i, MemLp (fun z => u.grad z i) 2 μ := fun i => (u.gradMemL2 i).mono_measure hμ
  have humeas : AEStronglyMeasurable u.toFun μ := u.memL2.aestronglyMeasurable.mono_measure hμ
  obtain ⟨C₂, hC₂⟩ := hF''
  obtain ⟨Cξ, hCξ⟩ := hξ.continuous.bounded_above_of_compact_support hξc
  refine (integrable_vecDot hflux hgrad).bdd_mul (c := C₂ * Cξ)
    (((continuous_deriv_deriv hF).comp_aestronglyMeasurable humeas).mul
      (hξ.continuous.comp continuous_fst).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (hC₂ _) (hCξ _) (norm_nonneg _) C₂.coe_nonneg

/-- **The cutoff moment at time `t` with the dissipation** (copy of
`moment_layerCutoff_le_initial` keeping the term with `F''`): with `ζ` the cutoff of `B_R` at
distance `h`, and `μ > 0`, `∫ ζ² F(u(·, t)) + ∫∫ F''(u) ζ² a∇u·∇u ≤ ∫ ζ² F(u(·, 0)) +
32 C (128 d (d+1)² μ ∫∫ |∇u|² + μ⁻¹ ∫∫_{layer} |a∇u|²)`. -/
theorem moment_layerCutoff_dissipation_le (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R h : ℝ}
    (hh : 0 < h)
    (h4 : 4 * h ≤ R) {T : ℝ} (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0)) {t : ℝ}
    (ht : t ∈ Icc 0 T) (h0t : 0 < t)
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 t)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {L : NNReal} (hFL : LipschitzWith L F) (hF0 : F 0 = 0)
    (hF' : ∃ C : NNReal, ∀ s, |deriv F s| ≤ C) (hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C)
    {CF : ℝ} (hCF : 0 ≤ CF)
    (hF'lin : ∀ s, |deriv F s| ≤ CF * |s|)
    {μ : ℝ} (hμ : 0 < μ) :
    moment u F (fun x => layerCutoff R h x ^ 2) t +
        ∫ z in ball (0 : Vec d) R ×ˢ Ioo 0 t, deriv (deriv F) (u.toFun z) *
          layerCutoff R h z.1 ^ 2 * PDE.vecDot (flux a u z) (u.grad z) ≤
      moment u F (fun x => layerCutoff R h x ^ 2) 0 + 32 * CF * (128 * d * (d + 1) ^ 2 * μ *
        (∫ z in ball (0 : Vec d) R ×ˢ Ioo 0 t, euclideanSq (u.grad z)) +
        1 / μ * ∫ z in ball (0 : Vec d) R ×ˢ Ioo 0 t,
          (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z)) := by
  set ζ : Vec d → ℝ := layerCutoff R h with hζdef
  set ξ : Vec d → ℝ := fun x => ζ x ^ 2 with hξdef
  have hR : 0 < R := by linarith
  have hU : IsOpen (ball (0 : Vec d) R) := isOpen_ball_zero R
  have hUm : MeasurableSet (ball (0 : Vec d) R) := hU.measurableSet
  have hζ : ContDiff ℝ 1 ζ := layerCutoff_contDiff hh h4
  have hζc : HasCompactSupport ζ := layerCutoff_hasCompactSupport hh h4
  have hζU : tsupport ζ ⊆ (ball (0 : Vec d) R) := tsupport_layerCutoff_subset hh h4
  have hξ : ContDiff ℝ 1 ξ := hζ.pow 2
  have hξc : HasCompactSupport ξ := hζc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hslab := moment_slab_identity hΛ a hU (volume_ball_zero_lt_top R) u hu hF hFL hF0 hF' hF''
    hζ hζc hζU ht h0t
  have hJ : Ioo 0 t ⊆ Icc 0 T := fun τ hτ => ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
  have hremI : IntegrableOn (remainder a u F ξ) ((ball (0 : Vec d) R) ×ˢ Ioo 0 t) :=
    (integrableOn_remainder hΛ a (volume_ball_zero_lt_top R) u hF hF' hF'' hξ hξc ht.2).mono_set
      (Set.prod_mono subset_rfl Ioo_subset_Ioc_self)
  have hmt : moment u F ξ t =
      moment u F ξ 0 - ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, remainder a u F ξ z := by
    rw [(PDE.Parabolic.WeakSlice.integral_prod_slices hremI).2]
    linarith
  -- the bound of `-r`
  set B : Vec d × ℝ → ℝ := fun z => 32 * CF * (d * μ / h ^ 2) *
      ((layer R h).indicator (fun _ => (1 : ℝ)) z.1 * u.toFun z ^ 2) +
    32 * CF / μ * ((layer R h).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z))
    with hBdef
  have hμT : volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t) ≤
      volume.restrict ((ball (0 : Vec d) R) ×ˢ Icc 0 T) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl hJ) le_rfl
  have hind : AEStronglyMeasurable (fun z : Vec d × ℝ =>
      (layer R h).indicator (fun _ => (1 : ℝ)) z.1)
      (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    ((measurable_const.indicator (measurableSet_layer R h)).comp
      measurable_fst).aestronglyMeasurable
  have hindb : ∀ z : Vec d × ℝ, ‖(layer R h).indicator (fun _ => (1 : ℝ)) z.1‖ ≤ 1 := fun z => by
    by_cases hz : z.1 ∈ layer R h <;> simp [Set.indicator, hz]
  have hI1 : Integrable (fun z => (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * u.toFun z ^ 2)
      (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    (u.memL2.mono_measure hμT).integrable_sq.bdd_mul hind (c := 1)
      (Eventually.of_forall hindb)
  have hflux : ∀ i, MemLp (fun z => flux a u z i) 2
      (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    fun i => (QSH.MaximumPrinciple.memLp_flux hΛ a u i).mono_measure hμT
  have hI2 : Integrable (fun z => (layer R h).indicator (fun _ => (1 : ℝ)) z.1 *
      euclideanSq (flux a u z)) (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    (integrable_vecDot hflux hflux).bdd_mul hind (c := 1) (Eventually.of_forall hindb)
  have hBI : Integrable B (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    (hI1.const_mul _).add (hI2.const_mul _)
  set term : Vec d × ℝ → ℝ := fun z => deriv (deriv F) (u.toFun z) * ξ z.1 *
      PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z)) (u.grad z) with htermdef
  have htermI : IntegrableOn term ((ball (0 : Vec d) R) ×ˢ Ioo 0 t) :=
    (integrableOn_dissipation hΛ a (volume_ball_zero_lt_top R) u hF hF'' hξ hξc ht.2).mono_set
      (Set.prod_mono subset_rfl Ioo_subset_Ioc_self)
  have hpt : ∀ z, -remainder a u F ξ z + term z ≤ B z := by
    intro z
    simp only [htermdef]
    have hgrad : PDE.spaceGradC1 ξ z.1 = (2 * ζ z.1) • PDE.spaceGradC1 ζ z.1 :=
      spaceGradC1_sq (hζ.differentiable one_ne_zero) z.1
    unfold remainder
    by_cases hz : z.1 ∈ layer R h
    · have hq : ∀ j, |PDE.spaceGradC1 ξ z.1 j| ≤ 64 / h := by
        intro j
        rw [hgrad, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul]
        have h1 : |ζ z.1| ≤ 1 := by
          have h0 : 0 ≤ ζ z.1 := PDE.canonicalBallCutoff_nonneg _ _ _ _
          have h1' : ζ z.1 ≤ 1 := PDE.canonicalBallCutoff_le_one _ _ _ _
          rw [abs_of_nonneg h0]
          exact h1'
        have h2 := abs_spaceGradC1_layerCutoff_le hh h4 z.1 j
        calc |2| * |ζ z.1| * |PDE.spaceGradC1 ζ z.1 j| ≤ 2 * 1 * (32 / h) := by
              rw [abs_two]
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
                (abs_nonneg _) (by norm_num)
          _ = 64 / h := by ring
      have hE := abs_mul_vecDot_le (μ := μ / h) (flux a u z) (PDE.spaceGradC1 ξ z.1) hCF
        (by positivity) (by positivity) (hF'lin (u.toFun z)) hq
      have halg : CF * (64 / h) / 2 * (d * (μ / h) * u.toFun z ^ 2 +
          euclideanSq (flux a u z) / (μ / h)) = B z := by
        simp only [hBdef, Set.indicator_of_mem hz]
        field_simp
        ring
      rw [halg] at hE
      have := neg_abs_le (deriv F (u.toFun z) * PDE.vecDot (flux a u z) (PDE.spaceGradC1 ξ z.1))
      simp only [flux] at this hE
      linarith
    · have hz' : euclideanSq z.1 < (R - 2 * h) ^ 2 := lt_of_not_ge hz
      have hzero : PDE.spaceGradC1 ξ z.1 = 0 := by
        rw [hgrad, spaceGradC1_layerCutoff_eq_zero hh h4 hz', smul_zero]
      have hB0 : B z = 0 := by simp [hBdef, Set.indicator_of_notMem hz]
      have hv0 : PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z)) 0 = 0 := by simp [PDE.vecDot]
      rw [hzero, hB0, hv0, mul_zero, add_zero]
      linarith
  have hmono : -(∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, remainder a u F ξ z) +
      ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, term z ≤
        ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, B z := by
    have e : ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, (-remainder a u F ξ z + term z) =
        -(∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, remainder a u F ξ z) +
          ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, term z := by
      rw [integral_add (f := fun z => -remainder a u F ξ z) (g := term) hremI.neg htermI,
        integral_neg]
    rw [← e]
    exact integral_mono (hremI.neg.add htermI) hBI hpt
  have hBint : ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, B z = 32 * CF * (d * μ / h ^ 2) *
      (∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
        (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * u.toFun z ^ 2) +
      32 * CF / μ * ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
        (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z) := by
    rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
      integral_const_mul]
  have hP := spacetime_layer_le hh h4 u hJ hH01
  have hE0 : 0 ≤ ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, euclideanSq (u.grad z) :=
    integral_nonneg fun z => euclideanSq_nonneg_mp _
  have hc : 0 ≤ 32 * CF * (d * μ / h ^ 2) := by positivity
  have hP' := mul_le_mul_of_nonneg_left hP hc
  calc moment u F ξ t + ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, term z ≤
        moment u F ξ 0 + ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, B z := by
        rw [hmt]; linarith
    _ ≤ moment u F ξ 0 + 32 * CF * (d * μ / h ^ 2) * (8 * (4 * (d + 1) * h) ^ 2 *
          ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, euclideanSq (u.grad z)) +
        32 * CF / μ * ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
          (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z) := by
        rw [hBint]
        linarith
    _ = _ := by
        field_simp
        ring

/-- **The dissipation on an inner ball is bounded by the initial moment** (from
`moment_layerCutoff_dissipation_le`, as `lintegral_F_le_initial` from
`moment_layerCutoff_le_initial`): for `0 < r < R` and `t ∈ (0, T]`,
`∫_0^t ∫_{B_r} F''(u) a∇u·∇u ≤ ∫_{B_R} F(u(·, 0))`. -/
theorem integral_dissipation_le_initial (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ}
    (hR : 0 < R) {T : ℝ} (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0))
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {L : NNReal} (hFL : LipschitzWith L F) (hF0 : F 0 = 0)
    (hF' : ∃ C : NNReal, ∀ s, |deriv F s| ≤ C) (hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C)
    (hFnn : ∀ s, 0 ≤ F s) (hF''nn : ∀ s, 0 ≤ deriv (deriv F) s) {CF : ℝ} (hCF : 0 ≤ CF)
    (hF'lin : ∀ s, |deriv F s| ≤ CF * |s|)
    (hinit : IntegrableOn (fun x => F (u.toFun (x, 0))) (ball (0 : Vec d) R))
    {t : ℝ} (ht : t ∈ Icc 0 T) (h0t : 0 < t) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∫ z in ball (0 : Vec d) r ×ˢ Ioo 0 t,
        deriv (deriv F) (u.toFun z) * PDE.vecDot (flux a u z) (u.grad z) ≤
      ∫ x in ball (0 : Vec d) R, F (u.toFun (x, 0)) := by
  set I0 : ℝ := ∫ x in ball (0 : Vec d) R, F (u.toFun (x, 0)) with hI0
  have hH01t : ∀ᵐ τ ∂(volume.restrict (Ioo 0 t)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hH01
  set E : ℝ := ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, euclideanSq (u.grad z)
  set K : ℝ := 32 * CF * (128 * d * (d + 1) ^ 2 * E)
  set Dr : ℝ := ∫ z in ball (0 : Vec d) r ×ˢ Ioo 0 t,
    deriv (deriv F) (u.toFun z) * PDE.vecDot (flux a u z) (u.grad z)
  have hm0le : ∀ h, 0 < h → 4 * h ≤ R →
      moment u F (fun x => layerCutoff R h x ^ 2) 0 ≤ I0 := by
    intro h hh h4
    have hint := integrableOn_cutoff_F (isOpen_ball_zero R).measurableSet u hFL hF0
      (layerCutoff_contDiff hh h4).continuous (layerCutoff_hasCompactSupport hh h4)
      (tsupport_layerCutoff_subset hh h4) (τ := 0) ⟨le_rfl, h0t.le.trans ht.2⟩
    refine integral_mono hint hinit fun x => ?_
    show layerCutoff R h x ^ 2 * F (u.toFun (x, 0)) ≤ F (u.toFun (x, 0))
    have h0 : 0 ≤ layerCutoff R h x := PDE.canonicalBallCutoff_nonneg _ _ _ _
    have h1 : layerCutoff R h x ≤ 1 := PDE.canonicalBallCutoff_le_one _ _ _ _
    have h2 : layerCutoff R h x ^ 2 ≤ 1 := by nlinarith
    nlinarith [hFnn (u.toFun (x, 0))]
  have hmtnn : ∀ h, 0 ≤ moment u F (fun x => layerCutoff R h x ^ 2) t := fun h =>
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hFnn _)
  set c : ℝ := min (R / 4) ((R - r) / 2) with hcdef
  have hc : 0 < c := lt_min (by linarith) (by linarith)
  have hcut : ∀ h, 0 < h → h ≤ c → ∀ x ∈ ball (0 : Vec d) r, layerCutoff R h x = 1 := by
    intro h hh hhc x hx
    have h4 : 4 * h ≤ R := by have := min_le_left (R / 4) ((R - r) / 2); linarith
    refine layerCutoff_eq_one hh h4 ?_
    have hx' := (mem_ball_zero_iff hr x).1 hx
    have : r ≤ R - 2 * h := by have := min_le_right (R / 4) ((R - r) / 2); linarith
    nlinarith
  have hrU : ball (0 : Vec d) r ⊆ (ball (0 : Vec d) R) := fun x hx => by
    simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith
  have hrm : MeasurableSet (ball (0 : Vec d) r ×ˢ Ioo 0 t) :=
    (isOpen_ball_zero r).measurableSet.prod measurableSet_Ioo
  -- the dissipation on `B_r` is below the cutoff dissipation
  have hD : ∀ h, 0 < h → h ≤ c → Dr ≤ ∫ z in ball (0 : Vec d) R ×ˢ Ioo 0 t,
      deriv (deriv F) (u.toFun z) * layerCutoff R h z.1 ^ 2 *
        PDE.vecDot (flux a u z) (u.grad z) := by
    intro h hh hhc
    have h4 : 4 * h ≤ R := by have := min_le_left (R / 4) ((R - r) / 2); linarith
    have hint : IntegrableOn (fun z => deriv (deriv F) (u.toFun z) * layerCutoff R h z.1 ^ 2 *
        PDE.vecDot (flux a u z) (u.grad z)) (ball (0 : Vec d) R ×ˢ Ioo 0 t) :=
      (integrableOn_dissipation hΛ a (volume_ball_zero_lt_top R) u hF hF''
        ((layerCutoff_contDiff hh h4).pow 2)
        ((layerCutoff_hasCompactSupport hh h4).comp_left (g := fun y : ℝ => y ^ 2) (by simp))
        ht.2).mono_set (Set.prod_mono subset_rfl Ioo_subset_Ioc_self)
    have heq : ∀ z ∈ ball (0 : Vec d) r ×ˢ Ioo 0 t,
        deriv (deriv F) (u.toFun z) * layerCutoff R h z.1 ^ 2 *
          PDE.vecDot (flux a u z) (u.grad z) =
        deriv (deriv F) (u.toFun z) * PDE.vecDot (flux a u z) (u.grad z) := fun z hz => by
      rw [hcut h hh hhc z.1 hz.1]; ring
    rw [show Dr = ∫ z in ball (0 : Vec d) r ×ˢ Ioo 0 t,
        deriv (deriv F) (u.toFun z) * layerCutoff R h z.1 ^ 2 *
          PDE.vecDot (flux a u z) (u.grad z) from (setIntegral_congr_fun hrm heq).symm]
    exact setIntegral_mono_set hint (Eventually.of_forall fun z =>
      mul_nonneg (mul_nonneg (hF''nn _) (sq_nonneg _)) (vecDot_flux_grad_nonneg a u z))
      (Eventually.of_forall (Set.prod_mono hrU subset_rfl))
  -- the layer term tends to zero
  set hs : ℕ → ℝ := fun k => c / (k + 1)
  have hspos : ∀ k, 0 < hs k := fun k => by positivity
  have hsle : ∀ k, hs k ≤ c := fun k =>
    div_le_self hc.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  have hs0 : Tendsto hs atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)).congr
      fun k => by simp [hs]
  have hJ : Ioo 0 t ⊆ Icc 0 T := fun τ hτ => ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
  have hμT : volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t) ≤
      volume.restrict ((ball (0 : Vec d) R) ×ˢ Icc 0 T) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl hJ) le_rfl
  have hflux : Integrable (fun z => euclideanSq (flux a u z))
      (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    integrable_vecDot (fun i => (QSH.MaximumPrinciple.memLp_flux hΛ a u i).mono_measure hμT)
      (fun i => (QSH.MaximumPrinciple.memLp_flux hΛ a u i).mono_measure hμT)
  have hlayer : Tendsto (fun k => ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
      (layer R (hs k)).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z))
      atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun k => ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
        (layer R (hs k)).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z))
        atTop (𝓝 (∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, (0 : ℝ))) := ?_
    · rwa [integral_zero] at hlim0
    refine tendsto_integral_of_dominated_convergence (fun z => euclideanSq (flux a u z))
      (fun k => (((measurable_const.indicator (measurableSet_layer R (hs k))).comp
        measurable_fst).aestronglyMeasurable).mul hflux.aestronglyMeasurable) hflux
      (fun k => Eventually.of_forall fun z => ?_) ?_
    · have hnn : 0 ≤ euclideanSq (flux a u z) := euclideanSq_nonneg_mp _
      by_cases hz : z.1 ∈ layer R (hs k)
      · simp [Set.indicator, hz, abs_of_nonneg hnn]
      · simpa [Set.indicator, hz] using hnn
    · filter_upwards [ae_restrict_mem ((isOpen_ball_zero R).measurableSet.prod measurableSet_Ioo)]
        with z hz
      have hzU := (mem_ball_zero_iff hR z.1).1 hz.1
      have hlim : Tendsto (fun k => (R - 2 * hs k) ^ 2) atTop (𝓝 (R ^ 2)) := by
        have := ((tendsto_const_nhds (x := R)).sub (hs0.const_mul 2)).pow 2
        simpa using this
      have hev := hlim.eventually (lt_mem_nhds hzU)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      have : z.1 ∉ layer R (hs k) := fun hm => by
        simp only [layer, Set.mem_ofPred_eq] at hm; linarith
      simp [Set.indicator_of_notMem this]
  -- for every `μ > 0`, `Dr ≤ I0 + K μ`
  have hbound : ∀ μ, 0 < μ → Dr ≤ I0 + K * μ := by
    intro μ hμ
    have hstep : ∀ k, Dr ≤ I0 + 32 * CF * (128 * d * (d + 1) ^ 2 * μ * E + 1 / μ *
          ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
            (layer R (hs k)).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z)) := by
      intro k
      have h4 : 4 * hs k ≤ R := by
        have := min_le_left (R / 4) ((R - r) / 2); linarith [hsle k]
      have hmk := moment_layerCutoff_dissipation_le hΛ a (hspos k) h4 u hu ht h0t hH01t hF hFL
        hF0 hF' hF'' hCF hF'lin hμ
      have := hm0le (hs k) (hspos k) h4
      linarith [hD (hs k) (hspos k) (hsle k), hmtnn (hs k)]
    have hlim : Tendsto (fun k => I0 + 32 * CF * (128 * d * (d + 1) ^ 2 * μ * E + 1 / μ *
        ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
          (layer R (hs k)).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z)))
        atTop (𝓝 (I0 + K * μ)) := by
      have := (((tendsto_const_nhds (x := 128 * (d : ℝ) * (d + 1) ^ 2 * μ * E)).add
        (hlayer.const_mul (1 / μ))).const_mul (32 * CF)).const_add I0
      convert this using 2
      simp only [K]; ring
    exact ge_of_tendsto' hlim hstep
  have hlim : Tendsto (fun μ => I0 + K * μ) (𝓝[>] 0) (𝓝 I0) := by
    have := ((show Continuous fun μ : ℝ => I0 + K * μ from
      continuous_const.add (continuous_const_mul K)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun μ hμ => hbound μ hμ)

/-- The second derivatives of the profiles `F_{n+1}` tend to `2`. -/
theorem tendsto_deriv_deriv_quadProfile (s : ℝ) :
    Tendsto (fun n : ℕ => deriv (deriv (quadProfile ((n : ℝ) + 1))) s) atTop (𝓝 2) := by
  have hx : Tendsto (fun n : ℕ => s * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul s
  have hpos : ∀ x : ℝ, 0 < Real.sqrt (1 + x ^ 2) := fun x => Real.sqrt_pos.2 (by positivity)
  have hg : Continuous fun x : ℝ => 2 * (1 / Real.sqrt (1 + x ^ 2)) ^ 3 :=
    continuous_const.mul ((continuous_const.div (by fun_prop) fun x => (hpos x).ne').pow 3)
  have hlim := (hg.tendsto 0).comp hx
  simp only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, Real.sqrt_one, div_one, one_pow, mul_one] at hlim
  refine hlim.congr fun n => ?_
  have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [deriv_deriv_quadProfile hM]
  set M : ℝ := (n : ℝ) + 1
  have hsq : Real.sqrt (M ^ 2 + s ^ 2) = M * Real.sqrt (1 + (s * (1 / M)) ^ 2) := by
    calc Real.sqrt (M ^ 2 + s ^ 2) = Real.sqrt (M ^ 2 * (1 + (s * (1 / M)) ^ 2)) := by
          congr 1
          field_simp
      _ = Real.sqrt (M ^ 2) * Real.sqrt (1 + (s * (1 / M)) ^ 2) :=
          Real.sqrt_mul (sq_nonneg M) _
      _ = M * Real.sqrt (1 + (s * (1 / M)) ^ 2) := by rw [Real.sqrt_sq hM.le]
  rw [hsq]
  have h1 := (hpos (s * (1 / M))).ne'
  field_simp

/-- **The energy dissipation on a ball**: for a solution of `(∂ₜ - ∇·a∇)u = 0` on
`(0, T) × B_R` with slices in `H¹₀(B_R)` and `t ∈ [0, T]`,
`2 ∫_0^t ∫_{B_R} a∇u·∇u ≤ ∫_{B_R} u(·, 0)²`. -/
theorem integral_flux_grad_le_initial (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ}
    (hR : 0 < R) {T : ℝ} (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0))
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    (hinit : IntegrableOn (fun x => u.toFun (x, 0) ^ 2) (ball (0 : Vec d) R))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    2 * ∫ z in ball (0 : Vec d) R ×ˢ Ioo 0 t, PDE.vecDot (flux a u z) (u.grad z) ≤
      ∫ x in ball (0 : Vec d) R, u.toFun (x, 0) ^ 2 := by
  rcases ht.1.lt_or_eq with h0t | h0t
  swap
  · subst h0t
    simp only [Ioo_self, prod_empty, Measure.restrict_empty, integral_zero_measure, mul_zero]
    exact integral_nonneg fun x => sq_nonneg _
  set S : Set (Vec d × ℝ) := ball (0 : Vec d) R ×ˢ Ioo 0 t with hSdef
  have hSm : MeasurableSet S := (isOpen_ball_zero R).measurableSet.prod measurableSet_Ioo
  have hμT : volume.restrict S ≤ volume.restrict ((ball (0 : Vec d) R) ×ˢ Icc 0 T) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl
      fun τ (hτ : τ ∈ Ioo 0 t) => (⟨hτ.1.le, hτ.2.le.trans ht.2⟩ : τ ∈ Icc 0 T)) le_rfl
  set fg : Vec d × ℝ → ℝ := fun z => PDE.vecDot (flux a u z) (u.grad z) with hfgdef
  have hfgI : Integrable fg (volume.restrict S) :=
    integrable_vecDot (fun i => (QSH.MaximumPrinciple.memLp_flux hΛ a u i).mono_measure hμT)
      (fun i => (u.gradMemL2 i).mono_measure hμT)
  have hfgnn : ∀ z, 0 ≤ fg z := fun z => vecDot_flux_grad_nonneg a u z
  have humeas : AEStronglyMeasurable u.toFun (volume.restrict S) :=
    u.memL2.aestronglyMeasurable.mono_measure hμT
  -- the radii and the profiles
  set rn : ℕ → ℝ := fun n => R - R / ((n : ℝ) + 2) with hrndef
  have hrnpos : ∀ n, 0 < rn n := fun n => by
    have : R / ((n : ℝ) + 2) < R := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    simp only [hrndef]; linarith
  have hrnR : ∀ n, rn n < R := fun n => by
    have : 0 < R / ((n : ℝ) + 2) := by positivity
    simp only [hrndef]; linarith
  have hrnlim : Tendsto rn atTop (𝓝 R) := by
    have h1 : Tendsto (fun n : ℕ => R / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat R).comp (tendsto_add_atTop_nat 2)).congr
        fun n => by simp
    simpa [hrndef] using (tendsto_const_nhds (x := R)).sub h1
  set G : ℕ → Vec d × ℝ → ℝ := fun n => (ball (0 : Vec d) (rn n) ×ˢ Ioo 0 t).indicator
    fun z => deriv (deriv (quadProfile ((n : ℝ) + 1))) (u.toFun z) * fg z with hGdef
  have hGm : ∀ n, MeasurableSet (ball (0 : Vec d) (rn n) ×ˢ Ioo 0 t) := fun n =>
    (isOpen_ball_zero (rn n)).measurableSet.prod measurableSet_Ioo
  have hsubn : ∀ n, ball (0 : Vec d) (rn n) ×ˢ Ioo 0 t ⊆ S := fun n =>
    Set.prod_mono (fun x hx => by
      simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith [hrnR n]) subset_rfl
  -- each term is bounded by the initial energy
  have hstep : ∀ n, ∫ z in S, G n z ≤ ∫ x in ball (0 : Vec d) R, u.toFun (x, 0) ^ 2 := by
    intro n
    have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hm0 := aestronglyMeasurable_slice_ball hR u (show (0 : ℝ) ∈ Icc 0 T from
      ⟨le_rfl, ht.1.trans ht.2⟩)
    have hFi : IntegrableOn (fun x => quadProfile ((n : ℝ) + 1) (u.toFun (x, 0)))
        (ball (0 : Vec d) R) :=
      hinit.mono' ((contDiff_quadProfile hM).continuous.comp_aestronglyMeasurable hm0)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (quadProfile_nonneg hM _)]
          exact quadProfile_le_sq hM _)
    have hD := integral_dissipation_le_initial hΛ a hR u hu hH01 (contDiff_quadProfile hM)
      (lipschitzWith_quadProfile hM) (quadProfile_zero hM)
      ⟨Real.toNNReal (2 * ((n : ℝ) + 1)), fun s => by
        rw [Real.coe_toNNReal _ (by positivity)]; exact (abs_deriv_quadProfile_le hM s).1⟩
      ⟨2, fun s => by
        rw [abs_of_nonneg (deriv_deriv_quadProfile_mem hM s).1]
        exact_mod_cast (deriv_deriv_quadProfile_mem hM s).2⟩
      (quadProfile_nonneg hM) (fun s => (deriv_deriv_quadProfile_mem hM s).1) (CF := 2)
      (by norm_num) (fun s => (abs_deriv_quadProfile_le hM s).2) hFi ht h0t (hrnpos n) (hrnR n)
    have he : ∫ z in S, G n z = ∫ z in ball (0 : Vec d) (rn n) ×ˢ Ioo 0 t,
        deriv (deriv (quadProfile ((n : ℝ) + 1))) (u.toFun z) * fg z := by
      rw [hGdef, setIntegral_indicator (hGm n), inter_eq_right.2 (hsubn n)]
    rw [he]
    exact hD.trans (integral_mono hFi hinit fun x => quadProfile_le_sq hM _)
  -- dominated convergence
  have hlim : Tendsto (fun n => ∫ z in S, G n z) atTop (𝓝 (∫ z in S, 2 * fg z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => 2 * fg z) (fun n => ?_)
      (hfgI.const_mul 2) (fun n => Eventually.of_forall fun z => ?_) ?_
    · have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact ((((continuous_deriv_deriv (contDiff_quadProfile hM)).comp_aestronglyMeasurable
        humeas).mul hfgI.aestronglyMeasurable).indicator (hGm n))
    · have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 := deriv_deriv_quadProfile_mem hM (u.toFun z)
      simp only [hGdef]
      by_cases hz : z ∈ ball (0 : Vec d) (rn n) ×ˢ Ioo 0 t
      · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h2.1 (hfgnn z))]
        exact mul_le_mul_of_nonneg_right h2.2 (hfgnn z)
      · rw [indicator_of_notMem hz, norm_zero]
        exact mul_nonneg (by norm_num) (hfgnn z)
    · filter_upwards [ae_restrict_mem hSm] with z hz
      have hzU := (mem_ball_zero_iff hR z.1).1 hz.1
      have hsq : Tendsto (fun n => rn n ^ 2) atTop (𝓝 (R ^ 2)) := hrnlim.pow 2
      have hev : ∀ᶠ n in atTop, z ∈ ball (0 : Vec d) (rn n) ×ˢ Ioo 0 t := by
        filter_upwards [hsq.eventually (lt_mem_nhds hzU)] with n hn
        exact ⟨(mem_ball_zero_iff (hrnpos n) z.1).2 hn, hz.2⟩
      have hconv := (tendsto_deriv_deriv_quadProfile (u.toFun z)).mul_const (fg z)
      refine hconv.congr' ?_
      filter_upwards [hev] with n hn
      simp only [hGdef, indicator_of_mem hn]
  have hle := le_of_tendsto' hlim hstep
  rw [integral_const_mul] at hle
  exact hle

end QSH.CauchyDirichlet
