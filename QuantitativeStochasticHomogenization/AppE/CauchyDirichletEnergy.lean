import QuantitativeStochasticHomogenization.AppE.CauchyDirichletPairing

/-!
# The Cauchy–Dirichlet problem on `(0, T) × B_R`: the `L²` energy bound

Library lemmas (no book statement) for the existence input of Lemma E.8, Step 1 (AKM.txt
30656–30667). For a solution `u` of `(∂ₜ - ∇·a∇)u = 0` on `(0, T) × B_R` (`PDE.ParH1Function`,
`IsParabolicSolution`) whose slices lie in `H¹₀(B_R)` for almost every time, and every convex `C²`
profile `F ≥ 0` with `F(0) = 0` and bounded `F'`, `F''`, `|F'(s)| ≤ C|s|`:
`∫_{B_R} F(u(·, t)) ≤ ∫_{B_R} F(u(·, 0))` for every `t ∈ [0, T]` (`lintegral_F_le_initial`). This is
the renormalized slab identity of `AppE/MaximumPrinciple.lean` (`moment_slab_identity`) with the
boundary layer cutoffs, keeping the initial moment (`moment_layerCutoff_le_initial`): no Steklov
averaging is needed once `u` is a `ParH1Function`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH.CauchyDirichlet

open QSH.MaximumPrinciple

variable {d : ℕ} {Λ : ℝ}

/-- **The cutoff moment at time `t`, with the initial moment** (copy of `moment_layerCutoff_le`
without `F(u(·, 0)) = 0`): with `ζ` the cutoff of `B_R` at distance `h`, and `μ > 0`,
`∫ ζ² F(u(·, t)) ≤ ∫ ζ² F(u(·, 0)) + 32 C (128 d (d+1)² μ ∫∫ |∇u|² + μ⁻¹ ∫∫_{layer} |a∇u|²)`. The renormalized slab
identity, the sign of the term with `F''`, the pointwise algebra and the boundary layer estimate. -/
theorem moment_layerCutoff_le_initial (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R h : ℝ} (hh : 0 < h)
    (h4 : 4 * h ≤ R) {T : ℝ} (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0)) {t : ℝ}
    (ht : t ∈ Icc 0 T) (h0t : 0 < t)
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 t)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {L : NNReal} (hFL : LipschitzWith L F) (hF0 : F 0 = 0)
    (hF' : ∃ C : NNReal, ∀ s, |deriv F s| ≤ C) (hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C)
    (hF''nn : ∀ s, 0 ≤ deriv (deriv F) s) {CF : ℝ} (hCF : 0 ≤ CF)
    (hF'lin : ∀ s, |deriv F s| ≤ CF * |s|)
    {μ : ℝ} (hμ : 0 < μ) :
    moment u F (fun x => layerCutoff R h x ^ 2) t ≤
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
  have hmt : moment u F ξ t = moment u F ξ 0 - ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, remainder a u F ξ z := by
    rw [(PDE.Parabolic.WeakSlice.integral_prod_slices hremI).2]
    linarith
  -- the bound of `-r`
  set B : Vec d × ℝ → ℝ := fun z => 32 * CF * (d * μ / h ^ 2) *
      ((layer R h).indicator (fun _ => (1 : ℝ)) z.1 * u.toFun z ^ 2) +
    32 * CF / μ * ((layer R h).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z))
    with hBdef
  have hμT : volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t) ≤ volume.restrict ((ball (0 : Vec d) R) ×ˢ Icc 0 T) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl hJ) le_rfl
  have hind : AEStronglyMeasurable (fun z : Vec d × ℝ =>
      (layer R h).indicator (fun _ => (1 : ℝ)) z.1) (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    ((measurable_const.indicator (measurableSet_layer R h)).comp measurable_fst).aestronglyMeasurable
  have hindb : ∀ z : Vec d × ℝ, ‖(layer R h).indicator (fun _ => (1 : ℝ)) z.1‖ ≤ 1 := fun z => by
    by_cases hz : z.1 ∈ layer R h <;> simp [Set.indicator, hz]
  have hI1 : Integrable (fun z => (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * u.toFun z ^ 2)
      (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    (u.memL2.mono_measure hμT).integrable_sq.bdd_mul hind (c := 1)
      (Eventually.of_forall hindb)
  have hflux : ∀ i, MemLp (fun z => flux a u z i) 2 (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    fun i => (QSH.MaximumPrinciple.memLp_flux hΛ a u i).mono_measure hμT
  have hI2 : Integrable (fun z => (layer R h).indicator (fun _ => (1 : ℝ)) z.1 *
      euclideanSq (flux a u z)) (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    (integrable_vecDot hflux hflux).bdd_mul hind (c := 1) (Eventually.of_forall hindb)
  have hBI : Integrable B (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    (hI1.const_mul _).add (hI2.const_mul _)
  have hpt : ∀ z, -remainder a u F ξ z ≤ B z := by
    intro z
    have hterm1 : 0 ≤ deriv (deriv F) (u.toFun z) * ξ z.1 *
        PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z)) (u.grad z) :=
      mul_nonneg (mul_nonneg (hF''nn _) (sq_nonneg _)) (vecDot_flux_grad_nonneg a u z)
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
  have hmono : -∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, remainder a u F ξ z ≤ ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, B z := by
    rw [← integral_neg]
    exact integral_mono hremI.neg hBI hpt
  have hBint : ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, B z = 32 * CF * (d * μ / h ^ 2) *
      (∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * u.toFun z ^ 2) +
      32 * CF / μ * ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
        (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z) := by
    rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
      integral_const_mul]
  have hP := spacetime_layer_le hh h4 u hJ hH01
  have hE0 : 0 ≤ ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, euclideanSq (u.grad z) :=
    integral_nonneg fun z => euclideanSq_nonneg_mp _
  have hc : 0 ≤ 32 * CF * (d * μ / h ^ 2) := by positivity
  have hP' := mul_le_mul_of_nonneg_left hP hc
  calc moment u F ξ t ≤ moment u F ξ 0 + ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, B z := by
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

/-- **The renormalized energy inequality on `B_R`** with zero lateral data: for every convex `C²`
profile `F ≥ 0`, `F(0) = 0`, with `F'`, `F''` bounded and `|F'(s)| ≤ C|s|`,
`∫_{B_R} F(u(·,t)) ≤ ∫_{B_R} F(u(·,0))` for every `t ∈ [0,T]`. -/
theorem lintegral_F_le_initial (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ} (hR : 0 < R)
    {T : ℝ} (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0))
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {L : NNReal} (hFL : LipschitzWith L F) (hF0 : F 0 = 0)
    (hF' : ∃ C : NNReal, ∀ s, |deriv F s| ≤ C) (hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C)
    (hFnn : ∀ s, 0 ≤ F s) (hF''nn : ∀ s, 0 ≤ deriv (deriv F) s) {CF : ℝ} (hCF : 0 ≤ CF)
    (hF'lin : ∀ s, |deriv F s| ≤ CF * |s|)
    (hinit : IntegrableOn (fun x => F (u.toFun (x, 0))) (ball (0 : Vec d) R))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (F (u.toFun (x, t))) ≤
      ENNReal.ofReal (∫ x in ball (0 : Vec d) R, F (u.toFun (x, 0))) := by
  set I0 : ℝ := ∫ x in ball (0 : Vec d) R, F (u.toFun (x, 0)) with hI0
  rcases ht.1.lt_or_eq with h0t | h0t
  swap
  · subst h0t
    exact (ofReal_integral_eq_lintegral_ofReal hinit
      (Eventually.of_forall fun x => hFnn _)).symm.le
  have hH01t : ∀ᵐ τ ∂(volume.restrict (Ioo 0 t)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hH01
  set E : ℝ := ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, euclideanSq (u.grad z)
  set K : ℝ := 32 * CF * (128 * d * (d + 1) ^ 2 * E)
  -- the radii exhausting `B_R`
  have hU : (ball (0 : Vec d) R) = ⋃ n : ℕ, ball (0 : Vec d) (R - R / (n + 2)) := by
    ext x
    simp only [Set.mem_iUnion, ball, Set.mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (R / (R - euclideanNorm (x - 0)))
      refine ⟨n, ?_⟩
      have hpos : 0 < R - euclideanNorm (x - 0) := by linarith
      have h1 : R / (R - euclideanNorm (x - 0)) < n + 2 := by linarith
      have h2 : R / (n + 2) < R - euclideanNorm (x - 0) := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hpos] at h1
        linarith
      linarith
    · rintro ⟨n, hn⟩
      have : 0 < R / (n + 2) := by positivity
      linarith
  have hdir : Directed (· ⊆ ·) (fun n : ℕ => ball (0 : Vec d) (R - R / (n + 2))) := by
    refine Monotone.directed_le (fun n m hnm => ?_)
    intro x hx
    simp only [ball, Set.mem_ofPred_eq] at hx ⊢
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have : R / ((m : ℝ) + 2) ≤ R / ((n : ℝ) + 2) :=
      div_le_div_of_nonneg_left hR.le (by positivity) (by linarith)
    linarith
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
  have hmain : ∀ n : ℕ, IntegrableOn (fun x => F (u.toFun (x, t)))
      (ball (0 : Vec d) (R - R / (n + 2))) ∧
      ∫ x in ball (0 : Vec d) (R - R / (n + 2)), F (u.toFun (x, t)) ≤ I0 := by
    intro n
    set r : ℝ := R - R / (n + 2) with hrdef
    have hr : 0 < r := by
      have : R / (n + 2) < R := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    have hrR : r < R := by
      have : 0 < R / (n + 2) := by positivity
      linarith
    set c : ℝ := min (R / 4) ((R - r) / 2) with hcdef
    have hc : 0 < c := lt_min (by linarith) (by linarith)
    -- the cutoffs at distance `h ≤ c` are `1` on `B_r`
    have hcut : ∀ h, 0 < h → h ≤ c → ∀ x ∈ ball (0 : Vec d) r, layerCutoff R h x = 1 := by
      intro h hh hhc x hx
      have h4 : 4 * h ≤ R := by have := min_le_left (R / 4) ((R - r) / 2); linarith
      refine layerCutoff_eq_one hh h4 ?_
      have hx' := (mem_ball_zero_iff hr x).1 hx
      have : r ≤ R - 2 * h := by have := min_le_right (R / 4) ((R - r) / 2); linarith
      nlinarith
    have hrU : ball (0 : Vec d) r ⊆ (ball (0 : Vec d) R) := fun x hx => by
      simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith
    have hrm : MeasurableSet (ball (0 : Vec d) r) := (isOpen_ball_zero r).measurableSet
    -- `∫_{B_r} F(u(t))` is bounded by the cutoff moments
    have hFr : ∀ h, 0 < h → h ≤ c →
        IntegrableOn (fun x => F (u.toFun (x, t))) (ball (0 : Vec d) r) ∧
        ∫ x in ball (0 : Vec d) r, F (u.toFun (x, t)) ≤
          moment u F (fun x => layerCutoff R h x ^ 2) t := by
      intro h hh hhc
      have h4 : 4 * h ≤ R := by have := min_le_left (R / 4) ((R - r) / 2); linarith
      have hint := integrableOn_cutoff_F (isOpen_ball_zero R).measurableSet u hFL hF0
        (layerCutoff_contDiff hh h4).continuous (layerCutoff_hasCompactSupport hh h4)
        (tsupport_layerCutoff_subset hh h4) (τ := t) ⟨h0t.le, ht.2⟩
      have heq : ∀ x ∈ ball (0 : Vec d) r,
          layerCutoff R h x ^ 2 * F (u.toFun (x, t)) = F (u.toFun (x, t)) := fun x hx => by
        rw [hcut h hh hhc x hx]; ring
      have hintr : IntegrableOn (fun x => F (u.toFun (x, t))) (ball (0 : Vec d) r) :=
        (hint.mono_set hrU).congr_fun heq hrm
      refine ⟨hintr, ?_⟩
      rw [← setIntegral_congr_fun hrm heq]
      exact setIntegral_mono_set hint (Eventually.of_forall fun x =>
        mul_nonneg (sq_nonneg _) (hFnn _)) (Eventually.of_forall hrU)
    have hFrI := (hFr c hc le_rfl).1
    -- the layer term tends to zero
    set hs : ℕ → ℝ := fun k => c / (k + 1)
    have hspos : ∀ k, 0 < hs k := fun k => by positivity
    have hsle : ∀ k, hs k ≤ c := fun k => div_le_self hc.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    have hs0 : Tendsto hs atTop (𝓝 0) :=
      ((tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)).congr
        fun k => by simp [hs]
    have hJ : Ioo 0 t ⊆ Icc 0 T := fun τ hτ => ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
    have hμT : volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t) ≤ volume.restrict ((ball (0 : Vec d) R) ×ˢ Icc 0 T) :=
      Measure.restrict_mono (Set.prod_mono subset_rfl hJ) le_rfl
    have hflux : Integrable (fun z => euclideanSq (flux a u z)) (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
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
    -- for every `μ > 0`, `∫_{B_r} F(u(t)) ≤ I0 + K μ`
    have hbound : ∀ μ, 0 < μ → ∫ x in ball (0 : Vec d) r, F (u.toFun (x, t)) ≤ I0 + K * μ := by
      intro μ hμ
      have hstep : ∀ k, ∫ x in ball (0 : Vec d) r, F (u.toFun (x, t)) ≤
          I0 + 32 * CF * (128 * d * (d + 1) ^ 2 * μ * E + 1 / μ *
            ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
              (layer R (hs k)).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z)) := by
        intro k
        have h4 : 4 * hs k ≤ R := by
          have := min_le_left (R / 4) ((R - r) / 2); linarith [hsle k]
        have hmk := moment_layerCutoff_le_initial hΛ a (hspos k) h4 u hu ht h0t hH01t hF hFL hF0
          hF' hF'' hF''nn hCF hF'lin hμ
        have := hm0le (hs k) (hspos k) h4
        linarith [(hFr (hs k) (hspos k) (hsle k)).2]
      have hlim : Tendsto (fun k => I0 + 32 * CF * (128 * d * (d + 1) ^ 2 * μ * E + 1 / μ *
          ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
            (layer R (hs k)).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z)))
          atTop (𝓝 (I0 + K * μ)) := by
        have := (((tendsto_const_nhds (x := 128 * (d : ℝ) * (d + 1) ^ 2 * μ * E)).add
          (hlayer.const_mul (1 / μ))).const_mul (32 * CF)).const_add I0
        convert this using 2
        simp only [K]; ring
      exact ge_of_tendsto' hlim hstep
    have hle : ∫ x in ball (0 : Vec d) r, F (u.toFun (x, t)) ≤ I0 := by
      have hlim : Tendsto (fun μ => I0 + K * μ) (𝓝[>] 0) (𝓝 I0) := by
        have := ((show Continuous fun μ : ℝ => I0 + K * μ from
          continuous_const.add (continuous_const_mul K)).tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun μ hμ => hbound μ hμ)
    exact ⟨hFrI, hle⟩
  have hsup := setLIntegral_iUnion_of_directed (μ := volume)
    (fun x => ENNReal.ofReal (F (u.toFun (x, t)))) hdir
  rw [← hU] at hsup
  rw [hsup]
  refine iSup_le fun n => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hmain n).1 (Eventually.of_forall fun x => hFnn _)]
  exact ENNReal.ofReal_le_ofReal (hmain n).2

/-- The time slices of a `ParH1Function` on a ball are a.e. strongly measurable on the ball (each is
in `L²` on the compact supports of the layer cutoffs, which cover the ball). -/
theorem aestronglyMeasurable_slice_ball {R : ℝ} (hR : 0 < R) {T : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    AEStronglyMeasurable (fun x => u.toFun (x, t)) (volume.restrict (ball (0 : Vec d) R)) := by
  have hh : ∀ n : ℕ, 0 < R / (4 * ((n : ℝ) + 2)) := fun n => by positivity
  have h4 : ∀ n : ℕ, 4 * (R / (4 * ((n : ℝ) + 2))) ≤ R := fun n => by
    have : R / (4 * ((n : ℝ) + 2)) ≤ R / 4 :=
      div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
    linarith
  have hcov : ball (0 : Vec d) R ⊆
      ⋃ n : ℕ, tsupport (layerCutoff (d := d) R (R / (4 * ((n : ℝ) + 2)))) := by
    intro x hx
    have hx' : euclideanNorm (x - 0) < R := by simpa only [ball, Set.mem_ofPred_eq] using hx
    obtain ⟨n, hn⟩ := exists_nat_gt (R / (R - euclideanNorm (x - 0)))
    have hpos : 0 < R - euclideanNorm (x - 0) := by linarith
    have h1 : R / (R - euclideanNorm (x - 0)) < n + 2 := by linarith
    have h2 : R / (n + 2) < R - euclideanNorm (x - 0) := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at h1
      linarith
    have h3 : 2 * (R / (4 * ((n : ℝ) + 2))) ≤ R / ((n : ℝ) + 2) := by
      have e : 2 * (R / (4 * ((n : ℝ) + 2))) = R / (2 * ((n : ℝ) + 2)) := by
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_left hR.le (by positivity) (by linarith)
    have hxin : x ∈ ball (0 : Vec d) (R - 2 * (R / (4 * ((n : ℝ) + 2)))) := by
      simp only [ball, Set.mem_ofPred_eq]
      linarith
    have hsq := (mem_ball_zero_iff (by linarith [h4 n, hh n]) x).1 hxin
    have hone := layerCutoff_eq_one (hh n) (h4 n) hsq
    refine mem_iUnion.2 ⟨n, subset_tsupport _ ?_⟩
    rw [Function.mem_support, hone]
    exact one_ne_zero
  refine (aestronglyMeasurable_iUnion_iff.2 fun n => ?_).mono_set hcov
  exact (u.sliceL2loc t ht _ (layerCutoff_hasCompactSupport (hh n) (h4 n))
    (tsupport_layerCutoff_subset (hh n) (h4 n))).aestronglyMeasurable

/-! ### The quadratic profiles `F_M(s) = 2M(√(M² + s²) − M)` -/

/-- The convex profile `2M(√(M² + s²) − M)`: `C²`, Lipschitz, below `s²`, and tending to `s²`. -/
def quadProfile (M s : ℝ) : ℝ := 2 * M * (Real.sqrt (M ^ 2 + s ^ 2) - M)

section QuadProfile

variable {M : ℝ} (hM : 0 < M)
include hM

private theorem quadProfile_sqrt_pos (s : ℝ) : 0 < Real.sqrt (M ^ 2 + s ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

private theorem quadProfile_le_sqrt (s : ℝ) : M ≤ Real.sqrt (M ^ 2 + s ^ 2) :=
  calc M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM.le).symm
    _ ≤ Real.sqrt (M ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])

private theorem quadProfile_sq_sqrt (s : ℝ) : Real.sqrt (M ^ 2 + s ^ 2) ^ 2 = M ^ 2 + s ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem quadProfile_nonneg (s : ℝ) : 0 ≤ quadProfile M s := by
  unfold quadProfile
  have := quadProfile_le_sqrt hM s
  have : 0 ≤ 2 * M := by linarith
  nlinarith

private theorem quadProfile_zero : quadProfile M 0 = 0 := by
  simp [quadProfile, Real.sqrt_sq hM.le]

private theorem quadProfile_le_sq (s : ℝ) : quadProfile M s ≤ s ^ 2 := by
  unfold quadProfile
  set q := Real.sqrt (M ^ 2 + s ^ 2)
  have hq2 : q ^ 2 = M ^ 2 + s ^ 2 := quadProfile_sq_sqrt hM s
  nlinarith [sq_nonneg (q - M)]

private theorem sq_sub_quadProfile_le (s : ℝ) : s ^ 2 - quadProfile M s ≤ s ^ 4 / (4 * M ^ 2) := by
  unfold quadProfile
  have hqM := quadProfile_le_sqrt hM s
  set q := Real.sqrt (M ^ 2 + s ^ 2)
  have hq2 : q ^ 2 = M ^ 2 + s ^ 2 := quadProfile_sq_sqrt hM s
  have hs2 : s ^ 2 = q ^ 2 - M ^ 2 := by linarith
  have hs4 : s ^ 4 = (q ^ 2 - M ^ 2) ^ 2 := by rw [← hs2]; ring
  rw [le_div_iff₀ (by positivity), hs4, hs2]
  nlinarith [mul_nonneg (pow_nonneg (sub_nonneg.2 hqM) 3) (by linarith : (0 : ℝ) ≤ q + 3 * M)]

private theorem contDiff_quadProfile : ContDiff ℝ 2 (quadProfile M) := by
  have h1 : ContDiff ℝ 2 (fun s : ℝ => M ^ 2 + s ^ 2) := contDiff_const.add (contDiff_id.pow 2)
  exact contDiff_const.mul ((h1.sqrt fun s => by positivity).sub contDiff_const)

private theorem hasDerivAt_quadProfile_sqrt (s : ℝ) :
    HasDerivAt (fun y => Real.sqrt (M ^ 2 + y ^ 2)) (s / Real.sqrt (M ^ 2 + s ^ 2)) s := by
  have h1 : HasDerivAt (fun y : ℝ => M ^ 2 + y ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_id s).pow 2).const_add (M ^ 2)
  have h2 := h1.sqrt (by positivity)
  convert h2 using 1
  exact (mul_div_mul_left s _ two_ne_zero).symm

private theorem deriv_quadProfile :
    deriv (quadProfile M) = fun s => 2 * M * (s / Real.sqrt (M ^ 2 + s ^ 2)) :=
  funext fun s => (((hasDerivAt_quadProfile_sqrt hM s).sub_const M).const_mul (2 * M)).deriv

private theorem deriv_deriv_quadProfile (s : ℝ) :
    deriv (deriv (quadProfile M)) s = 2 * (M / Real.sqrt (M ^ 2 + s ^ 2)) ^ 3 := by
  rw [deriv_quadProfile hM]
  have hq := quadProfile_sqrt_pos hM s
  have h : HasDerivAt (fun y => 2 * M * (y / Real.sqrt (M ^ 2 + y ^ 2)))
      (2 * M * ((1 * Real.sqrt (M ^ 2 + s ^ 2) - s * (s / Real.sqrt (M ^ 2 + s ^ 2))) /
        Real.sqrt (M ^ 2 + s ^ 2) ^ 2)) s :=
    ((hasDerivAt_id s).div (hasDerivAt_quadProfile_sqrt hM s) hq.ne').const_mul (2 * M)
  rw [h.deriv]
  have hq2 := quadProfile_sq_sqrt hM s
  set q := Real.sqrt (M ^ 2 + s ^ 2)
  have e1 : 1 * q - s * (s / q) = M ^ 2 / q := by
    field_simp
    nlinarith [hq2]
  rw [e1]
  field_simp

private theorem abs_deriv_quadProfile_le (s : ℝ) :
    |deriv (quadProfile M) s| ≤ 2 * M ∧ |deriv (quadProfile M) s| ≤ 2 * |s| := by
  rw [deriv_quadProfile hM]
  have hq := quadProfile_sqrt_pos hM s
  have hqM := quadProfile_le_sqrt hM s
  have hsq : |s| ≤ Real.sqrt (M ^ 2 + s ^ 2) := Real.abs_le_sqrt (by nlinarith [sq_nonneg M])
  set q := Real.sqrt (M ^ 2 + s ^ 2)
  simp only
  rw [abs_mul, abs_div, abs_of_pos hq, abs_of_pos (by positivity : (0 : ℝ) < 2 * M)]
  constructor
  · exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hsq hq.le)
  · calc 2 * M * (|s| / q) = 2 * |s| * (M / q) := by ring
      _ ≤ 2 * |s| * 1 :=
        mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hqM hq.le) (by positivity)
      _ = 2 * |s| := mul_one _

private theorem deriv_deriv_quadProfile_mem (s : ℝ) :
    0 ≤ deriv (deriv (quadProfile M)) s ∧ deriv (deriv (quadProfile M)) s ≤ 2 := by
  rw [deriv_deriv_quadProfile hM]
  have hq := quadProfile_sqrt_pos hM s
  have h0 : 0 ≤ M / Real.sqrt (M ^ 2 + s ^ 2) := by positivity
  have h1 : M / Real.sqrt (M ^ 2 + s ^ 2) ≤ 1 := div_le_one_of_le₀ (quadProfile_le_sqrt hM s) hq.le
  exact ⟨by positivity, by nlinarith [pow_le_one₀ h0 h1 (n := 3)]⟩

private theorem lipschitzWith_quadProfile : LipschitzWith (Real.toNNReal (2 * M)) (quadProfile M) := by
  refine lipschitzWith_of_nnnorm_deriv_le
    ((contDiff_quadProfile hM).differentiable (by norm_num)) fun s => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity), Real.norm_eq_abs]
  exact (abs_deriv_quadProfile_le hM s).1

end QuadProfile

private theorem tendsto_quadProfile (s : ℝ) :
    Tendsto (fun n : ℕ => quadProfile ((n : ℝ) + 1) s) atTop (𝓝 (s ^ 2)) := by
  have hlow : Tendsto (fun n : ℕ => s ^ 2 - s ^ 4 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (s ^ 2)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (s ^ 4)).const_sub (s ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
    (fun n => quadProfile_le_sq (by positivity) s)
  have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 := sq_sub_quadProfile_le hM s
  have h2 : s ^ 4 / (4 * ((n : ℝ) + 1) ^ 2) ≤ s ^ 4 * (1 / ((n : ℝ) + 1)) := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) hM
      (by nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  show s ^ 2 - s ^ 4 * (1 / ((n : ℝ) + 1)) ≤ quadProfile ((n : ℝ) + 1) s
  linarith

/-- **The `L²` energy bound on a ball** with zero lateral data: if `u` solves
`(∂ₜ - ∇·a∇)u = 0` on `(0, T) × B_R` with `u(·, τ) ∈ H¹₀(B_R)` for almost every `τ`, then
`∫_{B_R} u(·, t)² ≤ ∫_{B_R} u(·, 0)²` for every `t ∈ [0, T]`. -/
theorem lintegral_sq_le_initial (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ} (hR : 0 < R)
    {T : ℝ} (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0))
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    (hinit : IntegrableOn (fun x => u.toFun (x, 0) ^ 2) (ball (0 : Vec d) R))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (u.toFun (x, t) ^ 2) ≤
      ENNReal.ofReal (∫ x in ball (0 : Vec d) R, u.toFun (x, 0) ^ 2) := by
  have hT : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hm0 := aestronglyMeasurable_slice_ball hR u hT
  have hmt := aestronglyMeasurable_slice_ball hR u ht
  have hstep : ∀ n : ℕ, ∫⁻ x in ball (0 : Vec d) R,
      ENNReal.ofReal (quadProfile ((n : ℝ) + 1) (u.toFun (x, t))) ≤
        ENNReal.ofReal (∫ x in ball (0 : Vec d) R, u.toFun (x, 0) ^ 2) := by
    intro n
    have hM : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hFi : IntegrableOn (fun x => quadProfile ((n : ℝ) + 1) (u.toFun (x, 0)))
        (ball (0 : Vec d) R) :=
      hinit.mono' ((contDiff_quadProfile hM).continuous.comp_aestronglyMeasurable hm0)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (quadProfile_nonneg hM _)]
          exact quadProfile_le_sq hM _)
    refine (lintegral_F_le_initial hΛ a hR u hu hH01 (contDiff_quadProfile hM)
      (lipschitzWith_quadProfile hM) (quadProfile_zero hM)
      ⟨Real.toNNReal (2 * ((n : ℝ) + 1)), fun s => by
        rw [Real.coe_toNNReal _ (by positivity)]; exact (abs_deriv_quadProfile_le hM s).1⟩
      ⟨2, fun s => by
        rw [abs_of_nonneg (deriv_deriv_quadProfile_mem hM s).1]
        exact_mod_cast (deriv_deriv_quadProfile_mem hM s).2⟩
      (quadProfile_nonneg hM) (fun s => (deriv_deriv_quadProfile_mem hM s).1) (CF := 2)
      (by norm_num) (fun s => (abs_deriv_quadProfile_le hM s).2) hFi ht).trans ?_
    exact ENNReal.ofReal_le_ofReal (integral_mono hFi hinit fun x => quadProfile_le_sq hM _)
  have hmeas : ∀ n : ℕ, AEMeasurable
      (fun x => ENNReal.ofReal (quadProfile ((n : ℝ) + 1) (u.toFun (x, t))))
      (volume.restrict (ball (0 : Vec d) R)) := fun n =>
    ((contDiff_quadProfile (by positivity : (0 : ℝ) < (n : ℝ) + 1)).continuous.comp_aestronglyMeasurable
      hmt).aemeasurable.ennreal_ofReal
  calc ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (u.toFun (x, t) ^ 2)
      = ∫⁻ x in ball (0 : Vec d) R, liminf (fun n : ℕ =>
          ENNReal.ofReal (quadProfile ((n : ℝ) + 1) (u.toFun (x, t)))) atTop := by
        refine lintegral_congr fun x => ?_
        exact ((ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_quadProfile (u.toFun (x, t)))).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ x in ball (0 : Vec d) R,
          ENNReal.ofReal (quadProfile ((n : ℝ) + 1) (u.toFun (x, t)))) atTop :=
        lintegral_liminf_le' hmeas
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hstep)

end QSH.CauchyDirichlet
