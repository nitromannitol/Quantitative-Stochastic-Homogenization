import QuantitativeStochasticHomogenization.AppE.MaximumPrinciple
import QuantitativeStochasticHomogenization.AppE.LemmaE5
import QuantitativeStochasticHomogenization.AppB.H2Energy

/-!
# Steps of the proof of Lemma E.7

Armstrong–Kuusi–Mourrat, Appendix E, proof of Lemma E.7 (AKM.txt 30457-30599).

* The renormalized energy inequality with an initial term on `(0, t) × B_R` with zero lateral
  data: `∫_{B_R} F(u(·, t)) ≤ ∫_{B_R} F(u(·, 0))` for convex `F ≥ 0` with `F(0) = 0`. With
  `F(s) = |s| - ε log(1 + |s|/ε)`, whose derivative is the book's test function `u/(ε + u)` on
  `u ≥ 0`, it is the testing step of (E.26) (AKM.txt 30586-30599).
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH
namespace E7

open MaximumPrinciple

variable {d : ℕ} {Λ : ℝ}

/-! ### The renormalized moment with an initial term -/

/-- **The cutoff moment at time `t`, with the initial moment**: with `ζ` the cutoff of `B_R` at
distance `h`, and `μ > 0`, `∫ ζ² F(u(·, t)) ≤ ∫ ζ² F(u(·, 0)) + 32 C (128 d (d+1)² μ ∫∫ |∇u|² +
μ⁻¹ ∫∫_{layer} |a∇u|²)`. The proof of `MaximumPrinciple.moment_layerCutoff_le`, keeping the
initial moment. -/
theorem moment_layerCutoff_le_init (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R h : ℝ} (hh : 0 < h)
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
      moment u F (fun x => layerCutoff R h x ^ 2) 0 +
      32 * CF * (128 * d * (d + 1) ^ 2 * μ *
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
  have hmt : moment u F ξ t = moment u F ξ 0 -
      ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, remainder a u F ξ z := by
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
    fun i => (MaximumPrinciple.memLp_flux hΛ a u i).mono_measure hμT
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
  have hmono : -∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, remainder a u F ξ z ≤
      ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, B z := by
    rw [← integral_neg]
    exact integral_mono hremI.neg hBI hpt
  have hBint : ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, B z = 32 * CF * (d * μ / h ^ 2) *
      (∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
        (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * u.toFun z ^ 2) +
      32 * CF / μ * ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
        (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z) := by
    rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
      integral_const_mul]
  have hP := spacetime_layer_le hh h4 u hJ hH01
  have hc : 0 ≤ 32 * CF * (d * μ / h ^ 2) := by positivity
  have hP' := mul_le_mul_of_nonneg_left hP hc
  calc moment u F ξ t ≤ moment u F ξ 0 + ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, B z := by
        rw [hmt]; linarith
    _ ≤ moment u F ξ 0 + (32 * CF * (d * μ / h ^ 2) * (8 * (4 * (d + 1) * h) ^ 2 *
          ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, euclideanSq (u.grad z)) +
        32 * CF / μ * ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
          (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z)) := by
        rw [hBint]
        linarith
    _ = _ := by
        field_simp
        ring

/-- **Renormalized energy inequality on a ball with zero lateral data.** Let `u` solve
`(∂ₜ - ∇·a∇)u = 0` in `(0, T) × B_R` with `u(·, τ) ∈ H¹₀(B_R)` for almost every `τ`, and let
`F ≥ 0` be convex, `C²`, with `F(0) = 0`, bounded `F'` and `F''`, and `|F'(s)| ≤ C|s|`. Then
`∫_{B_r} F(u(·, t)) ≤ ∫_{B_R} F(u(·, 0))` for every `r < R` and `t ∈ [0, T]`: the cutoff moments
of `moment_layerCutoff_le_init`, the boundary layer tending to zero, then `μ → 0` (the proof of
`MaximumPrinciple.ae_F_eq_zero`, keeping the initial term). -/
theorem integral_ball_F_le (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ} (hR : 0 < R) {T : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0))
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {L : NNReal} (hFL : LipschitzWith L F) (hF0 : F 0 = 0)
    (hF' : ∃ C : NNReal, ∀ s, |deriv F s| ≤ C) (hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C)
    (hFnn : ∀ s, 0 ≤ F s) (hF''nn : ∀ s, 0 ≤ deriv (deriv F) s) {CF : ℝ} (hCF : 0 ≤ CF)
    (hF'lin : ∀ s, |deriv F s| ≤ CF * |s|)
    (hinitI : IntegrableOn (fun x => F (u.toFun (x, 0))) (ball (0 : Vec d) R))
    {t : ℝ} (ht : t ∈ Icc 0 T) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    IntegrableOn (fun x => F (u.toFun (x, t))) (ball (0 : Vec d) r) ∧
      ∫ x in ball (0 : Vec d) r, F (u.toFun (x, t)) ≤
        ∫ x in ball (0 : Vec d) R, F (u.toFun (x, 0)) := by
  have hrU : ball (0 : Vec d) r ⊆ (ball (0 : Vec d) R) := fun x hx => by
    simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith
  have hrm : MeasurableSet (ball (0 : Vec d) r) := (isOpen_ball_zero r).measurableSet
  rcases ht.1.lt_or_eq with h0t | h0t
  swap
  · subst h0t
    exact ⟨hinitI.mono_set hrU, setIntegral_mono_set hinitI
      (Eventually.of_forall fun x => hFnn _) (Eventually.of_forall hrU)⟩
  have hH01t : ∀ᵐ τ ∂(volume.restrict (Ioo 0 t)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hH01
  have hT : 0 ≤ T := ht.1.trans ht.2
  set I0 : ℝ := ∫ x in ball (0 : Vec d) R, F (u.toFun (x, 0)) with hI0
  set E : ℝ := ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, euclideanSq (u.grad z)
  set K : ℝ := 32 * CF * (128 * d * (d + 1) ^ 2 * E)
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
    integrable_vecDot (fun i => (MaximumPrinciple.memLp_flux hΛ a u i).mono_measure hμT)
      (fun i => (MaximumPrinciple.memLp_flux hΛ a u i).mono_measure hμT)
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
  -- the initial cutoff moments are at most `∫_{B_R} F(u(·, 0))`
  have hm0 : ∀ h, 0 < h → 4 * h ≤ R → moment u F (fun x => layerCutoff R h x ^ 2) 0 ≤ I0 := by
    intro h hh h4
    have hint := integrableOn_cutoff_F (isOpen_ball_zero R).measurableSet u hFL hF0
      (layerCutoff_contDiff hh h4).continuous (layerCutoff_hasCompactSupport hh h4)
      (tsupport_layerCutoff_subset hh h4) (τ := 0) ⟨le_rfl, hT⟩
    refine setIntegral_mono_on hint hinitI (isOpen_ball_zero R).measurableSet fun x _ => ?_
    have h0 : 0 ≤ layerCutoff R h x := PDE.canonicalBallCutoff_nonneg _ _ _ _
    have h1 : layerCutoff R h x ≤ 1 := PDE.canonicalBallCutoff_le_one _ _ _ _
    have h2 : layerCutoff R h x ^ 2 ≤ 1 := by nlinarith
    have := hFnn (u.toFun (x, 0))
    nlinarith
  -- for every `μ > 0`, `∫_{B_r} F(u(t)) ≤ ∫_{B_R} F(u(0)) + K μ`
  have hbound : ∀ μ, 0 < μ → ∫ x in ball (0 : Vec d) r, F (u.toFun (x, t)) ≤ I0 + K * μ := by
    intro μ hμ
    have hstep : ∀ k, ∫ x in ball (0 : Vec d) r, F (u.toFun (x, t)) ≤ I0 +
        32 * CF * (128 * d * (d + 1) ^ 2 * μ * E + 1 / μ * ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
          (layer R (hs k)).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z)) := by
      intro k
      have h4 : 4 * hs k ≤ R := by
        have := min_le_left (R / 4) ((R - r) / 2); linarith [hsle k]
      have hmk := moment_layerCutoff_le_init hΛ a (hspos k) h4 u hu ht h0t hH01t hF hFL hF0 hF'
        hF'' hF''nn hCF hF'lin hμ
      have := hm0 (hs k) (hspos k) h4
      linarith [(hFr (hs k) (hspos k) (hsle k)).2]
    have hlim : Tendsto (fun k => I0 + 32 * CF * (128 * d * (d + 1) ^ 2 * μ * E + 1 / μ *
        ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, (layer R (hs k)).indicator (fun _ => (1 : ℝ)) z.1 *
          euclideanSq (flux a u z))) atTop (𝓝 (I0 + K * μ)) := by
      have := (tendsto_const_nhds (x := I0)).add (((tendsto_const_nhds
        (x := 128 * (d : ℝ) * (d + 1) ^ 2 * μ * E)).add (hlayer.const_mul (1 / μ))).const_mul
        (32 * CF))
      convert this using 2
      simp only [K]; ring
    exact ge_of_tendsto' hlim hstep
  refine ⟨hFrI, ?_⟩
  have hlim : Tendsto (fun μ => I0 + K * μ) (𝓝[>] 0) (𝓝 I0) := by
    have hc : Continuous (fun μ : ℝ => I0 + K * μ) := continuous_const.add (continuous_const_mul K)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun μ hμ => hbound μ hμ)

/-! ### Convex profiles `F = ∫₀ˣ ∫₀ʳ g` -/

/-- The first antiderivative `∫₀ʳ g`. -/
def prof1 (g : ℝ → ℝ) (r : ℝ) : ℝ := ∫ ρ in (0 : ℝ)..r, g ρ

/-- The profile `F(x) = ∫₀ˣ ∫₀ʳ g`, with `F'' = g`. -/
def profile (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ r in (0 : ℝ)..x, prof1 g r

section Profile

variable {g : ℝ → ℝ} (hg : Continuous g)
include hg

theorem prof1_hasDerivAt (r : ℝ) : HasDerivAt (prof1 g) (g r) r :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 r)
    (hg.stronglyMeasurableAtFilter volume (𝓝 r)) hg.continuousAt

theorem prof1_continuous : Continuous (prof1 g) :=
  continuous_iff_continuousAt.2 fun r => (prof1_hasDerivAt hg r).continuousAt

theorem profile_hasDerivAt (x : ℝ) : HasDerivAt (profile g) (prof1 g x) x :=
  intervalIntegral.integral_hasDerivAt_right ((prof1_continuous hg).intervalIntegrable 0 x)
    ((prof1_continuous hg).stronglyMeasurableAtFilter volume (𝓝 x))
    (prof1_continuous hg).continuousAt

theorem deriv_profile : deriv (profile g) = prof1 g :=
  funext fun x => (profile_hasDerivAt hg x).deriv

theorem deriv_deriv_profile : deriv (deriv (profile g)) = g := by
  rw [deriv_profile hg]; exact funext fun r => (prof1_hasDerivAt hg r).deriv

theorem profile_contDiff : ContDiff ℝ 2 (profile g) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (profile_hasDerivAt hg x).differentiableAt, by simp, ?_⟩
  rw [deriv_profile hg, contDiff_one_iff_deriv]
  refine ⟨fun r => (prof1_hasDerivAt hg r).differentiableAt, ?_⟩
  rw [show deriv (prof1 g) = g from funext fun r => (prof1_hasDerivAt hg r).deriv]
  exact hg

omit hg in
theorem profile_zero : profile g 0 = 0 := by simp [profile]

variable (hg0 : ∀ s, 0 ≤ g s)
include hg0

omit hg in
theorem prof1_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ prof1 g r :=
  intervalIntegral.integral_nonneg hr fun ρ _ => hg0 ρ

omit hg in
theorem prof1_nonpos {r : ℝ} (hr : r ≤ 0) : prof1 g r ≤ 0 := by
  unfold prof1
  rw [intervalIntegral.integral_symm]
  exact neg_nonpos.2 (intervalIntegral.integral_nonneg hr fun ρ _ => hg0 ρ)

omit hg in
theorem profile_nonneg (x : ℝ) : 0 ≤ profile g x := by
  unfold profile
  rcases le_total 0 x with hx | hx
  · exact intervalIntegral.integral_nonneg hx fun r hr => prof1_nonneg hg0 hr.1
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hx fun r hr => neg_nonneg.2 (prof1_nonpos hg0 hr.2)

omit hg in
theorem abs_prof1_le {G : ℝ} (hgG : ∀ s, g s ≤ G) (r : ℝ) : |prof1 g r| ≤ G * |r| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r) (f := g)
    (C := G) fun s _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 s)]; exact hgG s
  rw [sub_zero, Real.norm_eq_abs] at h
  exact h

omit hg0 in
theorem profile_lipschitz {B : ℝ≥0} (hB : ∀ r, |prof1 g r| ≤ B) : LipschitzWith B (profile g) :=
  lipschitzWith_of_nnnorm_deriv_le (fun x => (profile_hasDerivAt hg x).differentiableAt)
    fun x => by
      rw [deriv_profile hg, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
      exact hB x

end Profile

/-! ### The truncated square `F_K` (for (E.25)) -/

/-- `F_K'' = 2` on `[-K, K]`, `0` off `[-K-1, K+1]`, linear between. -/
def gSq (K s : ℝ) : ℝ := 2 * max 0 (min 1 (K + 1 - |s|))

theorem gSq_continuous (K : ℝ) : Continuous (gSq K) := by unfold gSq; fun_prop

theorem gSq_nonneg (K s : ℝ) : 0 ≤ gSq K s := by unfold gSq; positivity

theorem gSq_le_two (K s : ℝ) : gSq K s ≤ 2 := by
  unfold gSq
  have : max 0 (min 1 (K + 1 - |s|)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  linarith

theorem gSq_eq_two {K s : ℝ} (hs : |s| ≤ K) : gSq K s = 2 := by
  unfold gSq
  rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]

theorem gSq_eq_zero {K s : ℝ} (hs : K + 1 ≤ |s|) : gSq K s = 0 := by
  unfold gSq
  rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]

theorem prof1_gSq_eq {K r : ℝ} (hr : |r| ≤ K) : prof1 (gSq K) r = 2 * r := by
  unfold prof1
  rw [intervalIntegral.integral_congr (g := fun _ => (2 : ℝ)) fun s hs => gSq_eq_two ?_]
  · simp [mul_comm]
  · rcases le_total 0 r with h | h
    · rw [uIcc_of_le h] at hs
      rw [abs_of_nonneg hs.1]; exact hs.2.trans ((le_abs_self r).trans hr)
    · rw [uIcc_of_ge h] at hs
      rw [abs_of_nonpos hs.2]; exact (neg_le_neg hs.1).trans ((neg_le_abs r).trans hr)

theorem profile_gSq_eq {K x : ℝ} (hx : |x| ≤ K) : profile (gSq K) x = x ^ 2 := by
  unfold profile
  rw [intervalIntegral.integral_congr (g := fun r => 2 * r) fun r hr => prof1_gSq_eq ?_]
  · rw [intervalIntegral.integral_const_mul, integral_id]; ring
  · rcases le_total 0 x with h | h
    · rw [uIcc_of_le h] at hr
      rw [abs_of_nonneg hr.1]; exact hr.2.trans ((le_abs_self x).trans hx)
    · rw [uIcc_of_ge h] at hr
      rw [abs_of_nonpos hr.2]; exact (neg_le_neg hr.1).trans ((neg_le_abs x).trans hx)

theorem abs_prof1_gSq_le_bound {K : ℝ} (hK : 0 ≤ K) (r : ℝ) :
    |prof1 (gSq K) r| ≤ 2 * (K + 1) := by
  have hcont := gSq_continuous K
  rcases le_or_gt |r| (K + 1) with hr | hr
  · have := abs_prof1_le (gSq_nonneg K) (gSq_le_two K) r
    nlinarith
  · -- beyond `K + 1` the first antiderivative is constant
    have hc : ∀ b : ℝ, |b| = K + 1 → |prof1 (gSq K) b| ≤ 2 * (K + 1) := fun b hb => by
      have := abs_prof1_le (gSq_nonneg K) (gSq_le_two K) b
      rw [hb] at this; exact this
    have hsplit : ∀ b : ℝ, prof1 (gSq K) r = prof1 (gSq K) b + ∫ s in b..r, gSq K s := fun b => by
      unfold prof1
      rw [intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)]
    rcases le_or_gt 0 r with h0 | h0
    · rw [abs_of_nonneg h0] at hr
      have hz : ∫ s in (K + 1)..r, gSq K s = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => gSq_eq_zero ?_]
        · simp
        · rw [uIcc_of_le hr.le] at hs
          rw [abs_of_nonneg (by linarith [hs.1])]; exact hs.1
      rw [hsplit (K + 1), hz, add_zero]
      exact hc _ (abs_of_nonneg (by linarith))
    · rw [abs_of_neg h0] at hr
      have hz : ∫ s in (-(K + 1))..r, gSq K s = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => gSq_eq_zero ?_]
        · simp
        · rw [uIcc_of_ge (by linarith)] at hs
          rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2]
      rw [hsplit (-(K + 1)), hz, add_zero]
      exact hc _ (by rw [abs_neg, abs_of_nonneg (by linarith)])

theorem profile_le_sq {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ s, 0 ≤ g s) {G : ℝ}
    (hgG : ∀ s, g s ≤ G) (x : ℝ) : profile g x ≤ G / 2 * x ^ 2 := by
  have hpi := fun a b => (prof1_continuous hg).intervalIntegrable (μ := volume) a b
  have hli : ∀ a b, IntervalIntegrable (fun r : ℝ => G * r) volume a b := fun a b =>
    (continuous_const.mul continuous_id).intervalIntegrable a b
  unfold profile
  rcases le_total 0 x with hx | hx
  · calc ∫ r in (0 : ℝ)..x, prof1 g r ≤ ∫ r in (0 : ℝ)..x, G * r :=
          intervalIntegral.integral_mono_on hx (hpi 0 x) (hli 0 x) fun r hr =>
            (le_abs_self _).trans ((abs_prof1_le hg0 hgG r).trans
              (by rw [abs_of_nonneg hr.1]))
      _ = G / 2 * x ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    calc ∫ r in x..0, -prof1 g r ≤ ∫ r in x..0, -(G * r) :=
          intervalIntegral.integral_mono_on hx (hpi x 0).neg (hli x 0).neg fun r hr =>
            (neg_le_abs _).trans ((abs_prof1_le hg0 hgG r).trans
              (by rw [abs_of_nonpos hr.2]; linarith))
      _ = G / 2 * x ^ 2 := by
          rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, integral_id]
          ring

/-! ### The profile of the test function `u/(ε + u)` (for (E.26)) -/

/-- `F_ε'' = ε/(ε + |s|)²`, so that `F_ε'(s) = s/(ε + |s|)`: the book's test function
`u/(ε + u)` for `u ≥ 0` (AKM.txt 30588-30596). -/
def gEps (ε s : ℝ) : ℝ := ε / (ε + |s|) ^ 2

section GEps

variable {ε : ℝ} (hε : 0 < ε)
include hε

theorem gEps_continuous : Continuous (gEps ε) := by
  unfold gEps
  exact continuous_const.div (by fun_prop) fun s => by positivity

theorem gEps_nonneg (s : ℝ) : 0 ≤ gEps ε s := by unfold gEps; positivity

theorem gEps_le (s : ℝ) : gEps ε s ≤ 1 / ε := by
  unfold gEps
  rw [div_le_div_iff₀ (by positivity) hε]
  nlinarith [abs_nonneg s]

theorem prof1_gEps_of_nonneg {r : ℝ} (hr : 0 ≤ r) : prof1 (gEps ε) r = r / (ε + r) := by
  unfold prof1
  have hderiv : ∀ ρ ∈ uIcc (0 : ℝ) r, HasDerivAt (fun ρ => -(ε / (ε + ρ))) (gEps ε ρ) ρ := by
    intro ρ hρ
    rw [uIcc_of_le hr] at hρ
    have hne : ε + ρ ≠ 0 := by linarith [hρ.1]
    have h := ((hasDerivAt_id ρ).const_add ε).inv hne
    have h2 := (h.const_mul ε).neg
    unfold gEps
    rw [abs_of_nonneg hρ.1]
    convert h2 using 1
    · funext y; simp [div_eq_mul_inv]
    · simp only [id]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((gEps_continuous hε).intervalIntegrable 0 r)]
  field_simp
  ring

omit hε in
theorem gEps_neg (s : ℝ) : gEps ε (-s) = gEps ε s := by simp [gEps]

omit hε in
theorem prof1_gEps_neg (r : ℝ) : prof1 (gEps ε) (-r) = -prof1 (gEps ε) r := by
  unfold prof1
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := r) (gEps ε)
  simp only [neg_zero, gEps_neg] at h
  rw [intervalIntegral.integral_symm (-r) 0, ← h]

theorem prof1_gEps (r : ℝ) : prof1 (gEps ε) r = r / (ε + |r|) := by
  rcases le_total 0 r with h | h
  · rw [prof1_gEps_of_nonneg hε h, abs_of_nonneg h]
  · have := prof1_gEps_of_nonneg hε (neg_nonneg.2 h)
    rw [prof1_gEps_neg] at this
    rw [abs_of_nonpos h]
    rw [neg_div] at this
    linarith

theorem abs_prof1_gEps_le_one (r : ℝ) : |prof1 (gEps ε) r| ≤ 1 := by
  rw [prof1_gEps hε, abs_div, abs_of_pos (by positivity : 0 < ε + |r|),
    div_le_one (by positivity)]
  linarith

theorem profile_gEps_le_abs (x : ℝ) : profile (gEps ε) x ≤ |x| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (f := prof1 (gEps ε)) (C := 1) fun r _ => by
      rw [Real.norm_eq_abs]; exact abs_prof1_gEps_le_one hε r
  rw [sub_zero, one_mul, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

end GEps

/-- `F_ε(x) → x` as `ε = 1/(n+1) → 0`, for `x ≥ 0`. -/
theorem tendsto_profile_gEps {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => profile (gEps (1 / ((n : ℝ) + 1))) x) atTop (𝓝 x) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := 0) (b := x) (l := atTop) (f := fun _ => (1 : ℝ))
    (F := fun n : ℕ => prof1 (gEps (1 / ((n : ℝ) + 1)))) (fun _ => 1)
    (Eventually.of_forall fun n =>
      (prof1_continuous (gEps_continuous (hpos n))).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun r _ => by
      rw [Real.norm_eq_abs]; exact abs_prof1_gEps_le_one (hpos n) r)
    intervalIntegrable_const
    (Eventually.of_forall fun r hr => by
      rw [uIoc_of_le hx] at hr
      have hr0 : 0 < r := hr.1
      have hε : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hlim : Tendsto (fun n : ℕ => r / (1 / ((n : ℝ) + 1) + r)) atTop (𝓝 (r / (0 + r))) :=
        tendsto_const_nhds.div (hε.add tendsto_const_nhds) (by linarith)
      rw [zero_add, div_self hr0.ne'] at hlim
      refine hlim.congr fun n => ?_
      rw [prof1_gEps_of_nonneg (hpos n) hr0.le])
  simpa [profile] using h

theorem integrableOn_comp_of_lipschitz {S : Set (Vec d)} (hS : volume S < ⊤) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict S)) {F : ℝ → ℝ} {L : ℝ≥0} (hFL : LipschitzWith L F)
    (hF0 : F 0 = 0) : IntegrableOn (fun x => F (f x)) S := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS⟩
  have hf1 : Integrable f (volume.restrict S) := hf.integrable one_le_two
  refine (hf1.norm.const_mul L).mono' (hFL.continuous.comp_aestronglyMeasurable
    hf1.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  have := hFL.dist_le_mul (f x) 0
  simp only [hF0, Real.dist_eq, sub_zero] at this
  simpa [Real.norm_eq_abs] using this

/-! ### (E.25) and (E.26) on balls `B_r`, `r < R` -/

section Consequences

variable (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ} (hR : 0 < R) {T : ℝ}
    {u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T)}
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0))
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    (hu0 : MemLp (fun x => u.toFun (x, 0)) 2 (volume.restrict (ball (0 : Vec d) R)))
    {t : ℝ} (ht : t ∈ Icc 0 T) {r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hut : MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict (ball (0 : Vec d) r)))
include hΛ hR hu hH01 hu0 ht hr hrR hut

/-- **(E.25) on `B_r`** (AKM.txt 30543-30548): `∫_{B_r} u(·, t)² ≤ ∫_{B_R} u(·, 0)²`.
Filled gap (AKM.txt 30543-30548): Lemma E.4 with `ψ ≡ 1` applied from the initial time, by its
own testing, because the library's Lemma E.4 (`lemma_E_4`, `E4_one`) has no initial term (`H¹_par`
is only weakly continuous in time). FORM (forced by the library). The testing (test function
`F_K'(u) ζ²`, `ζ` a cutoff of `B_R`) is run from `t = 0` with the initial term
(`integral_ball_F_le`), with the truncated squares `F_K`, `K → ∞`. -/
theorem E25_ball :
    ∫ x in ball (0 : Vec d) r, u.toFun (x, t) ^ 2 ≤
      ∫ x in ball (0 : Vec d) R, u.toFun (x, 0) ^ 2 := by
  have hK : ∀ n : ℕ, ∫ x in ball (0 : Vec d) r, profile (gSq n) (u.toFun (x, t)) ≤
      ∫ x in ball (0 : Vec d) R, u.toFun (x, 0) ^ 2 := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hc := gSq_continuous (n : ℝ)
    have hL := profile_lipschitz hc (B := ⟨2 * ((n : ℝ) + 1), by positivity⟩)
      fun s => abs_prof1_gSq_le_bound hn s
    have hI0 := integrableOn_comp_of_lipschitz (volume_ball_zero_lt_top R) hu0 hL profile_zero
    have h := integral_ball_F_le hΛ a hR u hu hH01 (profile_contDiff hc) hL profile_zero
      ⟨⟨2 * ((n : ℝ) + 1), by positivity⟩, fun s => by
        rw [deriv_profile hc]; exact abs_prof1_gSq_le_bound hn s⟩
      ⟨2, fun s => by
        rw [deriv_deriv_profile hc, abs_of_nonneg (gSq_nonneg _ _)]; exact gSq_le_two _ _⟩
      (profile_nonneg (gSq_nonneg _)) (fun s => by
        rw [deriv_deriv_profile hc]; exact gSq_nonneg _ _) (by norm_num : (0 : ℝ) ≤ 2)
      (fun s => by rw [deriv_profile hc]; exact abs_prof1_le (gSq_nonneg _) (gSq_le_two _) s)
      hI0 ht hr hrR
    refine h.2.trans (setIntegral_mono_on hI0 hu0.integrable_sq
      (isOpen_ball_zero R).measurableSet fun x _ => ?_)
    have := profile_le_sq hc (gSq_nonneg _) (gSq_le_two _) (u.toFun (x, 0))
    linarith
  have hlim : Tendsto (fun n : ℕ => ∫ x in ball (0 : Vec d) r, profile (gSq n) (u.toFun (x, t)))
      atTop (𝓝 (∫ x in ball (0 : Vec d) r, u.toFun (x, t) ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => u.toFun (x, t) ^ 2)
      (fun n => ((profile_contDiff (gSq_continuous (n : ℝ))).continuous.comp_aestronglyMeasurable
        hut.aestronglyMeasurable)) hut.integrable_sq (fun n => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · have hc := gSq_continuous (n : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (profile_nonneg (gSq_nonneg _) _)]
      have := profile_le_sq hc (gSq_nonneg _) (gSq_le_two _) (u.toFun (x, t))
      linarith
    · obtain ⟨N, hN⟩ := exists_nat_ge |u.toFun (x, t)|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      exact (profile_gSq_eq (hN.trans (by exact_mod_cast hn))).symm
  exact le_of_tendsto' hlim hK

/-- **(E.26) on `B_r`** (AKM.txt 30586-30599), the testing step: for `u(·, t) ≥ 0` (minimum
principle), `∫_{B_r} u(·, t) ≤ ∫_{B_R} |u(·, 0)|`; the test function `u/(ε + u)` is `F_ε'(u)`, and
`ε → 0`. -/
theorem E26_ball (hpos : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) r)), 0 ≤ u.toFun (x, t)) :
    ∫ x in ball (0 : Vec d) r, u.toFun (x, t) ≤ ∫ x in ball (0 : Vec d) R, |u.toFun (x, 0)| := by
  have hpos' : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hfin : volume (ball (0 : Vec d) r) < ⊤ := volume_ball_zero_lt_top r
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_ball_zero_lt_top R⟩
  have hut1 : Integrable (fun x => u.toFun (x, t)) (volume.restrict (ball (0 : Vec d) r)) :=
    hut.integrable one_le_two
  have hu01 : Integrable (fun x => u.toFun (x, 0)) (volume.restrict (ball (0 : Vec d) R)) :=
    hu0.integrable one_le_two
  have hK : ∀ n : ℕ,
      ∫ x in ball (0 : Vec d) r, profile (gEps (1 / ((n : ℝ) + 1))) (u.toFun (x, t)) ≤
        ∫ x in ball (0 : Vec d) R, |u.toFun (x, 0)| := by
    intro n
    have hε := hpos' n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hc := gEps_continuous hε
    have hL := profile_lipschitz hc (B := 1) fun s => by
      exact_mod_cast abs_prof1_gEps_le_one hε s
    have hI0 := integrableOn_comp_of_lipschitz (volume_ball_zero_lt_top R) hu0 hL profile_zero
    have h := integral_ball_F_le hΛ a hR u hu hH01 (profile_contDiff hc) hL profile_zero
      ⟨1, fun s => by rw [deriv_profile hc]; exact_mod_cast abs_prof1_gEps_le_one hε s⟩
      ⟨⟨1 / ε, by positivity⟩, fun s => by
        rw [deriv_deriv_profile hc, abs_of_nonneg (gEps_nonneg hε _)]; exact gEps_le hε _⟩
      (profile_nonneg (gEps_nonneg hε)) (fun s => by
        rw [deriv_deriv_profile hc]; exact gEps_nonneg hε _) (by positivity : (0 : ℝ) ≤ 1 / ε)
      (fun s => by rw [deriv_profile hc]; exact abs_prof1_le (gEps_nonneg hε) (gEps_le hε) s)
      hI0 ht hr hrR
    exact h.2.trans (setIntegral_mono_on hI0 hu01.abs (isOpen_ball_zero R).measurableSet
      fun x _ => profile_gEps_le_abs hε _)
  have hlim : Tendsto (fun n : ℕ => ∫ x in ball (0 : Vec d) r,
      profile (gEps (1 / ((n : ℝ) + 1))) (u.toFun (x, t)))
      atTop (𝓝 (∫ x in ball (0 : Vec d) r, u.toFun (x, t))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |u.toFun (x, t)|)
      (fun n => ((profile_contDiff (gEps_continuous (hpos' n))).continuous.comp_aestronglyMeasurable
        hut1.aestronglyMeasurable)) hut1.abs (fun n => Eventually.of_forall fun x => ?_) ?_
    · have hc := gEps_continuous (hpos' n)
      rw [Real.norm_eq_abs, abs_of_nonneg (profile_nonneg (gEps_nonneg (hpos' n)) _)]
      exact profile_gEps_le_abs (hpos' n) _
    · filter_upwards [hpos] with x hx
      exact tendsto_profile_gEps hx
  exact le_of_tendsto' hlim hK

end Consequences

/-! ### Time translation of `H¹_par` solutions (to apply Lemma E.5 on `(t/2, t) × B_ρ`) -/

/-- `(x, s) ↦ (x, s + τ)`. -/
def shiftMap (τ : ℝ) : Vec d × ℝ → Vec d × ℝ := Prod.map id (fun s => s + τ)

theorem shiftMap_measurableEmbedding (τ : ℝ) : MeasurableEmbedding (shiftMap (d := d) τ) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Vec d))
    (MeasurableEquiv.addRight τ)).measurableEmbedding

theorem shiftMap_measurePreserving (τ : ℝ) :
    MeasurePreserving (shiftMap (d := d) τ) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (measurePreserving_add_right volume τ)

theorem shiftMap_preimage (τ : ℝ) (U : Set (Vec d)) (I : Set ℝ) :
    shiftMap τ ⁻¹' (U ×ˢ I) = U ×ˢ ((fun s => s + τ) ⁻¹' I) := rfl

theorem shiftMap_restrict (τ : ℝ) (U : Set (Vec d)) (I : Set ℝ) :
    MeasurePreserving (shiftMap τ) (volume.restrict (U ×ˢ ((fun s => s + τ) ⁻¹' I)))
      (volume.restrict (U ×ˢ I)) :=
  (shiftMap_measurePreserving (d := d) τ).restrict_preimage_emb
    (shiftMap_measurableEmbedding τ) (U ×ˢ I)

/-- The time translate `u(·, · + τ)` of `u ∈ H¹_par(I × U)`, in `H¹_par((I - τ) × U)`. -/
def shiftParH1 (τ : ℝ) {U : Set (Vec d)} {I : Set ℝ} (u : PDE.ParH1Function U I) :
    PDE.ParH1Function U ((fun s => s + τ) ⁻¹' I) where
  toFun z := u.toFun (shiftMap τ z)
  grad z := u.grad (shiftMap τ z)
  memL2 := u.memL2.comp_measurePreserving (shiftMap_restrict (d := d) τ U I)
  gradMemL2 i := (u.gradMemL2 i).comp_measurePreserving (shiftMap_restrict (d := d) τ U I)
  sliceWeakGradient :=
    ((measurePreserving_add_right volume τ).restrict_preimage_emb
      (measurableEmbedding_addRight τ) I).quasiMeasurePreserving.ae u.sliceWeakGradient
  sliceL2loc s hs K hK hKU := u.sliceL2loc (s + τ) hs K hK hKU
  weakCont ψ hψ := (u.weakCont ψ hψ).comp (continuous_id.add continuous_const).continuousOn
    fun _ hs => hs

theorem shiftParH1_toFun (τ : ℝ) {U : Set (Vec d)} {I : Set ℝ} (u : PDE.ParH1Function U I)
    (x : Vec d) (s : ℝ) : (shiftParH1 τ u).toFun (x, s) = u.toFun (x, s + τ) := rfl

/-- The time translate of a solution is a solution. -/
theorem isParabolicSolution_shift {Λ : ℝ} (a : CoefficientField d Λ) (τ : ℝ)
    {U : Set (Vec d)} {I : Set ℝ} {u : PDE.ParH1Function U I}
    (hu : IsParabolicSolution a U I u (fun _ => 0)) :
    IsParabolicSolution a U ((fun s => s + τ) ⁻¹' I) (shiftParH1 τ u) (fun _ => 0) := by
  intro φ
  set c : Vec d × ℝ := (0, -τ) with hc
  have hsc : ∀ z, shiftMap τ z + c = z := fun z => by
    simp only [shiftMap, Prod.map, id, hc, Prod.mk_add_mk, add_zero]
    exact Prod.ext rfl (by simp)
  set ψ : Vec d × ℝ → ℝ := fun z => φ.toFun (z + c) with hψ
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight c)
  have hψs : tsupport ψ ⊆ U ×ˢ interior I := by
    intro z hz
    have hz' : z + c ∈ tsupport φ.toFun := by
      have h := tsupport_comp_eq_preimage φ.toFun (Homeomorph.addRight c)
      have : z ∈ tsupport (φ.toFun ∘ Homeomorph.addRight c) := hz
      rw [h] at this
      exact this
    obtain ⟨h1, h2⟩ := φ.tsupport_subset hz'
    refine ⟨by simpa [hc] using h1, ?_⟩
    have h3 : (z + c).2 ∈ (Homeomorph.addRight τ) ⁻¹' interior I := by
      rw [Homeomorph.preimage_interior]; exact h2
    simpa [hc] using h3
  let φ' : PDE.ParTestFunction U (interior I) :=
    ⟨ψ, φ.contDiff.comp (contDiff_id.add contDiff_const), hψc, hψs⟩
  have hT : ∀ z, PDE.parTimeDeriv ψ (shiftMap τ z) = PDE.parTimeDeriv φ.toFun z := fun z => by
    simp only [PDE.parTimeDeriv, hψ]
    rw [fderiv_comp_add_right (f := φ.toFun) c, hsc]
  have hS : ∀ z, PDE.parSpaceGrad ψ (shiftMap τ z) = PDE.parSpaceGrad φ.toFun z := fun z => by
    funext i
    simp only [PDE.parSpaceGrad, hψ]
    rw [fderiv_comp_add_right (f := φ.toFun) c, hsc]
  obtain ⟨hi, he⟩ := hu φ'
  set g : Vec d × ℝ → ℝ := fun z => -(u.toFun z * PDE.parTimeDeriv ψ z) +
    dot ((a z.1).mulVec (u.grad z) + 0) (PDE.parSpaceGrad ψ z) with hg
  have hgg : (fun z => -((shiftParH1 τ u).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec ((shiftParH1 τ u).grad z) + 0) (PDE.parSpaceGrad φ.toFun z)) =
      g ∘ shiftMap τ := by
    funext z
    simp only [hg, Function.comp, hT, hS]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hgg, ← shiftMap_preimage]
    exact ((shiftMap_measurePreserving τ).integrableOn_comp_preimage
      (shiftMap_measurableEmbedding τ)).2 hi
  · rw [hgg, ← shiftMap_preimage]
    exact ((shiftMap_measurePreserving τ).setIntegral_preimage_emb
      (shiftMap_measurableEmbedding τ) g _).trans he

/-! ### The weight `ψ = ψ_{α,δ}` of (E.21) as a function of `(x, t)` -/

/-- `ψ(x, t) = (t + δ²)^{d/2} exp(α|x|²/(4(t + δ²)))`. -/
def psiW (d : ℕ) (α δ : ℝ) (z : Vec d × ℝ) : ℝ := greenWeight d α δ z.2 z.1

/-- The open set `{t > -δ²}` where `ψ` is smooth. -/
def psiDom (d : ℕ) (δ : ℝ) : Set (Vec d × ℝ) := {z | 0 < z.2 + δ ^ 2}

theorem isOpen_psiDom (δ : ℝ) : IsOpen (psiDom d δ) :=
  isOpen_lt continuous_const (continuous_snd.add continuous_const)

theorem psiW_contDiffAt (α δ : ℝ) {z : Vec d × ℝ} (hz : z ∈ psiDom d δ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (psiW d α δ) z := by
  have hs : z.2 + δ ^ 2 ≠ 0 := (show 0 < z.2 + δ ^ 2 from hz).ne'
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec d × ℝ => (w.2 + δ ^ 2) ^ ((d : ℝ) / 2)) z :=
    (Real.contDiffAt_rpow_const_of_ne hs).comp z (contDiffAt_snd.add contDiffAt_const)
  have hq : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec d × ℝ => euclideanSq w.1) := by
    unfold euclideanSq dot; fun_prop
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Vec d × ℝ => Real.exp (α * euclideanSq w.1 / (4 * (w.2 + δ ^ 2)))) z :=
    Real.contDiff_exp.contDiffAt.comp z (((contDiffAt_const.mul hq.contDiffAt).div
      (contDiffAt_const.mul (contDiffAt_snd.add contDiffAt_const)) (by simpa using hs)))
  exact h1.mul h2

theorem psiW_contDiffOn (α δ : ℝ) : ContDiffOn ℝ (⊤ : ℕ∞) (psiW d α δ) (psiDom d δ) :=
  fun _ hz => (psiW_contDiffAt α δ hz).contDiffWithinAt

theorem psiW_pos (α δ : ℝ) {z : Vec d × ℝ} (hz : z ∈ psiDom d δ) : 0 < psiW d α δ z := by
  unfold psiW greenWeight
  have : 0 < z.2 + δ ^ 2 := hz
  positivity

/-- A directional derivative as a one-variable derivative along the line `c ↦ z + c v`. -/
theorem fderiv_apply_eq_deriv_line {f : Vec d × ℝ → ℝ} {z : Vec d × ℝ}
    (hf : DifferentiableAt ℝ f z) (v : Vec d × ℝ) {L : ℝ}
    (hL : HasDerivAt (fun c : ℝ => f (z + c • v)) L 0) : fderiv ℝ f z v = L := by
  have hline : HasDerivAt (fun c : ℝ => z + c • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hf' : DifferentiableAt ℝ f (z + (0 : ℝ) • v) := by simpa using hf
  have h := hf'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have := h.unique hL
  simpa using this

theorem parSpaceGrad_psiW (α δ : ℝ) {z : Vec d × ℝ} (hz : z ∈ psiDom d δ) (i : Fin d) :
    PDE.parSpaceGrad (psiW d α δ) z i =
      psiW d α δ z * (α * z.1 i / (2 * (z.2 + δ ^ 2))) := by
  have hs : 0 < z.2 + δ ^ 2 := hz
  unfold PDE.parSpaceGrad
  refine fderiv_apply_eq_deriv_line ((psiW_contDiffAt α δ hz).differentiableAt (by simp))
    (PDE.basisVec i, 0) ?_
  have hfun : (fun c : ℝ => psiW d α δ (z + c • (PDE.basisVec i, (0 : ℝ)))) =
      fun c => (z.2 + δ ^ 2) ^ ((d : ℝ) / 2) *
        Real.exp (α * (euclideanSq z.1 + 2 * c * z.1 i + c ^ 2) / (4 * (z.2 + δ ^ 2))) := by
    funext c
    have hb : (PDE.basisVec i : Vec d) = unitVector i := rfl
    simp only [psiW, greenWeight, Prod.smul_mk, smul_zero, Prod.fst_add, Prod.snd_add, add_zero,
      hb, euclideanSq_add_smul_unitVector]
  rw [hfun]
  have h1 : HasDerivAt (fun c : ℝ => euclideanSq z.1 + 2 * c * z.1 i + c ^ 2)
      (2 * z.1 i + 2 * 0) 0 := by
    have := ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (z.1 i)).const_add
      (euclideanSq z.1)).add (hasDerivAt_pow 2 (0 : ℝ))
    convert this using 1
    simp
  have hin := (h1.const_mul α).div_const (4 * (z.2 + δ ^ 2))
  have h := (hin.exp).const_mul ((z.2 + δ ^ 2) ^ ((d : ℝ) / 2))
  convert h using 1
  rw [show α * (euclideanSq z.1 + 2 * 0 * z.1 i + 0 ^ 2) / (4 * (z.2 + δ ^ 2)) =
    α * euclideanSq z.1 / (4 * (z.2 + δ ^ 2)) by ring]
  simp only [psiW, greenWeight]
  field_simp
  ring

theorem parTimeDeriv_psiW (α δ : ℝ) {z : Vec d × ℝ} (hz : z ∈ psiDom d δ) :
    PDE.parTimeDeriv (psiW d α δ) z =
      psiW d α δ z * ((d : ℝ) / (2 * (z.2 + δ ^ 2)) -
        α * euclideanSq z.1 / (4 * (z.2 + δ ^ 2) ^ 2)) := by
  have hs : 0 < z.2 + δ ^ 2 := hz
  set s := z.2 + δ ^ 2 with hsdef
  set q := euclideanSq z.1
  unfold PDE.parTimeDeriv
  refine fderiv_apply_eq_deriv_line ((psiW_contDiffAt α δ hz).differentiableAt (by simp))
    (0, 1) ?_
  have hfun : (fun c : ℝ => psiW d α δ (z + c • ((0 : Vec d), (1 : ℝ)))) =
      fun c => (s + c) ^ ((d : ℝ) / 2) * Real.exp (α * q / (4 * (s + c))) := by
    funext c
    simp only [psiW, greenWeight, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.fst_add,
      Prod.snd_add, add_zero, q, hsdef]
    ring_nf
  rw [hfun]
  have hlin : HasDerivAt (fun c : ℝ => s + c) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add s
  have h1 : HasDerivAt (fun c : ℝ => (s + c) ^ ((d : ℝ) / 2))
      ((d : ℝ) / 2 * (s + 0) ^ ((d : ℝ) / 2 - 1) * 1) 0 :=
    (Real.hasDerivAt_rpow_const (Or.inl (by simpa using hs.ne'))).comp 0 hlin
  have h2 : HasDerivAt (fun c : ℝ => α * q / (4 * (s + c)))
      (-(α * q) * (4 * 1) / (4 * (s + 0)) ^ 2) 0 := by
    have h4 : HasDerivAt (fun c : ℝ => 4 * (s + c)) (4 * 1) 0 := hlin.const_mul 4
    have := h4.inv (by simp; exact hs.ne')
    convert this.const_mul (α * q) using 1
    · funext c; simp [div_eq_mul_inv]
    · field_simp
  have h := h1.mul h2.exp
  convert h using 1
  simp only [psiW, greenWeight, ← hsdef, add_zero]
  rw [Real.rpow_sub_one hs.ne']
  field_simp
  ring

theorem euclideanSq_smul_fun (c : ℝ) (x : Vec d) :
    euclideanSq (fun i => c * x i) = c ^ 2 * euclideanSq x := by
  unfold euclideanSq dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The `ε` of the proof of Lemma E.7: `ε = (1 - Λα)/2`, so that `Λα/(1 - ε) < 1`. -/
def epsE7 (Λ α : ℝ) : ℝ := (1 - Λ * α) / 2

/-- **The bound on `Λ/(1-ε)|∇ψ|² + ψ∂ₜψ`** (AKM.txt 30504-30508): since `α < Λ⁻¹`, there is
`C(α, d, Λ)` with `Λ/(1-ε)|∇ψ|² + ψ∂ₜψ ≤ C(t+δ²)^{d-1} 1{|x|² ≤ C(t+δ²)}`. -/
theorem psi_rhs_le {α : ℝ} (hΛ : 0 < Λ) (hα : 0 < α) (hαΛ : Λ * α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, ∀ z ∈ psiDom d δ,
      Λ / (1 - epsE7 Λ α) * euclideanSq (PDE.parSpaceGrad (psiW d α δ) z) +
          psiW d α δ z * PDE.parTimeDeriv (psiW d α δ) z ≤
        if euclideanSq z.1 ≤ C * (z.2 + δ ^ 2) then C * (z.2 + δ ^ 2) ^ ((d : ℝ) - 1) else 0 := by
  set κ : ℝ := α * (1 - Λ * α) / (1 + Λ * α) with hκ
  have hκ0 : 0 < κ := by rw [hκ]; apply div_pos (mul_pos hα (by linarith)); positivity
  set C₁ : ℝ := 2 * d / κ with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set C : ℝ := max C₁ ((d : ℝ) / 2 * Real.exp (α * C₁ / 2)) + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨C, hC0, fun δ z hz => ?_⟩
  have hs : 0 < z.2 + δ ^ 2 := hz
  set s := z.2 + δ ^ 2 with hsdef
  set q := euclideanSq z.1 with hq
  have hq0 : 0 ≤ q := by
    rw [hq]; unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set P := psiW d α δ z with hP
  have hgrad : euclideanSq (PDE.parSpaceGrad (psiW d α δ) z) = P ^ 2 * α ^ 2 * q / (4 * s ^ 2) := by
    have : PDE.parSpaceGrad (psiW d α δ) z = fun i => (P * α / (2 * s)) * z.1 i := by
      funext i; rw [parSpaceGrad_psiW α δ hz i]; ring
    rw [this, euclideanSq_smul_fun]
    field_simp
    ring
  have hval : Λ / (1 - epsE7 Λ α) * euclideanSq (PDE.parSpaceGrad (psiW d α δ) z) +
      P * PDE.parTimeDeriv (psiW d α δ) z = P ^ 2 / s * ((d : ℝ) / 2 - κ * q / (4 * s)) := by
    rw [hgrad, parTimeDeriv_psiW α δ hz, ← hP, ← hsdef, ← hq, epsE7, hκ]
    have h1 : 1 + Λ * α ≠ 0 := by positivity
    have h2 : 1 - (1 - Λ * α) / 2 ≠ 0 := by
      rw [show 1 - (1 - Λ * α) / 2 = (1 + Λ * α) / 2 by ring]; positivity
    have h3 : Λ * α ^ 2 * (1 + Λ * α)⁻¹ * 4 + Λ ^ 2 * α ^ 3 * (1 + Λ * α)⁻¹ * 4 =
        4 * Λ * α ^ 2 := by
      field_simp
    field_simp
    linear_combination (P ^ 2 * q) * h3
  rw [hval]
  by_cases hqs : q ≤ C₁ * s
  · -- inside the parabolic ball: `ψ² ≤ s^d e^{αC₁/2}`
    have hP2 : P ^ 2 ≤ s ^ (d : ℝ) * Real.exp (α * C₁ / 2) := by
      have hPe : P ^ 2 = s ^ (d : ℝ) * Real.exp (α * q / (2 * s)) := by
        rw [hP, psiW, greenWeight, ← hsdef, ← hq, mul_pow,
          ← Real.rpow_natCast (s ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hs.le, ← Real.exp_nat_mul,
          show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = d by push_cast; ring,
          show ((2 : ℕ) : ℝ) * (α * q / (4 * s)) = α * q / (2 * s) by
            push_cast; rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring]
      rw [hPe]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hcond : q ≤ C * s := hqs.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (by linarith)) hs.le)
    simp only [hcond, ↓reduceIte]
    have hsd : s ^ ((d : ℝ) - 1) = s ^ (d : ℝ) / s := Real.rpow_sub_one hs.ne' _
    rw [hsd]
    have hk : 0 ≤ κ * q / (4 * s) := by positivity
    calc P ^ 2 / s * ((d : ℝ) / 2 - κ * q / (4 * s)) ≤ P ^ 2 / s * ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ s ^ (d : ℝ) * Real.exp (α * C₁ / 2) / s * ((d : ℝ) / 2) := by
          gcongr
      _ = (d : ℝ) / 2 * Real.exp (α * C₁ / 2) * (s ^ (d : ℝ) / s) := by ring
      _ ≤ C * (s ^ (d : ℝ) / s) := by
          gcongr
          exact (le_max_right _ _).trans (by linarith)
  · -- outside: the bracket is negative
    rw [not_le] at hqs
    have hneg : (d : ℝ) / 2 - κ * q / (4 * s) ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ (by positivity)]
      have : C₁ * s * κ = 2 * d * s := by rw [hC₁]; field_simp
      nlinarith
    have hle : P ^ 2 / s * ((d : ℝ) / 2 - κ * q / (4 * s)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    split_ifs
    · exact hle.trans (by positivity)
    · exact hle

/-! ### Restriction of solutions to sub-cylinders -/

/-- A solution restricts to every sub-cylinder `V × J ⊆ U × I` (the library's
`isParabolicWeakSolution_restrict` for `IsParabolicSolution`). -/
theorem isParabolicSolution_restrict {Λ : ℝ} {a : CoefficientField d Λ} {U V : Set (Vec d)}
    {I J : Set ℝ} (hVU : V ⊆ U) (hJI : J ⊆ I) {u : PDE.ParH1Function U I}
    (hu : IsParabolicSolution a U I u (fun _ => 0)) :
    IsParabolicSolution a V J (PDE.Parabolic.NashLower.restrictParH1 hVU hJI u) (fun _ => 0) := by
  intro φ
  let φ' : PDE.ParTestFunction U (interior I) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport,
      φ.tsupport_subset.trans (prod_mono hVU (interior_mono hJI))⟩
  obtain ⟨hint, hzero⟩ := hu φ'
  have hsub : V ×ˢ J ⊆ U ×ˢ I := prod_mono hVU hJI
  refine ⟨hint.mono_set hsub, ?_⟩
  have hKm : MeasurableSet (tsupport φ.toFun) := (isClosed_tsupport _).measurableSet
  have hKS : tsupport φ.toFun ⊆ V ×ˢ J :=
    φ.tsupport_subset.trans (prod_mono subset_rfl interior_subset)
  refine (PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off' (μ := volume) hsub hKm hKS
    fun z hz => ?_).trans hzero
  have h0 : fderiv ℝ φ.toFun z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
  simp [PDE.parTimeDeriv, PDE.parSpaceGrad, h0, dot]

/-! ### (E.23): Lemma E.4 with `ψ = ψ_{α,δ}` -/

theorem gradient_slice_eq_of_differentiableAt {ψ : Vec d × ℝ → ℝ} {x : Vec d} {t : ℝ}
    (hψ : DifferentiableAt ℝ ψ (x, t)) :
    gradient (fun y => ψ (y, t)) x = PDE.parSpaceGrad ψ (x, t) := by
  funext i
  have h : HasFDerivAt (fun y => ψ (y, t))
      ((fderiv ℝ ψ (x, t)).comp (ContinuousLinearMap.inl ℝ (Vec d) ℝ)) x :=
    hψ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  simp only [gradient, coordinateDerivative, h.fderiv, PDE.parSpaceGrad,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rfl

/-- The spatial cutoff `χ = 1` on `B_{2R}`, supported in `B_{3R}`. -/
def chiR (R : ℝ) : Vec d → ℝ := PDE.canonicalBallCutoff (0 : Vec d) (2 * R) (3 * R)

/-- `ψ χ`: the weight cut off far from `B_R`, so that its slices have compact support. -/
def psiC (d : ℕ) (R α δ : ℝ) (z : Vec d × ℝ) : ℝ := psiW d α δ z * chiR R z.1

section PsiC

variable {R : ℝ} (hR : 0 < R) (α δ : ℝ)
include hR

theorem chiR_contDiff : ContDiff ℝ (⊤ : ℕ∞) (chiR (d := d) R) :=
  PDE.canonicalBallCutoff_smooth 0 (by linarith) (by linarith)

theorem chiR_hasCompactSupport : HasCompactSupport (chiR (d := d) R) :=
  PDE.canonicalBallCutoff_hasCompactSupport (by linarith) (by linarith)

theorem psiC_contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) (psiC d R α δ) (psiDom d δ) :=
  (psiW_contDiffOn α δ).mul ((chiR_contDiff hR).comp contDiff_fst).contDiffOn

theorem psiC_slice_contDiff {t : ℝ} (ht : 0 < t + δ ^ 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => psiC d R α δ (x, t)) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Vec d => psiW d α δ (y, t)) x :=
    (psiW_contDiffAt α δ (show (x, t) ∈ psiDom d δ from ht)).comp x
      (contDiffAt_id.prodMk contDiffAt_const)
  exact h1.mul (chiR_contDiff hR).contDiffAt

theorem psiC_slice_hasCompactSupport (t : ℝ) :
    HasCompactSupport (fun x : Vec d => psiC d R α δ (x, t)) :=
  (chiR_hasCompactSupport hR).mul_left

/-- Near `B̄_R × (-δ², ∞)` the cut-off weight is the weight. -/
theorem psiC_eventuallyEq {z : Vec d × ℝ} (hz : euclideanSq z.1 < (2 * R) ^ 2) :
    psiC d R α δ =ᶠ[𝓝 z] psiW d α δ := by
  have ho : IsOpen {w : Vec d × ℝ | euclideanSq w.1 < (2 * R) ^ 2} :=
    isOpen_lt (continuous_euclideanSq.comp continuous_fst) continuous_const
  filter_upwards [ho.mem_nhds hz] with w hw
  have h1 : chiR (d := d) R w.1 = 1 := by
    exact PDE.canonicalBallCutoff_eq_one_on_inner (by linarith) (by linarith)
      (E5.ball_subset_euclideanBall (by positivity)
        ((mem_ball_zero_iff (by positivity) w.1).2 hw))
  simp [psiC, h1]

end PsiC

theorem isCompact_closedEuclidean_prod {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    IsCompact ({x : Vec d | euclideanSq x ≤ r ^ 2} ×ˢ Icc s t) := by
  refine IsCompact.prod ?_ isCompact_Icc
  refine (isCompact_closedBall (0 : Vec d) r).of_isClosed_subset
    (isClosed_le continuous_euclideanSq continuous_const) fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr.le]
  intro i
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hr.le, sq_abs]
  exact (E5.sq_apply_le_euclideanSq x i).trans hx

theorem H01_slice_psiC {R : ℝ} (hR : 0 < R) (α δ : ℝ) {I : Set ℝ}
    {u : PDE.ParH1Function (ball (0 : Vec d) R) I} {t : ℝ} (ht : 0 < t + δ ^ 2)
    (hH : H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) :
    H01 (ball (0 : Vec d) R) (fun x => u.toFun (x, t) * psiC d R α δ (x, t))
      (fun x => psiC d R α δ (x, t) • u.grad (x, t) +
        u.toFun (x, t) • PDE.parSpaceGrad (psiC d R α δ) (x, t)) := by
  have h := QSH.H01.smooth_mul hH (psiC_slice_contDiff hR α δ ht)
    (psiC_slice_hasCompactSupport hR α δ t)
  have hg : ∀ x, gradient (fun y => psiC d R α δ (y, t)) x =
      PDE.parSpaceGrad (psiC d R α δ) (x, t) := fun x =>
    gradient_slice_eq_of_differentiableAt
      (((psiW_contDiffAt α δ (show (x, t) ∈ psiDom d δ from ht)).mul
        ((chiR_contDiff hR).comp contDiff_fst).contDiffAt).differentiableAt (by simp))
  convert h using 1
  · funext x; simp only [PDE.parSlice]; ring
  · funext x; rw [hg x]; rfl

/-- The explicit form of `Λ/(1-ε)|∇ψ|² + ψ∂ₜψ` (the "direct computation", AKM.txt 30494-30501). -/
theorem psi_rhs_eq {α : ℝ} (hΛ : 0 < Λ) (hα : 0 < α) (δ : ℝ) {z : Vec d × ℝ}
    (hz : z ∈ psiDom d δ) :
    Λ / (1 - epsE7 Λ α) * euclideanSq (PDE.parSpaceGrad (psiW d α δ) z) +
        psiW d α δ z * PDE.parTimeDeriv (psiW d α δ) z =
      psiW d α δ z ^ 2 / (z.2 + δ ^ 2) * ((d : ℝ) / 2 -
        α * (1 - Λ * α) / (1 + Λ * α) * euclideanSq z.1 / (4 * (z.2 + δ ^ 2))) := by
  have hs : 0 < z.2 + δ ^ 2 := hz
  have hgrad : euclideanSq (PDE.parSpaceGrad (psiW d α δ) z) =
      psiW d α δ z ^ 2 * α ^ 2 * euclideanSq z.1 / (4 * (z.2 + δ ^ 2) ^ 2) := by
    have : PDE.parSpaceGrad (psiW d α δ) z =
        fun i => (psiW d α δ z * α / (2 * (z.2 + δ ^ 2))) * z.1 i := by
      funext i; rw [parSpaceGrad_psiW α δ hz i]; ring
    rw [this, euclideanSq_smul_fun]
    field_simp
    ring
  rw [hgrad, parTimeDeriv_psiW α δ hz, epsE7]
  have h1 : 1 + Λ * α ≠ 0 := by positivity
  rw [show 1 - (1 - Λ * α) / 2 = (1 + Λ * α) / 2 by ring]
  field_simp
  ring

/-- The right-hand side weight of (E.23): `C(t+δ²)^{d-1} 1{|x|² ≤ C(t+δ²)}`. -/
def wE23 (d : ℕ) (C δ : ℝ) (z : Vec d × ℝ) : ℝ :=
  if euclideanSq z.1 ≤ C * (z.2 + δ ^ 2) then C * (z.2 + δ ^ 2) ^ ((d : ℝ) - 1) else 0

theorem wE23_nonneg {C : ℝ} (hC : 0 ≤ C) (δ : ℝ) {z : Vec d × ℝ} (hz : z ∈ psiDom d δ) :
    0 ≤ wE23 d C δ z := by
  have : 0 < z.2 + δ ^ 2 := hz
  unfold wE23; split_ifs <;> positivity

/-- **(E.23)** (AKM.txt 30510-30518), integrated between almost every two times: Lemma E.4 with
`ψ = ψ_{α,δ}` and the bound `psi_rhs_le`. -/
theorem E23 {α : ℝ} (hΛ : 0 < Λ) (hα : 0 < α) (hαΛ : Λ * α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ R t₁ t₂ : ℝ), 0 < R → 0 ≤ t₁ → ∀ (a : CoefficientField d Λ)
      (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo t₁ t₂)),
      IsParabolicSolution a (ball (0 : Vec d) R) (Ioo t₁ t₂) u (fun _ => 0) →
      (∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)),
        H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) →
      ∃ T : Set ℝ, T ⊆ Ioo t₁ t₂ ∧ volume (Ioo t₁ t₂ \ T) = 0 ∧
        ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
          (1 / 2) * (∫ x in ball (0 : Vec d) R, (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2) -
            (1 / 2) * (∫ x in ball (0 : Vec d) R, (u.toFun (x, s) * psiW d α δ (x, s)) ^ 2) +
            epsE7 Λ α * (∫ z in ball (0 : Vec d) R ×ˢ Ioc s t,
              euclideanSq (u.grad z) * psiW d α δ z ^ 2) ≤
          ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, u.toFun z ^ 2 * wE23 d C δ z := by
  obtain ⟨C, hC, hb⟩ := psi_rhs_le (d := d) hΛ hα hαΛ
  refine ⟨C, hC, fun δ R t₁ t₂ hR ht₁ a u hu hH => ?_⟩
  have hε0 : 0 < epsE7 Λ α := by unfold epsE7; linarith
  have hε1 : epsE7 Λ α < 1 / 2 := by unfold epsE7; nlinarith
  have hdom : ∀ z : Vec d × ℝ, t₁ < z.2 → z ∈ psiDom d δ := fun z hz => by
    show 0 < z.2 + δ ^ 2; nlinarith [sq_nonneg δ]
  have hsub : {x : Vec d | euclideanNorm x ≤ R} ×ˢ Ioo t₁ t₂ ⊆ psiDom d δ :=
    fun z hz => hdom z hz.2.1
  have hH' : ∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)),
      H01 (ball 0 R) (fun x => u.toFun (x, t) * psiC d R α δ (x, t))
        (fun x => psiC d R α δ (x, t) • u.grad (x, t) +
          u.toFun (x, t) • PDE.parSpaceGrad (psiC d R α δ) (x, t)) := by
    filter_upwards [hH, ae_restrict_mem measurableSet_Ioo] with t h ht
    exact H01_slice_psiC hR α δ (hdom (0, t) ht.1) h
  obtain ⟨T, hT, hTn, hE⟩ := lemma_E_4_closedBall d Λ a R t₁ t₂ u (psiC d R α δ) (psiDom d δ) hu
    (isOpen_psiDom δ) hsub (psiC_contDiffOn hR α δ) hH' (epsE7 Λ α) hε0 hε1.le
  refine ⟨T, hT, hTn, fun s hs t ht hst => ?_⟩
  have h := hE s hs t ht hst
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball_zero R).measurableSet
  have hSm : MeasurableSet (ball (0 : Vec d) R ×ˢ Ioc s t) := hBm.prod measurableSet_Ioc
  -- on the ball, the cut-off weight is the weight
  have hpt : ∀ z : Vec d × ℝ, z.1 ∈ ball (0 : Vec d) R →
      psiC d R α δ z = psiW d α δ z ∧
      PDE.parSpaceGrad (psiC d R α δ) z = PDE.parSpaceGrad (psiW d α δ) z ∧
      PDE.parTimeDeriv (psiC d R α δ) z = PDE.parTimeDeriv (psiW d α δ) z := by
    intro z hz
    have hz' : euclideanSq z.1 < (2 * R) ^ 2 := by
      have := (mem_ball_zero_iff hR z.1).1 hz; nlinarith
    have hev := psiC_eventuallyEq hR α δ hz'
    refine ⟨hev.eq_of_nhds, ?_, ?_⟩
    · funext i; simp only [PDE.parSpaceGrad, hev.fderiv_eq]
    · simp only [PDE.parTimeDeriv, hev.fderiv_eq]
  have hsl : ∀ τ, ∫ x in ball (0 : Vec d) R, (u.toFun (x, τ) * psiC d R α δ (x, τ)) ^ 2 =
      ∫ x in ball (0 : Vec d) R, (u.toFun (x, τ) * psiW d α δ (x, τ)) ^ 2 := fun τ =>
    setIntegral_congr_fun hBm fun x hx => by rw [(hpt (x, τ) hx).1]
  have hgr : ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, euclideanSq (u.grad z) * psiC d R α δ z ^ 2 =
      ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, euclideanSq (u.grad z) * psiW d α δ z ^ 2 :=
    setIntegral_congr_fun hSm fun z hz => by rw [(hpt z hz.1).1]
  have hrhs : ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, u.toFun z ^ 2 *
      (Λ / (1 - epsE7 Λ α) * euclideanSq (PDE.parSpaceGrad (psiC d R α δ) z) +
        psiC d R α δ z * PDE.parTimeDeriv (psiC d R α δ) z) =
      ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, u.toFun z ^ 2 *
      (Λ / (1 - epsE7 Λ α) * euclideanSq (PDE.parSpaceGrad (psiW d α δ) z) +
        psiW d α δ z * PDE.parTimeDeriv (psiW d α δ) z) :=
    setIntegral_congr_fun hSm fun z hz => by
      rw [(hpt z hz.1).1, (hpt z hz.1).2.1, (hpt z hz.1).2.2]
  rw [hsl, hsl, hgr, hrhs] at h
  -- boundedness on the compact `B̄_R × [s, t] ⊆ {τ > -δ²}`
  set K : Set (Vec d × ℝ) := {x : Vec d | euclideanSq x ≤ R ^ 2} ×ˢ Icc s t with hKdef
  have hK : IsCompact K := isCompact_closedEuclidean_prod hR s t
  have hKdom : K ⊆ psiDom d δ := fun z hz => hdom z ((hT hs).1.trans_le hz.2.1)
  have hSK : ball (0 : Vec d) R ×ˢ Ioc s t ⊆ K := fun z hz =>
    ⟨((mem_ball_zero_iff hR z.1).1 hz.1).le, hz.2.1.le, hz.2.2⟩
  have hSdom : ball (0 : Vec d) R ×ˢ Ioc s t ⊆ psiDom d δ := hSK.trans hKdom
  have hpsiC : ContinuousOn (psiW d α δ) (psiDom d δ) := (psiW_contDiffOn α δ).continuousOn
  have hsC : ContinuousOn (fun z : Vec d × ℝ => z.2 + δ ^ 2) (psiDom d δ) :=
    (continuous_snd.add continuous_const).continuousOn
  have hsne : ∀ z ∈ psiDom d δ, z.2 + δ ^ 2 ≠ 0 := fun z hz => (show 0 < z.2 + δ ^ 2 from hz).ne'
  set g : Vec d × ℝ → ℝ := fun z => psiW d α δ z ^ 2 / (z.2 + δ ^ 2) * ((d : ℝ) / 2 -
      α * (1 - Λ * α) / (1 + Λ * α) * euclideanSq z.1 / (4 * (z.2 + δ ^ 2))) with hgdef
  have hgC : ContinuousOn g (psiDom d δ) := by
    refine ((hpsiC.pow 2).div hsC hsne).mul (continuousOn_const.sub ?_)
    refine ContinuousOn.div (continuousOn_const.mul
      (continuous_euclideanSq.comp continuous_fst).continuousOn) (continuousOn_const.mul hsC)
      fun z hz => mul_ne_zero (by norm_num) (hsne z hz)
  set p : Vec d × ℝ → ℝ := fun z => (z.2 + δ ^ 2) ^ ((d : ℝ) - 1) with hpdef
  have hpC : ContinuousOn p (psiDom d δ) := hsC.rpow_const fun z hz => Or.inl (hsne z hz)
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn (hgC.mono hKdom)
  obtain ⟨Mp, hMp⟩ := hK.exists_bound_of_continuousOn (hpC.mono hKdom)
  have hu2 : Integrable (fun z => u.toFun z ^ 2)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc s t)) :=
    (u.memL2.mono_measure (Measure.restrict_mono (prod_mono subset_rfl
      (show Ioc s t ⊆ Ioo t₁ t₂ from fun τ hτ =>
        ⟨(hT hs).1.trans hτ.1, hτ.2.trans_lt (hT ht).2⟩)) le_rfl)).integrable_sq
  have hI1 : IntegrableOn (fun z => u.toFun z ^ 2 *
      (Λ / (1 - epsE7 Λ α) * euclideanSq (PDE.parSpaceGrad (psiW d α δ) z) +
        psiW d α δ z * PDE.parTimeDeriv (psiW d α δ) z)) (ball (0 : Vec d) R ×ˢ Ioc s t) := by
    have h0 : IntegrableOn (fun z => g z * u.toFun z ^ 2) (ball (0 : Vec d) R ×ˢ Ioc s t) :=
      hu2.bdd_mul ((hgC.mono hSdom).aestronglyMeasurable hSm) (c := Mg)
        ((ae_restrict_mem hSm).mono fun z hz => hMg z (hSK hz))
    refine h0.congr_fun (fun z hz => ?_) hSm
    simp only [hgdef]
    rw [psi_rhs_eq hΛ hα δ (hSdom hz), mul_comm]
  have hI2 : IntegrableOn (fun z => u.toFun z ^ 2 * wE23 d C δ z)
      (ball (0 : Vec d) R ×ˢ Ioc s t) := by
    have hwm : AEStronglyMeasurable (wE23 d C δ)
        (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc s t)) := by
      refine Measurable.aestronglyMeasurable ?_
      unfold wE23
      refine Measurable.ite
        (measurableSet_le (continuous_euclideanSq.comp continuous_fst).measurable
          (measurable_const.mul (measurable_snd.add_const _))) ?_ measurable_const
      exact measurable_const.mul ((measurable_snd.add_const _).pow_const _)
    have h0 : IntegrableOn (fun z => wE23 d C δ z * u.toFun z ^ 2)
        (ball (0 : Vec d) R ×ˢ Ioc s t) :=
      hu2.bdd_mul hwm (c := C * Mp) ((ae_restrict_mem hSm).mono fun z hz => by
        have hp := hMp z (hSK hz)
        have hp0 : 0 ≤ p z := by
          have : 0 < z.2 + δ ^ 2 := hSdom hz
          simp only [hpdef]; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (wE23_nonneg hC.le δ (hSdom hz))]
        unfold wE23
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg hp0] at hp
          exact mul_le_mul_of_nonneg_left hp hC.le
        · exact mul_nonneg hC.le ((norm_nonneg _).trans hp))
    exact h0.congr_fun (fun z _ => mul_comm _ _) hSm
  refine h.trans (setIntegral_mono_on hI1 hI2 hSm fun z hz => ?_)
  exact mul_le_mul_of_nonneg_left (hb δ z (hSdom hz)) (sq_nonneg _)

/-! ### Strong `L²` continuity at `t = 0` -/

/-- Norm bound plus weak convergence against the limit give strong convergence in `L²(B)`:
`∫_B (f_s - f₀)² ≤ 2∫_B f₀² - 2∫_B f_s f₀ → 0`. -/
theorem tendsto_sq_sub_of_norm_le {B : Set (Vec d)} {ι : Type*} {l : Filter ι}
    {f : ι → Vec d → ℝ} {f₀ : Vec d → ℝ} (hf₀ : MemLp f₀ 2 (volume.restrict B))
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict B))
    (hnorm : ∀ i, ∫ x in B, f i x ^ 2 ≤ ∫ x in B, f₀ x ^ 2)
    (hweak : Tendsto (fun i => ∫ x in B, f i x * f₀ x) l (𝓝 (∫ x in B, f₀ x * f₀ x))) :
    Tendsto (fun i => ∫ x in B, (f i x - f₀ x) ^ 2) l (𝓝 0) := by
  have hexp : ∀ i, ∫ x in B, (f i x - f₀ x) ^ 2 =
      (∫ x in B, f i x ^ 2) - 2 * (∫ x in B, f i x * f₀ x) + ∫ x in B, f₀ x ^ 2 := by
    intro i
    have h1 := (hf i).integrable_sq
    have h2 : Integrable (fun x => 2 * (f i x * f₀ x)) (volume.restrict B) :=
      ((hf i).integrable_mul hf₀).const_mul 2
    have h3 := hf₀.integrable_sq
    have hpt : ∫ x in B, (f i x - f₀ x) ^ 2 =
        ∫ x in B, (f i x ^ 2 - 2 * (f i x * f₀ x) + f₀ x ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    have e1 : ∫ x in B, (f i x ^ 2 - 2 * (f i x * f₀ x) + f₀ x ^ 2) =
        (∫ x in B, (f i x ^ 2 - 2 * (f i x * f₀ x))) + ∫ x in B, f₀ x ^ 2 :=
      integral_add (h1.sub h2) h3
    have e2 : ∫ x in B, (f i x ^ 2 - 2 * (f i x * f₀ x)) =
        (∫ x in B, f i x ^ 2) - ∫ x in B, 2 * (f i x * f₀ x) := integral_sub h1 h2
    rw [hpt, e1, e2, integral_const_mul]
  have hff : (∫ x in B, f₀ x * f₀ x) = ∫ x in B, f₀ x ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hup : Tendsto (fun i => 2 * (∫ x in B, f₀ x ^ 2) - 2 * ∫ x in B, f i x * f₀ x) l (𝓝 0) := by
    have := (tendsto_const_nhds (x := 2 * ∫ x in B, f₀ x ^ 2)).sub (hweak.const_mul 2)
    rw [hff, sub_self] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun i => integral_nonneg fun x => sq_nonneg _) fun i => ?_
  rw [hexp i]
  linarith [hnorm i]

theorem two_mul_abs_mul_le {η : ℝ} (hη : 0 < η) (a b : ℝ) :
    2 * (|a| * |b|) ≤ η⁻¹ * a ^ 2 + η * b ^ 2 := by
  have key : η⁻¹ * (|a| - η * |b|) ^ 2 = η⁻¹ * a ^ 2 + η * b ^ 2 - 2 * (|a| * |b|) := by
    rw [← sq_abs a, ← sq_abs b]
    field_simp
    ring
  have : 0 ≤ η⁻¹ * (|a| - η * |b|) ^ 2 := by positivity
  linarith

/-- Weighted version: if moreover `|w_n| ≤ M` on `B` and `w_n → w₀` pointwise on `B`, then
`∫_B (f_n w_n)² → ∫_B (f₀ w₀)²`. -/
theorem tendsto_weighted_sq {B : Set (Vec d)} (hB : MeasurableSet B)
    {f : ℕ → Vec d → ℝ} {f₀ : Vec d → ℝ} (hf₀ : MemLp f₀ 2 (volume.restrict B))
    (hf : ∀ n, MemLp (f n) 2 (volume.restrict B))
    (hnorm : ∀ n, ∫ x in B, f n x ^ 2 ≤ ∫ x in B, f₀ x ^ 2)
    (hstrong : Tendsto (fun n => ∫ x in B, (f n x - f₀ x) ^ 2) atTop (𝓝 0))
    {w : ℕ → Vec d → ℝ} {w₀ : Vec d → ℝ}
    (hwm : ∀ n, AEStronglyMeasurable (w n) (volume.restrict B))
    {M : ℝ} (hM : ∀ n, ∀ x ∈ B, |w n x| ≤ M)
    (hw : ∀ x ∈ B, Tendsto (fun n => w n x) atTop (𝓝 (w₀ x))) :
    Tendsto (fun n => ∫ x in B, (f n x * w n x) ^ 2) atTop (𝓝 (∫ x in B, (f₀ x * w₀ x) ^ 2)) := by
  -- second part: `∫ f₀² w_n² → ∫ f₀² w₀²` by dominated convergence
  have h2 : Tendsto (fun n => ∫ x in B, (f₀ x * w n x) ^ 2) atTop
      (𝓝 (∫ x in B, (f₀ x * w₀ x) ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M ^ 2 * f₀ x ^ 2)
      (fun n => ((hf₀.aestronglyMeasurable.mul (hwm n)).pow 2))
      (hf₀.integrable_sq.const_mul _) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem hB] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_comm]
      have := hM n x hx
      have h' : w n x ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
    · filter_upwards [ae_restrict_mem hB] with x hx
      exact ((hw x hx).const_mul (f₀ x)).pow 2
  -- first part: `|∫ (f_n w_n)² - ∫ (f₀ w_n)²| ≤ M² (η⁻¹ ∫(f_n - f₀)² + 4η ∫ f₀²)`
  set A : ℝ := ∫ x in B, f₀ x ^ 2
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hI : ∀ n, Integrable (fun x => (f n x * w n x) ^ 2) (volume.restrict B) := fun n =>
    ((hf n).integrable_sq.const_mul (M ^ 2)).mono' (((hf n).aestronglyMeasurable.mul (hwm n)).pow 2)
      ((ae_restrict_mem hB).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_comm]
        have h' : w n x ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM n x hx) 2
        exact mul_le_mul_of_nonneg_right h' (sq_nonneg _))
  have hI0 : ∀ n, Integrable (fun x => (f₀ x * w n x) ^ 2) (volume.restrict B) := fun n =>
    (hf₀.integrable_sq.const_mul (M ^ 2)).mono' ((hf₀.aestronglyMeasurable.mul (hwm n)).pow 2)
      ((ae_restrict_mem hB).mono fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow, mul_comm]
        have h' : w n x ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM n x hx) 2
        exact mul_le_mul_of_nonneg_right h' (sq_nonneg _))
  have hD : ∀ η : ℝ, 0 < η → ∀ n, |(∫ x in B, (f n x * w n x) ^ 2) - ∫ x in B, (f₀ x * w n x) ^ 2| ≤
      M ^ 2 * (η⁻¹ * ∫ x in B, (f n x - f₀ x) ^ 2) + M ^ 2 * (4 * η * A) := by
    intro η hη n
    have hd2 := ((hf n).sub hf₀).integrable_sq
    have hsq := (hf n).integrable_sq
    rw [← integral_sub (hI n) (hI0 n)]
    refine (abs_integral_le_integral_abs).trans ?_
    have hbound : ∀ x ∈ B, |(f n x * w n x) ^ 2 - (f₀ x * w n x) ^ 2| ≤
        M ^ 2 * (η⁻¹ * (f n x - f₀ x) ^ 2) + M ^ 2 * (2 * η * (f n x ^ 2 + f₀ x ^ 2)) := by
      intro x hx
      have hw2 : w n x ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM n x hx) 2
      have hab : |f n x ^ 2 - f₀ x ^ 2| ≤ η⁻¹ * (f n x - f₀ x) ^ 2 +
          2 * η * (f n x ^ 2 + f₀ x ^ 2) := by
        rw [show f n x ^ 2 - f₀ x ^ 2 = (f n x - f₀ x) * (f n x + f₀ x) by ring, abs_mul]
        have h1 : 2 * (|f n x - f₀ x| * |f n x + f₀ x|) ≤
            η⁻¹ * (f n x - f₀ x) ^ 2 + η * (f n x + f₀ x) ^ 2 :=
          two_mul_abs_mul_le hη _ _
        nlinarith [sq_nonneg (f n x - f₀ x), sq_nonneg (f n x + f₀ x),
          abs_nonneg (f n x - f₀ x), abs_nonneg (f n x + f₀ x), inv_pos.2 hη]
      rw [show (f n x * w n x) ^ 2 - (f₀ x * w n x) ^ 2 = (f n x ^ 2 - f₀ x ^ 2) * w n x ^ 2 by
        ring, abs_mul, abs_of_nonneg (sq_nonneg (w n x))]
      calc |f n x ^ 2 - f₀ x ^ 2| * w n x ^ 2 ≤ |f n x ^ 2 - f₀ x ^ 2| * M ^ 2 :=
            mul_le_mul_of_nonneg_left hw2 (abs_nonneg _)
        _ ≤ (η⁻¹ * (f n x - f₀ x) ^ 2 + 2 * η * (f n x ^ 2 + f₀ x ^ 2)) * M ^ 2 :=
            mul_le_mul_of_nonneg_right hab (sq_nonneg _)
        _ = _ := by ring
    have hRint : Integrable (fun x => M ^ 2 * (η⁻¹ * (f n x - f₀ x) ^ 2) +
        M ^ 2 * (2 * η * (f n x ^ 2 + f₀ x ^ 2))) (volume.restrict B) :=
      ((hd2.const_mul _).const_mul _).add (((hsq.add hf₀.integrable_sq).const_mul _).const_mul _)
    refine (setIntegral_mono_on ((hI n).sub (hI0 n)).abs hRint hB hbound).trans ?_
    have hT1 : Integrable (fun x => M ^ 2 * (η⁻¹ * (f n x - f₀ x) ^ 2)) (volume.restrict B) :=
      (hd2.const_mul _).const_mul _
    have hT2 : Integrable (fun x => M ^ 2 * (2 * η * (f n x ^ 2 + f₀ x ^ 2)))
        (volume.restrict B) := ((hsq.add hf₀.integrable_sq).const_mul _).const_mul _
    have e1 : ∫ x in B, (M ^ 2 * (η⁻¹ * (f n x - f₀ x) ^ 2) +
        M ^ 2 * (2 * η * (f n x ^ 2 + f₀ x ^ 2))) =
        (∫ x in B, M ^ 2 * (η⁻¹ * (f n x - f₀ x) ^ 2)) +
          ∫ x in B, M ^ 2 * (2 * η * (f n x ^ 2 + f₀ x ^ 2)) := integral_add hT1 hT2
    have e2 : ∫ x in B, (f n x ^ 2 + f₀ x ^ 2) = (∫ x in B, f n x ^ 2) + ∫ x in B, f₀ x ^ 2 :=
      integral_add hsq hf₀.integrable_sq
    rw [e1, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, e2]
    have := mul_le_mul_of_nonneg_left (hnorm n) (by positivity : (0 : ℝ) ≤ M ^ 2 * (2 * η))
    nlinarith
  have h1 : Tendsto (fun n => (∫ x in B, (f n x * w n x) ^ 2) - ∫ x in B, (f₀ x * w n x) ^ 2)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η : ℝ := ε / (4 * (4 * (M ^ 2 + 1) * (A + 1))) with hηdef
    have hη : 0 < η := by positivity
    have hev := (Metric.tendsto_atTop.1 hstrong) (ε / (2 * (M ^ 2 * η⁻¹ + 1)))
      (by positivity)
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn => ?_⟩
    have hb := hD η hη n
    have hN' := hN n hn
    rw [Real.dist_eq, sub_zero] at hN' ⊢
    have hsq0 : 0 ≤ ∫ x in B, (f n x - f₀ x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    rw [abs_of_nonneg hsq0] at hN'
    have e1 : M ^ 2 * (η⁻¹ * ∫ x in B, (f n x - f₀ x) ^ 2) < ε / 2 := by
      have : M ^ 2 * η⁻¹ * ∫ x in B, (f n x - f₀ x) ^ 2 ≤
          (M ^ 2 * η⁻¹ + 1) * (ε / (2 * (M ^ 2 * η⁻¹ + 1))) := by
        have hp : 0 ≤ M ^ 2 * η⁻¹ := by positivity
        nlinarith
      have h2' : (M ^ 2 * η⁻¹ + 1) * (ε / (2 * (M ^ 2 * η⁻¹ + 1))) = ε / 2 := by
        field_simp
      nlinarith
    have e2 : M ^ 2 * (4 * η * A) < ε / 2 := by
      rw [hηdef]
      have hden : 0 < 4 * (4 * (M ^ 2 + 1) * (A + 1)) := by positivity
      rw [show M ^ 2 * (4 * (ε / (4 * (4 * (M ^ 2 + 1) * (A + 1)))) * A) =
        ε * (M ^ 2 * A) / (4 * (M ^ 2 + 1) * (A + 1)) by field_simp]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [sq_nonneg M]
    linarith
  have := h1.add h2
  simp only [zero_add, sub_add_cancel] at this
  exact this

/-! ### The initial weighted term (AKM.txt 30551-30556) -/

theorem psiW_zero_sq_le {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) {x : Vec d}
    (hx : x ∈ ball (0 : Vec d) δ) :
    psiW d α δ (x, 0) ^ 2 ≤ δ ^ (2 * d) * Real.exp (α / 2) := by
  have hq := (mem_ball_zero_iff hδ x).1 hx
  have hq0 : 0 ≤ euclideanSq x := by
    unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  unfold psiW greenWeight
  simp only [zero_add]
  rw [mul_pow, ← Real.rpow_natCast ((δ ^ 2) ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity),
    ← Real.exp_nat_mul]
  have h1 : (δ ^ 2) ^ ((d : ℝ) / 2 * ((2 : ℕ) : ℝ)) = δ ^ (2 * d) := by
    rw [show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      ← pow_mul]
  rw [h1]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [show ((2 : ℕ) : ℝ) * (α * euclideanSq x / (4 * δ ^ 2)) =
    α * (euclideanSq x / δ ^ 2) / 2 by push_cast; field_simp; ring]
  have : euclideanSq x / δ ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hq.le
  have := mul_le_mul_of_nonneg_left this hα.le
  linarith

/-- `∫_{B_R} (u(0)ψ(0))² ≤ C M² δ^d` for `0 ≤ u(0) ≤ M|B_δ|⁻¹` supported in `B_δ`. -/
theorem init_weighted_le {α δ R M : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hδR : δ ≤ R)
    {f : Vec d → ℝ} (hsupp : ∀ᵐ x : Vec d, x ∉ ball (0 : Vec d) δ → f x = 0)
    (hbd : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)),
      0 ≤ f x ∧ f x ≤ M * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹) :
    ∫ x in ball (0 : Vec d) R, (f x * psiW d α δ (x, 0)) ^ 2 ≤
      Real.exp (α / 2) / (volume (ball (0 : Vec d) 1)).toReal * M ^ 2 * δ ^ d := by
  set V : ℝ := (volume (ball (0 : Vec d) δ)).toReal with hV
  have hV1 := E5.volume_ball_one_pos (d := d)
  have hVeq : V = δ ^ d * (volume (ball (0 : Vec d) 1)).toReal := by
    rw [hV, E5.volume_ball_zero_eq δ hδ, ENNReal.toReal_ofReal (by positivity)]
  have hV0 : 0 < V := by rw [hVeq]; positivity
  set c : ℝ := (M * V⁻¹) ^ 2 * (δ ^ (2 * d) * Real.exp (α / 2)) with hc
  have hδm := (isOpen_ball_zero (d := d) δ).measurableSet
  have hsub : ball (0 : Vec d) δ ⊆ ball (0 : Vec d) R := fun x hx => by
    simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith
  have hfin : volume (ball (0 : Vec d) R) < ⊤ := volume_ball_zero_lt_top R
  have hgI : Integrable ((ball (0 : Vec d) δ).indicator (fun _ => c))
      (volume.restrict (ball (0 : Vec d) R)) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    exact (integrable_const c).indicator hδm
  have hpt : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)),
      (f x * psiW d α δ (x, 0)) ^ 2 ≤ (ball (0 : Vec d) δ).indicator (fun _ => c) x := by
    filter_upwards [hbd, ae_restrict_of_ae hsupp] with x hb hs
    by_cases hx : x ∈ ball (0 : Vec d) δ
    · rw [Set.indicator_of_mem hx, mul_pow, hc]
      have hf2 : f x ^ 2 ≤ (M * V⁻¹) ^ 2 := pow_le_pow_left₀ hb.1 hb.2 2
      exact mul_le_mul hf2 (psiW_zero_sq_le hα hδ hx) (sq_nonneg _) (sq_nonneg _)
    · rw [Set.indicator_of_notMem hx, hs hx]; simp
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hgI hpt).trans ?_
  rw [integral_indicator_const _ hδm, Measure.real, Measure.restrict_apply hδm,
    inter_eq_left.2 hsub, ← hV, smul_eq_mul, hc, hVeq]
  have hB := hV1.ne'
  rw [pow_mul]
  field_simp
  ring_nf
  exact le_of_eq rfl

/-! ### Poincaré's inequality in `H¹₀(B_R)` (for `t ≥ cδ⁻²`, AKM.txt 30565-30570) -/

theorem poincare_H01_ball (hd : 0 < d) {R : ℝ} (hR : 0 < R) {w : Vec d → ℝ} {g : Vec d → Vec d}
    (hw : H01 (ball (0 : Vec d) R) w g) :
    ∫ x in ball (0 : Vec d) R, w x ^ 2 ≤
      16 * R ^ 2 * ∫ x in ball (0 : Vec d) R, euclideanSq (g x) := by
  set i : Fin d := ⟨0, hd⟩
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball_zero R).measurableSet
  have hshift : ∀ x ∈ ball (0 : Vec d) R,
      x + (2 * R) • ((1 : ℝ) • unitVector i) ∉ ball (0 : Vec d) R := by
    intro x hx hx'
    rw [one_smul] at hx'
    have h1 := (mem_ball_zero_iff hR x).1 hx
    have h2 := (mem_ball_zero_iff hR _).1 hx'
    rw [euclideanSq_add_smul_unitVector] at h2
    have h3 := E5.sq_apply_le_euclideanSq x i
    nlinarith
  have h := H01_integral_sq_le_of_shift hw i (σ := 1) (by norm_num) (by positivity : 0 < 2 * R)
    hBm subset_rfl hshift
  have hg2 : ∀ j, MemLp (fun x => g x j) 2 (volume.restrict (ball (0 : Vec d) R)) := fun j =>
    hw.2.1.of_le ((continuous_apply j).comp_aestronglyMeasurable hw.2.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => norm_le_pi_norm (g x) j)
  have hmono : ∫ x in ball (0 : Vec d) R, g x i ^ 2 ≤
      ∫ x in ball (0 : Vec d) R, euclideanSq (g x) :=
    setIntegral_mono_on (hg2 i).integrable_sq (MaximumPrinciple.integrable_vecDot hg2 hg2) hBm
      fun x _ => E5.sq_apply_le_euclideanSq (g x) i
  nlinarith [sq_nonneg R]

/-! ### (E.25) on the whole ball -/

theorem iUnion_ball_sub {R : ℝ} (hR : 0 < R) :
    (⋃ n : ℕ, ball (0 : Vec d) (R - R / ((n : ℝ) + 2))) = ball (0 : Vec d) R := by
  ext x
  simp only [mem_iUnion, ball, Set.mem_ofPred_eq, sub_zero]
  constructor
  · rintro ⟨n, hn⟩
    have : 0 < R / ((n : ℝ) + 2) := by positivity
    linarith
  · intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt (R / (R - euclideanNorm x))
    refine ⟨n, ?_⟩
    have hpos : 0 < R - euclideanNorm x := by linarith
    have h2 : R / ((n : ℝ) + 2) < R - euclideanNorm x := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hn
      nlinarith
    linarith

theorem monotone_ball_sub {R : ℝ} (hR : 0 < R) :
    Monotone fun n : ℕ => ball (0 : Vec d) (R - R / ((n : ℝ) + 2)) := by
  intro m n hmn x hx
  simp only [ball, Set.mem_ofPred_eq] at hx ⊢
  have hmn' : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
  have : R / ((n : ℝ) + 2) ≤ R / ((m : ℝ) + 2) :=
    div_le_div_of_nonneg_left hR.le (by positivity) (by linarith)
  linarith

/-- An integral over `B_R` is the limit of the integrals over the balls `B_r`, `r < R`. -/
theorem setIntegral_ball_le_of_forall_lt {R A : ℝ} (hR : 0 < R) {g : Vec d → ℝ}
    (hg : IntegrableOn g (ball (0 : Vec d) R))
    (h : ∀ r, 0 < r → r < R → ∫ x in ball (0 : Vec d) r, g x ≤ A) :
    ∫ x in ball (0 : Vec d) R, g x ≤ A := by
  have hU := iUnion_ball_sub (d := d) hR
  have ht := tendsto_setIntegral_of_monotone (μ := volume) (f := g)
    (fun n => (isOpen_ball_zero (d := d) _).measurableSet) (monotone_ball_sub hR)
    (by rw [hU]; exact hg)
  rw [hU] at ht
  refine le_of_tendsto' ht fun n => h _ ?_ ?_
  · have : R / ((n : ℝ) + 2) < R := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith
  · have : 0 < R / ((n : ℝ) + 2) := by positivity
    linarith

/-! ### (E.23) integrated from the initial time (AKM.txt 30559-30564) -/

theorem psiW_bound {α δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (t : ℝ) :
    ∃ M, ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc 0 t, |psiW d α δ z| ≤ M := by
  have hK := isCompact_closedEuclidean_prod (d := d) hR 0 t
  have hKdom : {x : Vec d | euclideanSq x ≤ R ^ 2} ×ˢ Icc 0 t ⊆ psiDom d δ := fun z hz => by
    show 0 < z.2 + δ ^ 2; nlinarith [hz.2.1, pow_pos hδ 2]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((psiW_contDiffOn α δ).continuousOn.mono hKdom)
  refine ⟨M, fun z hz => ?_⟩
  have := hM z ⟨((mem_ball_zero_iff hR z.1).1 hz.1).le, hz.2⟩
  rwa [Real.norm_eq_abs] at this

theorem measurable_wE23 (C δ : ℝ) : Measurable (wE23 d C δ) := by
  unfold wE23
  refine Measurable.ite (measurableSet_le (continuous_euclideanSq.comp continuous_fst).measurable
    (measurable_const.mul (measurable_snd.add_const _))) ?_ measurable_const
  exact measurable_const.mul ((measurable_snd.add_const _).pow_const _)

theorem wE23_bound {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (t : ℝ) :
    ∃ M, ∀ z : Vec d × ℝ, z.2 ∈ Icc 0 t → |wE23 d C δ z| ≤ M := by
  have hc : ContinuousOn (fun τ : ℝ => (τ + δ ^ 2) ^ ((d : ℝ) - 1)) (Icc 0 t) :=
    (continuous_id.add continuous_const).continuousOn.rpow_const fun τ hτ =>
      Or.inl (by nlinarith [hτ.1, pow_pos hδ 2] : (0 : ℝ) < τ + δ ^ 2).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C * M, fun z hz => ?_⟩
  have hp := hM z.2 hz
  rw [Real.norm_eq_abs] at hp
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hp
  unfold wE23
  split_ifs
  · rw [abs_mul, abs_of_nonneg hC]; exact mul_le_mul_of_nonneg_left hp hC
  · rw [abs_zero]; exact mul_nonneg hC hM0

theorem integrableOn_E23_terms {α C δ R t₀ t : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hR : 0 < R)
    (ht₀ : 0 ≤ t₀) {I : Set ℝ} (hI : Ioc t₀ t ⊆ I) (u : PDE.ParH1Function (ball (0 : Vec d) R) I) :
    IntegrableOn (fun z => u.toFun z ^ 2 * wE23 d C δ z) (ball (0 : Vec d) R ×ˢ Ioc t₀ t) ∧
    IntegrableOn (fun z => euclideanSq (u.grad z) * psiW d α δ z ^ 2)
      (ball (0 : Vec d) R ×ˢ Ioc t₀ t) := by
  have hSm : MeasurableSet (ball (0 : Vec d) R ×ˢ Ioc t₀ t) :=
    (isOpen_ball_zero R).measurableSet.prod measurableSet_Ioc
  have hmono : volume.restrict (ball (0 : Vec d) R ×ˢ Ioc t₀ t) ≤
      volume.restrict (ball (0 : Vec d) R ×ˢ I) :=
    Measure.restrict_mono (prod_mono subset_rfl hI) le_rfl
  have hu2 := (u.memL2.mono_measure hmono).integrable_sq
  have hg2 : Integrable (fun z => euclideanSq (u.grad z))
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc t₀ t)) :=
    MaximumPrinciple.integrable_vecDot (fun i => (u.gradMemL2 i).mono_measure hmono)
      (fun i => (u.gradMemL2 i).mono_measure hmono)
  obtain ⟨Mw, hMw⟩ := wE23_bound (d := d) hC hδ t
  obtain ⟨Mp, hMp⟩ := psiW_bound (d := d) (α := α) hδ hR t
  have hsub : ∀ z ∈ ball (0 : Vec d) R ×ˢ Ioc t₀ t, z ∈ ball (0 : Vec d) R ×ˢ Icc 0 t :=
    fun z hz => ⟨hz.1, ht₀.trans hz.2.1.le, hz.2.2⟩
  constructor
  · have h0 : IntegrableOn (fun z => wE23 d C δ z * u.toFun z ^ 2)
        (ball (0 : Vec d) R ×ˢ Ioc t₀ t) :=
      hu2.bdd_mul (measurable_wE23 (d := d) C δ).aestronglyMeasurable (c := Mw)
        ((ae_restrict_mem hSm).mono fun z hz => by
          rw [Real.norm_eq_abs]; exact hMw z (hsub z hz).2)
    exact h0.congr_fun (fun z _ => mul_comm _ _) hSm
  · have hdom : ball (0 : Vec d) R ×ˢ Ioc t₀ t ⊆ psiDom d δ := fun z hz => by
      show 0 < z.2 + δ ^ 2; nlinarith [(hsub z hz).2.1, pow_pos hδ 2]
    have hpm : AEStronglyMeasurable (fun z => psiW d α δ z ^ 2)
        (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc t₀ t)) :=
      (((psiW_contDiffOn α δ).continuousOn.mono hdom).pow 2).aestronglyMeasurable hSm
    have h0 : IntegrableOn (fun z => psiW d α δ z ^ 2 * euclideanSq (u.grad z))
        (ball (0 : Vec d) R ×ˢ Ioc t₀ t) :=
      hg2.bdd_mul hpm (c := Mp ^ 2) ((ae_restrict_mem hSm).mono fun z hz => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hMp z (hsub z hz)) 2)
    exact h0.congr_fun (fun z _ => mul_comm _ _) hSm

theorem tendsto_setIntegral_Ioc {R t : ℝ} {g : Vec d × ℝ → ℝ}
    (hg : IntegrableOn g (ball (0 : Vec d) R ×ˢ Ioc 0 t)) {s : ℕ → ℝ} (hs0 : ∀ n, 0 ≤ s n)
    (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in ball (0 : Vec d) R ×ˢ Ioc (s n) t, g z) atTop
      (𝓝 (∫ z in ball (0 : Vec d) R ×ˢ Ioc 0 t, g z)) := by
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball_zero R).measurableSet
  have hSm : MeasurableSet (ball (0 : Vec d) R ×ˢ Ioc 0 t) := hBm.prod measurableSet_Ioc
  have hSnm : ∀ n, MeasurableSet (ball (0 : Vec d) R ×ˢ Ioc (s n) t) := fun n =>
    hBm.prod measurableSet_Ioc
  have hsub : ∀ n, ball (0 : Vec d) R ×ˢ Ioc (s n) t ⊆ ball (0 : Vec d) R ×ˢ Ioc 0 t :=
    fun n => prod_mono subset_rfl (Ioc_subset_Ioc_left (hs0 n))
  have h : ∀ n, ∫ z in ball (0 : Vec d) R ×ˢ Ioc (s n) t, g z =
      ∫ z in ball (0 : Vec d) R ×ˢ Ioc 0 t, (ball (0 : Vec d) R ×ˢ Ioc (s n) t).indicator g z := by
    intro n
    rw [integral_indicator (hSnm n), Measure.restrict_restrict (hSnm n), inter_eq_left.2 (hsub n)]
  simp_rw [h]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖)
    (fun n => hg.aestronglyMeasurable.indicator (hSnm n)) hg.norm
    (fun n => Eventually.of_forall fun z => norm_indicator_le_norm_self _ _) ?_
  filter_upwards [ae_restrict_mem hSm] with z hz
  have hev : ∀ᶠ n in atTop, s n < z.2 := hs.eventually (gt_mem_nhds hz.2.1)
  refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
  exact (Set.indicator_of_mem
    (show z ∈ ball (0 : Vec d) R ×ˢ Ioc (s n) t from ⟨hz.1, hn, hz.2.2⟩) g).symm

/-- **(E.23) integrated on `(0, t)`** (AKM.txt 30559-30564): the inequality of `E23` with
`s = 0`. Filled gap (AKM.txt 30559-30564, "We then integrate (E.23) in time"): (E.23) holds for
almost every pair of times, so the initial term is reached by letting `s ↓ 0` along good times,
with the strong `L²` continuity of `u` at `0` (the norm bound (E.25) and the weak continuity of
`u`), the convergence of the weighted slice term, and of the space-time integrals. -/
theorem E23_zero {α : ℝ} (hΛ : 1 ≤ Λ) (hα : 0 < α) (hαΛ : Λ * α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ R t₂ : ℝ), 0 < δ → 0 < R → 0 < t₂ → ∀ (a : CoefficientField d Λ)
      (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ici 0)),
      IsParabolicSolution a (ball (0 : Vec d) R) (Ici 0) u (fun _ => 0) →
      (∀ᵐ t ∂(volume.restrict (Ioi 0)),
        H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) →
      ∀ K : Set (Vec d), IsCompact K → K ⊆ ball (0 : Vec d) R →
      (∀ᵐ x : Vec d, x ∉ K → u.toFun (x, 0) = 0) →
      MemLp (fun x => u.toFun (x, 0)) 2 (volume.restrict (ball (0 : Vec d) R)) →
      ∃ T : Set ℝ, T ⊆ Ioo 0 t₂ ∧ volume (Ioo 0 t₂ \ T) = 0 ∧ ∀ t ∈ T,
        (1 / 2) * (∫ x in ball (0 : Vec d) R, (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2) -
          (1 / 2) * (∫ x in ball (0 : Vec d) R, (u.toFun (x, 0) * psiW d α δ (x, 0)) ^ 2) +
          epsE7 Λ α * (∫ z in ball (0 : Vec d) R ×ˢ Ioc 0 t,
            euclideanSq (u.grad z) * psiW d α δ z ^ 2) ≤
        ∫ z in ball (0 : Vec d) R ×ˢ Ioc 0 t, u.toFun z ^ 2 * wE23 d C δ z := by
  obtain ⟨C, hC, hE⟩ := E23 (d := d) (α := α) (lt_of_lt_of_le one_pos hΛ) hα hαΛ
  refine ⟨C, hC, fun δ R t₂ hδ hR ht₂ a u hu hH K hK hKU hsupp hu0 => ?_⟩
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball_zero R).measurableSet
  have hJ : Ioo 0 t₂ ⊆ Ici (0 : ℝ) := fun τ hτ => le_of_lt hτ.1
  have hJ' : Icc 0 t₂ ⊆ Ici (0 : ℝ) := fun τ hτ => hτ.1
  have hv := isParabolicSolution_restrict subset_rfl hJ hu
  have hw := isParabolicSolution_restrict subset_rfl hJ' hu
  have hHJ : ∀ᵐ t ∂(volume.restrict (Ioo 0 t₂)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hH
  obtain ⟨T, hTsub, hTnull, hTineq⟩ := hE δ R 0 t₂ hR le_rfl a _ hv hHJ
  refine ⟨T, hTsub, hTnull, fun t ht => ?_⟩
  have hHt : ∀ᵐ s ∂(volume.restrict (Ioo 0 t₂)), s ∈ T := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
    refine measure_mono_null (fun τ hτ => ?_) hTnull
    simp only [Set.mem_ofPred_eq, not_imp] at hτ
    exact hτ
  have hex : ∀ ε : ℝ, 0 < ε → ε ≤ t₂ → ∃ s, 0 < s ∧ s < ε ∧ s ∈ T ∧
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun s) (PDE.parSlice u.grad s) := by
    intro ε hε hεt
    have hP : ∀ᵐ s ∂(volume.restrict (Ioo 0 ε)), s ∈ T ∧
        H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun s) (PDE.parSlice u.grad s) :=
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hεt) (hHt.and hHJ)
    have hne : volume.restrict (Ioo (0 : ℝ) ε) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]; simp [hε]
    have := ae_neBot.2 hne
    obtain ⟨s, hs⟩ := (hP.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact ⟨s, hs.2.1, hs.2.2, hs.1.1, hs.1.2⟩
  have htt := hTsub ht
  have hεn : ∀ n : ℕ, 0 < min t (1 / ((n : ℝ) + 1)) := fun n =>
    lt_min htt.1 (by positivity)
  have hεt : ∀ n : ℕ, min t (1 / ((n : ℝ) + 1)) ≤ t₂ := fun n =>
    (min_le_left _ _).trans htt.2.le
  choose s hs0 hslt hsT hsH using fun n : ℕ => hex _ (hεn n) (hεt n)
  have hst : ∀ n, s n ≤ t := fun n => ((hslt n).trans_le (min_le_left _ _)).le
  have hstend : Tendsto s atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hs0 n).le)
      fun n => ((hslt n).trans_le (min_le_right _ _)).le
  -- the inequality at `s n`
  have hineq : ∀ n,
      (1 / 2) * (∫ x in ball (0 : Vec d) R, (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2) -
        (1 / 2) * (∫ x in ball (0 : Vec d) R, (u.toFun (x, s n) * psiW d α δ (x, s n)) ^ 2) +
        epsE7 Λ α * (∫ z in ball (0 : Vec d) R ×ˢ Ioc (s n) t,
          euclideanSq (u.grad z) * psiW d α δ z ^ 2) ≤
      ∫ z in ball (0 : Vec d) R ×ˢ Ioc (s n) t, u.toFun z ^ 2 * wE23 d C δ z := fun n =>
    hTineq (s n) (hsT n) t ht (hst n)
  -- strong `L²` convergence of `u(s n)` to `u(0)` on `B_R`
  set ψ₀ : Vec d → ℝ := K.indicator fun x => u.toFun (x, 0) with hψ₀
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hψ₀e : ∀ᵐ x : Vec d, ψ₀ x = u.toFun (x, 0) := by
    filter_upwards [hsupp] with x hx
    by_cases hxK : x ∈ K
    · rw [hψ₀]; exact Set.indicator_of_mem hxK _
    · rw [hψ₀, Set.indicator_of_notMem hxK, hx hxK]
  have hψ₀L : PDE.IsL2c (ball (0 : Vec d) R) ψ₀ :=
    ⟨hu0.indicator hKm, K, hK, hKU, fun x hx => Set.indicator_of_notMem hx _⟩
  have hcont := u.weakCont ψ₀ hψ₀L
  have hfe : ∀ τ, ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) * ψ₀ x =
      ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) * u.toFun (x, 0) := fun τ =>
    integral_congr_ae (ae_restrict_of_ae (hψ₀e.mono fun x hx => by simp only [hx]))
  have hweak : Tendsto (fun n => ∫ x in ball (0 : Vec d) R, u.toFun (x, s n) * u.toFun (x, 0))
      atTop (𝓝 (∫ x in ball (0 : Vec d) R, u.toFun (x, 0) * u.toFun (x, 0))) := by
    have h1 := ((hcont 0 (Set.mem_Ici.2 le_rfl)).tendsto).comp
      (tendsto_nhdsWithin_iff.2 ⟨hstend, Eventually.of_forall fun n => (hs0 n).le⟩)
    simp only [Function.comp_def, hfe] at h1
    exact h1
  have hfL : ∀ n, MemLp (fun x => u.toFun (x, s n)) 2 (volume.restrict (ball (0 : Vec d) R)) :=
    fun n => (hsH n).1
  have hnorm : ∀ n, ∫ x in ball (0 : Vec d) R, u.toFun (x, s n) ^ 2 ≤
      ∫ x in ball (0 : Vec d) R, u.toFun (x, 0) ^ 2 := by
    intro n
    refine setIntegral_ball_le_of_forall_lt hR (hfL n).integrable_sq fun r hr hrR => ?_
    have hrsub : ball (0 : Vec d) r ⊆ ball (0 : Vec d) R := fun x hx => by
      simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith
    exact E25_ball hΛ a hR hw hHJ hu0 ⟨(hs0 n).le, (hst n).trans htt.2.le⟩ hr hrR
      ((hfL n).mono_measure (Measure.restrict_mono hrsub le_rfl))
  have hstrong := tendsto_sq_sub_of_norm_le hu0 hfL hnorm hweak
  -- the weights `ψ(s n, ·)`
  obtain ⟨Mp, hMp⟩ := psiW_bound (d := d) (α := α) hδ hR t
  have hdom : ∀ x : Vec d, ∀ τ : ℝ, 0 ≤ τ → (x, τ) ∈ psiDom d δ := fun x τ hτ => by
    show 0 < τ + δ ^ 2; nlinarith [pow_pos hδ 2]
  have hwc : ∀ τ : ℝ, 0 ≤ τ → Continuous fun x : Vec d => psiW d α δ (x, τ) := fun τ hτ =>
    (psiW_contDiffOn α δ).continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      fun x => hdom x τ hτ
  have hA := tendsto_weighted_sq hBm hu0 hfL hnorm hstrong
    (w := fun n x => psiW d α δ (x, s n)) (w₀ := fun x => psiW d α δ (x, 0))
    (fun n => (hwc (s n) (hs0 n).le).aestronglyMeasurable)
    (M := Mp) (fun n x hx => hMp (x, s n) ⟨hx, (hs0 n).le, hst n⟩)
    fun x _ => ((psiW_contDiffOn α δ).continuousOn.continuousAt
      ((isOpen_psiDom δ).mem_nhds (hdom x 0 le_rfl))).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds hstend)
  -- the space-time integrals
  obtain ⟨hI1, hI2⟩ := integrableOn_E23_terms (α := α) hC.le hδ hR le_rfl
    (fun τ hτ => le_of_lt hτ.1 : Ioc 0 t ⊆ Ici 0) u
  have hW := tendsto_setIntegral_Ioc hI1 (fun n => (hs0 n).le) hstend
  have hG := tendsto_setIntegral_Ioc hI2 (fun n => (hs0 n).le) hstend
  have hL : Tendsto (fun n =>
      (1 / 2) * (∫ x in ball (0 : Vec d) R, (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2) -
        (1 / 2) * (∫ x in ball (0 : Vec d) R, (u.toFun (x, s n) * psiW d α δ (x, s n)) ^ 2) +
        epsE7 Λ α * (∫ z in ball (0 : Vec d) R ×ˢ Ioc (s n) t,
          euclideanSq (u.grad z) * psiW d α δ z ^ 2)) atTop
      (𝓝 ((1 / 2) * (∫ x in ball (0 : Vec d) R, (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2) -
        (1 / 2) * (∫ x in ball (0 : Vec d) R, (u.toFun (x, 0) * psiW d α δ (x, 0)) ^ 2) +
        epsE7 Λ α * (∫ z in ball (0 : Vec d) R ×ˢ Ioc 0 t,
          euclideanSq (u.grad z) * psiW d α δ z ^ 2))) :=
    (tendsto_const_nhds.sub (hA.const_mul (1 / 2))).add (hG.const_mul (epsE7 Λ α))
  exact le_of_tendsto_of_tendsto' hL hW hineq

/-! ### (E.26) on the whole ball, and `u(0, ·) ∈ L²` -/

theorem memLp_init {R : ℝ} {I : Set ℝ} (h0 : (0 : ℝ) ∈ I)
    (u : PDE.ParH1Function (ball (0 : Vec d) R) I) {K : Set (Vec d)} (hK : IsCompact K)
    (hKU : K ⊆ ball (0 : Vec d) R) (hsupp : ∀ᵐ x : Vec d, x ∉ K → u.toFun (x, 0) = 0) :
    MemLp (fun x => u.toFun (x, 0)) 2 (volume.restrict (ball (0 : Vec d) R)) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have h1 : MemLp (K.indicator fun x => u.toFun (x, 0)) 2
      (volume.restrict (ball (0 : Vec d) R)) := by
    rw [memLp_indicator_iff_restrict hKm, Measure.restrict_restrict hKm, inter_eq_left.2 hKU]
    exact u.sliceL2loc 0 h0 K hK hKU
  refine h1.ae_eq (ae_restrict_of_ae (hsupp.mono fun x hx => ?_))
  by_cases hxK : x ∈ K
  · exact Set.indicator_of_mem hxK _
  · rw [Set.indicator_of_notMem hxK]; exact (hx hxK).symm

/-- **(E.26)** (AKM.txt 30580-30599): `u(t, ·) ≥ 0` (minimum principle) and
`∫_{B_R} u(t, ·) ≤ ∫_{B_R} u(0, ·)`. -/
theorem E26_full (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ} (hR : 0 < R)
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ici 0))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Ici 0) u (fun _ => 0))
    (hH : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t))
    (hu0 : MemLp (fun x => u.toFun (x, 0)) 2 (volume.restrict (ball (0 : Vec d) R)))
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), 0 ≤ u.toFun (x, 0))
    {t : ℝ} (ht : 0 ≤ t)
    (hut : MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict (ball (0 : Vec d) R))) :
    (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), 0 ≤ u.toFun (x, t)) ∧
    ∫ x in ball (0 : Vec d) R, u.toFun (x, t) ≤ ∫ x in ball (0 : Vec d) R, u.toFun (x, 0) := by
  have hJ : Icc 0 t ⊆ Ici (0 : ℝ) := fun τ hτ => hτ.1
  have hw := isParabolicSolution_restrict subset_rfl hJ hu
  have hHJ : ∀ᵐ τ ∂(volume.restrict (Ioo 0 t)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hH
  have hpos : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), 0 ≤ u.toFun (x, t) :=
    parabolic_minimum_principle hΛ a hR _ hw hHJ hinit ⟨ht, le_rfl⟩
  refine ⟨hpos, ?_⟩
  have h1 : ∫ x in ball (0 : Vec d) R, |u.toFun (x, 0)| =
      ∫ x in ball (0 : Vec d) R, u.toFun (x, 0) :=
    integral_congr_ae (hinit.mono fun x hx => abs_of_nonneg hx)
  rw [← h1]
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_ball_zero_lt_top R⟩
  refine setIntegral_ball_le_of_forall_lt hR (hut.integrable (by norm_num)) fun r hr hrR => ?_
  have hrsub : ball (0 : Vec d) r ⊆ ball (0 : Vec d) R := fun x hx => by
    simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith
  exact E26_ball hΛ a hR hw hHJ hu0 ⟨ht, le_rfl⟩ hr hrR
    (hut.mono_measure (Measure.restrict_mono hrsub le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hrsub hpos)

/-! ### Lemma E.4 with `ψ ≡ 1` (for `t ⩾ cδ⁻²`, AKM.txt 30565-30570) -/

/-- **Lemma E.4 with `ψ ≡ 1`** (AKM.txt 30565-30570): for almost every `s ≤ t`,
`½∫u(t)² - ½∫u(s)² + ε∫∫|∇u|² ≤ 0`. -/
theorem E4_one (a : CoefficientField d Λ) {R t₁ t₂ : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo t₁ t₂))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Ioo t₁ t₂) u (fun _ => 0))
    (hH : ∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ T : Set ℝ, T ⊆ Ioo t₁ t₂ ∧ volume (Ioo t₁ t₂ \ T) = 0 ∧
      ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
        (1 / 2) * (∫ x in ball (0 : Vec d) R, u.toFun (x, t) ^ 2) -
          (1 / 2) * (∫ x in ball (0 : Vec d) R, u.toFun (x, s) ^ 2) +
          ε * (∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, euclideanSq (u.grad z)) ≤ 0 := by
  have hgrad : ∀ z : Vec d × ℝ, PDE.parSpaceGrad (fun _ => (1 : ℝ)) z = 0 := fun z => by
    funext i; simp [PDE.parSpaceGrad]
  have htime : ∀ z : Vec d × ℝ, PDE.parTimeDeriv (fun _ => (1 : ℝ)) z = 0 := fun z => by
    simp [PDE.parTimeDeriv]
  have hH' : ∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)),
      H01 (ball 0 R) (fun x => u.toFun (x, t) * (fun _ => (1 : ℝ)) (x, t))
        (fun x => (fun _ => (1 : ℝ)) (x, t) • u.grad (x, t) +
          u.toFun (x, t) • PDE.parSpaceGrad (fun _ => (1 : ℝ)) (x, t)) := by
    filter_upwards [hH] with t ht
    simp only [mul_one, one_smul, hgrad, smul_zero, add_zero]
    exact ht
  obtain ⟨T, hT, hTn, hineq⟩ := lemma_E_4_closedBall d Λ a R t₁ t₂ u (fun _ => 1) univ hu
    isOpen_univ (subset_univ _) contDiffOn_const hH' ε hε0 hε1.le
  refine ⟨T, hT, hTn, fun s hs t ht hst => ?_⟩
  have h := hineq s hs t ht hst
  simp only [mul_one, one_pow, hgrad, htime, mul_zero, add_zero] at h
  have e0 : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
  simp only [e0, mul_zero, integral_zero] at h
  exact h

/-! ### Decay from the integrated energy inequality (t ⩾ cδ⁻², AKM.txt 30565-30572) -/

section Decay

variable {φ : ℝ → ℝ} {T : Set ℝ} {κ : ℝ}

/-- One step: `φ(t) (1 + κ(t - s)) ≤ φ(s)`. -/
theorem decay_step (hκ : 0 ≤ κ) (hT0 : ∀ τ ∈ T, 0 ≤ φ τ) {s t : ℝ}
    (hTae : ∀ᵐ τ ∂(volume.restrict (Ioc s t)), τ ∈ T) (hint : IntegrableOn φ (Ioc s t))
    (hineq : ∀ a ∈ T, ∀ b ∈ T, a ≤ b → φ b + κ * ∫ τ in Ioc a b, φ τ ≤ φ a)
    (hs : s ∈ T) (ht : t ∈ T) (hst : s ≤ t) :
    φ t * (1 + κ * (t - s)) ≤ φ s := by
  have hmono : ∀ τ ∈ T, τ ∈ Ioc s t → φ t ≤ φ τ := by
    intro τ hτ hτI
    have h := hineq τ hτ t ht hτI.2
    have h0 : 0 ≤ ∫ x in Ioc τ t, φ x := by
      refine setIntegral_nonneg_of_ae_restrict ?_
      have hsub : Ioc τ t ⊆ Ioc s t := Ioc_subset_Ioc_left hτI.1.le
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hTae] with x hx
      exact hT0 x hx
    nlinarith
  have hlow : (t - s) * φ t ≤ ∫ τ in Ioc s t, φ τ := by
    have hc : ∫ τ in Ioc s t, φ t = (t - s) * φ t := by
      rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
        smul_eq_mul]
    rw [← hc]
    refine integral_mono_ae (integrableOn_const (by simp) (by simp)) hint ?_
    filter_upwards [hTae, ae_restrict_mem measurableSet_Ioc] with τ hτ hτI
    exact hmono τ hτ hτI
  have h := hineq s hs t ht hst
  nlinarith [mul_le_mul_of_nonneg_left hlow hκ]

/-- Iterated: `φ(t) (1 + κ(t - s)/(2n))ⁿ ≤ φ(s)`. -/
theorem decay_iter (hκ : 0 ≤ κ) (hT0 : ∀ τ ∈ T, 0 ≤ φ τ) {t₁ t₂ : ℝ} (hTsub : T ⊆ Ioo t₁ t₂)
    (hTae : ∀ᵐ τ ∂(volume.restrict (Ioo t₁ t₂)), τ ∈ T)
    (hint : ∀ a b, t₁ < a → b < t₂ → IntegrableOn φ (Ioc a b))
    (hineq : ∀ a ∈ T, ∀ b ∈ T, a ≤ b → φ b + κ * ∫ τ in Ioc a b, φ τ ≤ φ a) (n : ℕ) :
    ∀ s ∈ T, ∀ t ∈ T, s ≤ t → φ t * (1 + κ * (t - s) / (2 * ((n : ℝ) + 1))) ^ (n + 1) ≤ φ s := by
  have hae : ∀ a b, t₁ ≤ a → b < t₂ → ∀ᵐ τ ∂(volume.restrict (Ioc a b)), τ ∈ T :=
    fun a b ha hb => ae_restrict_of_ae_restrict_of_subset
      (show Ioc a b ⊆ Ioo t₁ t₂ from fun τ hτ => ⟨ha.trans_lt hτ.1, hτ.2.trans_lt hb⟩) hTae
  have hex : ∀ a b, t₁ ≤ a → a < b → b < t₂ → ∃ p ∈ T, a < p ∧ p ≤ b := by
    intro a b ha hab hb
    have hne : volume.restrict (Ioc a b) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioc]; simp [hab]
    have := ae_neBot.2 hne
    obtain ⟨p, hp, hpI⟩ := ((hae a b ha hb).and (ae_restrict_mem measurableSet_Ioc)).exists
    exact ⟨p, hp, hpI.1, hpI.2⟩
  induction n with
  | zero =>
    intro s hs t ht hst
    have h := decay_step hκ hT0 (hae s t (hTsub hs).1.le (hTsub ht).2)
      (hint s t (hTsub hs).1 (hTsub ht).2) hineq hs ht hst
    have hφ := hT0 t ht
    have : κ * (t - s) / (2 * (((0 : ℕ) : ℝ) + 1)) ≤ κ * (t - s) := by
      have : 0 ≤ κ * (t - s) := mul_nonneg hκ (by linarith)
      simp only [Nat.cast_zero, zero_add, mul_one]; linarith
    calc φ t * (1 + κ * (t - s) / (2 * (((0 : ℕ) : ℝ) + 1))) ^ (0 + 1)
        ≤ φ t * (1 + κ * (t - s)) := by
          rw [zero_add, pow_one]; exact mul_le_mul_of_nonneg_left (by linarith) hφ
      _ ≤ φ s := h
  | succ n ih =>
    intro s hs t ht hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · have hφ := hT0 s hs
      simp
    set m : ℝ := (n : ℝ) + 1 with hm
    have hm0 : 0 < m := by positivity
    set h : ℝ := (t - s) / (m + 1) with hh
    have hh0 : 0 < h := div_pos (by linarith) (by linarith)
    obtain ⟨p, hp, hp1, hp2⟩ := hex (s + h / 2) (s + h) ((hTsub hs).1.le.trans (by linarith))
      (by linarith) ((by
        have : h ≤ t - s := by
          rw [hh, div_le_iff₀ (by linarith)]; nlinarith
        linarith : s + h ≤ t).trans_lt (hTsub ht).2)
    have hpt : p ≤ t := hp2.trans (by
      have : h ≤ t - s := by rw [hh, div_le_iff₀ (by linarith)]; nlinarith
      linarith)
    have h1 := ih p hp t ht hpt
    have h2 := decay_step hκ hT0 (hae s p (hTsub hs).1.le (hTsub hp).2)
      (hint s p (hTsub hs).1 (hTsub hp).2) hineq hs hp (by linarith)
    have hφt := hT0 t ht
    have hφp := hT0 p hp
    set q : ℝ := 1 + κ * (t - s) / (2 * (((n + 1 : ℕ) : ℝ) + 1)) with hq
    have hq1 : 1 ≤ q := by
      have : 0 ≤ κ * (t - s) / (2 * (((n + 1 : ℕ) : ℝ) + 1)) :=
        div_nonneg (mul_nonneg hκ (by linarith)) (by positivity)
      linarith
    have hqh : κ * (t - s) / (2 * (((n + 1 : ℕ) : ℝ) + 1)) = κ * h / 2 := by
      rw [hh]; push_cast; rw [← hm]; field_simp
    -- `q ≤ 1 + κ(t - p)/(2m)` and `q ≤ 1 + κ(p - s)`
    have hA : q ≤ 1 + κ * (t - p) / (2 * m) := by
      rw [hq, hqh]
      have htp : m * h ≤ t - p := by
        have : t - s = (m + 1) * h := by rw [hh]; field_simp
        linarith
      have : κ * h / 2 ≤ κ * (t - p) / (2 * m) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left htp hκ]
      linarith
    have hB : q ≤ 1 + κ * (p - s) := by
      rw [hq, hqh]
      have : κ * h / 2 ≤ κ * (p - s) := by nlinarith [mul_le_mul_of_nonneg_left hp1.le hκ]
      linarith
    have hq0 : 0 ≤ q := by linarith
    calc φ t * q ^ (n + 1 + 1) = φ t * q ^ (n + 1) * q := by ring
      _ ≤ φ t * (1 + κ * (t - p) / (2 * m)) ^ (n + 1) * (1 + κ * (p - s)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hA _) hφt) hB hq0
            (mul_nonneg hφt (pow_nonneg (by linarith) _))
      _ ≤ φ p * (1 + κ * (p - s)) := by
          refine mul_le_mul_of_nonneg_right ?_
            (by nlinarith [mul_nonneg hκ (by linarith : (0:ℝ) ≤ p - s)])
          rw [hm]; exact h1
      _ ≤ φ s := h2

/-- **Exponential decay**: `φ(t) ≤ exp(-κ(t - s)/2) φ(s)`. -/
theorem decay_exp (hκ : 0 ≤ κ) (hT0 : ∀ τ ∈ T, 0 ≤ φ τ) {t₁ t₂ : ℝ} (hTsub : T ⊆ Ioo t₁ t₂)
    (hTae : ∀ᵐ τ ∂(volume.restrict (Ioo t₁ t₂)), τ ∈ T)
    (hint : ∀ a b, t₁ < a → b < t₂ → IntegrableOn φ (Ioc a b))
    (hineq : ∀ a ∈ T, ∀ b ∈ T, a ≤ b → φ b + κ * ∫ τ in Ioc a b, φ τ ≤ φ a)
    {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) (hst : s ≤ t) :
    φ t ≤ Real.exp (-(κ * (t - s) / 2)) * φ s := by
  set x : ℝ := κ * (t - s) / 2 with hx
  have hlim := (Real.tendsto_one_add_div_pow_exp x).comp (tendsto_add_atTop_nat 1)
  have hφ := hT0 t ht
  have hb : ∀ n : ℕ, φ t * (1 + x / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) ≤ φ s := fun n => by
    have h := decay_iter hκ hT0 hTsub hTae hint hineq n s hs t ht hst
    convert h using 3
    rw [hx]; push_cast; field_simp
  have hl : φ t * Real.exp x ≤ φ s :=
    le_of_tendsto' ((hlim.const_mul (φ t))) fun n => by simpa [Function.comp_def] using hb n
  rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos x)]
  exact hl

end Decay

/-! ### The decay inequality from Lemma E.4 (`ψ ≡ 1`) and Poincaré (AKM.txt 30565-30570) -/

theorem restrict_prod_eq (S : Set (Vec d)) (J : Set ℝ) :
    volume.restrict (S ×ˢ J) = (volume.restrict S).prod (volume.restrict J) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- `φ(t) + (32R²)⁻¹ ∫ₛᵗ φ ≤ φ(s)` for `φ(τ) = ∫_{B_R} u(τ, ·)²` and almost every `s ≤ t`
(Poincaré and Lemma E.4 with `ψ ≡ 1`, AKM.txt 30565-30570). -/
theorem energy_decay (hd : 0 < d) (a : CoefficientField d Λ) {R t₁ t₂ : ℝ} (hR : 0 < R)
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo t₁ t₂))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Ioo t₁ t₂) u (fun _ => 0))
    (hH : ∀ᵐ t ∂(volume.restrict (Ioo t₁ t₂)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) :
    ∃ T : Set ℝ, T ⊆ Ioo t₁ t₂ ∧ (∀ᵐ τ ∂(volume.restrict (Ioo t₁ t₂)), τ ∈ T) ∧
      IntegrableOn (fun τ => ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) ^ 2) (Ioo t₁ t₂) ∧
      ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
        (∫ x in ball (0 : Vec d) R, u.toFun (x, t) ^ 2) + 1 / (32 * R ^ 2) *
          (∫ τ in Ioc s t, ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) ^ 2) ≤
        ∫ x in ball (0 : Vec d) R, u.toFun (x, s) ^ 2 := by
  obtain ⟨T, hT, hTn, hineq⟩ := E4_one a u hu hH (ε := 1 / 4) (by norm_num) (by norm_num)
  have hTae : ∀ᵐ τ ∂(volume.restrict (Ioo t₁ t₂)), τ ∈ T := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
    refine measure_mono_null (fun τ hτ => ?_) hTn
    simp only [Set.mem_ofPred_eq, not_imp] at hτ
    exact hτ
  have hu2 := u.memL2.integrable_sq
  rw [restrict_prod_eq] at hu2
  have hφ : IntegrableOn (fun τ => ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) ^ 2) (Ioo t₁ t₂) :=
    hu2.integral_prod_right
  refine ⟨T, hT, hTae, hφ, fun s hs t ht hst => ?_⟩
  have hJ : Ioc s t ⊆ Ioo t₁ t₂ := fun τ hτ => ⟨(hT hs).1.trans hτ.1, hτ.2.trans_lt (hT ht).2⟩
  have hmono : volume.restrict (ball (0 : Vec d) R ×ˢ Ioc s t) ≤
      volume.restrict (ball (0 : Vec d) R ×ˢ Ioo t₁ t₂) :=
    Measure.restrict_mono (prod_mono subset_rfl hJ) le_rfl
  have hg2 : Integrable (fun z => euclideanSq (u.grad z))
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc s t)) :=
    MaximumPrinciple.integrable_vecDot (fun i => (u.gradMemL2 i).mono_measure hmono)
      (fun i => (u.gradMemL2 i).mono_measure hmono)
  rw [restrict_prod_eq] at hg2
  have hG : ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, euclideanSq (u.grad z) =
      ∫ τ in Ioc s t, ∫ x in ball (0 : Vec d) R, euclideanSq (u.grad (x, τ)) := by
    rw [restrict_prod_eq]; exact integral_prod_symm _ hg2
  have hP : ∀ᵐ τ ∂(volume.restrict (Ioc s t)), (16 * R ^ 2)⁻¹ *
      (∫ x in ball (0 : Vec d) R, u.toFun (x, τ) ^ 2) ≤
      ∫ x in ball (0 : Vec d) R, euclideanSq (u.grad (x, τ)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJ hH] with τ hτ
    have h := poincare_H01_ball hd hR hτ
    rw [inv_mul_le_iff₀ (by positivity)]
    exact h
  have hP' : (16 * R ^ 2)⁻¹ * (∫ τ in Ioc s t, ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) ^ 2) ≤
      ∫ τ in Ioc s t, ∫ x in ball (0 : Vec d) R, euclideanSq (u.grad (x, τ)) := by
    rw [← integral_const_mul]
    exact integral_mono_ae ((hφ.mono_set hJ).const_mul _) hg2.integral_prod_right hP
  have h := hineq s hs t ht hst
  rw [hG] at h
  have e : 1 / (32 * R ^ 2) = (1 / 2) * (16 * R ^ 2)⁻¹ := by field_simp; ring
  rw [e]
  nlinarith

/-! ### Lemma E.5 with `q = 1` in integral form (for (E.24), AKM.txt 30534-30540) -/

theorem isCompact_closedEuclidean {r : ℝ} (hr : 0 < r) :
    IsCompact {x : Vec d | euclideanSq x ≤ r ^ 2} := by
  have h := isCompact_closedEuclidean_prod (d := d) hr 0 0
  have e : {x : Vec d | euclideanSq x ≤ r ^ 2} =
      Prod.fst '' ({x : Vec d | euclideanSq x ≤ r ^ 2} ×ˢ Icc (0 : ℝ) 0) := by
    rw [fst_image_prod _ (nonempty_Icc.2 le_rfl)]
  rw [e]; exact h.image continuous_fst

theorem E5_real {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (r : ℝ),
    0 < r → ∀ u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0),
      IsParabolicSolution a (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0) u (fun _ => 0) →
      ∫ x in ball (0 : Vec d) (r / 2), u.toFun (x, 0) ^ 2 ≤
        C * ((r / 2) ^ d * (volume (ball (0 : Vec d) 1)).toReal) *
          (((volume (ball (0 : Vec d) 1)).toReal * ε * r ^ (d + 2))⁻¹ *
            ∫ z in ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0, |u.toFun z|) ^ 2 := by
  obtain ⟨C, hC⟩ := lemma_E_5 d Λ 1 ⟨one_pos, one_le_two⟩ ε hε
  refine ⟨max C 0 ^ 2, sq_nonneg _, fun a r hr u hu => ?_⟩
  have h := hC a r hr u hu
  set ω := (volume (ball (0 : Vec d) 1)).toReal with hωdef
  have hω : 0 < ω := E5.volume_ball_one_pos
  set W : ℝ := ω * ε * r ^ (d + 2) with hW
  have hW0 : 0 < W := by positivity
  set V := ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0 with hV
  have hVsub : V ⊆ ball (0 : Vec d) r ×ˢ Ioc (-(ε * r ^ 2)) 0 :=
    prod_mono subset_rfl Ioo_subset_Ioc_self
  have hfin : volume V < ⊤ := by rw [hV, E5.volume_cyl_eq hr]; exact ENNReal.ofReal_lt_top
  have huV : MemLp u.toFun 2 (volume.restrict V) :=
    u.memL2.mono_measure (Measure.restrict_mono hVsub le_rfl)
  have : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have huI : Integrable u.toFun (volume.restrict V) := huV.integrable (by norm_num)
  set I : ℝ := ∫ z in V, |u.toFun z| with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun z => abs_nonneg _
  have hRt : spaceTimeMeanLpNorm V (ENNReal.ofReal 1) u.toFun = ENNReal.ofReal (W⁻¹ * I) := by
    unfold spaceTimeMeanLpNorm
    rw [ENNReal.ofReal_one, eLpNorm_smul_measure_of_ne_top (by norm_num) _ _
      huI.aestronglyMeasurable, eLpNorm_one_eq_lintegral_enorm huI.aestronglyMeasurable,
      hV, E5.volume_cyl_eq hr, ← hωdef, ← hW, ← hV, ← ofReal_integral_norm_eq_lintegral_enorm huI]
    simp only [div_one, ENNReal.toReal_one, ENNReal.rpow_one, smul_eq_mul, Real.norm_eq_abs]
    rw [← ENNReal.ofReal_inv_of_pos hW0, ← ENNReal.ofReal_mul (inv_nonneg.2 hW0.le)]
  -- left side
  set Y : ℝ := ∫ x in ball (0 : Vec d) (r / 2), u.toFun (x, 0) ^ 2 with hY
  have hY0 : 0 ≤ Y := integral_nonneg fun x => sq_nonneg _
  have hK := isCompact_closedEuclidean (d := d) (by positivity : 0 < r / 2)
  have hKU : {x : Vec d | euclideanSq x ≤ (r / 2) ^ 2} ⊆ ball (0 : Vec d) r := fun x hx => by
    rw [mem_ball_zero_iff hr]
    have : (r / 2) ^ 2 < r ^ 2 := by nlinarith
    exact lt_of_le_of_lt hx this
  have hBK : ball (0 : Vec d) (r / 2) ⊆ {x : Vec d | euclideanSq x ≤ (r / 2) ^ 2} :=
    fun x hx => ((mem_ball_zero_iff (by positivity) x).1 hx).le
  have hu0 : MemLp (fun x => u.toFun (x, 0)) 2 (volume.restrict (ball (0 : Vec d) (r / 2))) :=
    (u.sliceL2loc 0 ⟨by have := mul_pos hε (pow_pos hr 2); linarith, le_rfl⟩ _ hK hKU).mono_measure
      (Measure.restrict_mono hBK le_rfl)
  have hL : normalizedLqNorm (ball (0 : Vec d) (r / 2)) 2
      (fun x => ENNReal.ofReal |u.toFun (x, 0)|) =
      ENNReal.ofReal ((Y / ((r / 2) ^ d * ω)) ^ (1 / 2 : ℝ)) := by
    unfold normalizedLqNorm
    rw [E5.volume_ball_zero_eq (r / 2) (by positivity), ← hωdef,
      ← ENNReal.ofReal_inv_of_pos (by positivity)]
    have e : ∀ x, ENNReal.ofReal |u.toFun (x, 0)| ^ (2 : ℝ) =
        ENNReal.ofReal (u.toFun (x, 0) ^ 2) := fun x => by
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal hu0.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    congr 2
    exact (div_eq_inv_mul _ _).symm
  rw [hL, hRt] at h
  have hM0 : 0 ≤ max C 0 * (W⁻¹ * I) :=
    mul_nonneg (le_max_right _ _) (mul_nonneg (inv_nonneg.2 hW0.le) hI0)
  have h2 : ENNReal.ofReal ((Y / ((r / 2) ^ d * ω)) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal (max C 0 * (W⁻¹ * I)) := by
    rw [ENNReal.ofReal_mul (le_max_right C 0)]
    exact h.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left C 0))
      (zero_le))
  rw [ENNReal.ofReal_le_ofReal_iff hM0] at h2
  have hD : 0 < (r / 2) ^ d * ω := by positivity
  have h3 : Y / ((r / 2) ^ d * ω) ≤ (max C 0 * (W⁻¹ * I)) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h2 2
    rwa [← Real.rpow_natCast ((Y / ((r / 2) ^ d * ω)) ^ (1 / 2 : ℝ)), ← Real.rpow_mul
      (by positivity), show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at this
  rw [div_le_iff₀ hD] at h3
  calc Y ≤ (max C 0 * (W⁻¹ * I)) ^ 2 * ((r / 2) ^ d * ω) := h3
    _ = max C 0 ^ 2 * ((r / 2) ^ d * ω) * (W⁻¹ * I) ^ 2 := by ring

/-- **Decay for `t ⩾ t₀`** (the Poincaré step of AKM.txt 30565-30572):
`∫_{B_R} u(t)² ≤ exp(-(t - s)/(64R²)) ∫_{B_R} u(s)²` for almost every `t₀ < s ≤ t < t₂`. -/
theorem late_decay (hd : 0 < d) (a : CoefficientField d Λ) {R : ℝ} (hR : 0 < R)
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Ici 0))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Ici 0) u (fun _ => 0))
    (hH : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t))
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (t₂ : ℝ) :
    ∃ T : Set ℝ, T ⊆ Ioo t₀ t₂ ∧ (∀ᵐ τ ∂(volume.restrict (Ioo t₀ t₂)), τ ∈ T) ∧
      ∀ s ∈ T, ∀ t ∈ T, s ≤ t →
        ∫ x in ball (0 : Vec d) R, u.toFun (x, t) ^ 2 ≤
          Real.exp (-(1 / (32 * R ^ 2) * (t - s) / 2)) *
            ∫ x in ball (0 : Vec d) R, u.toFun (x, s) ^ 2 := by
  have hJ : Ioo t₀ t₂ ⊆ Ici (0 : ℝ) := fun τ hτ => ht₀.trans hτ.1.le
  have hv := isParabolicSolution_restrict subset_rfl hJ hu
  have hHJ : ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₂)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t) :=
    ae_restrict_of_ae_restrict_of_subset (fun τ hτ => lt_of_le_of_lt ht₀ hτ.1) hH
  obtain ⟨T, hT, hTae, hφ, hineq⟩ := energy_decay hd a hR _ hv hHJ
  refine ⟨T, hT, hTae, fun s hs t ht hst => ?_⟩
  have hκ : (0 : ℝ) ≤ 1 / (32 * R ^ 2) := by positivity
  exact decay_exp (φ := fun τ => ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) ^ 2) hκ
    (fun τ _ => integral_nonneg fun x => sq_nonneg _) hT hTae
    (fun a b ha hb => hφ.mono_set fun τ hτ => ⟨ha.trans hτ.1, hτ.2.trans_lt hb⟩) hineq hs ht hst

/-- Weak lower semicontinuity of the `L²(B)` norm (for passing from almost every `t` to every `t`):
if `∫_B f_n² ≤ A` and `∫_B f_n f₀ → ∫_B f₀²`, then `∫_B f₀² ≤ A`. -/
theorem sq_integral_le_of_weak {B : Set (Vec d)} {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → Vec d → ℝ} {f₀ : Vec d → ℝ} (hf₀ : MemLp f₀ 2 (volume.restrict B))
    (hf : ∀ i, MemLp (f i) 2 (volume.restrict B)) {A : ℝ}
    (hA : ∀ i, ∫ x in B, f i x ^ 2 ≤ A)
    (hweak : Tendsto (fun i => ∫ x in B, f i x * f₀ x) l (𝓝 (∫ x in B, f₀ x * f₀ x))) :
    ∫ x in B, f₀ x ^ 2 ≤ A := by
  have hff : (∫ x in B, f₀ x * f₀ x) = ∫ x in B, f₀ x ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hff] at hweak
  have hexp : ∀ i, 0 ≤ (∫ x in B, f i x ^ 2) - 2 * (∫ x in B, f i x * f₀ x) +
      ∫ x in B, f₀ x ^ 2 := by
    intro i
    have h1 := (hf i).integrable_sq
    have h2 : Integrable (fun x => 2 * (f i x * f₀ x)) (volume.restrict B) :=
      ((hf i).integrable_mul hf₀).const_mul 2
    have h3 := hf₀.integrable_sq
    have e1 : ∫ x in B, (f i x ^ 2 - 2 * (f i x * f₀ x) + f₀ x ^ 2) =
        (∫ x in B, (f i x ^ 2 - 2 * (f i x * f₀ x))) + ∫ x in B, f₀ x ^ 2 :=
      integral_add (h1.sub h2) h3
    have e2 : ∫ x in B, (f i x ^ 2 - 2 * (f i x * f₀ x)) =
        (∫ x in B, f i x ^ 2) - ∫ x in B, 2 * (f i x * f₀ x) := integral_sub h1 h2
    have hpt : ∫ x in B, (f i x - f₀ x) ^ 2 =
        ∫ x in B, (f i x ^ 2 - 2 * (f i x * f₀ x) + f₀ x ^ 2) :=
      integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [← integral_const_mul, ← e2, ← e1, ← hpt]
    exact integral_nonneg fun x => sq_nonneg _
  have hlim : Tendsto (fun i => A - 2 * (∫ x in B, f i x * f₀ x) + ∫ x in B, f₀ x ^ 2) l
      (𝓝 (A - 2 * (∫ x in B, f₀ x ^ 2) + ∫ x in B, f₀ x ^ 2)) :=
    (tendsto_const_nhds.sub (hweak.const_mul 2)).add tendsto_const_nhds
  have hge : 0 ≤ A - 2 * (∫ x in B, f₀ x ^ 2) + ∫ x in B, f₀ x ^ 2 :=
    ge_of_tendsto hlim (Eventually.of_forall fun i => by linarith [hexp i, hA i])
  linarith

end E7
end QSH
