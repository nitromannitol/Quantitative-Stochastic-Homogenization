import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenEllipticBridge
import QuantitativeStochasticHomogenization.Ch08.Sec05.Lemma819Near

/-!
# The weighted time bound of `∇ₓP` near the pole, from (E.8)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.5, plan row M10 (part a). The bridge `GreenEllipticBridge.lean` proves the `DG` clauses of
Theorem 8.16 for `G = ellipticGreenOf P` (`d ≥ 3`) under the explicit hypothesis
`GreenGradientTimeSq DxP y`: `∫_A (∫_0^∞ |∂_iP(t, w, y)| dt)² dw < ∞` on every annulus `A` around
`y`. This file derives it from the Gaussian energy bound (E.8) (`GreenGradientEnergyBound`):

* per time slice, `‖∇ₓP(t, ·, y)‖_{L̲²(B_{√t}(z))} ≲ t^{-d/2-1/2} exp(-α|z - y|²/(4t))`
  (`green_slice_sqrt_energy`, from Lemma 8.2 at a centre and (E.8));
* averaging over the centres `z` (`lintegral_le_ball_average`):
  `∫_A |f|² ≤ |B_r|⁻¹ ∫_{A_r} ∫_{B_r(z)} |f|²`, with `A_r` the annulus enlarged by `r = √t`;
* Cauchy–Schwarz in time with the weight `ω(t) = t^{1/2} + t^{5/4}`
  (`lintegral_sq_le_weight`): `(∫_0^∞ |f|)² ≤ (∫_0^∞ ω⁻¹) ∫_0^∞ ω |f|²`, and Tonelli.

Also: the measurability hypothesis of Theorem 8.15 implies `GreenGradJointMeasurable`
(`greenGradJointMeasurable_of_measurable`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Generic tools -/

/-- **Cauchy–Schwarz with a weight**: `(∫ g)² ≤ (∫ ω⁻¹) ∫ ω g²` when `ω ∈ (0, ∞)` a.e. -/
theorem lintegral_sq_le_weight {α : Type*} [MeasurableSpace α] {μ : Measure α} {g w : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) (hw : AEMeasurable w μ) (hw0 : ∀ᵐ a ∂μ, w a ≠ 0 ∧ w a ≠ ∞) :
    (∫⁻ a, g a ∂μ) ^ 2 ≤ (∫⁻ a, (w a)⁻¹ ∂μ) * ∫⁻ a, w a * g a ^ 2 ∂μ := by
  set F : α → ℝ≥0∞ := fun a => (w a)⁻¹ ^ (1 / 2 : ℝ) with hF
  set G : α → ℝ≥0∞ := fun a => (w a * g a ^ 2) ^ (1 / 2 : ℝ) with hG
  have hFG : (fun a => (F * G) a) =ᵐ[μ] g := by
    filter_upwards [hw0] with a ha
    simp only [Pi.mul_apply, hF, hG]
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
      ENNReal.inv_mul_cancel ha.1 ha.2, one_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hF2 : ∀ a, F a ^ (2 : ℝ) = (w a)⁻¹ := fun a => by
    simp only [hF]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hG2 : ∀ a, G a ^ (2 : ℝ) = w a * g a ^ 2 := fun a => by
    simp only [hG]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hFm : AEMeasurable F μ := hw.inv.pow_const _
  have hGm : AEMeasurable G μ := (hw.mul (hg.pow_const 2)).pow_const _
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hFm hGm
  rw [lintegral_congr_ae hFG] at h
  simp only [hF2, hG2] at h
  calc (∫⁻ a, g a ∂μ) ^ 2
      ≤ ((∫⁻ a, (w a)⁻¹ ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, w a * g a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left' h 2
    _ = _ := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul]
      norm_num

/-- The time weight `ω(t) = t^{1/2} + t^{5/4}`. -/
def timeWeight (t : ℝ) : ℝ := t ^ (1 / 2 : ℝ) + t ^ (5 / 4 : ℝ)

theorem timeWeight_pos {t : ℝ} (ht : 0 < t) : 0 < timeWeight t := by
  unfold timeWeight
  positivity

theorem measurable_timeWeight : Measurable timeWeight := by
  unfold timeWeight
  fun_prop

/-- `∫_0^∞ ω⁻¹ < ∞`: `ω⁻¹ ≤ t^{-1/2}` on `(0, 1]` and `ω⁻¹ ≤ t^{-5/4}` on `(1, ∞)`. -/
theorem lintegral_inv_timeWeight_ne_top :
    ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal (timeWeight t))⁻¹ ≠ ∞ := by
  have hsplit : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := fun t ht => by
    rcases le_or_gt t 1 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  have hinv : ∀ t, 0 < t → (ENNReal.ofReal (timeWeight t))⁻¹ =
      ENNReal.ofReal (timeWeight t)⁻¹ := fun t ht =>
    (ENNReal.ofReal_inv_of_pos (timeWeight_pos ht)).symm
  have h1 : ∫⁻ t in Ioc (0 : ℝ) 1, (ENNReal.ofReal (timeWeight t))⁻¹ ≠ ∞ := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by norm_num : (-1 : ℝ) < -(1 / 2))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
    refine ne_top_of_le_ne_top hi.lintegral_lt_top.ne
      (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
    rw [hinv t ht.1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg ht.1.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos ht.1 _) ?_
    unfold timeWeight
    have : 0 ≤ t ^ (5 / 4 : ℝ) := Real.rpow_nonneg ht.1.le _
    linarith
  have h2 : ∫⁻ t in Ioi (1 : ℝ), (ENNReal.ofReal (timeWeight t))⁻¹ ≠ ∞ := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (-(5 / 4) : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    refine ne_top_of_le_ne_top hi.lintegral_lt_top.ne
      (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [hinv t ht0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg ht0.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos ht0 _) ?_
    unfold timeWeight
    have : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht0.le _
    linarith
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_set hsplit)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (lintegral_union_le _ _ _)

private theorem sq_apply_le_euclideanSq_gt (v : Vec d) (j : Fin d) :
    v j ^ 2 ≤ euclideanSq v := by
  simp only [euclideanSq, dot]
  have := Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg _)
    (Finset.mem_univ j)
  simpa [sq] using this

/-- From the normalized `L²` norm of a vector field on `U` to the `L²` integral of a component:
`∫_U |F_i|² ≤ |U| B²` when `‖F‖_{L̲²(U)} ≤ B`. -/
theorem lintegral_sq_apply_le_of_vectorRms {U : Set (Vec d)} (hUt : volume U ≠ ⊤)
    {F : Vec d → Vec d} (hF : ∀ j, MemLp (fun w => F w j) 2 (volume.restrict U)) {B : ℝ}
    (hB : vectorRms volume U F ≤ B) (i : Fin d) :
    ∫⁻ w in U, ‖F w i‖ₑ ^ 2 ≤ ENNReal.ofReal (volume.real U * B ^ 2) := by
  have hint : Integrable (fun w => euclideanSq (F w)) (volume.restrict U) := by
    have e : (fun w => euclideanSq (F w)) = fun w => ∑ j, (fun w => F w j) w ^ 2 := by
      funext w
      simp [euclideanSq, dot, sq]
    rw [e]
    exact integrable_finsetSum _ fun j _ => (hF j).integrable_sq
  have h0 : 0 ≤ ⨍ w in U, euclideanSq (F w) := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun w => euclideanSq_nonneg _)
  have hrms : ⨍ w in U, euclideanSq (F w) ≤ B ^ 2 := by
    have hv : 0 ≤ vectorRms volume U F := Real.sqrt_nonneg _
    have := pow_le_pow_left₀ hv hB 2
    unfold vectorRms at this
    rwa [Real.sq_sqrt h0] at this
  calc ∫⁻ w in U, ‖F w i‖ₑ ^ 2
      ≤ ∫⁻ w in U, ENNReal.ofReal (euclideanSq (F w)) := lintegral_mono fun w => by
        rw [← enorm_pow, Real.enorm_eq_ofReal_abs, abs_pow, sq_abs]
        exact ENNReal.ofReal_le_ofReal (sq_apply_le_euclideanSq_gt _ i)
    _ = ENNReal.ofReal (∫ w in U, euclideanSq (F w)) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun w => euclideanSq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (volume.real U * B ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hU0 : volume.real U = 0
        · have : volume.restrict U = 0 := by
            rw [Measure.restrict_eq_zero]
            exact (measureReal_eq_zero_iff hUt).1 hU0
          rw [this, integral_zero_measure, hU0, zero_mul]
        · have e : ∫ w in U, euclideanSq (F w) =
              volume.real U * ⨍ w in U, euclideanSq (F w) := by
            rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hU0, one_mul]
          rw [e]
          exact mul_le_mul_of_nonneg_left hrms measureReal_nonneg

private theorem euclideanNorm_add_le_gt (u v : Vec d) :
    euclideanNorm (u + v) ≤ euclideanNorm u + euclideanNorm v :=
  euclideanNorm_add_le u v

private theorem euclideanNorm_sub_comm_gt (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.sub_apply]
  ring

private theorem measurableSet_dist_lt_gt (r : ℝ) :
    MeasurableSet {p : Vec d × Vec d | euclideanNorm (p.2 - p.1) < r} := by
  have hc : Continuous fun p : Vec d × Vec d => euclideanNorm (p.2 - p.1) :=
    Real.continuous_sqrt.comp (continuous_euclideanSq_gb.comp (continuous_snd.sub continuous_fst))
  exact (isOpen_lt hc continuous_const).measurableSet

/-- **Averaging over the centres**: for `r > 0`,
`∫_A g ≤ |B_r|⁻¹ ∫_{A'} ∫_{B_r(z)} g dw dz`, where `A = {δ ≤ |w - y| ≤ M}` and `A'` is the enlarged
annulus `{δ - r ≤ |z - y| ≤ M + r}`. -/
theorem lintegral_le_ball_average {g : Vec d → ℝ≥0∞} (hg : AEMeasurable g volume) (y : Vec d)
    {δ M r : ℝ} (hr : 0 < r) :
    ∫⁻ w in poleAnnulus y δ M, g w ≤ (volume (ball (0 : Vec d) r))⁻¹ *
      ∫⁻ z in poleAnnulus y (δ - r) (M + r), ∫⁻ w in ball z r, g w := by
  set V := volume (ball (0 : Vec d) r) with hV
  have hV0 : V ≠ 0 := volume_ball_ne_zero' 0 hr
  have hVt : V ≠ ∞ := volume_ball_ne_top' 0 r
  have hball : ∀ w : Vec d, ∫⁻ z, (ball w r).indicator 1 z = V := fun w => by
    rw [lintegral_indicator_one (measurableSet_ball' w r), hV, ← preimage_add_right_ball w r,
      measure_preimage_add_right]
  have hsym : ∀ w z : Vec d, (ball w r).indicator (1 : Vec d → ℝ≥0∞) z =
      (ball z r).indicator 1 w := fun w z => by
    by_cases h : z ∈ ball w r
    · have h' : w ∈ ball z r := by
        show euclideanNorm (w - z) < r
        rw [euclideanNorm_sub_comm_gt]
        exact h
      rw [indicator_of_mem h, indicator_of_mem h']
      rfl
    · have h' : w ∉ ball z r := fun h' => h (by
        show euclideanNorm (z - w) < r
        rw [euclideanNorm_sub_comm_gt]
        exact h')
      rw [indicator_of_notMem h, indicator_of_notMem h']
  have hmeas : AEMeasurable (Function.uncurry fun w z => (ball w r).indicator 1 z * g w)
      ((volume.restrict (poleAnnulus y δ M)).prod volume) := by
    have h1 : Measurable (fun p : Vec d × Vec d => (ball p.1 r).indicator (1 : Vec d → ℝ≥0∞) p.2) := by
      have : (fun p : Vec d × Vec d => (ball p.1 r).indicator (1 : Vec d → ℝ≥0∞) p.2) =
          {p : Vec d × Vec d | euclideanNorm (p.2 - p.1) < r}.indicator 1 := by
        funext p
        by_cases h : p.2 ∈ ball p.1 r
        · rw [indicator_of_mem h, indicator_of_mem (show p ∈ {p : Vec d × Vec d |
            euclideanNorm (p.2 - p.1) < r} from h)]
          rfl
        · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ {p : Vec d × Vec d |
            euclideanNorm (p.2 - p.1) < r} from h)]
      rw [this]
      exact measurable_one.indicator (measurableSet_dist_lt_gt r)
    exact h1.aemeasurable.mul ((hg.mono_measure Measure.restrict_le_self).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst)
  have hpt : ∀ z, ∫⁻ w in poleAnnulus y δ M, (ball w r).indicator 1 z * g w ≤
      (poleAnnulus y (δ - r) (M + r)).indicator (fun z => ∫⁻ w in ball z r, g w) z := by
    intro z
    by_cases hz : z ∈ poleAnnulus y (δ - r) (M + r)
    · rw [indicator_of_mem hz, ← lintegral_indicator (measurableSet_ball' z r)]
      refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun w => ?_)
      rw [hsym]
      by_cases hw : w ∈ ball z r
      · rw [indicator_of_mem hw, indicator_of_mem hw, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem hw, indicator_of_notMem hw, zero_mul]
    · rw [indicator_of_notMem hz]
      refine le_of_eq ((setLIntegral_congr_fun (measurableSet_poleAnnulus y δ M)
        fun w hw => ?_).trans (lintegral_zero (μ := volume.restrict (poleAnnulus y δ M))))
      · show (ball w r).indicator 1 z * g w = 0
        rw [hsym]
        have hw' : w ∉ ball z r := by
          intro h
          apply hz
          have h1 : euclideanNorm (w - z) < r := h
          have h2 := euclideanNorm_add_le_gt (w - z) (z - y)
          have h3 := euclideanNorm_add_le_gt (z - w) (w - y)
          rw [show w - z + (z - y) = w - y by abel] at h2
          rw [show z - w + (w - y) = z - y by abel, euclideanNorm_sub_comm_gt z w] at h3
          exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
        rw [indicator_of_notMem hw', zero_mul]
  calc ∫⁻ w in poleAnnulus y δ M, g w
      = ∫⁻ w in poleAnnulus y δ M, V⁻¹ * ((∫⁻ z, (ball w r).indicator 1 z) * g w) :=
        lintegral_congr fun w => by
          rw [hball, ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
    _ = V⁻¹ * ∫⁻ w in poleAnnulus y δ M, ∫⁻ z, (ball w r).indicator 1 z * g w := by
        rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hV0)]
        congr 1
        refine lintegral_congr fun w => ?_
        exact (lintegral_mul_const _ (measurable_one.indicator (measurableSet_ball' w r))).symm
    _ = V⁻¹ * ∫⁻ z, ∫⁻ w in poleAnnulus y δ M, (ball w r).indicator 1 z * g w := by
        rw [lintegral_lintegral_swap hmeas]
    _ ≤ V⁻¹ * ∫⁻ z, (poleAnnulus y (δ - r) (M + r)).indicator
          (fun z => ∫⁻ w in ball z r, g w) z := by
        gcongr with z
        exact hpt z
    _ = _ := by rw [lintegral_indicator (measurableSet_poleAnnulus y _ _)]

/-- **The measurability hypothesis of Theorem 8.15** (`∀ i, Measurable (p ↦ ∂_iP(p.2.2, p.1, p.2.1))`
on `ℝ^d × (ℝ^d × ℝ)`) gives `GreenGradJointMeasurable`, so the two hypotheses can be shared. -/
theorem greenGradJointMeasurable_of_measurable {DxP : ℝ → Vec d → Vec d → Vec d}
    (h : ∀ i, Measurable (fun p : Vec d × (Vec d × ℝ) => DxP p.2.2 p.1 p.2.1 i)) :
    GreenGradJointMeasurable DxP := fun i =>
  ((h i).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
    ).aestronglyMeasurable

/-! ## The time slices -/

/-- The constant of the slice bound `green_slice_sqrt_energy` with `α = α₁/4` and `ε = 1`. -/
def greenSliceConst (d : ℕ) (C₂ K α₁ : ℝ) : ℝ :=
  Real.sqrt ((16 * d + 1) ^ d) * (4 * C₂ * (K * envelopeConst d (α₁ / 4) 1))

theorem greenSliceConst_nonneg {C₂ K α₁ : ℝ} (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) :
    0 ≤ greenSliceConst d C₂ K α₁ := by
  unfold greenSliceConst envelopeConst
  positivity

/-- `ω(t) (L t^{-d/2} E / √t)² = L² E² (t^{-d-1/2} + t^{-d+1/4})`. -/
theorem timeWeight_mul_sq_eq {t : ℝ} (ht : 0 < t) (L E : ℝ) :
    timeWeight t * (L * (t ^ (-(d : ℝ) / 2) * E) / Real.sqrt t) ^ 2 =
      L ^ 2 * E ^ 2 * (t ^ (-(d : ℝ) - 1 / 2) + t ^ (-(d : ℝ) + 1 / 4)) := by
  have h1 : (t ^ (-(d : ℝ) / 2)) ^ 2 = t ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have h3 : t ^ (-(d : ℝ) - 1 / 2) = t ^ (1 / 2 : ℝ) * t ^ (-(d : ℝ)) / t := by
    rw [mul_div_assoc, ← Real.rpow_sub_one ht.ne', ← Real.rpow_add ht]
    congr 1
    ring
  have h4 : t ^ (-(d : ℝ) + 1 / 4) = t ^ (5 / 4 : ℝ) * t ^ (-(d : ℝ)) / t := by
    rw [mul_div_assoc, ← Real.rpow_sub_one ht.ne', ← Real.rpow_add ht]
    congr 1
    ring
  rw [h3, h4, div_pow, mul_pow, mul_pow, h1, h2]
  unfold timeWeight
  ring

section Slices

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}

/-- **One time slice on the annulus**: `∫_A |∂_iP(t, ·, y)|² ≤ |A_{√t}| (L t^{-d/2} e^{-αm²/(4t)}/√t)²`
with `α = α₁/4`, where `A_{√t}` is the annulus enlarged by `√t` and `m ≤ |z - y|` on it; from
averaging over the centres and `green_slice_sqrt_energy_of_weakGradient` on `B_{√t}(z)`. Only the
weak gradients of the slices `P(t, ·, y)` are used. -/
theorem lintegral_greenDxP_sq_poleAnnulus_le_of_weakGradient (hd : 0 < d) {C₂ K α₁ : ℝ}
    (h82 : CentredLemma82 d Λ C₂) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα₁ : 0 < α₁)
    (hP : IsParabolicGreenFunction a P DxP DyP)
    (hRx : ∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hE8 : GreenGradientEnergyBound DxP DyP α₁ K) {y : Vec d} {δ M t m : ℝ} (ht : 0 < t)
    (hm : 0 ≤ m)
    (hmA : ∀ z ∈ poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t), m ≤ euclideanNorm (z - y))
    (i : Fin d) :
    ∫⁻ w in poleAnnulus y δ M, ‖DxP t w y i‖ₑ ^ 2 ≤
      volume (poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t)) *
        ENNReal.ofReal ((greenSliceConst d C₂ K α₁ * (t ^ (-(d : ℝ) / 2) *
          Real.exp (-(α₁ / 4 * m ^ 2) / (4 * t))) / Real.sqrt t) ^ 2) := by
  set L := greenSliceConst d C₂ K α₁ with hLdef
  have hL : 0 ≤ L := greenSliceConst_nonneg hC₂ hK
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set V := volume (ball (0 : Vec d) (Real.sqrt t)) with hV
  have hV0 : V ≠ 0 := volume_ball_ne_zero' 0 hr
  have hVt : V ≠ ∞ := volume_ball_ne_top' 0 _
  have hVz : ∀ z : Vec d, volume (ball z (Real.sqrt t)) = V := fun z => by
    rw [hV, ← preimage_add_right_ball z, measure_preimage_add_right]
  set Bm := L * (t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ / 4 * m ^ 2) / (4 * t))) / Real.sqrt t
    with hBm
  have hg : AEMeasurable (fun w => ‖DxP t w y i‖ₑ ^ 2) volume := by
    have h := ((hRx t y ht) i).2.1.aestronglyMeasurable
    rw [Measure.restrict_univ] at h
    exact h.enorm.pow_const 2
  have hball : ∀ z ∈ poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t),
      ∫⁻ w in ball z (Real.sqrt t), ‖DxP t w y i‖ₑ ^ 2 ≤ V * ENNReal.ofReal (Bm ^ 2) := by
    intro z hz
    have hs := green_slice_sqrt_energy_of_weakGradient (x := z) (y := y) hd h82 hC₂ hK
      (by positivity : 0 ≤ α₁ / 4) one_pos (by nlinarith) hP hRx hE8 ht
    have hzm : euclideanSq (z - y) ≥ m ^ 2 := by
      have h1 := hmA z hz
      have h2 : euclideanNorm (z - y) ^ 2 = euclideanSq (z - y) := Real.sq_sqrt (euclideanSq_nonneg _)
      rw [← h2]
      exact pow_le_pow_left₀ hm h1 2
    have hle : Real.sqrt ((16 * d + 1) ^ d) * (4 * C₂ * (K * envelopeConst d (α₁ / 4) 1 *
        (t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ / 4 * euclideanSq (z - y)) / (4 * t)))) /
          Real.sqrt t) ≤ Bm := by
      have e : Real.sqrt ((16 * d + 1) ^ d) * (4 * C₂ * (K * envelopeConst d (α₁ / 4) 1 *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ / 4 * euclideanSq (z - y)) / (4 * t)))) /
            Real.sqrt t) = L * (t ^ (-(d : ℝ) / 2) *
              Real.exp (-(α₁ / 4 * euclideanSq (z - y)) / (4 * t))) / Real.sqrt t := by
        rw [hLdef, greenSliceConst]
        ring
      rw [e, hBm]
      gcongr
    have h := lintegral_sq_apply_le_of_vectorRms (volume_ball_ne_top' z _) hs.1 (hs.2.trans hle) i
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, hVz, ENNReal.ofReal_toReal hVt]
  calc ∫⁻ w in poleAnnulus y δ M, ‖DxP t w y i‖ₑ ^ 2
      ≤ V⁻¹ * ∫⁻ z in poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t),
          ∫⁻ w in ball z (Real.sqrt t), ‖DxP t w y i‖ₑ ^ 2 := lintegral_le_ball_average hg y hr
    _ ≤ V⁻¹ * ∫⁻ z in poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t),
          V * ENNReal.ofReal (Bm ^ 2) := by
        exact mul_le_mul_right (setLIntegral_mono' (measurableSet_poleAnnulus _ _ _) hball) _
    _ = _ := by
        rw [setLIntegral_const, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul,
          mul_comm]

/-- **One time slice on the annulus** (`lintegral_greenDxP_sq_poleAnnulus_le_of_weakGradient` with
the slice gradients of `IsParabolicGreenRegular`). -/
theorem lintegral_greenDxP_sq_poleAnnulus_le (hd : 0 < d) {C₂ K α₁ : ℝ}
    (h82 : CentredLemma82 d Λ C₂) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα₁ : 0 < α₁)
    (hP : IsParabolicGreenFunction a P DxP DyP) (hR : IsParabolicGreenRegular a P DxP DyP DDP)
    (hE8 : GreenGradientEnergyBound DxP DyP α₁ K) {y : Vec d} {δ M t m : ℝ} (ht : 0 < t)
    (hm : 0 ≤ m)
    (hmA : ∀ z ∈ poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t), m ≤ euclideanNorm (z - y))
    (i : Fin d) :
    ∫⁻ w in poleAnnulus y δ M, ‖DxP t w y i‖ₑ ^ 2 ≤
      volume (poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t)) *
        ENNReal.ofReal ((greenSliceConst d C₂ K α₁ * (t ^ (-(d : ℝ) / 2) *
          Real.exp (-(α₁ / 4 * m ^ 2) / (4 * t))) / Real.sqrt t) ^ 2) :=
  lintegral_greenDxP_sq_poleAnnulus_le_of_weakGradient hd h82 hC₂ hK hα₁ hP
    (fun t y ht => hR.1 t y ht) hE8 ht hm hmA i

end Slices

/-! ## `GreenGradientTimeSq` from (E.8) -/

section TimeSq

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}

/-- **The weighted time bound of `∇ₓP` near the pole, from (E.8)** (`d ≥ 3`):
`∫_A (∫_0^∞ |∂_iP(t, w, y)| dt)² dw < ∞` on every annulus `A = {δ ≤ |w - y| ≤ M}`, `δ > 0`.
Route: Cauchy–Schwarz in time with the weight `ω(t) = t^{1/2} + t^{5/4}` and Tonelli reduce it to
`∫_0^∞ ω(t) ∫_A |∂_iP(t)|² dt < ∞`; the slice integral is at most
`|A_{√t}| L² t^{-d-1} e^{-α₁ δ²/(32 t)}` for `t ≤ δ²/4` and `|A_{√t}| L² t^{-d-1}` with
`|A_{√t}| ≲ t^{d/2}` for `t > δ²/4` (`lintegral_greenDxP_sq_poleAnnulus_le`), and
`ω(t) t^{-d/2-1}` is integrable at `∞` for `d ≥ 3`. -/
theorem greenGradientTimeSq_of_energyBound (hd : 2 < d) {K α₁ : ℝ} (hK : 0 ≤ K) (hα₁ : 0 < α₁)
    (hP : IsParabolicGreenFunction a P DxP DyP) (hR : IsParabolicGreenRegular a P DxP DyP DDP)
    (hE8 : GreenGradientEnergyBound DxP DyP α₁ K) (y : Vec d) : GreenGradientTimeSq DxP y := by
  intro δ M hδ i
  have hd0 : 0 < d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2_at d Λ
  set L := greenSliceConst d C₂ K α₁ with hLdef
  have hL : 0 ≤ L := greenSliceConst_nonneg hC₂.le hK
  set H : ℝ → ℝ≥0∞ := fun t => ∫⁻ w in poleAnnulus y δ M, ‖DxP t w y i‖ₑ ^ 2 with hH
  set τ := δ ^ 2 / 4 with hτ
  have hτ0 : 0 < τ := by positivity
  set c := α₁ * δ ^ 2 / 32 with hc
  have hc0 : 0 < c := by positivity
  -- small times
  have hsmall : ∀ t ∈ Ioc 0 τ, ENNReal.ofReal (timeWeight t) * H t ≤
      volume (ball y (M + δ / 2 + 1)) * ENNReal.ofReal (L ^ 2) *
        (ENNReal.ofReal (t ^ (-(d : ℝ) - 1 / 2) * Real.exp (-c / t)) +
          ENNReal.ofReal (t ^ (-(d : ℝ) + 1 / 4) * Real.exp (-c / t))) := by
    intro t ht
    have hst : Real.sqrt t ≤ δ / 2 := by
      rw [show δ / 2 = Real.sqrt ((δ / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by have := ht.2; rw [hτ] at this; nlinarith)
    have h := lintegral_greenDxP_sq_poleAnnulus_le hd0 h82 hC₂.le hK hα₁ hP hR hE8 ht.1
      (y := y) (M := M) (δ := δ) (m := δ / 2) (by positivity) (fun z hz => by linarith [hz.1]) i
    have hvol : volume (poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t)) ≤
        volume (ball y (M + δ / 2 + 1)) :=
      measure_mono fun z hz => (show euclideanNorm (z - y) < M + δ / 2 + 1 by linarith [hz.2])
    have hE : Real.exp (-(α₁ / 4 * (δ / 2) ^ 2) / (4 * t)) ^ 2 = Real.exp (-c / t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [hc]
      field_simp
      ring
    calc ENNReal.ofReal (timeWeight t) * H t
        ≤ ENNReal.ofReal (timeWeight t) * (volume (ball y (M + δ / 2 + 1)) *
            ENNReal.ofReal ((L * (t ^ (-(d : ℝ) / 2) *
              Real.exp (-(α₁ / 4 * (δ / 2) ^ 2) / (4 * t))) / Real.sqrt t) ^ 2)) := by
          gcongr
          exact h.trans (by gcongr)
      _ = volume (ball y (M + δ / 2 + 1)) * ENNReal.ofReal (timeWeight t * (L * (t ^ (-(d : ℝ) / 2) *
              Real.exp (-(α₁ / 4 * (δ / 2) ^ 2) / (4 * t))) / Real.sqrt t) ^ 2) := by
          rw [ENNReal.ofReal_mul (timeWeight_pos ht.1).le]
          ring
      _ = volume (ball y (M + δ / 2 + 1)) * ENNReal.ofReal (L ^ 2 *
            (t ^ (-(d : ℝ) - 1 / 2) * Real.exp (-c / t) +
              t ^ (-(d : ℝ) + 1 / 4) * Real.exp (-c / t))) := by
          rw [timeWeight_mul_sq_eq ht.1, hE]
          congr 2
          ring
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (sq_nonneg L), mul_assoc]
          gcongr
          exact ENNReal.ofReal_add_le
  -- large times
  set κ := 2 * (|M| + 1) / δ + 1 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hlarge : ∀ t ∈ Ioi τ, ENNReal.ofReal (timeWeight t) * H t ≤
      volume (ball (0 : Vec d) 1) * ENNReal.ofReal (κ ^ d * L ^ 2) *
        (ENNReal.ofReal (t ^ (-(d : ℝ) / 2 - 1 / 2)) +
          ENNReal.ofReal (t ^ (-(d : ℝ) / 2 + 1 / 4))) := by
    intro t ht
    have ht0 : 0 < t := lt_trans hτ0 ht
    have hst : δ / 2 ≤ Real.sqrt t := by
      rw [show δ / 2 = Real.sqrt ((δ / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by have := le_of_lt (show τ < t from ht); rw [hτ] at this; nlinarith)
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have h := lintegral_greenDxP_sq_poleAnnulus_le hd0 h82 hC₂.le hK hα₁ hP hR hE8 ht0
      (y := y) (M := M) (δ := δ) (m := 0) le_rfl (fun z _ => Real.sqrt_nonneg _) i
    have hrad : |M| + Real.sqrt t + 1 ≤ κ * Real.sqrt t := by
      have h2 : 1 ≤ 2 * Real.sqrt t / δ := by rw [le_div_iff₀ hδ]; linarith
      have e : κ * Real.sqrt t = (|M| + 1) * (2 * Real.sqrt t / δ) + Real.sqrt t := by
        rw [hκ]
        field_simp
      rw [e]
      nlinarith [abs_nonneg M]
    have hvol : volume (poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t)) ≤
        ENNReal.ofReal (κ ^ d * t ^ ((d : ℝ) / 2)) * volume (ball (0 : Vec d) 1) := by
      have hpos : 0 < |M| + Real.sqrt t + 1 := by positivity
      calc volume (poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t))
          ≤ volume (ball y (|M| + Real.sqrt t + 1)) :=
            measure_mono fun z hz => (show euclideanNorm (z - y) < |M| + Real.sqrt t + 1 by
              linarith [hz.2, le_abs_self M])
        _ = ENNReal.ofReal ((|M| + Real.sqrt t + 1) ^ d) * volume (ball (0 : Vec d) 1) :=
            volume_ball_eq_ofReal_pow_mul y hpos
        _ ≤ _ := by
            gcongr
            calc (|M| + Real.sqrt t + 1) ^ d ≤ (κ * Real.sqrt t) ^ d :=
                  pow_le_pow_left₀ hpos.le hrad d
              _ = κ ^ d * t ^ ((d : ℝ) / 2) := by
                  rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)),
                    ← Real.rpow_mul ht0.le]
                  congr 2
                  ring
    have h0 : Real.exp (-(α₁ / 4 * (0 : ℝ) ^ 2) / (4 * t)) = 1 := by simp
    rw [h0, mul_one] at h
    have hpow1 : t ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) - 1 / 2) = t ^ (-(d : ℝ) / 2 - 1 / 2) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    have hpow2 : t ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) + 1 / 4) = t ^ (-(d : ℝ) / 2 + 1 / 4) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    calc ENNReal.ofReal (timeWeight t) * H t
        ≤ ENNReal.ofReal (timeWeight t) * (ENNReal.ofReal (κ ^ d * t ^ ((d : ℝ) / 2)) *
            volume (ball (0 : Vec d) 1) *
            ENNReal.ofReal ((L * t ^ (-(d : ℝ) / 2) / Real.sqrt t) ^ 2)) := by
          gcongr
          exact h.trans (by gcongr)
      _ = volume (ball (0 : Vec d) 1) * ENNReal.ofReal (κ ^ d * t ^ ((d : ℝ) / 2) *
            (timeWeight t * (L * (t ^ (-(d : ℝ) / 2) * 1) / Real.sqrt t) ^ 2)) := by
          rw [mul_one, ENNReal.ofReal_mul (q := timeWeight t *
              (L * t ^ (-(d : ℝ) / 2) / Real.sqrt t) ^ 2)
              (mul_nonneg (pow_nonneg hκ0 d) (Real.rpow_nonneg ht0.le _)),
            ENNReal.ofReal_mul (q := (L * t ^ (-(d : ℝ) / 2) / Real.sqrt t) ^ 2)
              (timeWeight_pos ht0).le]
          ring
      _ = volume (ball (0 : Vec d) 1) * ENNReal.ofReal (κ ^ d * L ^ 2 *
            (t ^ (-(d : ℝ) / 2 - 1 / 2) + t ^ (-(d : ℝ) / 2 + 1 / 4))) := by
          rw [timeWeight_mul_sq_eq ht0, ← hpow1, ← hpow2]
          congr 2
          ring
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
          gcongr
          exact ENNReal.ofReal_add_le
  -- the time integral of `ω H`
  have hfin : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (timeWeight t) * H t ≠ ∞ := by
    rw [← Ioc_union_Ioi_eq_Ioi hτ0.le]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (lintegral_union_le _ _ _)
    · refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hsmall)
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (volume_ball_ne_top' y _)
        ENNReal.ofReal_ne_top)]
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (volume_ball_ne_top' y _)
        ENNReal.ofReal_ne_top) ?_
      rw [lintegral_add_left (by fun_prop)]
      refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
      · exact ne_top_of_le_ne_top (lintegral_rpow_mul_exp_neg_div_ne_top (by linarith) hc0)
          (lintegral_mono_set Ioc_subset_Ioi_self)
      · exact ne_top_of_le_ne_top (lintegral_rpow_mul_exp_neg_div_ne_top (by linarith) hc0)
          (lintegral_mono_set Ioc_subset_Ioi_self)
    · refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioi hlarge)
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (volume_ball_ne_top' 0 _)
        ENNReal.ofReal_ne_top)]
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (volume_ball_ne_top' 0 _)
        ENNReal.ofReal_ne_top) ?_
      rw [lintegral_add_left (by fun_prop)]
      refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
      · exact (integrableOn_Ioi_rpow_of_lt (by linarith) hτ0).lintegral_lt_top.ne
      · exact (integrableOn_Ioi_rpow_of_lt (by linarith) hτ0).lintegral_lt_top.ne
  -- Cauchy–Schwarz in time and Tonelli
  have hmeas := aestronglyMeasurable_greenDxP_prod hP y (poleAnnulus y δ M) i
  have hsec : ∀ᵐ w ∂(volume.restrict (poleAnnulus y δ M)),
      AEMeasurable (fun t => ‖DxP t w y i‖ₑ) (volume.restrict (Ioi (0 : ℝ))) :=
    hmeas.prodMk_left.mono fun w hw => hw.enorm
  have hω : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (timeWeight t) ≠ 0 ∧ ENNReal.ofReal (timeWeight t) ≠ ∞ :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      ⟨(ENNReal.ofReal_pos.2 (timeWeight_pos ht)).ne', ENNReal.ofReal_ne_top⟩)
  set W := ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal (timeWeight t))⁻¹ with hW
  have hWt : W ≠ ∞ := lintegral_inv_timeWeight_ne_top
  have hswap : AEMeasurable (Function.uncurry fun (w : Vec d) (t : ℝ) =>
      ENNReal.ofReal (timeWeight t) * ‖DxP t w y i‖ₑ ^ 2)
      ((volume.restrict (poleAnnulus y δ M)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (measurable_timeWeight.ennreal_ofReal.comp measurable_snd).aemeasurable.mul
      (hmeas.enorm.pow_const 2)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hWt hfin) ?_
  calc ∫⁻ w in poleAnnulus y δ M, (∫⁻ t in Ioi (0 : ℝ), ‖DxP t w y i‖ₑ) ^ 2
      ≤ ∫⁻ w in poleAnnulus y δ M, W * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (timeWeight t) * ‖DxP t w y i‖ₑ ^ 2 :=
        lintegral_mono_ae (hsec.mono fun w hw => lintegral_sq_le_weight hw
          measurable_timeWeight.ennreal_ofReal.aemeasurable hω)
    _ = W * ∫⁻ w in poleAnnulus y δ M, ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (timeWeight t) * ‖DxP t w y i‖ₑ ^ 2 := lintegral_const_mul' _ _ hWt
    _ = W * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ w in poleAnnulus y δ M,
          ENNReal.ofReal (timeWeight t) * ‖DxP t w y i‖ₑ ^ 2 := by
        rw [lintegral_lintegral_swap hswap]
    _ = W * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (timeWeight t) * H t := by
        congr 1
        refine lintegral_congr fun t => ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **The `DG` clause of Theorem 8.16 for `G = ellipticGreenOf P`** (`d ≥ 3`), with `DG = ∫_0^∞ ∇ₓP dt`
(`greenGradOf`): for every pole `y`, the weak gradient of `G(·, y)` on `ℝ^d \ {y}` is `DG(·, y)`,
`∇·(a DG(·, y)) = 0` weakly there, and `DG(·, y) ∈ L²(B_R(x))` for `R < |x - y|`. The hypotheses
are those of Theorem 8.16 on `P` (with the Nash–Aronson bound (8.47)) and (E.8). -/
theorem greenGradOf_theorem_8_16_clause (hd : 2 < d) {α K α₁ K₁ : ℝ}
    (hP : IsParabolicGreenFunction a P DxP DyP) (hR : IsParabolicGreenRegular a P DxP DyP DDP)
    (hNA : NashAronsonUpperBound P α K) (hK : 0 ≤ K) (hα : 0 < α)
    (hE8 : GreenGradientEnergyBound DxP DyP α₁ K₁) (hK₁ : 0 ≤ K₁) (hα₁ : 0 < α₁) :
    ∀ y, HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf P x y) (fun x => greenGradOf DxP x y) ∧
      HasWeakDivergence {y}ᶜ (fun x => (a x).mulVec (greenGradOf DxP x y)) (fun _ => 0) ∧
      ∀ (x : Vec d) (R : ℝ), R < euclideanNorm (x - y) →
        ∀ i : Fin d, MemLp (fun x' => greenGradOf DxP x' y i) 2 (volume.restrict (ball x R)) := by
  intro y
  have hT := greenGradientTimeSq_of_energyBound hd hK₁ hα₁ hP hR hE8 y
  exact ⟨hasWeakGradient_ellipticGreenOf hd hP hR hNA hK hα hT,
    hasWeakDivergence_greenGradOf (by omega) hP hNA hK hα hT,
    fun x R hxR i => memLp_greenGradOf_ball hP hT hxR i⟩

end TimeSq

end QSH
