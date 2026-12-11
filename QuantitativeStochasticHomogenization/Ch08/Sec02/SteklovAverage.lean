import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersEnergySteklov
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Section 8.2, (8.17): backward Steklov averages in time

Armstrong–Kuusi–Mourrat, Section 8.2, the global Meyers estimate (8.17) (AKM 19150-19162).
Filled gap: (8.17) is cited; the energy inequality up to the parabolic boundary is proved by
Steklov averaging (RULING-8-2 item 7, step 4 of the route in `GlobalMeyersEnergy.lean`). This file
is the analysis of the averages, with no equation.

The backward Steklov average of `f : ℝ → ℝ` is `f_h(t) = h⁻¹ ∫_0^h f(t - σ) dσ` (`steklovAvg`).

* `lintegral_steklovAvg_sq_le`, `eLpNorm_steklovAvg_le`: `‖f_h‖_{L²(ℝ)} ≤ ‖f‖_{L²(ℝ)}`, from
  `(⨍ u)² ≤ ⨍ u²` and the translation invariance of the Lebesgue measure;
* `tendsto_eLpNorm_steklovAvg_sub_of_continuous`: `f_h → f` in `L²(ℝ)` for `f` continuous with
  compact support (uniform continuity);
* `tendsto_eLpNorm_steklovAvg_sub`: `f_h → f` in `L²(ℝ)` for every `f ∈ L²(ℝ)` (density of the
  continuous functions with compact support);
* `tendsto_eLpNorm_steklovAvgST_sub`: the same for the average in the second variable of
  `g ∈ L²(μ ⊗ dt)`, slice by slice and dominated convergence in the first variable.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- The backward Steklov average `f_h(t) = h⁻¹ ∫_0^h f(t - σ) dσ`. -/
def steklovAvg (h : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  h⁻¹ * ∫ σ in Ioc 0 h, f (t - σ)

/-! ## Norms in `L²` as integrals -/

/-- `‖F‖_{L²(μ)} = (∫ F²)^{1/2}`, as an extended real. -/
theorem eLpNorm_two_rpow_eq_stk {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}
    (hF : AEStronglyMeasurable F μ) :
    eLpNorm F 2 μ = (∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF,
    ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- `‖F‖²_{L²(μ)} = ∫ F²`, as an extended real. -/
theorem eLpNorm_two_sq_eq_stk {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}
    (hF : AEStronglyMeasurable F μ) :
    eLpNorm F 2 μ ^ 2 = ∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂μ := by
  rw [eLpNorm_two_rpow_eq_stk hF, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `(a - b)² ≤ 2a² + 2b²`, as extended reals. -/
theorem ofReal_sq_sub_le_stk (a b : ℝ) :
    ENNReal.ofReal ((a - b) ^ 2) ≤ 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
  have h : (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a + b)]
  calc ENNReal.ofReal ((a - b) ^ 2) ≤ ENNReal.ofReal (2 * a ^ 2 + 2 * b ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- A sequence of extended reals with `x_n ≤ c ε` eventually, for every `ε > 0`, tends to `0`. -/
theorem tendsto_zero_of_eventually_le_ofReal_stk {x : ℕ → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, x n ≤ ENNReal.ofReal (c * ε)) : Tendsto x atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  rcases eq_or_ne e ⊤ with rfl | het
  · exact Eventually.of_forall fun _ => le_top
  have he' : 0 < e.toReal := ENNReal.toReal_pos he.ne' het
  filter_upwards [h (e.toReal / (c + 1)) (by positivity)] with n hn
  refine hn.trans ((ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_toReal het).le)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-! ## The average of one function -/

theorem memLp_comp_sub_stk {f : ℝ → ℝ} (hf : MemLp f 2 volume) (t : ℝ) :
    MemLp (fun σ => f (t - σ)) 2 volume := by
  have hmp : MeasurePreserving (fun σ : ℝ => -σ + t) volume volume :=
    (measurePreserving_add_right volume t).comp (Measure.measurePreserving_neg volume)
  have e : (fun σ => f (t - σ)) = f ∘ fun σ : ℝ => -σ + t := funext fun σ => by
    simp only [Function.comp_apply, neg_add_eq_sub]
  rw [e]
  exact hf.comp_measurePreserving hmp

theorem integrableOn_comp_sub_stk {f : ℝ → ℝ} (hf : MemLp f 2 volume) (t h : ℝ) :
    IntegrableOn (fun σ => f (t - σ)) (Ioc 0 h) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) h)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  exact ((memLp_comp_sub_stk hf t).restrict (Ioc 0 h)).integrable one_le_two

theorem integrableOn_sq_comp_sub_stk {f : ℝ → ℝ} (hf : MemLp f 2 volume) (t h : ℝ) :
    IntegrableOn (fun σ => f (t - σ) ^ 2) (Ioc 0 h) :=
  (memLp_comp_sub_stk hf t).integrable_sq.integrableOn

theorem measureReal_Ioc_zero_stk {h : ℝ} (hh : 0 ≤ h) : volume.real (Ioc (0 : ℝ) h) = h := by
  rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hh]

/-- `f_h` is linear in `f`. -/
theorem steklovAvg_sub {f g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h t : ℝ) :
    steklovAvg h (fun τ => f τ - g τ) t = steklovAvg h f t - steklovAvg h g t := by
  simp only [steklovAvg]
  rw [integral_sub (integrableOn_comp_sub_stk hf t h) (integrableOn_comp_sub_stk hg t h), mul_sub]

/-- `∫_{t-h}^t f = h f_h(t)`. -/
theorem setIntegral_Ioc_eq_mul_steklovAvg {f : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∫ τ in Ioc (t - h) t, f τ = h * steklovAvg h f t := by
  unfold steklovAvg
  rw [mul_inv_cancel_left₀ hh.ne', ← intervalIntegral.integral_of_le (by linarith : t - h ≤ t),
    ← intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_comp_sub_left f t, sub_zero]

theorem stronglyMeasurable_steklovAvg {f : ℝ → ℝ} (hfm : StronglyMeasurable f) (h : ℝ) :
    StronglyMeasurable (steklovAvg h f) := by
  have h1 : StronglyMeasurable (fun p : ℝ × ℝ => f (p.1 - p.2)) :=
    hfm.comp_measurable (measurable_fst.sub measurable_snd)
  exact (h1.integral_prod_right' (ν := volume.restrict (Ioc 0 h))).const_mul h⁻¹

/-- `(∫_A u)² ≤ |A| ∫_A u²`: the variance `∫_A (|A| u - ∫_A u)²` is nonnegative. -/
theorem sq_setIntegral_le_stk {A : Set ℝ} (hA : volume A ≠ ⊤) (hA0 : 0 < volume.real A)
    {u : ℝ → ℝ} (hu : IntegrableOn u A) (hu2 : IntegrableOn (fun σ => u σ ^ 2) A) :
    (∫ σ in A, u σ) ^ 2 ≤ volume.real A * ∫ σ in A, u σ ^ 2 := by
  have hI : 0 ≤ ∫ σ in A, (volume.real A * u σ - ∫ τ in A, u τ) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have e : ∫ σ in A, (volume.real A * u σ - ∫ τ in A, u τ) ^ 2 =
      volume.real A ^ 2 * (∫ σ in A, u σ ^ 2) - volume.real A * (∫ σ in A, u σ) ^ 2 := by
    have h1 : (fun σ => (volume.real A * u σ - ∫ τ in A, u τ) ^ 2) = fun σ =>
        (volume.real A ^ 2 * u σ ^ 2 - 2 * volume.real A * (∫ τ in A, u τ) * u σ) +
          (∫ τ in A, u τ) ^ 2 := by
      funext σ; ring
    have hc : IntegrableOn (fun _ : ℝ => (∫ τ in A, u τ) ^ 2) A := integrableOn_const hA
    have i1 : IntegrableOn (fun σ => volume.real A ^ 2 * u σ ^ 2) A := hu2.const_mul _
    have i2 : IntegrableOn (fun σ => 2 * volume.real A * (∫ τ in A, u τ) * u σ) A :=
      hu.const_mul _
    have i12 : IntegrableOn (fun σ => volume.real A ^ 2 * u σ ^ 2 -
        2 * volume.real A * (∫ τ in A, u τ) * u σ) A := i1.sub i2
    rw [h1, integral_add i12 hc, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      setIntegral_const, smul_eq_mul]
    ring
  rw [e] at hI
  nlinarith

/-- `f_h(t)² ≤ h⁻¹ ∫_0^h f(t - σ)² dσ`. -/
theorem steklovAvg_sq_le {f : ℝ → ℝ} (hf : MemLp f 2 volume) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    steklovAvg h f t ^ 2 ≤ h⁻¹ * ∫ σ in Ioc 0 h, f (t - σ) ^ 2 := by
  have hA := measureReal_Ioc_zero_stk hh.le
  have key := sq_setIntegral_le_stk (A := Ioc 0 h) measure_Ioc_lt_top.ne (by rw [hA]; exact hh)
    (integrableOn_comp_sub_stk hf t h) (integrableOn_sq_comp_sub_stk hf t h)
  rw [hA] at key
  unfold steklovAvg
  rw [mul_pow, inv_pow]
  calc (h ^ 2)⁻¹ * (∫ σ in Ioc 0 h, f (t - σ)) ^ 2
      ≤ (h ^ 2)⁻¹ * (h * ∫ σ in Ioc 0 h, f (t - σ) ^ 2) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = h⁻¹ * ∫ σ in Ioc 0 h, f (t - σ) ^ 2 := by
        rw [pow_two, mul_inv, mul_assoc, inv_mul_cancel_left₀ hh.ne']

/-- **Jensen for the Steklov average**: `∫ f_h² ≤ ∫ f²`. -/
theorem lintegral_steklovAvg_sq_le {f : ℝ → ℝ} (hfm : StronglyMeasurable f)
    (hf : MemLp f 2 volume) {h : ℝ} (hh : 0 < h) :
    ∫⁻ t, ENNReal.ofReal (steklovAvg h f t ^ 2) ≤ ∫⁻ t, ENNReal.ofReal (f t ^ 2) := by
  have hmeas : AEMeasurable (Function.uncurry fun (t σ : ℝ) => ENNReal.ofReal (f (t - σ) ^ 2))
      (volume.prod (volume.restrict (Ioc 0 h))) :=
    ((hfm.measurable.comp (measurable_fst.sub measurable_snd)).pow_const 2).ennreal_ofReal
      |>.aemeasurable
  calc ∫⁻ t, ENNReal.ofReal (steklovAvg h f t ^ 2)
      ≤ ∫⁻ t, ENNReal.ofReal h⁻¹ * ∫⁻ σ in Ioc 0 h, ENNReal.ofReal (f (t - σ) ^ 2) := by
        refine lintegral_mono fun t => ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_sq_comp_sub_stk hf t h)
          (Eventually.of_forall fun _ => sq_nonneg _), ← ENNReal.ofReal_mul (inv_nonneg.2 hh.le)]
        exact ENNReal.ofReal_le_ofReal (steklovAvg_sq_le hf hh t)
    _ = ENNReal.ofReal h⁻¹ * ∫⁻ σ in Ioc 0 h, ∫⁻ t, ENNReal.ofReal (f (t - σ) ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hmeas]
    _ = ENNReal.ofReal h⁻¹ * ∫⁻ σ in Ioc 0 h, ∫⁻ t, ENNReal.ofReal (f t ^ 2) := by
        congr 1
        exact lintegral_congr fun σ =>
          lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (f t ^ 2)) σ
    _ = ∫⁻ t, ENNReal.ofReal (f t ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm _ (ENNReal.ofReal h),
          ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hh.le), inv_mul_cancel₀ hh.ne',
          ENNReal.ofReal_one, one_mul]

/-- `‖f_h‖_{L²(ℝ)} ≤ ‖f‖_{L²(ℝ)}`. -/
theorem eLpNorm_steklovAvg_le {f : ℝ → ℝ} (hfm : StronglyMeasurable f) (hf : MemLp f 2 volume)
    {h : ℝ} (hh : 0 < h) : eLpNorm (steklovAvg h f) 2 volume ≤ eLpNorm f 2 volume := by
  rw [eLpNorm_two_rpow_eq_stk (stronglyMeasurable_steklovAvg hfm h).aestronglyMeasurable,
    eLpNorm_two_rpow_eq_stk hfm.aestronglyMeasurable]
  exact ENNReal.rpow_le_rpow (lintegral_steklovAvg_sq_le hfm hf hh) (by norm_num)

/-! ## Convergence in `L²(ℝ)` -/

/-- For `φ` continuous with compact support, `φ_h → φ` in `L²(ℝ)` as `h → 0⁺`. -/
theorem tendsto_eLpNorm_steklovAvg_sub_of_continuous {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {hs : ℕ → ℝ} (hs0 : ∀ n, 0 < hs n)
    (hlim : Tendsto hs atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun t => steklovAvg (hs n) φ t - φ t) 2 volume) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hR
  have hR' : tsupport φ ⊆ Icc (-|R|) |R| :=
    hR.trans (Icc_subset_Icc (neg_le_neg (le_abs_self R)) (le_abs_self R))
  have hzero : ∀ t, t ∉ Icc (-|R|) |R| → φ t = 0 := fun t ht =>
    image_eq_zero_of_notMem_tsupport fun h => ht (hR' h)
  have hu := hφc.uniformContinuous_of_continuous hφ
  refine tendsto_zero_of_eventually_le_ofReal_stk (c := (2 * |R| + 1) ^ ((2 : ℝ)⁻¹))
    (Real.rpow_nonneg (by positivity) _) fun ε hε => ?_
  obtain ⟨δ, hδ, hδφ⟩ := Metric.uniformContinuous_iff.1 hu ε hε
  filter_upwards [(tendsto_order.1 hlim).2 _ (lt_min hδ one_pos)] with n hn
  have hh := hs0 n
  have hn1 : hs n < 1 := lt_of_lt_of_le hn (min_le_right _ _)
  have hnδ : hs n < δ := lt_of_lt_of_le hn (min_le_left _ _)
  have hvol := measureReal_Ioc_zero_stk hh.le
  -- `φ_h - φ` vanishes outside `[-|R|, |R| + 1]`
  have hsupp : Function.support (fun t => steklovAvg (hs n) φ t - φ t) ⊆
      Icc (-|R|) (|R| + 1) := by
    intro t ht
    by_contra hout
    apply ht
    have h1 : φ t = 0 := hzero t fun hin => hout ⟨hin.1, by linarith [hin.2]⟩
    have h2 : ∫ σ in Ioc 0 (hs n), φ (t - σ) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun σ hσ => hzero _ fun hin =>
        hout ⟨by linarith [hin.1, hσ.1], by linarith [hin.2, hσ.2]⟩
    simp only [steklovAvg, h1, h2, mul_zero, sub_zero]
  -- `|φ_h - φ| ≤ ε`
  have hpt : ∀ t, ‖steklovAvg (hs n) φ t - φ t‖ ≤ ε := by
    intro t
    have hint : IntegrableOn (fun σ => φ (t - σ)) (Ioc 0 (hs n)) :=
      (hφ.comp (continuous_sub_left t)).integrableOn_Ioc
    have e : steklovAvg (hs n) φ t - φ t =
        (hs n)⁻¹ * ∫ σ in Ioc 0 (hs n), (φ (t - σ) - φ t) := by
      unfold steklovAvg
      rw [integral_sub hint (integrableOn_const measure_Ioc_lt_top.ne), setIntegral_const,
        smul_eq_mul, hvol, mul_sub, inv_mul_cancel_left₀ hh.ne']
    have hb : ‖∫ σ in Ioc 0 (hs n), (φ (t - σ) - φ t)‖ ≤ ε * volume.real (Ioc 0 (hs n)) := by
      refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun σ hσ => ?_
      rw [← dist_eq_norm]
      refine (hδφ ?_).le
      rw [Real.dist_eq, show t - σ - t = -σ by ring, abs_neg, abs_of_pos hσ.1]
      linarith [hσ.2]
    rw [hvol] at hb
    rw [e, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hh)]
    calc (hs n)⁻¹ * ‖∫ σ in Ioc 0 (hs n), (φ (t - σ) - φ t)‖ ≤ (hs n)⁻¹ * (ε * hs n) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hh.le)
      _ = ε := by rw [mul_comm ε, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
  have hm : StronglyMeasurable (fun t => steklovAvg (hs n) φ t - φ t) :=
    (stronglyMeasurable_steklovAvg hφ.stronglyMeasurable _).sub hφ.stronglyMeasurable
  rw [← eLpNorm_restrict_eq_of_support_subset hm.aestronglyMeasurable hsupp]
  refine (eLpNorm_le_of_ae_bound hm.aestronglyMeasurable
    (Eventually.of_forall hpt)).trans_eq ?_
  rw [Measure.restrict_apply_univ, Real.volume_Icc, show |R| + 1 - -|R| = 2 * |R| + 1 by ring,
    ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]

/-- **`f_h → f` in `L²(ℝ)`** as `h → 0⁺`, for every strongly measurable `f ∈ L²(ℝ)`. -/
theorem tendsto_eLpNorm_steklovAvg_sub {f : ℝ → ℝ} (hfm : StronglyMeasurable f)
    (hf : MemLp f 2 volume) {hs : ℕ → ℝ} (hs0 : ∀ n, 0 < hs n)
    (hlim : Tendsto hs atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun t => steklovAvg (hs n) f t - f t) 2 volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  have he3 : e / 3 ≠ 0 := (ENNReal.div_pos he.ne' ENNReal.ofNat_ne_top).ne'
  obtain ⟨φ, hφc, hfφ, hφ, hφL⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofNat_ne_top he3
  have hev := ENNReal.tendsto_nhds_zero.1
    (tendsto_eLpNorm_steklovAvg_sub_of_continuous hφ hφc hs0 hlim) (e / 3) (pos_iff_ne_zero.2 he3)
  filter_upwards [hev] with n hn
  have hh := hs0 n
  have hdm : StronglyMeasurable (fun t => f t - φ t) := hfm.sub hφ.stronglyMeasurable
  have hdL : MemLp (fun t => f t - φ t) 2 volume := hf.sub hφL
  have e1 : (fun t => steklovAvg (hs n) f t - f t) = fun t =>
      (steklovAvg (hs n) (fun t => f t - φ t) t + (steklovAvg (hs n) φ t - φ t)) +
        (φ t - f t) := by
    funext t
    rw [steklovAvg_sub hf hφL]
    ring
  have h1 : eLpNorm (steklovAvg (hs n) (fun t => f t - φ t)) 2 volume ≤ e / 3 :=
    (eLpNorm_steklovAvg_le hdm hdL hh).trans hfφ
  have h3 : eLpNorm (fun t => φ t - f t) 2 volume ≤ e / 3 :=
    (eLpNorm_sub_comm φ f 2 volume).le.trans hfφ
  rw [e1]
  calc eLpNorm (fun t => (steklovAvg (hs n) (fun t => f t - φ t) t +
          (steklovAvg (hs n) φ t - φ t)) + (φ t - f t)) 2 volume
      ≤ eLpNorm (fun t => steklovAvg (hs n) (fun t => f t - φ t) t +
          (steklovAvg (hs n) φ t - φ t)) 2 volume + eLpNorm (fun t => φ t - f t) 2 volume :=
        eLpNorm_add_le (by norm_num)
    _ ≤ (eLpNorm (steklovAvg (hs n) (fun t => f t - φ t)) 2 volume +
          eLpNorm (fun t => steklovAvg (hs n) φ t - φ t) 2 volume) +
          eLpNorm (fun t => φ t - f t) 2 volume :=
        add_le_add (eLpNorm_add_le (by norm_num)) le_rfl
    _ ≤ (e / 3 + e / 3) + e / 3 := add_le_add (add_le_add h1 hn) h3
    _ = e := ENNReal.add_thirds e

/-! ## The average in time of a function on `X × ℝ` -/

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The backward Steklov average of `g : X × ℝ → ℝ` in the second variable. -/
def steklovAvgST (h : ℝ) (g : X × ℝ → ℝ) (z : X × ℝ) : ℝ :=
  steklovAvg h (fun τ => g (z.1, τ)) z.2

theorem stronglyMeasurable_steklovAvgST {g : X × ℝ → ℝ} (hg : StronglyMeasurable g) (h : ℝ) :
    StronglyMeasurable (steklovAvgST h g) := by
  have h1 : StronglyMeasurable (fun p : (X × ℝ) × ℝ => g (p.1.1, p.1.2 - p.2)) :=
    hg.comp_measurable (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd))
  exact (h1.integral_prod_right' (ν := volume.restrict (Ioc 0 h))).const_mul h⁻¹

/-- Tonelli for `∫ F²` on `X × ℝ`. -/
theorem lintegral_sq_prod_stk {F : X × ℝ → ℝ} (hF : StronglyMeasurable F) :
    ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(μ.prod volume) =
      ∫⁻ y, (∫⁻ t, ENNReal.ofReal (F (y, t) ^ 2)) ∂μ :=
  lintegral_prod _ (hF.measurable.pow_const 2).ennreal_ofReal.aemeasurable

/-- Almost every slice of `g ∈ L²(μ ⊗ dt)` is in `L²(ℝ)`. -/
theorem ae_memLp_slice_stk {g : X × ℝ → ℝ} (hg : StronglyMeasurable g)
    (hgL : MemLp g 2 (μ.prod volume)) : ∀ᵐ y ∂μ, MemLp (fun t => g (y, t)) 2 volume := by
  have hfin : ∫⁻ y, (∫⁻ t, ENNReal.ofReal (g (y, t) ^ 2)) ∂μ < ⊤ := by
    rw [← lintegral_sq_prod_stk hg]
    have h := memLp_iff.1 hgL
    rw [eLpNorm_two_rpow_eq_stk hg.aestronglyMeasurable] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h
  have hmeas : Measurable fun y => ∫⁻ t, ENNReal.ofReal (g (y, t) ^ 2) :=
    (hg.measurable.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  filter_upwards [ae_lt_top hmeas hfin.ne] with y hy
  have hsm : StronglyMeasurable (fun t => g (y, t)) := hg.comp_measurable measurable_prodMk_left
  rw [memLp_iff, eLpNorm_two_rpow_eq_stk hsm.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hy.ne

/-- The average in time of `g ∈ L²(μ ⊗ dt)` is in `L²(μ ⊗ dt)`. -/
theorem memLp_steklovAvgST {g : X × ℝ → ℝ} (hg : StronglyMeasurable g)
    (hgL : MemLp g 2 (μ.prod volume)) {h : ℝ} (hh : 0 < h) :
    MemLp (steklovAvgST h g) 2 (μ.prod volume) := by
  have hm := stronglyMeasurable_steklovAvgST hg h
  have hgL' := memLp_iff.1 hgL
  rw [eLpNorm_two_rpow_eq_stk hg.aestronglyMeasurable] at hgL'
  rw [memLp_iff, eLpNorm_two_rpow_eq_stk hm.aestronglyMeasurable]
  refine lt_of_le_of_lt (ENNReal.rpow_le_rpow ?_ (by norm_num)) hgL'
  rw [lintegral_sq_prod_stk hm, lintegral_sq_prod_stk hg]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_memLp_slice_stk hg hgL] with y hy
  exact lintegral_steklovAvg_sq_le (hg.comp_measurable measurable_prodMk_left) hy hh

/-- **`g_h → g` in `L²(μ ⊗ dt)`** as `h → 0⁺`, for the average in the second variable. -/
theorem tendsto_eLpNorm_steklovAvgST_sub {g : X × ℝ → ℝ} (hg : StronglyMeasurable g)
    (hgL : MemLp g 2 (μ.prod volume)) {hs : ℕ → ℝ} (hs0 : ∀ n, 0 < hs n)
    (hlim : Tendsto hs atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun z => steklovAvgST (hs n) g z - g z) 2 (μ.prod volume))
      atTop (𝓝 0) := by
  have hFm : ∀ n, StronglyMeasurable (fun z => steklovAvgST (hs n) g z - g z) := fun n =>
    (stronglyMeasurable_steklovAvgST hg (hs n)).sub hg
  have hsm : ∀ y, StronglyMeasurable (fun t => g (y, t)) := fun y =>
    hg.comp_measurable measurable_prodMk_left
  set I : ℕ → X → ℝ≥0∞ := fun n y =>
    ∫⁻ t, ENNReal.ofReal ((steklovAvg (hs n) (fun τ => g (y, τ)) t - g (y, t)) ^ 2) with hI
  have e : ∀ n, eLpNorm (fun z => steklovAvgST (hs n) g z - g z) 2 (μ.prod volume) =
      (∫⁻ y, I n y ∂μ) ^ (1 / 2 : ℝ) := fun n => by
    rw [eLpNorm_two_rpow_eq_stk (hFm n).aestronglyMeasurable, lintegral_sq_prod_stk (hFm n)]
    rfl
  simp only [e]
  have hmeas : ∀ n, Measurable (I n) := fun n =>
    ((hFm n).measurable.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  have hbound : ∀ n, ∀ᵐ y ∂μ, I n y ≤ 4 * ∫⁻ t, ENNReal.ofReal (g (y, t) ^ 2) := by
    intro n
    filter_upwards [ae_memLp_slice_stk hg hgL] with y hy
    have hAm : AEMeasurable (fun t =>
        2 * ENNReal.ofReal (steklovAvg (hs n) (fun τ => g (y, τ)) t ^ 2)) volume :=
      (measurable_const.mul ((stronglyMeasurable_steklovAvg (hsm y) (hs n)).measurable.pow_const
        2).ennreal_ofReal).aemeasurable
    calc I n y ≤ ∫⁻ t, (2 * ENNReal.ofReal (steklovAvg (hs n) (fun τ => g (y, τ)) t ^ 2) +
          2 * ENNReal.ofReal (g (y, t) ^ 2)) :=
          lintegral_mono fun t => ofReal_sq_sub_le_stk _ _
      _ = 2 * (∫⁻ t, ENNReal.ofReal (steklovAvg (hs n) (fun τ => g (y, τ)) t ^ 2)) +
          2 * ∫⁻ t, ENNReal.ofReal (g (y, t) ^ 2) := by
          rw [lintegral_add_left' hAm, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * (∫⁻ t, ENNReal.ofReal (g (y, t) ^ 2)) + 2 * ∫⁻ t, ENNReal.ofReal (g (y, t) ^ 2) :=
          by gcongr 2 * ?_ + _; exact lintegral_steklovAvg_sq_le (hsm y) hy (hs0 n)
      _ = 4 * ∫⁻ t, ENNReal.ofReal (g (y, t) ^ 2) := by ring
  have hfin : ∫⁻ y, (4 * ∫⁻ t, ENNReal.ofReal (g (y, t) ^ 2)) ∂μ ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ (by norm_num), ← lintegral_sq_prod_stk hg]
    have h := memLp_iff.1 hgL
    rw [eLpNorm_two_rpow_eq_stk hg.aestronglyMeasurable] at h
    exact ENNReal.mul_ne_top (by norm_num) ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h).ne
  have hlimI : ∀ᵐ y ∂μ, Tendsto (fun n => I n y) atTop (𝓝 0) := by
    filter_upwards [ae_memLp_slice_stk hg hgL] with y hy
    have h1 := tendsto_eLpNorm_steklovAvg_sub (hsm y) hy hs0 hlim
    have h2 := ((ENNReal.continuous_pow 2).tendsto 0).comp h1
    rw [zero_pow two_ne_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, hI]
    exact eLpNorm_two_sq_eq_stk
      ((stronglyMeasurable_steklovAvg (hsm y) (hs n)).sub (hsm y)).aestronglyMeasurable
  have hT := tendsto_lintegral_of_dominated_convergence (f := fun _ => 0) _ hmeas hbound hfin
    hlimI
  rw [lintegral_zero] at hT
  have hc := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hc
  exact hc.comp hT

end QSH
