import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceLimit
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityGaussianTests
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import PDEFoundation.Sobolev.Ch4.Compact
import PDEFoundation.Sobolev.H1.Product

/-!
# Heat variance identity for weakly differentiable data

The Gaussian heat variance identity for a function with a locally square integrable weak gradient
whose Gaussian energy is finite.  The function is cut off with dilations of a bump, the cutoffs
are smoothed by the compact-support approximation of `PDEFoundation`, and the weighted errors
are combined by the triangle inequality in `L²` of the Gaussian weight.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### The Gaussian weight and `L²` norms -/

theorem heatKernel_le_const (z : Vec d) (r : ℝ) (x : Vec d) :
    heatKernel z r x ≤ (4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) := by
  unfold heatKernel euclideanHeatKernel
  refine mul_le_of_le_one_right (Real.rpow_nonneg ?_ _) ?_
  · positivity
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _))
      (by positivity)

theorem integral_gaussWeight (z : Vec d) (r : ℝ) (u : Vec d → ℝ) :
    (∫ x, u x ∂(volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x))) =
      ∫ x, heatKernel z r x * u x := by
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_heatKernel z r).ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (heatKernel_nonneg _ _ _), smul_eq_mul]

theorem memLp_two_gaussWeight (z : Vec d) (r : ℝ) {u : Vec d → ℝ} (hu : Measurable u)
    (h : Integrable fun x => heatKernel z r x * u x ^ 2) :
    MemLp u 2 (volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x)) := by
  rw [memLp_two_iff_integrable_sq hu.aestronglyMeasurable,
    integrable_withDensity_iff (measurable_heatKernel z r).ennreal_ofReal (by simp)]
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (heatKernel_nonneg _ _ _)]
  ring

theorem eLpNorm_two_eq_sqrt_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} (hu : MemLp u 2 μ) :
    eLpNorm u 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, u x ^ 2 ∂μ)) := by
  rw [hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]

theorem tendsto_integral_sq_of_tendsto_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : ℕ → α → ℝ} (hu : ∀ n, MemLp (u n) 2 μ)
    (h : Tendsto (fun n => eLpNorm (u n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, u n x ^ 2 ∂μ) atTop (𝓝 0) := by
  have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).pow 2
  simp only [ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h1
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply, eLpNorm_two_eq_sqrt_integral (hu n)]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

theorem tendsto_eLpNorm_of_tendsto_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : ℕ → α → ℝ} (hu : ∀ n, MemLp (u n) 2 μ)
    (h : Tendsto (fun n => ∫ x, u n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (u n) 2 μ) atTop (𝓝 0) := by
  have h1 := ENNReal.tendsto_ofReal ((Real.continuous_sqrt.tendsto 0).comp h)
  simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at h1
  exact h1.congr fun n => (eLpNorm_two_eq_sqrt_integral (hu n)).symm

theorem exists_eLpNorm_gaussWeight_le (z : Vec d) (r : ℝ) {U : Set (Vec d)}
    (hU : MeasurableSet U) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ h : Vec d → ℝ, AEStronglyMeasurable h (volume.restrict U) →
      (∀ x, x ∉ U → h x = 0) →
      eLpNorm h 2 (volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x)) ≤
        C * eLpNorm h 2 (volume.restrict U) := by
  set M : ℝ := (4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) with hM
  refine ⟨ENNReal.ofReal M ^ (1 / (2 : ENNReal)).toReal, ?_, fun h hm h0 => ?_⟩
  · exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hh : h = U.indicator h := by
    ext x
    by_cases hx : x ∈ U
    · simp [hx]
    · simp [hx, h0 x hx]
  have hle : (volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x)).restrict U ≤
      ENNReal.ofReal M • volume.restrict U := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.restrict_apply hs, withDensity_apply _ (hs.inter hU)]
    simp only [Measure.smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    calc ∫⁻ x in s ∩ U, ENNReal.ofReal (heatKernel z r x)
        ≤ ∫⁻ _ in s ∩ U, ENNReal.ofReal M :=
          lintegral_mono fun x => ENNReal.ofReal_le_ofReal (heatKernel_le_const z r x)
      _ = ENNReal.ofReal M * volume (s ∩ U) := by rw [setLIntegral_const, mul_comm]
  calc _ = eLpNorm (U.indicator h) 2
        (volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x)) := by rw [← hh]
    _ = eLpNorm h 2 ((volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x)).restrict U) :=
        eLpNorm_indicator_eq_eLpNorm_restrict hU
    _ ≤ eLpNorm h 2 (ENNReal.ofReal M • volume.restrict U) := eLpNorm_mono_measure _ hle
    _ = _ := by
        rw [eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hm, smul_eq_mul]

/-! ### The cutoffs -/

/-- The bump function of the cutoffs: equal to `1` on the unit ball, supported in the ball of
radius `2`. -/
def cutoffBump (d : ℕ) : ContDiffBump (0 : Vec d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff at scale `n + 1`. -/
def cutoff (n : ℕ) (x : Vec d) : ℝ := cutoffBump d (((n : ℝ) + 1)⁻¹ • x)

theorem cutoff_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff (d := d) n) :=
  (cutoffBump d).contDiff.comp (contDiff_const_smul _)

theorem continuous_cutoff (n : ℕ) : Continuous (cutoff (d := d) n) :=
  (cutoff_contDiff n).continuous

theorem hasCompactSupport_cutoff (n : ℕ) : HasCompactSupport (cutoff (d := d) n) :=
  (cutoffBump d).hasCompactSupport.comp_smul (inv_pos.2 (by positivity)).ne'

theorem cutoff_nonneg (n : ℕ) (x : Vec d) : 0 ≤ cutoff n x := (cutoffBump d).nonneg

theorem cutoff_le_one (n : ℕ) (x : Vec d) : cutoff n x ≤ 1 := (cutoffBump d).le_one

theorem cutoff_eq_one_of_norm_le {n : ℕ} {x : Vec d} (hx : ‖x‖ ≤ (n : ℝ) + 1) :
    cutoff n x = 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  apply (cutoffBump d).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos)]
  change ((n : ℝ) + 1)⁻¹ * ‖x‖ ≤ 1
  rwa [inv_mul_le_iff₀ hpos, mul_one]

theorem norm_lt_of_cutoff_ne_zero {n : ℕ} {x : Vec d} (hx : cutoff n x ≠ 0) :
    ‖x‖ < 2 * ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h : ((n : ℝ) + 1)⁻¹ • x ∈ Function.support (cutoffBump d) := hx
  rw [(cutoffBump d).support_eq, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos)] at h
  change ((n : ℝ) + 1)⁻¹ * ‖x‖ < 2 at h
  rwa [inv_mul_lt_iff₀ hpos, mul_comm] at h

theorem tsupport_cutoff_subset (n : ℕ) :
    tsupport (cutoff (d := d) n) ⊆ Metric.closedBall 0 (2 * ((n : ℝ) + 1)) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_lt_of_cutoff_ne_zero hx).le

theorem exists_abs_coordinateDerivative_cutoff_le (d : ℕ) :
    ∃ A : ℝ, ∀ (n : ℕ) (i : Fin d) (x : Vec d),
      |coordinateDerivative i (cutoff n) x| ≤ A * ((n : ℝ) + 1)⁻¹ := by
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (cutoffBump d : Vec d → ℝ) := (cutoffBump d).contDiff
  have hχd : Differentiable ℝ (cutoffBump d : Vec d → ℝ) :=
    ((cutoffBump d).contDiff (n := 1)).differentiable one_ne_zero
  obtain ⟨A, hA⟩ : ∃ A, ∀ k y, |coordinateDerivative k (cutoffBump d : Vec d → ℝ) y| ≤ A := by
    have h := fun k : Fin d =>
      (contDiff_coordinateDerivative_top hχ k).continuous.bounded_above_of_compact_support
        (((cutoffBump d).hasCompactSupport).fderiv_apply ℝ (unitVector k))
    choose A hA using h
    refine ⟨∑ k, |A k|, fun k y => ?_⟩
    have h1 := hA k y
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun k => |A k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))
  refine ⟨A, fun n i x => ?_⟩
  have hder : coordinateDerivative i (cutoff n) x =
      ((n : ℝ) + 1)⁻¹ * coordinateDerivative i (cutoffBump d : Vec d → ℝ)
        (((n : ℝ) + 1)⁻¹ • x) := by
    simp only [coordinateDerivative]
    exact fderiv_comp_smul_apply hχd _ x (unitVector i)
  rw [hder, abs_mul, abs_of_pos (inv_pos.2 (by positivity)), mul_comm]
  exact mul_le_mul_of_nonneg_right (hA _ _) (inv_nonneg.2 (by positivity))

/-! ### Convergence of the cutoffs -/

theorem abs_cutoff_sub_one_le (n : ℕ) (x : Vec d) : |cutoff n x - 1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [cutoff_nonneg n x, cutoff_le_one n x]

theorem tendsto_eLpNorm_cutoff_sub_mul {μ : Measure (Vec d)} {h : Vec d → ℝ}
    (hh : MemLp h 2 μ) :
    Tendsto (fun n : ℕ => eLpNorm (fun x => (cutoff n x - 1) * h x) 2 μ) atTop (𝓝 0) := by
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => (cutoff n x - 1) * h x) μ := fun n =>
    ((continuous_cutoff n).sub continuous_const).aestronglyMeasurable.mul hh.aestronglyMeasurable
  have hbd : ∀ n x, |(cutoff n x - 1) * h x| ≤ |h x| := fun n x => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_cutoff_sub_one_le n x)
  have hmem : ∀ n, MemLp (fun x => (cutoff n x - 1) * h x) 2 μ := fun n =>
    hh.mono (hmeas n) (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hbd n x)
  refine tendsto_eLpNorm_of_tendsto_integral_sq hmem ?_
  have := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => ((cutoff n x - 1) * h x) ^ 2) (f := fun _ => (0 : ℝ))
    (fun x => h x ^ 2) (fun n => (hmeas n).pow 2) hh.integrable_sq
    (fun n => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_pow, sq_abs]
      exact sq_le_sq.2 (hbd n x))
    (Eventually.of_forall fun x => ?_)
  · simpa using this
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [cutoff_eq_one_of_norm_le (by linarith)]
    simp

theorem tendsto_eLpNorm_mul_coordinateDerivative_cutoff {μ : Measure (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f 2 μ) (i : Fin d) :
    Tendsto (fun n : ℕ => eLpNorm (fun x => f x * coordinateDerivative i (cutoff n) x) 2 μ)
      atTop (𝓝 0) := by
  obtain ⟨A, hA⟩ := exists_abs_coordinateDerivative_cutoff_le d
  have hcont : ∀ n, Continuous (coordinateDerivative i (cutoff (d := d) n)) := fun n =>
    (contDiff_coordinateDerivative_top (cutoff_contDiff n) i).continuous
  have hle : ∀ n : ℕ, eLpNorm (fun x => f x * coordinateDerivative i (cutoff n) x) 2 μ ≤
      ENNReal.ofReal (A * ((n : ℝ) + 1)⁻¹) * eLpNorm f 2 μ := fun n => by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (hf.aestronglyMeasurable.mul (hcont n).aestronglyMeasurable :
        AEStronglyMeasurable (fun x => f x * coordinateDerivative i (cutoff n) x) μ)
      (Eventually.of_forall fun x => ?_) 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    show |f x * coordinateDerivative i (cutoff n) x| ≤ _
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hA n i x) (abs_nonneg _)
  have hlim : Tendsto (fun n : ℕ => A * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  have h2 := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hlim) (Or.inr hf.eLpNorm_ne_top)
  simp only [ENNReal.ofReal_zero, zero_mul] at h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => bot_le) hle

/-! ### Smoothing of a cutoff -/

theorem euclideanNorm_le_card_mul_norm (x : Vec d) : euclideanNorm x ≤ d * ‖x‖ := by
  unfold euclideanNorm
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc euclideanSq x = ∑ i, x i * x i := rfl
    _ ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x i) 2
    _ = d * ‖x‖ ^ 2 := by simp
    _ ≤ (d * ‖x‖) ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast Nat.le_self_pow two_ne_zero d

theorem metricBall_subset_ball (ρ : ℝ) :
    Metric.ball (0 : Vec d) ρ ⊆ ball 0 (d * ρ + 1) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  change euclideanNorm (x - 0) < _
  rw [sub_zero]
  have := euclideanNorm_le_card_mul_norm x
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

private def h1OfWeakGradient {U : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : MemLp u 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (h : HasWeakGradient U u g) : PDE.H1Function U where
  toFun := u
  grad := g
  memL2 := hu
  gradMemL2 := fun i => hg.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
  hasWeakGradient := by
    intro i φ hφ hc hs
    exact (h i).2.2 φ ⟨hφ, hc, hs⟩

theorem exists_smooth_approx_cutoff {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hweak : HasWeakGradient Set.univ f g)
    (hloc : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R)) ∧
      MemLp g 2 (volume.restrict (ball 0 R)))
    (z : Vec d) (r : ℝ) (n : ℕ) {ε : ENNReal} (hε : 0 < ε) :
    ∃ ψ : Vec d → ℝ, IsSmoothCompact ψ ∧
      eLpNorm (fun x => ψ x - cutoff n x * f x) 2
        (volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x)) ≤ ε ∧
      ∀ i, eLpNorm (fun x => coordinateDerivative i ψ x -
          (cutoff n x * g x i + f x * coordinateDerivative i (cutoff n) x)) 2
        (volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x)) ≤ ε := by
  set ρ : ℝ := 2 * ((n : ℝ) + 1) + 1 with hρ
  set U : Set (Vec d) := Metric.ball 0 ρ with hU
  have hUo : IsOpen U := Metric.isOpen_ball
  have hUm : MeasurableSet U := hUo.measurableSet
  have hsub : U ⊆ ball 0 (d * ρ + 1) := metricBall_subset_ball ρ
  have hRpos : 0 < (d : ℝ) * ρ + 1 := by positivity
  obtain ⟨hfU, hgU⟩ := hloc _ hRpos
  have hfU' : MemLp f 2 (volume.restrict U) :=
    hfU.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hgU' : MemLp g 2 (volume.restrict U) :=
    hgU.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hweakU : HasWeakGradient U f g := hasWeakGradient_mono (subset_univ U) hweak
  let v : PDE.H1Function U := h1OfWeakGradient hfU' hgU' hweakU
  let w : PDE.H1Function U :=
    v.mulContDiffHasCompactSupport (cutoff_contDiff n) (hasCompactSupport_cutoff n)
  have hwf : w.toFun = fun x => cutoff n x * f x :=
    PDE.H1Function.mulContDiffHasCompactSupport_toFun v _ _
  have hwg : ∀ i, (fun x => w.grad x i) = fun x =>
      cutoff n x * g x i + f x * coordinateDerivative i (cutoff n) x := by
    intro i
    have := PDE.H1Function.mulContDiffHasCompactSupport_grad v (cutoff_contDiff n)
      (hasCompactSupport_cutoff n)
    funext x
    rw [show w.grad = _ from this]
    rfl
  have hout : ∀ x, x ∉ U → cutoff n x = 0 := fun x hx => by
    by_contra hne
    exact hx (by
      have := norm_lt_of_cutoff_ne_zero hne
      rw [hU, Metric.mem_ball, dist_zero_right]
      linarith)
  have hK : tsupport (cutoff (d := d) n) ⊆ U :=
    (tsupport_cutoff_subset n).trans (Metric.closedBall_subset_ball (by rw [hρ]; linarith))
  have hf0 : ∀ x ∈ U, x ∉ tsupport (cutoff (d := d) n) → w.toFun x = 0 := fun x _ hx => by
    rw [hwf]
    simp [image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨A⟩ := PDE.Ch4Infra.nonempty_supportedSmoothApproximation_of_compact hUo w hK
    (hasCompactSupport_cutoff n) hf0
  obtain ⟨C, hC, hCle⟩ := exists_eLpNorm_gaussWeight_le z r hUm
  have hev : ∀ᶠ m in atTop, C * eLpNorm (A.approx m - w.toFun) 2 (volume.restrict U) < ε ∧
      ∀ i, C * eLpNorm (fun x => fderiv ℝ (A.approx m) x (PDE.basisVec i) - w.grad x i) 2
        (volume.restrict U) < ε := by
    refine Eventually.and ?_ (eventually_all.2 fun i => ?_)
    · have h := ENNReal.Tendsto.const_mul A.tendsto_value (Or.inr hC)
      rw [mul_zero] at h
      exact h.eventually (gt_mem_nhds hε)
    · have h := ENNReal.Tendsto.const_mul (A.tendsto_grad i) (Or.inr hC)
      rw [mul_zero] at h
      exact h.eventually (gt_mem_nhds hε)
  obtain ⟨m, hm0, hmg⟩ := hev.exists
  have happrox0 : ∀ x, x ∉ U → A.approx m x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun hxt => hx (A.approx_tsupport_subset m hxt)
  have hwm : MemLp (fun x => cutoff n x * f x) 2 (volume.restrict U) := hwf ▸ w.memL2
  have hwgm : ∀ i, MemLp (fun x => cutoff n x * g x i + f x * coordinateDerivative i (cutoff n) x)
      2 (volume.restrict U) := fun i => hwg i ▸ w.gradMemL2 i
  have hgvan : ∀ i x, x ∉ U →
      cutoff n x * g x i + f x * coordinateDerivative i (cutoff n) x = 0 := fun i x hx => by
    have hx' : x ∉ tsupport (cutoff (d := d) n) := fun h => hx (hK h)
    rw [hout x hx, coordinateDerivative_eq_zero_of_notMem_tsupport hx']
    simp
  have hcd : ∀ i, Continuous (coordinateDerivative i (A.approx m)) := fun i =>
    (contDiff_coordinateDerivative_top (A.approx_smooth m) i).continuous
  refine ⟨A.approx m, ⟨A.approx_smooth m, A.approx_hasCompactSupport m⟩, ?_, fun i => ?_⟩
  · rw [hwf] at hm0
    refine (hCle _ ?_ ?_).trans hm0.le
    · exact (A.approx_smooth m).continuous.aestronglyMeasurable.sub hwm.aestronglyMeasurable
    · intro x hx
      rw [happrox0 x hx, hout x hx]
      simp
  · have key : (fun x => fderiv ℝ (A.approx m) x (PDE.basisVec i) - w.grad x i) =
        fun x => coordinateDerivative i (A.approx m) x -
          (cutoff n x * g x i + f x * coordinateDerivative i (cutoff n) x) := by
      funext x
      rw [← congrFun (hwg i) x]
      rfl
    have hmgi := hmg i
    rw [key] at hmgi
    refine (hCle _ ?_ ?_).trans hmgi.le
    · exact (hcd i).aestronglyMeasurable.sub (hwgm i).aestronglyMeasurable
    · intro x hx
      rw [hgvan i x hx]
      rw [coordinateDerivative_eq_zero_of_notMem_tsupport
        (fun h => hx (A.approx_tsupport_subset m h))]
      simp

/-! ### Weighted energies of vector fields -/

theorem integrable_gaussWeight_mul_sq (z : Vec d) (r : ℝ) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x))) :
    Integrable fun x => heatKernel z r x * u x ^ 2 := by
  have h := (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).1 hu
  rw [integrable_withDensity_iff (measurable_heatKernel z r).ennreal_ofReal (by simp)] at h
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [ENNReal.toReal_ofReal (heatKernel_nonneg _ _ _)]
  ring

theorem integral_gaussWeight_mul_euclideanSq (z : Vec d) (r : ℝ) {w : Vec d → Vec d}
    (hw : ∀ i, MemLp (fun x => w x i) 2
      (volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x))) :
    Integrable (fun x => heatKernel z r x * euclideanSq (w x)) ∧
    (∫ x, heatKernel z r x * euclideanSq (w x)) =
      ∑ i, ∫ x, w x i ^ 2 ∂(volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x)) := by
  have hsq : ∀ x, euclideanSq (w x) = ∑ i, w x i ^ 2 := fun x => by
    simp only [euclideanSq, dot, sq]
  refine ⟨?_, ?_⟩
  · simp only [hsq, Finset.mul_sum]
    exact integrable_finsetSum _ fun i _ => integrable_gaussWeight_mul_sq z r (hw i)
  · simp only [hsq, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => integrable_gaussWeight_mul_sq z r (hw i)]
    exact Finset.sum_congr rfl fun i _ => (integral_gaussWeight z r _).symm

/-! ### The identity -/

/-- The heat variance identity for a function with a locally square integrable weak gradient of
finite Gaussian energy. -/
theorem heatVariance_eq_of_weakGradient {d : ℕ} {T : ℝ} (hT : 0 < T) (z : Vec d)
    {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hweak : HasWeakGradient Set.univ f g)
    (hloc : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R)) ∧
      MemLp g 2 (volume.restrict (ball 0 R)))
    (hf : MemLp f 2 (volume.withDensity fun x => ENNReal.ofReal (heatKernel z (Real.sqrt T) x)))
    (hg : Measurable g)
    (hgenergy : Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (g x)) :
    let μ := volume.withDensity fun x => ENNReal.ofReal (heatKernel z (Real.sqrt T) x)
    Integrable f μ ∧ Integrable (fun x => f x ^ 2) μ ∧
    Integrable (fun p => euclideanSq (heatVectorConvolution g p)) (backwardHeatMeasure T z) ∧
    (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2 =
      2 * ∫ p, euclideanSq (heatVectorConvolution g p) ∂backwardHeatMeasure T z := by
  set r : ℝ := Real.sqrt T with hr
  set μ : Measure (Vec d) := volume.withDensity fun x => ENNReal.ofReal (heatKernel z r x)
    with hμ
  have : IsProbabilityMeasure μ := ⟨heatMeasure_univ z (Real.sqrt_pos.2 hT)⟩
  have hgm : ∀ i, Measurable fun x => g x i := fun i => (measurable_pi_iff.1 hg) i
  have hgi : ∀ i, MemLp (fun x => g x i) 2 μ := fun i =>
    memLp_two_gaussWeight z r (hgm i) <| hgenergy.mono'
      ((measurable_heatKernel z r).mul ((hgm i).pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _ _) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_left (sq_apply_le_euclideanSq (g x) i)
          (heatKernel_nonneg _ _ _))
  have hε : ∀ n : ℕ, 0 < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    ENNReal.ofReal_pos.2 (by positivity)
  choose ψ hψ hψv hψg using fun n : ℕ =>
    exists_smooth_approx_cutoff hweak hloc z r n (hε n)
  have hεlim : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hψc : ∀ n i, Continuous (coordinateDerivative i (ψ n)) := fun n i =>
    (contDiff_coordinateDerivative_top (hψ n).1 i).continuous
  have hψcd : ∀ n i, MemLp (coordinateDerivative i (ψ n)) 2 μ := fun n i =>
    (hψc n i).memLp_of_hasCompactSupport (((hψ n).2).fderiv_apply ℝ (unitVector i))
  have hψlp : ∀ n, MemLp (ψ n) 2 μ := fun n =>
    (hψ n).1.continuous.memLp_of_hasCompactSupport (hψ n).2
  -- values
  have hvalnorm : Tendsto (fun n => eLpNorm (fun x => ψ n x - f x) 2 μ) atTop (𝓝 0) := by
    have h2 := hεlim.add (tendsto_eLpNorm_cutoff_sub_mul hf)
    rw [zero_add] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => bot_le)
      (fun n => ?_)
    have hsplit : (fun x => ψ n x - f x) = (fun x => ψ n x - cutoff n x * f x) +
        (fun x => (cutoff n x - 1) * f x) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [hsplit]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (hψv n) le_rfl)
  have hvalues : Tendsto (fun n => ∫ x, (ψ n x - f x) ^ 2 ∂μ) atTop (𝓝 0) :=
    tendsto_integral_sq_of_tendsto_eLpNorm (fun n => (hψlp n).sub hf) hvalnorm
  -- gradients
  have hgradnorm : ∀ i, Tendsto
      (fun n => eLpNorm (fun x => coordinateDerivative i (ψ n) x - g x i) 2 μ) atTop (𝓝 0) := by
    intro i
    have h2 := (hεlim.add (tendsto_eLpNorm_cutoff_sub_mul (hgi i))).add
      (tendsto_eLpNorm_mul_coordinateDerivative_cutoff hf i)
    rw [zero_add, zero_add] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => bot_le)
      (fun n => ?_)
    have hsplit : (fun x => coordinateDerivative i (ψ n) x - g x i) =
        ((fun x => coordinateDerivative i (ψ n) x -
          (cutoff n x * g x i + f x * coordinateDerivative i (cutoff n) x)) +
        (fun x => (cutoff n x - 1) * g x i)) +
        (fun x => f x * coordinateDerivative i (cutoff n) x) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [hsplit]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ?_ le_rfl)
    exact (eLpNorm_add_le one_le_two).trans (add_le_add (hψg n i) le_rfl)
  have hdiff : ∀ n i, MemLp (fun x => (gradient (ψ n) x - g x) i) 2 μ := fun n i => by
    simp only [gradient, Pi.sub_apply]
    exact (hψcd n i).sub (hgi i)
  have hgradlim : Tendsto (fun n => ∫ x, heatKernel z r x *
      euclideanSq (gradient (ψ n) x - g x)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => ∑ i, ∫ x, (gradient (ψ n) x - g x) i ^ 2 ∂μ) atTop (𝓝 0) := by
      have := tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_integral_sq_of_tendsto_eLpNorm (fun n => (hdiff n i)) (hgradnorm i)
      simpa using this
    exact h0.congr fun n => (integral_gaussWeight_mul_euclideanSq z r (hdiff n)).2.symm
  have hgrad : ∀ n, Measurable (gradient (ψ n)) := fun n =>
    measurable_pi_iff.2 fun i => (hψc n i).measurable
  exact heatVariance_eq_of_approximation hT z hf hψlp hvalues hg hψ hgrad hgenergy
    (fun n => (integral_gaussWeight_mul_euclideanSq z r (fun i => hψcd n i)).1)
    (fun n => (integral_gaussWeight_mul_euclideanSq z r (hdiff n)).1) hgradlim

end QSH
