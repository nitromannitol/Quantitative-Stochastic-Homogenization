import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarGaussianCoupling
import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarOrthonormalFamily
import QuantitativeStochasticHomogenization.Ch05.Sec02.Existence

/-!
# The Parseval identity of the dyadic Haar system on test functions

Step 1 of the proof of Proposition 5.14 states that `W_n(f)` is a centred Gaussian with variance
(5.29) and that, "by the Lebesgue differentiation theorem", the variances tend to `‖f‖²_{L²}`.
For a smooth compactly supported test `f`, with `b_i = dyadicHaarGlobalFamily d i` the family (5.31)
over all levels, this is the Parseval identity `∑_i ⟨b_i, f⟩² = ‖f‖²`.

* `∑_i ⟨b_i, f⟩² ≤ ‖f‖²` is Bessel's inequality for the orthonormal family `b`.
* For the converse, let `g = ∑_{i ∈ S} c_i b_i` be a finite combination. Cauchy–Schwarz gives
  `‖g‖² - ‖f - g‖ ‖g‖ ≤ ⟨f, g⟩ = ∑_{i ∈ S} c_i ⟨b_i, f⟩ ≤ ‖g‖ (∑_i ⟨b_i, f⟩²)^{1/2}`, hence
  `‖f‖ ≤ (∑_i ⟨b_i, f⟩²)^{1/2} + 2 ‖f - g‖`.
* The step functions `x ↦ f(2^{-N} ⌊2^N x⌋)` lie in the span of the level-`N` cell indicators,
  which by (5.31) (`span_dyadicHaarFamily`) is the span of the Haar family below level `N`. By
  uniform continuity they converge to `f` in `L²`. This replaces the Lebesgue differentiation
  theorem for continuous tests.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## Parseval from approximation by finite combinations -/

/-- **Parseval in the closure of the span**: if `x` is approximated by finite combinations of an
orthonormal family `v`, then `∑_i ⟨v_i, x⟩² = ‖x‖²`. -/
theorem hasSum_inner_sq_of_forall_exists_mem_span {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : ι → E} (hv : Orthonormal ℝ v) (x : E)
    (hx : ∀ η > 0, ∃ g ∈ Submodule.span ℝ (Set.range v), ‖x - g‖ ≤ η) :
    HasSum (fun i => ⟪v i, x⟫ ^ 2) (‖x‖ ^ 2) := by
  have hsum : Summable fun i => ⟪v i, x⟫ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hv.inner_products_summable x
  have hle : ∑' i, ⟪v i, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hv.tsum_inner_products_le x
  set A := ∑' i, ⟪v i, x⟫ ^ 2 with hA
  have hA0 : 0 ≤ A := tsum_nonneg fun i => sq_nonneg _
  -- `‖x‖ ≤ √A + 2 ‖x - g‖` for every finite combination `g`
  have key : ∀ g ∈ Submodule.span ℝ (Set.range v), ‖x‖ ≤ Real.sqrt A + 2 * ‖x - g‖ := by
    intro g hg
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hg
    set g := c.sum fun i a => a • v i with hgdef
    have hgS : g = ∑ i ∈ c.support, c i • v i := rfl
    have hinner : ⟪x, g⟫ = ∑ i ∈ c.support, c i * ⟪v i, x⟫ := by
      rw [hgS, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_right, real_inner_comm]
    have hnorm : ‖g‖ ^ 2 = ∑ i ∈ c.support, c i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hgS, inner_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [real_inner_smul_right, sum_inner]
      rw [Finset.sum_eq_single i]
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hv.norm_eq_one i]
        ring
      · intro j _ hji
        rw [real_inner_smul_left, hv.inner_eq_zero hji, mul_zero]
      · intro hi'
        exact (hi' hi).elim
    have hcs : (∑ i ∈ c.support, c i * ⟪v i, x⟫) ^ 2 ≤ ‖g‖ ^ 2 * A := by
      rw [hnorm]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _))
      exact hsum.sum_le_tsum _ fun i _ => sq_nonneg _
    have hup : ⟪x, g⟫ ≤ ‖g‖ * Real.sqrt A := by
      rw [hinner]
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt hA0]
      exact hcs
    have hlow : ‖g‖ ^ 2 - ‖x - g‖ * ‖g‖ ≤ ⟪x, g⟫ := by
      have h1 : ⟪x, g⟫ = ‖g‖ ^ 2 + ⟪x - g, g⟫ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]
        ring
      have h2 : -(‖x - g‖ * ‖g‖) ≤ ⟪x - g, g⟫ :=
        neg_le_of_abs_le (abs_real_inner_le_norm _ _)
      linarith
    have hg : ‖g‖ ≤ Real.sqrt A + ‖x - g‖ := by
      rcases (norm_nonneg g).lt_or_eq with hpos | hzero
      · have : ‖g‖ * ‖g‖ ≤ ‖g‖ * (Real.sqrt A + ‖x - g‖) := by nlinarith
        exact le_of_mul_le_mul_left this hpos
      · rw [← hzero]
        positivity
    have htri : ‖x‖ ≤ ‖g‖ + ‖x - g‖ := by
      calc ‖x‖ = ‖g + (x - g)‖ := by rw [add_sub_cancel]
        _ ≤ ‖g‖ + ‖x - g‖ := norm_add_le _ _
    linarith
  have hxA : ‖x‖ ≤ Real.sqrt A := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨g, hg, hxg⟩ := hx (ε / 4) (by positivity)
    linarith [key g hg]
  have hA' : ‖x‖ ^ 2 ≤ A := by
    calc ‖x‖ ^ 2 ≤ Real.sqrt A ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hxA 2
      _ = A := Real.sq_sqrt hA0
  rw [show ‖x‖ ^ 2 = A from le_antisymm hA' hle]
  exact hsum.hasSum

/-! ## Step functions on dyadic cells -/

/-- The lower corner `2^{-N} z` of the level-`N` cell `z`. -/
def dyadicCorner (N : ℕ) (z : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (2 : ℝ) ^ (-(N : ℤ)) * (z i : ℝ)

/-- A point of the level-`N` cell `z` is within `2^{-N}` of its corner in each coordinate. -/
theorem abs_sub_dyadicCorner_lt {N : ℕ} {z : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ dyadicCell (N : ℤ) z) (i : Fin d) :
    |x i - dyadicCorner N z i| < (2 : ℝ) ^ (-(N : ℤ)) := by
  have h := (mem_dyadicCell_iff.mp hx) i
  unfold dyadicCorner
  rw [abs_lt]
  constructor <;> nlinarith [h.1, h.2, (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℤ)))]

/-- The scaled normalized indicator of a cell is a.e. the indicator of the cell with value `a`. -/
theorem coeFn_smul_dyadicCellIndicator (n : ℤ) (z : Fin d → ℤ) (a : ℝ) :
    ⇑((a * Real.sqrt (volume.real (dyadicCell n z))) • dyadicCellIndicator n z) =ᵐ[volume]
      (dyadicCell n z).indicator fun _ => a := by
  have hv : 0 < Real.sqrt (volume.real (dyadicCell n z)) := by
    rw [measureReal_def, volume_dyadicCell, ENNReal.toReal_ofReal (by positivity)]
    positivity
  rw [dyadicCellIndicator, smul_smul, mul_assoc, mul_inv_cancel₀ hv.ne', mul_one]
  have hfin : volume (dyadicCell n z) ≠ ∞ := by
    rw [volume_dyadicCell]; exact ENNReal.ofReal_ne_top
  filter_upwards [Lp.coeFn_smul a (indicatorConstLp 2 (measurableSet_dyadicCell n z) hfin (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_dyadicCell n z) (c := (1 : ℝ))
      (μ := volume) (hμs := hfin)] with x h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  by_cases hx : x ∈ dyadicCell n z <;> simp [hx]

/-- A normalized cell indicator at level `N` lies in the span of the Haar family (5.31). -/
theorem dyadicCellIndicator_mem_span (N : ℕ) (z : Fin d → ℤ) :
    dyadicCellIndicator (N : ℤ) z ∈
      Submodule.span ℝ (Set.range (dyadicHaarGlobalFamily d)) := by
  have h : dyadicCellIndicator (N : ℤ) z ∈ dyadicIndicatorSpan d (N : ℤ) :=
    Submodule.subset_span ⟨z, rfl⟩
  rw [← span_dyadicHaarFamily] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨i, rfl⟩
  exact ⟨dyadicHaarIndexEmbedding d N i, dyadicHaarGlobalFamily_indexEmbedding d N i⟩

/-- The step function with value `a z` on each level-`N` cell `z ∈ T`. -/
def dyadicStep (N : ℕ) (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ z ∈ T, (dyadicCell (N : ℤ) z).indicator (fun _ => a z) x

/-- The step function `dyadicStep N T a` as a finite combination of normalized cell indicators. -/
def dyadicStepLp (N : ℕ) (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℝ) :
    Lp ℝ 2 (volume : Measure (Fin d → ℝ)) :=
  ∑ z ∈ T, (a z * Real.sqrt (volume.real (dyadicCell (N : ℤ) z))) • dyadicCellIndicator (N : ℤ) z

theorem dyadicStepLp_mem_span (N : ℕ) (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℝ) :
    dyadicStepLp N T a ∈ Submodule.span ℝ (Set.range (dyadicHaarGlobalFamily d)) :=
  Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (dyadicCellIndicator_mem_span N z)

theorem coeFn_dyadicStepLp (N : ℕ) (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℝ) :
    ⇑(dyadicStepLp N T a) =ᵐ[volume] dyadicStep N T a := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have h0 : ⇑(0 : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
    filter_upwards [h0] with x hx
    simp only [dyadicStepLp, Finset.sum_empty, hx, Pi.zero_apply, dyadicStep]
  | insert z S hz ih =>
    filter_upwards [Lp.coeFn_add ((a z * Real.sqrt (volume.real (dyadicCell (N : ℤ) z))) •
        dyadicCellIndicator (N : ℤ) z) (dyadicStepLp N S a),
      coeFn_smul_dyadicCellIndicator (N : ℤ) z (a z), ih] with x h1 h2 h3
    simp only [dyadicStepLp, Finset.sum_insert hz] at h1 ⊢
    rw [h1, Pi.add_apply, h2, ← dyadicStepLp, h3, dyadicStep, dyadicStep, Finset.sum_insert hz]

theorem memLp_dyadicStep (N : ℕ) (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℝ) :
    MemLp (dyadicStep N T a) 2 volume :=
  (Lp.memLp (dyadicStepLp N T a)).ae_eq (coeFn_dyadicStepLp N T a)

/-- On the cell `z`, the step function is `a z` if `z ∈ T` and `0` otherwise. -/
theorem dyadicStep_eq {N : ℕ} (T : Finset (Fin d → ℤ)) (a : (Fin d → ℤ) → ℝ) {x : Fin d → ℝ}
    {z : Fin d → ℤ} (hx : x ∈ dyadicCell (N : ℤ) z) :
    dyadicStep N T a x = if z ∈ T then a z else 0 := by
  classical
  have hother : ∀ w ∈ T, w ≠ z → (dyadicCell (N : ℤ) w).indicator (fun _ => a w) x = 0 :=
    fun w _ hw => Set.indicator_of_notMem (fun hw' => Set.disjoint_left.mp
      (pairwise_disjoint_dyadicCell (N : ℤ) hw) hw' hx) _
  unfold dyadicStep
  split_ifs with hz
  · rw [Finset.sum_eq_single z hother (fun h => (h hz).elim), Set.indicator_of_mem hx]
  · exact Finset.sum_eq_zero fun w hw => hother w hw fun h => hz (h ▸ hw)

/-- A cell whose corner lies in `{‖y‖ ≤ R}` has index in `[-K, K]^d`, `K = ⌈2^N R⌉`. -/
theorem mem_Icc_of_norm_dyadicCorner_le {N : ℕ} {z : Fin d → ℤ} {R : ℝ}
    (hc : ‖dyadicCorner N z‖ ≤ R) :
    z ∈ Finset.Icc (fun _ => -⌈(2 : ℝ) ^ N * R⌉) (fun _ => ⌈(2 : ℝ) ^ N * R⌉) := by
  have hz : ∀ i, |z i| ≤ ⌈(2 : ℝ) ^ N * R⌉ := fun i => by
    have h1 := (norm_le_pi_norm (dyadicCorner N z) i).trans hc
    rw [Real.norm_eq_abs, dyadicCorner, abs_mul, zpow_neg, zpow_natCast,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹)] at h1
    have h2 : |(z i : ℝ)| ≤ (2 : ℝ) ^ N * R := (inv_mul_le_iff₀ (by positivity)).mp h1
    have h3 : ((|z i| : ℤ) : ℝ) ≤ ((⌈(2 : ℝ) ^ N * R⌉ : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      exact h2.trans (Int.le_ceil _)
    exact Int.cast_le.mp h3
  rw [Finset.mem_Icc]
  exact ⟨fun i => (abs_le.mp (hz i)).1, fun i => (abs_le.mp (hz i)).2⟩

/-- The pointwise error of the step approximation of a test `f` supported in `{‖y‖ ≤ R}`: it is
at most `ε²` on `B_{R+1}` and vanishes outside, once `2^{-N}` is below the modulus `δ` of uniform
continuity of `f` at `ε`. -/
theorem sq_sub_dyadicStep_le (f : NoiseTest d) {R ε δ : ℝ} {N : ℕ}
    (hzero : ∀ y : Fin d → ℝ, R < ‖y‖ → f y = 0)
    (hunif : ∀ x y : Fin d → ℝ, dist x y < δ → dist (f x) (f y) < ε)
    (hN : (2 : ℝ) ^ (-(N : ℤ)) < δ) (hN1 : (2 : ℝ) ^ (-(N : ℤ)) ≤ 1) (x : Fin d → ℝ) :
    (f x - dyadicStep N (Finset.Icc (fun _ => -⌈(2 : ℝ) ^ N * R⌉) (fun _ => ⌈(2 : ℝ) ^ N * R⌉))
      (fun z => f (dyadicCorner N z)) x) ^ 2 ≤
      (Metric.closedBall (0 : Fin d → ℝ) (R + 1)).indicator (fun _ => ε ^ 2) x := by
  classical
  set z₀ : Fin d → ℤ := fun i => ⌊(2 : ℝ) ^ (N : ℤ) * x i⌋
  have hx0 : x ∈ dyadicCell (N : ℤ) z₀ := mem_dyadicCell_floor (N : ℤ) x
  have hdist : dist x (dyadicCorner N z₀) < (2 : ℝ) ^ (-(N : ℤ)) :=
    (dist_pi_lt_iff (by positivity)).2 fun i => by
      rw [Real.dist_eq]; exact abs_sub_dyadicCorner_lt hx0 i
  have hnorm : ‖x‖ < ‖dyadicCorner N z₀‖ + 1 := by
    have h := norm_sub_norm_le x (dyadicCorner N z₀)
    rw [← dist_eq_norm] at h
    linarith
  have hfc : |f x - f (dyadicCorner N z₀)| < ε := by
    have h := hunif x _ (hdist.trans hN)
    rwa [Real.dist_eq] at h
  rw [dyadicStep_eq _ _ hx0]
  by_cases hxB : x ∈ Metric.closedBall (0 : Fin d → ℝ) (R + 1)
  · rw [Set.indicator_of_mem hxB]
    have hfd : |f x - (if z₀ ∈ Finset.Icc (fun _ => -⌈(2 : ℝ) ^ N * R⌉)
        (fun _ => ⌈(2 : ℝ) ^ N * R⌉) then f (dyadicCorner N z₀) else 0)| < ε := by
      split_ifs with hz
      · exact hfc
      · have hc : f (dyadicCorner N z₀) = 0 :=
          hzero _ (lt_of_not_ge fun h => hz (mem_Icc_of_norm_dyadicCorner_le h))
        rwa [hc] at hfc
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hfd.le 2
  · rw [Set.indicator_of_notMem hxB]
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxB
    have hfx : f x = 0 := hzero x (by linarith)
    have hc : f (dyadicCorner N z₀) = 0 := hzero _ (by linarith)
    split_ifs <;> simp [hfx, hc]

/-- The `L²` distance from a test to a step function. -/
theorem norm_testL2_sub_dyadicStepLp_sq (f : NoiseTest d) (N : ℕ) (T : Finset (Fin d → ℤ))
    (a : (Fin d → ℤ) → ℝ) :
    ‖testL2 f - dyadicStepLp N T a‖ ^ 2 = ∫ x, (f x - dyadicStep N T a x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (testL2 f) (dyadicStepLp N T a),
    (memLp_testFunction f).coeFn_toLp, coeFn_dyadicStepLp N T a] with x h1 h2 h3
  rw [h1, Pi.sub_apply, testL2, h2, h3, inner_real_eq, sq]

/-- **The step approximation**: a test function is the `L²` limit of finite combinations of the
Haar family (5.31). The approximants are `x ↦ f(2^{-N} ⌊2^N x⌋)` on the cells meeting the
support, and the error is controlled by the uniform continuity of `f`. -/
theorem exists_mem_span_dyadicHaar_norm_sub_le (f : NoiseTest d) {η : ℝ} (hη : 0 < η) :
    ∃ g ∈ Submodule.span ℝ (Set.range (dyadicHaarGlobalFamily d)), ‖testL2 f - g‖ ≤ η := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).1
    f.hasCompactSupport.isCompact.isBounded
  have hzero : ∀ y : Fin d → ℝ, max R₀ 0 < ‖y‖ → f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => by
      have := hR₀ h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith [le_max_left R₀ 0]
  obtain ⟨R, hzero⟩ : ∃ R : ℝ, ∀ y : Fin d → ℝ, R < ‖y‖ → f y = 0 := ⟨_, hzero⟩
  obtain ⟨V, hV0, hV⟩ : ∃ V : ℝ, 0 ≤ V ∧
      volume.real (Metric.closedBall (0 : Fin d → ℝ) (R + 1)) = V := ⟨_, measureReal_nonneg, rfl⟩
  have hsq : 0 < Real.sqrt (V + 1) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨ε, hε, hεV⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ^ 2 * V ≤ η ^ 2 := by
    refine ⟨η / Real.sqrt (V + 1), div_pos hη hsq, ?_⟩
    rw [div_pow, Real.sq_sqrt (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [sq_nonneg η]
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.1
    (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous) ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  have hNeq : (2 : ℝ) ^ (-(N : ℤ)) = (1 / 2 : ℝ) ^ N := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hN1 : (2 : ℝ) ^ (-(N : ℤ)) ≤ 1 := by
    rw [hNeq]; exact pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨_, dyadicStepLp_mem_span N
    (Finset.Icc (fun _ => -⌈(2 : ℝ) ^ N * R⌉) (fun _ => ⌈(2 : ℝ) ^ N * R⌉))
    (fun z => f (dyadicCorner N z)), ?_⟩
  have hpt := sq_sub_dyadicStep_le f hzero (fun x y h => hunif h) (hNeq ▸ hN) hN1
  have hB := (Metric.isClosed_closedBall (x := (0 : Fin d → ℝ)) (ε := R + 1)).measurableSet
  have hint := integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    ((integrable_indicator_iff (μ := (volume : Measure (Fin d → ℝ))) hB).2
      (integrableOn_const (C := ε ^ 2) (measure_closedBall_lt_top (μ := volume)).ne))
    (Eventually.of_forall hpt)
  rw [integral_indicator_const _ hB, smul_eq_mul, hV] at hint
  have h2 : ‖testL2 f - dyadicStepLp N
      (Finset.Icc (fun _ => -⌈(2 : ℝ) ^ N * R⌉) (fun _ => ⌈(2 : ℝ) ^ N * R⌉))
      (fun z => f (dyadicCorner N z))‖ ^ 2 ≤ η ^ 2 := by
    rw [norm_testL2_sub_dyadicStepLp_sq]
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hη.le two_ne_zero).mp h2

/-- The pairing of a Haar function with a test function is the integral of their product. -/
theorem inner_dyadicHaarGlobalFamily_testL2 (i : DyadicHaarGlobalIndex d) (f : NoiseTest d) :
    ⟪dyadicHaarGlobalFamily d i, testL2 f⟫ = ∫ x, dyadicHaarGlobalFamily d i x * f x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_testFunction f).coeFn_toLp] with x hx
  rw [testL2, hx, inner_real_eq]

/-- **Parseval for the Haar system (5.31) on test functions** (Proposition 5.14, Step 1): for a
smooth compactly supported `f`, `∑_i ⟨b_i, f⟩² = ‖f‖²_{L²}`. This is the limit of the variances
(5.29) of `W_n(f)`. -/
theorem hasSum_inner_dyadicHaarGlobalFamily_sq (f : NoiseTest d) :
    HasSum (fun i => ⟪dyadicHaarGlobalFamily d i, testL2 f⟫ ^ 2) (∫ y, f y ^ 2) := by
  rw [← norm_testL2_sq]
  exact hasSum_inner_sq_of_forall_exists_mem_span (orthonormal_dyadicHaarGlobalFamily d) _
    fun η hη => exists_mem_span_dyadicHaar_norm_sub_le f hη

end QSH.WhiteNoise
