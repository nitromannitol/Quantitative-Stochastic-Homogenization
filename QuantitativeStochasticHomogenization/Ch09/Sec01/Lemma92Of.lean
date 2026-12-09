import QuantitativeStochasticHomogenization.AppE.GreenTranslation
import QuantitativeStochasticHomogenization.AppE.GreenBoundsOfE1
import QuantitativeStochasticHomogenization.Ch08.Sec01.Lemma81
import QuantitativeStochasticHomogenization.Ch08.Sec01.Lemma82
import QuantitativeStochasticHomogenization.Ch09.Sec01.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68b
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch01.Sec03.TriadicPartition
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianCorrectorBounds
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates
import QuantitativeStochasticHomogenization.AppC.ReverseHolderRatio
import QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Energy
import QuantitativeStochasticHomogenization.Ch01.Sec05.ConvexBoundaryDensity

/-!
# Lemma 9.2 from Proposition E.1: the printed steps

Lemma 9.2 (AKM.txt 21661-21665), proof AKM.txt 21667-21678. Printed step proved; inputs open
(Proposition E.1, Lemmas 8.1, 8.2 as in the library).

Library pieces (no numbered result of the book):
* `parH1TimeShiftOn`, `isParabolicSolution_parH1TimeShiftOn`: the time translate of a function of
  `H¹_par` on `U × [ε + h, T + h]`, and of a weak solution (the coefficient field does not depend on
  time);
* `exists_cylinder_of_isHalfSpaceParabolicSolution`: a solution in `(0, ∞) × ℝ^d`, translated in
  space and time, is a solution on the centred cylinder `B_ρ × (-ρ², 0]` of Lemma 8.2, for every
  centre `(t₀, x₀)` with `ρ² < t₀`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Convolution Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

section Duality

/-- The normalized bump family of radii `1 / (n + 1)`. -/
private def dualityBump (d n : ℕ) : ContDiffBump (0 : Vec d) where
  rIn := 1 / ((n : ℝ) + 1) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

private theorem abs_convolution_le_of_abs_le {g : Vec d → ℝ} {N : ℝ} (hg : ∀ x, |g x| ≤ N) (n : ℕ)
    (x : Vec d) :
    |((dualityBump d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x| ≤ N := by
  rw [convolution_lsmul]
  have hψ := (dualityBump d n).integrable_normed (μ := (volume : Measure (Vec d)))
  calc |∫ t, (dualityBump d n).normed volume t • g (x - t)|
      ≤ ∫ t, (dualityBump d n).normed volume t * N := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hψ.mul_const N) (Eventually.of_forall fun t => ?_)
        rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg ((dualityBump d n).nonneg_normed t),
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg _) ((dualityBump d n).nonneg_normed t)
    _ = N := by rw [integral_mul_const, (dualityBump d n).integral_normed, one_mul]

private theorem tsupport_convolution_subset_cthickening {g : Vec d → ℝ} {K : Set (Vec d)}
    (hgK : ∀ x, x ∉ K → g x = 0) (n : ℕ) :
    tsupport ((dualityBump d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ⊆
      Metric.cthickening (1 / ((n : ℝ) + 1)) K := by
  refine closure_minimal ?_ Metric.isClosed_cthickening
  refine (support_convolution_subset _).trans ?_
  rw [(dualityBump d n).support_normed_eq]
  refine (add_subset_add_left (fun x hx => ?_ : Function.support g ⊆ K)).trans ?_
  · by_contra h
    exact hx (hgK x h)
  · rw [ball_add_zero]
    exact Metric.thickening_subset_cthickening _ _

/-- The core of the duality: on a measurable `S` inside a compact `K ⊆ U` where `F` is bounded,
`∫_S |F|² ≤ M²` if `|∑ᵢ ∫ Fᵢ φᵢ| ≤ M ‖φ‖_{L²}` for smooth compactly supported fields in `U`. -/
theorem setIntegral_euclideanSq_le_of_dual {U K S : Set (Vec d)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hS : MeasurableSet S) (hSK : S ⊆ K)
    {F : Vec d → Vec d} (hFloc : ∀ i, LocallyIntegrableOn (fun x => F x i) U) {N M : ℝ}
    (hN : 0 ≤ N) (hFN : ∀ x ∈ S, ∀ i, |F x i| ≤ N)
    (hdual : ∀ φ : Fin d → Vec d → ℝ, (∀ i, IsSpatialTest U (φ i)) →
      |∑ i, ∫ x, F x i * φ i x| ≤ M * Real.sqrt (∫ x, ∑ i, (φ i x) ^ 2)) :
    ∫ x in S, euclideanSq (F x) ≤ M ^ 2 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set K' := Metric.cthickening δ K with hK'def
  have hK'c : IsCompact K' :=
    Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hK.isBounded.cthickening
  have hK'm : MeasurableSet K' := Metric.isClosed_cthickening.measurableSet
  have hKK' : K ⊆ K' := Metric.self_subset_cthickening K
  -- `F` cut off outside `K'`, and the truncation `h = 1_S F`
  set F' : Fin d → Vec d → ℝ := fun i => K'.indicator (fun x => F x i) with hF'
  set h : Fin d → Vec d → ℝ := fun i => S.indicator (fun x => F x i) with hh
  have hF'int : ∀ i, Integrable (F' i) := fun i =>
    ((hFloc i).integrableOn_compact_subset hδU hK'c).integrable_indicator hK'm
  have hhint : ∀ i, Integrable (h i) := fun i =>
    (((hFloc i).integrableOn_compact_subset hKU hK).mono_set hSK).integrable_indicator hS
  have hhN : ∀ i x, |h i x| ≤ N := by
    intro i x
    by_cases hx : x ∈ S
    · simp only [hh, indicator_of_mem hx]
      exact hFN x hx i
    · simp only [hh, indicator_of_notMem hx, abs_zero]
      exact hN
  have hhK : ∀ i x, x ∉ K → h i x = 0 := fun i x hx =>
    indicator_of_notMem (fun hxS => hx (hSK hxS)) _
  -- the mollified fields
  set c : ℕ → Fin d → Vec d → ℝ := fun n i =>
    (dualityBump d n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h i with hc
  have hcsmooth : ∀ n i, ContDiff ℝ (⊤ : ℕ∞) (c n i) := fun n i =>
    (dualityBump d n).hasCompactSupport_normed.contDiff_convolution_left _
      (dualityBump d n).contDiff_normed (hhint i).locallyIntegrable
  have hcN : ∀ n i x, |c n i x| ≤ N := fun n i x => abs_convolution_le_of_abs_le (hhN i) n x
  have hev : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)
  have hcsupp : ∀ᶠ n : ℕ in atTop, ∀ i, tsupport (c n i) ⊆ K' := by
    filter_upwards [hev] with n hn i
    exact (tsupport_convolution_subset_cthickening (hhK i) n).trans
      (Metric.cthickening_mono hn.le K)
  have hczero : ∀ᶠ n : ℕ in atTop, ∀ i x, x ∉ K' → c n i x = 0 := by
    filter_upwards [hcsupp] with n hn i x hx
    exact image_eq_zero_of_notMem_tsupport fun h' => hx (hn i h')
  have hctest : ∀ᶠ n : ℕ in atTop, ∀ i, IsSpatialTest U (c n i) := by
    filter_upwards [hcsupp] with n hn i
    exact ⟨hcsmooth n i, hK'c.of_isClosed_subset (isClosed_tsupport _) (hn i),
      (hn i).trans hδU⟩
  -- almost everywhere convergence of the mollified fields
  have hφ0 : Tendsto (fun n : ℕ => (dualityBump d n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h'φ : ∀ᶠ n in atTop, (dualityBump d n).rOut ≤ 2 * (dualityBump d n).rIn :=
    Eventually.of_forall fun n => by
      show 1 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1) / 2)
      exact le_of_eq (by ring)
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i,
      Tendsto (fun n => c n i x) atTop (𝓝 (h i x)) :=
    ae_all_iff.2 fun i => ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := dualityBump d) (l := atTop) (K := 2) hφ0 h'φ (hhint i).locallyIntegrable
  -- the two limits
  have hFh : ∀ x, ∑ i, F' i x * h i x = S.indicator (fun x => euclideanSq (F x)) x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [hF', hh, indicator_of_mem hx, indicator_of_mem (hKK' (hSK hx))]
      rfl
    · simp only [hh, indicator_of_notMem hx, mul_zero, Finset.sum_const_zero]
  have hhh : ∀ x, ∑ i, h i x ^ 2 = S.indicator (fun x => euclideanSq (F x)) x := by
    intro x
    by_cases hx : x ∈ S
    · simp only [hh, indicator_of_mem hx, sq]
      rfl
    · simp only [hh, indicator_of_notMem hx]
      norm_num
  have hFhint : ∀ i, Integrable (fun x => F' i x * h i x) := fun i =>
    Integrable.mono' ((hF'int i).abs.mul_const N)
      ((hF'int i).aestronglyMeasurable.mul (hhint i).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_left (hhN i x) (abs_nonneg _))
  set X : ℝ := ∫ x in S, euclideanSq (F x) with hX
  have hXA : ∑ i, ∫ x, F' i x * h i x = X := by
    rw [← integral_finsetSum _ fun i _ => hFhint i, hX, ← integral_indicator hS]
    exact integral_congr_ae (Eventually.of_forall hFh)
  have hXB : ∫ x, ∑ i, h i x ^ 2 = X := by
    rw [hX, ← integral_indicator hS]
    exact integral_congr_ae (Eventually.of_forall hhh)
  have hA : Tendsto (fun n => ∑ i, ∫ x, F' i x * c n i x) atTop (𝓝 X) := by
    rw [← hXA]
    refine tendsto_finsetSum _ fun i _ => ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |F' i x| * N)
      (Eventually.of_forall fun n =>
        (hF'int i).aestronglyMeasurable.mul (hcsmooth n i).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_)
      ((hF'int i).abs.mul_const N) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hcN n i x) (abs_nonneg _)
    · filter_upwards [hae] with x hx
      exact (hx i).const_mul _
  have hB : Tendsto (fun n => ∫ x, ∑ i, c n i x ^ 2) atTop (𝓝 X) := by
    rw [← hXB]
    refine tendsto_integral_filter_of_dominated_convergence
      (K'.indicator fun _ => ∑ _i : Fin d, N ^ 2)
      (Eventually.of_forall fun n =>
        (continuous_finsetSum _ fun i _ => (hcsmooth n i).continuous.pow 2).aestronglyMeasurable)
      ?_ ((integrableOn_const (hK'c.measure_lt_top.ne)).integrable_indicator hK'm) ?_
    · filter_upwards [hczero] with n hn
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ K'
      · rw [indicator_of_mem hx, Real.norm_of_nonneg
          (Finset.sum_nonneg fun i _ => sq_nonneg _)]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq, sq]
        have := hcN n i x
        calc c n i x * c n i x ≤ |c n i x * c n i x| := le_abs_self _
          _ = |c n i x| * |c n i x| := abs_mul _ _
          _ ≤ N * N := mul_le_mul this this (abs_nonneg _) hN
      · have h0 : ∀ i, c n i x = 0 := fun i => hn i x hx
        simp [indicator_of_notMem hx, h0]
    · filter_upwards [hae] with x hx
      exact tendsto_finsetSum _ fun i _ => (hx i).pow 2
  -- equality of the pairings with `F` and with `F'` for large `n`
  have hpair : ∀ᶠ n : ℕ in atTop,
      ∑ i, ∫ x, F x i * c n i x = ∑ i, ∫ x, F' i x * c n i x := by
    filter_upwards [hczero] with n hn
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K'
    · simp only [hF', indicator_of_mem hx]
    · simp only [hn i x hx, mul_zero]
  have hle : |X| ≤ M * Real.sqrt X := by
    refine le_of_tendsto_of_tendsto hA.abs
      ((Real.continuous_sqrt.tendsto X).comp hB |>.const_mul M) ?_
    filter_upwards [hpair, hctest] with n hn hn'
    rw [← hn]
    exact hdual (c n) hn'
  have hX0 : 0 ≤ X := setIntegral_nonneg hS fun x _ => euclideanSq_nonneg' (F x)
  have hs := Real.sq_sqrt hX0
  have hs0 := Real.sqrt_nonneg X
  rw [abs_of_nonneg hX0] at hle
  nlinarith

/-- **The `L²` norm on a ball by testing** (library lemma): for a measurable, locally integrable
field `F` on `B_r(c)`, if `|∑ᵢ ∫ Fᵢ φᵢ| ≤ M ‖φ‖_{L²}` for every smooth field `φ` with compact
support in `B_r(c)`, then `∫_{B_r(c)} |F|² ≤ M²`. -/
theorem lintegral_ball_euclideanSq_le_of_dual (c : Vec d) {r : ℝ} (hr : 0 < r)
    {F : Vec d → Vec d} (hFm : Measurable F)
    (hFloc : ∀ i, LocallyIntegrableOn (fun x => F x i) (ball c r)) {M : ℝ}
    (hdual : ∀ φ : Fin d → Vec d → ℝ, (∀ i, IsSpatialTest (ball c r) (φ i)) →
      |∑ i, ∫ x, F x i * φ i x| ≤ M * Real.sqrt (∫ x, ∑ i, (φ i x) ^ 2)) :
    ∫⁻ x in ball c r, ENNReal.ofReal (euclideanSq (F x)) ≤ ENNReal.ofReal (M ^ 2) := by
  set K : ℕ → Set (Vec d) := fun n => {y | euclideanNorm (y - c) ≤ r - r / ((n : ℝ) + 2)}
    with hKdef
  set S : ℕ → Set (Vec d) := fun n => K n ∩ {y | ∀ i, |F y i| ≤ n} with hSdef
  have hcont : Continuous fun y : Vec d => euclideanNorm (y - c) :=
    continuous_euclideanNorm_vec.comp (continuous_id.sub continuous_const)
  have hKclosed : ∀ n, IsClosed (K n) := fun n => isClosed_le hcont continuous_const
  have hKU : ∀ n, K n ⊆ ball c r := by
    intro n y hy
    have : 0 < r / ((n : ℝ) + 2) := by positivity
    show euclideanNorm (y - c) < r
    have hy' : euclideanNorm (y - c) ≤ r - r / ((n : ℝ) + 2) := hy
    linarith
  have hKc : ∀ n, IsCompact (K n) := by
    intro n
    refine Metric.isCompact_of_isClosed_isBounded (hKclosed n)
      ((Metric.isBounded_closedBall (x := c) (r := r)).subset fun y hy => ?_)
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_coord_le_euclideanNorm (y - c) i).trans (le_of_lt (hKU n hy))
  have hSm : ∀ n, MeasurableSet (S n) := by
    intro n
    refine (hKclosed n).measurableSet.inter ?_
    have : {y : Vec d | ∀ i, |F y i| ≤ n} = ⋂ i, {y | |F y i| ≤ n} := by
      ext y
      simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      measurableSet_le (continuous_abs.measurable.comp ((measurable_pi_apply i).comp hFm))
        measurable_const
  have hmono : Monotone S := by
    intro n m hnm y hy
    refine ⟨?_, fun i => (hy.2 i).trans (by exact_mod_cast hnm)⟩
    have h1 : r / ((m : ℝ) + 2) ≤ r / ((n : ℝ) + 2) :=
      div_le_div_of_nonneg_left hr.le (by positivity) (by exact_mod_cast (by omega : n + 2 ≤ m + 2))
    have hy1 : euclideanNorm (y - c) ≤ r - r / ((n : ℝ) + 2) := hy.1
    show euclideanNorm (y - c) ≤ r - r / ((m : ℝ) + 2)
    linarith
  have hunion : (⋃ n, S n) = ball c r := by
    refine Subset.antisymm (iUnion_subset fun n => (inter_subset_left).trans (hKU n)) ?_
    intro y hy
    have hy' : euclideanNorm (y - c) < r := hy
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - euclideanNorm (y - c)) + ∑ i, |F y i|)
    have hpos : 0 < r - euclideanNorm (y - c) := by linarith
    have hB : 0 ≤ ∑ i, |F y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    refine mem_iUnion.2 ⟨n, ?_, fun i => ?_⟩
    · show euclideanNorm (y - c) ≤ r - r / ((n : ℝ) + 2)
      have h1 : r / (r - euclideanNorm (y - c)) < (n : ℝ) + 2 := by linarith
      have h2 : r / ((n : ℝ) + 2) ≤ r - euclideanNorm (y - c) := by
        rw [div_lt_iff₀ hpos] at h1
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · have := Finset.single_le_sum (f := fun i => |F y i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
      show |F y i| ≤ (n : ℝ)
      have hr0 : 0 ≤ r / (r - euclideanNorm (y - c)) := div_nonneg hr.le hpos.le
      linarith
  have hsqc : Continuous fun v : Vec d => euclideanSq v := by
    unfold euclideanSq dot
    fun_prop
  rw [← hunion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun n => ?_
  have hfin : volume (S n) ≠ ⊤ :=
    (measure_mono ((inter_subset_left).trans subset_rfl)).trans_lt (hKc n).measure_lt_top |>.ne
  have hint : IntegrableOn (fun x => euclideanSq (F x)) (S n) := by
    refine Measure.integrableOn_of_bounded (M := ∑ _i : Fin d, (n : ℝ) * n) hfin
      (hsqc.measurable.comp hFm).aestronglyMeasurable ?_
    refine (ae_restrict_iff' (hSm n)).2 (Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_of_nonneg (euclideanSq_nonneg' _)]
    show ∑ i, F x i * F x i ≤ _
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hx.2 i
    calc F x i * F x i ≤ |F x i| * |F x i| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ n * n := mul_le_mul h1 h1 (abs_nonneg _) (Nat.cast_nonneg n)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => euclideanSq_nonneg' (F x))]
  refine ENNReal.ofReal_le_ofReal ?_
  exact setIntegral_euclideanSq_le_of_dual (isOpen_ball c r) (hKc n) (hKU n) (hSm n)
    inter_subset_left hFloc (Nat.cast_nonneg n) (fun x hx i => hx.2 i) hdual

end Duality

section TimeShift

theorem preimage_timeShift_prod (h ε T : ℝ) (U : Set (Vec d)) :
    (fun z : Vec d × ℝ => (z.1, z.2 + h)) ⁻¹' (U ×ˢ Icc (ε + h) (T + h)) = U ×ˢ Icc ε T := by
  ext z
  simp

/-- The time translate `(x, τ) ↦ u(x, τ + h)` of a function of `H¹_par(U × [ε + h, T + h])`. -/
def parH1TimeShiftOn {U : Set (Vec d)} (hU : MeasurableSet U) {ε T : ℝ} (h : ℝ)
    (u : PDE.ParH1Function U (Icc (ε + h) (T + h))) : PDE.ParH1Function U (Icc ε T) where
  toFun z := u.toFun (z.1, z.2 + h)
  grad z := u.grad (z.1, z.2 + h)
  memL2 := by
    have := u.memL2.comp_measurePreserving ((measurePreserving_timeShift (d := d) h).restrict_preimage
      (hU.prod measurableSet_Icc))
    rwa [preimage_timeShift_prod] at this
  gradMemL2 i := by
    have := (u.gradMemL2 i).comp_measurePreserving
      ((measurePreserving_timeShift (d := d) h).restrict_preimage (hU.prod measurableSet_Icc))
    rwa [preimage_timeShift_prod] at this
  sliceWeakGradient := by
    have hmt : MeasurePreserving (fun τ : ℝ => τ + h) (volume.restrict (Icc ε T))
        (volume.restrict (Icc (ε + h) (T + h))) := by
      have := (measurePreserving_add_right (volume : Measure ℝ) h).restrict_preimage
        (measurableSet_Icc (a := ε + h) (b := T + h))
      rwa [preimage_add_const_Icc, add_sub_cancel_right, add_sub_cancel_right] at this
    exact hmt.quasiMeasurePreserving.ae u.sliceWeakGradient
  sliceL2loc τ hτ K hK hKU :=
    u.sliceL2loc (τ + h) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ K hK hKU
  weakCont ψ hψ :=
    (u.weakCont ψ hψ).comp (continuous_id.add continuous_const).continuousOn
      fun τ (hτ : τ ∈ Icc ε T) =>
        show τ + h ∈ Icc (ε + h) (T + h) from ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

theorem parH1TimeShiftOn_toFun {U : Set (Vec d)} (hU : MeasurableSet U) {ε T : ℝ} (h : ℝ)
    (u : PDE.ParH1Function U (Icc (ε + h) (T + h))) (z : Vec d × ℝ) :
    (parH1TimeShiftOn hU h u).toFun z = u.toFun (z.1, z.2 + h) := rfl

theorem parH1TimeShiftOn_grad {U : Set (Vec d)} (hU : MeasurableSet U) {ε T : ℝ} (h : ℝ)
    (u : PDE.ParH1Function U (Icc (ε + h) (T + h))) (z : Vec d × ℝ) :
    (parH1TimeShiftOn hU h u).grad z = u.grad (z.1, z.2 + h) := rfl

/-- **The time translate of a weak solution** of `(∂ₜ - ∇·a∇)u = 0` (the coefficient field does
not depend on time) is a weak solution. -/
theorem isParabolicSolution_parH1TimeShiftOn {Λ : ℝ} (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hU : MeasurableSet U) {ε T h : ℝ}
    {u : PDE.ParH1Function U (Icc (ε + h) (T + h))}
    (hu : IsParabolicSolution a U (Icc (ε + h) (T + h)) u (fun _ => 0)) :
    IsParabolicSolution a U (Icc ε T) (parH1TimeShiftOn hU h u) (fun _ => 0) := by
  intro φ
  set c : Vec d × ℝ := ((0 : Vec d), -h) with hc
  have hfun : (fun w : Vec d × ℝ => φ.toFun (w.1, w.2 - h)) = fun w => φ.toFun (w + c) := by
    funext w
    congr 1
    ext <;> simp [hc, sub_eq_add_neg]
  have hsupp : tsupport (fun w : Vec d × ℝ => φ.toFun (w.1, w.2 - h)) ⊆
      U ×ˢ interior (Icc (ε + h) (T + h)) := by
    rw [hfun, show (fun w => φ.toFun (w + c)) = φ.toFun ∘ (Homeomorph.addRight c) from rfl,
      tsupport_comp_eq_preimage]
    intro w hw
    have h1 := φ.tsupport_subset hw
    rw [interior_Icc] at h1 ⊢
    simp only [Homeomorph.coe_addRight, Prod.snd_add, Prod.fst_add, hc, mem_Ioo, mem_prod,
      add_zero] at h1
    exact ⟨h1.1, by linarith [h1.2.1], by linarith [h1.2.2]⟩
  let ψ : PDE.ParTestFunction U (interior (Icc (ε + h) (T + h))) :=
    { toFun := fun w => φ.toFun (w.1, w.2 - h)
      contDiff := φ.contDiff.comp (by fun_prop)
      hasCompactSupport := by
        rw [hfun, show (fun w => φ.toFun (w + c)) = φ.toFun ∘ (Homeomorph.addRight c) from rfl]
        exact φ.hasCompactSupport.comp_homeomorph _
      tsupport_subset := hsupp }
  obtain ⟨hI, h0⟩ := hu ψ
  have hder : ∀ z : Vec d × ℝ, fderiv ℝ ψ.toFun (z.1, z.2 + h) = fderiv ℝ φ.toFun z := by
    intro z
    show fderiv ℝ (fun w : Vec d × ℝ => φ.toFun (w.1, w.2 - h)) (z.1, z.2 + h) = _
    rw [hfun, fderiv_comp_add_right]
    congr 1
    ext <;> simp [hc]
  set F : Vec d × ℝ → ℝ := fun z => -(u.toFun z * PDE.parTimeDeriv ψ.toFun z) +
      dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) (PDE.parSpaceGrad ψ.toFun z)
    with hF
  have heq : ∀ z : Vec d × ℝ,
      -((parH1TimeShiftOn hU h u).toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec ((parH1TimeShiftOn hU h u).grad z) + (fun _ => (0 : Vec d)) z)
          (PDE.parSpaceGrad φ.toFun z) = F (z.1, z.2 + h) := by
    intro z
    simp only [hF]
    unfold PDE.parTimeDeriv PDE.parSpaceGrad
    simp only [hder, parH1TimeShiftOn_toFun, parH1TimeShiftOn_grad]
  have hmp := measurePreserving_timeShift (d := d) h
  have hemb : MeasurableEmbedding (fun z : Vec d × ℝ => (z.1, z.2 + h)) :=
    (timeShiftEquiv h).measurableEmbedding
  have hS := preimage_timeShift_prod (d := d) h ε T U
  refine ⟨?_, ?_⟩
  · have := (hmp.integrableOn_comp_preimage hemb).2 hI
    rw [hS] at this
    exact this.congr_fun (fun z _ => (heq z).symm) (hU.prod measurableSet_Icc)
  · have := hmp.setIntegral_preimage_emb hemb F (U ×ˢ Icc (ε + h) (T + h))
    rw [hS] at this
    simp_rw [heq]
    rw [this, h0]

end TimeShift

section Cylinder

variable {Λ : ℝ}

/-- **A solution in `(0, ∞) × ℝ^d` on the centred cylinder of Lemma 8.2**: for `ρ > 0`,
`ρ² < t₀` and `x₀ ∈ ℝ^d`, `(x, s) ↦ v(x₀ + x, t₀ + s)` with gradient `Dv(x₀ + x, t₀ + s)` is (the
representative of) a weak solution of the equation of the translated field `T_{x₀} a` in
`B_ρ × (-ρ², 0]`. -/
theorem exists_cylinder_of_isHalfSpaceParabolicSolution (a : CoefficientField d Λ)
    {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d} (hv : IsHalfSpaceParabolicSolution a v Dv)
    (x₀ : Vec d) {t₀ ρ : ℝ} (hρ : 0 < ρ) (hρt : ρ ^ 2 < t₀) :
    ∃ u : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-ρ ^ 2) 0),
      (∀ w ∈ ball (0 : Vec d) ρ ×ˢ Icc (-ρ ^ 2) 0,
        u.toFun w = v (x₀ + w.1, w.2 + t₀) ∧ u.grad w = Dv (x₀ + w.1, w.2 + t₀)) ∧
      IsParabolicSolution (translate x₀ a) (ball 0 ρ) (Ioc (-ρ ^ 2) 0) u (fun _ => 0) := by
  have hv' := isHalfSpaceParabolicSolution_translate a x₀ hv
  obtain ⟨u₁, hu₁, hs₁⟩ := hv' ρ hρ (-ρ ^ 2 + t₀) (0 + t₀) (by linarith) (by nlinarith)
  have hB : MeasurableSet (ball (0 : Vec d) ρ) := by
    rw [ball_eq_euclideanBall 0 hρ]
    exact PDE.measurableSet_euclideanBall 0 ρ
  set u₂ := parH1TimeShiftOn hB t₀ u₁
  have hs₂ := isParabolicSolution_parH1TimeShiftOn (translate x₀ a) hB hs₁
  refine ⟨PDE.Parabolic.NashLower.restrictParH1 (subset_refl _) Ioc_subset_Icc_self u₂,
    fun w hw => ?_, ?_⟩
  · have hw' : (w.1, w.2 + t₀) ∈ ball (0 : Vec d) ρ ×ˢ Icc (-ρ ^ 2 + t₀) (0 + t₀) :=
      ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    exact hu₁ _ hw'
  · intro φ
    obtain ⟨hint, hzero⟩ := PDE.Parabolic.NashLower.isParabolicWeakSolution_restrict
      (subset_refl _) Ioc_subset_Icc_self
      (isParabolicWeakSolution_of_isParabolicSolution (translate x₀ a) hs₂) φ
    have hfun : ∀ w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-ρ ^ 2) 0),
        PDE.parWeakIntegrand (fun p : Vec d × ℝ => translate x₀ a p.1) w φ.toFun =
          fun p => -(w.toFun p * PDE.parTimeDeriv φ.toFun p) +
            dot ((translate x₀ a p.1).mulVec (w.grad p) + (fun _ => (0 : Vec d)) p)
              (PDE.parSpaceGrad φ.toFun p) := by
      intro w
      funext p
      simp only [PDE.parWeakIntegrand, add_zero]
      rfl
    rw [hfun] at hint hzero
    exact ⟨hint, hzero⟩

end Cylinder

section FixedTime

private theorem continuous_euclideanSq' : Continuous fun v : Vec d => euclideanSq v := by
  unfold euclideanSq dot
  fun_prop

/-- Cauchy–Schwarz against a field with `∫_B |G|² ≤ M²`, for continuous compactly supported
`φ` vanishing off `B`. -/
theorem abs_sum_integral_mul_le_of_lintegral {B : Set (Vec d)} (hB : MeasurableSet B)
    {G : Vec d → Vec d} (hGm : Measurable G) {M : ℝ} (hM : 0 ≤ M)
    (hG : ∫⁻ x in B, ENNReal.ofReal (euclideanSq (G x)) ≤ ENNReal.ofReal (M ^ 2))
    (φ : Fin d → Vec d → ℝ) (hφc : ∀ i, Continuous (φ i)) (hφs : ∀ i, HasCompactSupport (φ i))
    (hφB : ∀ i x, x ∉ B → φ i x = 0) :
    |∑ i, ∫ x, G x i * φ i x| ≤ M * Real.sqrt (∫ x, ∑ i, (φ i x) ^ 2) := by
  set Φ : Vec d → Vec d := fun x i => φ i x with hΦ
  have hΦc : Continuous Φ := continuous_pi hφc
  have hGsq_meas : Measurable fun x => euclideanSq (G x) := continuous_euclideanSq'.measurable.comp hGm
  have hGsq : IntegrableOn (fun x => euclideanSq (G x)) B := by
    refine ⟨hGsq_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => euclideanSq_nonneg' (G x))]
    exact hG.trans_lt ENNReal.ofReal_lt_top
  have hKc : IsCompact (⋃ i, tsupport (φ i)) := isCompact_iUnion fun i => hφs i
  have hΦsq_eq : ∀ x, euclideanSq (Φ x) = ∑ i, (φ i x) ^ 2 := fun x => by
    simp only [euclideanSq, dot, hΦ, sq]
  have hΦsq : Integrable fun x => ∑ i, (φ i x) ^ 2 := by
    refine (continuous_finsetSum _ fun i _ => (hφc i).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hKc fun x hx => ?_)
    have h0 : ∀ i, φ i x = 0 := fun i =>
      image_eq_zero_of_notMem_tsupport fun h => hx (mem_iUnion.2 ⟨i, h⟩)
    simp [h0]
  have hpt : ∀ i x, |G x i * φ i x| ≤ (euclideanSq (G x) + ∑ j, (φ j x) ^ 2) / 2 := by
    intro i x
    have h1 := abs_coord_le_euclideanNorm (G x) i
    have h2 := abs_coord_le_euclideanNorm (Φ x) i
    have e1 := euclideanSq_eq_euclideanNorm_sq (G x)
    have e2 := euclideanSq_eq_euclideanNorm_sq (Φ x)
    rw [hΦsq_eq] at e2
    rw [abs_mul]
    have hn1 := Real.sqrt_nonneg (euclideanSq (G x))
    have : |G x i| * |φ i x| ≤ euclideanNorm (G x) * euclideanNorm (Φ x) :=
      mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [sq_nonneg (euclideanNorm (G x) - euclideanNorm (Φ x))]
  have hint : ∀ i, IntegrableOn (fun x => G x i * φ i x) B := fun i =>
    Integrable.mono' ((hGsq.add hΦsq.integrableOn).div_const 2)
      ((((measurable_pi_apply i).comp hGm).mul (hφc i).measurable).aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hpt i x)
  have hsum : ∑ i, ∫ x, G x i * φ i x = ∫ x in B, dot (G x) (Φ x) := by
    have : ∀ i, ∫ x, G x i * φ i x = ∫ x in B, G x i * φ i x := fun i =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [hφB i x hx]).symm
    simp_rw [this]
    rw [← integral_finsetSum _ fun i _ => hint i]
    rfl
  rw [hsum]
  -- Hölder with `p = q = 2`
  have hmemG : MemLp (fun x => euclideanNorm (G x)) (ENNReal.ofReal 2) (volume.restrict B) := by
    rw [ENNReal.ofReal_ofNat]
    refine (memLp_two_iff_integrable_sq
      (continuous_euclideanNorm_vec.comp_aestronglyMeasurable hGm.aestronglyMeasurable)).2 ?_
    exact hGsq.congr_fun (fun x _ => euclideanSq_eq_euclideanNorm_sq (G x)) hB
  have hmemΦ : MemLp (fun x => euclideanNorm (Φ x)) (ENNReal.ofReal 2) (volume.restrict B) := by
    rw [ENNReal.ofReal_ofNat]
    refine (memLp_two_iff_integrable_sq
      (continuous_euclideanNorm_vec.comp hΦc).aestronglyMeasurable).2 ?_
    exact hΦsq.integrableOn.congr_fun
      (fun x _ => by
        show ∑ i, φ i x ^ 2 = euclideanNorm (Φ x) ^ 2
        rw [← hΦsq_eq, euclideanSq_eq_euclideanNorm_sq]) hB
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => Real.sqrt_nonneg _)
    (Eventually.of_forall fun x => Real.sqrt_nonneg _) hmemG hmemΦ
  have hsq2 : ∀ v : Vec d, Real.sqrt (euclideanSq v) ^ 2 = euclideanSq v := fun v =>
    Real.sq_sqrt (euclideanSq_nonneg' v)
  simp only [Real.rpow_two, hsq2] at hH
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  have hA : ∫ x in B, euclideanSq (G x) ≤ M ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg M), ofReal_integral_eq_lintegral_ofReal hGsq
      (Eventually.of_forall fun x => euclideanSq_nonneg' (G x))]
    exact hG
  have hP : ∫ x in B, euclideanSq (Φ x) ≤ ∫ x, ∑ i, (φ i x) ^ 2 := by
    simp_rw [hΦsq_eq]
    exact setIntegral_le_integral hΦsq (Eventually.of_forall fun x =>
      Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hsA : Real.sqrt (∫ x in B, euclideanSq (G x)) ≤ M := by
    rw [← Real.sqrt_sq hM]
    exact Real.sqrt_le_sqrt hA
  have hsP := Real.sqrt_le_sqrt hP
  calc |∫ x in B, dot (G x) (Φ x)| ≤ ∫ x in B, |dot (G x) (Φ x)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in B, euclideanNorm (G x) * euclideanNorm (Φ x) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) ?_
          (Eventually.of_forall fun x => abs_dot_le_euclideanNorm_mul_euclideanNorm _ _)
        exact Integrable.mono' ((hGsq.add hΦsq.integrableOn).div_const 2)
          ((continuous_euclideanNorm_vec.comp_aestronglyMeasurable hGm.aestronglyMeasurable).mul
            (continuous_euclideanNorm_vec.comp hΦc).aestronglyMeasurable)
          (Eventually.of_forall fun x => by
            have hn : 0 ≤ euclideanNorm (G x) * euclideanNorm (Φ x) :=
              mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            rw [Real.norm_of_nonneg hn]
            show _ ≤ (euclideanSq (G x) + ∑ i, φ i x ^ 2) / 2
            have e1 := euclideanSq_eq_euclideanNorm_sq (G x)
            have e2 := euclideanSq_eq_euclideanNorm_sq (Φ x)
            rw [hΦsq_eq] at e2
            nlinarith [sq_nonneg (euclideanNorm (G x) - euclideanNorm (Φ x))])
    _ ≤ Real.sqrt (∫ x in B, euclideanSq (G x)) * Real.sqrt (∫ x in B, euclideanSq (Φ x)) := hH
    _ ≤ M * Real.sqrt (∫ x, ∑ i, (φ i x) ^ 2) :=
        mul_le_mul hsA hsP (Real.sqrt_nonneg _) hM

/-- **From almost every time slice to a fixed time** (library lemma). Let `u` be a function of
`H¹_par(B_ρ × (-ρ², 0])` whose gradient is (on the cylinder) a measurable `G`, with
`∫_{B_R} |G(·, s)|² ≤ M²` for almost every `s ∈ (-R², 0]`, `R ≤ ρ`. If `f₀ = u(·, 0)` on `B_ρ` has
the weak gradient `F₀` in `ℝ^d`, then `∫_{B_R} |F₀|² ≤ M²`: testing against `φ ∈ C_c^∞(B_R)`,
`∫ F₀ · φ = -∫ f₀ div φ` is the limit as `s ↑ 0` of `-∫ u(·, s) div φ = ∫ ∇u(·, s) · φ` along good
times (weak continuity of `t ↦ ∫ u(·, t) ψ`), and the bound passes to the limit
(`lintegral_ball_euclideanSq_le_of_dual`). -/
theorem lintegral_ball_le_of_ae_slice {ρ R M : ℝ} (hR : 0 < R) (hRρ : R ≤ ρ) (hM : 0 ≤ M)
    (u : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-ρ ^ 2) 0))
    {f₀ : Vec d → ℝ} {F₀ : Vec d → Vec d} (hF₀m : Measurable F₀)
    (hwg : HasWeakGradient univ f₀ F₀)
    (hu₀ : ∀ x ∈ ball (0 : Vec d) ρ, u.toFun (x, 0) = f₀ x)
    {G : Vec d × ℝ → Vec d} (hGm : Measurable G)
    (hG : ∀ w ∈ ball (0 : Vec d) ρ ×ˢ Ioc (-ρ ^ 2) 0, u.grad w = G w)
    (hbd : ∀ᵐ s ∂(volume.restrict (Ioc (-R ^ 2) (0 : ℝ))),
      ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (euclideanSq (G (x, s))) ≤
        ENNReal.ofReal (M ^ 2)) :
    ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (euclideanSq (F₀ x)) ≤ ENNReal.ofReal (M ^ 2) := by
  refine lintegral_ball_euclideanSq_le_of_dual 0 hR hF₀m
    (fun i => ((hwg i).2.1).mono_set (subset_univ _)) ?_
  intro φ hφ
  have hBR : ball (0 : Vec d) R ⊆ ball 0 ρ := fun x hx =>
    show euclideanNorm (x - 0) < ρ from lt_of_lt_of_le hx hRρ
  have hρ : 0 < ρ := lt_of_lt_of_le hR hRρ
  have hRρ2 : -ρ ^ 2 ≤ -R ^ 2 := by nlinarith
  have hBm : MeasurableSet (ball (0 : Vec d) ρ) := (isOpen_ball 0 ρ).measurableSet
  set ψ : Fin d → Vec d → ℝ := fun i => coordinateDerivative i (φ i) with hψdef
  have hψc : ∀ i, Continuous (ψ i) := fun i =>
    ((hφ i).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ0 : ∀ i x, x ∉ tsupport (φ i) → ψ i x = 0 := by
    intro i x hx
    simp [hψdef, coordinateDerivative, fderiv_of_notMem_tsupport ℝ hx]
  have hψcs : ∀ i, HasCompactSupport (ψ i) := fun i => HasCompactSupport.intro (hφ i).2.1 (hψ0 i)
  have hψL2 : ∀ i, PDE.IsL2c (ball (0 : Vec d) ρ) (ψ i) := fun i =>
    ⟨(hψc i).memLp_of_hasCompactSupport (hψcs i), tsupport (φ i), (hφ i).2.1,
      (hφ i).2.2.trans hBR, hψ0 i⟩
  have hψout : ∀ i x, x ∉ ball (0 : Vec d) ρ → ψ i x = 0 := fun i x hx =>
    hψ0 i x fun h => hx (hBR ((hφ i).2.2 h))
  have hφout : ∀ i x, x ∉ ball (0 : Vec d) R → φ i x = 0 := fun i x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ((hφ i).2.2 h)
  set T : ℝ → ℝ := fun s => ∑ i, ∫ x in ball (0 : Vec d) ρ, u.toFun (x, s) * ψ i x with hTdef
  have hT : ContinuousOn T (Ioc (-ρ ^ 2) 0) :=
    continuousOn_finsetSum _ fun i _ => u.weakCont (ψ i) (hψL2 i)
  have hT0 : T 0 = -∑ i, ∫ x, F₀ x i * φ i x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw := (hwg i).2.2 (φ i) ⟨(hφ i).1, (hφ i).2.1, subset_univ _⟩
    have hcg : EqOn (fun x => u.toFun (x, 0) * ψ i x) (fun x => f₀ x * ψ i x)
        (ball (0 : Vec d) ρ) := fun x hx => by simp only [hu₀ x hx]
    rw [setIntegral_congr_fun hBm hcg, setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx => by simp [hψout i x hx]]
    simpa [Measure.restrict_univ] using hw
  -- good times
  have hgood : ∀ᵐ s ∂(volume.restrict (Ioc (-R ^ 2) (0 : ℝ))),
      s ∈ Ioc (-R ^ 2) (0 : ℝ) ∧ |T s| ≤ M * Real.sqrt (∫ x, ∑ i, (φ i x) ^ 2) := by
    have hsw := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hRρ2)
      u.sliceWeakGradient
    filter_upwards [hsw, hbd, ae_restrict_mem measurableSet_Ioc] with s hs hb hsI
    refine ⟨hsI, ?_⟩
    have hsI' : s ∈ Ioc (-ρ ^ 2) (0 : ℝ) := Ioc_subset_Ioc_left hRρ2 hsI
    have hTs : T s = -∑ i, ∫ x, G (x, s) i * φ i x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hw := hs i (φ i) (hφ i).1 (hφ i).2.1 ((hφ i).2.2.trans hBR)
      have e1 : ∫ x in ball (0 : Vec d) ρ, u.toFun (x, s) * ψ i x =
          ∫ x in ball (0 : Vec d) ρ, PDE.parSlice u.toFun s x * fderiv ℝ (φ i) x (PDE.basisVec i) := rfl
      rw [e1, hw]
      congr 1
      have hcg : EqOn (fun x => (fun x => PDE.parSlice u.grad s x i) x * φ i x)
          (fun x => G (x, s) i * φ i x) (ball (0 : Vec d) ρ) := fun x hx => by
        simp only [PDE.parSlice, hG (x, s) ⟨hx, hsI'⟩]
      rw [setIntegral_congr_fun hBm hcg]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [hφout i x fun h => hx (hBR h)]
    rw [hTs, abs_neg]
    exact abs_sum_integral_mul_le_of_lintegral (isOpen_ball 0 R).measurableSet
      (hGm.comp (measurable_id.prodMk measurable_const)) hM hb φ (fun i => (hφ i).1.continuous)
      (fun i => (hφ i).2.1) hφout
  -- pass to `s = 0`
  have hcw : ContinuousWithinAt T (Ioc (-ρ ^ 2) 0) 0 :=
    hT 0 ⟨by nlinarith, le_rfl⟩
  rw [← abs_neg, ← hT0]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨δ, hδ, hδT⟩ := Metric.continuousWithinAt_iff.1 hcw ε hε
  set η := min δ (R ^ 2) with hη
  have hη0 : 0 < η := lt_min hδ (by positivity)
  have hsub : Ioo (-η) (0 : ℝ) ⊆ Ioc (-R ^ 2) 0 := fun s hs =>
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hs.1, hs.2.le⟩
  have hne : (ae (volume.restrict (Ioo (-η) (0 : ℝ)))).NeBot :=
    ae_restrict_neBot.2 (by rw [Real.volume_Ioo]; simp [hη0])
  obtain ⟨s, ⟨-, hs⟩, hsI⟩ := ((ae_restrict_of_ae_restrict_of_subset hsub hgood).and
    (ae_restrict_mem measurableSet_Ioo)).exists
  have hdist : dist (T s) (T 0) < ε :=
    hδT (Ioc_subset_Ioc_left hRρ2 (hsub hsI))
      (by rw [Real.dist_eq, sub_zero, abs_of_neg hsI.2]; linarith [hsI.1, min_le_left δ (R ^ 2)])
  rw [Real.dist_eq] at hdist
  have := abs_sub_abs_le_abs_sub (T 0) (T s)
  rw [abs_sub_comm] at hdist
  linarith

end FixedTime

end QSH
