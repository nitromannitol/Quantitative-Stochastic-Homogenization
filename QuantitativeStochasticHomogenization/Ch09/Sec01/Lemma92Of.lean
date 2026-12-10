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

theorem preimage_timeShift_prod_Icc (h ε T : ℝ) (U : Set (Vec d)) :
    (fun z : Vec d × ℝ => (z.1, z.2 + h)) ⁻¹' (U ×ˢ Icc (ε + h) (T + h)) = U ×ˢ Icc ε T := by
  ext z
  simp

/-- The time translate `(x, τ) ↦ u(x, τ + h)` of a function of `H¹_par(U × [ε + h, T + h])`. -/
def parH1TimeShiftOn {U : Set (Vec d)} (hU : MeasurableSet U) {ε T : ℝ} (h : ℝ)
    (u : PDE.ParH1Function U (Icc (ε + h) (T + h))) : PDE.ParH1Function U (Icc ε T) where
  toFun z := u.toFun (z.1, z.2 + h)
  grad z := u.grad (z.1, z.2 + h)
  memL2 := by
    have := u.memL2.comp_measurePreserving
      ((measurePreserving_timeShift (d := d) h).restrict_preimage (hU.prod measurableSet_Icc))
    rwa [preimage_timeShift_prod_Icc] at this
  gradMemL2 i := by
    have := (u.gradMemL2 i).comp_measurePreserving
      ((measurePreserving_timeShift (d := d) h).restrict_preimage (hU.prod measurableSet_Icc))
    rwa [preimage_timeShift_prod_Icc] at this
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
  have hS := preimage_timeShift_prod_Icc (d := d) h ε T U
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
  have hGsq_meas : Measurable fun x => euclideanSq (G x) :=
    continuous_euclideanSq'.measurable.comp hGm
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
          ∫ x in ball (0 : Vec d) ρ,
            PDE.parSlice u.toFun s x * fderiv ℝ (φ i) x (PDE.basisVec i) := rfl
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

section SliceBound

variable {Λ : ℝ}

private theorem integrableOn_euclideanSq_grad {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) :
    IntegrableOn (fun w => euclideanSq (u.grad w)) (U ×ˢ I) := by
  have h : ∀ i, Integrable (fun w => u.grad w i * u.grad w i) (volume.restrict (U ×ˢ I)) :=
    fun i => by simpa [sq] using (u.gradMemL2 i).integrable_sq
  have := integrable_finsetSum Finset.univ fun i _ => h i
  unfold IntegrableOn
  simpa [euclideanSq, dot, Finset.sum_apply] using this

/-- **Lemma 8.2 at a fixed time, for a solution in `(0, ∞) × ℝ^d`** (library form of the step
"Lemma 8.2" of AKM.txt 21667-21678): if `(∂ₜ - ∇·a∇)v = 0` in `(0, ∞) × ℝ^d` with a measurable
gradient `Dv`, `(2R)² < t` and `Dv(·, t)` is the weak gradient of `v(·, t)`, then
`∫_{B_R(y)} |∇v(t, ·)|² ≤ |B_R| (C₂ ‖∇v‖_{L̲²(Q_{2R}(t, y))})²`, with `C₂` the constant of
Lemma 8.2. -/
theorem exists_lintegral_ball_slice_le (d : ℕ) (Λ : ℝ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ (a : CoefficientField d Λ) (v : Vec d × ℝ → ℝ)
      (Dv : Vec d × ℝ → Vec d), IsHalfSpaceParabolicSolution a v Dv → Measurable Dv →
      ∀ (t : ℝ) (y : Vec d) (R : ℝ), 0 < R → (2 * R) ^ 2 < t →
      HasWeakGradient univ (fun x => v (x, t)) (fun x => Dv (x, t)) →
      ∫⁻ x in ball y R, ENNReal.ofReal (euclideanSq (Dv (x, t))) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) R) *
          (C₂ * vectorRms volume (parabolicCylinder d (2 * R))
            (fun w => Dv (y + w.1, w.2 + t))) ^ 2) := by
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2 d Λ
  refine ⟨C₂, hC₂, fun a v Dv hv hDm t y R hR hRt hwg => ?_⟩
  have h2R : 0 < 2 * R := by positivity
  obtain ⟨u, hu, hsol⟩ := exists_cylinder_of_isHalfSpaceParabolicSolution a hv y h2R hRt
  have h8 := h82 (translate y a) R hR u hsol
  set Gf : Vec d × ℝ → Vec d := fun w => Dv (y + w.1, w.2 + t) with hGfdef
  have hGfm : Measurable Gf :=
    hDm.comp ((measurable_const.add measurable_fst).prodMk (measurable_snd.add_const t))
  set Q := parabolicCylinder d (2 * R) with hQdef
  have hQm : MeasurableSet Q :=
    (isOpen_ball (0 : Vec d) (2 * R)).measurableSet.prod measurableSet_Ioc
  have hugrad : ∀ w ∈ Q, u.grad w = Gf w := fun w hw =>
    (hu w ⟨hw.1, Ioc_subset_Icc_self hw.2⟩).2
  have hrmsQ : vectorRms volume Q u.grad = vectorRms volume Q Gf := by
    unfold vectorRms
    congr 1
    exact setAverage_congr_fun hQm (Eventually.of_forall fun w hw => by rw [hugrad w hw])
  set Mq := C₂ * vectorRms volume Q Gf with hMq
  have hMq0 : 0 ≤ Mq := mul_nonneg hC₂.le (Real.sqrt_nonneg _)
  -- almost every slice is square integrable on `B_R`
  have hQint : IntegrableOn (fun w => euclideanSq (Gf w)) Q :=
    (integrableOn_euclideanSq_grad u).congr_fun (fun w hw => by simp only [hugrad w hw]) hQm
  have hprod : volume.restrict Q =
      (volume.restrict (ball (0 : Vec d) (2 * R))).prod
        (volume.restrict (Ioc (-(2 * R) ^ 2) 0)) := by
    rw [hQdef, parabolicCylinder, Measure.volume_eq_prod, Measure.prod_restrict]
  have hslice : ∀ᵐ s ∂(volume.restrict (Ioc (-(2 * R) ^ 2) (0 : ℝ))),
      Integrable (fun x => euclideanSq (Gf (x, s)))
        (volume.restrict (ball (0 : Vec d) (2 * R))) := by
    have h := hQint
    rw [IntegrableOn, hprod] at h
    exact h.prod_left_ae
  have hRR : -(2 * R) ^ 2 ≤ -R ^ 2 := by nlinarith
  have hBsub : ball (0 : Vec d) R ⊆ ball 0 (2 * R) := fun x hx =>
    show euclideanNorm (x - 0) < 2 * R from lt_of_lt_of_le hx (by linarith)
  have hbd : ∀ᵐ s ∂(volume.restrict (Ioc (-R ^ 2) (0 : ℝ))),
      ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (euclideanSq (Gf (x, s))) ≤
        ENNReal.ofReal ((Real.sqrt (volume.real (ball (0 : Vec d) R)) * Mq) ^ 2) := by
    filter_upwards [h8, ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hRR) hslice,
      ae_restrict_mem measurableSet_Ioc] with s h1 h2 hs
    have hsI : s ∈ Icc (-(2 * R) ^ 2) (0 : ℝ) := ⟨by linarith [hs.1], hs.2⟩
    have hint : IntegrableOn (fun x => euclideanSq (Gf (x, s))) (ball (0 : Vec d) R) :=
      h2.mono_measure (Measure.restrict_mono hBsub le_rfl)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => euclideanSq_nonneg' _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hBpos : 0 < volume.real (ball (0 : Vec d) R) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 hR) (volume_ball_ne_top' 0 R)
    have hrms : vectorRms volume (ball (0 : Vec d) R) (fun x => u.grad (x, s)) =
        vectorRms volume (ball (0 : Vec d) R) (fun x => Gf (x, s)) := by
      unfold vectorRms
      congr 1
      exact setAverage_congr_fun (isOpen_ball 0 R).measurableSet
        (Eventually.of_forall fun x hx => by simp only [(hu (x, s) ⟨hBsub hx, hsI⟩).2]; rfl)
    have hsq := Lemma415Energy.vectorRms_sq_eq (ball (0 : Vec d) R) (fun x => Gf (x, s))
    have hle : vectorRms volume (ball (0 : Vec d) R) (fun x => Gf (x, s)) ≤ Mq := by
      rw [← hrms, hMq, ← hrmsQ]
      exact h1
    have hr0 : 0 ≤ vectorRms volume (ball (0 : Vec d) R) (fun x => Gf (x, s)) :=
      Real.sqrt_nonneg _
    have hsq' : vectorRms volume (ball (0 : Vec d) R) (fun x => Gf (x, s)) ^ 2 ≤ Mq ^ 2 :=
      pow_le_pow_left₀ hr0 hle 2
    rw [hsq] at hsq'
    rw [mul_pow, Real.sq_sqrt hBpos.le]
    have := mul_le_mul_of_nonneg_left hsq' hBpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hBpos.ne', one_mul] at this
  have hfix := lintegral_ball_le_of_ae_slice (ρ := 2 * R) hR (by linarith)
    (mul_nonneg (Real.sqrt_nonneg _) hMq0) u
    (f₀ := fun x => v (y + x, t)) (F₀ := fun x => Dv (y + x, t))
    (hDm.comp ((measurable_const.add measurable_id).prodMk measurable_const))
    (hwg.comp_add_left y)
    (fun x hx => by
      rw [(hu (x, 0) ⟨hx, by constructor <;> nlinarith [sq_nonneg (2 * R)]⟩).1, zero_add])
    hGfm (fun w hw => hugrad w hw) hbd
  have hpre : (fun x : Vec d => y + x) ⁻¹' ball y R = ball (0 : Vec d) R := by
    ext x
    show euclideanNorm (y + x - y) < R ↔ euclideanNorm (x - 0) < R
    rw [add_sub_cancel_left, sub_zero]
  have hcv :=
    (measurePreserving_add_left (volume : Measure (Vec d)) y).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addLeft y).measurableEmbedding
    (fun z => ENNReal.ofReal (euclideanSq (Dv (z, t)))) (ball y R)
  rw [hpre] at hcv
  rw [← hcv]
  calc ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal (euclideanSq (Dv (y + x, t)))
      ≤ ENNReal.ofReal ((Real.sqrt (volume.real (ball (0 : Vec d) R)) * Mq) ^ 2) := hfix
    _ = _ := by rw [mul_pow, Real.sq_sqrt measureReal_nonneg]

end SliceBound

section GreenSlice

variable {Λ : ℝ}

private theorem ball_prod_Ioc_ae_eq_Ioo (c : Vec d) (r a b : ℝ) :
    (ball c r ×ˢ Ioc a b : Set (Vec d × ℝ)) =ᵐ[volume] ball c r ×ˢ Ioo a b := by
  refine ae_eq_set.2 ⟨measure_mono_null (t := ball c r ×ˢ {b}) ?_ ?_, ?_⟩
  · rintro ⟨x, s⟩ ⟨⟨hx, hs⟩, hn⟩
    refine ⟨hx, ?_⟩
    by_contra hsb
    exact hn ⟨hx, hs.1, lt_of_le_of_ne hs.2 hsb⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  · rw [sdiff_eq_empty.2 (prod_mono subset_rfl Ioo_subset_Ioc_self), measure_empty]

/-- **The centred cylinder against the backward cylinder of (E.8)**: for a measurable field `f` and
`r > 0`, if `r ‖f‖_{L̲²(Q_r(t, y))} ≤ X` (the norm of (E.8), on `B_r(y) × (t - r², t)`), then the
translate `w ↦ f(y + w₁, t + w₂)` has `‖·‖_{L̲²(B_r × (-r², 0])} ≤ X / r`. -/
theorem vectorRms_parabolicCylinder_le_of_spaceTimeMean {f : Vec d × ℝ → Vec d}
    (hfm : Measurable f) (y : Vec d) (t : ℝ) {r X : ℝ} (hr : 0 < r) (hX : 0 ≤ X)
    (hE : ENNReal.ofReal r * spaceTimeMeanLpNorm (backwardCylinder y t r) 2
      (fun z => euclideanNorm (f z)) ≤ ENNReal.ofReal X) :
    vectorRms volume (parabolicCylinder d r) (fun w => f (y + w.1, w.2 + t)) ≤ X / r := by
  set V := backwardCylinder y t r with hV
  set Q := parabolicCylinder d r with hQ
  set T : Vec d × ℝ → Vec d × ℝ := fun w => (y + w.1, w.2 + t) with hT
  have hmp : MeasurePreserving T volume volume :=
    (measurePreserving_add_left volume y).prod (measurePreserving_add_right volume t)
  have hemb : MeasurableEmbedding T :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.addLeft y)
      (MeasurableEquiv.addRight t)).measurableEmbedding
  have hpre : T ⁻¹' (ball y r ×ˢ Ioc (t - r ^ 2) t) = Q := by
    ext w
    simp only [hT, hQ, parabolicCylinder, mem_preimage, mem_prod, mem_Ioc]
    show (euclideanNorm (y + w.1 - y) < r ∧ _) ↔ (euclideanNorm (w.1 - 0) < r ∧ _)
    rw [add_sub_cancel_left, sub_zero]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  have hsq : ∀ z, ‖euclideanNorm (f z)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (euclideanSq (f z)) := by
    intro z
    have h0 : 0 ≤ euclideanNorm (f z) := Real.sqrt_nonneg _
    rw [← ofReal_norm, Real.norm_of_nonneg h0, ENNReal.ofReal_rpow_of_nonneg h0
      (by norm_num), Real.rpow_two, ← euclideanSq_eq_euclideanNorm_sq]
  set J := ∫⁻ z in V, ENNReal.ofReal (euclideanSq (f z)) with hJ
  have hB : spaceTimeMeanLpNorm V 2 (fun z => euclideanNorm (f z)) ^ (2 : ℝ) =
      (volume V)⁻¹ * J := by
    unfold spaceTimeMeanLpNorm
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) two_ne_zero ENNReal.ofNat_ne_top
      (f := fun z => euclideanNorm (f z))
      (continuous_euclideanNorm_vec.measurable.comp hfm).aestronglyMeasurable, ← ENNReal.rpow_mul]
    norm_num
    rw [hJ]
    congr 1
    refine lintegral_congr fun z => ?_
    have h0 : 0 ≤ euclideanNorm (f z) := Real.sqrt_nonneg _
    first
      | exact hsq z
      | rw [← ofReal_norm, Real.norm_of_nonneg h0, ← ENNReal.ofReal_pow h0,
          ← euclideanSq_eq_euclideanNorm_sq]
  have hJQ : ∫⁻ w in Q, ENNReal.ofReal (euclideanSq (f (T w))) = J := by
    have hc := hmp.setLIntegral_comp_preimage_emb hemb
      (fun z => ENNReal.ofReal (euclideanSq (f z))) (ball y r ×ˢ Ioc (t - r ^ 2) t)
    rw [← hpre, hc, hJ, hV, backwardCylinder]
    exact setLIntegral_congr (ball_prod_Ioc_ae_eq_Ioo y r _ _)
  have hvol : volume Q = volume V := by
    rw [← hpre, hmp.measure_preimage
      ((isOpen_ball y r).measurableSet.prod measurableSet_Ioc).nullMeasurableSet]
    exact measure_congr (ball_prod_Ioc_ae_eq_Ioo y r _ _)
  have hr0 : ENNReal.ofReal r ≠ 0 := by simp [hr]
  have hBle : spaceTimeMeanLpNorm V 2 (fun z => euclideanNorm (f z)) ≤ ENNReal.ofReal (X / r) := by
    rw [ENNReal.ofReal_div_of_pos hr, ENNReal.le_div_iff_mul_le (Or.inl hr0)
      (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact hE
  have hB2 : (volume V)⁻¹ * J ≤ ENNReal.ofReal ((X / r) ^ 2) := by
    calc (volume V)⁻¹ * J = spaceTimeMeanLpNorm V 2 (fun z => euclideanNorm (f z)) ^ (2 : ℝ) :=
          hB.symm
      _ ≤ ENNReal.ofReal (X / r) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hBle (by norm_num)
      _ = ENNReal.ofReal ((X / r) ^ 2) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hX hr.le) (by norm_num), Real.rpow_two]
  have hTm : Measurable fun w : Vec d × ℝ => f (y + w.1, w.2 + t) :=
    hfm.comp ((measurable_const.add measurable_fst).prodMk (measurable_snd.add_const t))
  have hmeas : Measurable fun w : Vec d × ℝ => euclideanSq (f (y + w.1, w.2 + t)) :=
    continuous_euclideanSq'.measurable.comp hTm
  have hI : ∫ w in Q, euclideanSq (f (y + w.1, w.2 + t)) = J.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => euclideanSq_nonneg' _)
      hmeas.aestronglyMeasurable]
    exact congrArg ENNReal.toReal hJQ
  unfold vectorRms
  rw [setAverage_eq, smul_eq_mul, hI, measureReal_def, hvol, ← ENNReal.toReal_inv,
    ← ENNReal.toReal_mul]
  calc Real.sqrt ((volume V)⁻¹ * J).toReal ≤ Real.sqrt ((X / r) ^ 2) :=
        Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) hB2)
    _ = X / r := Real.sqrt_sq (div_nonneg hX hr.le)

end GreenSlice

section GreenBall

variable {Λ : ℝ}

/-- **(9.9)**, AKM.txt 21667-21675, in the form used below: from (E.8) for the Green function
(`greenBounds_of_propositionE1`, with `α = (2Λ)⁻¹`) and Lemma 8.2 at the time `t`
(`exists_lintegral_ball_slice_le`), for every `t > 0` and `x, y`,
`∫_{B_{√t/4}(y)} |∇_yP(t, x, ·)|² ≤ |B_{√t/4}| (K t^{-d/2} exp(-α|x - y|²/(4t)) / √t)²`, i.e.
`‖∇_yP(t, x, ·)‖_{L̲²(B_{√t/4}(y))} ≤ K t^{-1/2-d/2} exp(-|x - y|²/(8Λt))`. -/
theorem exists_greenGradient_ball_bound (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG DyG →
      Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) →
      ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
        ∫⁻ y' in ball y (Real.sqrt t / 4), ENNReal.ofReal (euclideanSq (DyG t x y')) ≤
          ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 4)) *
            (K * t ^ (-(d : ℝ) / 2) *
              Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - y) / (4 * t)) / Real.sqrt t) ^ 2) := by
  obtain ⟨Cf, hCf⟩ := greenBounds_of_propositionE1 hE1
  obtain ⟨C₂, hC₂, hsl⟩ := exists_lintegral_ball_slice_le d Λ
  have hΛ0 : 0 < Λ := by linarith
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ :=
    ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  set c := |Cf (2 * Λ)⁻¹| + 1 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨2 * C₂ * c, by positivity, fun a G DxG DyG hG hm hsg t ht x y => ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set R := Real.sqrt t / 4 with hRdef
  have hR : 0 < R := by positivity
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hRt : (2 * R) ^ 2 < t := by nlinarith
  have hDm : Measurable fun z : Vec d × ℝ => DyG z.2 x z.1 :=
    hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have h1 := hsl a (fun z => G z.2 x z.1) (fun z => DyG z.2 x z.1) (hG.solves_snd x) hDm t y R
    hR hRt (hsg t ht x)
  set E := Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - y) / (4 * t)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set X := c * t ^ (-(d : ℝ) / 2) * E with hX
  have hX0 : 0 ≤ X := by positivity
  have h8 := ((hCf a G DxG DyG hG _ hα t ht x y).2 (2 * R)
    ⟨by positivity, by rw [hRdef]; linarith⟩)
  have hE8 : ENNReal.ofReal (2 * R) * spaceTimeMeanLpNorm (backwardCylinder y t (2 * R)) 2
      (fun z => euclideanNorm (DyG z.2 x z.1)) ≤ ENNReal.ofReal X := by
    refine le_trans (mul_le_mul_right le_add_self _) (h8.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [hX]
    have : Cf (2 * Λ)⁻¹ ≤ c := (le_abs_self _).trans (by linarith)
    have hp : 0 ≤ t ^ (-(d : ℝ) / 2) * E := by positivity
    nlinarith
  have hrms := vectorRms_parabolicCylinder_le_of_spaceTimeMean hDm y t (by positivity) hX0 hE8
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  have hr0 : 0 ≤ vectorRms volume (parabolicCylinder d (2 * R))
      (fun w => DyG (w.2 + t) x (y + w.1)) := Real.sqrt_nonneg _
  refine pow_le_pow_left₀ (mul_nonneg hC₂.le hr0) ?_ 2
  calc C₂ * vectorRms volume (parabolicCylinder d (2 * R)) (fun w => DyG (w.2 + t) x (y + w.1))
      ≤ C₂ * (X / (2 * R)) := mul_le_mul_of_nonneg_left hrms hC₂.le
    _ = 2 * C₂ * c * t ^ (-(d : ℝ) / 2) * E / Real.sqrt t := by
        rw [hX, hRdef]
        field_simp
        ring

end GreenBall

section Averaging

/-- **Averaging over the centres of balls** (Tonelli): `∫ (∫_{B_ρ(y)} f) dy = |B_ρ| ∫ f`. -/
theorem lintegral_lintegral_ball (f : Vec d → ℝ≥0∞) (hf : Measurable f) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ y, ∫⁻ y' in ball y ρ, f y' = volume (ball (0 : Vec d) ρ) * ∫⁻ y', f y' := by
  set S : Set (Vec d × Vec d) := {p | euclideanNorm (p.2 - p.1) < ρ} with hS
  have hSm : MeasurableSet S :=
    measurableSet_lt
      (continuous_euclideanNorm_vec.comp (continuous_snd.sub continuous_fst)).measurable
      measurable_const
  have h1 : ∀ y, ∫⁻ y' in ball y ρ, f y' = ∫⁻ y', S.indicator (fun p => f p.2) (y, y') := by
    intro y
    rw [← lintegral_indicator (isOpen_ball y ρ).measurableSet]
    rfl
  simp_rw [h1]
  rw [lintegral_lintegral_swap (f := fun y y' => S.indicator (fun p => f p.2) (y, y'))
    ((hf.comp measurable_snd).indicator hSm).aemeasurable]
  have h2 : ∀ y', ∫⁻ y, S.indicator (fun p => f p.2) (y, y') =
      f y' * volume (ball (0 : Vec d) ρ) := by
    intro y'
    have : (fun y => S.indicator (fun p => f p.2) (y, y')) =
        (ball y' ρ).indicator (fun _ => f y') := by
      funext y
      by_cases h : y ∈ ball y' ρ
      · have hS' : (y, y') ∈ S := show euclideanNorm (y' - y) < ρ by
          rw [euclideanNorm_sub_comm]; exact h
        rw [indicator_of_mem hS', indicator_of_mem h]
      · have hS' : (y, y') ∉ S := fun h' => h (show euclideanNorm (y - y') < ρ by
          rw [euclideanNorm_sub_comm]; exact h')
        rw [indicator_of_notMem hS', indicator_of_notMem h]
    rw [this, lintegral_indicator_const (isOpen_ball y' ρ).measurableSet,
      volume_ball_eq_of_radius y' 0 hρ]
  simp_rw [h2]
  rw [lintegral_mul_const _ hf, mul_comm]

/-- **`L¹` from local `L²` bounds on balls** (Cauchy–Schwarz on each ball, then
`lintegral_lintegral_ball`): `|B_ρ| ∫ f ≤ |B_ρ|^{1/2} ∫ A` if `‖f‖_{L²(B_ρ(y))} ≤ A(y)`. -/
theorem lintegral_le_of_ball_L2 (f : Vec d → ℝ≥0∞) (hf : Measurable f) {ρ : ℝ} (hρ : 0 < ρ)
    {A : Vec d → ℝ≥0∞} (hA : ∀ y, (∫⁻ y' in ball y ρ, f y' ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ A y) :
    volume (ball (0 : Vec d) ρ) * ∫⁻ y', f y' ≤
      volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) * ∫⁻ y, A y := by
  rw [← lintegral_lintegral_ball f hf hρ, ← lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (volume_ball_ne_top' 0 ρ))]
  refine lintegral_mono fun y => ?_
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball y ρ))
    Real.HolderConjugate.two_two hf.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    Measure.restrict_apply_univ, one_mul] at hcs
  rw [volume_ball_eq_of_radius y 0 hρ] at hcs
  refine hcs.trans ?_
  rw [mul_comm]
  exact mul_le_mul_right (hA y) _

end Averaging

section LInfinity

variable {Λ : ℝ}

private theorem integral_exp_gaussian (x : Vec d) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    ∫ y, Real.exp (-β * euclideanSq (x - y) / (4 * t)) =
      (4 * Real.pi * (t / β)) ^ ((d : ℝ) / 2) := by
  set s := t / β with hs
  have hs0 : 0 < s := by positivity
  have hc : 0 < 4 * Real.pi * s := by positivity
  have hpt : ∀ y : Vec d, Real.exp (-β * euclideanSq (x - y) / (4 * t)) =
      (4 * Real.pi * s) ^ ((d : ℝ) / 2) * euclideanHeatKernel s (x - y) := by
    intro y
    unfold euclideanHeatKernel
    rw [← mul_assoc, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hc.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_mul]
    congr 1
    rw [hs]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub_left_eq_self (fun z => euclideanHeatKernel s z) volume x,
    integral_euclideanHeatKernel hs0, mul_one]

private theorem integrable_exp_gaussian (x : Vec d) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    Integrable fun y => Real.exp (-β * euclideanSq (x - y) / (4 * t)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_gaussian x hβ ht]
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- **The time-slice `L¹` bound on the Green gradient** (from (9.9), AKM.txt 21667-21677): for
every `t > 0` and `x`, `∫ |∇_yP(t, x, y)| dy ≤ C t^{-1/2}`, with `C` depending only on `d, Λ`.
From (9.9) on the balls `B_{√t/4}(y)` (`exists_greenGradient_ball_bound`, i.e. (E.8) of
Proposition E.1 and Lemma 8.2), Cauchy–Schwarz on each ball, the average over the centres `y`
(`lintegral_le_of_ball_L2`) and the Gaussian integral. -/
theorem exists_lintegral_greenGradient_le (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG DyG →
      Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d,
        ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG t x y)) ≤ ENNReal.ofReal (C / Real.sqrt t) := by
  obtain ⟨K, hK, hb⟩ := exists_greenGradient_ball_bound hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  set β := (2 * Λ)⁻¹ with hβ
  have hβ0 : 0 < β := by positivity
  refine ⟨K * (4 * Real.pi / β) ^ ((d : ℝ) / 2), by positivity, ?_⟩
  intro a G DxG DyG hG hma hsg t ht x
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set R := Real.sqrt t / 4 with hRdef
  have hR : 0 < R := by positivity
  have hsl : Measurable fun y => DyG t x y :=
    hma.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hb' := hb a G DxG DyG hG hma hsg t ht x
  set V' := volume.real (ball (0 : Vec d) R) with hV'
  have hV'0 : 0 < V' := by
    rw [hV', measureReal_def]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 hR) (volume_ball_ne_top' 0 R)
  set E : Vec d → ℝ := fun y => Real.exp (-β * euclideanSq (x - y) / (4 * t)) with hE
  set c0 := K * t ^ (-(d : ℝ) / 2) / Real.sqrt t with hc0
  have hc00 : 0 ≤ c0 := by positivity
  set f : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (euclideanNorm (DyG t x y)) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (continuous_euclideanNorm_vec.measurable.comp hsl)
  have hf2 : ∀ y, f y ^ (2 : ℝ) = ENNReal.ofReal (euclideanSq (DyG t x y)) := fun y => by
    show ENNReal.ofReal (euclideanNorm (DyG t x y)) ^ (2 : ℝ) = _
    have h0 : 0 ≤ euclideanNorm (DyG t x y) := Real.sqrt_nonneg _
    rw [ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num), Real.rpow_two,
      ← euclideanSq_eq_euclideanNorm_sq]
  have hA : ∀ y, (∫⁻ y' in ball y R, f y' ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt V' * (c0 * E y)) := by
    intro y
    simp_rw [hf2]
    refine (ENNReal.rpow_le_rpow (hb' y) (by norm_num)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hV'0.le, Real.sqrt_sq (by positivity)]
    congr 2
    rw [hc0, hE]
    ring
  have hL := lintegral_le_of_ball_L2 f hfm hR hA
  have hEint := integrable_exp_gaussian x hβ0 ht
  have hIA : ∫⁻ y, ENNReal.ofReal (Real.sqrt V' * (c0 * E y)) =
      ENNReal.ofReal (Real.sqrt V' * (c0 * (4 * Real.pi * (t / β)) ^ ((d : ℝ) / 2))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hEint.const_mul c0).const_mul _)
      (Eventually.of_forall fun y => by positivity), integral_const_mul, integral_const_mul,
      integral_exp_gaussian x hβ0 ht]
  rw [hIA] at hL
  set L := c0 * (4 * Real.pi * (t / β)) ^ ((d : ℝ) / 2) with hL'
  have hV : volume (ball (0 : Vec d) R) = ENNReal.ofReal V' := by
    rw [hV', measureReal_def, ENNReal.ofReal_toReal (volume_ball_ne_top' 0 R)]
  have hVh : volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt V') := by
    rw [hV, ENNReal.ofReal_rpow_of_nonneg hV'0.le (by norm_num), Real.sqrt_eq_rpow]
  rw [hVh, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc,
    Real.mul_self_sqrt hV'0.le, ENNReal.ofReal_mul hV'0.le, ← hV] at hL
  have hfL : ∫⁻ y, f y ≤ ENNReal.ofReal L :=
    (ENNReal.mul_le_mul_iff_right (volume_ball_ne_zero' 0 hR) (volume_ball_ne_top' 0 R)).1 hL
  refine hfL.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [hL', hc0, show 4 * Real.pi * (t / β) = (4 * Real.pi / β) * t by ring,
    Real.mul_rpow (by positivity) ht.le, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg ht.le]
  field_simp

/-- **The `L∞` bound on `u` in (9.8)**, AKM.txt 21676-21677: "Since we assume that
`‖g‖_{L∞(ℝ^d)} ⩽ 1`, we obtain the `L∞` bound on `u` in (9.8) from the previous line and (9.2)."
`|u(t, x)| ≤ ∫ |∇_yP(t, x, y)| dy ≤ C t^{-1/2}` (`exists_lintegral_greenGradient_le`) for every
`t > 0` and `x`. -/
theorem exists_abs_semigroupSolution_le (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (g : CoefficientField d Λ → Vec d → Vec d) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG →
      ∀ (a : CoefficientField d Λ) (t : ℝ), 0 < t → ∀ x : Vec d,
        |semigroupSolution g DyG a t x| ≤ C / Real.sqrt t := by
  obtain ⟨C, hC, h1⟩ := exists_lintegral_greenGradient_le hE1 hΛ
  refine ⟨C, hC, fun P g G DxG DyG hD a t ht x => ?_⟩
  have hma : Measurable fun p : ℝ × Vec d × Vec d => DyG a p.1 p.2.1 p.2.2 :=
    hD.measurable_gradY.comp (measurable_const.prodMk measurable_id)
  have hfL := h1 a (G a) (DxG a) (DyG a) (hD.green a) hma (hD.sliceGradY a) t ht x
  have hdot : ∫⁻ y, ENNReal.ofReal ‖dot (g a y) (DyG a t x y)‖ ≤
      ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG a t x y)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [hD.bounded a] with y hy
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.norm_eq_abs]
    refine (abs_dot_le_euclideanNorm_mul _ _).trans ?_
    have h0 : 0 ≤ euclideanNorm (DyG a t x y) := Real.sqrt_nonneg _
    nlinarith
  rw [semigroupSolution, abs_neg, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hdot.trans hfL)

end LInfinity

section Gradient

variable {Λ : ℝ}

private theorem scalarRms_le_of_abs_le {Q : Set (Vec d × ℝ)} (hQ : volume Q < ⊤)
    {f : Vec d × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : ∀ w ∈ Q, |f w| ≤ M) :
    scalarRms volume Q f ≤ M := by
  unfold scalarRms
  rw [← Real.sqrt_sq hM]
  refine Real.sqrt_le_sqrt ?_
  rw [setAverage_eq, smul_eq_mul]
  have h := norm_setIntegral_le_of_norm_le_const (f := fun w => f w ^ 2) hQ
    (C := M ^ 2) (fun w hw => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf w hw) 2)
  rw [Real.norm_eq_abs] at h
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := Q)) with h0 | h0
  · rw [← h0, inv_zero, zero_mul]
    positivity
  · calc (volume.real Q)⁻¹ * ∫ w in Q, f w ^ 2 ≤ (volume.real Q)⁻¹ * (M ^ 2 * volume.real Q) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (inv_nonneg.2 h0.le)
      _ = M ^ 2 := by field_simp

private theorem timeNegativeSobolevNorm_zero (I : Set ℝ) (U : Set (Vec d)) :
    timeNegativeSobolevNorm I U (fun _ => 0) = 0 := by
  unfold timeNegativeSobolevNorm
  simp only [negativeSobolevOneNorm_zero_zero 2 U]
  simp

/-- **Covering a ball by balls** (Tonelli, `lintegral_lintegral_ball`): if `∫_{B_ρ(y)} f ≤ A` for
every `y`, then `|B_ρ| ∫_{B_r(x)} f ≤ |B_{r+ρ}| A`. -/
theorem lintegral_ball_le_of_local (f : Vec d → ℝ≥0∞) (hf : Measurable f) (x : Vec d)
    {r ρ : ℝ} (hρ : 0 < ρ) (hr : 0 < r) {A : ℝ≥0∞} (hA : ∀ y, ∫⁻ y' in ball y ρ, f y' ≤ A) :
    volume (ball (0 : Vec d) ρ) * ∫⁻ y' in ball x r, f y' ≤
      volume (ball (0 : Vec d) (r + ρ)) * A := by
  have hBm : MeasurableSet (ball x r) := (isOpen_ball x r).measurableSet
  have h := lintegral_lintegral_ball ((ball x r).indicator f) (hf.indicator hBm) hρ
  rw [lintegral_indicator hBm] at h
  rw [← h, ← volume_ball_eq_of_radius x 0 (by linarith : 0 < r + ρ), mul_comm,
    ← lintegral_indicator_const (isOpen_ball x (r + ρ)).measurableSet]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ ball x (r + ρ)
  · rw [indicator_of_mem hy]
    refine le_trans (lintegral_mono fun z => ?_) (hA y)
    exact indicator_le_self _ _ z
  · rw [indicator_of_notMem hy]
    have hz : ∀ z ∈ ball y ρ, (ball x r).indicator f z = 0 := fun z hz => indicator_of_notMem
      (fun hzx => hy (show euclideanNorm (y - x) < r + ρ by
        have h1 := euclideanNorm_add_le' (y - z) (z - x)
        rw [sub_add_sub_cancel] at h1
        have h2 : euclideanNorm (y - z) < ρ := by rw [euclideanNorm_sub_comm]; exact hz
        have h3 : euclideanNorm (z - x) < r := hzx
        linarith)) _
    exact (setLIntegral_congr_fun (isOpen_ball y ρ).measurableSet hz).trans_le (by simp)

/-- **The gradient on small balls**, AKM.txt 21677-21678 ("By the Caccioppoli inequality
(Lemma 8.1) and Lemma 8.2, we deduce the gradient bound on u in (9.8)"), with the `L∞` bound on `u`:
with `R = √t/6`, Lemma 8.2 at the time `t` on `B_R(y)` (`exists_lintegral_ball_slice_le`), the
Caccioppoli inequality (8.8) of Lemma 8.1 on `Q_{4R}(t, y)` (`(4R)² < t`) and the bound
`|u| ≤ C s^{-1/2} ≤ 2C t^{-1/2}` at the times `s ∈ [5t/9, t]` (`exists_abs_semigroupSolution_le`)
give `∫_{B_R(y)} |∇u(t, ·)|² ≤ |B_R| (K/t)²`. -/
theorem exists_lintegral_ball_solutionGradient_le (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (P : Measure (CoefficientField d Λ))
      (g : CoefficientField d Λ → Vec d → Vec d) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (Du : CoefficientField d Λ → ℝ → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG → IsSolutionGradient (semigroupSolution g DyG) Du →
      (∀ a : CoefficientField d Λ, IsHalfSpaceParabolicSolution a
        (fun z => semigroupSolution g DyG a z.2 z.1) (fun z => Du a z.2 z.1)) →
      ∀ (a : CoefficientField d Λ) (t : ℝ), 0 < t → ∀ y : Vec d,
        ∫⁻ x in ball y (Real.sqrt t / 6), ENNReal.ofReal (euclideanSq (Du a t x)) ≤
          ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 6)) * (K / t) ^ 2) := by
  obtain ⟨Cu, hCu, hub⟩ := exists_abs_semigroupSolution_le hE1 hΛ
  obtain ⟨C₂, hC₂, hsl⟩ := exists_lintegral_ball_slice_le d Λ
  obtain ⟨C₁, hC₁, h81⟩ := lemma_8_1 (d := d) hΛ hd
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 6 * C₂ * C₁ * Cu := ⟨_, rfl⟩
  refine ⟨K, by rw [hKdef]; positivity, ?_⟩
  intro P g G DxG DyG Du hD hSG hH a t ht y
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set R := Real.sqrt t / 6 with hRdef
  have hR : 0 < R := by positivity
  set v : Vec d × ℝ → ℝ := fun z => semigroupSolution g DyG a z.2 z.1 with hv
  set Dv : Vec d × ℝ → Vec d := fun z => Du a z.2 z.1 with hDv
  have h1 := hsl a v Dv (hH a) (hSG.1 a).1 t y R hR (by nlinarith) ((hSG.1 a).2 t ht)
  refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hC₂.le (Real.sqrt_nonneg _)) ?_ 2) measureReal_nonneg))
  obtain ⟨u, hu, hsol⟩ := exists_cylinder_of_isHalfSpaceParabolicSolution a (hH a) y
    (ρ := 2 * (2 * R)) (by positivity) (by nlinarith)
  have hc := (h81 (translate y a) (2 * R) (by positivity) u (fun _ => 0)
    (fun i => MemLp.zero) hsol).1
  rw [timeNegativeSobolevNorm_zero, mul_zero, add_zero,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (Real.sqrt_nonneg _) :
      (0 : ℝ) ≤ C₁ * (2 * R)⁻¹ *
        scalarRms volume (parabolicCylinder d (2 * (2 * R))) u.toFun)] at hc
  have hQ2m : MeasurableSet (parabolicCylinder d (2 * R)) :=
    (isOpen_ball (0 : Vec d) (2 * R)).measurableSet.prod measurableSet_Ioc
  have hgr : vectorRms volume (parabolicCylinder d (2 * R)) u.grad =
      vectorRms volume (parabolicCylinder d (2 * R)) (fun w => Dv (y + w.1, w.2 + t)) := by
    unfold vectorRms
    congr 1
    refine setAverage_congr_fun hQ2m (Eventually.of_forall fun w hw => ?_)
    have hw' : w ∈ ball (0 : Vec d) (2 * (2 * R)) ×ˢ Icc (-(2 * (2 * R)) ^ 2) 0 :=
      ⟨show euclideanNorm (w.1 - 0) < 2 * (2 * R) from lt_of_lt_of_le hw.1 (by linarith),
        by constructor <;> nlinarith [hw.2.1, hw.2.2]⟩
    rw [(hu w hw').2]
  have hfin : volume (parabolicCylinder d (2 * (2 * R))) < ⊤ := by
    rw [parabolicCylinder, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (volume_ball_ne_top' 0 _).lt_top measure_Ioc_lt_top
  have hsc : scalarRms volume (parabolicCylinder d (2 * (2 * R))) u.toFun ≤
      2 * Cu / Real.sqrt t := by
    refine scalarRms_le_of_abs_le hfin (by positivity) fun w hw => ?_
    rw [(hu w ⟨hw.1, Ioc_subset_Icc_self hw.2⟩).1]
    have hs : t / 4 ≤ w.2 + t := by nlinarith [hw.2.1]
    have hs0 : 0 < w.2 + t := by linarith
    refine (hub P g G DxG DyG hD a (w.2 + t) hs0 (y + w.1)).trans ?_
    have hle : Real.sqrt t / 2 ≤ Real.sqrt (w.2 + t) := by
      rw [show Real.sqrt t / 2 = Real.sqrt (t / 4) by
        rw [Real.sqrt_div ht.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hs
    calc Cu / Real.sqrt (w.2 + t) ≤ Cu / (Real.sqrt t / 2) :=
          div_le_div_of_nonneg_left hCu.le (by positivity) hle
      _ = 2 * Cu / Real.sqrt t := by field_simp
  calc C₂ * vectorRms volume (parabolicCylinder d (2 * R)) (fun w => Dv (y + w.1, w.2 + t))
      ≤ C₂ * (C₁ * (2 * R)⁻¹ * (2 * Cu / Real.sqrt t)) := by
        rw [← hgr]
        exact mul_le_mul_of_nonneg_left (hc.trans
          (mul_le_mul_of_nonneg_left hsc (by positivity))) hC₂.le
    _ = K / t := by
        rw [show K / t = K / Real.sqrt t ^ 2 by rw [hsq], hRdef, hKdef]
        field_simp

/-- **The gradient half of (9.8)** (in the local `L̲²` form of the erratum L92-grad):
covering `B_{√t}(x)` by the balls `B_{√t/6}(y)` (`lintegral_ball_le_of_local`) in
`exists_lintegral_ball_solutionGradient_le`. -/
theorem exists_solutionGradient_eLpMeanNorm_le (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (g : CoefficientField d Λ → Vec d → Vec d) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (Du : CoefficientField d Λ → ℝ → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG → IsSolutionGradient (semigroupSolution g DyG) Du →
      (∀ a : CoefficientField d Λ, IsHalfSpaceParabolicSolution a
        (fun z => semigroupSolution g DyG a z.2 z.1) (fun z => Du a z.2 z.1)) →
      ∀ (a : CoefficientField d Λ) (t : ℝ), 0 < t → ∀ x : Vec d,
        ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
            PDE.eLpMeanNormOn (ball x (Real.sqrt t)) 2 (fun y => euclideanNorm (Du a t y)) ≤
          ENNReal.ofReal (C * t ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨K, hK, hloc⟩ := exists_lintegral_ball_solutionGradient_le hE1 hΛ hd
  refine ⟨(7 / 6 : ℝ) ^ ((d : ℝ) / 2) * K, by positivity, ?_⟩
  intro P g G DxG DyG Du hD hSG hH a t ht x
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set R := Real.sqrt t / 6 with hRdef
  have hR : 0 < R := by positivity
  have hDm : Measurable fun y => Du a t y :=
    hSG.2.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  set f : Vec d → ℝ≥0∞ := fun y => ENNReal.ofReal (euclideanSq (Du a t y)) with hf
  have hfm : Measurable f :=
    ENNReal.measurable_ofReal.comp (continuous_euclideanSq'.measurable.comp hDm)
  set VR := volume.real (ball (0 : Vec d) R) with hVR
  have hVR0 : 0 < VR := by
    rw [hVR, measureReal_def]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 hR) (volume_ball_ne_top' 0 R)
  have hcov := lintegral_ball_le_of_local f hfm x hR hst
    (fun y => hloc P g G DxG DyG Du hD hSG hH a t ht y)
  have hVRe : volume (ball (0 : Vec d) R) = ENNReal.ofReal VR := by
    rw [hVR, measureReal_def, ENNReal.ofReal_toReal (volume_ball_ne_top' 0 R)]
  rw [ENNReal.ofReal_mul hVR0.le, ← hVRe, mul_left_comm,
    ENNReal.mul_le_mul_iff_right (volume_ball_ne_zero' 0 hR) (volume_ball_ne_top' 0 R)] at hcov
  -- `|B_{√t + √t/6}| = (7/6)^d |B_{√t}|`
  have hvol : volume (ball (0 : Vec d) (Real.sqrt t + R)) =
      ENNReal.ofReal ((7 / 6 : ℝ) ^ d) * volume (ball (0 : Vec d) (Real.sqrt t)) := by
    rw [show Real.sqrt t + R = 7 / 6 * Real.sqrt t by rw [hRdef]; ring]
    exact volume_ball_mul 0 (by norm_num) hst
  rw [hvol] at hcov
  have hB0 := volume_ball_ne_zero' (0 : Vec d) hst
  have hBt := volume_ball_ne_top' (0 : Vec d) (Real.sqrt t)
  have hBx : volume (ball x (Real.sqrt t)) = volume (ball (0 : Vec d) (Real.sqrt t)) :=
    volume_ball_eq_of_radius x 0 hst
  have hmean : (volume (ball x (Real.sqrt t)))⁻¹ * ∫⁻ y in ball x (Real.sqrt t), f y ≤
      ENNReal.ofReal ((7 / 6 : ℝ) ^ d * (K / t) ^ 2) := by
    rw [hBx, ENNReal.inv_mul_le_iff hB0 hBt, ENNReal.ofReal_mul (by positivity)]
    refine hcov.trans_eq ?_
    ring
  have hnorm : PDE.eLpMeanNormOn (ball x (Real.sqrt t)) 2 (fun y => euclideanNorm (Du a t y)) ≤
      ENNReal.ofReal (((7 / 6 : ℝ) ^ d * (K / t) ^ 2) ^ (1 / 2 : ℝ)) := by
    unfold PDE.eLpMeanNormOn PDE.normalizedVolumeOn
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2) two_ne_zero ENNReal.ofNat_ne_top
      (f := fun y => euclideanNorm (Du a t y))
      (continuous_euclideanNorm_vec.measurable.comp hDm).aestronglyMeasurable,
      lintegral_smul_measure]
    have hf2 : ∀ y, ‖euclideanNorm (Du a t y)‖ₑ ^ (ENNReal.toReal 2) = f y := fun y => by
      have h0 : 0 ≤ euclideanNorm (Du a t y) := Real.sqrt_nonneg _
      rw [← ofReal_norm, Real.norm_of_nonneg h0, ENNReal.toReal_ofNat,
        ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num), Real.rpow_two,
        ← euclideanSq_eq_euclideanNorm_sq]
    simp_rw [hf2]
    rw [ENNReal.toReal_ofNat, smul_eq_mul,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    exact ENNReal.rpow_le_rpow hmean (by norm_num)
  refine (mul_le_mul_right hnorm _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num), Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  field_simp
  have h1 : Real.sqrt (Real.sqrt t ^ 2) = Real.sqrt t := Real.sqrt_sq hst.le
  rw [← hsq]
  ring_nf
  try simp only [h1]

end Gradient

/-- **Lemma 9.2 from Proposition E.1** (AKM.txt 21661-21678). The printed step is proved: (9.9)
from (E.8) and Lemma 8.2 (`exists_greenGradient_ball_bound`), the `L∞` bound on `u` from
`|g| ≤ 1` and (9.9) (`exists_abs_semigroupSolution_le`; the passage from (9.9) on balls to the
`L¹` norm of `∇_yP(t, x, ·)` is done by averaging over the centres of the balls), and the gradient
bound by Lemmas 8.1 and 8.2 (`exists_solutionGradient_eLpMeanNorm_le`). The input Proposition E.1
is open. -/
theorem lemma_9_2_of (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ) :
    lemma_9_2_statement := by
  intro d hd Λ hΛ
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_semigroupSolution_le (hE1 d Λ) hΛ
  obtain ⟨C₂, hC₂, h2⟩ := exists_solutionGradient_eLpMeanNorm_le (hE1 d Λ) hΛ (by omega)
  refine ⟨max C₁ C₂, fun P g G DxG DyG Du hD hSG hH a t ht => ⟨?_, fun x => ?_⟩⟩
  · refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal ?_)
    refine (h1 P g G DxG DyG hD a t ht x).trans ?_
    rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine (h2 P g G DxG DyG Du hD hSG hH a t ht x).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end QSH
