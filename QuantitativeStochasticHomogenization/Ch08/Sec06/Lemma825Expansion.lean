import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma825Duhamel
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma824Identity

/-!
# Lemma 8.25: the two-scale expansion `H` in `H¹_par`

Armstrong–Kuusi–Mourrat, Section 8.6, the proof of Lemma 8.25 (AKM.txt 20958–20994): the energy
estimate (8.88) for `w = H - Q - v` is a computation in the energy space. This file shows that the
two-scale expansion (8.68)
`H(t, x, y) = P̄(t, x - y) + ∑_k (φ_{e_k}(x) - (φ_{e_k} ∗ Φ(t, ·))(y)) ∂_kP̄(t, x - y)`
is in `H¹_par(B_R × [s, T])` for `0 < s` and `R > 0` (filled gap), with spatial gradient
`greenTwoScaleExpansionGrad` (`greenTwoScaleExpansionParH1`):

* `H` and its gradient are in `L²(B_R × [s, T])`: `P̄` and its derivatives are continuous on
  `{t > 0}`, the heat averages `(φ_{e_k} ∗ Φ(t, ·))(y)` are continuous in `t`
  (`continuousAt_heatKernelConvolution_of_hasHeatAverage`), and `φ_{e_k}`, `∇φ_{e_k}` are in
  `L²(B_R)`;
* at every time the slice has the weak gradient `greenTwoScaleExpansionGrad` (the product rule for
  a smooth function times `φ_{e_k} ∈ H¹_loc`);
* `t ↦ ∫_{B_R} H(t) ψ` is continuous on `[s, T]` for `ψ ∈ L²_c(B_R)` (dominated convergence).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Balls and slabs -/

private theorem abs_apply_le_euclideanNorm_l825h (x : Vec d) (i : Fin d) :
    |x i| ≤ euclideanNorm x := by
  have hsq : x i * x i ≤ ∑ j, x j * x j :=
    Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
  unfold euclideanNorm euclideanSq dot
  apply Real.abs_le_sqrt
  rw [sq]
  exact hsq

private theorem continuous_euclideanNorm_l825h : Continuous (euclideanNorm (d := d)) := by
  unfold euclideanNorm euclideanSq dot
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))

private theorem euclideanNorm_unitVector_l825h (k : Fin d) :
    euclideanNorm (unitVector k : Vec d) = 1 := by
  have h : euclideanSq (unitVector k : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [euclideanNorm, h, Real.sqrt_one]

theorem isOpen_ball_zero_l825h (R : ℝ) : IsOpen (ball (0 : Vec d) R) :=
  isOpen_lt (continuous_euclideanNorm_l825h.comp (continuous_id.sub continuous_const))
    continuous_const

theorem measurableSet_ball_zero_l825h (R : ℝ) : MeasurableSet (ball (0 : Vec d) R) :=
  (isOpen_ball_zero_l825h R).measurableSet

theorem ball_zero_subset_closedBall_l825h (R : ℝ) :
    ball (0 : Vec d) R ⊆ Metric.closedBall (0 : Vec d) R := by
  intro x hx
  have hx' : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at hx'
  have hR : 0 ≤ R := (Real.sqrt_nonneg _).trans hx'.le
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg hR).2 fun i => ?_
  rw [Real.norm_eq_abs]
  exact (abs_apply_le_euclideanNorm_l825h x i).trans hx'.le

instance isFiniteMeasure_restrict_ball_l825h (R : ℝ) :
    IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (ball_zero_subset_closedBall_l825h R)).trans_lt
      (isCompact_closedBall _ _).measure_lt_top⟩

theorem measurableSet_slab_l825h (R s T : ℝ) :
    MeasurableSet (ball (0 : Vec d) R ×ˢ Icc s T) :=
  (measurableSet_ball_zero_l825h R).prod measurableSet_Icc

instance isFiniteMeasure_restrict_Icc_l825h (s T : ℝ) :
    IsFiniteMeasure (volume.restrict (Icc s T)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

instance isFiniteMeasure_restrict_slab_l825h (R s T : ℝ) :
    IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
  rw [PDE.Parabolic.Energy.volume_restrict_prod]
  infer_instance

theorem closedSlab_subset_posTime {R s T : ℝ} (hs : 0 < s) :
    Metric.closedBall (0 : Vec d) R ×ˢ Icc s T ⊆ posTime d := fun z hz =>
  (lt_of_lt_of_le hs hz.2.1 : (0 : ℝ) < z.2)

theorem slab_subset_posTime {R s T : ℝ} (hs : 0 < s) :
    ball (0 : Vec d) R ×ˢ Icc s T ⊆ posTime d :=
  (prod_mono (ball_zero_subset_closedBall_l825h R) subset_rfl).trans (closedSlab_subset_posTime hs)

/-- A function continuous on `{t > 0}` is bounded on `B̄_R × [s, T]` for `s > 0`. -/
theorem exists_abs_le_on_slab {c : Vec d × ℝ → ℝ} (hc : ContinuousOn c (posTime d)) {R s T : ℝ}
    (hs : 0 < s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.closedBall (0 : Vec d) R ×ˢ Icc s T, |c z| ≤ M := by
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall (0 : Vec d) R).prod isCompact_Icc).exists_bound_of_continuousOn
    (hc.mono (closedSlab_subset_posTime hs))
  exact ⟨|M|, abs_nonneg _, fun z hz => (by simpa [Real.norm_eq_abs] using hM z hz :
    |c z| ≤ M).trans (le_abs_self M)⟩

/-- A continuous function is bounded on `B̄_R`. -/
theorem exists_abs_le_on_ball {c : Vec d → ℝ} (hc : Continuous c) (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ ball (0 : Vec d) R, |c x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨|M|, abs_nonneg _, fun x hx => (by
    simpa [Real.norm_eq_abs] using hM x (ball_zero_subset_closedBall_l825h R hx) :
    |c x| ≤ M).trans (le_abs_self M)⟩

/-- A function continuous on `{t > 0}` times an `L²(B_R)` function of `x` is in
`L²(B_R × [s, T])`. -/
theorem memLp_mul_fst_slab {c : Vec d × ℝ → ℝ} (hc : ContinuousOn c (posTime d)) {R s T : ℝ}
    (hs : 0 < s) {g : Vec d → ℝ} (hg : MemLp g 2 (volume.restrict (ball (0 : Vec d) R))) :
    MemLp (fun z : Vec d × ℝ => c z * g z.1) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_on_slab hc hs (R := R) (T := T)
  have hg' : MemLp (fun z : Vec d × ℝ => g z.1) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
    rw [PDE.Parabolic.Energy.volume_restrict_prod]
    exact hg.comp_fst _
  refine hg'.of_le_mul (c := M) (((hc.mono (slab_subset_posTime hs)).aestronglyMeasurable
    (measurableSet_slab_l825h R s T)).mul hg'.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_slab_l825h R s T)] with z hz
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (hM z (prod_mono (ball_zero_subset_closedBall_l825h R) subset_rfl hz)) (norm_nonneg _)

/-- A function continuous on `{t > 0}` is in `L²(B_R × [s, T])`. -/
theorem memLp_slab_of_continuousOn {c : Vec d × ℝ → ℝ} (hc : ContinuousOn c (posTime d))
    {R s T : ℝ} (hs : 0 < s) :
    MemLp c 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
  have h := memLp_mul_fst_slab hc hs (R := R) (T := T)
    (memLp_const (1 : ℝ) : MemLp (fun _ : Vec d => (1 : ℝ)) 2 _)
  simpa using h

/-- A continuous function times an `L²(B_R)` function is in `L²(B_R)`. -/
theorem memLp_continuous_mul_ball {c g : Vec d → ℝ} (hc : Continuous c) {R : ℝ}
    (hg : MemLp g 2 (volume.restrict (ball (0 : Vec d) R))) :
    MemLp (fun x => c x * g x) 2 (volume.restrict (ball (0 : Vec d) R)) := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_on_ball hc R
  refine hg.of_le_mul (c := M) (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball_zero_l825h R)] with x hx
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hM x hx) (norm_nonneg _)

/-- A continuous function is in `L²(B_R)`. -/
theorem memLp_continuous_ball {c : Vec d → ℝ} (hc : Continuous c) (R : ℝ) :
    MemLp c 2 (volume.restrict (ball (0 : Vec d) R)) := by
  have h := memLp_continuous_mul_ball hc (R := R)
    (memLp_const (1 : ℝ) : MemLp (fun _ : Vec d => (1 : ℝ)) 2 _)
  simpa using h

/-- A continuous function times an integrable function on `B_R` is integrable on `B_R`. -/
theorem integrable_continuous_mul_ball {c g : Vec d → ℝ} (hc : Continuous c) {R : ℝ}
    (hg : Integrable g (volume.restrict (ball (0 : Vec d) R))) :
    Integrable (fun x => c x * g x) (volume.restrict (ball (0 : Vec d) R)) := by
  obtain ⟨M, -, hM⟩ := exists_abs_le_on_ball hc R
  refine hg.bdd_mul hc.aestronglyMeasurable (c := M) ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball_zero_l825h R)] with x hx
  rw [Real.norm_eq_abs]
  exact hM x hx

/-- A continuous function is integrable on `B_R`. -/
theorem integrable_continuous_ball {c : Vec d → ℝ} (hc : Continuous c) (R : ℝ) :
    Integrable c (volume.restrict (ball (0 : Vec d) R)) := by
  have h := integrable_continuous_mul_ball hc (R := R)
    (integrable_const (1 : ℝ) : Integrable (fun _ : Vec d => (1 : ℝ)) _)
  simpa using h

/-- A function of `t` continuous on `{t > 0}`, at a fixed `x`, is continuous on `[s, T]`. -/
theorem continuousOn_slice_time {c : Vec d × ℝ → ℝ} (hc : ContinuousOn c (posTime d)) (x : Vec d)
    {s T : ℝ} (hs : 0 < s) : ContinuousOn (fun t => c (x, t)) (Icc s T) :=
  hc.comp (continuousOn_const.prodMk continuousOn_id) fun t ht =>
    (lt_of_lt_of_le hs ht.1 : (0 : ℝ) < t)

/-! ## Weak gradients -/

/-- The weak gradient of `Front/Notation` gives the weak gradient of the parabolic library. -/
theorem pde_hasWeakGradientOn_of_hasWeakGradient {U : Set (Vec d)} {u : Vec d → ℝ}
    {g : Vec d → Vec d} (h : HasWeakGradient U u g) : PDE.HasWeakGradientOn U u g := by
  intro i φ hφ hc hs
  have := (h i).2.2 φ ⟨hφ, hc, hs⟩
  simpa only [coordinateDerivative, unitVector, PDE.basisVec] using this

/-- Finite sums of weak gradients, with the local integrability of the partial sums. -/
theorem hasWeakGradientOn_finsetSum {U : Set (Vec d)} {ι : Type*} (s : Finset ι)
    {u : ι → Vec d → ℝ} {Du : ι → Vec d → Vec d}
    (h : ∀ k ∈ s, PDE.HasWeakGradientOn U (u k) (Du k))
    (hu : ∀ k ∈ s, LocallyIntegrable (u k) (PDE.volumeOn U))
    (hDu : ∀ k ∈ s, ∀ i, LocallyIntegrable (fun x => Du k x i) (PDE.volumeOn U)) :
    PDE.HasWeakGradientOn U (∑ k ∈ s, u k) (∑ k ∈ s, Du k) ∧
      LocallyIntegrable (∑ k ∈ s, u k) (PDE.volumeOn U) ∧
      ∀ i, LocallyIntegrable (fun x => (∑ k ∈ s, Du k) x i) (PDE.volumeOn U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨PDE.HasWeakGradientOn.zero, locallyIntegrable_zero, fun i => ?_⟩
    simpa using (locallyIntegrable_zero : LocallyIntegrable (fun _ : Vec d => (0 : ℝ)) _)
  | insert a s ha ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
      (fun k hk => hu k (Finset.mem_insert_of_mem hk))
      (fun k hk => hDu k (Finset.mem_insert_of_mem hk))
    have ha' := Finset.mem_insert_self a s
    simp only [Finset.sum_insert ha]
    refine ⟨(h a ha').add h1 (hu a ha') h2 (hDu a ha') h3, (hu a ha').add h2, fun i => ?_⟩
    exact (hDu a ha' i).add (h3 i)

/-! ## The correctors on balls and the heat averages -/

theorem memLp_corrector_ball {a : CoefficientField d Λ} {aBar : Mat d} (cd : CorrectorData a aBar)
    (k : Fin d) {R : ℝ} (hR : 0 < R) :
    MemLp (cd.φ (unitVector k)) 2 (volume.restrict (ball (0 : Vec d) R)) :=
  ((cd.corrector_h1 _ (euclideanNorm_unitVector_l825h k)).1 R hR).1

theorem memLp_correctorGrad_ball {a : CoefficientField d Λ} {aBar : Mat d}
    (cd : CorrectorData a aBar) (k i : Fin d) {R : ℝ} (hR : 0 < R) :
    MemLp (fun x => cd.Dφ (unitVector k) x i) 2 (volume.restrict (ball (0 : Vec d) R)) := by
  have h := ((cd.corrector_h1 _ (euclideanNorm_unitVector_l825h k)).1 R hR).2
  exact h.of_le ((continuous_apply i).comp_aestronglyMeasurable h.aestronglyMeasurable)
    (Eventually.of_forall fun x => norm_le_pi_norm (cd.Dφ (unitVector k) x) i)

theorem continuousOn_heatAverage_posTime {K : Vec d → ℝ} {y : Vec d}
    (hK : ∀ t : ℝ, 0 < t → HasHeatAverage K t y) :
    ContinuousOn (fun z : Vec d × ℝ => heatKernelConvolution z.2 K y) (posTime d) :=
  continuousOn_posTime_of_snd fun _t ht =>
    continuousAt_heatKernelConvolution_of_hasHeatAverage hK ht

/-! ## `H` and its gradient in `L²` -/

variable {a : CoefficientField d Λ} {aBar : Mat d}

/-- `H ∈ L²(B_R × [s, T])`. -/
theorem memLp_greenTwoScaleExpansion_slab (hsymm : aBar.transpose = aBar)
    (cd : CorrectorData a aBar) {y : Vec d}
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s) :
    MemLp (fun z : Vec d × ℝ => greenTwoScaleExpansion aBar cd.φ z.2 z.1 y) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
  have h0 := memLp_slab_of_continuousOn (continuousOn_homogenizedHeatKernel_joint aBar y) hs
    (R := R) (T := T)
  have h1 := memLp_finsetSum Finset.univ fun k _ =>
    (memLp_mul_fst_slab (continuousOn_greenSlope_joint hsymm y k) hs (T := T)
      (memLp_corrector_ball cd k hR)).sub
      (memLp_slab_of_continuousOn ((continuousOn_heatAverage_posTime fun t ht => hφ t ht k).mul
        (continuousOn_greenSlope_joint hsymm y k)) hs (R := R) (T := T))
  refine (h0.add h1).ae_eq (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, greenTwoScaleExpansion, greenSlope]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- `∇H ∈ L²(B_R × [s, T])`, coordinate by coordinate. -/
theorem memLp_greenTwoScaleExpansionGrad_slab (hsymm : aBar.transpose = aBar)
    (cd : CorrectorData a aBar) {y : Vec d}
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s) (i : Fin d) :
    MemLp (fun z : Vec d × ℝ => greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ z.2 z.1 y i) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc s T)) := by
  have h0 := memLp_slab_of_continuousOn (continuousOn_greenSlope_joint hsymm y i) hs
    (R := R) (T := T)
  have h1 := memLp_finsetSum Finset.univ fun k _ =>
    ((memLp_mul_fst_slab (continuousOn_greenSlope_joint hsymm y k) hs (T := T)
      (memLp_correctorGrad_ball cd k i hR)).add
      (memLp_mul_fst_slab (continuousOn_greenSlope_deriv_joint hsymm y i k) hs (T := T)
        (memLp_corrector_ball cd k hR))).sub
      (memLp_slab_of_continuousOn ((continuousOn_heatAverage_posTime fun t ht => hφ t ht k).mul
        (continuousOn_greenSlope_deriv_joint hsymm y i k)) hs (R := R) (T := T))
  refine (h0.add h1).ae_eq (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, greenTwoScaleExpansionGrad, Finset.sum_apply,
    Pi.smul_apply, Pi.mul_apply, smul_eq_mul, gradient, greenSlope]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## The slices -/

/-- Every slice of `H` is in `L²(B_R)`. -/
theorem memLp_greenTwoScaleExpansion_slice (cd : CorrectorData a aBar) (y : Vec d) {R : ℝ}
    (hR : 0 < R) (t : ℝ) :
    MemLp (fun x => greenTwoScaleExpansion aBar cd.φ t x y) 2
      (volume.restrict (ball (0 : Vec d) R)) := by
  have hP : Continuous fun x : Vec d => homogenizedHeatKernel aBar t (x - y) :=
    (contDiff_homogenizedHeatKernel aBar t).continuous.comp (continuous_id.sub continuous_const)
  have h0 := memLp_continuous_ball hP R
  have h1 := memLp_finsetSum Finset.univ fun k _ =>
    (memLp_continuous_mul_ball (contDiff_greenSlope aBar t y k).continuous
      (memLp_corrector_ball cd k hR)).sub
      (memLp_continuous_ball (continuous_const.mul (contDiff_greenSlope aBar t y k).continuous) R
        (c := fun x => heatKernelConvolution t (cd.φ (unitVector k)) y * greenSlope aBar t y k x))
  refine (h0.add h1).ae_eq (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, greenTwoScaleExpansion, greenSlope]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The slice of `H` has the weak gradient `greenTwoScaleExpansionGrad`** on `B_R` (the product
rule for the smooth `∂_kP̄(t, · - y)` times `φ_{e_k} ∈ H¹_loc`). -/
theorem hasWeakGradientOn_greenTwoScaleExpansion_slice (cd : CorrectorData a aBar) (y : Vec d)
    {R : ℝ} (hR : 0 < R) (t : ℝ) :
    PDE.HasWeakGradientOn (ball (0 : Vec d) R) (fun x => greenTwoScaleExpansion aBar cd.φ t x y)
      (fun x => greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ t x y) := by
  set B : Set (Vec d) := ball (0 : Vec d) R with hBdef
  have hBo : IsOpen B := isOpen_ball_zero_l825h R
  set p : Vec d → ℝ := fun x => homogenizedHeatKernel aBar t (x - y) with hpdef
  have hpC : ContDiff ℝ (⊤ : ℕ∞) p :=
    ((contDiff_homogenizedHeatKernel aBar t).of_le le_top).comp (contDiff_id.sub contDiff_const)
  have hgC : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (greenSlope aBar t y k) := fun k =>
    contDiff_greenSlope aBar t y k
  have hgc : ∀ k, Continuous (greenSlope aBar t y k) := fun k => (hgC k).continuous
  have hdgc : ∀ k i, Continuous fun x => fderiv ℝ (greenSlope aBar t y k) x (PDE.basisVec i) :=
    fun k i => ((hgC k).continuous_fderiv (by simp)).clm_apply continuous_const
  have hφw : ∀ k, PDE.HasWeakGradientOn B (cd.φ (unitVector k)) (cd.Dφ (unitVector k)) :=
    fun k => (pde_hasWeakGradientOn_of_hasWeakGradient
      (cd.corrector_h1 _ (euclideanNorm_unitVector_l825h k)).2).restrict hBo (subset_univ _)
  have hφi : ∀ k, Integrable (cd.φ (unitVector k)) (volume.restrict B) := fun k =>
    (memLp_corrector_ball cd k hR).integrable one_le_two
  have hDi : ∀ k i, Integrable (fun x => cd.Dφ (unitVector k) x i) (volume.restrict B) :=
    fun k i => (memLp_correctorGrad_ball cd k i hR).integrable one_le_two
  -- the pieces
  have hp := PDE.HasWeakGradientOn.of_contDiff (U := B) (hpC.of_le (by simp))
  have hm : ∀ k, PDE.HasWeakGradientOn B (fun x => greenSlope aBar t y k x * cd.φ (unitVector k) x)
      (fun x i => greenSlope aBar t y k x * cd.Dφ (unitVector k) x i +
        cd.φ (unitVector k) x * fderiv ℝ (greenSlope aBar t y k) x (PDE.basisVec i)) :=
    fun k => (hφw k).mul_contDiff (hgC k) (hφi k).locallyIntegrable
      (fun i => (hDi k i).locallyIntegrable)
  have hc : ∀ k, PDE.HasWeakGradientOn B
      (heatKernelConvolution t (cd.φ (unitVector k)) y • greenSlope aBar t y k)
      (heatKernelConvolution t (cd.φ (unitVector k)) y •
        fun x i => fderiv ℝ (greenSlope aBar t y k) x (PDE.basisVec i)) := fun k =>
    (PDE.HasWeakGradientOn.of_contDiff (U := B) ((hgC k).of_le (by simp))).smul _
  have hmi : ∀ k, Integrable (fun x => greenSlope aBar t y k x * cd.φ (unitVector k) x)
      (volume.restrict B) := fun k => integrable_continuous_mul_ball (hgc k) (hφi k)
  have hci : ∀ k, Integrable (heatKernelConvolution t (cd.φ (unitVector k)) y •
      greenSlope aBar t y k) (volume.restrict B) := fun k =>
    (integrable_continuous_ball (hgc k) R).smul _
  have hmDi : ∀ k i, Integrable (fun x => greenSlope aBar t y k x * cd.Dφ (unitVector k) x i +
      cd.φ (unitVector k) x * fderiv ℝ (greenSlope aBar t y k) x (PDE.basisVec i))
      (volume.restrict B) := fun k i =>
    (integrable_continuous_mul_ball (hgc k) (hDi k i)).add
      ((integrable_continuous_mul_ball (hdgc k i) (hφi k)).congr
        (Eventually.of_forall fun x => mul_comm _ _))
  have hcDi : ∀ k i, Integrable (fun x => (heatKernelConvolution t (cd.φ (unitVector k)) y •
      fun x i => fderiv ℝ (greenSlope aBar t y k) x (PDE.basisVec i)) x i)
      (volume.restrict B) := fun k i =>
    (integrable_continuous_ball (hdgc k i) R).const_mul
      (heatKernelConvolution t (cd.φ (unitVector k)) y)
  have hpiece : ∀ k ∈ (Finset.univ : Finset (Fin d)), PDE.HasWeakGradientOn B
      ((fun x => greenSlope aBar t y k x * cd.φ (unitVector k) x) -
        heatKernelConvolution t (cd.φ (unitVector k)) y • greenSlope aBar t y k)
      ((fun x i => greenSlope aBar t y k x * cd.Dφ (unitVector k) x i +
        cd.φ (unitVector k) x * fderiv ℝ (greenSlope aBar t y k) x (PDE.basisVec i)) -
        heatKernelConvolution t (cd.φ (unitVector k)) y •
          fun x i => fderiv ℝ (greenSlope aBar t y k) x (PDE.basisVec i)) := fun k _ =>
    (hm k).sub (hc k) (hmi k).locallyIntegrable (hci k).locallyIntegrable
      (fun i => (hmDi k i).locallyIntegrable) (fun i => (hcDi k i).locallyIntegrable)
  obtain ⟨hsum, hsumi, hsumDi⟩ := hasWeakGradientOn_finsetSum Finset.univ hpiece
    (fun k _ => ((hmi k).sub (hci k)).locallyIntegrable)
    (fun k _ i => ((hmDi k i).sub (hcDi k i)).locallyIntegrable)
  have htot := hp.add hsum (integrable_continuous_ball hpC.continuous R).locallyIntegrable hsumi
    (fun i => (integrable_continuous_ball
      ((hpC.continuous_fderiv (by simp)).clm_apply continuous_const) R).locallyIntegrable) hsumDi
  -- identification of the value and of the gradient
  have hp' : ∀ x i, fderiv ℝ p x (PDE.basisVec i) =
      coordinateDerivative i (homogenizedHeatKernel aBar t) (x - y) := by
    intro x i
    show fderiv ℝ (fun x => homogenizedHeatKernel aBar t (x - y)) x (PDE.basisVec i) =
      fderiv ℝ (homogenizedHeatKernel aBar t) (x - y) (unitVector i)
    rw [fderiv_comp_sub]
    rfl
  have hg' : ∀ k x i, fderiv ℝ (greenSlope aBar t y k) x (PDE.basisVec i) =
      coordinateDerivative i (coordinateDerivative k (homogenizedHeatKernel aBar t)) (x - y) :=
    fun k x i => coordinateDerivative_greenSlope aBar t y k i x
  have ev : (p + ∑ k ∈ (Finset.univ : Finset (Fin d)),
      ((fun x => greenSlope aBar t y k x * cd.φ (unitVector k) x) -
        heatKernelConvolution t (cd.φ (unitVector k)) y • greenSlope aBar t y k)) =
      fun x => greenTwoScaleExpansion aBar cd.φ t x y := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hpdef,
      greenTwoScaleExpansion]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by simp only [greenSlope]; ring
  have eg : ((fun x i => fderiv ℝ p x (PDE.basisVec i)) + ∑ k ∈ (Finset.univ : Finset (Fin d)),
      ((fun x i => greenSlope aBar t y k x * cd.Dφ (unitVector k) x i +
        cd.φ (unitVector k) x * fderiv ℝ (greenSlope aBar t y k) x (PDE.basisVec i)) -
        heatKernelConvolution t (cd.φ (unitVector k)) y •
          fun x i => fderiv ℝ (greenSlope aBar t y k) x (PDE.basisVec i))) =
      fun x => greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ t x y := by
    funext x
    ext i
    simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hp', hg',
      greenTwoScaleExpansionGrad, gradient]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by simp only [greenSlope]; ring
  rw [ev, eg] at htot
  exact htot

/-! ## Weak continuity in time -/

/-- `t ↦ ∫_{B_R} H(t) ψ` is continuous on `[s, T]` for `ψ ∈ L²_c(B_R)`. -/
theorem continuousOn_integral_greenTwoScaleExpansion_mul (hsymm : aBar.transpose = aBar)
    (cd : CorrectorData a aBar) {y : Vec d}
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s) {ψ : Vec d → ℝ}
    (hψ : MemLp ψ 2 (volume.restrict (ball (0 : Vec d) R))) :
    ContinuousOn (fun t => ∫ x in ball (0 : Vec d) R, greenTwoScaleExpansion aBar cd.φ t x y * ψ x)
      (Icc s T) := by
  set B : Set (Vec d) := ball (0 : Vec d) R with hBdef
  obtain ⟨M0, hM00, hM0⟩ := exists_abs_le_on_slab (continuousOn_homogenizedHeatKernel_joint aBar y)
    hs (R := R) (T := T)
  choose Mk hMk0 hMk using fun k : Fin d =>
    exists_abs_le_on_slab (continuousOn_greenSlope_joint hsymm y k) hs (R := R) (T := T)
  choose Ck hCk0 hCk using fun k : Fin d =>
    exists_abs_le_on_slab (continuousOn_heatAverage_posTime fun t ht => hφ t ht k) hs
      (R := R) (T := T)
  set M : ℝ := M0 + ∑ k, Mk k with hMdef
  set C : ℝ := ∑ k, Ck k with hCdef
  have hMk_le : ∀ k, Mk k ≤ ∑ k, Mk k := fun k =>
    Finset.single_le_sum (f := Mk) (fun j _ => hMk0 j) (Finset.mem_univ k)
  have hSum0 : 0 ≤ ∑ k, Mk k := Finset.sum_nonneg fun k _ => hMk0 k
  have hM0le : M0 ≤ M := by rw [hMdef]; linarith
  have hMkle : ∀ k, Mk k ≤ M := fun k => by rw [hMdef]; linarith [hMk_le k]
  have hM0' : 0 ≤ M := hM00.trans hM0le
  have hCkle : ∀ k, Ck k ≤ C := fun k =>
    Finset.single_le_sum (f := Ck) (fun j _ => hCk0 j) (Finset.mem_univ k)
  have hψi : Integrable ψ (volume.restrict B) := hψ.integrable one_le_two
  have hsub : ∀ a b : ℝ, |a - b| ≤ |a| + |b| := fun a b => by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  refine continuousOn_of_dominated (μ := volume.restrict B)
    (F := fun t x => greenTwoScaleExpansion aBar cd.φ t x y * ψ x)
    (bound := fun x => M * |ψ x| + ∑ k, M * (|cd.φ (unitVector k) x| * |ψ x| + C * |ψ x|))
    (fun t _ => ((memLp_greenTwoScaleExpansion_slice cd y hR t).aestronglyMeasurable).mul
      hψ.aestronglyMeasurable) ?_ ?_ ?_
  · intro t ht
    filter_upwards [ae_restrict_mem (measurableSet_ball_zero_l825h R)] with x hx
    have hz : (x, t) ∈ Metric.closedBall (0 : Vec d) R ×ˢ Icc s T :=
      ⟨ball_zero_subset_closedBall_l825h R hx, ht⟩
    have hz0 : ((0 : Vec d), t) ∈ Metric.closedBall (0 : Vec d) R ×ˢ Icc s T :=
      ⟨Metric.mem_closedBall_self hR.le, ht⟩
    have hH : |greenTwoScaleExpansion aBar cd.φ t x y| ≤
        M + ∑ k, M * (|cd.φ (unitVector k) x| + C) := by
      unfold greenTwoScaleExpansion
      refine (abs_add_le _ _).trans (add_le_add ((hM0 _ hz).trans hM0le)
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)))
      rw [abs_mul, mul_comm]
      exact mul_le_mul ((hMk k _ hz).trans (hMkle k))
        ((hsub _ _).trans (add_le_add_right ((hCk k _ hz0).trans (hCkle k)) _))
        (abs_nonneg _) hM0'
    rw [Real.norm_eq_abs, abs_mul]
    calc |greenTwoScaleExpansion aBar cd.φ t x y| * |ψ x|
        ≤ (M + ∑ k, M * (|cd.φ (unitVector k) x| + C)) * |ψ x| :=
          mul_le_mul_of_nonneg_right hH (abs_nonneg _)
      _ = M * |ψ x| + ∑ k, M * (|cd.φ (unitVector k) x| * |ψ x| + C * |ψ x|) := by
          rw [add_mul, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
  · refine (hψi.abs.const_mul M).add (integrable_finsetSum _ fun k _ => ?_)
    have h1 : Integrable (fun x => |cd.φ (unitVector k) x| * |ψ x|) (volume.restrict B) :=
      ((memLp_corrector_ball cd k hR).integrable_mul hψ).abs.congr
        (Eventually.of_forall fun x => by simp [abs_mul])
    exact (h1.add (hψi.abs.const_mul C)).const_mul M
  · refine Eventually.of_forall fun x => ?_
    have hH : ContinuousOn (fun t => greenTwoScaleExpansion aBar cd.φ t x y) (Icc s T) :=
      (continuousOn_slice_time (continuousOn_homogenizedHeatKernel_joint aBar y) x hs).add
        (continuousOn_finsetSum _ fun k _ =>
          (continuousOn_const.sub (continuousOn_slice_time
            (continuousOn_heatAverage_posTime fun t ht => hφ t ht k) x hs)).mul
            (continuousOn_slice_time (continuousOn_greenSlope_joint hsymm y k) x hs))
    exact hH.mul continuousOn_const

/-! ## `H` in `H¹_par(B_R × [s, T])` -/

/-- **The two-scale expansion `H(·, ·, y)` as an element of `H¹_par(B_R × [s, T])`** (filled
gap), for `0 < s` and `R > 0`, with the gradient `greenTwoScaleExpansionGrad`. -/
def greenTwoScaleExpansionParH1 (hsymm : aBar.transpose = aBar) (cd : CorrectorData a aBar)
    (y : Vec d) (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s) : PDE.ParH1Function (ball (0 : Vec d) R) (Icc s T) where
  toFun z := greenTwoScaleExpansion aBar cd.φ z.2 z.1 y
  grad z := greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ z.2 z.1 y
  memL2 := memLp_greenTwoScaleExpansion_slab hsymm cd hφ hR hs
  gradMemL2 i := memLp_greenTwoScaleExpansionGrad_slab hsymm cd hφ hR hs i
  sliceWeakGradient :=
    Eventually.of_forall fun t => hasWeakGradientOn_greenTwoScaleExpansion_slice cd y hR t
  sliceL2loc t _ _ _ hKU :=
    (memLp_greenTwoScaleExpansion_slice cd y hR t).mono_measure (Measure.restrict_mono hKU le_rfl)
  weakCont _ hψ := continuousOn_integral_greenTwoScaleExpansion_mul hsymm cd hφ hR hs hψ.1

theorem greenTwoScaleExpansionParH1_toFun (hsymm : aBar.transpose = aBar)
    (cd : CorrectorData a aBar) (y : Vec d)
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s) (z : Vec d × ℝ) :
    (greenTwoScaleExpansionParH1 hsymm cd y hφ hR hs (T := T)).toFun z =
      greenTwoScaleExpansion aBar cd.φ z.2 z.1 y := rfl

theorem greenTwoScaleExpansionParH1_grad (hsymm : aBar.transpose = aBar)
    (cd : CorrectorData a aBar) (y : Vec d)
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s) (z : Vec d × ℝ) :
    (greenTwoScaleExpansionParH1 hsymm cd y hφ hR hs (T := T)).grad z =
      greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ z.2 z.1 y := rfl

/-- `H(·, ·, y)` is in `H¹_par(B_R × [s, T])` with gradient `greenTwoScaleExpansionGrad`. -/
theorem exists_parH1_greenTwoScaleExpansion (hsymm : aBar.transpose = aBar)
    (cd : CorrectorData a aBar) (y : Vec d)
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s) :
    ∃ u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc s T),
      (∀ z, u.toFun z = greenTwoScaleExpansion aBar cd.φ z.2 z.1 y) ∧
      ∀ z, u.grad z = greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ z.2 z.1 y :=
  ⟨greenTwoScaleExpansionParH1 hsymm cd y hφ hR hs, fun _ => rfl, fun _ => rfl⟩

end QSH
