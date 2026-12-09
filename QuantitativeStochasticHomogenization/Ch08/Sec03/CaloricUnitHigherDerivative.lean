import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorFubini
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernelSmooth
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Derivatives of every order of the unit caloric commutator integral

This is the interior regularity (8.30) of AKM at unit scale for the heat equation, in the form
used by the polynomial approximation (8.33): the representative
`caloricUnitCommutatorIntegral w` of a caloric function `w` on `Q_1` is smooth on the common
cutoff neighborhood `B_{9/16} × (-5/16, 1/16)`, and for every order `n` there is a constant
`C(n, d)` with `‖∇ⁿ (caloricUnitCommutatorIntegral w)‖ ≤ C ∫_{Q_1} |w|` there.

The commutator kernel is a finite sum of smooth cutoff coefficients in the integration variable
times ordered heat-kernel derivatives at the space-time difference. A coefficient is nonzero only
where the difference stays away from the pole (in time or in space), so every parameter
derivative of the kernel is bounded on the cutoff neighborhood, uniformly in the integration
variable; the derivatives then pass through the integral order by order.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace QSH

open TwoScale

/-! ### Differentiating a parametric integral to every order -/

section Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {F : E → α → ℝ} {N : Set E} {w : α → ℝ}

private theorem differentiableAt_iteratedFDeriv_of_contDiffOn {f : E → ℝ} (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f N) (n : ℕ) {p : E} (hp : p ∈ N) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ n f) p := by
  have h := (contDiffOn_infty.1 hf (n + 1)).differentiableOn_iteratedFDerivWithin
    (m := n) (by exact_mod_cast n.lt_succ_self) hN.uniqueDiffOn p hp
  have he : iteratedFDeriv ℝ n f =ᶠ[𝓝 p] iteratedFDerivWithin ℝ n f N :=
    Filter.eventually_of_mem (hN.mem_nhds hp) fun q hq =>
      (iteratedFDerivWithin_of_isOpen n hN hq).symm
  exact (h.differentiableAt (hN.mem_nhds hp)).congr_of_eventuallyEq he

private theorem integrable_smul_iteratedFDeriv (hw : Integrable w μ)
    (hm : ∀ n : ℕ, ∀ p ∈ N,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ n (fun q => F q z) p) μ)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ᵐ z ∂μ, ∀ p ∈ N,
      ‖iteratedFDeriv ℝ n (fun q => F q z) p‖ ≤ C)
    (n : ℕ) {p : E} (hp : p ∈ N) :
    Integrable (fun z => w z • iteratedFDeriv ℝ n (fun q => F q z) p) μ := by
  obtain ⟨C, hC⟩ := hb n
  refine (hw.norm.const_mul C).mono' (hw.aestronglyMeasurable.smul (hm n p hp)) ?_
  filter_upwards [hC] with z hz
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hz p hp) (norm_nonneg _)

private theorem hasFDerivAt_integral_smul_iteratedFDeriv (hN : IsOpen N) (hw : Integrable w μ)
    (hs : ∀ z, ContDiffOn ℝ ∞ (fun q => F q z) N)
    (hm : ∀ n : ℕ, ∀ p ∈ N,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ n (fun q => F q z) p) μ)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ᵐ z ∂μ, ∀ p ∈ N,
      ‖iteratedFDeriv ℝ n (fun q => F q z) p‖ ≤ C)
    (n : ℕ) {p : E} (hp : p ∈ N) :
    HasFDerivAt (fun q => ∫ z, w z • iteratedFDeriv ℝ n (fun r => F r z) q ∂μ)
      (∫ z, w z • fderiv ℝ (iteratedFDeriv ℝ n (fun r => F r z)) p ∂μ) p := by
  obtain ⟨C, hC⟩ := hb (n + 1)
  have hm' : AEStronglyMeasurable
      (fun z => fderiv ℝ (iteratedFDeriv ℝ n (fun r => F r z)) p) μ :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E)
      ℝ).continuous.comp_aestronglyMeasurable
      (hm (n + 1) p hp)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun z => C * ‖w z‖)
    (F' := fun q z => w z • fderiv ℝ (iteratedFDeriv ℝ n (fun r => F r z)) q)
    (hN.mem_nhds hp) ?_ (integrable_smul_iteratedFDeriv hw hm hb n hp)
    (hw.aestronglyMeasurable.smul hm') ?_ (hw.norm.const_mul C) ?_
  · filter_upwards [hN.mem_nhds hp] with q hq
    exact hw.aestronglyMeasurable.smul (hm n q hq)
  · filter_upwards [hC] with z hz q hq
    rw [norm_smul, norm_fderiv_iteratedFDeriv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hz q hq) (norm_nonneg _)
  · filter_upwards [] with z q hq
    exact (differentiableAt_iteratedFDeriv_of_contDiffOn hN (hs z) n hq).hasFDerivAt.const_smul
      (w z)

private theorem iteratedFDeriv_integral_mul_eq (hN : IsOpen N) (hw : Integrable w μ)
    (hs : ∀ z, ContDiffOn ℝ ∞ (fun q => F q z) N)
    (hm : ∀ n : ℕ, ∀ p ∈ N,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ n (fun q => F q z) p) μ)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ᵐ z ∂μ, ∀ p ∈ N,
      ‖iteratedFDeriv ℝ n (fun q => F q z) p‖ ≤ C)
    (n : ℕ) {p : E} (hp : p ∈ N) :
    iteratedFDeriv ℝ n (fun q => ∫ z, w z * F q z ∂μ) p =
      ∫ z, w z • iteratedFDeriv ℝ n (fun r => F r z) p ∂μ := by
  induction n generalizing p with
  | zero =>
    ext m
    rw [iteratedFDeriv_zero_apply,
      ContinuousMultilinearMap.integral_apply (integrable_smul_iteratedFDeriv hw hm hb 0 hp)]
    simp only [smul_apply, iteratedFDeriv_zero_apply, smul_eq_mul]
  | succ n ih =>
    have he : iteratedFDeriv ℝ n (fun q => ∫ z, w z * F q z ∂μ) =ᶠ[𝓝 p]
        fun q => ∫ z, w z • iteratedFDeriv ℝ n (fun r => F r z) q ∂μ :=
      Filter.eventually_of_mem (hN.mem_nhds hp) fun q hq => ih hq
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he.fderiv_eq,
      (hasFDerivAt_integral_smul_iteratedFDeriv hN hw hs hm hb n hp).fderiv]
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm
    change e _ = _
    refine (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      e.toContinuousLinearEquiv
      (fun z => w z • fderiv ℝ (iteratedFDeriv ℝ n (fun r => F r z)) p)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change e (w z • _) = _
    rw [LinearIsometryEquiv.map_smul]
    rfl

private theorem contDiffOn_integral_mul (hN : IsOpen N) (hw : Integrable w μ)
    (hs : ∀ z, ContDiffOn ℝ ∞ (fun q => F q z) N)
    (hm : ∀ n : ℕ, ∀ p ∈ N,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ n (fun q => F q z) p) μ)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ᵐ z ∂μ, ∀ p ∈ N,
      ‖iteratedFDeriv ℝ n (fun q => F q z) p‖ ≤ C) :
    ContDiffOn ℝ ∞ (fun q => ∫ z, w z * F q z ∂μ) N := by
  apply contDiffOn_of_differentiableOn (n := ⊤)
  intro m _ p hp
  have he : iteratedFDerivWithin ℝ m (fun q => ∫ z, w z * F q z ∂μ) N =ᶠ[𝓝 p]
      fun q => ∫ z, w z • iteratedFDeriv ℝ m (fun r => F r z) q ∂μ :=
    Filter.eventually_of_mem (hN.mem_nhds hp) fun q hq =>
      (iteratedFDerivWithin_of_isOpen m hN hq).trans
        (iteratedFDeriv_integral_mul_eq hN hw hs hm hb m hq)
  exact ((hasFDerivAt_integral_smul_iteratedFDeriv hN hw hs hm hb m
    hp).differentiableAt.congr_of_eventuallyEq
    he).differentiableWithinAt

end Parametric

/-! ### The heat-kernel pieces as functions of the space-time difference -/

variable {d : ℕ}

/-- An ordered heat-kernel derivative (extended by zero) as a function of the space-time
difference `q = p - z`: its value is the kernel at time `q.2` and position `-q.1`. -/
def caloricUnitShiftedHeatKernel (l : List (Fin d)) (q : Vec d × ℝ) : ℝ :=
  heatKernelDerivZeroExtension l (q.2, -q.1)

/-- The differences at which the shifted heat kernel is smooth: away from the origin. -/
def caloricUnitShiftedDomain (d : ℕ) : Set (Vec d × ℝ) :=
  {q | 0 < q.2 ∨ q.2 < 0 ∨ 0 < euclideanNorm (-q.1)}

theorem isOpen_caloricUnitShiftedDomain : IsOpen (caloricUnitShiftedDomain d) := by
  have h : caloricUnitShiftedDomain d =
      (fun q : Vec d × ℝ => ((q.2, -q.1) : ℝ × Vec d)) ⁻¹' heatKernelZeroExtensionDomain d := rfl
  rw [h]
  exact isOpen_heatKernelZeroExtensionDomain.preimage (by fun_prop)

theorem contDiffOn_caloricUnitShiftedHeatKernel (l : List (Fin d)) :
    ContDiffOn ℝ ∞ (caloricUnitShiftedHeatKernel l) (caloricUnitShiftedDomain d) :=
  (contDiffOn_heatKernelDerivZeroExtension l).comp (by fun_prop : ContDiff ℝ ∞
    (fun q : Vec d × ℝ => ((q.2, -q.1) : ℝ × Vec d))).contDiffOn fun _ hq => hq

private theorem norm_le_euclideanNorm_unitHigher (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanSq dot
  apply Real.abs_le_sqrt
  calc v i ^ 2 = v i * v i := sq _
    _ ≤ ∑ j, v j * v j :=
      Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)

private theorem subsingleton_compl_caloricUnitShiftedDomain :
    (caloricUnitShiftedDomain d)ᶜ.Subsingleton := by
  have h0 : ∀ q ∈ (caloricUnitShiftedDomain d)ᶜ, q = 0 := by
    intro q hq
    simp only [caloricUnitShiftedDomain, mem_compl_iff, mem_ofPred_eq, not_or, not_lt] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    have hn : ‖-q.1‖ ≤ 0 := (norm_le_euclideanNorm_unitHigher _).trans h3
    have hq1 : q.1 = 0 := by simpa using hn
    exact Prod.ext hq1 (le_antisymm h1 h2)
  intro a ha b hb
  rw [h0 a ha, h0 b hb]

private theorem secondCountableTopology_continuousMultilinearMap (n : ℕ) :
    SecondCountableTopology (ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec d × ℝ) ℝ) := by
  induction n with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ (Vec d × ℝ) ℝ).toHomeomorph.secondCountableTopology
  | succ n ih =>
    have := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Vec d × ℝ)
      ℝ).toHomeomorph.secondCountableTopology

/-- Every iterated derivative of the shifted heat kernel is strongly measurable. -/
theorem stronglyMeasurable_iteratedFDeriv_caloricUnitShiftedHeatKernel
    (l : List (Fin d)) (n : ℕ) :
    StronglyMeasurable (iteratedFDeriv ℝ n (caloricUnitShiftedHeatKernel l)) := by
  classical
  borelize (ContinuousMultilinearMap ℝ (fun _ : Fin n => Vec d × ℝ) ℝ)
  have hc : ContinuousOn (iteratedFDeriv ℝ n (caloricUnitShiftedHeatKernel l))
      (caloricUnitShiftedDomain d) :=
    ((contDiffOn_infty.1 (contDiffOn_caloricUnitShiftedHeatKernel l)
      n).continuousOn_iteratedFDerivWithin
      le_rfl isOpen_caloricUnitShiftedDomain.uniqueDiffOn).congr fun q hq =>
        (iteratedFDerivWithin_of_isOpen n isOpen_caloricUnitShiftedDomain hq).symm
  have hm := hc.measurable_piecewise (g := iteratedFDeriv ℝ n (caloricUnitShiftedHeatKernel l))
    (subsingleton_compl_caloricUnitShiftedDomain.continuousOn _)
    isOpen_caloricUnitShiftedDomain.measurableSet
  rw [Set.piecewise_same] at hm
  have := secondCountableTopology_continuousMultilinearMap (d := d) n
  exact hm.stronglyMeasurable

/-- On a bounded set of differences that stay away from the pole in positive time or in space,
every iterated derivative of the shifted heat kernel is bounded. -/
theorem exists_norm_iteratedFDeriv_caloricUnitShiftedHeatKernel_le
    (l : List (Fin d)) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Vec d × ℝ, ‖q.1‖ ≤ 2 → |q.2| ≤ 2 →
      (q.2 < 0 ∨ 1 / 4 ≤ q.2 ∨ 1 / 16 ≤ euclideanNorm (-q.1)) →
      ‖iteratedFDeriv ℝ n (caloricUnitShiftedHeatKernel l) q‖ ≤ C := by
  set K : Set (Vec d × ℝ) := (Metric.closedBall 0 2 ×ˢ Icc (1 / 4) 2) ∪
    ((Metric.closedBall 0 2 ∩ {x | 1 / 16 ≤ euclideanNorm (-x)}) ×ˢ Icc (-2) 2) with hK
  have hKc : IsCompact K := by
    refine ((isCompact_closedBall 0 2).prod isCompact_Icc).union
      (((isCompact_closedBall 0 2).inter_right ?_).prod isCompact_Icc)
    exact isClosed_le continuous_const (continuous_euclideanNorm.comp continuous_neg)
  have hKD : K ⊆ caloricUnitShiftedDomain d := by
    rintro q (⟨_, h2⟩ | ⟨⟨_, h1⟩, _⟩)
    · exact Or.inl (lt_of_lt_of_le (by norm_num) h2.1)
    · exact Or.inr (Or.inr (lt_of_lt_of_le (by norm_num) h1))
  have hc : ContinuousOn (iteratedFDeriv ℝ n (caloricUnitShiftedHeatKernel l))
      (caloricUnitShiftedDomain d) :=
    ((contDiffOn_infty.1 (contDiffOn_caloricUnitShiftedHeatKernel l)
      n).continuousOn_iteratedFDerivWithin
      le_rfl isOpen_caloricUnitShiftedDomain.uniqueDiffOn).congr fun q hq =>
        (iteratedFDerivWithin_of_isOpen n isOpen_caloricUnitShiftedDomain hq).symm
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hc.mono hKD)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro q h1 h2 hq
  have habs := abs_le.1 h2
  rcases hq with h | h | h
  · have hz : caloricUnitShiftedHeatKernel l =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with r hr
      exact heatKernelDerivZeroExtension_of_nonpos l _ (le_of_lt hr)
    rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact le_max_right _ _
  · exact (hC q (Or.inl ⟨mem_closedBall_zero_iff.2 h1, h, habs.2⟩)).trans (le_max_left _ _)
  · exact (hC q (Or.inr ⟨⟨mem_closedBall_zero_iff.2 h1, h⟩, habs⟩)).trans (le_max_left _ _)

/-! ### The commutator kernel as a coefficient sum -/

/-- The ordered spatial word of each piece of the commutator kernel. -/
def caloricUnitCommutatorWord : Option (Fin d) → List (Fin d)
  | none => []
  | some i => [i]

/-- The cutoff coefficient of each piece of the commutator kernel. -/
def caloricUnitCommutatorCoeff (z : Vec d × ℝ) : Option (Fin d) → ℝ
  | none => caloricUnitSpatialCutoff z.1 * deriv caloricUnitTimeCutoff z.2 +
      caloricUnitTimeCutoff z.2 * PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1
  | some i => 2 * caloricUnitTimeCutoff z.2 *
      PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1

theorem caloricUnitCommutatorKernel_eq_sum (q z : Vec d × ℝ) :
    caloricUnitCommutatorKernel q z =
      ∑ j : Option (Fin d), caloricUnitCommutatorCoeff z j •
        caloricUnitShiftedHeatKernel (caloricUnitCommutatorWord j) (q - z) := by
  rw [Fintype.sum_option]
  simp only [caloricUnitCommutatorKernel, caloricUnitCommutatorTimeKernel,
    caloricUnitCommutatorSpaceKernel, caloricUnitCommutatorCoeff, caloricUnitCommutatorWord,
    caloricUnitShiftedHeatKernel, Prod.fst_sub, Prod.snd_sub, neg_sub, smul_eq_mul,
    mul_assoc, Finset.mul_sum]
  ring

private theorem continuous_caloricUnitCommutatorCoeff (j : Option (Fin d)) :
    Continuous (fun z : Vec d × ℝ => caloricUnitCommutatorCoeff z j) := by
  have htime : Continuous (fun z : Vec d × ℝ => caloricUnitTimeCutoff z.2) :=
    contDiff_caloricUnitTimeCutoff.continuous.comp continuous_snd
  have htd : Continuous (fun z : Vec d × ℝ => deriv caloricUnitTimeCutoff z.2) :=
    (contDiff_caloricUnitTimeCutoff.continuous_deriv (by simp)).comp continuous_snd
  have hsp : Continuous (fun z : Vec d × ℝ => caloricUnitSpatialCutoff z.1) :=
    contDiff_caloricUnitSpatialCutoff.continuous.comp continuous_fst
  cases j with
  | none =>
    have hlap : Continuous (PDE.euclideanCoordLaplacian
        (caloricUnitSpatialCutoff : Vec d → ℝ)) := by
      unfold PDE.euclideanCoordLaplacian
      refine continuous_finsetSum _ fun i _ => ?_
      exact (PDE.contDiff_euclideanCoordDeriv
        (PDE.contDiff_euclideanCoordDeriv contDiff_caloricUnitSpatialCutoff i) i).continuous
    exact (hsp.mul htd).add (htime.mul (hlap.comp continuous_fst))
  | some i =>
    exact (continuous_const.mul htime).mul
      ((PDE.contDiff_euclideanCoordDeriv contDiff_caloricUnitSpatialCutoff i).continuous.comp
        continuous_fst)

/-- A nonzero coefficient keeps the difference away from the pole. -/
private theorem caloricUnitCommutatorCoeff_ne_zero_good {p z : Vec d × ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) {j : Option (Fin d)}
    (hj : caloricUnitCommutatorCoeff z j ≠ 0) :
    (p - z).2 < 0 ∨ 1 / 4 ≤ (p - z).2 ∨ 1 / 16 ≤ euclideanNorm (-(p - z).1) := by
  simp only [Prod.fst_sub, Prod.snd_sub, neg_sub]
  by_cases hz : z.1 ∈ ball 0 (5 / 8)
  · have hd (i : Fin d) : PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 = 0 := by
      simpa only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector] using
        coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i hz
    have hl : PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1 = 0 := by
      unfold PDE.euclideanCoordLaplacian PDE.euclideanCoordSecondDeriv
      apply Finset.sum_eq_zero
      intro i _
      change coordinateDerivative i (coordinateDerivative i caloricUnitSpatialCutoff) z.1 = 0
      exact coordinateDerivative_coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i i hz
    cases j with
    | none =>
      have ht : deriv caloricUnitTimeCutoff z.2 ≠ 0 := by
        intro h0
        apply hj
        simp only [caloricUnitCommutatorCoeff, h0, hl, mul_zero, add_zero]
      by_cases hs : z.2 ≤ p.2
      · exact Or.inr (Or.inl (caloricUnitCutoffNeighborhood_time_derivative_gap hp hs ht))
      · exact Or.inl (sub_neg.mpr (lt_of_not_ge hs))
    | some i =>
      exact (hj (by simp only [caloricUnitCommutatorCoeff, hd, mul_zero])).elim
  · exact Or.inr (Or.inr (caloricUnitCutoffNeighborhood_spatial_gap hp hz))

private theorem mem_caloricUnitShiftedDomain_of_good {q : Vec d × ℝ}
    (hq : q.2 < 0 ∨ 1 / 4 ≤ q.2 ∨ 1 / 16 ≤ euclideanNorm (-q.1)) :
    q ∈ caloricUnitShiftedDomain d := by
  rcases hq with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (lt_of_lt_of_le (by norm_num) h)
  · exact Or.inr (Or.inr (lt_of_lt_of_le (by norm_num) h))

/-- Iterated derivatives of a coefficient sum, where every piece with a nonzero coefficient
is smooth at the point. -/
private theorem iteratedFDeriv_coeff_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → E → ℝ) (n : ℕ) (x : E)
    (h : ∀ j ∈ s, c j ≠ 0 → ContDiffAt ℝ n (g j) x) :
    iteratedFDeriv ℝ n (fun y => ∑ j ∈ s, c j • g j y) x =
      ∑ j ∈ s, c j • iteratedFDeriv ℝ n (g j) x := by
  classical
  have hf : (fun y => ∑ j ∈ s, c j • g j y) = fun y => ∑ j ∈ s with c j ≠ 0, c j • g j y := by
    funext y
    exact (Finset.sum_filter_of_ne (p := fun j => c j ≠ 0)
      fun j _ hj hc => hj (by rw [hc, zero_smul])).symm
  have hR : ∑ j ∈ s with c j ≠ 0, c j • iteratedFDeriv ℝ n (g j) x =
      ∑ j ∈ s, c j • iteratedFDeriv ℝ n (g j) x :=
    Finset.sum_filter_of_ne (p := fun j => c j ≠ 0) fun j _ hj hc => hj (by rw [hc, zero_smul])
  rw [hf, iteratedFDeriv_fun_sum_apply, ← hR]
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hjs, hc⟩ := Finset.mem_filter.1 hj
    exact iteratedFDeriv_const_smul_apply' (h j hjs hc)
  · intro j hj
    obtain ⟨hjs, hc⟩ := Finset.mem_filter.1 hj
    exact (h j hjs hc).const_smul (c j)

/-- The iterated parameter derivatives of the commutator kernel on the cutoff neighborhood. -/
theorem iteratedFDeriv_caloricUnitCommutatorKernel_eq (n : ℕ) {p : Vec d × ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) (z : Vec d × ℝ) :
    iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p =
      ∑ j : Option (Fin d), caloricUnitCommutatorCoeff z j •
        iteratedFDeriv ℝ n (caloricUnitShiftedHeatKernel (caloricUnitCommutatorWord j))
          (p - z) := by
  have hf : (fun q => caloricUnitCommutatorKernel q z) = fun q =>
      ∑ j : Option (Fin d), caloricUnitCommutatorCoeff z j •
        caloricUnitShiftedHeatKernel (caloricUnitCommutatorWord j) (q - z) :=
    funext fun q => caloricUnitCommutatorKernel_eq_sum q z
  rw [hf, iteratedFDeriv_coeff_sum (g := fun j q =>
    caloricUnitShiftedHeatKernel (caloricUnitCommutatorWord j) (q - z))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedFDeriv_comp_sub]
  · intro j _ hj
    have hD := mem_caloricUnitShiftedDomain_of_good (caloricUnitCommutatorCoeff_ne_zero_good hp hj)
    have hc : ContDiffAt ℝ n (caloricUnitShiftedHeatKernel (caloricUnitCommutatorWord j)) (p - z) :=
      (contDiffOn_infty.1 (contDiffOn_caloricUnitShiftedHeatKernel _) n).contDiffAt
        (isOpen_caloricUnitShiftedDomain.mem_nhds hD)
    have h2 : ContDiffAt ℝ n (fun q : Vec d × ℝ => q - z) p := contDiffAt_id.sub contDiffAt_const
    have h3 := hc.comp (f := fun q : Vec d × ℝ => q - z) p h2
    exact h3

/-- The iterated parameter derivatives of the commutator kernel are strongly measurable in the
integration variable. -/
theorem stronglyMeasurable_iteratedFDeriv_caloricUnitCommutatorKernel (n : ℕ) {p : Vec d × ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    StronglyMeasurable
      (fun z => iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p) := by
  simp only [iteratedFDeriv_caloricUnitCommutatorKernel_eq n hp]
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
  exact (continuous_caloricUnitCommutatorCoeff j).stronglyMeasurable.smul
    ((stronglyMeasurable_iteratedFDeriv_caloricUnitShiftedHeatKernel _ n).comp_measurable
      (measurable_const.sub measurable_id))

/-- Every iterated parameter derivative of the commutator kernel is bounded on the cutoff
neighborhood, uniformly over the unit cylinder. -/
theorem exists_norm_iteratedFDeriv_caloricUnitCommutatorKernel_le (d n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ∀ z ∈ ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        ‖iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p‖ ≤ C := by
  have hpiece : ∀ j : Option (Fin d), ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ caloricUnitCutoffNeighborhood d, ∀ z ∈ ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        ‖caloricUnitCommutatorCoeff z j • iteratedFDeriv ℝ n
          (caloricUnitShiftedHeatKernel (caloricUnitCommutatorWord j)) (p - z)‖ ≤ C := by
    intro j
    obtain ⟨A, hA0, hA⟩ :=
      exists_norm_iteratedFDeriv_caloricUnitShiftedHeatKernel_le (caloricUnitCommutatorWord j) n
    have hKz : IsCompact (Metric.closedBall (0 : Vec d) 1 ×ˢ Icc (-1 : ℝ) 0) :=
      (isCompact_closedBall 0 1).prod isCompact_Icc
    obtain ⟨B, hB⟩ := hKz.exists_bound_of_continuousOn
      (continuous_caloricUnitCommutatorCoeff (d := d) j).continuousOn
    refine ⟨max B 0 * A, mul_nonneg (le_max_right _ _) hA0, ?_⟩
    intro p hp z hz
    rw [norm_smul]
    by_cases hj : caloricUnitCommutatorCoeff z j = 0
    · rw [hj, norm_zero, zero_mul]
      exact mul_nonneg (le_max_right _ _) hA0
    have hz1 : euclideanNorm z.1 < 1 := by
      simpa only [ball, sub_zero, mem_ofPred_eq] using hz.1
    have hp1 : euclideanNorm p.1 < 9 / 16 := by
      simpa only [ball, sub_zero, mem_ofPred_eq] using hp.1
    have hzK : z ∈ Metric.closedBall (0 : Vec d) 1 ×ˢ Icc (-1 : ℝ) 0 :=
      ⟨mem_closedBall_zero_iff.2 ((norm_le_euclideanNorm_unitHigher _).trans hz1.le),
        hz.2.1.le, hz.2.2⟩
    have hq1 : ‖(p - z).1‖ ≤ 2 := by
      rw [Prod.fst_sub]
      have h1 := norm_sub_le p.1 z.1
      have h2 : ‖p.1‖ ≤ euclideanNorm p.1 := norm_le_euclideanNorm_unitHigher _
      have h3 : ‖z.1‖ ≤ euclideanNorm z.1 := norm_le_euclideanNorm_unitHigher _
      linarith
    have hq2 : |(p - z).2| ≤ 2 := by
      rw [Prod.snd_sub, abs_le]
      have := hp.2.1
      have := hp.2.2
      have := hz.2.1
      have := hz.2.2
      constructor <;> linarith
    have hT := hA (p - z) hq1 hq2 (caloricUnitCommutatorCoeff_ne_zero_good hp hj)
    have hc : ‖caloricUnitCommutatorCoeff z j‖ ≤ max B 0 := (hB z hzK).trans (le_max_left _ _)
    exact mul_le_mul hc hT (norm_nonneg _) (le_max_right _ _)
  choose C hC0 hC using hpiece
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC0 j, ?_⟩
  intro p hp z hz
  rw [iteratedFDeriv_caloricUnitCommutatorKernel_eq n hp]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hC j p hp z hz)

/-! ### The commutator integral -/

private theorem caloricUnitCommutatorIntegral_hyps (d : ℕ) :
    (∀ n : ℕ, ∀ p ∈ caloricUnitCutoffNeighborhood d,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ n
        (fun q => caloricUnitCommutatorKernel q z) p)
        (volume.restrict (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))) ∧
    (∀ n : ℕ, ∃ C : ℝ, ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)),
      ∀ p ∈ caloricUnitCutoffNeighborhood d,
        ‖iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p‖ ≤ C) := by
  refine ⟨fun n p hp =>
    (stronglyMeasurable_iteratedFDeriv_caloricUnitCommutatorKernel n hp).aestronglyMeasurable,
    fun n => ?_⟩
  obtain ⟨C, _, hC⟩ := exists_norm_iteratedFDeriv_caloricUnitCommutatorKernel_le d n
  refine ⟨C, ?_⟩
  filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
    measurableSet_Ioc)] with z hz p hp
  exact hC p hp z hz

/-- The integrand of every iterated derivative of the commutator integral is integrable. -/
theorem integrableOn_smul_iteratedFDeriv_caloricUnitCommutatorKernel
    {w : Vec d × ℝ → ℝ} (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    (n : ℕ) {p : Vec d × ℝ} (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    IntegrableOn (fun z => w z • iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p)
      (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) :=
  integrable_smul_iteratedFDeriv hw (caloricUnitCommutatorIntegral_hyps d).1
    (caloricUnitCommutatorIntegral_hyps d).2 n hp

/-- Every iterated derivative of the commutator integral is the integral of the corresponding
parameter derivative of the kernel. -/
theorem iteratedFDeriv_caloricUnitCommutatorIntegral
    {w : Vec d × ℝ → ℝ} (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    (n : ℕ) {p : Vec d × ℝ} (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    iteratedFDeriv ℝ n (caloricUnitCommutatorIntegral w) p =
      ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        w z • iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p :=
  iteratedFDeriv_integral_mul_eq (isOpen_caloricUnitCutoffNeighborhood d) hw
    contDiffOn_caloricUnitCommutatorKernel (caloricUnitCommutatorIntegral_hyps d).1
    (caloricUnitCommutatorIntegral_hyps d).2 n hp

/-- The commutator integral of an integrable datum is smooth on the cutoff neighborhood. -/
theorem contDiffOn_infty_caloricUnitCommutatorIntegral
    {w : Vec d × ℝ → ℝ} (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) :
    ContDiffOn ℝ ∞ (caloricUnitCommutatorIntegral w) (caloricUnitCutoffNeighborhood d) :=
  contDiffOn_integral_mul (isOpen_caloricUnitCutoffNeighborhood d) hw
    contDiffOn_caloricUnitCommutatorKernel (caloricUnitCommutatorIntegral_hyps d).1
    (caloricUnitCommutatorIntegral_hyps d).2

/-- (8.30) at unit scale for the heat equation: every iterated derivative of the commutator
integral is controlled on the cutoff neighborhood by the integral of the absolute datum. -/
theorem exists_norm_iteratedFDeriv_caloricUnitCommutatorIntegral_le (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec d × ℝ → ℝ),
      IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) →
      ∀ p ∈ caloricUnitCutoffNeighborhood d,
        ‖iteratedFDeriv ℝ n (caloricUnitCommutatorIntegral w) p‖ ≤
          C * ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z| := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDeriv_caloricUnitCommutatorKernel_le d n
  refine ⟨B + 1, by linarith, ?_⟩
  intro w hw p hp
  have hK' : ∀ z ∈ ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
      ‖w z • iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p‖ ≤
        (B + 1) * |w z| := by
    intro z hz
    rw [norm_smul, Real.norm_eq_abs, mul_comm |w z|]
    exact mul_le_mul_of_nonneg_right ((hB p hp z hz).trans (by linarith)) (abs_nonneg _)
  rw [iteratedFDeriv_caloricUnitCommutatorIntegral hw n hp]
  calc
    _ ≤ ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        ‖w z • iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, (B + 1) * |w z| := by
      apply integral_mono_ae _ (hw.abs.const_mul (B + 1))
      · filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
          measurableSet_Ioc)] with z hz
        exact hK' z hz
      · exact (integrable_smul_iteratedFDeriv hw (caloricUnitCommutatorIntegral_hyps d).1
          (caloricUnitCommutatorIntegral_hyps d).2 n hp).norm
    _ = _ := integral_const_mul _ _

end QSH
