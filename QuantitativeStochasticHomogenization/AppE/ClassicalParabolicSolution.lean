import QuantitativeStochasticHomogenization.Ch08.Sec02.CaloricInteriorGrad
import QuantitativeStochasticHomogenization.AppE.Statements

/-!
# Classical solutions are weak solutions in `(0, ∞) × ℝ^d`

Library adapter (for the heat kernel as the Green function of the identity, Lemma 9.18 at
`Λ = 1`). A function `W` which is `C²` on an open set `Ω` of space-time and solves
`∂ₜW = ∇·(A∇W)` there pointwise, for a constant matrix `A`, is a weak solution:

* `parH1OfContDiffOnSet`: a `C¹` function on `Ω` as an element of `H¹_par(B_R(x) × I)` when the
  cylinder lies in a compact subset of `Ω`, for any measurable time set `I` (the version
  `parH1OfContDiffOn` of Section 8.2 is for `I = (a, b]`);
* `integral_weakIntegrand_eq_zero_of_classical`: the weak identity
  `∫ (-W ∂ₜφ + A∇W · ∇φ) = 0` for `C¹` tests `φ` with compact support in `Ω`, by integration by
  parts (`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) against `W` and `(A∇W)ᵢ`;
* `isHalfSpaceParabolicSolution_of_classical`: for a coefficient field equal to `A` everywhere and
  `W` classical on `ℝ^d × (0, ∞)`, `IsHalfSpaceParabolicSolution a W (∇W)`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Helpers -/

private theorem norm_le_euclideanNorm_cp (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    show v i ^ 2 ≤ ∑ j, v j * v j
    rw [sq]
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
      (Finset.mem_univ i)

private theorem continuous_euclideanNorm_cp : Continuous (euclideanNorm : Vec d → ℝ) := by
  show Continuous fun x : Vec d => Real.sqrt (∑ i, x i * x i)
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))

private theorem isOpen_ball_cp (x : Vec d) (R : ℝ) : IsOpen (ball x R) :=
  isOpen_lt (continuous_euclideanNorm_cp.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem ball_subset_metricBall_cp (x : Vec d) (r : ℝ) : ball x r ⊆ Metric.ball x r :=
  fun y (hy : euclideanNorm (y - x) < r) => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_euclideanNorm_cp _).trans_lt hy

/-- The closed Euclidean ball is compact. -/
theorem isCompact_closedEuclideanBall_cp (x : Vec d) (R : ℝ) :
    IsCompact {y : Vec d | euclideanNorm (y - x) ≤ R} := by
  refine (isCompact_closedBall x R).of_isClosed_subset ?_ fun y hy => ?_
  · exact isClosed_le (continuous_euclideanNorm_cp.comp (continuous_id.sub continuous_const))
      continuous_const
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_euclideanNorm_cp _).trans hy

private theorem memLp_two_of_continuousOn_isCompact_cp {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} {K S : Set X} (hK : IsCompact K) (hf : ContinuousOn f K) (hS : MeasurableSet S)
    (hSK : S ⊆ K) : MemLp f 2 (μ.restrict S) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hSK).trans_lt hK.measure_lt_top⟩
  exact MemLp.of_bound ((hf.mono hSK).aestronglyMeasurable hS) M
    (ae_restrict_of_forall_mem hS fun z hz => hM z (hSK hz))

private theorem fderiv_slice_apply_cp {g : Vec d × ℝ → ℝ} {y : Vec d} {t : ℝ}
    (hd : DifferentiableAt ℝ g (y, t)) (v : Vec d) :
    fderiv ℝ (fun y => g (y, t)) y v = fderiv ℝ g (y, t) (v, 0) := by
  have hfd := (hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y t)).fderiv
  rw [show (fun y => g (y, t)) = g ∘ fun y => (y, t) from rfl, hfd]
  rfl

/-- A product `f g` is continuous when `f` is continuous on an open `Ω` containing the support
of the continuous `g`. -/
theorem continuous_mul_of_tsupport_subset {Ω : Set (Vec d × ℝ)} (hΩ : IsOpen Ω)
    {f g : Vec d × ℝ → ℝ} (hf : ContinuousOn f Ω) (hg : Continuous g)
    (hgΩ : tsupport g ⊆ Ω) : Continuous fun z => f z * g z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ Ω
  · exact (hf.continuousAt (hΩ.mem_nhds hz)).mul hg.continuousAt
  · have h0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hgΩ h)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h0] with w hw
    rw [hw, Pi.zero_apply, mul_zero]

/-! ## `C¹` functions as parabolic energy functions -/

/-- A function `C¹` on an open `Ω` is a parabolic energy function on `B_R(x) × I` (`I` measurable)
when this cylinder lies in a compact subset of `Ω`. -/
def parH1OfContDiffOnSet {Ω : Set (Vec d × ℝ)} (hΩ : IsOpen Ω) {g : Vec d × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g Ω) {x : Vec d} {R : ℝ} {I : Set ℝ} (hI : MeasurableSet I)
    {K : Set (Vec d × ℝ)} (hK : IsCompact K) (hBK : ball x R ×ˢ I ⊆ K) (hKΩ : K ⊆ Ω) :
    PDE.ParH1Function (ball x R) I where
  toFun := g
  grad := PDE.parSpaceGrad g
  memL2 := memLp_two_of_continuousOn_isCompact_cp hK (hg.continuousOn.mono hKΩ)
    ((isOpen_ball_cp x R).measurableSet.prod hI) hBK
  gradMemL2 i := memLp_two_of_continuousOn_isCompact_cp hK
    (((hg.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).mono hKΩ)
    ((isOpen_ball_cp x R).measurableSet.prod hI) hBK
  sliceWeakGradient := by
    refine ae_restrict_of_forall_mem hI fun t ht => ?_
    have hsl : ContDiffOn ℝ 1 (PDE.parSlice g t) (ball x R) :=
      hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun y hy => hKΩ (hBK ⟨hy, ht⟩)
    intro i φ hφ hφc hφs
    refine (PDE.HasWeakGradientOn.of_contDiffOn (isOpen_ball_cp x R) hsl i φ hφ hφc hφs).trans ?_
    congr 1
    refine setIntegral_congr_fun (isOpen_ball_cp x R).measurableSet fun y hy => ?_
    have hq : (y, t) ∈ Ω := hKΩ (hBK ⟨hy, ht⟩)
    have hd : DifferentiableAt ℝ g (y, t) :=
      (hg.differentiableOn one_ne_zero _ hq).differentiableAt (hΩ.mem_nhds hq)
    simp only [PDE.classicalGradient_apply]
    rw [show PDE.parSlice g t = fun y => g (y, t) from rfl, fderiv_slice_apply_cp hd]
    rfl
  sliceL2loc t ht K' hK' hK'B := memLp_two_of_continuousOn_isCompact_cp hK'
    ((hg.continuousOn.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      fun y hy => hKΩ (hBK ⟨hK'B hy, ht⟩)) : ContinuousOn (PDE.parSlice g t) K')
    hK'.measurableSet le_rfl
  weakCont := by
    intro ψ hψ
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKΩ)
    have : IsFiniteMeasure (volume.restrict (ball x R)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (ball_subset_metricBall_cp x R)).trans_lt measure_ball_lt_top⟩
    have hψ2 : MemLp ψ 2 (volume.restrict (ball x R)) := hψ.1
    have hψi : Integrable ψ (volume.restrict (ball x R)) := hψ2.integrable one_le_two
    have hslc : ∀ t ∈ I, ContinuousOn (fun y => g (y, t)) (ball x R) := fun t ht =>
      hg.continuousOn.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        fun y hy => hKΩ (hBK ⟨hy, ht⟩)
    refine continuousOn_of_dominated (F := fun t y => g (y, t) * ψ y)
      (bound := fun y => M * |ψ y|) ?_ ?_ (hψi.abs.const_mul M) ?_
    · intro t ht
      exact ((hslc t ht).aestronglyMeasurable (isOpen_ball_cp x R).measurableSet).mul
        hψ2.aestronglyMeasurable
    · intro t ht
      refine ae_restrict_of_forall_mem (isOpen_ball_cp x R).measurableSet fun y hy => ?_
      rw [norm_mul, Real.norm_eq_abs (ψ y)]
      exact mul_le_mul_of_nonneg_right (hM (y, t) (hBK ⟨hy, ht⟩)) (abs_nonneg _)
    · refine ae_restrict_of_forall_mem (isOpen_ball_cp x R).measurableSet fun y hy => ?_
      exact (hg.continuousOn.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
        fun t ht => hKΩ (hBK ⟨hy, ht⟩)).mul continuousOn_const

/-! ## The weak identity from the classical equation -/

private theorem isAddHaarMeasure_volume_cp :
    (volume : Measure (Vec d × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- Integration by parts against a `C¹` test supported in `Ω`, for `f` that is `C¹` on `Ω`. -/
private theorem integral_mul_fderiv_test {Ω : Set (Vec d × ℝ)} (hΩ : IsOpen Ω)
    {f φ : Vec d × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f Ω) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) (v : Vec d × ℝ) :
    Integrable (fun z => f z * fderiv ℝ φ z v) ∧
      Integrable (fun z => fderiv ℝ f z v * φ z) ∧
      ∫ z, f z * fderiv ℝ φ z v = -∫ z, fderiv ℝ f z v * φ z := by
  have := isAddHaarMeasure_volume_cp (d := d)
  have hf' : ContinuousOn (fun z => fderiv ℝ f z v) Ω :=
    (hf.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hφ' : Continuous fun z => fderiv ℝ φ z v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsupp' : tsupport (fun z => fderiv ℝ φ z v) ⊆ Ω :=
    (tsupport_fderiv_apply_subset ℝ v).trans hφΩ
  have h1 : Integrable (fun z => fderiv ℝ f z v * φ z) :=
    (continuous_mul_of_tsupport_subset hΩ hf' hφ.continuous hφΩ).integrable_of_hasCompactSupport
      hφc.mul_left
  have h2 : Integrable (fun z => f z * fderiv ℝ φ z v) :=
    (continuous_mul_of_tsupport_subset hΩ hf.continuousOn hφ'
      hsupp').integrable_of_hasCompactSupport (hφc.fderiv_apply (𝕜 := ℝ) v).mul_left
  have h3 : Integrable (fun z => f z * φ z) :=
    (continuous_mul_of_tsupport_subset hΩ hf.continuousOn hφ.continuous
      hφΩ).integrable_of_hasCompactSupport hφc.mul_left
  refine ⟨h2, h1, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun z hz => (hf.differentiableOn one_ne_zero _ (hφΩ hz)).differentiableAt
      (hΩ.mem_nhds (hφΩ hz)))
    (fun z _ => (hφ.differentiable one_ne_zero) z)⟩

/-- **Classical solutions satisfy the weak identity.** If `W` is `C²` on an open `Ω` and
`∂ₜW = ∑ᵢ ∂ᵢ (A∇W)ᵢ` on `Ω`, then `∫ (-W ∂ₜφ + A∇W · ∇φ) = 0` for every `C¹` test `φ` with compact
support in `Ω`. -/
theorem integral_weakIntegrand_eq_zero_of_classical {A : Mat d} {Ω : Set (Vec d × ℝ)}
    (hΩ : IsOpen Ω) {W : Vec d × ℝ → ℝ} (hW : ContDiffOn ℝ 2 W Ω)
    (heq : ∀ z ∈ Ω, PDE.parTimeDeriv W z =
      ∑ i, PDE.parSpaceGrad (fun w => PDE.matVecMul A (PDE.parSpaceGrad W w) i) z i)
    {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z, (-(W z * PDE.parTimeDeriv φ z) +
      PDE.vecDot (PDE.matVecMul A (PDE.parSpaceGrad W z)) (PDE.parSpaceGrad φ z)) = 0 := by
  set Q : Fin d → Vec d × ℝ → ℝ := fun i w => PDE.matVecMul A (PDE.parSpaceGrad W w) i with hQ
  have hW1 : ContDiffOn ℝ 1 W Ω := hW.of_le (by norm_num)
  have hDW : ContDiffOn ℝ 1 (fun w => fderiv ℝ W w) Ω :=
    hW.fderiv_of_isOpen hΩ (by norm_num)
  have hQc : ∀ i, ContDiffOn ℝ 1 (Q i) Ω := fun i => by
    simp only [hQ, PDE.matVecMul, PDE.parSpaceGrad]
    exact ContDiffOn.sum fun j _ => contDiffOn_const.mul (hDW.clm_apply contDiffOn_const)
  obtain ⟨Ht, Ht', hibpt⟩ := integral_mul_fderiv_test hΩ hW1 hφ hφc hφΩ ((0 : Vec d), (1 : ℝ))
  have hibp := fun i : Fin d =>
    integral_mul_fderiv_test hΩ (hQc i) hφ hφc hφΩ (PDE.basisVec i, (0 : ℝ))
  have hpt : (fun z => -(W z * PDE.parTimeDeriv φ z) +
      PDE.vecDot (PDE.matVecMul A (PDE.parSpaceGrad W z)) (PDE.parSpaceGrad φ z)) =
      fun z => -(W z * fderiv ℝ φ z ((0 : Vec d), (1 : ℝ))) +
        ∑ i, Q i z * fderiv ℝ φ z (PDE.basisVec i, (0 : ℝ)) := rfl
  have hzero : (fun z => fderiv ℝ W z ((0 : Vec d), (1 : ℝ)) * φ z -
      ∑ i, fderiv ℝ (Q i) z (PDE.basisVec i, (0 : ℝ)) * φ z) = fun _ => 0 := by
    funext z
    rw [← Finset.sum_mul, ← sub_mul]
    by_cases hz : z ∈ Ω
    · have h := heq z hz
      simp only [PDE.parTimeDeriv, PDE.parSpaceGrad] at h
      rw [h, sub_self, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hφΩ h), mul_zero]
  rw [hpt, integral_add Ht.fun_neg (integrable_finsetSum _ fun i _ => (hibp i).1), integral_neg,
    integral_finsetSum _ fun i _ => (hibp i).1, hibpt]
  have hibp' : ∀ i : Fin d, ∫ z, Q i z * fderiv ℝ φ z (PDE.basisVec i, (0 : ℝ)) =
      -∫ z, fderiv ℝ (Q i) z (PDE.basisVec i, (0 : ℝ)) * φ z := fun i => (hibp i).2.2
  simp only [hibp']
  have hI := congrArg (fun f : Vec d × ℝ → ℝ => ∫ z, f z) hzero
  simp only [integral_zero] at hI
  rw [integral_sub Ht' (integrable_finsetSum _ fun i _ => (hibp i).2.1),
    integral_finsetSum _ fun i _ => (hibp i).2.1] at hI
  rw [Finset.sum_neg_distrib, neg_neg, ← sub_eq_add_neg, hI]

/-! ## Weak solutions in `(0, ∞) × ℝ^d` -/

/-- **Classical solutions in `(0, ∞) × ℝ^d` are `IsHalfSpaceParabolicSolution`.** If the
coefficient field is the constant `A`, and `W` is `C²` on `ℝ^d × (0, ∞)` with
`∂ₜW = ∑ᵢ ∂ᵢ (A∇W)ᵢ` there, then `W` with its classical spatial gradient is a weak solution on
every cylinder `B_R × [t₀, t₁]`, `0 < t₀ < t₁`. -/
theorem isHalfSpaceParabolicSolution_of_classical {Λ : ℝ} (a : CoefficientField d Λ)
    {A : Mat d} (ha : ∀ x, a x = A) {W : Vec d × ℝ → ℝ}
    (hW : ContDiffOn ℝ 2 W (univ ×ˢ Ioi 0))
    (heq : ∀ z ∈ (univ : Set (Vec d)) ×ˢ Ioi (0 : ℝ), PDE.parTimeDeriv W z =
      ∑ i, PDE.parSpaceGrad (fun w => PDE.matVecMul A (PDE.parSpaceGrad W w) i) z i) :
    IsHalfSpaceParabolicSolution a W (PDE.parSpaceGrad W) := by
  intro R hR t₀ t₁ ht₀ _
  have hΩ : IsOpen ((univ : Set (Vec d)) ×ˢ Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hK : IsCompact ({y : Vec d | euclideanNorm (y - 0) ≤ R} ×ˢ Icc t₀ t₁) :=
    (isCompact_closedEuclideanBall_cp 0 R).prod isCompact_Icc
  have hBK : ball (0 : Vec d) R ×ˢ Icc t₀ t₁ ⊆
      {y : Vec d | euclideanNorm (y - 0) ≤ R} ×ˢ Icc t₀ t₁ :=
    prod_mono (fun y (hy : euclideanNorm (y - 0) < R) => le_of_lt hy) subset_rfl
  have hKΩ : {y : Vec d | euclideanNorm (y - 0) ≤ R} ×ˢ Icc t₀ t₁ ⊆ univ ×ˢ Ioi 0 :=
    prod_mono (subset_univ _) fun t ht => lt_of_lt_of_le ht₀ ht.1
  have hW1 : ContDiffOn ℝ 1 W (univ ×ˢ Ioi 0) := hW.of_le (by norm_num)
  set u := parH1OfContDiffOnSet hΩ hW1 measurableSet_Icc hK hBK hKΩ with hu
  refine ⟨u, fun z _ => ⟨rfl, rfl⟩, ?_⟩
  intro φ
  have hφB : tsupport φ.toFun ⊆ ball (0 : Vec d) R ×ˢ Icc t₀ t₁ := fun z hz => by
    have h := φ.tsupport_subset hz
    rw [interior_Icc] at h
    exact ⟨h.1, Ioo_subset_Icc_self h.2⟩
  have hS : MeasurableSet (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) :=
    (isOpen_ball_cp 0 R).measurableSet.prod measurableSet_Icc
  have hcont : ContinuousOn (fun z => -(W z * PDE.parTimeDeriv φ.toFun z) +
      PDE.vecDot (PDE.matVecMul A (PDE.parSpaceGrad W z)) (PDE.parSpaceGrad φ.toFun z))
      ({y : Vec d | euclideanNorm (y - 0) ≤ R} ×ˢ Icc t₀ t₁) :=
    (continuous_weakIntegrandForm A φ.contDiff).comp_continuousOn
      (continuousOn_id.prodMk ((hW1.continuousOn.mono hKΩ).prodMk (continuousOn_pi.2 fun k =>
        ((hW1.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).mono hKΩ)))
  have hint := (hcont.integrableOn_compact (μ := volume) hK).mono_set hBK
  have hzero : ∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, (-(W z * PDE.parTimeDeriv φ.toFun z) +
      PDE.vecDot (PDE.matVecMul A (PDE.parSpaceGrad W z)) (PDE.parSpaceGrad φ.toFun z)) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      have h0 : fderiv ℝ φ.toFun z = 0 := by
        by_contra h
        exact hz (hφB (support_fderiv_subset ℝ (Function.mem_support.2 h)))
      simp [PDE.parTimeDeriv, PDE.parSpaceGrad, h0, PDE.vecDot]]
    exact integral_weakIntegrand_eq_zero_of_classical hΩ hW heq φ.contDiff φ.hasCompactSupport
      fun z hz => hKΩ (hBK (hφB hz))
  have hpt : ∀ z, -(W z * PDE.parTimeDeriv φ.toFun z) +
      PDE.vecDot (PDE.matVecMul A (PDE.parSpaceGrad W z)) (PDE.parSpaceGrad φ.toFun z) =
      -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) (PDE.parSpaceGrad φ.toFun z) :=
    fun z => by
      simp only [add_zero, ha]
      rfl
  refine ⟨hint.congr_fun (fun z _ => hpt z) hS, ?_⟩
  rw [← hzero]
  exact setIntegral_congr_fun hS fun z _ => (hpt z).symm

end QSH
