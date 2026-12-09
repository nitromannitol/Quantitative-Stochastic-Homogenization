import QuantitativeStochasticHomogenization.Ch08.Sec02.CaloricInteriorBounds
import QuantitativeStochasticHomogenization.Ch04.Sec03.AveragesFromEnergy

/-!
# Section 8.2, (8.16): the gradient bounds for constant-coefficient caloric functions

Armstrong–Kuusi–Mourrat, Section 8.2, the estimate (8.16) used in the proofs of Lemmas 8.4
and 8.6: a weak solution `u` of `∂ₜu - ∇·(aBar ∇u) = 0` in `U × (t₀, t₁)`, with a constant
symmetric matrix `1 ≤ aBar ≤ Λ`, has a representative `W` which is `C¹` on `U × (t₀, t₁)` together
with `∇W` and `∇²W`, and whose derivatives satisfy, on every `Q_r(x, t) ⊆ U × (t₀, t₁)`,
`|∇^k ∂ₜ^l W(x, t)| ≤ C r^{-(k + 2l) + 1} ‖∇u‖_{L̲²(Q_r(x, t))}` for
`(k, l) ∈ {(1, 0), (2, 0), (3, 0), (1, 1)}`.

The route is the one of the book (AKM 19135-19148): the interior estimate for caloric functions
([53, Thm 9 §2.3]; here `exists_caloric_cylinder_representative`) is applied to `∂_j u`, which is
again a solution of the same equation, and its right side `∫ |∂_j u|` over the cylinder is bounded
by Jensen's inequality by `‖∇u‖_{L̲²(Q_r)}`.

Main results:

* `exists_caloric_representative_on_open`: the representative `W` on `U × (t₀, t₁)`, glued from
  the representatives on small cylinders, with `∂_j W` a weak solution there.
* `exists_caloric_top_bounds`: the bounds at the top center of `Q_r(x, t)` for a `C¹` weak
  solution, by its `L¹(Q_r)` norm.
* `exists_caloric_interior_gradient_bounds`: the pointwise estimate before (8.16) (AKM 19138-19140).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Lebesgue measure on space-time is an additive Haar measure. -/
private theorem isAddHaarMeasure_volume_vecTime :
    (volume : Measure (Vec d × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

attribute [local instance] isAddHaarMeasure_volume_vecTime

/-! ### Preliminaries -/

/-- A flux solution with flux `aBar ∇u` is a weak solution with the constant coefficient `aBar`. -/
theorem isParabolicWeakSolution_of_fluxSolution {A : Mat d} {U : Set (Vec d)} {I : Set ℝ}
    {u : PDE.ParH1Function U I}
    (hu : IsParabolicFluxSolution U I u (fun z => A.mulVec (u.grad z))) :
    PDE.IsParabolicWeakSolution (fun _ => A) U I u := by
  intro φ
  obtain ⟨hint, hzero⟩ := hu φ
  exact ⟨hint, hzero⟩

private theorem mem_ball_self' {x : Vec d} {r : ℝ} (hr : 0 < r) : x ∈ ball x r := by
  show euclideanNorm (x - x) < r
  simpa [euclideanNorm, euclideanSq, dot] using hr

private theorem ball_subset_ball_cig {x : Vec d} {a b : ℝ} (h : a ≤ b) : ball x a ⊆ ball x b :=
  fun y (hy : euclideanNorm (y - x) < a) => show euclideanNorm (y - x) < b from hy.trans_le h

private theorem ball_subset_metricBall (x : Vec d) (r : ℝ) : ball x r ⊆ Metric.ball x r :=
  fun y (hy : euclideanNorm (y - x) < r) => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_euclideanNorm _).trans_lt hy

private theorem exists_ball_subset_of_isOpen {U : Set (Vec d)} (hU : IsOpen U) {x : Vec d}
    (hx : x ∈ U) : ∃ η > 0, ball x η ⊆ U := by
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  exact ⟨η, hη, (ball_subset_metricBall x η).trans hsub⟩

private theorem isCompact_euclideanClosedBall (x : Vec d) (R : ℝ) :
    IsCompact {y : Vec d | euclideanNorm (y - x) ≤ R} := by
  refine (isCompact_closedBall x R).of_isClosed_subset ?_ fun y hy => ?_
  · exact isClosed_le (euclideanNorm_continuous.comp (continuous_id.sub continuous_const))
      continuous_const
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_euclideanNorm _).trans hy

/-- A function continuous on a compact set is in `L²` of every measurable part of it. -/
private theorem memLp_two_of_continuousOn_isCompact {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} {K S : Set X} (hK : IsCompact K) (hf : ContinuousOn f K) (hS : MeasurableSet S)
    (hSK : S ⊆ K) : MemLp f 2 (μ.restrict S) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  have : IsFiniteMeasure (μ.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hSK).trans_lt hK.measure_lt_top⟩
  exact MemLp.of_bound ((hf.mono hSK).aestronglyMeasurable hS) M
    (ae_restrict_of_forall_mem hS fun z hz => hM z (hSK hz))

/-- The derivative of a slice `y ↦ g (y, t)` is the spatial part of the derivative of `g`. -/
private theorem fderiv_slice_apply {g : Vec d × ℝ → ℝ} {y : Vec d} {t : ℝ}
    (hd : DifferentiableAt ℝ g (y, t)) (v : Vec d) :
    fderiv ℝ (fun y => g (y, t)) y v = fderiv ℝ g (y, t) (v, 0) := by
  have hfd := (hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y t)).fderiv
  rw [show (fun y => g (y, t)) = g ∘ fun y => (y, t) from rfl, hfd]
  rfl

/-- Two functions equal on `S` and continuous at a point of the closure of `S` agree there. -/
private theorem eq_of_eqOn_of_mem_closure {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    {S : Set X} {p : X} (hS : EqOn f g S) (hp : p ∈ closure S) (hf : ContinuousAt f p)
    (hg : ContinuousAt g p) : f p = g p := by
  have := mem_closure_iff_nhdsWithin_neBot.1 hp
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventuallyEq_nhdsWithin_of_eqOn hS).symm)

/-- Two functions equal on an open set have equal derivatives there. -/
private theorem eqOn_fderiv_apply {f g : Vec d × ℝ → ℝ} {S : Set (Vec d × ℝ)} (hS : IsOpen S)
    (h : EqOn f g S) (v : Vec d × ℝ) :
    EqOn (fun q => fderiv ℝ f q v) (fun q => fderiv ℝ g q v) S := fun q hq => by
  show fderiv ℝ f q v = fderiv ℝ g q v
  rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (Filter.eventuallyEq_of_mem (hS.mem_nhds hq) h)]

/-- The integrand `-a ∂ₜφ + A v · ∇φ` of the weak formulation is continuous in `(z, a, v)`. -/
theorem continuous_weakIntegrandForm (A : Mat d) {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous fun p : (Vec d × ℝ) × (ℝ × Vec d) =>
      -(p.2.1 * PDE.parTimeDeriv φ p.1) +
        PDE.vecDot (PDE.matVecMul A p.2.2) (PDE.parSpaceGrad φ p.1) := by
  have h1 : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have h2 : ∀ v : Vec d × ℝ, Continuous fun q => fderiv ℝ φ q v :=
    fun v => h1.clm_apply continuous_const
  simp only [PDE.parTimeDeriv, PDE.parSpaceGrad, PDE.vecDot, PDE.matVecMul]
  exact ((continuous_snd.fst.mul ((h2 _).comp continuous_fst)).neg).add
    (continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp continuous_snd.snd)).mul
        ((h2 _).comp continuous_fst))

/-- The integrand of the weak formulation vanishes off the support of the test function. -/
private theorem weakIntegrandForm_eq_zero {A : Mat d} {φ : Vec d × ℝ → ℝ} {z : Vec d × ℝ}
    (hz : z ∉ tsupport φ) (a : ℝ) (v : Vec d) :
    -(a * PDE.parTimeDeriv φ z) + PDE.vecDot (PDE.matVecMul A v) (PDE.parSpaceGrad φ z) = 0 := by
  have h0 : fderiv ℝ φ z = 0 := by
    by_contra h
    exact hz (support_fderiv_subset ℝ (Function.mem_support.2 h))
  simp [PDE.parTimeDeriv, PDE.parSpaceGrad, h0, PDE.vecDot]

/-! ### Gluing the representatives -/

/-- Representatives on open sets covering `Ω`, each `C¹` with `C¹` spatial derivatives and equal
to `f` almost everywhere, glue to one such representative on `Ω`. -/
theorem exists_glued_representative {Ω : Set (Vec d × ℝ)} {f : Vec d × ℝ → ℝ}
    (hloc : ∀ z ∈ Ω, ∃ P : Set (Vec d × ℝ), ∃ V : Vec d × ℝ → ℝ, IsOpen P ∧ z ∈ P ∧ P ⊆ Ω ∧
      ContDiffOn ℝ 1 V P ∧
      (∀ i : Fin d, ContDiffOn ℝ 1 (fun q => fderiv ℝ V q (PDE.basisVec i, 0)) P) ∧
      ∀ᵐ q ∂(volume.restrict P), V q = f q) :
    ∃ W : Vec d × ℝ → ℝ, (∀ᵐ q ∂(volume.restrict Ω), W q = f q) ∧ ContDiffOn ℝ 1 W Ω ∧
      ∀ i : Fin d, ContDiffOn ℝ 1 (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) Ω := by
  choose! P V hPo hzP hPΩ hV hDV hVf using hloc
  have key : ∀ z ∈ Ω, ∀ z' ∈ Ω, EqOn (V z) (V z') (P z ∩ P z') := by
    intro z hz z' hz'
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Vec d × ℝ))) ?_ ((hPo z hz).inter (hPo z' hz'))
      ((hV z hz).continuousOn.mono inter_subset_left)
      ((hV z' hz').continuousOn.mono inter_subset_right)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (hVf z hz),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hVf z' hz')] with q h1 h2
    rw [h1, h2]
  have hWV : ∀ z ∈ Ω, EqOn (fun q => V q q) (V z) (P z) := fun z hz q hq =>
    key q (hPΩ z hz hq) z hz ⟨hzP q (hPΩ z hz hq), hq⟩
  have hev : ∀ z ∈ Ω, (fun q => V q q) =ᶠ[𝓝 z] V z := fun z hz =>
    Filter.eventuallyEq_of_mem ((hPo z hz).mem_nhds (hzP z hz)) (hWV z hz)
  refine ⟨fun q => V q q, ?_, fun z hz => ?_, fun i z hz => ?_⟩
  · obtain ⟨T, hTc, hTU⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun z : Ω => P z) fun z => hPo z z.2
    have hcov : (⋃ z ∈ T, P (z : Vec d × ℝ)) = Ω := by
      refine hTU.trans ?_
      ext q
      simp only [mem_iUnion]
      exact ⟨fun ⟨z, hq⟩ => hPΩ z z.2 hq, fun hq => ⟨⟨q, hq⟩, hzP q hq⟩⟩
    rw [← hcov, ae_restrict_biUnion_iff _ hTc]
    intro z _
    filter_upwards [hVf z z.2, ae_restrict_mem (hPo z z.2).measurableSet] with q hq hqP
    rw [← hq]
    exact hWV z z.2 hqP
  · exact (((hV z hz).contDiffAt ((hPo z hz).mem_nhds (hzP z hz))).congr_of_eventuallyEq
      (hev z hz)).contDiffWithinAt
  · have h1 := ((hev z hz).fderiv (𝕜 := ℝ)).fun_comp fun L => L (PDE.basisVec i, (0 : ℝ))
    exact (((hDV z hz i).contDiffAt ((hPo z hz).mem_nhds (hzP z hz))).congr_of_eventuallyEq
      h1).contDiffWithinAt

/-! ### The representative near a point -/

/-- Near a point `(x, t)` with `B_ε(x) × (t - ε, t + ε) ⊆ U × I`, a weak solution has a
representative on an open neighbourhood, `C¹` with `C¹` spatial derivatives: the interior estimate
`exists_caloric_cylinder_representative` on a cylinder whose top lies above `t`. -/
theorem exists_local_caloric_representative {Λ : ℝ} (hΛ : 1 ≤ Λ) {A : Mat d}
    (hAs : A.transpose = A) (hb : HomogenizedMatrixBounds A Λ) {U : Set (Vec d)} {I : Set ℝ}
    (hU : MeasurableSet U) (hI : MeasurableSet I) (w : PDE.ParH1Function U I)
    (hw : PDE.IsParabolicWeakSolution (fun _ => A) U I w) {x : Vec d} {t ε : ℝ} (hε : 0 < ε)
    (hxU : ball x ε ⊆ U) (htI : Ioo (t - ε) (t + ε) ⊆ I) :
    ∃ P : Set (Vec d × ℝ), ∃ V : Vec d × ℝ → ℝ, IsOpen P ∧ (x, t) ∈ P ∧
      P ⊆ ball x ε ×ˢ Ioo (t - ε) (t + ε) ∧ ContDiffOn ℝ 1 V P ∧
      (∀ i : Fin d, ContDiffOn ℝ 1 (fun q => fderiv ℝ V q (PDE.basisVec i, 0)) P) ∧
      ∀ᵐ q ∂(volume.restrict P), V q = w.toFun q := by
  obtain ⟨C, -, hrep⟩ := exists_caloric_cylinder_representative d hΛ
  have hs1 : 1 ≤ Real.sqrt Λ := by simpa using Real.sqrt_le_sqrt hΛ
  have hsne : Real.sqrt Λ ≠ 0 := by positivity
  set ρ : ℝ := min (ε / Real.sqrt Λ) (Real.sqrt ε / 2) with hρ
  have hρpos : 0 < ρ := lt_min (div_pos hε (by linarith)) (by positivity)
  have hρ1 : Real.sqrt Λ * ρ ≤ ε := by
    calc Real.sqrt Λ * ρ ≤ Real.sqrt Λ * (ε / Real.sqrt Λ) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
      _ = ε := by field_simp
  have hρ2 : ρ ^ 2 ≤ ε / 4 := by
    calc ρ ^ 2 ≤ (Real.sqrt ε / 2) ^ 2 := pow_le_pow_left₀ hρpos.le (min_le_right _ _) 2
      _ = ε / 4 := by rw [div_pow, Real.sq_sqrt hε.le]; ring
  have hρε : ρ ≤ ε := (le_mul_of_one_le_left hρpos.le hs1).trans hρ1
  have hρsq : 0 < ρ ^ 2 := pow_pos hρpos 2
  have hq : (ρ / 2) ^ 2 = ρ ^ 2 / 4 := by ring
  set s : ℝ := t + ρ ^ 2 / 8 with hs
  obtain ⟨V, hVw, hV1, hV2, -⟩ := hrep A hAs hb U I hU hI w hw x s ρ hρpos
    ((ball_subset_ball_cig hρ1).trans hxU)
    (fun τ hτ => htI ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hPO : ball x (ρ / 2) ×ˢ Ioo (s - (ρ / 2) ^ 2) s ⊆
      ball x (9 / 16 * ρ) ×ˢ Ioo (s - 5 / 16 * ρ ^ 2) (s + ρ ^ 2 / 16) :=
    prod_mono (ball_subset_ball_cig (by linarith))
      fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨ball x (ρ / 2) ×ˢ Ioo (s - (ρ / 2) ^ 2) s, V, (isOpen_ball x _).prod isOpen_Ioo,
    ⟨mem_ball_self' (by positivity), by linarith, by linarith⟩,
    prod_mono (ball_subset_ball_cig (by linarith))
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩),
    hV1.mono hPO, fun i => (hV2 i).mono hPO, ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Ioc_self) hVw

/-! ### The spatial derivatives are again solutions -/

/-- **`∂_j W` solves the same equation.** If `W` is `C¹` on an open `Ω` with `C¹` spatial
derivatives, and satisfies the weak equation of `∂ₜ - ∇·A∇` against `C¹` tests supported in `Ω`,
then so does `∂_j W`: the equation for the test `φ(· - h e_j)` is differentiated in `h` at `0`. -/
theorem integral_spatialDeriv_weakIntegrand_eq_zero {A : Mat d} {Ω : Set (Vec d × ℝ)}
    (hΩ : IsOpen Ω) {W : Vec d × ℝ → ℝ} (hW : ContDiffOn ℝ 1 W Ω)
    (hDW : ∀ i : Fin d, ContDiffOn ℝ 1 (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) Ω)
    (hweak : ∀ φ : Vec d × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z, (-(W z * PDE.parTimeDeriv φ z) +
        PDE.vecDot (PDE.matVecMul A (PDE.parSpaceGrad W z)) (PDE.parSpaceGrad φ z)) = 0)
    (j : Fin d) {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    ∫ z, (-(fderiv ℝ W z (PDE.basisVec j, 0) * PDE.parTimeDeriv φ z) +
      PDE.vecDot (PDE.matVecMul A
        (PDE.parSpaceGrad (fun q => fderiv ℝ W q (PDE.basisVec j, 0)) z))
        (PDE.parSpaceGrad φ z)) = 0 := by
  have hKc : IsCompact (tsupport φ) := hφc
  have hKm : MeasurableSet (tsupport φ) := (isClosed_tsupport φ).measurableSet
  have : IsFiniteMeasure (volume.restrict (tsupport φ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hKc.measure_lt_top⟩
  set e : Vec d × ℝ := (PDE.basisVec j, 0) with he
  set Ψ : (Vec d × ℝ) × (ℝ × Vec d) → ℝ := fun p =>
    -(p.2.1 * PDE.parTimeDeriv φ p.1) +
      PDE.vecDot (PDE.matVecMul A p.2.2) (PDE.parSpaceGrad φ p.1) with hΨ
  have hΨc : Continuous Ψ := continuous_weakIntegrandForm A hφ
  have hΨ0 : ∀ y, y ∉ tsupport φ → ∀ p : ℝ × Vec d, Ψ (y, p) = 0 := fun y hy p =>
    weakIntegrandForm_eq_zero hy p.1 p.2
  set G₀ : Vec d × ℝ → ℝ × Vec d := fun q => (W q, PDE.parSpaceGrad W q) with hG₀
  set G₁ : Vec d × ℝ → ℝ × Vec d := fun q =>
    (fderiv ℝ W q e, fun k => fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) q e) with hG₁
  have hdW : ContinuousOn (fun q => fderiv ℝ W q) Ω := hW.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hG₀c : ContinuousOn G₀ Ω :=
    hW.continuousOn.prodMk (continuousOn_pi.2 fun k => hdW.clm_apply continuousOn_const)
  have hG₁c : ContinuousOn G₁ Ω :=
    (hdW.clm_apply continuousOn_const).prodMk (continuousOn_pi.2 fun k =>
      ((hDW k).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const)
  obtain ⟨δ, hδ, hδΩ⟩ := IsCompact.exists_cthickening_subset_open hKc hΩ hφΩ
  set η : ℝ := δ / (‖e‖ + 1) with hη
  have hηpos : 0 < η := div_pos hδ (by positivity)
  have hshift : ∀ h : ℝ, |h| ≤ η → ∀ y ∈ tsupport φ, h • e + y ∈ Ω := by
    intro h hh y hy
    apply hδΩ
    refine Metric.mem_cthickening_of_dist_le _ y δ _ hy ?_
    rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
    calc |h| * ‖e‖ ≤ η * (‖e‖ + 1) :=
          mul_le_mul hh (by linarith) (norm_nonneg _) hηpos.le
      _ = δ := by rw [hη]; field_simp
  set F : ℝ → Vec d × ℝ → ℝ := fun h y => Ψ (y, G₀ (h • e + y)) with hF
  set F' : ℝ → Vec d × ℝ → ℝ := fun h y => Ψ (y, G₁ (h • e + y)) with hF'
  -- the shifted equations
  have hzero : ∀ h : ℝ, |h| ≤ η → ∫ y in tsupport φ, F h y = 0 := by
    intro h hh
    have hφh : ContDiff ℝ 1 (fun z => φ (z + -(h • e))) :=
      hφ.comp (contDiff_id.add contDiff_const)
    have hts : tsupport (fun z => φ (z + -(h • e))) ⊆ (fun z => z + -(h • e)) ⁻¹' tsupport φ :=
      closure_minimal (fun z hz => subset_tsupport φ hz)
        ((isClosed_tsupport φ).preimage (continuous_id.add continuous_const))
    have hcanc : ∀ z : Vec d × ℝ, h • e + (z + -(h • e)) = z := fun z => by abel
    have htsΩ : tsupport (fun z => φ (z + -(h • e))) ⊆ Ω := fun z hz => by
      have h1 := hshift h hh _ (hts hz)
      rwa [hcanc] at h1
    have hφhc : HasCompactSupport (fun z => φ (z + -(h • e))) := by
      refine HasCompactSupport.intro (hKc.image (continuous_sub_right (-(h • e)))) fun z hz => ?_
      by_contra hne
      exact hz ⟨z + -(h • e), subset_tsupport φ hne, add_sub_cancel_right z _⟩
    have hint := hweak _ hφh hφhc htsΩ
    have hvan : ∀ y, y ∉ tsupport φ → F h y = 0 := fun y hy => hΨ0 y hy _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
    refine Eq.trans ?_ hint
    conv_rhs => rw [← integral_add_left_eq_self _ (h • e)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hc2 : h • e + y + -(h • e) = y := by abel
    have hsg : PDE.parSpaceGrad (fun z => φ (z + -(h • e))) (h • e + y) =
        PDE.parSpaceGrad φ y := by
      funext k
      simp only [PDE.parSpaceGrad, fderiv_comp_add_right, hc2]
    simp only [hF, hΨ, hG₀, hsg, PDE.parTimeDeriv, fderiv_comp_add_right, hc2]
  -- the derivative in `h`
  have habs : ∀ h ∈ Metric.ball (0 : ℝ) η, |h| ≤ η := fun h hh => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    exact hh.le
  have hball : Metric.ball (0 : ℝ) η ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hηpos
  have hFc : ∀ h : ℝ, |h| ≤ η → ContinuousOn (F h) (tsupport φ) := fun h hh =>
    hΨc.comp_continuousOn (continuousOn_id.prodMk (hG₀c.comp
      (Continuous.continuousOn (by fun_prop : Continuous fun y : Vec d × ℝ => h • e + y))
      fun y hy => hshift h hh y hy))
  have hmaps : ∀ p ∈ Metric.closedBall (0 : ℝ) η ×ˢ tsupport φ, p.1 • e + p.2 ∈ Ω :=
    fun p hp => hshift p.1 (by
      have h1 := hp.1
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
      exact h1) p.2 hp.2
  have hF'c : ContinuousOn (fun p : ℝ × (Vec d × ℝ) => F' p.1 p.2)
      (Metric.closedBall (0 : ℝ) η ×ˢ tsupport φ) :=
    hΨc.comp_continuousOn (continuousOn_snd.prodMk (hG₁c.comp
      (Continuous.continuousOn (by fun_prop : Continuous fun p : ℝ × (Vec d × ℝ) => p.1 • e + p.2))
      fun p hp => hmaps p hp))
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℝ) η).prod hKc).exists_bound_of_continuousOn hF'c
  have hdiff : ∀ y ∈ tsupport φ, ∀ h ∈ Metric.ball (0 : ℝ) η,
      HasDerivAt (fun h => F h y) (F' h y) h := by
    intro y hy h hh
    have hq : h • e + y ∈ Ω := hshift h (habs h hh) y hy
    have hpath : HasDerivAt (fun h : ℝ => h • e + y) e h := by
      simpa using ((hasDerivAt_id h).smul_const e).add_const y
    have hWd : DifferentiableAt ℝ W (h • e + y) :=
      (hW.differentiableOn one_ne_zero _ hq).differentiableAt (hΩ.mem_nhds hq)
    have hDWd : ∀ k : Fin d,
        DifferentiableAt ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) (h • e + y) :=
      fun k => ((hDW k).differentiableOn one_ne_zero _ hq).differentiableAt (hΩ.mem_nhds hq)
    have h1 : HasDerivAt (fun h : ℝ => W (h • e + y)) (fderiv ℝ W (h • e + y) e) h :=
      hWd.hasFDerivAt.comp_hasDerivAt h hpath
    have h2 : ∀ k : Fin d, HasDerivAt (fun h : ℝ => fderiv ℝ W (h • e + y) (PDE.basisVec k, 0))
        (fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) (h • e + y) e) h :=
      fun k => by
        have h3 := (hDWd k).hasFDerivAt.comp_hasDerivAt h hpath
        exact h3
    simp only [hF, hF', hΨ, hG₀, hG₁, PDE.vecDot, PDE.matVecMul, PDE.parSpaceGrad]
    exact (h1.mul_const _).neg.add (HasDerivAt.fun_sum fun i _ =>
      (HasDerivAt.fun_sum fun k _ => (h2 k).const_mul (A i k)).mul_const _)
  obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (tsupport φ)) (F := F) (F' := F') (x₀ := 0)
    (bound := fun _ => M) hball
    (Filter.eventually_of_mem hball fun h hh => (hFc h (habs h hh)).aestronglyMeasurable hKm)
    ((hFc 0 (by rw [abs_zero]; exact hηpos.le)).integrableOn_compact hKc)
    ((hF'c.comp (Continuous.continuousOn (by fun_prop : Continuous fun y : Vec d × ℝ =>
      ((0 : ℝ), y))) fun y hy => ⟨Metric.mem_closedBall_self hηpos.le, hy⟩).aestronglyMeasurable
      hKm)
    (ae_restrict_of_forall_mem hKm fun y hy h hh =>
      hM (h, y) ⟨Metric.ball_subset_closedBall hh, hy⟩)
    (integrable_const M)
    (ae_restrict_of_forall_mem hKm fun y hy h hh => hdiff y hy h hh)
  have hconst : (fun h => ∫ y in tsupport φ, F h y) =ᶠ[𝓝 0] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem hball fun h hh => hzero h (habs h hh)
  have hI0 : ∫ y in tsupport φ, F' 0 y = 0 :=
    hderiv.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hconst)
  -- back to the integrand of `∂_j W`
  have hWdiff : ∀ q ∈ Ω, DifferentiableAt ℝ W q := fun q hq =>
    (hW.differentiableOn one_ne_zero _ hq).differentiableAt (hΩ.mem_nhds hq)
  have hDWdiff : ∀ k : Fin d, ∀ q ∈ Ω,
      DifferentiableAt ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) q := fun k q hq =>
    ((hDW k).differentiableOn one_ne_zero _ hq).differentiableAt (hΩ.mem_nhds hq)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport φ) fun z hz =>
    weakIntegrandForm_eq_zero hz _ _, ← hI0]
  refine setIntegral_congr_fun hKm fun y hy => ?_
  have hsym : PDE.parSpaceGrad (fun q => fderiv ℝ W q e) y =
      fun k => fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) y e :=
    funext fun k => fderiv_spatialDeriv_comm hΩ hWdiff hDWdiff (hφΩ hy) j k
  simp only [hF', hΨ, hG₁, zero_smul, zero_add, hsym]

/-! ### The spatial derivatives as parabolic energy functions -/

/-- A function `C¹` on an open `Ω` is a parabolic energy function on `B_R(x) × (a, b]` when this
cylinder lies in a compact subset of `Ω`. -/
def parH1OfContDiffOn {Ω : Set (Vec d × ℝ)} (hΩ : IsOpen Ω) {g : Vec d × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g Ω) {x : Vec d} {R a b : ℝ} {K : Set (Vec d × ℝ)} (hK : IsCompact K)
    (hBK : ball x R ×ˢ Ioc a b ⊆ K) (hKΩ : K ⊆ Ω) : PDE.ParH1Function (ball x R) (Ioc a b) where
  toFun := g
  grad := PDE.parSpaceGrad g
  memL2 := memLp_two_of_continuousOn_isCompact hK (hg.continuousOn.mono hKΩ)
    ((isOpen_ball x R).measurableSet.prod measurableSet_Ioc) hBK
  gradMemL2 i := memLp_two_of_continuousOn_isCompact hK
    (((hg.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).mono hKΩ)
    ((isOpen_ball x R).measurableSet.prod measurableSet_Ioc) hBK
  sliceWeakGradient := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_
    have hsl : ContDiffOn ℝ 1 (PDE.parSlice g t) (ball x R) :=
      hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun y hy => hKΩ (hBK ⟨hy, ht⟩)
    intro i φ hφ hφc hφs
    refine (PDE.HasWeakGradientOn.of_contDiffOn (isOpen_ball x R) hsl i φ hφ hφc hφs).trans ?_
    congr 1
    refine setIntegral_congr_fun (isOpen_ball x R).measurableSet fun y hy => ?_
    have hq : (y, t) ∈ Ω := hKΩ (hBK ⟨hy, ht⟩)
    have hd : DifferentiableAt ℝ g (y, t) :=
      (hg.differentiableOn one_ne_zero _ hq).differentiableAt (hΩ.mem_nhds hq)
    simp only [PDE.classicalGradient_apply]
    rw [show PDE.parSlice g t = fun y => g (y, t) from rfl, fderiv_slice_apply hd]
    rfl
  sliceL2loc t ht K' hK' hK'B := memLp_two_of_continuousOn_isCompact hK'
    ((hg.continuousOn.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
      fun y hy => hKΩ (hBK ⟨hK'B hy, ht⟩)) : ContinuousOn (PDE.parSlice g t) K')
    hK'.measurableSet le_rfl
  weakCont := by
    intro ψ hψ
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg.continuousOn.mono hKΩ)
    have : IsFiniteMeasure (volume.restrict (ball x R)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono (ball_subset_metricBall x R)).trans_lt measure_ball_lt_top⟩
    have hψ2 : MemLp ψ 2 (volume.restrict (ball x R)) := hψ.1
    have hψi : Integrable ψ (volume.restrict (ball x R)) := hψ2.integrable one_le_two
    have hslc : ∀ t ∈ Ioc a b, ContinuousOn (fun y => g (y, t)) (ball x R) := fun t ht =>
      hg.continuousOn.comp (Continuous.continuousOn (continuous_id.prodMk continuous_const))
        fun y hy => hKΩ (hBK ⟨hy, ht⟩)
    refine continuousOn_of_dominated (F := fun t y => g (y, t) * ψ y)
      (bound := fun y => M * |ψ y|) ?_ ?_ (hψi.abs.const_mul M) ?_
    · intro t ht
      exact ((hslc t ht).aestronglyMeasurable (isOpen_ball x R).measurableSet).mul
        hψ2.aestronglyMeasurable
    · intro t ht
      refine ae_restrict_of_forall_mem (isOpen_ball x R).measurableSet fun y hy => ?_
      rw [norm_mul, Real.norm_eq_abs (ψ y)]
      exact mul_le_mul_of_nonneg_right (hM (y, t) (hBK ⟨hy, ht⟩)) (abs_nonneg _)
    · refine ae_restrict_of_forall_mem (isOpen_ball x R).measurableSet fun y hy => ?_
      exact (hg.continuousOn.comp (Continuous.continuousOn (continuous_const.prodMk continuous_id))
        fun t ht => hKΩ (hBK ⟨hy, ht⟩)).mul continuousOn_const

/-- The energy function `parH1OfContDiffOn` of a `C¹` function satisfying the weak equation
against tests supported in `Ω` is a weak solution on the cylinder. -/
theorem isParabolicWeakSolution_parH1OfContDiffOn {A : Mat d} {Ω : Set (Vec d × ℝ)}
    (hΩ : IsOpen Ω) {g : Vec d × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g Ω) {x : Vec d} {R a b : ℝ}
    {K : Set (Vec d × ℝ)} (hK : IsCompact K) (hBK : ball x R ×ˢ Ioc a b ⊆ K) (hKΩ : K ⊆ Ω)
    (hweak : ∀ φ : Vec d × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z, (-(g z * PDE.parTimeDeriv φ z) +
        PDE.vecDot (PDE.matVecMul A (PDE.parSpaceGrad g z)) (PDE.parSpaceGrad φ z)) = 0) :
    PDE.IsParabolicWeakSolution (fun _ => A) (ball x R) (Ioc a b)
      (parH1OfContDiffOn hΩ hg hK hBK hKΩ) := by
  intro φ
  have hφB : tsupport φ.toFun ⊆ ball x R ×ˢ Ioc a b := fun z hz => by
    have h := φ.tsupport_subset hz
    rw [interior_Ioc] at h
    exact ⟨h.1, Ioo_subset_Ioc_self h.2⟩
  have hcont : ContinuousOn (fun z => -(g z * PDE.parTimeDeriv φ.toFun z) +
      PDE.vecDot (PDE.matVecMul A (PDE.parSpaceGrad g z)) (PDE.parSpaceGrad φ.toFun z)) K :=
    (continuous_weakIntegrandForm A φ.contDiff).comp_continuousOn
      (continuousOn_id.prodMk ((hg.continuousOn.mono hKΩ).prodMk (continuousOn_pi.2 fun k =>
        ((hg.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).mono hKΩ)))
  refine ⟨(hcont.integrableOn_compact hK).mono_set hBK, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := PDE.parWeakIntegrand (fun _ => A) (parH1OfContDiffOn hΩ hg hK hBK hKΩ) φ.toFun)
    fun z hz => by
      unfold PDE.parWeakIntegrand
      exact weakIntegrandForm_eq_zero (fun h => hz (hφB h)) _ _]
  exact hweak φ.toFun φ.contDiff φ.hasCompactSupport fun z hz => hKΩ (hBK (hφB hz))

/-! ### The representative on `U × (t₀, t₁)` -/

/-- **The caloric representative on `U × (t₀, t₁)`.** A weak solution of `∂ₜu - ∇·(A∇u) = 0`
in `U × (t₀, t₁)` (`U` open, `A` constant symmetric, `1 ≤ A ≤ Λ`) has a representative `W`, equal
to `u` with `∇W = ∇u` almost everywhere, which is `C¹` together with `∂_i W` and `∂_j ∂_i W`, and
each `∂_i W` satisfies the weak equation against `C¹` tests supported in `U × (t₀, t₁)`. -/
theorem exists_caloric_representative_on_open (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) {A : Mat d}
    (hAs : A.transpose = A) (hb : HomogenizedMatrixBounds A Λ) {U : Set (Vec d)} (hU : IsOpen U)
    {t₀ t₁ : ℝ} (u : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : PDE.IsParabolicWeakSolution (fun _ => A) U (Ioo t₀ t₁) u) :
    ∃ W : Vec d × ℝ → ℝ,
      (∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), W z = u.toFun z) ∧
      (∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), PDE.parSpaceGrad W z = u.grad z) ∧
      ContDiffOn ℝ 1 W (U ×ˢ Ioo t₀ t₁) ∧
      (∀ i : Fin d,
        ContDiffOn ℝ 1 (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) (U ×ˢ Ioo t₀ t₁)) ∧
      (∀ i j : Fin d, ContDiffOn ℝ 1 (fun q => fderiv ℝ (fun q => fderiv ℝ W q
        (PDE.basisVec i, 0)) q (PDE.basisVec j, 0)) (U ×ˢ Ioo t₀ t₁)) ∧
      ∀ i : Fin d, ∀ φ : Vec d × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
        tsupport φ ⊆ U ×ˢ Ioo t₀ t₁ →
        ∫ z, (-(fderiv ℝ W z (PDE.basisVec i, 0) * PDE.parTimeDeriv φ z) +
          PDE.vecDot (PDE.matVecMul A
            (PDE.parSpaceGrad (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) z))
            (PDE.parSpaceGrad φ z)) = 0 := by
  have hΩ : IsOpen (U ×ˢ Ioo t₀ t₁) := hU.prod isOpen_Ioo
  have hloc : ∀ z ∈ U ×ˢ Ioo t₀ t₁, ∃ P : Set (Vec d × ℝ), ∃ V : Vec d × ℝ → ℝ, IsOpen P ∧
      z ∈ P ∧ P ⊆ U ×ˢ Ioo t₀ t₁ ∧ ContDiffOn ℝ 1 V P ∧
      (∀ i : Fin d, ContDiffOn ℝ 1 (fun q => fderiv ℝ V q (PDE.basisVec i, 0)) P) ∧
      ∀ᵐ q ∂(volume.restrict P), V q = u.toFun q := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨η, hη, hηU⟩ := exists_ball_subset_of_isOpen hU hx
    have hε : 0 < min η (min (t - t₀) (t₁ - t)) :=
      lt_min hη (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
    have he1 : min η (min (t - t₀) (t₁ - t)) ≤ t - t₀ := (min_le_right _ _).trans (min_le_left _ _)
    have he2 : min η (min (t - t₀) (t₁ - t)) ≤ t₁ - t :=
      (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨P, V, hP, hzP, hPs, hV, hDV, hVw⟩ := exists_local_caloric_representative hΛ hAs hb
      hU.measurableSet measurableSet_Ioo u hu (x := x) (t := t) hε
      ((ball_subset_ball_cig (min_le_left _ _)).trans hηU)
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    refine ⟨P, V, hP, hzP, hPs.trans (prod_mono ((ball_subset_ball_cig (min_le_left _ _)).trans
      hηU) fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩), hV, hDV, hVw⟩
  obtain ⟨W, hWu, hW1, hW2⟩ := exists_glued_representative hloc
  have hgrad := ae_parSpaceGrad_eq_grad hU.measurableSet u hU subset_rfl measurableSet_Ioo
    subset_rfl hΩ subset_rfl hW1 hWu
  have hweakW : ∀ φ : Vec d × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ U ×ˢ Ioo t₀ t₁ →
      ∫ z, (-(W z * PDE.parTimeDeriv φ z) +
        PDE.vecDot (PDE.matVecMul A (PDE.parSpaceGrad W z)) (PDE.parSpaceGrad φ z)) = 0 :=
    fun φ hφ hφc hφΩ => integral_representative_weakIntegrand_eq_zero u hu
      (fun z hz => by rw [interior_Ioo]; exact hz) hWu hgrad hφ hφc hφΩ
  have hweakD := fun i φ hφ hφc hφΩ =>
    integral_spatialDeriv_weakIntegrand_eq_zero (A := A) hΩ hW1 hW2 hweakW i
      (φ := φ) hφ hφc hφΩ
  refine ⟨W, hWu, hgrad, hW1, hW2, ?_, hweakD⟩
  intro i j
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  obtain ⟨η, hη, hηU⟩ := exists_ball_subset_of_isOpen hU hx
  have hε : 0 < min (η / 2) (min ((t - t₀) / 2) ((t₁ - t) / 2)) :=
    lt_min (by linarith) (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  set ε := min (η / 2) (min ((t - t₀) / 2) ((t₁ - t) / 2)) with hεdef
  have he1 : ε ≤ η / 2 := min_le_left _ _
  have he2 : ε ≤ (t - t₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : ε ≤ (t₁ - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hK : IsCompact ({y : Vec d | euclideanNorm (y - x) ≤ ε} ×ˢ Icc (t - ε) (t + ε)) :=
    (isCompact_euclideanClosedBall x ε).prod isCompact_Icc
  have hBK : ball x ε ×ˢ Ioc (t - ε) (t + ε) ⊆
      {y : Vec d | euclideanNorm (y - x) ≤ ε} ×ˢ Icc (t - ε) (t + ε) :=
    prod_mono (fun y (hy : euclideanNorm (y - x) < ε) => hy.le) Ioc_subset_Icc_self
  have hKΩ : {y : Vec d | euclideanNorm (y - x) ≤ ε} ×ˢ Icc (t - ε) (t + ε) ⊆ U ×ˢ Ioo t₀ t₁ :=
    prod_mono (fun y (hy : euclideanNorm (y - x) ≤ ε) =>
      hηU (show euclideanNorm (y - x) < η by linarith))
      (fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  obtain ⟨P, V, hP, hzP, hPs, hV, hDV, hVw⟩ := exists_local_caloric_representative hΛ hAs hb
    (isOpen_ball x ε).measurableSet measurableSet_Ioc _
    (isParabolicWeakSolution_parH1OfContDiffOn hΩ (hW2 i) hK hBK hKΩ (hweakD i)) hε subset_rfl
    Ioo_subset_Ioc_self
  have hPΩ : P ⊆ U ×ˢ Ioo t₀ t₁ := fun q hq =>
    hKΩ (hBK ⟨(hPs hq).1, Ioo_subset_Ioc_self (hPs hq).2⟩)
  have heq : EqOn V (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) P :=
    Measure.eqOn_open_of_ae_eq hVw hP hV.continuousOn ((hW2 i).continuousOn.mono hPΩ)
  have hev : (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) =ᶠ[𝓝 (x, t)] V :=
    Filter.eventuallyEq_of_mem (hP.mem_nhds hzP) fun q hq => (heq hq).symm
  have hev' := (hev.fderiv (𝕜 := ℝ)).fun_comp fun L => L (PDE.basisVec j, (0 : ℝ))
  exact (((hDV j).contDiffAt (hP.mem_nhds hzP)).congr_of_eventuallyEq hev').contDiffWithinAt

/-! ### The bounds at the top of a cylinder -/

/-- **The interior bounds at the top center.** There is `C(d, Λ)` such that a function `g`, `C¹`
with `C¹` spatial derivatives on an open `Ω` and satisfying the weak equation of `∂ₜ - ∇·A∇`
against tests supported in `Ω`, has at the top center of `Q_r(x, t) ⊆ Ω`:
`|g| ≤ C r^{-(d+2)} J`, `|∂_k g| ≤ C r^{-(d+3)} J`, `|∂_l ∂_k g| ≤ C r^{-(d+4)} J` and
`|∂ₜ g| ≤ C r^{-(d+4)} J`, with `J = ∫_{Q_r(x, t)} |g|`. -/
theorem exists_caloric_top_bounds (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ (Ω : Set (Vec d × ℝ)), IsOpen Ω → ∀ g : Vec d × ℝ → ℝ, ContDiffOn ℝ 1 g Ω →
    (∀ k : Fin d, ContDiffOn ℝ 1 (fun q => fderiv ℝ g q (PDE.basisVec k, 0)) Ω) →
    (∀ φ : Vec d × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ z, (-(g z * PDE.parTimeDeriv φ z) +
        PDE.vecDot (PDE.matVecMul A (PDE.parSpaceGrad g z)) (PDE.parSpaceGrad φ z)) = 0) →
    ∀ (x : Vec d) (t r : ℝ), 0 < r → ball x r ×ˢ Ioc (t - r ^ 2) t ⊆ Ω →
      IntegrableOn g (ball x r ×ˢ Ioc (t - r ^ 2) t) →
      |g (x, t)| ≤ C / r ^ (d + 2) * ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) t, |g z| ∧
      (∀ k : Fin d, |fderiv ℝ g (x, t) (PDE.basisVec k, 0)| ≤
        C / r ^ (d + 3) * ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) t, |g z|) ∧
      (∀ k l : Fin d, |fderiv ℝ (fun q => fderiv ℝ g q (PDE.basisVec k, 0)) (x, t)
        (PDE.basisVec l, 0)| ≤ C / r ^ (d + 4) * ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) t, |g z|) ∧
      |fderiv ℝ g (x, t) (0, 1)| ≤
        C / r ^ (d + 4) * ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) t, |g z| := by
  obtain ⟨C₀, hC₀, hrep⟩ := exists_caloric_cylinder_representative d hΛ
  have hs1 : 1 ≤ Real.sqrt Λ := by simpa using Real.sqrt_le_sqrt hΛ
  have hL1 : 1 ≤ 2 * Real.sqrt Λ := by linarith
  have hLpos : 0 < 2 * Real.sqrt Λ := by linarith
  refine ⟨C₀ * (2 * Real.sqrt Λ) ^ (d + 4), by positivity, ?_⟩
  intro A hAs hb Ω hΩ g hg hDg hweak x t r hr hQΩ hgi
  have hsne : Real.sqrt Λ ≠ 0 := by positivity
  set ρ : ℝ := r / (2 * Real.sqrt Λ) with hρdef
  have hρ : 0 < ρ := div_pos hr hLpos
  have hρr : ρ ≤ r := div_le_self hr.le hL1
  have hsρ : Real.sqrt Λ * ρ = r / 2 := by rw [hρdef]; field_simp
  have hρ2 : ρ ^ 2 ≤ r ^ 2 / 4 := by
    rw [hρdef, div_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ 2
  have hq : (ρ / 2) ^ 2 = ρ ^ 2 / 4 := by ring
  have hkey : ∀ m : ℕ, m ≤ d + 4 → C₀ / ρ ^ m ≤ C₀ * (2 * Real.sqrt Λ) ^ (d + 4) / r ^ m := by
    intro m hm
    rw [hρdef, div_pow, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hm) hC₀.le) (by positivity)
  have hxt : (x, t) ∈ Ω := hQΩ ⟨mem_ball_self' hr, by linarith, le_rfl⟩
  -- the cylinder on which `g` is an energy function
  have hK : IsCompact ({y : Vec d | euclideanNorm (y - x) ≤ r / 2} ×ˢ Icc (t - r ^ 2 / 2) t) :=
    (isCompact_euclideanClosedBall x _).prod isCompact_Icc
  have hBK : ball x (r / 2) ×ˢ Ioc (t - r ^ 2 / 2) t ⊆
      {y : Vec d | euclideanNorm (y - x) ≤ r / 2} ×ˢ Icc (t - r ^ 2 / 2) t :=
    prod_mono (fun y (hy : euclideanNorm (y - x) < r / 2) => hy.le) Ioc_subset_Icc_self
  have hKQ : {y : Vec d | euclideanNorm (y - x) ≤ r / 2} ×ˢ Icc (t - r ^ 2 / 2) t ⊆
      ball x r ×ˢ Ioc (t - r ^ 2) t :=
    prod_mono (fun y (hy : euclideanNorm (y - x) ≤ r / 2) =>
      show euclideanNorm (y - x) < r by linarith)
      fun τ hτ => ⟨by linarith [hτ.1], hτ.2⟩
  have hKΩ : {y : Vec d | euclideanNorm (y - x) ≤ r / 2} ×ˢ Icc (t - r ^ 2 / 2) t ⊆ Ω :=
    hKQ.trans hQΩ
  have hw := isParabolicWeakSolution_parH1OfContDiffOn hΩ hg hK hBK hKΩ hweak
  obtain ⟨V, hVw, hV1, hV2, hVb⟩ := hrep A hAs hb (ball x (r / 2)) (Ioc (t - r ^ 2 / 2) t)
    (isOpen_ball x _).measurableSet measurableSet_Ioc _ hw x t ρ hρ
    (fun y (hy : euclideanNorm (y - x) < Real.sqrt Λ * ρ) =>
      show euclideanNorm (y - x) < r / 2 by rw [← hsρ]; exact hy)
    (fun τ hτ => ⟨by linarith [hτ.1], hτ.2⟩)
  -- `V = g` near the top
  have hPo : IsOpen (ball x (ρ / 2) ×ˢ Ioo (t - (ρ / 2) ^ 2) t) := (isOpen_ball x _).prod isOpen_Ioo
  have hOo : IsOpen (ball x (9 / 16 * ρ) ×ˢ Ioo (t - 5 / 16 * ρ ^ 2) (t + ρ ^ 2 / 16)) :=
    (isOpen_ball x _).prod isOpen_Ioo
  have hxtO : (x, t) ∈ ball x (9 / 16 * ρ) ×ˢ Ioo (t - 5 / 16 * ρ ^ 2) (t + ρ ^ 2 / 16) :=
    ⟨mem_ball_self' (by positivity), by linarith, by linarith⟩
  have hPO : ball x (ρ / 2) ×ˢ Ioo (t - (ρ / 2) ^ 2) t ⊆
      ball x (9 / 16 * ρ) ×ˢ Ioo (t - 5 / 16 * ρ ^ 2) (t + ρ ^ 2 / 16) :=
    prod_mono (ball_subset_ball_cig (by linarith))
      fun τ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hPB : ball x (ρ / 2) ×ˢ Ioo (t - (ρ / 2) ^ 2) t ⊆ ball x (r / 2) ×ˢ Ioc (t - r ^ 2 / 2) t :=
    prod_mono (ball_subset_ball_cig (by linarith))
      fun τ hτ => ⟨by linarith [hτ.1], hτ.2.le⟩
  have hVg : EqOn V g (ball x (ρ / 2) ×ˢ Ioo (t - (ρ / 2) ^ 2) t) :=
    Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Ioc_self) hVw) hPo
      (hV1.continuousOn.mono hPO) (hg.continuousOn.mono (hPB.trans (hBK.trans hKΩ)))
  have hcl : (x, t) ∈ closure (ball x (ρ / 2) ×ˢ Ioo (t - (ρ / 2) ^ 2) t) := by
    rw [closure_prod_eq, closure_Ioo (ne_of_lt (by linarith))]
    exact ⟨subset_closure (mem_ball_self' (by positivity)), right_mem_Icc.2 (by linarith)⟩
  have hOn : (ball x (9 / 16 * ρ) ×ˢ Ioo (t - 5 / 16 * ρ ^ 2) (t + ρ ^ 2 / 16)) ∈ 𝓝 (x, t) :=
    hOo.mem_nhds hxtO
  have hΩn : Ω ∈ 𝓝 (x, t) := hΩ.mem_nhds hxt
  have hdg : ContinuousOn (fun q => fderiv ℝ g q) Ω := hg.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hdV : ContinuousOn (fun q => fderiv ℝ V q)
      (ball x (9 / 16 * ρ) ×ˢ Ioo (t - 5 / 16 * ρ ^ 2) (t + ρ ^ 2 / 16)) :=
    hV1.continuousOn_fderiv_of_isOpen hOo le_rfl
  have e0 : g (x, t) = V (x, t) :=
    (eq_of_eqOn_of_mem_closure hVg hcl (hV1.continuousOn.continuousAt hOn)
      (hg.continuousOn.continuousAt hΩn)).symm
  have e1 : ∀ v : Vec d × ℝ, fderiv ℝ g (x, t) v = fderiv ℝ V (x, t) v := fun v =>
    (eq_of_eqOn_of_mem_closure (eqOn_fderiv_apply hPo hVg v) hcl
      ((hdV.clm_apply continuousOn_const).continuousAt hOn)
      ((hdg.clm_apply continuousOn_const).continuousAt hΩn)).symm
  have e2 : ∀ k l : Fin d, fderiv ℝ (fun q => fderiv ℝ g q (PDE.basisVec k, 0)) (x, t)
      (PDE.basisVec l, 0) =
      fderiv ℝ (fun q => fderiv ℝ V q (PDE.basisVec k, 0)) (x, t) (PDE.basisVec l, 0) :=
    fun k l => (eq_of_eqOn_of_mem_closure
      (eqOn_fderiv_apply hPo (eqOn_fderiv_apply hPo hVg _) _) hcl
      ((((hV2 k).continuousOn_fderiv_of_isOpen hOo le_rfl).clm_apply
        continuousOn_const).continuousAt hOn)
      ((((hDg k).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
        continuousOn_const).continuousAt hΩn)).symm
  -- the integral on the smaller cylinder
  have hJ : ∫ z in ball x (Real.sqrt Λ * ρ) ×ˢ Ioc (t - ρ ^ 2) t, |g z| ≤
      ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) t, |g z| := by
    have hsub : ball x (Real.sqrt Λ * ρ) ×ˢ Ioc (t - ρ ^ 2) t ⊆ ball x r ×ˢ Ioc (t - r ^ 2) t :=
      prod_mono (ball_subset_ball_cig (by rw [hsρ]; linarith))
        fun τ hτ => ⟨by linarith [hτ.1], hτ.2⟩
    exact setIntegral_mono_set (Integrable.abs hgi) (ae_of_all _ fun z => abs_nonneg _)
      (ae_of_all _ fun z hz => hsub hz)
  have hcomb : ∀ m : ℕ, m ≤ d + 4 → ∀ X : ℝ,
      |X| ≤ C₀ / ρ ^ m * ∫ z in ball x (Real.sqrt Λ * ρ) ×ˢ Ioc (t - ρ ^ 2) t, |g z| →
      |X| ≤ C₀ * (2 * Real.sqrt Λ) ^ (d + 4) / r ^ m *
        ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) t, |g z| := fun m hm X hX =>
    hX.trans (mul_le_mul (hkey m hm) hJ (integral_nonneg fun _ => abs_nonneg _) (by positivity))
  obtain ⟨b0, b1, b2, -, b4⟩ := hVb (x, t) hxtO
  refine ⟨?_, fun k => ?_, fun k l => ?_, ?_⟩
  · rw [e0]; exact hcomb (d + 2) (by omega) _ b0
  · rw [e1]; exact hcomb (d + 3) (by omega) _ (b1 k)
  · rw [e2 k l]; exact hcomb (d + 4) le_rfl _ (b2 k l)
  · rw [e1]; exact hcomb (d + 4) le_rfl _ b4

/-! ### (8.16) -/

/-- The mean of `f` on `S` is at most the normalized `L²(S)` norm. -/
private theorem abs_setAverage_le_scalarRms_cig {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} (h0 : μ S ≠ 0) (ht : μ S ≠ ⊤) {f : X → ℝ}
    (hf : MemLp f 2 (μ.restrict S)) :
    |⨍ x in S, f x ∂μ| ≤ scalarRms μ S f := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr ht
  have hμ : (μ.restrict S).real univ ≠ 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_ne_zero.mpr ⟨h0, ht⟩
  unfold scalarRms
  apply Real.abs_le_sqrt
  have h0' : 0 ≤ ⨍ x in S, (f x - ⨍ y in S, f y ∂μ) ^ 2 ∂μ :=
    average_nonneg fun x => sq_nonneg _
  rw [average_sq_sub_const _ hμ hf] at h0'
  nlinarith

/-- The integral of `|f|` on `S` is at most `|S|` times the normalized `L²(S)` norm. -/
private theorem setIntegral_abs_le_mul_scalarRms {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {S : Set X} (h0 : μ S ≠ 0) (ht : μ S ≠ ⊤) {f : X → ℝ}
    (hf : MemLp f 2 (μ.restrict S)) :
    ∫ z in S, |f z| ∂μ ≤ μ.real S * scalarRms μ S f := by
  have hj := abs_setAverage_le_scalarRms_cig (f := fun z => |f z|) h0 ht hf.abs
  have hs : scalarRms μ S (fun z => |f z|) = scalarRms μ S f := by
    simp only [scalarRms, sq_abs]
  rw [hs] at hj
  have hp : 0 < μ.real S := ENNReal.toReal_pos h0 ht
  have hav : ∫ z in S, |f z| ∂μ = μ.real S * ⨍ z in S, |f z| ∂μ := by
    rw [setAverage_eq, smul_eq_mul]; field_simp
  rw [hav]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hj) hp.le

/-- **The pointwise estimate before (8.16)** (AKM 19138-19140). There is `C(d, Λ)` such that
every weak solution `u` of `∂ₜu - ∇·(aBar ∇u) = 0` in
`U × (t₀, t₁)`, `U` open, `aBar` constant symmetric with `1 ≤ aBar ≤ Λ`, has a representative `W`
(equal to `u`, with `∇W = ∇u`, almost everywhere) which is `C¹` together with `∇W` and `∇²W` on
`U × (t₀, t₁)`, and on every cylinder `Q_r(x, t) = B_r(x) × (t - r², t] ⊆ U × (t₀, t₁)`:
`|∂_i W(x, t)| ≤ C ‖∇u‖_{L̲²(Q_r)}`, `|∂_j ∂_i W(x, t)| ≤ C r^{-1} ‖∇u‖_{L̲²(Q_r)}`,
`|∂_k ∂_j ∂_i W(x, t)| ≤ C r^{-2} ‖∇u‖_{L̲²(Q_r)}` and `|∂ₜ ∂_i W(x, t)| ≤ C r^{-2} ‖∇u‖_{L̲²(Q_r)}`. -/
theorem exists_caloric_interior_gradient_bounds (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ aBar : Mat d, aBar.transpose = aBar → HomogenizedMatrixBounds aBar Λ →
    ∀ (U : Set (Vec d)), IsOpen U → ∀ (t₀ t₁ : ℝ) (u : PDE.ParH1Function U (Ioo t₀ t₁)),
      IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
    ∃ W : Vec d × ℝ → ℝ,
      (∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), W z = u.toFun z) ∧
      (∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), PDE.parSpaceGrad W z = u.grad z) ∧
      ContDiffOn ℝ 1 W (U ×ˢ Ioo t₀ t₁) ∧
      (∀ i : Fin d,
        ContDiffOn ℝ 1 (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) (U ×ˢ Ioo t₀ t₁)) ∧
      (∀ i j : Fin d, ContDiffOn ℝ 1 (fun q => fderiv ℝ (fun q => fderiv ℝ W q
        (PDE.basisVec i, 0)) q (PDE.basisVec j, 0)) (U ×ˢ Ioo t₀ t₁)) ∧
      ∀ (x : Vec d) (t r : ℝ), 0 < r → ball x r ⊆ U → Ioc (t - r ^ 2) t ⊆ Ioo t₀ t₁ →
        ∀ i j k : Fin d,
        |fderiv ℝ W (x, t) (PDE.basisVec i, 0)| ≤
            C * vectorRms volume (ball x r ×ˢ Ioc (t - r ^ 2) t) u.grad ∧
        |fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) (x, t) (PDE.basisVec j, 0)| ≤
            C / r * vectorRms volume (ball x r ×ˢ Ioc (t - r ^ 2) t) u.grad ∧
        |fderiv ℝ (fun q => fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) q
            (PDE.basisVec j, 0)) (x, t) (PDE.basisVec k, 0)| ≤
            C / r ^ 2 * vectorRms volume (ball x r ×ˢ Ioc (t - r ^ 2) t) u.grad ∧
        |fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) (x, t) (0, 1)| ≤
            C / r ^ 2 * vectorRms volume (ball x r ×ˢ Ioc (t - r ^ 2) t) u.grad := by
  obtain ⟨C, hC, hbd⟩ := exists_caloric_top_bounds d hΛ
  refine ⟨C * 2 ^ d, by positivity, ?_⟩
  intro A hAs hb U hU t₀ t₁ u hu
  obtain ⟨W, hWu, hgrad, hW1, hW2, hW3, hweak⟩ := exists_caloric_representative_on_open d hΛ hAs
    hb hU u (isParabolicWeakSolution_of_fluxSolution hu)
  refine ⟨W, hWu, hgrad, hW1, hW2, hW3, ?_⟩
  intro x t r hr hxU htI i j k
  have hQ : ball x r ×ˢ Ioc (t - r ^ 2) t ⊆ U ×ˢ Ioo t₀ t₁ := prod_mono hxU htI
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set R := vectorRms volume (ball x r ×ˢ Ioc (t - r ^ 2) t) u.grad with hRdef
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  -- the volume of `Q_r`
  have hball_le : volume (ball x r) ≤ ENNReal.ofReal ((2 * r) ^ d) := by
    calc volume (ball x r) ≤ volume (Metric.ball x r) := measure_mono (ball_subset_metricBall x r)
      _ = _ := by rw [Real.volume_pi_ball x hr, Fintype.card_fin]
  have hball_pos : volume (ball x r) ≠ 0 :=
    ((isOpen_ball x r).measure_pos volume ⟨x, mem_ball_self' hr⟩).ne'
  have hvolQ : volume (ball x r ×ˢ Ioc (t - r ^ 2) t) =
      volume (ball x r) * ENNReal.ofReal (r ^ 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, sub_sub_cancel]
  have hQtop : volume (ball x r ×ˢ Ioc (t - r ^ 2) t) ≠ ⊤ := by
    rw [hvolQ]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hball_le)
      ENNReal.ofReal_ne_top
  have hQ0 : volume (ball x r ×ˢ Ioc (t - r ^ 2) t) ≠ 0 := by
    rw [hvolQ]
    exact mul_ne_zero hball_pos (ENNReal.ofReal_pos.2 hr2).ne'
  have hrealQ : volume.real (ball x r ×ˢ Ioc (t - r ^ 2) t) ≤ (2 * r) ^ d * r ^ 2 := by
    rw [measureReal_def, hvolQ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr2.le]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hball_le) hr2.le
  have : IsFiniteMeasure (volume.restrict (ball x r ×ˢ Ioc (t - r ^ 2) t)) :=
    isFiniteMeasure_restrict.mpr hQtop
  -- `∂_i W = ∂_i u` on `Q_r`, and Jensen
  have hae : ∀ᵐ z ∂(volume.restrict (ball x r ×ˢ Ioc (t - r ^ 2) t)),
      fderiv ℝ W z (PDE.basisVec i, 0) = u.grad z i :=
    (ae_restrict_of_ae_restrict_of_subset hQ hgrad).mono fun z hz => congrFun hz i
  have hmem : ∀ l : Fin d,
      MemLp (fun z => u.grad z l) 2 (volume.restrict (ball x r ×ˢ Ioc (t - r ^ 2) t)) :=
    fun l => (u.gradMemL2 l).mono_measure (Measure.restrict_mono hQ le_rfl)
  have hint : IntegrableOn (fun q => fderiv ℝ W q (PDE.basisVec i, 0))
      (ball x r ×ˢ Ioc (t - r ^ 2) t) :=
    ((hmem i).integrable one_le_two).congr (hae.mono fun z hz => hz.symm)
  have hrms : scalarRms volume (ball x r ×ˢ Ioc (t - r ^ 2) t) (fun z => u.grad z i) ≤ R := by
    unfold scalarRms
    rw [hRdef]
    unfold vectorRms
    apply Real.sqrt_le_sqrt
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (integral_mono (hmem i).integrable_sq ?_ fun z => ?_)
      (inv_nonneg.2 measureReal_nonneg)
    · show Integrable (fun z => ∑ l, u.grad z l * u.grad z l) _
      exact integrable_finsetSum _ fun l _ => by simpa [sq] using (hmem l).integrable_sq
    · show u.grad z i ^ 2 ≤ ∑ l, u.grad z l * u.grad z l
      rw [sq]
      exact Finset.single_le_sum (f := fun l => u.grad z l * u.grad z l)
        (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
  have hJ : ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) t, |fderiv ℝ W z (PDE.basisVec i, 0)| ≤
      (2 * r) ^ d * r ^ 2 * R := by
    have hcongr : ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) t, |fderiv ℝ W z (PDE.basisVec i, 0)| =
        ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) t, |u.grad z i| :=
      integral_congr_ae (hae.mono fun z hz => by simp only [hz])
    rw [hcongr]
    exact (setIntegral_abs_le_mul_scalarRms hQ0 hQtop (hmem i)).trans
      (mul_le_mul hrealQ hrms (Real.sqrt_nonneg _) (by positivity))
  obtain ⟨h0, h1, h2, h3⟩ := hbd A hAs hb (U ×ˢ Ioo t₀ t₁) (hU.prod isOpen_Ioo) _ (hW2 i)
    (fun l => hW3 i l) (hweak i) x t r hr hQ hint
  have hfin : ∀ m n : ℕ, m = d + 2 + n → ∀ X : ℝ,
      |X| ≤ C / r ^ m * ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) t,
        |fderiv ℝ W z (PDE.basisVec i, 0)| → |X| ≤ C * 2 ^ d / r ^ n * R := by
    intro m n hm X hX
    refine hX.trans ((mul_le_mul_of_nonneg_left hJ (by positivity)).trans (le_of_eq ?_))
    rw [hm]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hfin (d + 2) 0 rfl _ h0
  · simpa using hfin (d + 3) 1 rfl _ (h1 j)
  · exact hfin (d + 4) 2 rfl _ (h2 j k)
  · exact hfin (d + 4) 2 rfl _ h3

end QSH
