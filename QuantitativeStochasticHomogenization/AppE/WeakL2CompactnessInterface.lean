import QuantitativeStochasticHomogenization.AppE.LemmaE8Interfaces
import QuantitativeStochasticHomogenization.AppE.WeakL2Compactness

/-!
# Weak limits of gradients on cylinders, and their identification (part 1 of the proof of
`weakL2Compactness_statement`)

Library FILL (no book statement) for the limit `δ → 0` in the proof of Lemma E.8 (AKM.txt
30672–30676: "u_δ → u weakly in H¹par((ε², ∞) × Rd)").

On a cylinder `C = B_R × [t₀, t₁]` (`0 < t₀`), with its open version `O = B_R × (t₀, t₁)`:

* `WeakL2Interface.exists_subseq_weakTendsto`: a sequence `F k` bounded in `L²(C; ℝ^d)` has a weakly
  convergent subsequence (from `exists_subseq_weakly_tendsto_L2`, through `EuclideanSpace`).
* `WeakL2Interface.integral_mul_parSpaceGrad_eq`: for `v ∈ H¹_par` (slice weak gradients for a.e.
  time) and a smooth `ζ` with compact support in `O`, `∫_C v ∂ᵢζ = -∫_C (∇v)ᵢ ζ` (Fubini).
* `WeakL2Interface.integral_mul_parSpaceGrad_of_weakTendsto`: if `w k → u` locally uniformly and
  `Dw (φ k) ⇀ G` weakly in `L²(C)`, then `∫_C u ∂ᵢζ = -∫_C Gᵢ ζ`: `G` is the weak gradient of `u` in
  `O`.
* `WeakL2Interface.ae_eq_of_integral_mul_parSpaceGrad`: such a `G` is unique a.e. in `O`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace QSH

namespace WeakL2Interface

variable {d : ℕ}

/-! ### Vectors of `ℝ^d` as elements of `EuclideanSpace ℝ (Fin d)` -/

/-- The inner product of `EuclideanSpace` against a vector of `ℝ^d` is `dot`. -/
theorem inner_toLp_eq_dot (a : EuclideanSpace ℝ (Fin d)) (y : Vec d) :
    ⟪a, (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))⟫ = dot a.ofLp y := by
  simp [dot, PiLp.inner_apply, mul_comm]

/-- `euclideanSq x` is the squared norm of `x` in `EuclideanSpace ℝ (Fin d)`. -/
theorem euclideanSq_eq_norm_sq (x : Vec d) :
    euclideanSq x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [euclideanSq, dot, sq]

/-- `L²` functions with values in `ℝ^d` are `L²` with values in `EuclideanSpace ℝ (Fin d)`. -/
theorem memLp_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → Vec d}
    (hg : MemLp g 2 μ) :
    MemLp (fun z => (WithLp.toLp 2 (g z) : EuclideanSpace ℝ (Fin d))) 2 μ :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp_memLp' hg

/-- `L²` functions with values in `EuclideanSpace ℝ (Fin d)` are `L²` with values in `ℝ^d`. -/
theorem memLp_ofLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → EuclideanSpace ℝ (Fin d)} (hg : MemLp g 2 μ) :
    MemLp (fun z => (g z).ofLp) 2 μ :=
  (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp_memLp' hg

/-- `dot x (c eᵢ) = xᵢ c`. -/
theorem dot_single (x : Vec d) (i : Fin d) (c : ℝ) : dot x (Pi.single i c) = x i * c := by
  simp [dot, Pi.single_apply]

/-! ### Weak convergence in `L²(μ; ℝ^d)` -/

/-- `F k → G` weakly in `L²(μ; ℝ^d)`: `∫ F k · ψ dμ → ∫ G · ψ dμ` for every `ψ ∈ L²(μ; ℝ^d)`. -/
def WeakTendsto {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : ℕ → X → Vec d)
    (G : X → Vec d) : Prop :=
  ∀ ψ : X → Vec d, MemLp ψ 2 μ →
    Tendsto (fun k => ∫ z, dot (F k z) (ψ z) ∂μ) atTop (𝓝 (∫ z, dot (G z) (ψ z) ∂μ))

/-- **Weak compactness in `L²(μ; ℝ^d)`.** Filled gap for AKM.txt 30672–30676: a sequence with
`∫ |F k|² dμ ≤ M` has a subsequence converging weakly in `L²(μ; ℝ^d)` to some `G ∈ L²`. Proof:
`exists_subseq_weakly_tendsto_L2` in `L²(μ; EuclideanSpace ℝ (Fin d))`. -/
theorem exists_subseq_weakTendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F : ℕ → X → Vec d) (hF : ∀ k, MemLp (F k) 2 μ) {M : ℝ}
    (hM : ∀ k, ∫ z, euclideanSq (F k z) ∂μ ≤ M) :
    ∃ (φ : ℕ → ℕ) (G : X → Vec d), StrictMono φ ∧ MemLp G 2 μ ∧
      WeakTendsto μ (fun k => F (φ k)) G := by
  obtain ⟨φ, g, hφ, hg, -, hlim, -⟩ := exists_subseq_weakly_tendsto_L2
    (fun k z => (WithLp.toLp 2 (F k z) : EuclideanSpace ℝ (Fin d)))
    (fun k => memLp_toLp (hF k)) (M := M)
    (fun k => by simpa only [← euclideanSq_eq_norm_sq] using hM k)
  refine ⟨φ, fun z => (g z).ofLp, hφ, memLp_ofLp hg, fun ψ hψ => ?_⟩
  have h := hlim _ (memLp_toLp hψ)
  simpa only [inner_toLp_eq_dot, WithLp.ofLp_toLp] using h

/-! ### Cylinders -/

/-- The Euclidean ball `B_r(x)` is open. -/
theorem isOpen_ball (x : Vec d) (r : ℝ) : IsOpen (ball x r) := by
  have hc : Continuous fun y : Vec d => euclideanNorm (y - x) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact isOpen_lt hc continuous_const

/-- The Euclidean ball `B_R` lies in the closed ball of radius `R` of the sup norm. -/
theorem ball_subset_closedBall (R : ℝ) : ball (0 : Vec d) R ⊆ Metric.closedBall 0 R := by
  intro y hy
  have hy' : euclideanNorm (y - 0) < R := hy
  rw [sub_zero] at hy'
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg ((Real.sqrt_nonneg _).trans hy'.le)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine le_trans ?_ hy'.le
  unfold euclideanNorm euclideanSq dot
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => y j * y j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- The cylinder `B_R × [t₀, t₁]` has finite Lebesgue measure. -/
theorem isFiniteMeasure_cyl (R t₀ t₁ : ℝ) :
    IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) := by
  refine isFiniteMeasure_restrict.2 (ne_of_lt ?_)
  exact (measure_mono (prod_mono (ball_subset_closedBall R) subset_rfl)).trans_lt
    ((isCompact_closedBall _ _).prod isCompact_Icc).measure_lt_top

/-- The cylinder `B_R × [t₀, t₁]` is measurable. -/
theorem measurableSet_cyl (R t₀ t₁ : ℝ) :
    MeasurableSet (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) :=
  (isOpen_ball 0 R).measurableSet.prod measurableSet_Icc

/-- A continuous function vanishing outside a compact set is bounded. -/
theorem exists_abs_le_of_isCompact {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {K : Set X} (hK : IsCompact K) (h0 : ∀ z ∉ K, f z = 0) :
    ∃ C, 0 ≤ C ∧ ∀ z, |f z| ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ K
  · have h := hC z hz
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  · rw [h0 z hz, abs_zero]
    exact le_max_right _ _

/-- The product of an `L²` function and a bounded measurable function is integrable for a finite
measure. -/
theorem integrable_mul_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : AEStronglyMeasurable g μ)
    {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable (fun x => f x * g x) μ := by
  refine Integrable.mono' ((hf.integrable one_le_two).norm.mul_const C)
    (hf.aestronglyMeasurable.mul hg) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs (g x)]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-! ### Smooth test functions -/

/-- The spatial gradient of a smooth `ζ` is continuous. -/
theorem continuous_parSpaceGrad {ζ : Vec d × ℝ → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (i : Fin d) :
    Continuous fun z => PDE.parSpaceGrad ζ z i := by
  simp only [PDE.parSpaceGrad]
  exact (hζ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The spatial gradient of `ζ` vanishes outside `tsupport ζ`. -/
theorem parSpaceGrad_eq_zero {ζ : Vec d × ℝ → ℝ} {z : Vec d × ℝ} (hz : z ∉ tsupport ζ)
    (i : Fin d) : PDE.parSpaceGrad ζ z i = 0 := by
  have h : fderiv ℝ ζ z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hz (tsupport_fderiv_subset ℝ h)
  simp [PDE.parSpaceGrad, h]

/-- The spatial derivative of `ζ` at `(x, t)` is the derivative of the slice `ζ(·, t)` at `x`. -/
theorem fderiv_slice {ζ : Vec d × ℝ → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (x : Vec d) (t : ℝ)
    (v : Vec d) : fderiv ℝ (fun y => ζ (y, t)) x v = fderiv ℝ ζ (x, t) (v, 0) := by
  have h := ((hζ.differentiable (by simp) (x, t)).hasFDerivAt).comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  rw [show (fun y => ζ (y, t)) = ζ ∘ fun y => (y, t) from rfl, h.fderiv]
  simp

/-- The slices of a test function with compact support in `U ×ˢ J` have compact support in
`U`. -/
theorem slice_support {ζ : Vec d × ℝ → ℝ} (hζc : HasCompactSupport ζ) {U : Set (Vec d)}
    {J : Set ℝ} (hζU : tsupport ζ ⊆ U ×ˢ J) (t : ℝ) :
    HasCompactSupport (fun y => ζ (y, t)) ∧ tsupport (fun y => ζ (y, t)) ⊆ U := by
  have hK : IsCompact (Prod.fst '' tsupport ζ) := hζc.isCompact.image continuous_fst
  have hsub : Function.support (fun y => ζ (y, t)) ⊆ Prod.fst '' tsupport ζ := fun y hy =>
    ⟨(y, t), subset_tsupport _ hy, rfl⟩
  have hts : tsupport (fun y => ζ (y, t)) ⊆ Prod.fst '' tsupport ζ :=
    closure_minimal hsub hK.isClosed
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK hsub, hts.trans ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hζU hz).1

/-! ### The space-time weak derivative of an `H¹_par` function -/

/-- **`∫ v ∂ᵢζ = -∫ (∇v)ᵢ ζ` on a cylinder.** Filled gap for AKM.txt 30672–30676: for `v` in
`H¹_par(B_R × [t₀, t₁])` and `ζ` smooth with compact support in `B_R × (t₀, t₁)`, Fubini and the
weak gradients of the slices `v(·, t)` (for a.e. `t`) give the space-time identity. -/
theorem integral_mul_parSpaceGrad_eq {R t₀ t₁ : ℝ}
    (v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁)) (i : Fin d)
    {ζ : Vec d × ℝ → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζO : tsupport ζ ⊆ ball (0 : Vec d) R ×ˢ Ioo t₀ t₁) :
    ∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.toFun z * PDE.parSpaceGrad ζ z i =
      -∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.grad z i * ζ z := by
  have hfin := isFiniteMeasure_cyl (d := d) R t₀ t₁
  obtain ⟨Cg, -, hCg⟩ := exists_abs_le_of_isCompact (continuous_parSpaceGrad hζ i)
    hζc.isCompact fun z hz => parSpaceGrad_eq_zero hz i
  obtain ⟨Cz, -, hCz⟩ := exists_abs_le_of_isCompact hζ.continuous hζc.isCompact
    fun z hz => image_eq_zero_of_notMem_tsupport hz
  have h1 : Integrable (fun z => v.toFun z * PDE.parSpaceGrad ζ z i)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) :=
    integrable_mul_of_memLp v.memL2 (continuous_parSpaceGrad hζ i).aestronglyMeasurable hCg
  have h2 : Integrable (fun z => v.grad z i * ζ z)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) :=
    integrable_mul_of_memLp (v.gradMemL2 i) hζ.continuous.aestronglyMeasurable hCz
  have hμ : (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) : Measure (Vec d × ℝ)) =
      (volume.restrict (ball (0 : Vec d) R)).prod (volume.restrict (Icc t₀ t₁)) := by
    rw [Measure.volume_eq_prod (Vec d) ℝ, Measure.prod_restrict]
  rw [hμ] at h1 h2 ⊢
  rw [integral_prod_symm _ h1, integral_prod_symm _ h2, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [v.sliceWeakGradient] with t ht
  obtain ⟨hcs, hts⟩ := slice_support hζc hζO t
  have hw := ht i (fun y => ζ (y, t)) (hζ.comp (contDiff_id.prodMk contDiff_const)) hcs hts
  simp only [PDE.parSlice] at hw
  simp only [PDE.parSpaceGrad, ← fderiv_slice hζ]
  exact hw

/-! ### Identification of the weak limit -/

/-- **The weak limit of the gradients is the weak gradient of the limit.** Filled gap for
AKM.txt 30672–30676: if, for `k` large, `w k` agrees a.e. on `C = B_R × [t₀, t₁]` (`0 < t₀`) with
some `v ∈ H¹_par(C)` whose gradient is `Dw k`, if `w k → u` uniformly on the compacts of
`ℝ^d × (0, ∞)`, and if `Dw (φ k) ⇀ G` weakly in `L²(C)`, then `∫_C u ∂ᵢζ = -∫_C Gᵢ ζ` for every
smooth `ζ` with compact support in `B_R × (t₀, t₁)`. -/
theorem integral_mul_parSpaceGrad_of_weakTendsto {R t₀ t₁ : ℝ} (ht₀ : 0 < t₀)
    {w : ℕ → Vec d × ℝ → ℝ} {Dw : ℕ → Vec d × ℝ → Vec d} {u : Vec d × ℝ → ℝ}
    (hsol : ∀ᶠ k in atTop, ∃ v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁),
      v.toFun =ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)] w k ∧
      ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, v.grad z = Dw k z)
    (hu : ContinuousOn u (univ ×ˢ Ioi 0))
    (hunif : ∀ K ⊆ univ ×ˢ Ioi (0 : ℝ), IsCompact K → TendstoUniformlyOn w u atTop K)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {G : Vec d × ℝ → Vec d}
    (hG : WeakTendsto (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) (fun k => Dw (φ k)) G)
    (i : Fin d) {ζ : Vec d × ℝ → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζO : tsupport ζ ⊆ ball (0 : Vec d) R ×ˢ Ioo t₀ t₁) :
    ∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, u z * PDE.parSpaceGrad ζ z i =
      -∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, G z i * ζ z := by
  have hfin := isFiniteMeasure_cyl (d := d) R t₀ t₁
  set μ : Measure (Vec d × ℝ) := volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) with hμ
  set K : Set (Vec d × ℝ) := tsupport ζ
  have hK : IsCompact K := hζc.isCompact
  have hKsub : K ⊆ univ ×ˢ Ioi (0 : ℝ) := fun z hz =>
    ⟨mem_univ _, lt_trans ht₀ (hζO hz).2.1⟩
  have hgc := continuous_parSpaceGrad hζ i
  have hg0 : ∀ z ∉ K, PDE.parSpaceGrad ζ z i = 0 := fun z hz => parSpaceGrad_eq_zero hz i
  obtain ⟨Cg, hCg0, hCg⟩ := exists_abs_le_of_isCompact hgc hK hg0
  obtain ⟨Mu, hMu⟩ := hK.exists_bound_of_continuousOn (hu.mono hKsub)
  have hsolφ := hφ.tendsto_atTop.eventually hsol
  -- the left side: `∫ w (φ k) ∂ᵢζ → ∫ u ∂ᵢζ`
  have hunifφ : ∀ᶠ k in atTop, ∀ z ∈ K, dist (u z) (w (φ k) z) < 1 :=
    hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.1 (hunif K hKsub hK) 1 one_pos)
  have hA : Tendsto (fun k => ∫ z, w (φ k) z * PDE.parSpaceGrad ζ z i ∂μ) atTop
      (𝓝 (∫ z, u z * PDE.parSpaceGrad ζ z i ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (max Mu 0 + 1) * Cg)
      ?_ ?_ (integrable_const _) ?_
    · filter_upwards [hsolφ] with k hk
      obtain ⟨v, hv, -⟩ := hk
      exact (v.memL2.aestronglyMeasurable.congr hv).mul hgc.aestronglyMeasurable
    · filter_upwards [hunifφ] with k hk
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hz : z ∈ K
      · have h1 : |w (φ k) z| ≤ max Mu 0 + 1 := by
          have hd := hk z hz
          rw [Real.dist_eq] at hd
          have hu' : |u z| ≤ Mu := by simpa [Real.norm_eq_abs] using hMu z hz
          have := abs_sub_abs_le_abs_sub (w (φ k) z) (u z)
          rw [abs_sub_comm] at this
          linarith [le_max_left Mu 0]
        exact mul_le_mul h1 (hCg z) (abs_nonneg _) (by positivity)
      · rw [hg0 z hz, abs_zero, mul_zero]
        positivity
    · refine Eventually.of_forall fun z => ?_
      by_cases hz : z ∈ K
      · exact (((hunif K hKsub hK).tendsto_at hz).comp hφ.tendsto_atTop).mul_const _
      · simp only [hg0 z hz, mul_zero]
        exact tendsto_const_nhds
  -- the right side: `∫ Dw (φ k)ᵢ ζ → ∫ Gᵢ ζ`
  obtain ⟨Cz, -, hCz⟩ := exists_abs_le_of_isCompact hζ.continuous hK
    fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hζmem : MemLp ζ 2 μ :=
    MemLp.of_bound hζ.continuous.aestronglyMeasurable Cz
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hCz z)
  have hψ : MemLp (fun z => (Pi.single i (ζ z) : Vec d)) 2 μ := by
    refine MemLp.of_eval fun j => ?_
    by_cases hj : j = i
    · subst hj
      simpa using hζmem
    · simp [hj]
  have hB := hG _ hψ
  simp only [dot_single] at hB
  -- for `k` large the two sides are opposite
  have hAB : (fun k => ∫ z, w (φ k) z * PDE.parSpaceGrad ζ z i ∂μ) =ᶠ[atTop]
      fun k => -∫ z, Dw (φ k) z i * ζ z ∂μ := by
    filter_upwards [hsolφ] with k hk
    obtain ⟨v, hv, hvg⟩ := hk
    have e1 : ∫ z, w (φ k) z * PDE.parSpaceGrad ζ z i ∂μ =
        ∫ z, v.toFun z * PDE.parSpaceGrad ζ z i ∂μ :=
      integral_congr_ae (hv.mono fun z hz => by simp only [hz])
    have e2 : ∫ z, v.grad z i * ζ z ∂μ = ∫ z, Dw (φ k) z i * ζ z ∂μ :=
      setIntegral_congr_fun (measurableSet_cyl R t₀ t₁) fun z hz => by rw [hvg z hz]
    rw [e1, hμ, integral_mul_parSpaceGrad_eq v i hζ hζc hζO, ← hμ, e2]
  exact tendsto_nhds_unique (hA.congr' hAB) hB.neg

/-! ### Uniqueness -/

/-- **Uniqueness of the weak gradient.** Filled gap for AKM.txt 30672–30676: two `L²` fields `G`,
`G'` on `C = B_R × [t₀, t₁]` with `∫_C u ∂ᵢζ = -∫_C Gᵢ ζ = -∫_C G'ᵢ ζ` for every smooth `ζ` with
compact support in `O = B_R × (t₀, t₁)` agree a.e. in `O`. -/
theorem ae_eq_of_integral_mul_parSpaceGrad {R t₀ t₁ : ℝ} {u : Vec d × ℝ → ℝ}
    {G G' : Vec d × ℝ → Vec d}
    (hG : MemLp G 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)))
    (hG' : MemLp G' 2 (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)))
    (h : ∀ (i : Fin d) (ζ : Vec d × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ ball (0 : Vec d) R ×ˢ Ioo t₀ t₁ →
      ∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, u z * PDE.parSpaceGrad ζ z i =
        -∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, G z i * ζ z)
    (h' : ∀ (i : Fin d) (ζ : Vec d × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ ball (0 : Vec d) R ×ˢ Ioo t₀ t₁ →
      ∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, u z * PDE.parSpaceGrad ζ z i =
        -∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, G' z i * ζ z) :
    ∀ᵐ z, z ∈ ball (0 : Vec d) R ×ˢ Ioo t₀ t₁ → G z = G' z := by
  have hfin := isFiniteMeasure_cyl (d := d) R t₀ t₁
  have hOC : ball (0 : Vec d) R ×ˢ Ioo t₀ t₁ ⊆ ball (0 : Vec d) R ×ˢ Icc t₀ t₁ :=
    prod_mono subset_rfl Ioo_subset_Icc_self
  have hO : IsOpen (ball (0 : Vec d) R ×ˢ Ioo t₀ t₁) := (isOpen_ball 0 R).prod isOpen_Ioo
  have hcomp : ∀ i : Fin d, ∀ᵐ z, z ∈ ball (0 : Vec d) R ×ˢ Ioo t₀ t₁ → G z i - G' z i = 0 := by
    intro i
    have hGi := memLp_pi_iff.1 hG i
    have hG'i := memLp_pi_iff.1 hG' i
    have hint : IntegrableOn (fun z => G z i - G' z i) (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) :=
      (hGi.integrable one_le_two).sub (hG'i.integrable one_le_two)
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hint.mono_set hOC).locallyIntegrableOn) fun g hg hgc hgO => ?_
    obtain ⟨Cg, -, hCg⟩ := exists_abs_le_of_isCompact hg.continuous hgc.isCompact
      fun z hz => image_eq_zero_of_notMem_tsupport hz
    have hzero : ∀ z ∉ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, g z • (G z i - G' z i) = 0 := by
      intro z hz
      have : g z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hOC (hgO h))
      simp [this]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    have i1 := integrable_mul_of_memLp hGi hg.continuous.aestronglyMeasurable hCg
    have i2 := integrable_mul_of_memLp hG'i hg.continuous.aestronglyMeasurable hCg
    have e : ∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, g z • (G z i - G' z i) =
        (∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, G z i * g z) -
          ∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁, G' z i * g z := by
      rw [← integral_sub i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [smul_eq_mul]
      ring
    rw [e]
    have a1 := h i g hg hgc hgO
    have a2 := h' i g hg hgc hgO
    linarith
  filter_upwards [ae_all_iff.2 hcomp] with z hz hzO
  funext i
  exact sub_eq_zero.1 (hz i hzO)

end WeakL2Interface

end QSH
