import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseDistribution
import QuantitativeStochasticHomogenization.Ch05.Sec02.HaarParseval

/-!
# Proposition 5.14: existence of white noise with the estimate (5.20)

* **The law** (Step 1). For a test `f`, the Haar pairing `W_N(f)` is the finite Gaussian sum
  `∑_{i ∈ F_N} ⟨b_i, f⟩ ξ_i` over the Haar functions (5.31) of level `< N` in the cells meeting the
  support, so it is centred Gaussian with variance (5.29) `∑_{i ∈ F_N} ⟨b_i, f⟩²`. By Parseval
  (`hasSum_inner_dyadicHaarGlobalFamily_sq`) these variances tend to `‖f‖²_{L²}`, and by dominated
  convergence the characteristic function of the limit `W(f)` is `exp(-r² ‖f‖² / 2)`.
* **(5.20)** (Step 2). For tests supported in the unit ball, `|W(f)| ≤ C M ‖f‖_{W^{α,1}}` with
  `M = ∑_{z ∈ cellBox 1} M(ξ ∘ σ_z)`, which is `O₂(C)`.
* **The joint law.** `P` is the law of `(W, C M)`. The event of the bound for all tests is
  reduced to a countable family: tests supported in a compact `K` form a separable space,
  since their derivatives converge uniformly on `K` as soon as they converge in the
  compact-open topology, and the latter is second countable.
* The case `d = 0` (a single point) is the Gaussian `ξ₀ δ₀`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions RealInnerProductSpace

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## A countable dense family of tests supported in a compact set -/

/-- Tests supported in a compact `K` are sequentially approximable from a countable subfamily of
any given family. -/
theorem exists_countable_seq_dense (K : TopologicalSpace.Compacts (Vec d))
    (s : Set (ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K)) :
    ∃ D ⊆ s, D.Countable ∧ ∀ g ∈ s, ∃ u : ℕ → ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K,
      (∀ k, u k ∈ D) ∧ Tendsto u atTop (𝓝 g) := by
  classical
  let Ψ : ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K →
      ∀ i : ℕ, C(Vec d, ContinuousMultilinearMap ℝ (fun _ : Fin i => Vec d) ℝ) :=
    fun g i => (ContDiffMapSupportedIn.structureMapCLM ℝ (⊤ : ℕ∞) i g).toContinuousMap
  have : ∀ i : ℕ, FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin i => Vec d) ℝ) :=
    fun i => FiniteDimensional.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear
      (R' := ℝ)) ContinuousMultilinearMap.toMultilinearMap_injective
  obtain ⟨t, htc, hts, hst⟩ := TopologicalSpace.exists_countable_dense_subset (Ψ '' s)
  have hpre : ∀ y ∈ t, ∃ g ∈ s, Ψ g = y := fun y hy => hts hy
  choose! φ hφs hφ using hpre
  refine ⟨φ '' t, ?_, htc.image φ, fun g hg => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hφs y hy
  obtain ⟨v, hvt, hv⟩ := mem_closure_iff_seq_limit.1 (hst ⟨g, hg, rfl⟩)
  refine ⟨fun k => φ (v k), fun k => ⟨v k, hvt k, rfl⟩, ?_⟩
  have hΨ : ∀ i, Tendsto (fun k => Ψ (φ (v k)) i) atTop (𝓝 (Ψ g i)) := by
    intro i
    exact tendsto_pi_nhds.1 ((tendsto_congr fun k => hφ _ (hvt k)).2 hv) i
  rw [(ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM (𝕜 := ℝ)
    ).toIsUniformInducing.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
  intro i
  simp only [Function.comp_apply, ContinuousLinearMap.pi_apply]
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
  have hK := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 (hΨ i)) K
    K.isCompact
  have hz : ∀ (h : ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K) x, x ∉ (K : Set (Vec d)) →
      ContDiffMapSupportedIn.structureMapCLM ℝ (⊤ : ℕ∞) i h x = 0 := fun h x hx => by
    rw [ContDiffMapSupportedIn.structureMapCLM_top_apply]
    exact h.iteratedFDeriv_zero_on_compl hx
  rw [← tendstoUniformlyOn_univ]
  intro u hu
  filter_upwards [hK u hu] with k hk x _
  by_cases hx : x ∈ (K : Set (Vec d))
  · exact hk x hx
  · rw [hz _ x hx, hz _ x hx]
    exact refl_mem_uniformity hu

/-! ## From a random distribution with a majorant to the joint law of (5.20) -/

/-- `O_s` bounds pass to image measures. -/
theorem OsBound.map_of_comp {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {μ : Measure Ω}
    {Φ : Ω → A} (hΦ : Measurable Φ) {X : A → ℝ} (hX : Measurable X) {s θ : ℝ}
    (h : OsBound μ (X ∘ Φ) s θ) : OsBound (μ.map Φ) X s θ := by
  obtain ⟨-, hs, hθ, hint⟩ := h
  refine ⟨hX, hs, hθ, ?_⟩
  rw [lintegral_map (by fun_prop) hΦ]
  exact hint

/-- **Reduction of (5.20) to single tests.** A measurable random distribution `W` with the
white-noise law and an `O₂` majorant `M` with `|W(f)| ≤ M` almost surely for each test `f` of the
unit ball with `‖f‖_{W^{α,1}} ≤ 1` gives the joint law of `SmoothUnitBallSobolevMajorant`. -/
theorem smoothUnitBall_of_sample {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {α : ℝ≥0}
    {W : Ω → NoiseSample d} {M : Ω → ℝ} (hW : Measurable W) {θ : ℝ}
    (hlaw : IsWhiteNoiseLaw (μ.map W)) (hM : OsBound μ M 2 θ)
    (hb : ∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
      smoothSobolevOneNorm α f ≤ 1 → ∀ᵐ ω ∂μ, |W ω f| ≤ M ω) :
    ∃ C : ℝ, 0 < C ∧ ∃ P : Measure (NoiseSample d × ℝ), IsWhiteNoiseLaw (P.map Prod.fst) ∧
      OsBound P Prod.snd 2 C ∧ ∀ᵐ w ∂P, ∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
        smoothSobolevOneNorm α f ≤ 1 → |w.1 f| ≤ w.2 := by
  classical
  have hΦ : Measurable fun ω => (W ω, M ω) := hW.prodMk hM.1
  let K : TopologicalSpace.Compacts (Vec d) :=
    ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1⟩
  have hKΩ : (K : Set (Vec d)) ⊆ (⊤ : TopologicalSpace.Opens (Vec d)) := fun _ _ => trivial
  let ι := TestFunction.ofSupportedInCLM ℝ (n := (⊤ : ℕ∞)) (F := ℝ) hKΩ
  let s : Set (ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K) :=
    {g | tsupport (ι g : Vec d → ℝ) ⊆ ball 0 1 ∧ smoothSobolevOneNorm α (ι g) ≤ 1}
  obtain ⟨D, hDs, hDc, hD⟩ := exists_countable_seq_dense K s
  let T : Set (NoiseSample d × ℝ) := ⋂ g ∈ D, {w | |w.1 (ι g)| ≤ w.2}
  have hT : MeasurableSet T := MeasurableSet.biInter hDc fun g _ =>
    measurableSet_le ((measurable_noiseSample_eval (ι g)).comp measurable_fst).abs measurable_snd
  refine ⟨θ, hM.2.2.1, μ.map fun ω => (W ω, M ω), ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    exact hlaw
  · exact OsBound.map_of_comp hΦ measurable_snd hM
  · have hae : ∀ᵐ ω ∂μ, (W ω, M ω) ∈ T := by
      have h := (ae_ball_iff hDc).2 fun g hg => hb (ι g) (hDs hg).1 (hDs hg).2
      filter_upwards [h] with ω hω
      exact Set.mem_iInter₂.2 hω
    filter_upwards [(ae_map_iff hΦ.aemeasurable hT).2 hae] with w hw f hf hfn
    have hsupp : Function.support (f : Vec d → ℝ) ⊆ K := fun x hx => by
      have h1 : euclideanNorm (x - 0) < 1 := hf (subset_tsupport _ hx)
      rw [sub_zero] at h1
      change x ∈ Metric.closedBall (0 : Vec d) 1
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (sup_norm_le_euclideanNorm x).trans h1.le
    let g : ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K :=
      ContDiffMapSupportedIn.of_support_subset f.contDiff hsupp
    have hg : ι g = f := TestFunction.ext fun x => rfl
    obtain ⟨u, huD, hu⟩ := hD g ⟨by rw [hg]; exact hf, by rw [hg]; exact hfn⟩
    have hlim : Tendsto (fun k => |w.1 (ι (u k))|) atTop (𝓝 |w.1 (ι g)|) :=
      ((continuous_abs.comp (w.1.continuous.comp ι.continuous)).tendsto g).comp hu
    rw [← hg]
    exact le_of_tendsto' hlim fun k => Set.mem_iInter₂.1 hw (u k) (huD k)

/-! ## The finite Gaussian sums `W_N(f)` -/

/-- Sums over finite sets that eventually contain every index of a nonzero term converge to the
unconditional sum. -/
theorem tendsto_sum_of_eventually_mem {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    {g : ι → M} {A : M} (hg : HasSum g A) (F : ℕ → Finset ι)
    (hF : ∀ i, g i ≠ 0 → ∀ᶠ N in atTop, i ∈ F N) :
    Tendsto (fun N => ∑ i ∈ F N, g i) atTop (𝓝 A) := by
  classical
  have h : Tendsto (fun s : Finset ι => ∑ i ∈ s, g i) atTop (𝓝 A) := hg
  rw [Filter.tendsto_atTop'] at h ⊢
  intro U hU
  obtain ⟨t, ht⟩ := h U hU
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_all_finset (t.filter fun i => g i ≠ 0)).2 fun i hi =>
      hF i (Finset.mem_filter.1 hi).2)
  refine ⟨N₀, fun N hN => ?_⟩
  show ∑ i ∈ F N, g i ∈ U
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := t)) fun i hi hni => ?_]
  · exact ht _ Finset.subset_union_right
  · by_contra hne
    exact hni (hN₀ N hN i (Finset.mem_filter.2
      ⟨(Finset.mem_union.1 hi).resolve_left hni, hne⟩))

/-- Distinct cells and positions give distinct Haar indices. -/
theorem eq_of_add_two_pow_smul_eq {n : ℕ} {p p' z z' : Fin d → ℤ}
    (hp : p ∈ unitCubeHaarPositions d n) (hp' : p' ∈ unitCubeHaarPositions d n)
    (h : p + (2 ^ n : ℤ) • z = p' + (2 ^ n : ℤ) • z') : z = z' ∧ p = p' := by
  obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨q', -, rfl⟩ := Finset.mem_map.mp hp'
  have hP : (0 : ℤ) < 2 ^ n := by positivity
  have hb : ∀ (r : Fin d → Fin (2 ^ n)) i, (0 : ℤ) ≤ unitCubeHaarPosition d n r i ∧
      unitCubeHaarPosition d n r i < 2 ^ n := fun r i => by
    show (0 : ℤ) ≤ ((r i : ℕ) : ℤ) ∧ ((r i : ℕ) : ℤ) < 2 ^ n
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (r i).isLt⟩
  have hz : ∀ i, z i = z' i := fun i => by
    have hi := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    obtain ⟨h1, h2⟩ := hb q i
    obtain ⟨h3, h4⟩ := hb q' i
    rcases lt_trichotomy (z i) (z' i) with hlt | heq | hgt
    · have hlt' : z i + 1 ≤ z' i := hlt
      nlinarith [mul_le_mul_of_nonneg_left hlt' hP.le]
    · exact heq
    · have hgt' : z' i + 1 ≤ z i := hgt
      nlinarith [mul_le_mul_of_nonneg_left hgt' hP.le]
  have hzz : z = z' := funext hz
  subst hzz
  exact ⟨rfl, add_right_cancel h⟩

/-- The Haar coefficient `⟨b_i, f⟩` of a test. -/
def haarCoeff (f : NoiseTest d) (i : DyadicHaarGlobalIndex d) : ℝ :=
  ⟪dyadicHaarGlobalFamily d i, testL2 f⟫

/-- The level-zero index of the cell `z`. -/
def haarCellIndex (d : ℕ) (z : Fin d → ℤ) : DyadicHaarGlobalIndex d := Sum.inl z

theorem haarCoeff_inl (f : NoiseTest d) (z : Fin d → ℤ) :
    haarCoeff f (haarCellIndex d z) = ∫ x in dyadicCell 0 z, f x := by
  unfold haarCoeff
  rw [inner_dyadicHaarGlobalFamily_testL2]
  have hv : Real.sqrt (volume.real (dyadicCell (0 : ℤ) z)) = 1 := by
    rw [measureReal_def, volume_dyadicCell]
    simp
  have h := coeFn_smul_dyadicCellIndicator (0 : ℤ) z 1
  rw [hv, one_mul, one_smul] at h
  rw [← integral_indicator (measurableSet_dyadicCell 0 z)]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  change dyadicCellIndicator 0 z x * f x = _
  rw [hx]
  by_cases hxz : x ∈ dyadicCell 0 z <;> simp [hxz]

theorem haarCoeff_inr (f : NoiseTest d) (n : ℕ) (q : Fin d → ℤ)
    (m : {m : Fin d → Fin 2 // m ≠ 0}) :
    haarCoeff f (Sum.inr (n, q, m)) = ∫ x, dyadicHaar (n : ℤ) q m.1 x * f x :=
  inner_dyadicHaarGlobalFamily_testL2 _ f

/-- The index of the Haar function of level `n`, position `p` and mask `m` in the cell `z`. -/
def haarDetailIndex (d : ℕ)
    (t : Σ _ : ℕ, (Fin d → ℤ) × (Fin d → ℤ) × {m : Fin d → Fin 2 // m ≠ 0}) :
    DyadicHaarGlobalIndex d :=
  Sum.inr (t.1, t.2.2.1 + (2 ^ t.1 : ℤ) • t.2.1, t.2.2.2)

/-- The Haar indices of the pairing `W_N(f)` for tests supported in `{‖x‖ ≤ R}`. -/
def haarIndexSet (d : ℕ) (R : ℝ) (N : ℕ) : Finset (DyadicHaarGlobalIndex d) := by
  classical
  exact (cellBox R).image (haarCellIndex d) ∪
    ((Finset.range N).sigma fun n => cellBox R ×ˢ (unitCubeHaarPositions d n ×ˢ
      (Finset.univ : Finset {m : Fin d → Fin 2 // m ≠ 0}))).image (haarDetailIndex d)

/-- **`W_N(f)` is a finite Gaussian sum** with the Haar coefficients of `f`. -/
theorem globalHaarPairing_eq_sum_haarCoeff (N : ℕ) (ξ : DyadicHaarGlobalIndex d → ℝ)
    {f : NoiseTest d} {R : ℝ} (hR : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) :
    globalHaarPairing d N ξ f = ∑ i ∈ haarIndexSet d R N, haarCoeff f i * ξ i := by
  classical
  rw [globalHaarPairing_eq_sum hR, haarIndexSet, Finset.sum_union]
  · rw [Finset.sum_image (g := haarCellIndex d) fun _ _ _ _ h => Sum.inl_injective h,
      Finset.sum_image (g := haarDetailIndex d)]
    · rw [Finset.sum_sigma]
      simp_rw [Finset.sum_product]
      rw [Finset.sum_comm (s := Finset.range N), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [cellHaarPairing, haarCoeff_inl]
      have hb : (ξ ∘ dyadicHaarShift d z) (unitCubeHaarBaseIndex d) = ξ (haarCellIndex d z) := by
        show ξ (Sum.inl (0 + z)) = ξ (Sum.inl z)
        rw [zero_add]
      rw [hb, mul_comm (ξ (haarCellIndex d z))]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [integral_cellHaarInitial_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun m _ => ?_
      simp only [haarDetailIndex]
      rw [haarCoeff_inr, mul_comm]
    · rintro ⟨n, z, p, m⟩ ht ⟨n', z', p', m'⟩ ht' h
      have h' : (n, p + (2 ^ n : ℤ) • z, m) = (n', p' + (2 ^ n' : ℤ) • z', m') :=
        Sum.inr.inj h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, hq, rfl⟩ := h'
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_product, Set.mem_prod,
        Finset.mem_coe] at ht ht'
      obtain ⟨rfl, rfl⟩ := eq_of_add_two_pow_smul_eq ht.2.2.1 ht'.2.2.1 hq
      rfl
  · rw [Finset.disjoint_left]
    rintro i hi hi'
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hi'
    exact Sum.inr_ne_inl ht

/-- Every Haar index with a nonzero coefficient eventually enters the index sets. -/
theorem eventually_mem_haarIndexSet {f : NoiseTest d} {R : ℝ} (hR : ∀ x, f x ≠ 0 → ‖x‖ ≤ R)
    (i : DyadicHaarGlobalIndex d) (hi : haarCoeff f i ≠ 0) :
    ∀ᶠ N in atTop, i ∈ haarIndexSet d R N := by
  classical
  rcases i with z | ⟨n, q, m⟩
  · have hz : z ∈ cellBox R := by
      by_contra hz
      exact hi ((haarCoeff_inl f z).trans
        (setIntegral_eq_zero_of_forall_eq_zero (eq_zero_on_cell_of_notMem_cellBox hR hz)))
    refine Eventually.of_forall fun N => ?_
    rw [haarIndexSet]
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
  · have hP : (0 : ℤ) < 2 ^ n := by positivity
    set z : Fin d → ℤ := fun j => q j / 2 ^ n
    set p : Fin d → ℤ := fun j => q j % 2 ^ n
    have hq : q = p + (2 ^ n : ℤ) • z := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, z]
      exact (Int.emod_add_mul_ediv (q j) (2 ^ n)).symm
    have hp : p ∈ unitCubeHaarPositions d n := by
      have hlt : ∀ j, (q j % 2 ^ n).toNat < 2 ^ n := fun j => by
        have h0 := Int.emod_nonneg (q j) hP.ne'
        have h1 := Int.emod_lt_of_pos (q j) hP
        have h2 : (((q j % 2 ^ n).toNat : ℕ) : ℤ) < ((2 ^ n : ℕ) : ℤ) := by
          rw [Int.toNat_of_nonneg h0]
          push_cast
          exact h1
        exact_mod_cast h2
      refine Finset.mem_map.2 ⟨fun j => ⟨(q j % 2 ^ n).toNat, hlt j⟩, Finset.mem_univ _, ?_⟩
      funext j
      exact Int.toNat_of_nonneg (Int.emod_nonneg (q j) hP.ne')
    have hz : z ∈ cellBox R := by
      by_contra hz
      refine hi ((haarCoeff_inr f n q m).trans ?_)
      have hf0 := eq_zero_on_cell_of_notMem_cellBox hR hz
      refine integral_eq_zero_of_ae ?_
      filter_upwards [dyadicHaar_ae_eq_zero_off_cell (n : ℤ) q m.1] with x hx
      by_cases hxc : x ∈ dyadicCell 0 z
      · simp [hf0 x hxc]
      · have hxq : x ∉ dyadicCell (n : ℤ) q := fun h =>
          hxc (dyadicCell_unitCubeHaarPositions_subset n hp z (hq ▸ h))
        simp [hx hxq]
    refine Filter.eventually_atTop.2 ⟨n + 1, fun N hN => ?_⟩
    rw [haarIndexSet]
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨n, z, p, m⟩, ?_, by
      simp only [haarDetailIndex]; rw [← hq]⟩)
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨by omega, hz, hp⟩

/-! ## The law of `W(f)` -/

theorem norm_cexp_I_mul_ofReal (r x : ℝ) :
    ‖Complex.exp (Complex.I * r * (x : ℂ))‖ = 1 := by
  rw [show Complex.I * (r : ℂ) * (x : ℂ) = ((r * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- **The law of `W(f)`** (Proposition 5.14, Step 1): `W(f)` is a centred Gaussian with variance
`‖f‖²_{L²}`. -/
theorem integral_cexp_globalWhiteNoise (hd : 0 < d) (f : NoiseTest d) (r : ℝ) :
    ∫ ξ, Complex.exp (Complex.I * r * (globalWhiteNoise d ξ f : ℂ))
        ∂gaussSeq (DyadicHaarGlobalIndex d) =
      Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * ∫ y : Fin d → ℝ, (f y) ^ 2) : ℂ) := by
  have hdd : (d : ℝ) / 2 < ((d : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_natCast]
    exact half_lt_self (Nat.cast_pos.mpr hd)
  obtain ⟨C, -, h⟩ := globalWhiteNoise_ae hd hdd
  obtain ⟨R, -, hR⟩ := exists_norm_le_of_mem_tsupport f
  have hR' : ∀ x, f x ≠ 0 → ‖x‖ ≤ R := fun x hx => hR x (subset_tsupport _ hx)
  set F := haarIndexSet d R
  set c := haarCoeff f
  have hexp : ∀ N, ∫ ξ, Complex.exp (Complex.I * r * (globalHaarPairing d N ξ f : ℂ))
      ∂gaussSeq (DyadicHaarGlobalIndex d) =
      Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * ∑ i ∈ F N, c i ^ 2 : ℝ) : ℂ) := fun N => by
    simp_rw [globalHaarPairing_eq_sum_haarCoeff N _ hR']
    exact integral_cexp_finsum (F N) c r
  have hmeas : ∀ N, Measurable fun ξ => globalHaarPairing d N ξ f := fun N => by
    simp_rw [globalHaarPairing_eq_sum_haarCoeff N _ hR']
    exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _
  have hcont : Continuous fun t : ℝ => Complex.exp (Complex.I * r * (t : ℂ)) := by fun_prop
  have h1 := tendsto_integral_of_dominated_convergence (μ := gaussSeq (DyadicHaarGlobalIndex d))
    (F := fun N ξ => Complex.exp (Complex.I * r * (globalHaarPairing d N ξ f : ℂ)))
    (f := fun ξ => Complex.exp (Complex.I * r * (globalWhiteNoise d ξ f : ℂ))) (fun _ => 1)
    (fun N => (hcont.comp_aestronglyMeasurable (hmeas N).aestronglyMeasurable))
    (integrable_const 1)
    (fun N => Eventually.of_forall fun ξ => (norm_cexp_I_mul_ofReal r _).le)
    (h.mono fun ξ hξ => (hcont.tendsto _).comp (hξ.1 f))
  simp_rw [hexp] at h1
  have hc : HasSum (fun i => c i ^ 2) (∫ y, f y ^ 2) := hasSum_inner_dyadicHaarGlobalFamily_sq f
  have h2 := tendsto_sum_of_eventually_mem hc F fun i hi =>
    eventually_mem_haarIndexSet hR' i fun h0 => hi (by rw [show c i = 0 from h0]; ring)
  have h3 : Tendsto (fun N => Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * ∑ i ∈ F N, c i ^ 2 : ℝ) : ℂ))
      atTop (𝓝 (Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * ∫ y, f y ^ 2 : ℝ) : ℂ))) :=
    ((by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * t : ℝ) : ℂ)).tendsto _).comp h2
  have hA : Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * ∫ y, f y ^ 2 : ℝ) : ℂ) =
      Complex.exp (((-(1 / 2 : ℝ)) * r ^ 2 * ∫ y : Fin d → ℝ, (f y) ^ 2) : ℂ) := by
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg]
  rw [hA] at h3
  exact tendsto_nhds_unique h1 h3

/-! ## Proposition 5.14 -/

/-- **Proposition 5.14 for `d ≥ 1`.** -/
theorem smoothUnitBallSobolevMajorant_of_pos (hd : 0 < d) (α : ℝ) (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∃ P : Measure (NoiseSample d × ℝ), IsWhiteNoiseLaw (P.map Prod.fst) ∧
        OsBound P Prod.snd 2 C ∧
        ∀ᵐ w ∂P, ∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
          smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
            |w.1 f| ≤ w.2 := by
  set α' : ℝ≥0 := ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩
  have hα0 : 0 < α := lt_of_le_of_lt (by positivity) hα
  obtain ⟨W, hW, hWae⟩ := exists_measurable_noiseSample hd
  obtain ⟨C₁, hC₁, h⟩ := globalWhiteNoise_ae hd (α := α') hα
  set μ := gaussSeq (DyadicHaarGlobalIndex d)
  let S : (DyadicHaarGlobalIndex d → ℝ) → ℝ := fun ξ =>
    ∑ z ∈ cellBox (1 : ℝ), unitCubeWhiteNoiseMajorant d α (ξ ∘ dyadicHaarShift d z)
  have hS0 : ∀ ξ, 0 ≤ S ξ := fun ξ => Finset.sum_nonneg fun z _ => add_nonneg (abs_nonneg _)
    (tsum_nonneg fun n => unitCubeHeatHaarTimeIntegralMajorant_nonneg d n hα0 _)
  choose θ hθ using fun z : Fin d → ℤ => osBound_unitCubeWhiteNoiseMajorant_comp_shift hd hα z
  have h0 : (0 : Fin d → ℤ) ∈ cellBox (1 : ℝ) := by
    rw [cellBox, Finset.mem_Icc]
    exact ⟨fun _ => by simp, fun _ => by simp⟩
  have hSos : OsBound μ S 2 (∑ z ∈ cellBox (1 : ℝ), θ z) :=
    osBound_finset_sum _ ⟨0, h0⟩ one_le_two fun z _ => hθ z
  have hlaw : IsWhiteNoiseLaw (μ.map W) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance, fun f r => ?_⟩
    rw [integral_map hW.aemeasurable
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * r * (t : ℂ))
        ).comp_aestronglyMeasurable (measurable_noiseSample_eval f).aestronglyMeasurable),
      ← integral_cexp_globalWhiteNoise hd f r]
    refine integral_congr_ae ?_
    filter_upwards [hWae] with ξ hξ
    rw [hξ f]
  refine smoothUnitBall_of_sample μ (α := α') hW hlaw (hSos.const_mul hC₁) fun f hf hfn => ?_
  filter_upwards [hWae, h] with ξ h1 h2
  have hsupp : ∀ y ∈ tsupport (f : Vec d → ℝ), ‖y‖ ≤ 1 := fun y hy => by
    have hy1 : euclideanNorm (y - 0) < 1 := hf hy
    rw [sub_zero] at hy1
    exact (sup_norm_le_euclideanNorm y).trans hy1.le
  have hfin : smoothSobolevOneNorm α' f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hfn
  have h1' : (smoothSobolevOneNorm α' f).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hfn
  rw [h1 f]
  calc |globalWhiteNoise d ξ f| ≤ C₁ * S ξ * (smoothSobolevOneNorm α' f).toReal :=
        h2.2.2 f hsupp hfin
    _ ≤ C₁ * S ξ * 1 := mul_le_mul_of_nonneg_left h1' (mul_nonneg hC₁.le (hS0 ξ))
    _ = C₁ * S ξ := mul_one _

/-- The Dirac mass at the point of `ℝ⁰`, as a distribution. -/
def diracZero : NoiseSample 0 :=
  (BoundedContinuousFunction.evalCLM ℝ (0 : Fin 0 → ℝ)).comp
    (TestFunction.toBoundedContinuousFunctionCLM ℝ)

theorem diracZero_apply (f : NoiseTest 0) : diracZero f = f 0 := rfl

theorem integral_sq_fin_zero (f : NoiseTest 0) : ∫ y : Fin 0 → ℝ, (f y) ^ 2 = f 0 ^ 2 := by
  rw [volume_pi, Measure.pi_of_empty, integral_dirac]
  congr 2
  exact Subsingleton.elim _ _

/-- **Proposition 5.14 for `d = 0`**: the white noise on a point is `ξ₀ δ₀` with `ξ₀` a standard
Gaussian, and `|ξ₀|` is the majorant. -/
theorem smoothUnitBallSobolevMajorant_zero (α : ℝ) (hα : ((0 : ℕ) : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧
      ∃ P : Measure (NoiseSample 0 × ℝ), IsWhiteNoiseLaw (P.map Prod.fst) ∧
        OsBound P Prod.snd 2 C ∧
        ∀ᵐ w ∂P, ∀ f : NoiseTest 0, tsupport (f : Vec 0 → ℝ) ⊆ ball 0 1 →
          smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ ((0 : ℕ) : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
            |w.1 f| ≤ w.2 := by
  set μ := gaussSeq (DyadicHaarGlobalIndex 0)
  set i₀ : DyadicHaarGlobalIndex 0 := Sum.inl 0
  let W : (DyadicHaarGlobalIndex 0 → ℝ) → NoiseSample 0 := fun ξ => ξ i₀ • diracZero
  have hWf : ∀ f ξ, W ξ f = ξ i₀ * f 0 := fun f ξ => rfl
  have hW : Measurable W := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap W (noiseSigma 0) ≤ _
    rw [noiseSigma, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro f
    rw [MeasurableSpace.comap_comp]
    have hm : Measurable fun ξ => W ξ f := by
      simp only [hWf]
      exact (measurable_pi_apply i₀).mul_const _
    exact hm.comap_le
  have hlaw : IsWhiteNoiseLaw (μ.map W) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance, fun f r => ?_⟩
    rw [integral_map hW.aemeasurable
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * r * (t : ℂ))
        ).comp_aestronglyMeasurable (measurable_noiseSample_eval f).aestronglyMeasurable),
      integral_sq_fin_zero]
    have h := integral_cexp_finsum {i₀} (fun _ => f 0) r
    simp only [Finset.sum_singleton, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg] at h ⊢
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only
    rw [hWf, Complex.ofReal_mul, mul_comm ((ξ i₀ : ℝ) : ℂ)]
  have hM := osBound_abs_gaussian_of_variance_le (P := μ) (measurable_pi_apply i₀) (v := 1)
    ⟨(measurable_pi_apply _).aemeasurable, map_dyadicHaarGaussian_coord 0 _⟩ one_pos
    (by norm_num)
  refine smoothUnitBall_of_sample μ hW hlaw hM fun f _ hfn => Eventually.of_forall fun ξ => ?_
  rw [hWf, abs_mul]
  have hf0 : |f 0| ≤ 1 := by
    have h1 := (eLpNorm_one_le_smoothSobolevOneNorm _ f).trans hfn
    rw [eLpNorm_one_eq_lintegral_enorm f.continuous.aestronglyMeasurable, volume_pi,
      Measure.pi_of_empty, lintegral_dirac,
      Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_one] at h1
    rwa [show (isEmptyElim : Fin 0 → ℝ) = 0 from Subsingleton.elim _ _] at h1
  exact mul_le_of_le_one_right (abs_nonneg _) hf0

/-- **Proposition 5.14** with the estimate (5.20): `SmoothUnitBallSobolevMajorant`. -/
theorem smoothUnitBallSobolevMajorant : SmoothUnitBallSobolevMajorant := by
  intro d α hα
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact smoothUnitBallSobolevMajorant_zero α hα
  · exact smoothUnitBallSobolevMajorant_of_pos hd α hα

end QSH.WhiteNoise
