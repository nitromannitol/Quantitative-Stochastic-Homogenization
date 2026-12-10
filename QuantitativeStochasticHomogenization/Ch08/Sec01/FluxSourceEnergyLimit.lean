import QuantitativeStochasticHomogenization.Ch08.Sec01.FluxSourceEnergyData

/-!
# The abstract energy identity with a scalar source: integration by parts and the limit

Armstrong–Kuusi–Mourrat, Section 8.6, the energy inequality (8.88) in the proof of Lemma 8.25:
the second half of the argument of `FluxSourceEnergyData.lean`, following the library's
`Energy/IBP`, `Energy/Mollified`, `Energy/Limit` and `Energy/Integrable`.

* `ibp_slice`: at a fixed time, `∫_K φ² v D̂_a = -∫_K Ĝ_a · ∇(φ² v)` (the flux term only);
* `energy_mollified`: the mollified energy identity
  `½ ∫_K φ(t)² v_a(t)² - ½ ∫_K φ(s)² v_a(s)² = ∫ φ ∂ₜφ v_a² - ∫ Ĝ_a · ∇(φ² v_a) + ∫ φ² v_a F̂_a`;
* `energy_identity`: the limit `a → 0`,
  `½ ∫_K φ(t)² u(t)² - ½ ∫_K φ(s)² u(s)² = ∫ u² φ ∂ₜφ - ∫ G · ∇(φ² u) + ∫ φ² u f`,
  the integrals being over `K × (s, t]`; the source term converges as a product of two
  `L²`-convergent mollifications (`tendsto_H3`).
-/

open MeasureTheory Set Filter Topology Metric
open PDE (Vec basisVec parTimeDeriv parSpaceGrad wholeSpaceMollify)
open PDE.Parabolic.Energy

noncomputable section

namespace QSH

variable {d : ℕ}

namespace FluxSourceData

variable (D : FluxSourceData d)

/-! ### Integration by parts in `x` at fixed time (as `Energy/IBP`) -/

theorem mem_cthickening_two {a : ℝ} (haδ : a ≤ D.δ0) {x y : Vec d} (hy : y ∈ D.K1)
    (hxy : ‖x - y‖ ≤ a) : x ∈ cthickening (2 * D.δ0) D.K := by
  have hy' : y ∈ ⋃ p ∈ D.K, closedBall p D.δ0 := by
    rw [← D.hK.cthickening_eq_biUnion_closedBall D.hδ0.le]; exact hy
  simp only [mem_iUnion] at hy'
  obtain ⟨p, hp, hyp⟩ := hy'
  refine mem_cthickening_of_dist_le x p (2 * D.δ0) D.K hp ?_
  calc dist x p ≤ dist x y + dist y p := dist_triangle _ _ _
    _ ≤ a + D.δ0 := add_le_add (by rwa [dist_eq_norm]) (by simpa using hyp)
    _ ≤ 2 * D.δ0 := by linarith

theorem v_eq_zero_of_far {a : ℝ} (ha : 0 < a) (haδ : a ≤ D.δ0) {x : Vec d}
    (hx : x ∉ cthickening (2 * D.δ0) D.K) (τ : ℝ) : D.v a (x, τ) = 0 := by
  unfold v mollT
  refine moll_eq_zero ha fun y hy => ?_
  have : y ∉ D.K1 := fun hyK => hx (D.mem_cthickening_two haδ hyK hy)
  simp [this]

theorem g_vanishes {a : ℝ} (ha : 0 < a) (haδ : a ≤ D.δ0) {τ : ℝ} (hτ : τ ∈ Icc D.s D.t)
    {x : Vec d} (hx : x ∉ D.K) : D.φ (x, τ) ^ 2 * D.v a (x, τ) = 0 := by
  by_cases h2 : x ∈ cthickening (2 * D.δ0) D.K
  · rw [D.hφK x τ hτ h2 hx]; simp
  · rw [D.v_eq_zero_of_far ha haδ h2]; simp

theorem fderiv_phi_slice (σ : ℝ) (x : Vec d) (i : Fin d) :
    fderiv ℝ (fun x => D.φ (x, σ)) x (basisVec i) = parSpaceGrad D.φ (x, σ) i := by
  have h1 : HasFDerivAt D.φ (fderiv ℝ D.φ (x, σ)) (x, σ) :=
    ((D.hφ.differentiable (by simp)) (x, σ)).hasFDerivAt
  have h2 : HasFDerivAt (fun x : Vec d => ((x, σ) : Vec d × ℝ))
      (ContinuousLinearMap.inl ℝ (Vec d) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const σ x)
  have h3 : fderiv ℝ (fun x : Vec d => D.φ (x, σ)) x =
      fderiv ℝ D.φ (x, σ) ∘L ContinuousLinearMap.inl ℝ (Vec d) ℝ := (h1.comp x h2).fderiv
  rw [h3]
  rfl

theorem contDiff_phi_slice (σ : ℝ) : ContDiff ℝ 1 fun x : Vec d => D.φ (x, σ) :=
  D.hφ.comp (contDiff_id.prodMk contDiff_const)

theorem fderiv_v_apply {a : ℝ} (ha : 0 < a) {σ : ℝ} (hσ : σ ∈ Icc D.s D.t) {x : Vec d}
    (i : Fin d)
    (hDu : ∫ y in D.K1, fderiv ℝ (kern a) (x - y) (basisVec i) * D.u (y, σ) =
      ∫ y in D.K1, kern a (x - y) * D.Du (y, σ) i) :
    fderiv ℝ (fun x => D.v a (x, σ)) x (basisVec i) =
      mollT a D.K1 (fun z => D.Du z i) (x, σ) := by
  have h1 : fderiv ℝ (wholeSpaceMollify a (D.K1.indicator fun y => D.u (y, σ))) x (basisVec i) =
      ∫ y, fderiv ℝ (kern a) (x - y) (basisVec i) * (D.K1.indicator fun y => D.u (y, σ)) y :=
    moll_fderiv_apply ha ((D.slice_memLp hσ).locallyIntegrable (by norm_num)) x (basisVec i)
  have h2 : ∫ y, fderiv ℝ (kern a) (x - y) (basisVec i) *
      (D.K1.indicator fun y => D.u (y, σ)) y =
      ∫ y in D.K1, fderiv ℝ (kern a) (x - y) (basisVec i) * D.u (y, σ) := by
    rw [← integral_indicator D.K1_measurable]
    congr 1; funext y
    by_cases hy : y ∈ D.K1 <;> simp [hy]
  have h3 : mollT a D.K1 (fun z => D.Du z i) (x, σ) =
      ∫ y in D.K1, kern a (x - y) * D.Du (y, σ) i := by
    rw [mollT_eq, ← integral_indicator D.K1_measurable]
    congr 1; funext y
    by_cases hy : y ∈ D.K1 <;> simp [hy]
  change fderiv ℝ (wholeSpaceMollify a (D.K1.indicator fun y => D.u (y, σ))) x (basisVec i) = _
  rw [h1, h2, hDu, h3]

theorem fderiv_g_apply {a : ℝ} (ha : 0 < a) {σ : ℝ} (hσ : σ ∈ Icc D.s D.t) (x e : Vec d) :
    fderiv ℝ (fun x => D.φ (x, σ) ^ 2 * D.v a (x, σ)) x e =
      D.φ (x, σ) ^ 2 * fderiv ℝ (fun x => D.v a (x, σ)) x e +
        2 * D.φ (x, σ) * D.v a (x, σ) * fderiv ℝ (fun x => D.φ (x, σ)) x e := by
  have hφd : HasFDerivAt (fun x => D.φ (x, σ)) (fderiv ℝ (fun x => D.φ (x, σ)) x) x :=
    (((D.contDiff_phi_slice σ).differentiable (by simp)) x).hasFDerivAt
  have hvd : HasFDerivAt (fun x => D.v a (x, σ)) (fderiv ℝ (fun x => D.v a (x, σ)) x) x :=
    ((((D.v_contDiff ha hσ).of_le (by exact_mod_cast le_top) :
      ContDiff ℝ 1 fun x => D.v a (x, σ)).differentiable (by simp)) x).hasFDerivAt
  have := (hφd.pow 2).mul hvd
  rw [show (fun x => D.φ (x, σ) ^ 2 * D.v a (x, σ)) =
      ((fun x => D.φ (x, σ) ^ 2) * fun x => D.v a (x, σ)) from rfl, this.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Integration by parts of the flux term `φ² v D̂` at a fixed time. -/
theorem ibp_slice {a : ℝ} (ha : 0 < a) (haδ : a ≤ D.δ0) {σ : ℝ} (hσ : σ ∈ Icc D.s D.t)
    (hGσ : ∀ i, Integrable (fun y => D.G (y, σ) i) (volume.restrict D.K1))
    (hDu : ∀ x ∈ D.K, ∀ i, ∫ y in D.K1, fderiv ℝ (kern a) (x - y) (basisVec i) * D.u (y, σ) =
      ∫ y in D.K1, kern a (x - y) * D.Du (y, σ) i) :
    ∫ x in D.K, D.H2 a (x, σ) =
      -∫ x in D.K, ∑ i, mollT a D.K1 (fun z => D.G z i) (x, σ) *
        (D.φ (x, σ) ^ 2 * mollT a D.K1 (fun z => D.Du z i) (x, σ) +
          2 * D.φ (x, σ) * D.v a (x, σ) * parSpaceGrad D.φ (x, σ) i) := by
  set f : Fin d → Vec d → ℝ := fun i => D.K1.indicator fun y => D.G (y, σ) i with hf
  have hfint : ∀ i, Integrable (f i) volume := fun i =>
    (integrable_indicator_iff D.K1_measurable).2 (hGσ i)
  have hmG : ∀ i x, mollT a D.K1 (fun z => D.G z i) (x, σ) = wholeSpaceMollify a (f i) x :=
    fun i x => rfl
  set g : Vec d → ℝ := fun x => D.φ (x, σ) ^ 2 * D.v a (x, σ) with hg
  have hvC : ContDiff ℝ 1 (fun x => D.v a (x, σ)) :=
    (D.v_contDiff ha hσ).of_le (by exact_mod_cast le_top)
  have hgC : ContDiff ℝ 1 g := ((D.contDiff_phi_slice σ).pow 2).mul hvC
  have hgK : ∀ x, x ∉ D.K → g x = 0 := fun x hx => D.g_vanishes ha haδ hσ hx
  have hDh : ∀ x, D.Dh a x σ = ∑ i, fderiv ℝ (wholeSpaceMollify a (f i)) x (basisVec i) := by
    intro x
    unfold Dh
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [moll_fderiv_apply ha (hfint i).locallyIntegrable x (basisVec i),
        ← integral_indicator D.K1_measurable]
      congr 1; funext y
      by_cases hy : y ∈ D.K1 <;> simp [hf, hy, mul_comm]
    · intro i _
      obtain ⟨C, hC⟩ := kern_fderiv_bound (d := d) ha (basisVec i)
      refine Integrable.mul_bdd (hGσ i) (c := C) ?_ (Filter.Eventually.of_forall fun y => ?_)
      · exact ((kern_fderiv_continuous a (basisVec i)).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
      · simpa using hC (x - y)
  have hlocf : ∀ i, LocallyIntegrable (f i) volume := fun i => (hfint i).locallyIntegrable
  have hint := fun i => ibp_moll_integrable ha D.hK hgC hgK (hlocf i) (basisVec i)
  have hz1 : ∀ x, x ∉ D.K →
      (∑ i, g x * fderiv ℝ (wholeSpaceMollify a (f i)) x (basisVec i)) = 0 := by
    intro x hx
    rw [← Finset.mul_sum, hgK x hx, zero_mul]
  have e1 : ∫ x in D.K, D.H2 a (x, σ) =
      ∫ x, ∑ i, g x * fderiv ℝ (wholeSpaceMollify a (f i)) x (basisVec i) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz1]
    refine setIntegral_congr_fun D.K_measurable fun x _ => ?_
    simp only [H2, hDh, ← Finset.mul_sum, hg, mul_assoc]
  rw [e1, integral_finsetSum _ fun i _ => (hint i).1]
  have e2 : ∀ i, ∫ x, g x * fderiv ℝ (wholeSpaceMollify a (f i)) x (basisVec i) =
      -∫ x, fderiv ℝ g x (basisVec i) * wholeSpaceMollify a (f i) x :=
    fun i => ibp_moll ha D.hK hgC hgK (hlocf i) (basisVec i)
  simp only [e2]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => (hint i).2]
  congr 1
  have hz2 : ∀ x, x ∉ D.K →
      (∑ i, fderiv ℝ g x (basisVec i) * wholeSpaceMollify a (f i) x) = 0 := by
    intro x hx
    simp [fderiv_eq_zero_of_forall_compl D.hK.isClosed hgK hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  refine setIntegral_congr_fun D.K_measurable fun x hx => Finset.sum_congr rfl fun i _ => ?_
  have h1 := D.fderiv_g_apply ha hσ x (basisVec i)
  have h2 := D.fderiv_v_apply ha hσ (x := x) i (hDu x hx i)
  rw [D.fderiv_phi_slice σ x i] at h1
  rw [h2] at h1
  change fderiv ℝ (fun x => D.φ (x, σ) ^ 2 * D.v a (x, σ)) x (basisVec i) *
    wholeSpaceMollify a (f i) x = _
  rw [h1, ← hmG]
  ring

/-! ### The mollified energy identity (as `Energy/Mollified`) -/

/-- The flux integrand after integration by parts. -/
def S (a : ℝ) (z : Vec d × ℝ) : ℝ :=
  ∑ i, mollT a D.K1 (fun z => D.G z i) z *
    (D.φ z ^ 2 * mollT a D.K1 (fun z => D.Du z i) z + 2 * D.φ z * D.v a z * parSpaceGrad D.φ z i)

theorem memLp_mollG {a : ℝ} (ha : 0 < a) (i : Fin d) :
    MemLp (mollT a D.K1 fun z => D.G z i) 2 D.μP :=
  memLp_mollT D.K1_compact (D.hG2 i) ha

theorem memLp_mollDu {a : ℝ} (ha : 0 < a) (i : Fin d) :
    MemLp (mollT a D.K1 fun z => D.Du z i) 2 D.μP :=
  memLp_mollT D.K1_compact (D.hDu2 i) ha

theorem S_integrable {a : ℝ} (ha : 0 < a) : Integrable (D.S a) D.μP := by
  unfold S
  refine integrable_finsetSum _ fun i _ => ?_
  have hw1 : Continuous fun z : Vec d × ℝ => D.φ z ^ 2 := D.phi_continuous.pow 2
  have hw2 : Continuous fun z : Vec d × ℝ => 2 * D.φ z * parSpaceGrad D.φ z i :=
    (continuous_const.mul D.phi_continuous).mul (D.parSpaceGrad_continuous i)
  obtain ⟨M1, hM1⟩ := D.ae_bound_on_slab hw1
  obtain ⟨M2, hM2⟩ := D.ae_bound_on_slab hw2
  have h1 := integrable_weight_mul hw1.aestronglyMeasurable hM1
    (D.memLp_mollG ha i) (D.memLp_mollDu ha i)
  have h2 := integrable_weight_mul hw2.aestronglyMeasurable hM2
    (D.memLp_mollG ha i) (D.memLp_v ha)
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  ring

theorem ae_G_slice_integrable :
    ∀ᵐ σ ∂(volume.restrict (Ioc D.s D.t)), ∀ i, Integrable (fun y => D.G (y, σ) i)
      (volume.restrict D.K1) := by
  rw [ae_all_iff]
  intro i
  have h := D.integrableOn_G i
  unfold IntegrableOn at h
  rw [volume_restrict_prod] at h
  exact h.prod_left_ae

theorem integral_H2_eq {a : ℝ} (ha : 0 < a) (haδ : a ≤ D.δ0) :
    ∫ z, D.H2 a z ∂D.μP = -∫ z, D.S a z ∂D.μP := by
  have hH2 := D.H2_integrable ha haδ
  have hS := D.S_integrable ha
  rw [μP_eq] at hH2 hS ⊢
  rw [integral_prod_symm _ hH2, integral_prod_symm _ hS, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [D.ae_G_slice_integrable, D.hwg, ae_restrict_mem measurableSet_Ioc]
    with σ h1 h2 h3
  have := D.ibp_slice ha haδ ⟨h3.1.le, h3.2⟩ h1 (fun x hx i => h2 a ha haδ x hx i)
  simpa [S] using this

/-- The mollified energy identity with a source. -/
theorem energy_mollified {a : ℝ} (ha : 0 < a) (haδ : a ≤ D.δ0) :
    (1 / 2 : ℝ) * (∫ x in D.K, D.φ (x, D.t) ^ 2 * D.v a (x, D.t) ^ 2) -
        (1 / 2 : ℝ) * (∫ x in D.K, D.φ (x, D.s) ^ 2 * D.v a (x, D.s) ^ 2) =
      (∫ z, D.H1 a z ∂D.μP) - (∫ z, D.S a z ∂D.μP) + ∫ z, D.H3 a z ∂D.μP := by
  rw [D.energy_spacetime ha haδ, D.integral_H2_eq ha haδ]
  ring

/-! ### The limit `a → 0` (as `Energy/Limit`) -/

/-- The scale sequence `δ0 / (n + 1)`. -/
def aSeq (n : ℕ) : ℝ := D.δ0 / ((n : ℝ) + 1)

theorem aSeq_pos (n : ℕ) : 0 < D.aSeq n := by unfold aSeq; have := D.hδ0; positivity

theorem aSeq_le_δ0 (n : ℕ) : D.aSeq n ≤ D.δ0 := by
  unfold aSeq
  rw [div_le_iff₀ (by positivity)]
  nlinarith [D.hδ0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem aSeq_le_one (n : ℕ) : D.aSeq n ≤ 1 := (D.aSeq_le_δ0 n).trans D.hδ1

theorem aSeq_tendsto : Tendsto D.aSeq atTop (𝓝 0) := by
  unfold aSeq
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul D.δ0
  simpa [div_eq_mul_inv] using this

/-- Convergence of the slice-wise mollifications of an `L²` function on the slab. -/
theorem conv_mollT {g : Vec d × ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (D.K1 ×ˢ Ioc D.s D.t))) :
    MemLp g 2 D.μP ∧ (∀ n, MemLp (mollT (D.aSeq n) D.K1 g) 2 D.μP) ∧
      Tendsto (fun n => eLpNorm (mollT (D.aSeq n) D.K1 g - g) 2 D.μP) atTop (𝓝 0) := by
  have hg' : MemLp g 2 D.μP :=
    hg.mono_measure (Measure.restrict_mono (prod_mono D.K_subset_K1 subset_rfl) le_rfl)
  refine ⟨hg', fun n => memLp_mollT D.K1_compact hg (D.aSeq_pos n), ?_⟩
  refine tendsto_eLpNorm_sub_of_lintegral
    (fun n => aestronglyMeasurable_mollT D.K1_measurable D.K hg.aestronglyMeasurable _)
    hg'.aestronglyMeasurable ?_
  exact tendsto_lintegral_mollT D.K1_compact D.K_subset_K1 D.K_measurable hg D.aSeq_pos
    D.aSeq_le_one D.aSeq_tendsto

theorem tendsto_fixed_time {τ : ℝ} (hτ : τ ∈ Icc D.s D.t) :
    Tendsto (fun n => ∫ x in D.K, D.φ (x, τ) ^ 2 * D.v (D.aSeq n) (x, τ) ^ 2) atTop
      (𝓝 (∫ x in D.K, D.φ (x, τ) ^ 2 * D.u (x, τ) ^ 2)) := by
  set f := D.K1.indicator fun y => D.u (y, τ) with hf
  have hfL2 : MemLp f 2 volume := D.slice_memLp hτ
  have hφc : Continuous fun x => D.φ (x, τ) ^ 2 :=
    (D.phi_continuous.comp (continuous_id.prodMk continuous_const)).pow 2
  obtain ⟨M, hM⟩ := D.hK.exists_bound_of_continuousOn hφc.continuousOn
  have hMae : ∀ᵐ x ∂(volume.restrict D.K), |D.φ (x, τ) ^ 2| ≤ M :=
    (ae_restrict_iff' D.K_measurable).2 (Filter.Eventually.of_forall fun x hx => by
      simpa using hM x hx)
  have hG : ∀ n, MemLp (fun x => D.v (D.aSeq n) (x, τ)) 2 (volume.restrict D.K) := fun n =>
    (eLpNorm_moll_le (D.aSeq_pos n) hfL2).1.mono_measure Measure.restrict_le_self
  have hG0 : MemLp (fun x => D.u (x, τ)) 2 (volume.restrict D.K) :=
    (D.hus τ hτ).mono_measure (Measure.restrict_mono D.K_subset_K1 le_rfl)
  have hl : Tendsto (fun n => eLpNorm ((fun x => D.v (D.aSeq n) (x, τ)) - fun x => D.u (x, τ)) 2
      (volume.restrict D.K)) atTop (𝓝 0) := by
    have h1 := PDE.tendsto_eLpNorm_wholeSpaceMollify_sub (p := 2) (by norm_num) (by norm_num) hfL2
      D.aSeq_pos D.aSeq_le_one D.aSeq_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => bot_le)
      (fun n => ?_)
    have hae : ((fun x => D.v (D.aSeq n) (x, τ)) - fun x => D.u (x, τ)) =ᵐ[volume.restrict D.K]
        (wholeSpaceMollify (D.aSeq n) f - f) := by
      filter_upwards [ae_restrict_mem D.K_measurable] with x hx
      simp only [Pi.sub_apply]
      rw [hf, Set.indicator_of_mem (D.K_subset_K1 hx)]
      rfl
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have := tendsto_integral_weight_mul_of_L2 (hφc.aestronglyMeasurable) hMae hG hG hG0 hG0 hl hl
  have e1 : ∀ n, ∫ x, D.φ (x, τ) ^ 2 * D.v (D.aSeq n) (x, τ) * D.v (D.aSeq n) (x, τ)
        ∂(volume.restrict D.K) = ∫ x in D.K, D.φ (x, τ) ^ 2 * D.v (D.aSeq n) (x, τ) ^ 2 := by
    intro n
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    ring
  have e0 : ∫ x, D.φ (x, τ) ^ 2 * D.u (x, τ) * D.u (x, τ) ∂(volume.restrict D.K) =
      ∫ x in D.K, D.φ (x, τ) ^ 2 * D.u (x, τ) ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    ring
  rw [e0] at this
  exact this.congr e1

theorem tendsto_H1 :
    Tendsto (fun n => ∫ z, D.H1 (D.aSeq n) z ∂D.μP) atTop
      (𝓝 (∫ z, D.u z ^ 2 * D.φ z * parTimeDeriv D.φ z ∂D.μP)) := by
  obtain ⟨hu0, hun, hul⟩ := D.conv_mollT D.hu2
  have hw : Continuous fun z : Vec d × ℝ => D.φ z * parTimeDeriv D.φ z :=
    D.phi_continuous.mul D.parTimeDeriv_continuous
  obtain ⟨M, hM⟩ := D.ae_bound_on_slab hw
  have := tendsto_integral_weight_mul_of_L2 hw.aestronglyMeasurable hM
    (F := fun n => mollT (D.aSeq n) D.K1 D.u) (G := fun n => mollT (D.aSeq n) D.K1 D.u)
    hun hun hu0 hu0 hul hul
  have e1 : ∀ n, ∫ z, D.φ z * parTimeDeriv D.φ z * mollT (D.aSeq n) D.K1 D.u z *
      mollT (D.aSeq n) D.K1 D.u z ∂D.μP = ∫ z, D.H1 (D.aSeq n) z ∂D.μP := by
    intro n
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [H1, v]
    ring
  have e0 : ∫ z, D.φ z * parTimeDeriv D.φ z * D.u z * D.u z ∂D.μP =
      ∫ z, D.u z ^ 2 * D.φ z * parTimeDeriv D.φ z ∂D.μP := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    ring
  rw [e0] at this
  exact this.congr e1

theorem tendsto_S :
    Tendsto (fun n => ∫ z, D.S (D.aSeq n) z ∂D.μP) atTop
      (𝓝 (∫ z, ∑ i, D.G z i * (D.φ z ^ 2 * D.Du z i + 2 * D.φ z * D.u z * parSpaceGrad D.φ z i)
        ∂D.μP)) := by
  obtain ⟨hu0, hun, hul⟩ := D.conv_mollT D.hu2
  have hw1 : Continuous fun z : Vec d × ℝ => D.φ z ^ 2 := D.phi_continuous.pow 2
  have hw2 : ∀ i, Continuous fun z : Vec d × ℝ => 2 * D.φ z * parSpaceGrad D.φ z i := fun i =>
    (continuous_const.mul D.phi_continuous).mul (D.parSpaceGrad_continuous i)
  obtain ⟨M1, hM1⟩ := D.ae_bound_on_slab hw1
  have hM2 := fun i => (D.ae_bound_on_slab (hw2 i))
  choose M2 hM2 using hM2
  have L1 : ∀ i, Tendsto (fun n => ∫ z, D.φ z ^ 2 * mollT (D.aSeq n) D.K1 (fun z => D.G z i) z *
      mollT (D.aSeq n) D.K1 (fun z => D.Du z i) z ∂D.μP) atTop
      (𝓝 (∫ z, D.φ z ^ 2 * D.G z i * D.Du z i ∂D.μP)) := by
    intro i
    obtain ⟨hG0, hGn, hGl⟩ := D.conv_mollT (D.hG2 i)
    obtain ⟨hD0, hDn, hDl⟩ := D.conv_mollT (D.hDu2 i)
    exact tendsto_integral_weight_mul_of_L2 hw1.aestronglyMeasurable hM1 hGn hDn hG0 hD0 hGl hDl
  have L2 : ∀ i, Tendsto (fun n => ∫ z, (2 * D.φ z * parSpaceGrad D.φ z i) *
      mollT (D.aSeq n) D.K1 (fun z => D.G z i) z * mollT (D.aSeq n) D.K1 D.u z ∂D.μP) atTop
      (𝓝 (∫ z, (2 * D.φ z * parSpaceGrad D.φ z i) * D.G z i * D.u z ∂D.μP)) := by
    intro i
    obtain ⟨hG0, hGn, hGl⟩ := D.conv_mollT (D.hG2 i)
    exact tendsto_integral_weight_mul_of_L2 (hw2 i).aestronglyMeasurable (hM2 i) hGn hun hG0 hu0
      hGl hul
  have hsum := tendsto_finsetSum Finset.univ fun i _ => (L1 i).add (L2 i)
  have I1 : ∀ n i, Integrable (fun z => D.φ z ^ 2 * mollT (D.aSeq n) D.K1 (fun z => D.G z i) z *
      mollT (D.aSeq n) D.K1 (fun z => D.Du z i) z) D.μP := fun n i =>
    integrable_weight_mul hw1.aestronglyMeasurable hM1 (D.memLp_mollG (D.aSeq_pos n) i)
      (D.memLp_mollDu (D.aSeq_pos n) i)
  have I2 : ∀ n i, Integrable (fun z => (2 * D.φ z * parSpaceGrad D.φ z i) *
      mollT (D.aSeq n) D.K1 (fun z => D.G z i) z * mollT (D.aSeq n) D.K1 D.u z) D.μP :=
    fun n i => integrable_weight_mul (hw2 i).aestronglyMeasurable (hM2 i)
      (D.memLp_mollG (D.aSeq_pos n) i) (D.memLp_v (D.aSeq_pos n))
  have J1 : ∀ i, Integrable (fun z => D.φ z ^ 2 * D.G z i * D.Du z i) D.μP := fun i =>
    integrable_weight_mul hw1.aestronglyMeasurable hM1 (D.conv_mollT (D.hG2 i)).1
      (D.conv_mollT (D.hDu2 i)).1
  have J2 : ∀ i, Integrable (fun z => (2 * D.φ z * parSpaceGrad D.φ z i) * D.G z i * D.u z)
      D.μP :=
    fun i => integrable_weight_mul (hw2 i).aestronglyMeasurable (hM2 i)
      (D.conv_mollT (D.hG2 i)).1 hu0
  have e1 : ∀ n, ∫ z, D.S (D.aSeq n) z ∂D.μP =
      ∑ i, (∫ z, D.φ z ^ 2 * mollT (D.aSeq n) D.K1 (fun z => D.G z i) z *
        mollT (D.aSeq n) D.K1 (fun z => D.Du z i) z ∂D.μP +
      ∫ z, (2 * D.φ z * parSpaceGrad D.φ z i) *
        mollT (D.aSeq n) D.K1 (fun z => D.G z i) z * mollT (D.aSeq n) D.K1 D.u z ∂D.μP) := by
    intro n
    calc ∫ z, D.S (D.aSeq n) z ∂D.μP
        = ∫ z, ∑ i, (D.φ z ^ 2 * mollT (D.aSeq n) D.K1 (fun z => D.G z i) z *
            mollT (D.aSeq n) D.K1 (fun z => D.Du z i) z +
          (2 * D.φ z * parSpaceGrad D.φ z i) *
            mollT (D.aSeq n) D.K1 (fun z => D.G z i) z * mollT (D.aSeq n) D.K1 D.u z) ∂D.μP := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          simp only [S, v]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∫ z, (D.φ z ^ 2 * mollT (D.aSeq n) D.K1 (fun z => D.G z i) z *
            mollT (D.aSeq n) D.K1 (fun z => D.Du z i) z +
          (2 * D.φ z * parSpaceGrad D.φ z i) *
            mollT (D.aSeq n) D.K1 (fun z => D.G z i) z * mollT (D.aSeq n) D.K1 D.u z) ∂D.μP :=
          integral_finsetSum _ fun i _ => (I1 n i).add (I2 n i)
      _ = _ := Finset.sum_congr rfl fun i _ => integral_add (I1 n i) (I2 n i)
  have e0 : ∫ z, ∑ i, D.G z i * (D.φ z ^ 2 * D.Du z i + 2 * D.φ z * D.u z * parSpaceGrad D.φ z i)
        ∂D.μP =
      ∑ i, (∫ z, D.φ z ^ 2 * D.G z i * D.Du z i ∂D.μP +
        ∫ z, (2 * D.φ z * parSpaceGrad D.φ z i) * D.G z i * D.u z ∂D.μP) := by
    calc ∫ z, ∑ i, D.G z i * (D.φ z ^ 2 * D.Du z i + 2 * D.φ z * D.u z * parSpaceGrad D.φ z i)
          ∂D.μP
        = ∫ z, ∑ i, (D.φ z ^ 2 * D.G z i * D.Du z i +
            (2 * D.φ z * parSpaceGrad D.φ z i) * D.G z i * D.u z) ∂D.μP := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i, ∫ z, (D.φ z ^ 2 * D.G z i * D.Du z i +
            (2 * D.φ z * parSpaceGrad D.φ z i) * D.G z i * D.u z) ∂D.μP :=
          integral_finsetSum _ fun i _ => (J1 i).add (J2 i)
      _ = _ := Finset.sum_congr rfl fun i _ => integral_add (J1 i) (J2 i)
  rw [e0]
  exact hsum.congr fun n => (e1 n).symm

/-- The source term converges: `∫ φ² v_a F̂_a → ∫ φ² u f`. -/
theorem tendsto_H3 :
    Tendsto (fun n => ∫ z, D.H3 (D.aSeq n) z ∂D.μP) atTop
      (𝓝 (∫ z, D.φ z ^ 2 * D.u z * D.f z ∂D.μP)) := by
  obtain ⟨hu0, hun, hul⟩ := D.conv_mollT D.hu2
  obtain ⟨hf0, hfn, hfl⟩ := D.conv_mollT D.hf2
  have hw : Continuous fun z : Vec d × ℝ => D.φ z ^ 2 := D.phi_continuous.pow 2
  obtain ⟨M, hM⟩ := D.ae_bound_on_slab hw
  have := tendsto_integral_weight_mul_of_L2 hw.aestronglyMeasurable hM
    (F := fun n => mollT (D.aSeq n) D.K1 D.u) (G := fun n => mollT (D.aSeq n) D.K1 D.f)
    hun hfn hu0 hf0 hul hfl
  refine this.congr fun n => integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [H3, v, D.Df_eq_mollT]

/-! ### Integrability of the limit integrands (as `Energy/Integrable`) -/

theorem memLp_u : MemLp D.u 2 D.μP := (D.conv_mollT D.hu2).1

theorem memLp_Du (i : Fin d) : MemLp (fun z => D.Du z i) 2 D.μP :=
  (D.conv_mollT (D.hDu2 i)).1

theorem memLp_G (i : Fin d) : MemLp (fun z => D.G z i) 2 D.μP := (D.conv_mollT (D.hG2 i)).1

theorem memLp_f : MemLp D.f 2 D.μP := (D.conv_mollT D.hf2).1

theorem integrable_A :
    Integrable (fun z => D.u z ^ 2 * D.φ z * parTimeDeriv D.φ z) D.μP := by
  have hw : Continuous fun z : Vec d × ℝ => D.φ z * parTimeDeriv D.φ z :=
    D.phi_continuous.mul D.parTimeDeriv_continuous
  obtain ⟨M, hM⟩ := D.ae_bound_on_slab hw
  have := (D.memLp_u.integrable_sq).bdd_mul hw.aestronglyMeasurable (c := M)
    (hM.mono fun z hz => by simpa [Real.norm_eq_abs] using hz)
  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
  ring

theorem integrable_B :
    Integrable (fun z => ∑ i, D.G z i *
      (D.φ z ^ 2 * D.Du z i + 2 * D.φ z * D.u z * parSpaceGrad D.φ z i)) D.μP := by
  refine integrable_finsetSum _ fun i _ => ?_
  have hw1 : Continuous fun z : Vec d × ℝ => D.φ z ^ 2 := D.phi_continuous.pow 2
  have hw2 : Continuous fun z : Vec d × ℝ => 2 * D.φ z * parSpaceGrad D.φ z i :=
    (continuous_const.mul D.phi_continuous).mul (D.parSpaceGrad_continuous i)
  obtain ⟨M1, hM1⟩ := D.ae_bound_on_slab hw1
  obtain ⟨M2, hM2⟩ := D.ae_bound_on_slab hw2
  have h1 := integrable_weight_mul hw1.aestronglyMeasurable hM1 (D.memLp_G i) (D.memLp_Du i)
  have h2 := integrable_weight_mul hw2.aestronglyMeasurable hM2 (D.memLp_G i) D.memLp_u
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  ring

theorem integrable_C : Integrable (fun z => D.φ z ^ 2 * D.u z * D.f z) D.μP := by
  have hw : Continuous fun z : Vec d × ℝ => D.φ z ^ 2 := D.phi_continuous.pow 2
  obtain ⟨M, hM⟩ := D.ae_bound_on_slab hw
  exact integrable_weight_mul hw.aestronglyMeasurable hM D.memLp_u D.memLp_f

/-- **The abstract energy identity with a source**: for the data of `∂ₜu = ∇·G + f`,
`½ ∫_K φ(t)² u(t)² - ½ ∫_K φ(s)² u(s)² = ∫ u² φ ∂ₜφ - ∫ G · ∇(φ² u) + ∫ φ² u f`,
the space-time integrals being over `K × (s, t]`. -/
theorem energy_identity :
    (1 / 2 : ℝ) * (∫ x in D.K, D.φ (x, D.t) ^ 2 * D.u (x, D.t) ^ 2) -
        (1 / 2 : ℝ) * (∫ x in D.K, D.φ (x, D.s) ^ 2 * D.u (x, D.s) ^ 2) =
      (∫ z, D.u z ^ 2 * D.φ z * parTimeDeriv D.φ z ∂D.μP) -
        (∫ z, ∑ i, D.G z i * (D.φ z ^ 2 * D.Du z i + 2 * D.φ z * D.u z * parSpaceGrad D.φ z i)
          ∂D.μP) + ∫ z, D.φ z ^ 2 * D.u z * D.f z ∂D.μP := by
  have ht : D.t ∈ Icc D.s D.t := ⟨D.hst.le, le_rfl⟩
  have hs : D.s ∈ Icc D.s D.t := ⟨le_rfl, D.hst.le⟩
  have hL := ((D.tendsto_fixed_time ht).const_mul (1 / 2 : ℝ)).sub
    ((D.tendsto_fixed_time hs).const_mul (1 / 2 : ℝ))
  have hR := (D.tendsto_H1.sub D.tendsto_S).add D.tendsto_H3
  refine tendsto_nhds_unique (hL.congr fun n => ?_) hR
  exact (D.energy_mollified (D.aSeq_pos n) (D.aSeq_le_δ0 n)).symm ▸ rfl

end FluxSourceData

end QSH
