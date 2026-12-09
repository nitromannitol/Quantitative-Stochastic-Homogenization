import QuantitativeStochasticHomogenization.AppE.CauchyDirichletLions
import QuantitativeStochasticHomogenization.Ch06.Sec04.DualProblem
import QuantitativeStochasticHomogenization.AppB.C11FlatteningH01

/-!
# The Cauchy–Dirichlet problem on `(s, T) × U`: the slices lie in `H¹₀(U)`

Library lemmas (no book statement) for the existence input of Lemma E.8, Step 1 (AKM.txt
30656–30667). A pair `(u, u₀)` in the closure of the joint graph over the tests of `U`
(`CauchyDirichletLions.lean`) has, for almost every time `t`, its value slice in `H¹₀(U)` with
weak gradient the gradient slice (`domainClosure_ae_sliceH01`). The proof: a sequence of tests of
`U` converges to `u` in `L²` of the slab together with the spatial gradients; along a subsequence
with summable squared distances, Tonelli gives slicewise convergence for almost every `t`; each
slice of a test is `C¹` with compact support in `U`, hence in `H¹₀(U)` (`H01_of_contDiff_one`,
by mollification), and `H¹₀(U)` is closed under these limits (`H01_of_tendsto_L2`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH.CauchyDirichlet

open PDE.Parabolic.Lions

variable {d : ℕ}

/-- A `C¹` function with compact support in an open set `U` of finite measure lies in `H¹₀(U)`,
with its classical gradient. -/
theorem H01_of_contDiff_one {U : Set (Vec d)} (hU : IsOpen U) (hUf : volume U ≠ ⊤)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    H01 U χ (gradient χ) := by
  have hex : ∀ n : ℕ, ∃ ζ : Vec d → ℝ, IsSpatialTest U ζ ∧
      ∫ x in U, (ζ x - χ x) ^ 2 ≤ 1 / ((n : ℝ) + 1) ∧
      ∫ x in U, euclideanSq (gradient ζ x - gradient χ x) ≤ 1 / ((n : ℝ) + 1) :=
    fun n => exists_isSpatialTest_near_of_contDiff_one hU hχ hc hχU (by positivity)
  choose ζ hζ h1 h2 using hex
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hgc : Continuous (gradient χ) :=
    continuous_pi fun _ => (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgs : HasCompactSupport (gradient χ) :=
    hc.mono' fun x hx => by
      by_contra hxs
      apply hx
      have h : fderiv ℝ χ x = 0 := fderiv_of_notMem_tsupport ℝ hxs
      funext l
      simp [gradient, coordinateDerivative, h]
  refine H01_of_tendsto_L2 hUf (fun n => (hζ n).h01)
    (hχ.continuous.memLp_of_hasCompactSupport hc) (hgc.memLp_of_hasCompactSupport hgs)
    (squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) h1 hlim)
    (squeeze_zero (fun n => integral_nonneg fun x => QSH.MaximumPrinciple.euclideanSq_nonneg_mp _) h2 hlim)

/-- The spatial gradient of a time slice of a `C¹` space-time function. -/
theorem gradient_slice {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (t : ℝ) (x : Vec d) :
    gradient (fun y => ψ (y, t)) x = PDE.parSpaceGrad ψ (x, t) := by
  have h1 := (hψ.differentiable (by simp) (x, t)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Vec d => ((y, t) : Vec d × ℝ))
      ((ContinuousLinearMap.id ℝ (Vec d)).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  funext i
  change fderiv ℝ (ψ ∘ fun y : Vec d => (y, t)) x (unitVector i) = _
  rw [(h1.comp x h2).fderiv]
  simp [PDE.parSpaceGrad, unitVector, PDE.basisVec]

/-- The squared distance of a test jet to a value-gradient pair. -/
theorem norm_sq_jFun_sub (ψ : Vec d × ℝ → ℝ) (w : WithLp 2 (ℝ × PDE.HilbertVec d))
    (z : Vec d × ℝ) :
    ‖cauchyJFun ψ z - w‖ ^ 2 =
      (ψ z - w.fst) ^ 2 + euclideanSq (PDE.parSpaceGrad ψ z - w.snd.toVec) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp [cauchyJFun, euclideanSq, dot, sq, WithLp.sub_fst, WithLp.sub_snd]

/-- The pointwise squared distance of the jet of a test `ψ` to the pair `u`. -/
def jetDist {s T : ℝ} (u : CauchyX d s T) (ψ : Vec d × ℝ → ℝ) (z : Vec d × ℝ) : ℝ :=
  (ψ z - cauchyJointValue u z) ^ 2 +
    euclideanSq (PDE.parSpaceGrad ψ z - cauchyJointGradient u z)

/-- The jet distance is a.e. the squared pointwise norm of `J ψ - u`. -/
theorem jetDist_ae_eq {s T : ℝ} (u : CauchyX d s T) (ψ : CauchyTestSpace d s T) :
    (fun z => ENNReal.ofReal (jetDist u (ψ : Vec d × ℝ → ℝ) z)) =ᵐ[slabMeasure d s T]
      fun z => ENNReal.ofReal (inner ℝ ((cauchyJ ψ - u) z) ((cauchyJ ψ - u) z)) := by
  have hJ : (cauchyJ ψ : Vec d × ℝ → WithLp 2 (ℝ × PDE.HilbertVec d)) =ᵐ[slabMeasure d s T]
      fun z => cauchyJFun (ψ : Vec d × ℝ → ℝ) z := by
    rw [cauchyJ_apply]
    exact (cauchyJFun_memLp ψ).coeFn_toLp
  filter_upwards [Lp.coeFn_sub (cauchyJ ψ) u, hJ] with z h1 h2
  rw [real_inner_self_eq_norm_sq, h1, Pi.sub_apply, h2, norm_sq_jFun_sub]
  rfl

/-- **Tonelli for the jet distance**: its slab integral is the squared `L²` distance. -/
theorem lintegral_jetDist {s T : ℝ} (u : CauchyX d s T) (ψ : CauchyTestSpace d s T) :
    AEMeasurable (fun z => ENNReal.ofReal (jetDist u (ψ : Vec d × ℝ → ℝ) z))
        (slabMeasure d s T) ∧
      ∫⁻ z, ENNReal.ofReal (jetDist u (ψ : Vec d × ℝ → ℝ) z) ∂slabMeasure d s T =
        ENNReal.ofReal (‖cauchyJ ψ - u‖ ^ 2) := by
  have hint := L2.integrable_inner (𝕜 := ℝ) (cauchyJ ψ - u) (cauchyJ ψ - u)
  refine ⟨hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal.congr (jetDist_ae_eq u ψ).symm,
    ?_⟩
  rw [lintegral_congr_ae (jetDist_ae_eq u ψ), ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun z => real_inner_self_nonneg), ← L2.inner_def,
    real_inner_self_eq_norm_sq]

/-- The slab measure is the product of `volume` in space and `volume` on `[s, T]` in time. -/
theorem slabMeasure_eq_prod (s T : ℝ) :
    slabMeasure d s T = (volume : Measure (Vec d)).prod (volume.restrict (Icc s T)) := by
  rw [slabMeasure, PDE.Parabolic.Energy.volume_restrict_prod, Measure.restrict_univ]

/-- Tonelli on the slab, time outside. -/
theorem lintegral_slab_eq {s T : ℝ} (f : Vec d × ℝ → ℝ≥0∞)
    (hf : AEMeasurable f (slabMeasure d s T)) :
    ∫⁻ z, f z ∂slabMeasure d s T = ∫⁻ t in Icc s T, ∫⁻ x, f (x, t) := by
  rw [slabMeasure_eq_prod] at hf ⊢
  exact lintegral_prod_symm f hf

/-- The time slices of an a.e. measurable function on the slab have a.e. measurable spatial
lintegrals. -/
theorem aemeasurable_slab_slice {s T : ℝ} (f : Vec d × ℝ → ℝ≥0∞)
    (hf : AEMeasurable f (slabMeasure d s T)) :
    AEMeasurable (fun t => ∫⁻ x, f (x, t)) (volume.restrict (Icc s T)) := by
  rw [slabMeasure_eq_prod] at hf
  exact hf.lintegral_prod_left'

/-- The jet distance is nonnegative. -/
theorem jetDist_nonneg {s T : ℝ} (u : CauchyX d s T) (ψ : Vec d × ℝ → ℝ) (z : Vec d × ℝ) :
    0 ≤ jetDist u ψ z :=
  add_nonneg (sq_nonneg _) (QSH.MaximumPrinciple.euclideanSq_nonneg_mp _)

/-- **The slices of a pair in the closure over the tests of `U` lie in `H¹₀(U)`** for almost
every time, with weak gradient the gradient slice. -/
theorem domainClosure_ae_sliceH01 {U : Set (Vec d)} (hU : IsOpen U) (hUf : volume U ≠ ⊤)
    {s T : ℝ} {u : CauchyX d s T} {u₀ : CauchyY d}
    (h : WithLp.toLp 2 (u, u₀) ∈ (LinearMap.range (domainTraceMap U s T)).topologicalClosure) :
    ∀ᵐ t ∂(volume.restrict (Icc s T)),
      H01 U (fun x => cauchyJointValue u (x, t)) (fun x => cauchyJointGradient u (x, t)) := by
  -- a sequence of tests of `U` converging in the graph norm
  have h' : WithLp.toLp 2 (u, u₀) ∈
      closure (LinearMap.range (domainTraceMap U s T) : Set (WithLp 2 (CauchyX d s T × CauchyY d))) := by
    rw [← Submodule.topologicalClosure_coe]
    exact h
  obtain ⟨p, hp, hplim⟩ := mem_closure_iff_seq_limit.1 h'
  choose φ hφ using fun n => LinearMap.mem_range.1 (hp n)
  have hJ : Tendsto (fun n => cauchyJ (d := d) (s := s) (T := T) (φ n : CauchyTestSpace d s T))
      atTop (𝓝 u) := by
    have h1 := ((WithLp.fstL 2 ℝ (CauchyX d s T) (CauchyY d)).continuous.tendsto _).comp hplim
    have h2 : (WithLp.fstL 2 ℝ (CauchyX d s T) (CauchyY d)) ∘ p =
        fun n => cauchyJ (d := d) (s := s) (T := T) (φ n : CauchyTestSpace d s T) := by
      funext n
      rw [Function.comp_apply, ← hφ n, domainTraceMap_apply]
      rfl
    rw [h2] at h1
    simpa using h1
  have hJ0 : Tendsto (fun n => ‖cauchyJ (d := d) (s := s) (T := T)
      (φ n : CauchyTestSpace d s T) - u‖ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hJ).pow 2
  -- a subsequence with summable squared distances
  have hsub : ∀ k : ℕ, ∃ n, ‖cauchyJ (d := d) (s := s) (T := T)
      (φ n : CauchyTestSpace d s T) - u‖ ^ 2 < (1 / 2 : ℝ) ^ k :=
    fun k => (hJ0.eventually (gt_mem_nhds (by positivity))).exists
  choose N hN using hsub
  let ψ : ℕ → CauchyTestSpace d s T := fun k => (φ (N k) : CauchyTestSpace d s T)
  -- Tonelli
  let H : ℕ → ℝ → ℝ≥0∞ := fun k t =>
    ∫⁻ x, ENNReal.ofReal (jetDist u (ψ k : Vec d × ℝ → ℝ) (x, t))
  have hHm : ∀ k, AEMeasurable (H k) (volume.restrict (Icc s T)) := fun k =>
    aemeasurable_slab_slice _ (lintegral_jetDist u (ψ k)).1
  have hHint : ∀ k, ∫⁻ t, H k t ∂(volume.restrict (Icc s T)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
    fun k => by
      have he := lintegral_slab_eq _ (lintegral_jetDist u (ψ k)).1
      rw [(lintegral_jetDist u (ψ k)).2] at he
      change _ = ∫⁻ t, H k t ∂(volume.restrict (Icc s T)) at he
      rw [← he]
      exact ENNReal.ofReal_le_ofReal (hN k).le
  have hsum : ∫⁻ t, ∑' k, H k t ∂(volume.restrict (Icc s T)) ≠ ⊤ := by
    rw [lintegral_tsum hHm]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hHint)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  have hfin := ae_lt_top' (AEMeasurable.tsum hHm) hsum
  -- the slices of `u` are in `L²`
  have hv := PDE.Parabolic.Energy.ae_slice_memLp (d := d) (K1 := (univ : Set (Vec d)))
    (J := Icc s T) (g := cauchyJointValue u) MeasurableSet.univ (cauchyJointValue_memLp u)
  have hg : ∀ᵐ t ∂(volume.restrict (Icc s T)), ∀ i : Fin d,
      MemLp (univ.indicator fun y => cauchyJointGradient u (y, t) i) 2 volume :=
    ae_all_iff.2 fun i => PDE.Parabolic.Energy.ae_slice_memLp (d := d)
      (K1 := (univ : Set (Vec d))) (J := Icc s T) (g := fun z => cauchyJointGradient u z i)
      MeasurableSet.univ (cauchyJointGradient_memLp u i)
  filter_upwards [hfin, hv, hg] with t ht htv htg
  simp only [indicator_univ] at htv htg
  have hgt : MemLp (fun x => cauchyJointGradient u (x, t)) 2 volume := MemLp.of_eval htg
  have hHfin : ∀ k, H k t ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top ht.ne (ENNReal.le_tsum (f := fun k => H k t) k)
  have hH0 : Tendsto (fun k => (H k t).toReal) atTop (𝓝 0) := by
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne)
    rw [ENNReal.toReal_zero] at h2
    exact h2
  -- the slices of the tests
  let χ : ℕ → Vec d → ℝ := fun k y => (ψ k : Vec d × ℝ → ℝ) (y, t)
  have hχc : ∀ k, ContDiff ℝ 1 (χ k) := fun k =>
    (ψ k).property.1.comp (contDiff_id.prodMk contDiff_const)
  have hχs : ∀ k, HasCompactSupport (χ k) ∧ tsupport (χ k) ⊆ U := fun k => by
    obtain ⟨K, hK, hKU, hzero⟩ := (φ (N k)).property
    have hsupp : Function.support (χ k) ⊆ K := fun y hy => by
      by_contra hyK
      exact hy (hzero (y, t) hyK)
    exact ⟨HasCompactSupport.of_support_subset_isCompact hK hsupp,
      (closure_minimal hsupp hK.isClosed).trans hKU⟩
  have hχH01 : ∀ k, H01 U (χ k) (gradient (χ k)) := fun k =>
    H01_of_contDiff_one hU hUf (hχc k) (hχs k).1 (hχs k).2
  have hgrad : ∀ k x, gradient (χ k) x = PDE.parSpaceGrad (ψ k : Vec d × ℝ → ℝ) (x, t) :=
    fun k x => gradient_slice (ψ k).property.1 t x
  -- the integrals over `U` are bounded by the slice distances
  have hbound : ∀ k (F : Vec d → ℝ), AEStronglyMeasurable F volume → (∀ x, 0 ≤ F x) →
      (∀ x, F x ≤ jetDist u (ψ k : Vec d × ℝ → ℝ) (x, t)) →
      ∫ x in U, F x ≤ (H k t).toReal := fun k F hFm hF0 hF => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0) hFm.restrict]
    refine ENNReal.toReal_mono (hHfin k) ((setLIntegral_le_lintegral U _).trans ?_)
    exact lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hF x)
  refine H01_of_tendsto_L2 hUf hχH01 (htv.restrict U) (hgt.restrict U) ?_ ?_
  · refine squeeze_zero (fun k => integral_nonneg fun x => sq_nonneg _) (fun k => ?_) hH0
    refine hbound k _ ?_ (fun x => sq_nonneg _) (fun x => ?_)
    · exact (((hχc k).continuous.aestronglyMeasurable).sub htv.aestronglyMeasurable).pow 2
    · exact le_add_of_nonneg_right (QSH.MaximumPrinciple.euclideanSq_nonneg_mp _)
  · refine squeeze_zero (fun k => integral_nonneg fun x => QSH.MaximumPrinciple.euclideanSq_nonneg_mp _) (fun k => ?_) hH0
    refine hbound k _ ?_ (fun x => QSH.MaximumPrinciple.euclideanSq_nonneg_mp _) (fun x => ?_)
    · have hgc : Continuous (gradient (χ k)) := by
        have : gradient (χ k) = fun x => PDE.parSpaceGrad (ψ k : Vec d × ℝ → ℝ) (x, t) :=
          funext (hgrad k)
        rw [this]
        exact (PDE.Parabolic.Lions.continuous_parSpaceGrad (ψ k).property.1).comp
          (continuous_id.prodMk continuous_const)
      exact QSH.MaximumPrinciple.continuous_euclideanSq.comp_aestronglyMeasurable
        (hgc.aestronglyMeasurable.sub hgt.aestronglyMeasurable)
    · rw [hgrad k x]
      exact le_add_of_nonneg_left (sq_nonneg _)

/-- **The energy slices lie in `H¹₀(U)`**: the rescaled fields `e^{t-s} u` of the undamped equation,
for almost every time. -/
theorem domainClosure_ae_energySliceH01 {U : Set (Vec d)} (hU : IsOpen U) (hUf : volume U ≠ ⊤)
    {s T : ℝ} {u : CauchyX d s T} {u₀ : CauchyY d}
    (h : WithLp.toLp 2 (u, u₀) ∈ (LinearMap.range (domainTraceMap U s T)).topologicalClosure) :
    ∀ᵐ t ∂(volume.restrict (Icc s T)),
      H01 U (fun x => cauchyEnergyValue u (x, t)) (fun x => cauchyEnergyGradient u (x, t)) := by
  filter_upwards [domainClosure_ae_sliceH01 hU hUf h] with t ht
  refine (ht.linearCombination ht (Real.exp (t - s)) 0).congr (fun x => ?_) (fun x => ?_)
  · simp [cauchyEnergyValue, cauchyWeight, cauchyJointValue]
  · ext i
    simp [cauchyEnergyGradient, cauchyWeight, cauchyJointGradient]

end QSH.CauchyDirichlet
