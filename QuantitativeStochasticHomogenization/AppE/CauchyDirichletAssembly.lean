import QuantitativeStochasticHomogenization.AppE.CauchyDirichletRepresentative
import PDEFoundation.Analysis.Newtonian.WeakType.MollifyScalar
import PDEFoundation.Measure.ProbabilityConvolutionLp

/-!
# The Cauchy–Dirichlet problem on `U`: the solution as an energy function

Library lemmas (no book statement) for the existence input of Lemma E.8, Step 1 (AKM.txt
30656–30667), end of card 3 of the route of `AppE/CauchyDirichletMollified.lean`: the every-time
representative of `AppE/CauchyDirichletRepresentative.lean` is a `PDE.ParH1Function U (Icc s T)`
solving the homogeneous equation weakly in `U × (s, T)`, with slices in `H¹₀(U)` at almost every
time.

* `continuousOn_setIntegral_mul_of_isL2c`: a field whose pairings with the `C¹` tests of `U` are
  continuous in time, and which is bounded in `L²` on compacts uniformly in time, has continuous
  pairings with every compactly supported `L²` function of `U` (the tests are dense: mollification
  of the `L²` function, `PDE.tendsto_eLpNorm_wholeSpaceMollify_sub`).
* `pdeHasWeakGradientOn_of_hasWeakGradient`: the book's weak gradient is the library's.
* `exists_domain_parH1_solution`: the assembly.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH.CauchyDirichlet

open PDE.Parabolic.Lions
open PDE (ParCoeffField IsParabolicCoeff)
open PDE.Parabolic.Energy (kern mollT)

variable {d : ℕ}

/-- The book's weak gradient is the weak gradient of the library (`C^∞` tests suffice). -/
theorem pdeHasWeakGradientOn_of_hasWeakGradient {U : Set (Vec d)} {u : Vec d → ℝ}
    {g : Vec d → Vec d} (h : HasWeakGradient U u g) : PDE.HasWeakGradientOn U u g := by
  intro i φ hφ hc hs
  simpa only [coordinateDerivative, unitVector, PDE.basisVec] using (h i).2.2 φ ⟨hφ, hc, hs⟩

/-- The mollification of a function vanishing outside `K` vanishes outside `cthickening a K`. -/
theorem support_wholeSpaceMollify_subset_cthickening {ψ : Vec d → ℝ} {K : Set (Vec d)}
    (hψ0 : ∀ x, x ∉ K → ψ x = 0) {a : ℝ} (ha : 0 < a) :
    Function.support (PDE.wholeSpaceMollify a ψ) ⊆ cthickening a K := by
  intro x hx
  by_contra hxn
  apply hx
  refine PDE.NewtonWeakType.wholeSpaceMollify_eq_zero ha fun t ht => hψ0 _ fun hxt => hxn ?_
  refine mem_cthickening_of_dist_le x (x - t) a K hxt ?_
  rw [dist_eq_norm]
  simpa using ht

/-- **Weak continuity for compactly supported `L²` tests**: if the pairings of `v(·, t)` with the
`C¹` tests of `U` are continuous on `[s, T]`, and `v(·, t)` is bounded in `L²` on every compact of
`U` uniformly in `t ∈ [s, T]`, then `t ↦ ∫_U v(·, t) ψ` is continuous on `[s, T]` for every `ψ ∈ L²`
of `U` vanishing outside a compact of `U`. -/
theorem continuousOn_setIntegral_mul_of_isL2c {U : Set (Vec d)} (hU : IsOpen U) {s T : ℝ}
    {v : Vec d × ℝ → ℝ}
    (hc : ∀ φ : Vec d → ℝ, IsDomainTest U φ →
      ContinuousOn (fun t => ∫ x, v (x, t) * φ x) (Icc s T))
    (hL2 : ∀ K : Set (Vec d), IsCompact K → K ⊆ U → ∀ t ∈ Icc s T,
      MemLp (fun x => v (x, t)) 2 (volume.restrict K))
    (hbd : ∀ K : Set (Vec d), IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc s T,
      (eLpNorm (fun x => v (x, t)) 2 (volume.restrict K)).toReal ≤ C)
    {ψ : Vec d → ℝ} (hψ : PDE.IsL2c U ψ) :
    ContinuousOn (fun t => ∫ x in U, v (x, t) * ψ x) (Icc s T) := by
  obtain ⟨hψ2, K, hK, hKU, hψ0⟩ := hψ
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set K' := cthickening δ K with hK'def
  have hK' : IsCompact K' := hK.cthickening
  have hK'm : MeasurableSet K' := isClosed_cthickening.measurableSet
  obtain ⟨C, hC0, hC⟩ := hbd K' hK' hδU
  -- `ψ` is a global `L²` function
  have hψU : U.indicator ψ = ψ := by
    refine indicator_eq_self.2 fun x hx => ?_
    by_contra hxU
    exact hx (hψ0 x fun hxK => hxU (hKU hxK))
  have hψg : MemLp ψ 2 (volume : Measure (Vec d)) := by
    rw [← hψU]
    exact (memLp_indicator_iff_restrict hU.measurableSet).2 hψ2
  -- the mollified tests
  set a : ℝ := min δ 1 with hadef
  have ha : 0 < a := lt_min hδ one_pos
  set ε : ℕ → ℝ := fun n => a * (1 / ((n : ℝ) + 1)) with hεdef
  have hε : ∀ n, 0 < ε n := fun n => mul_pos ha (by positivity)
  have hεa : ∀ n, ε n ≤ a := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    simpa [hεdef] using mul_le_mul_of_nonneg_left h1 ha.le
  have hε1 : ∀ n, ε n ≤ 1 := fun n => (hεa n).trans (min_le_right _ _)
  have hεδ : ∀ n, ε n ≤ δ := fun n => (hεa n).trans (min_le_left _ _)
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul a
    simpa [hεdef] using h
  set φ : ℕ → Vec d → ℝ := fun n => PDE.wholeSpaceMollify (ε n) ψ with hφdef
  have hφsupp : ∀ n, tsupport (φ n) ⊆ K' := fun n =>
    (closure_minimal (support_wholeSpaceMollify_subset_cthickening hψ0 (hε n))
      isClosed_cthickening).trans (cthickening_mono (hεδ n) K)
  have hφtest : ∀ n, IsDomainTest U (φ n) := by
    intro n
    have hcd := (PDE.contDiff_memLp_convolution_scaledConvexApproxKernel
      (PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)) (hε n)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hψg).1
    refine ⟨hcd.of_le (by exact_mod_cast le_top), ?_, (hφsupp n).trans hδU⟩
    exact HasCompactSupport.of_support_subset_isCompact hK' (subset_tsupport _ |>.trans (hφsupp n))
  have hφL2 : ∀ n, MemLp (φ n) 2 (volume : Measure (Vec d)) := fun n => (hφtest n).memLp
  have hconv := PDE.tendsto_eLpNorm_wholeSpaceMollify_sub (p := 2) (by norm_num) (by norm_num)
    hψg hε hε1 hε0
  -- the pairings on `K'`
  have hzero : ∀ n x, x ∉ K' → φ n x = 0 := fun n x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφsupp n h)
  have hψK' : ∀ x, x ∉ K' → ψ x = 0 := fun x hx =>
    hψ0 x fun hxK => hx (self_subset_cthickening K hxK)
  have hdiff : ∀ n, ∀ t ∈ Icc s T,
      |(∫ x in U, v (x, t) * ψ x) - ∫ x, v (x, t) * φ n x| ≤
        C * (eLpNorm (φ n - ψ) 2 volume).toReal := by
    intro n t ht
    have e1 : (∫ x in U, v (x, t) * ψ x) = ∫ x in K', v (x, t) * ψ x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hδU
        fun x hx => by rw [hψK' x hx.2, mul_zero]
    have e2 : (∫ x, v (x, t) * φ n x) = ∫ x in K', v (x, t) * φ n x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hzero n x hx, mul_zero]).symm
    have hvK := hL2 K' hK' hδU t ht
    have hψr : MemLp ψ 2 (volume.restrict K') := hψg.restrict K'
    have hφr : MemLp (φ n) 2 (volume.restrict K') := (hφL2 n).restrict K'
    have hI1 : Integrable (fun x => v (x, t) * ψ x) (volume.restrict K') :=
      hvK.integrable_mul hψr
    have hI2 : Integrable (fun x => v (x, t) * φ n x) (volume.restrict K') :=
      hvK.integrable_mul hφr
    rw [e1, e2, ← integral_sub hI1 hI2]
    have e3 : (fun x => v (x, t) * ψ x - v (x, t) * φ n x) =
        fun x => v (x, t) * (ψ - φ n) x := by
      funext x
      simp only [Pi.sub_apply]
      ring
    rw [e3]
    refine (PDE.abs_integral_mul_le_eLpNorm_two hvK (hψr.sub hφr)).trans ?_
    refine mul_le_mul (hC t ht) ?_ ENNReal.toReal_nonneg hC0
    have h1 : eLpNorm (ψ - φ n) 2 (volume.restrict K') ≤ eLpNorm (φ n - ψ) 2 volume := by
      rw [← eLpNorm_neg, neg_sub]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    exact ENNReal.toReal_mono ((hφL2 n).sub hψg).eLpNorm_ne_top h1
  -- uniform convergence
  have hunif : TendstoUniformlyOn (fun n t => ∫ x, v (x, t) * φ n x)
      (fun t => ∫ x in U, v (x, t) * ψ x) atTop (Icc s T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have hreal : Tendsto (fun n => (eLpNorm (φ n - ψ) 2 volume).toReal) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
      simpa [Function.comp_def, hφdef] using this
    filter_upwards [(tendsto_order.1 (hreal.const_mul C)).2 η (by simpa using hη)] with n hn t ht
    rw [Real.dist_eq]
    exact (hdiff n t ht).trans_lt hn
  exact hunif.continuousOn (Frequently.of_forall fun n => hc _ (hφtest n))

/-- A weak gradient in `U` is unchanged by modifications on null subsets of `U` (copy of
`HasWeakGradient.congr_ae` of `AppB/W2pBasic.lean`). -/
theorem hasWeakGradient_congr_ae {U : Set (Vec d)} {f f' : Vec d → ℝ} {g g' : Vec d → Vec d}
    (h : HasWeakGradient U f g) (hf : f =ᵐ[volume.restrict U] f')
    (hg : g =ᵐ[volume.restrict U] g') : HasWeakGradient U f' g' := by
  intro i
  have hgi : (fun x => g x i) =ᵐ[volume.restrict U] fun x => g' x i :=
    hg.mono fun _ hx => congrFun hx i
  refine ⟨(h i).1.congr hf, (h i).2.1.congr hgi, fun φ hφ => ?_⟩
  calc (∫ x in U, f' x * coordinateDerivative i φ x)
      = ∫ x in U, f x * coordinateDerivative i φ x :=
        integral_congr_ae (by filter_upwards [hf] with x hx; rw [hx])
    _ = -(∫ x in U, g x i * φ x) := (h i).2.2 φ hφ
    _ = -(∫ x in U, g' x i * φ x) := by
        congr 1
        exact integral_congr_ae (by filter_upwards [hgi] with x hx; rw [hx])

/-- `H¹₀(U)` is stable under almost everywhere equality on `U`. -/
theorem H01_congr_ae {U : Set (Vec d)} {u u' : Vec d → ℝ} {g g' : Vec d → Vec d}
    (h : H01 U u g) (hu : u =ᵐ[volume.restrict U] u') (hg : g =ᵐ[volume.restrict U] g') :
    H01 U u' g' := by
  obtain ⟨hu2, hg2, hw, v, hv, hvu, hvg⟩ := h
  refine ⟨hu2.ae_eq hu, hg2.ae_eq hg, hasWeakGradient_congr_ae hw hu hg, v, hv,
    hvu.congr fun n => integral_congr_ae ?_, hvg.congr fun n => integral_congr_ae ?_⟩
  · filter_upwards [hu] with x hx
    rw [hx]
  · filter_upwards [hg] with x hx
    rw [hx]

/-- The weak integrand of a test vanishes outside the support of the test. -/
theorem weakIntegrand_eq_zero_of_notMem_tsupport {φ : Vec d × ℝ → ℝ} {z : Vec d × ℝ}
    (hz : z ∉ tsupport φ) (v : ℝ) (G : Vec d) :
    -(v * PDE.parTimeDeriv φ z) + PDE.vecDot G (PDE.parSpaceGrad φ z) = 0 := by
  have h0 : fderiv ℝ φ z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
  have h1 : PDE.parTimeDeriv φ z = 0 := by simp [PDE.parTimeDeriv, h0]
  have h2 : PDE.parSpaceGrad φ z = 0 := by
    funext i
    simp [PDE.parSpaceGrad, h0]
  simp [h1, h2, PDE.vecDot]

/-- Copy of the library's private `cauchyParTestTime_memLp`. -/
private theorem parTestTime_memLp {s T : ℝ}
    (φ : PDE.ParTestFunction (univ : Set (Vec d)) (interior (Icc s T))) :
    MemLp (PDE.parTimeDeriv φ.toFun) 2 (slabMeasure d s T) := by
  have hc : Continuous (PDE.parTimeDeriv φ.toFun) :=
    PDE.Parabolic.Lions.continuous_parTimeDeriv φ.contDiff
  have hK : HasCompactSupport (PDE.parTimeDeriv φ.toFun) := by
    apply hasCompactSupport_of_zero_off φ.hasCompactSupport.isCompact
    intro z hz
    have hD : fderiv ℝ φ.toFun z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hmem => hz (tsupport_fderiv_subset ℝ hmem))
    simp [PDE.parTimeDeriv, hD]
  exact (hc.memLp_of_hasCompactSupport hK).mono_measure Measure.restrict_le_self

/-- Copy of the library's private `cauchyParTestSpaceGrad_coord_memLp`. -/
private theorem parTestSpaceGrad_coord_memLp {s T : ℝ}
    (φ : PDE.ParTestFunction (univ : Set (Vec d)) (interior (Icc s T))) (i : Fin d) :
    MemLp (fun z => PDE.parSpaceGrad φ.toFun z i) 2 (slabMeasure d s T) := by
  have hc : Continuous (fun z => PDE.parSpaceGrad φ.toFun z i) :=
    (continuous_apply i).comp (PDE.Parabolic.Lions.continuous_parSpaceGrad φ.contDiff)
  have hK : HasCompactSupport (fun z => PDE.parSpaceGrad φ.toFun z i) := by
    apply hasCompactSupport_of_zero_off φ.hasCompactSupport.isCompact
    intro z hz
    have hD : fderiv ℝ φ.toFun z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hmem => hz (tsupport_fderiv_subset ℝ hmem))
    simp [PDE.parSpaceGrad, hD]
  exact (hc.memLp_of_hasCompactSupport hK).mono_measure Measure.restrict_le_self

/-- The weak integrand with a flux field is integrable on the slab (copy of
`cauchyEnergy_weakIntegrand_integrable` for a flux field). -/
theorem fieldWeakIntegrand_integrable {s T : ℝ} (u : CauchyX d s T) {Q : Vec d × ℝ → Vec d}
    (hQ : IsSlabFlux s T Q)
    (φ : PDE.ParTestFunction (univ : Set (Vec d)) (interior (Icc s T))) :
    Integrable (fun z => -(cauchyEnergyValue u z * PDE.parTimeDeriv φ.toFun z) +
      PDE.vecDot (Q z) (PDE.parSpaceGrad φ.toFun z)) (slabMeasure d s T) := by
  have htime : Integrable (fun z => cauchyEnergyValue u z * PDE.parTimeDeriv φ.toFun z)
      (slabMeasure d s T) :=
    (cauchyEnergyValue_memLp u).integrable_mul (parTestTime_memLp φ)
  have hs : Integrable (fun z => ∑ i : Fin d, Q z i * PDE.parSpaceGrad φ.toFun z i)
      (slabMeasure d s T) :=
    integrable_finsetSum Finset.univ fun i _ =>
      (hQ i).integrable_mul (parTestSpaceGrad_coord_memLp φ i)
  exact htime.neg.add (hs.congr (Filter.Eventually.of_forall fun z => by simp [PDE.vecDot]))

/-- **The energy function of a Lions field with a flux field** (library fill for the source term,
no book step): for `U` open of finite measure, a Lions field `u` in the closure over the tests of
`U` with the weak identity `DomainFluxIdentity U f u Q`, `Q ∈ L²`, there is
`w ∈ H¹_par(U × [s, T])` with gradient the Lions gradient,
* `∫ w(·, s) ψ = ∫ f ψ` for every `C¹` test `ψ` of `U`;
* `w(·, t) ∈ H¹₀(U)` with gradient `∇w(·, t)` for almost every `t ∈ [s, T]`;
* `∂ₜw = ∇·Q` weakly in `U × (s, T)`. -/
theorem exists_domain_parH1_solution_of_flux {U : Set (Vec d)} (hU : IsOpen U)
    (hUf : volume U ≠ ⊤) {s T : ℝ} (hsT : s < T) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hdom : WithLp.toLp 2 (u, u₀) ∈ (LinearMap.range (domainTraceMap U s T)).topologicalClosure)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q) (hid : DomainFluxIdentity U f u Q) :
    ∃ w : PDE.ParH1Function U (Icc s T), w.grad = cauchyEnergyGradient u ∧
      (∀ ψ : Vec d → ℝ, IsDomainTest U ψ → ∫ x, w.toFun (x, s) * ψ x = ∫ x, f x * ψ x) ∧
      (∀ᵐ t ∂(volume.restrict (Icc s T)),
        H01 U (PDE.parSlice w.toFun t) (PDE.parSlice w.grad t)) ∧
      ∀ φ : PDE.ParTestFunction U (interior (Icc s T)),
        IntegrableOn (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (Q z) (PDE.parSpaceGrad φ.toFun z)) (U ×ˢ Icc s T) ∧
        ∫ z in U ×ˢ Icc s T, (-(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (Q z) (PDE.parSpaceGrad φ.toFun z)) = 0 := by
  have hclose : CauchyClosure u u₀ := mem_cauchy_closure_of_domain hdom
  obtain ⟨v, hvm, hpair, hL2, hbd, hae⟩ :=
    exists_domain_representative_flux hU hsT f hf u hclose hQ hid
  have hsub : U ×ˢ Icc s T ⊆ (univ : Set (Vec d)) ×ˢ Icc s T :=
    prod_mono (subset_univ U) subset_rfl
  have hμ : (volume : Measure (Vec d × ℝ)).restrict (U ×ˢ Icc s T) ≤ slabMeasure d s T :=
    Measure.restrict_mono hsub le_rfl
  -- the slices of `v` are the Lions slices almost everywhere
  have hslice : ∀ᵐ t ∂(volume.restrict (Icc s T)),
      (fun x => v (x, t)) =ᵐ[volume.restrict U] fun x => cauchyEnergyValue u (x, t) := by
    have h := hae
    rw [PDE.Parabolic.Energy.volume_restrict_prod] at h
    exact PDE.Parabolic.Energy.ae_ae_swap h
  have hH01 : ∀ᵐ t ∂(volume.restrict (Icc s T)),
      H01 U (fun x => v (x, t)) (fun x => cauchyEnergyGradient u (x, t)) := by
    filter_upwards [domainClosure_ae_energySliceH01 hU hUf hdom, hslice] with t ht hvt
    exact H01_congr_ae ht hvt.symm (ae_eq_refl _)
  have hcont : ∀ φ : Vec d → ℝ, IsDomainTest U φ →
      ContinuousOn (fun t => ∫ x, v (x, t) * φ x) (Icc s T) := fun φ hφ =>
    (domainTrace_spec_flux U hsT f u hQ hid hφ).1.congr fun t ht => hpair φ hφ t ht
  let w : PDE.ParH1Function U (Icc s T) :=
    { toFun := v
      grad := cauchyEnergyGradient u
      memL2 := ((cauchyEnergyValue_memLp u).mono_measure hμ).ae_eq
        (by filter_upwards [hae] with z hz; exact hz.symm)
      gradMemL2 := fun i => (cauchyEnergyGradient_coord_memLp u i).mono_measure hμ
      sliceWeakGradient := by
        filter_upwards [hH01] with t ht
        exact pdeHasWeakGradientOn_of_hasWeakGradient ht.2.2.1
      sliceL2loc := fun t ht K hK hKU => hL2 K hK hKU t ht
      weakCont := fun ψ hψ => continuousOn_setIntegral_mul_of_isL2c hU hcont hL2 hbd hψ }
  refine ⟨w, rfl, fun ψ hψ => ?_, hH01, fun φ => ?_⟩
  · have hs : s ∈ Icc s T := ⟨le_rfl, hsT.le⟩
    exact (hpair ψ hψ s hs).trans (domainTrace_spec_flux U hsT f u hQ hid hψ).2.2.1
  · let φ' : PDE.ParTestFunction (univ : Set (Vec d)) (interior (Icc s T)) :=
      ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport,
        φ.tsupport_subset.trans (prod_mono (subset_univ U) subset_rfl)⟩
    have hi := fieldWeakIntegrand_integrable u hQ φ'
    have heq : (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (Q z) (PDE.parSpaceGrad φ.toFun z)) =ᵐ[
        volume.restrict (U ×ˢ Icc s T)] fun z =>
          -(cauchyEnergyValue u z * PDE.parTimeDeriv φ.toFun z) +
            PDE.vecDot (Q z) (PDE.parSpaceGrad φ.toFun z) := by
      filter_upwards [hae] with z hz
      simp only [w, hz]
    refine ⟨(hi.mono_measure hμ).congr heq.symm, ?_⟩
    rw [integral_congr_ae heq, ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (MeasurableSet.univ.prod measurableSet_Icc) hsub fun z hz => ?_]
    · exact domain_interiorWeakEquation_flux U f u hid φ
    · refine weakIntegrand_eq_zero_of_notMem_tsupport (fun hzt => ?_) _ _
      exact hz.2 ⟨(φ.tsupport_subset hzt).1, hz.1.2⟩

/-- **The solution of the Cauchy–Dirichlet problem on `U` as an energy function**: for `U` open of
finite measure and `f ∈ L²`, there is `w ∈ H¹_par(U × [s, T])` (`PDE.ParH1Function`) with
* `∫ w(·, s) ψ = ∫ f ψ` for every `C¹` test `ψ` of `U` (the initial value, in the weak sense);
* `w(·, t) ∈ H¹₀(U)` with gradient `∇w(·, t)` for almost every `t ∈ [s, T]`;
* `∂ₜw = ∇·(A∇w)` weakly in `U × (s, T)`.
It is the every-time representative (`exists_domain_representative`) of the Lions field
(`exists_domain_lions_pair`), with the Lions gradient. -/
theorem exists_domain_parH1_solution {U : Set (Vec d)} (hU : IsOpen U) (hUf : volume U ≠ ⊤)
    {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) :
    ∃ w : PDE.ParH1Function U (Icc s T),
      (∀ ψ : Vec d → ℝ, IsDomainTest U ψ → ∫ x, w.toFun (x, s) * ψ x = ∫ x, f x * ψ x) ∧
      (∀ᵐ t ∂(volume.restrict (Icc s T)),
        H01 U (PDE.parSlice w.toFun t) (PDE.parSlice w.grad t)) ∧
      ∀ φ : PDE.ParTestFunction U (interior (Icc s T)),
        IntegrableOn (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (PDE.matVecMul (A z) (w.grad z)) (PDE.parSpaceGrad φ.toFun z))
          (U ×ˢ Icc s T) ∧
        ∫ z in U ×ˢ Icc s T, (-(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (PDE.matVecMul (A z) (w.grad z)) (PDE.parSpaceGrad φ.toFun z)) = 0 := by
  obtain ⟨u, u₀, hdom, hrep, -⟩ := exists_domain_lions_pair U hsT ha f hf
  obtain ⟨w, hgrad, h1, h2, h3⟩ := exists_domain_parH1_solution_of_flux hU hUf hsT f hf u hdom
    (isSlabFlux_energyFlux ha u) hrep.fluxIdentity
  refine ⟨w, h1, h2, fun φ => ?_⟩
  rw [hgrad]
  exact h3 φ

end QSH.CauchyDirichlet
