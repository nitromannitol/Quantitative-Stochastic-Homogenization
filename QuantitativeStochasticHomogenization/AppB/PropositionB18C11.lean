import QuantitativeStochasticHomogenization.AppB.C11LocalH2

/-!
# Proposition B.18 on bounded `C^{1,1}` domains

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.18 (global `H²` estimate): for a bounded `C^{1,1}` domain `U` there is
`C(U, d, Λ)` such that for every constant symmetric `A` with ellipticity `[1, Λ]`, every
`h ∈ L²(U)` and every solution `ψ ∈ H¹₀(U)` of `-∇·(A∇ψ) = h` in `U`, `ψ ∈ H²(U)` with
`‖ψ‖_{H²(U)} ≤ C ‖h‖_{L²(U)}`.

The proof follows Grisvard, *Elliptic Problems in Nonsmooth Domains*, 2.4.2.5. Every point of
`Ū` has a neighborhood with a local `H²` bound (`AppB/C11LocalH2.lean`): the interior estimate at
points of `U`, and flattening plus the `H²` estimate at a flat boundary at points of `∂U`. Since `Ū`
is compact, finitely many of these neighborhoods cover `U`. The second derivatives found on the
pieces agree almost everywhere on overlaps (weak derivatives are unique), so they patch to a weak
Hessian on `U`: being a weak derivative is a local property, by a smooth partition of unity
subordinate to the cover on the support of each test function. The `L²` norms on `U` are bounded by
the sums of those on the pieces, and the energy estimate
`‖ψ‖_{L²(U)} + ‖∇ψ‖_{L²(U)} ≤ C ‖h‖_{L²(U)}` closes the bound.

* `proposition_B_18_matrix_c11`: the conclusion of `proposition_B_18_matrix_statement` for bounded
  `C^{1,1}` domains in dimension `d ≥ 2`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Covers -/

/-- The `L²(U)` norm is at most the sum of the `L²(U ∩ V_j)` norms over a finite cover. -/
private theorem c11g_eLpNorm_le_sum {ι : Type*} [Fintype ι] {U : Set (Vec d)}
    (hUm : MeasurableSet U) {V : ι → Set (Vec d)} (hVm : ∀ j, MeasurableSet (V j))
    (hUV : U ⊆ ⋃ j, V j) {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U)) :
    eLpNorm f 2 (volume.restrict U) ≤ ∑ j, eLpNorm f 2 (volume.restrict (U ∩ V j)) := by
  set g : Vec d → ℝ := ∑ j, (V j).indicator fun y => ‖f y‖ with hgdef
  have hg0 : ∀ x j, 0 ≤ (V j).indicator (fun y => ‖f y‖) x :=
    fun x j => indicator_nonneg (fun _ _ => norm_nonneg _) x
  calc eLpNorm f 2 (volume.restrict U) ≤ eLpNorm g 2 (volume.restrict U) := by
        refine eLpNorm_mono_ae hf (ae_restrict_of_forall_mem hUm fun x hx => ?_)
        obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 (hUV hx)
        rw [hgdef, Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => hg0 x j)]
        calc ‖f x‖ = (V j₀).indicator (fun y => ‖f y‖) x := (indicator_of_mem hj₀ (fun y => ‖f y‖)).symm
          _ ≤ _ := Finset.single_le_sum (f := fun j => (V j).indicator (fun y => ‖f y‖) x)
              (fun j _ => hg0 x j) (Finset.mem_univ j₀)
    _ ≤ ∑ j, eLpNorm ((V j).indicator fun y => ‖f y‖) 2 (volume.restrict U) :=
        eLpNorm_sum_le (by norm_num)
    _ = ∑ j, eLpNorm f 2 (volume.restrict (U ∩ V j)) := Finset.sum_congr rfl fun j _ => by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict (hVm j), Measure.restrict_restrict (hVm j),
          inter_comm, eLpNorm_norm _
            (hf.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))]

/-- `f ψ` is integrable on `U` for `f` locally integrable on `U` and `ψ` continuous, vanishing
outside a compact subset of `U`. -/
private theorem c11g_integrableOn_mul {U K : Set (Vec d)} (hUm : MeasurableSet U)
    {f ψ : Vec d → ℝ} (hf : LocallyIntegrableOn f U volume) (hψ : Continuous ψ)
    (hK : IsCompact K) (hKU : K ⊆ U) (hψK : ∀ x, x ∉ K → ψ x = 0) :
    IntegrableOn (fun x => f x * ψ x) U volume :=
  ((hf.integrableOn_compact_subset hKU hK).mul_continuousOn hψ.continuousOn hK)
    |>.of_forall_sdiff_eq_zero hUm fun x hx => by simp [hψK x hx.2]

/-- Being a weak partial derivative is a local property: a weak partial derivative on each
`U ∩ V_j` of a finite open cover of the open set `U` is one on `U`. -/
private theorem c11g_hasWeakPartialDerivative_of_cover {ι : Type*} [Fintype ι]
    {U : Set (Vec d)} (hUo : IsOpen U) {V : ι → Set (Vec d)} (hVo : ∀ j, IsOpen (V j))
    (hUV : U ⊆ ⋃ j, V j) {k : Fin d} {f g : Vec d → ℝ} (hf : LocallyIntegrableOn f U volume)
    (hg : LocallyIntegrableOn g U volume) (H : ∀ j, HasWeakPartialDerivative (U ∩ V j) k f g) :
    HasWeakPartialDerivative U k f g := by
  refine ⟨hf, hg, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, hφU⟩ := hφ
  obtain ⟨ζ, δ, hδ, hζs, hζt, -, hζ1⟩ :=
    exists_smooth_partition_of_isCompact hφc.isCompact V hVo (hφU.trans hUV)
  set ψ : ι → Vec d → ℝ := fun j x => ζ j x * φ x with hψdef
  have hψt : ∀ j, IsSpatialTest (U ∩ V j) (ψ j) := fun j =>
    ⟨(hζs j).mul hφs, hφc.mul_left, fun x hx =>
      ⟨hφU (tsupport_mul_subset_right hx), hζt j (tsupport_mul_subset_left hx)⟩⟩
  have hsum : φ = ∑ j, ψ j := by
    funext x
    rw [Finset.sum_apply]
    by_cases hx : x ∈ tsupport φ
    · simp only [hψdef, ← Finset.sum_mul, hζ1 x (Metric.self_subset_thickening hδ _ hx), one_mul]
    · simp [hψdef, image_eq_zero_of_notMem_tsupport hx]
  have hdiff : ∀ j, Differentiable ℝ (ψ j) := fun j => (hψt j).1.differentiable (by simp)
  have hder : coordinateDerivative k φ = fun x => ∑ j, coordinateDerivative k (ψ j) x := by
    funext x
    rw [hsum]
    simp only [coordinateDerivative]
    rw [fderiv_sum fun j _ => (hdiff j) x, sum_apply]
  have hcd : ∀ j, Continuous (coordinateDerivative k (ψ j)) := fun j => by
    show Continuous fun x => fderiv ℝ (ψ j) x (unitVector k)
    exact ((hψt j).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcd0 : ∀ j x, x ∉ tsupport (ψ j) → coordinateDerivative k (ψ j) x = 0 := fun j x hx => by
    have h0 : fderiv ℝ (ψ j) x = 0 := by
      by_contra h
      exact hx (support_fderiv_subset ℝ (show x ∈ Function.support (fderiv ℝ (ψ j))
        from h))
    simp [coordinateDerivative, h0]
  have hKU : ∀ j, tsupport (ψ j) ⊆ U := fun j => (hψt j).2.2.trans inter_subset_left
  have hUm := hUo.measurableSet
  have hint1 : ∀ j, IntegrableOn (fun x => f x * coordinateDerivative k (ψ j) x) U volume :=
    fun j => c11g_integrableOn_mul hUm hf (hcd j) (hψt j).2.1.isCompact (hKU j) (hcd0 j)
  have hint2 : ∀ j, IntegrableOn (fun x => g x * ψ j x) U volume :=
    fun j => c11g_integrableOn_mul hUm hg (hψt j).1.continuous (hψt j).2.1.isCompact (hKU j)
      fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hpiece : ∀ j, ∫ x in U, f x * coordinateDerivative k (ψ j) x =
      -(∫ x in U, g x * ψ j x) := fun j => by
    have e1 : ∫ x in U, f x * coordinateDerivative k (ψ j) x =
        ∫ x in U ∩ V j, f x * coordinateDerivative k (ψ j) x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUm inter_subset_left
        fun x hx => by simp [hcd0 j x fun h => hx.2 ((hψt j).2.2 h)]
    have e2 : ∫ x in U, g x * ψ j x = ∫ x in U ∩ V j, g x * ψ j x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hUm inter_subset_left
        fun x hx => by simp [image_eq_zero_of_notMem_tsupport fun h => hx.2 ((hψt j).2.2 h)]
    rw [e1, e2]
    exact (H j).2.2 (ψ j) (hψt j)
  calc ∫ x in U, f x * coordinateDerivative k φ x
      = ∫ x in U, ∑ j, f x * coordinateDerivative k (ψ j) x := by
        rw [hder]; simp only [Finset.mul_sum]
    _ = ∑ j, ∫ x in U, f x * coordinateDerivative k (ψ j) x :=
        integral_finsetSum _ fun j _ => hint1 j
    _ = ∑ j, -(∫ x in U, g x * ψ j x) := Finset.sum_congr rfl fun j _ => hpiece j
    _ = -(∫ x in U, ∑ j, g x * ψ j x) := by
        rw [integral_finsetSum _ fun j _ => hint2 j, Finset.sum_neg_distrib]
    _ = -(∫ x in U, g x * φ x) := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show ∑ j, g x * ψ j x = g x * φ x
        rw [← Finset.mul_sum, hsum, Finset.sum_apply]

/-- **Patching `W^{2,2}` over a finite open cover.** If `u ∈ H¹(U)` has second derivatives in
`L²(U ∩ V_j)` on every piece of a finite open cover of the bounded open set `U`, then `u ∈ H²(U)`,
with `W^{2,2}(U)` norm at most the sum of those on the pieces. -/
private theorem c11g_exists_isW2p_of_cover {ι : Type*} [Fintype ι] {U : Set (Vec d)}
    (hUo : IsOpen U) (hUf : volume U < ⊤) {V : ι → Set (Vec d)} (hVo : ∀ j, IsOpen (V j))
    (hUV : U ⊆ ⋃ j, V j) {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : IsW1p U 2 u Du)
    (D2 : ι → Fin d → Vec d → Vec d) (hD2 : ∀ j, IsW2p (U ∩ V j) 2 u Du (D2 j)) :
    ∃ D2u : Fin d → Vec d → Vec d, IsW2p U 2 u Du D2u ∧
      w2pNorm U 2 u Du D2u ≤ ∑ j, w2pNorm (U ∩ V j) 2 u Du (D2 j) := by
  classical
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUf.ne
  have hUm := hUo.measurableSet
  have hVm : ∀ j, MeasurableSet (V j) := fun j => (hVo j).measurableSet
  set D2u : Fin d → Vec d → Vec d := fun k x =>
    if hx : ∃ j, x ∈ V j then D2 hx.choose k x else 0 with hD2udef
  -- agreement with every piece
  have hae : ∀ j k, D2u k =ᵐ[volume.restrict (U ∩ V j)] D2 j k := fun j k => by
    have hpair : ∀ j', ∀ᵐ x ∂volume, x ∈ U ∩ V j → x ∈ V j' → D2 j k x = D2 j' k x := fun j' => by
      have hO : IsOpen (U ∩ V j ∩ V j') := (hUo.inter (hVo j)).inter (hVo j')
      have h1 := hasWeakGradient_ae_eq_of_isOpen hO
        (((hD2 j).2 k).2.2.mono inter_subset_left)
        (((hD2 j').2 k).2.2.mono (inter_subset_inter_left _ inter_subset_left))
      filter_upwards [(ae_restrict_iff' hO.measurableSet).1 h1] with x hx hxj hxj'
      exact hx ⟨hxj, hxj'⟩
    filter_upwards [ae_restrict_of_ae (ae_all_iff.2 hpair), ae_restrict_mem ((hUo.inter (hVo j)).measurableSet)] with x hx hxm
    have hex : ∃ j, x ∈ V j := ⟨j, hxm.2⟩
    simp only [hD2udef, dite_eq_left hex]
    exact (hx hex.choose hxm hex.choose_spec).symm
  have hD2' : ∀ j, IsW2p (U ∩ V j) 2 u Du D2u := fun j =>
    (hD2 j).congr_ae EventuallyEq.rfl EventuallyEq.rfl fun k => (hae j k).symm
  have hUV' : U = ⋃ j, U ∩ V j := by
    rw [← inter_iUnion]; exact (inter_eq_left.2 hUV).symm
  have hsm : ∀ k l, AEStronglyMeasurable (fun x => D2u k x l) (volume.restrict U) :=
    fun k l => by
      rw [hUV', aestronglyMeasurable_iUnion_iff]
      exact fun j => (((hD2' j).2 k).2.1.eval l).aestronglyMeasurable
  have hbd : ∀ k l, eLpNorm (fun x => D2u k x l) 2 (volume.restrict U) ≤
      ∑ j, eLpNorm (fun x => D2u k x l) 2 (volume.restrict (U ∩ V j)) := fun k l =>
    c11g_eLpNorm_le_sum hUm hVm hUV (hsm k l)
  have hmem : ∀ k l, MemLp (fun x => D2u k x l) 2 (volume.restrict U) := fun k l =>
    (hbd k l).trans_lt (ENNReal.sum_lt_top.2 fun j _ => (((hD2' j).2 k).2.1.eval l))
  have hD2U : IsW2p U 2 u Du D2u := by
    refine ⟨hu, fun k => ⟨hu.2.1.eval k, MemLp.of_eval (hmem k), fun l => ?_⟩⟩
    have hloc : ∀ {F : Vec d → ℝ}, MemLp F 2 (volume.restrict U) →
        LocallyIntegrableOn F U volume := fun hF =>
      IntegrableOn.locallyIntegrableOn (hF.integrable (by norm_num))
    exact c11g_hasWeakPartialDerivative_of_cover hUo hVo hUV (hloc (hu.2.1.eval k))
      (hloc (hmem k l)) fun j => ((hD2' j).2 k).2.2 l
  refine ⟨D2u, hD2U, ?_⟩
  have hsum : ∑ j, w2pNorm (U ∩ V j) 2 u Du (D2 j) = ∑ j, w2pNorm (U ∩ V j) 2 u Du D2u :=
    Finset.sum_congr rfl fun j _ =>
      w2pNorm_congr_ae EventuallyEq.rfl EventuallyEq.rfl fun k => (hae j k).symm
  rw [hsum]
  calc w2pNorm U 2 u Du D2u ≤ ∑ j, eLpNorm u 2 (volume.restrict (U ∩ V j)) +
        ∑ k, ∑ j, eLpNorm (fun x => Du x k) 2 (volume.restrict (U ∩ V j)) +
        ∑ k, ∑ l, ∑ j, eLpNorm (fun x => D2u k x l) 2 (volume.restrict (U ∩ V j)) :=
        add_le_add (add_le_add (c11g_eLpNorm_le_sum hUm hVm hUV hu.1.aestronglyMeasurable)
          (Finset.sum_le_sum fun k _ =>
            c11g_eLpNorm_le_sum hUm hVm hUV (hu.2.1.eval k).aestronglyMeasurable))
          (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hbd k l)
    _ = ∑ j, w2pNorm (U ∩ V j) 2 u Du D2u := by
        simp only [w2pNorm, Finset.sum_add_distrib]
        congr 1
        · congr 1
          exact Finset.sum_comm
        · exact (Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans Finset.sum_comm

/-! ## The estimate -/

/-- **Proposition B.18 on bounded `C^{1,1}` domains.** For a bounded `C^{1,1}` domain `U` in
dimension `d ≥ 2` and `Λ`, there is `C(U, d, Λ)` such that for every constant symmetric `A` with
`|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²`, every `h ∈ L²(U)` and every `ψ ∈ H¹₀(U)` with `-∇·(A∇ψ) = h` in `U`, the
function `ψ` is in `H²(U)` with `‖ψ‖_{H²(U)} ≤ C ‖h‖_{L²(U)}`. -/
theorem proposition_B_18_matrix_c11 (hd : 2 ≤ d) (Λ : ℝ) (U : Set (Vec d))
    (hUb : Bornology.IsBounded U) (hU : IsCkAlphaDomain 1 1 U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ h : Vec d → ℝ, MemLp h 2 (volume.restrict U) →
      ∀ (ψ : Vec d → ℝ) (Dψ : Vec d → Vec d), H01 U ψ Dψ →
        HasWeakDivergence U (fun x => A.mulVec (Dψ x)) (fun x => -h x) →
        ∃ D2ψ : Fin d → Vec d → Vec d, IsW2p U 2 ψ Dψ D2ψ ∧
          w2pNorm U 2 ψ Dψ D2ψ ≤ ENNReal.ofReal C * eLpNorm h 2 (volume.restrict U) := by
  have : NeZero d := ⟨by omega⟩
  by_cases hΛ : 0 ≤ Λ
  swap
  · refine ⟨0, le_rfl, fun A _ hA => ?_⟩
    exfalso
    have h1 := hA (unitVector ⟨0, by omega⟩)
    have he : euclideanSq (unitVector (⟨0, by omega⟩ : Fin d)) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    rw [he] at h1
    have := h1.1.trans h1.2
    linarith
  have hUo : IsOpen U := hU.1
  have hloc : ∀ x ∈ closure U, ∃ V : Set (Vec d), ∃ C : ℝ, IsOpen V ∧ x ∈ V ∧ 0 ≤ C ∧
      IsLocalH2Bound U Λ V C := fun x hx => by
    by_cases hxU : x ∈ U
    · exact exists_isLocalH2Bound_of_mem hUo hΛ hxU
    · exact exists_isLocalH2Bound_of_mem_frontier hU hΛ
        (show x ∈ closure U \ interior U by rw [hUo.interior_eq]; exact ⟨hx, hxU⟩)
  choose! V C hVo hxV hC0 hVC using hloc
  obtain ⟨t, htK, hcover⟩ := hUb.isCompact_closure.elim_nhds_subcover V
    fun x hx => (hVo x hx).mem_nhds (hxV x hx)
  obtain ⟨CE, hCE0, hCE⟩ := exists_eLpNorm_add_eLpNorm_euclideanNorm_le_of_H01 hUb
  have hCt : ∀ x : t, 0 ≤ C x := fun x => hC0 x (htK x x.2)
  refine ⟨(∑ x : t, C x) * (CE + 1), mul_nonneg (Finset.sum_nonneg fun x _ => hCt x)
    (by linarith), fun A hAt hA h hh ψ Dψ hψ hdiv => ?_⟩
  set S := eLpNorm ψ 2 (volume.restrict U) +
    eLpNorm (fun x => euclideanNorm (Dψ x)) 2 (volume.restrict U) +
    eLpNorm h 2 (volume.restrict U) with hSdef
  have hpiece : ∀ x : t, ∃ D2 : Fin d → Vec d → Vec d, IsW2p (U ∩ V x) 2 ψ Dψ D2 ∧
      w2pNorm (U ∩ V x) 2 ψ Dψ D2 ≤ ENNReal.ofReal (C x) * S := fun x =>
    hVC x (htK x x.2) A hAt hA h hh ψ Dψ hψ hdiv
  choose D2 hD2 hD2n using hpiece
  have hUV : U ⊆ ⋃ x : t, V x := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcover (subset_closure hy))
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩
  obtain ⟨D2u, hD2u, hnorm⟩ := c11g_exists_isW2p_of_cover hUo hUb.measure_lt_top
    (fun x : t => hVo x (htK x x.2)) hUV ⟨hψ.1, hψ.2.1, hψ.2.2.1⟩ D2 hD2
  have hE := hCE (IsSymmetricEllipticField.of_dot_le hΛ (b := fun _ => A)
    (fun _ _ => aestronglyMeasurable_const) (fun _ => hAt) fun _ ξ => hA ξ) hh hψ hdiv
  have hS : S ≤ ENNReal.ofReal (CE + 1) * eLpNorm h 2 (volume.restrict U) := by
    rw [ENNReal.ofReal_add hCE0 zero_le_one, ENNReal.ofReal_one, add_mul, one_mul, hSdef]
    exact add_le_add hE le_rfl
  refine ⟨D2u, hD2u, ?_⟩
  calc w2pNorm U 2 ψ Dψ D2u ≤ ∑ x : t, ENNReal.ofReal (C x) * S :=
        hnorm.trans (Finset.sum_le_sum fun x _ => hD2n x)
    _ = ENNReal.ofReal (∑ x : t, C x) * S := by
        rw [ENNReal.ofReal_sum_of_nonneg fun x _ => hCt x, Finset.sum_mul]
    _ ≤ ENNReal.ofReal (∑ x : t, C x) * (ENNReal.ofReal (CE + 1) *
          eLpNorm h 2 (volume.restrict U)) := mul_le_mul_of_nonneg_left hS zero_le
    _ = ENNReal.ofReal ((∑ x : t, C x) * (CE + 1)) * eLpNorm h 2 (volume.restrict U) := by
        rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun x _ => hCt x), mul_assoc]

end QSH
