import QuantitativeStochasticHomogenization.AppE.CauchyDirichletMollifiedData
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import EllipticRegularity.Parabolic.Cauchy.Lions.MollifiedEnergyUniformBound
import EllipticRegularity.Parabolic.Cauchy.Lions.MollifiedBallEstimate
import EllipticRegularity.Parabolic.Cauchy.Lions.EnergyFields
import EllipticRegularity.Parabolic.Energy.Limits
import PDEFoundation.Euler.L2Limit

/-!
# The Cauchy–Dirichlet problem on `U`: local slice bounds at every time

Library lemmas (no book statement) for the existence input of Lemma E.8, Step 1 (AKM.txt
30656–30667), second piece of the representative (card 2 of the route of
`AppE/CauchyDirichletMollified.lean`). For the Lions pair `u` over the tests of an open set `U`
(`DomainRepresents`, `CauchyClosure`) and a compact `K ⊆ U`:

* `exists_domain_mollified_compact_bound`: the interior mollifications `w_ε` of `u` satisfy
  `∫_K w_ε(·, t)² ≤ M` for every `t ∈ (s, T]` and every small `ε`, with `M` independent of `ε` and
  `t`. This is the energy identity of `PDE.Parabolic.Energy.Data`
      (`exists_domain_mollified_energyData`)
  with a time-independent cutoff `ζ = 1` on `K`, `tsupport ζ ⊆ U`
  (`cauchyEnergyData_cutoff_slice_bound`); the initial term is `≤ ‖f‖²` because `w_ε(·, s) = f *
      k_ε`
  on the support of `ζ`.
* `domainEnergyValue_ae_slice_bound`: for almost every `t`, `‖u(·, t)‖_{L²(K)} ≤ √M` (the limit
  `ε → 0` at a fixed time, as in the library's `cauchyEnergyValue_ae_slice_norm_bound`).
* `domain_pairing_bound`: the continuous pairings `v_ψ` of
    `exists_domain_scalar_pairing_representative`
  satisfy `|v_ψ(t)| ≤ √M ‖ψ‖_{L²}` at EVERY `t ∈ [s, T]`, for `ψ ∈ C¹_c` with `tsupport ψ ⊆ K`.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH.CauchyDirichlet

open PDE.Parabolic.Lions
open PDE (ParCoeffField IsParabolicCoeff matVecMul spaceGradC1 basisVec parSpaceGrad parTimeDeriv)
open PDE.Parabolic.Energy (kern mollT)

variable {d : ℕ}

/-- The initial term of the energy identity (copy of `cauchyEnergyData_initial_cutoff_le`, with the
initial slice equal to the mollified datum only on `D.K`). -/
theorem domainEnergyData_initial_cutoff_le (D : PDE.Parabolic.Energy.Data d) {ε : ℝ}
    (hε : 0 < ε) {f : Vec d → ℝ} (hf : MemLp f 2 volume) (hphi : ∀ z, |D.φ z| ≤ 1)
    (hinit : ∀ x ∈ D.K, D.u (x, D.s) = PDE.wholeSpaceMollify ε f x) :
    (∫ x in D.K, D.φ (x, D.s) ^ 2 * D.u (x, D.s) ^ 2) ≤ (eLpNorm f 2 volume).toReal ^ 2 := by
  have hMoll := PDE.Parabolic.Energy.eLpNorm_moll_le hε hf
  have hMollSq := hMoll.1.integrable_sq
  let q : Vec d → ℝ := fun x => D.φ (x, D.s) ^ 2
  have hqcont : Continuous q :=
    (D.hφ.continuous.comp (continuous_id.prodMk continuous_const)).pow 2
  have hqmeas : AEStronglyMeasurable q (volume.restrict D.K) := hqcont.aestronglyMeasurable
  have hq1 : ∀ x, q x ≤ 1 := by
    intro x
    have hφ : |D.φ (x, D.s)| ≤ 1 := hphi (x, D.s)
    have : D.φ (x, D.s) ^ 2 = |D.φ (x, D.s)| ^ 2 := (sq_abs _).symm
    show D.φ (x, D.s) ^ 2 ≤ 1
    rw [this]
    nlinarith [abs_nonneg (D.φ (x, D.s))]
  have hqbound : ∀ᵐ x ∂(volume.restrict D.K), ‖q x‖ ≤ 1 := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hq1 x
  have hlocalSq : Integrable (fun x => (PDE.wholeSpaceMollify ε f x) ^ 2)
      (volume.restrict D.K) := hMollSq.mono_measure Measure.restrict_le_self
  have hlocal : Integrable (fun x => q x * (PDE.wholeSpaceMollify ε f x) ^ 2)
      (volume.restrict D.K) := hlocalSq.bdd_mul hqmeas (c := 1) hqbound
  have hcongr : (∫ x in D.K, D.φ (x, D.s) ^ 2 * D.u (x, D.s) ^ 2) =
      ∫ x in D.K, q x * (PDE.wholeSpaceMollify ε f x) ^ 2 := by
    refine setIntegral_congr_fun D.K_measurable fun x hx => ?_
    simp only [q, hinit x hx]
  rw [hcongr]
  have hpoint : ∀ᵐ x ∂(volume.restrict D.K),
      q x * (PDE.wholeSpaceMollify ε f x) ^ 2 ≤ (PDE.wholeSpaceMollify ε f x) ^ 2 :=
    Eventually.of_forall fun x => mul_le_of_le_one_left (sq_nonneg _) (hq1 x)
  have hlocalLe := integral_mono_ae hlocal hlocalSq hpoint
  have hglobalLe := integral_mono_measure
    (show volume.restrict D.K ≤ volume from Measure.restrict_le_self)
    (ae_of_all _ fun x => sq_nonneg (PDE.wholeSpaceMollify ε f x)) hMollSq
  have hnormMoll : (eLpNorm (PDE.wholeSpaceMollify ε f) 2 volume).toReal ≤
      (eLpNorm f 2 volume).toReal :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top hMoll.2
  have hsqMoll : (eLpNorm (PDE.wholeSpaceMollify ε f) 2 volume).toReal ^ 2 =
      ∫ x, (PDE.wholeSpaceMollify ε f x) ^ 2 :=
    PDE.toReal_eLpNorm_two_sq_eq_integral_sq hMoll.1
  calc (∫ x in D.K, q x * (PDE.wholeSpaceMollify ε f x) ^ 2)
      ≤ ∫ x in D.K, (PDE.wholeSpaceMollify ε f x) ^ 2 := hlocalLe
    _ ≤ ∫ x, (PDE.wholeSpaceMollify ε f x) ^ 2 := hglobalLe
    _ = (eLpNorm (PDE.wholeSpaceMollify ε f) 2 volume).toReal ^ 2 := hsqMoll.symm
    _ ≤ (eLpNorm f 2 volume).toReal ^ 2 := by
      have hsquare := mul_self_le_mul_self ENNReal.toReal_nonneg hnormMoll
      simpa only [pow_two] using hsquare

/-- `∫ f(y) k_ε(x - y) dy` is the whole-space mollification of `f` at `x`. -/
theorem integral_mul_cauchyKernelTest_eq (ε : ℝ) (f : Vec d → ℝ) (x : Vec d) :
    (∫ y, f y * cauchyKernelTest ε x y) = PDE.wholeSpaceMollify ε f x := by
  have h := PDE.Parabolic.Energy.mollT_eq ε univ (fun z : Vec d × ℝ => f z.1) (x, 0)
  have h2 : mollT ε univ (fun z : Vec d × ℝ => f z.1) (x, 0) = PDE.wholeSpaceMollify ε f x := by
    simp [mollT]
  rw [← h2, h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [cauchyKernelTest, mul_comm]

/-- **Uniform local bound of the interior mollifications.** For a compact `K ⊆ U` there are
`M ≥ 0` and `ε₀ > 0` such that for every `ε ∈ (0, ε₀]` the interior mollified representative `w`
of `exists_domain_mollified_energyData` satisfies `∫_K w(·, t)² ≤ M` for every `t ∈ (s, T]`. -/
theorem exists_domain_mollified_compact_bound_flux {U : Set (Vec d)} (hU : IsOpen U)
    {s T : ℝ} (hsT : s < T)
    (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : CauchyClosure u u₀)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) {K : Set (Vec d)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ cthickening ε₀ K ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ w : Vec d × ℝ → ℝ, Measurable w ∧
        (∀ᵐ z ∂(volume.restrict (interiorSet U ε ×ˢ Icc s T)),
          w z = mollT ε univ (cauchyEnergyValue u) z) ∧
        ∀ t ∈ Ioc s T, MemLp (fun x => w (x, t)) 2 (volume.restrict K) ∧
          (∫ x in K, w (x, t) ^ 2) ≤ M := by
  -- the cutoff `ζ`, equal to one near `K`, with compact support in `U`
  obtain ⟨ζ, hζ, hζc, hζU, hζ01, hζ1⟩ := exists_cutoff_of_isCompact hU hK hKU
  have hζ1' : ContDiff ℝ 1 ζ := hζ.of_le (by exact_mod_cast le_top)
  set KD := tsupport ζ with hKD
  have hKD : IsCompact KD := hζc
  have hKKD : K ⊆ KD := by
    intro x hx
    apply subset_tsupport
    rw [Function.mem_support, (hζ1 x hx).self_of_nhds]
    exact one_ne_zero
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := hKD.exists_cthickening_subset_open hU hζU
  set δ0 := min (δ₁ / 2) 1 with hδ0def
  have hδ0 : 0 < δ0 := lt_min (by linarith) one_pos
  have hδ01 : δ0 ≤ 1 := min_le_right _ _
  have hδ0δ₁ : 2 * δ0 ≤ δ₁ := by
    have := min_le_left (δ₁ / 2) 1
    linarith
  -- the bound of `|2 ζ ∂ᵢζ|`
  have hgc : Continuous (fun x => ∑ i : Fin d, |spaceGradC1 ζ x i|) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((hζ1'.continuous_fderiv one_ne_zero).clm_apply continuous_const).abs
  have hgcs : HasCompactSupport (fun x => ∑ i : Fin d, |spaceGradC1 ζ x i|) := by
    refine HasCompactSupport.of_support_subset_isCompact hζc ?_
    intro x hx
    by_contra hxn
    apply hx
    have h0 : fderiv ℝ ζ x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hxn
    simp [spaceGradC1, h0]
  obtain ⟨Cg, hCg⟩ := hgc.bounded_above_of_compact_support hgcs
  have hgrad : ∀ x i, |spaceGradC1 ζ x i| ≤ Cg := by
    intro x i
    have h1 := hCg x
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)] at h1
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (spaceGradC1 ζ x j))
      (Finset.mem_univ i)).trans h1
  have hCg0 : 0 ≤ Cg := (norm_nonneg _).trans (hCg 0)
  set R : ℝ := 32 / (Cg + 1) with hRdef
  have hR : 0 < R := by positivity
  -- the constant `M`
  set V : ℝ := (eLpNorm (cauchyEnergyValue u) 2 (slabMeasure d s T)).toReal
  set H : Fin d → ℝ := fun i =>
    (eLpNorm (fun z => cauchyEnergyGradient u z i) 2 (slabMeasure d s T)).toReal
  set G : Fin d → ℝ := fun i =>
    (eLpNorm (fun z => Q z i) 2
      (slabMeasure d s T)).toReal
  set M : ℝ := (eLpNorm f 2 volume).toReal ^ 2 + 2 * ∑ i : Fin d,
    (G i * H i + (64 / R) * G i * V) with hMdef
  have hM : 0 ≤ M := by positivity
  have hδ0le : δ0 ≤ δ₁ := by linarith
  refine ⟨M, hM, δ0, hδ0, hδ01, (cthickening_mono hδ0le K).trans
    ((cthickening_subset_of_subset δ₁ hKKD).trans hδ₁U), ?_⟩
  intro ε hε hεδ
  obtain ⟨w, hwm, hwcont, hwae, hwinit, _hwB, hdata⟩ :=
    exists_domain_mollified_energyData_flux hU hsT hε f hf u hclose hQ hid
  refine ⟨w, hwm, hwae, ?_⟩
  intro t ht
  -- the energy data on `KD` with the cutoff `ζ`
  have hKDU : cthickening (δ0 + ε) KD ⊆ U :=
    (cthickening_mono (by linarith) KD).trans hδ₁U
  set φ : Vec d × ℝ → ℝ := fun z => (fun _ : ℝ => (1 : ℝ)) z.2 * ζ z.1 with hφdef
  have hφ : ContDiff ℝ 1 φ := PDE.Parabolic.WeakSlice.contDiff_prod contDiff_const hζ1'
  have hφK : ∀ x τ, τ ∈ Icc s t → x ∈ cthickening (2 * δ0) KD → x ∉ KD → φ (x, τ) = 0 := by
    intro x τ _ _ hx
    simp [φ, image_eq_zero_of_notMem_tsupport hx]
  obtain ⟨E, hEK, hEδ, hEs, hEt, hEφ, hEu, hEDu, hEG⟩ :=
    hdata KD hKD δ0 hδ0 hδ01 hKDU φ hφ t ht.1 ht.2 hφK
  have hKDint : ∀ x ∈ KD, x ∈ interiorSet U ε := by
    intro x hx
    exact (closedBall_subset_cthickening hx ε).trans
      ((cthickening_mono (by linarith) KD).trans hδ₁U)
  have hphi : ∀ z, |E.φ z| ≤ 1 := by
    intro z
    rw [hEφ]
    simp only [φ, one_mul]
    rw [abs_le]
    exact ⟨by linarith [(hζ01 z.1).1], (hζ01 z.1).2⟩
  have htime : ∀ z, parTimeDeriv E.φ z = 0 := by
    intro z
    rw [hEφ, PDE.Parabolic.WeakSlice.parTimeDeriv_prod contDiff_const hζ1']
    simp
  have hcross : ∀ z i, |2 * E.φ z * parSpaceGrad E.φ z i| ≤ 64 / R := by
    intro z i
    rw [hEφ, PDE.Parabolic.WeakSlice.parSpaceGrad_prod contDiff_const hζ1']
    simp only [φ, one_mul, one_smul]
    have h1 : |ζ z.1| ≤ 1 := by rw [abs_le]; exact ⟨by linarith [(hζ01 z.1).1], (hζ01 z.1).2⟩
    have h64 : 64 / R = 2 * (Cg + 1) := by rw [hRdef]; field_simp; ring
    rw [h64, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc 2 * |ζ z.1| * |spaceGradC1 ζ z.1 i| ≤ 2 * 1 * Cg :=
          mul_le_mul (by linarith) (hgrad z.1 i) (abs_nonneg _) (by norm_num)
      _ ≤ 2 * (Cg + 1) := by linarith
  have hinitE : ∀ x ∈ E.K, E.u (x, E.s) = PDE.wholeSpaceMollify ε f x := by
    intro x hx
    rw [hEK] at hx
    rw [hEu, hEs, hwinit x (hKDint x hx), integral_mul_cauchyKernelTest_eq]
  have hinitBound := domainEnergyData_initial_cutoff_le E hε hf hphi hinitE
  -- the `L²` norms on the slab of the data, bounded by those of the Lions fields
  have hμ : E.μP ≤ volume.restrict (interiorSet U ε ×ˢ Icc s T) := by
    change volume.restrict (E.K ×ˢ Ioc E.s E.t) ≤ _
    refine Measure.restrict_mono ?_ le_rfl
    rw [hEK, hEs, hEt]
    exact prod_mono (fun x hx => hKDint x hx) fun τ hτ => ⟨hτ.1.le, hτ.2.trans ht.2⟩
  have hμslab : volume.restrict (interiorSet U ε ×ˢ Icc s T) ≤ slabMeasure d s T := by
    change _ ≤ volume.restrict ((univ : Set (Vec d)) ×ˢ Icc s T)
    exact Measure.restrict_mono (prod_mono (subset_univ _) subset_rfl) le_rfl
  have hμP : E.μP ≤ slabMeasure d s T := hμ.trans hμslab
  have hrawV : MemLp (cauchyEnergyValue u) 2 (slabMeasure d s T) := cauchyEnergyValue_memLp u
  have hnormV : (eLpNorm E.u 2 E.μP).toReal ≤ V := by
    apply ENNReal.toReal_mono hrawV.eLpNorm_ne_top
    calc eLpNorm E.u 2 E.μP
        = eLpNorm (mollT ε univ (cauchyEnergyValue u)) 2 E.μP := by
          rw [hEu]; exact eLpNorm_congr_ae (hwae.filter_mono (ae_mono hμ))
      _ ≤ eLpNorm (mollT ε univ (cauchyEnergyValue u)) 2 (slabMeasure d s T) :=
          eLpNorm_mono_measure _ hμP
      _ ≤ eLpNorm (cauchyEnergyValue u) 2 (slabMeasure d s T) := (cauchyMollT_memLp hε hrawV).2
  have hnormH : ∀ i, (eLpNorm (fun z => E.Du z i) 2 E.μP).toReal ≤ H i := by
    intro i
    have hraw := cauchyEnergyGradient_coord_memLp u i
    apply ENNReal.toReal_mono hraw.eLpNorm_ne_top
    have heq : (fun z => E.Du z i) = mollT ε univ (fun q => cauchyEnergyGradient u q i) :=
      funext fun z => hEDu i z
    rw [heq]
    exact (eLpNorm_mono_measure _ hμP).trans (cauchyMollT_memLp hε hraw).2
  have hnormG : ∀ i, (eLpNorm (fun z => E.G z i) 2 E.μP).toReal ≤ G i := by
    intro i
    have hraw := hQ i
    apply ENNReal.toReal_mono hraw.eLpNorm_ne_top
    exact (eLpNorm_local_ae_le_global E hμP (hEG i)).trans (cauchyMollT_memLp hε hraw).2
  have hcut := cauchyEnergyData_cutoff_slice_bound E hR htime hphi hcross
  have hG0 : ∀ i, 0 ≤ G i := fun i => ENNReal.toReal_nonneg
  have hR64 : 0 ≤ 64 / R := by positivity
  have hcutM : (∫ x in E.K, E.φ (x, E.t) ^ 2 * E.u (x, E.t) ^ 2) ≤ M := by
    refine hcut.trans ?_
    rw [hMdef]
    gcongr with i hi
    all_goals first | exact hnormG i | exact hnormH i
  -- the ball estimate on `K`, where `ζ = 1`
  have hKsub : K ⊆ E.K := hEK ▸ hKKD
  have hχone : ∀ x ∈ K, E.φ (x, E.t) = 1 := by
    intro x hx
    rw [hEφ]
    simp [φ, (hζ1 x hx).self_of_nhds]
  have hslice : MemLp (fun x => E.u (x, E.t)) 2 (volume.restrict E.K1) :=
    E.hus E.t ⟨E.hst.le, le_rfl⟩
  have hball := cauchyEnergyData_ball_slice_bound E hK.measurableSet hKsub hχone
    (w := w) (fun x => by rw [hEu]) hphi hslice (PDE.Parabolic.Energy.Data.K_subset_K1 E) hcutM
  refine ⟨?_, by simpa only [hEt] using hball⟩
  have h1 : MemLp (fun x => w (x, t)) 2 (volume.restrict E.K1) := by
    simpa only [hEu, hEt] using hslice
  exact h1.mono_measure (Measure.restrict_mono
    (hKsub.trans (PDE.Parabolic.Energy.Data.K_subset_K1 E)) le_rfl)

/-- The source-free case `Q = a∇u` of `exists_domain_mollified_compact_bound_flux`. -/
theorem exists_domain_mollified_compact_bound {U : Set (Vec d)} (hU : IsOpen U)
    {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : CauchyClosure u u₀) (hrep : DomainRepresents U ha f hf u) {K : Set (Vec d)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ cthickening ε₀ K ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ w : Vec d × ℝ → ℝ, Measurable w ∧
        (∀ᵐ z ∂(volume.restrict (interiorSet U ε ×ˢ Icc s T)),
          w z = mollT ε univ (cauchyEnergyValue u) z) ∧
        ∀ t ∈ Ioc s T, MemLp (fun x => w (x, t)) 2 (volume.restrict K) ∧
          (∫ x in K, w (x, t) ^ 2) ≤ M :=
  exists_domain_mollified_compact_bound_flux hU hsT f hf u hclose (isSlabFlux_energyFlux ha u)
      hrep.fluxIdentity hK hKU

/-- **The local slice bound at almost every time.** For a compact `K ⊆ U` there is `M ≥ 0` with
`‖u(·, t)‖_{L²(K)} ≤ √M` for almost every `t ∈ [s, T]`: the limit `ε → 0` of
`exists_domain_mollified_compact_bound` at a fixed time (the mollifications converge in `L²`). -/
theorem domainEnergyValue_ae_slice_bound_flux {U : Set (Vec d)} (hU : IsOpen U)
    {s T : ℝ} (hsT : s < T)
    (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : CauchyClosure u u₀)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) {K : Set (Vec d)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂(volume.restrict (Icc s T)),
      eLpNorm (fun x => cauchyEnergyValue u (x, t)) 2 (volume.restrict K) ≤
        ENNReal.ofReal (Real.sqrt M) := by
  obtain ⟨M, hM, ε₀, hε₀, hε₀1, hε₀U, hbound⟩ :=
    exists_domain_mollified_compact_bound_flux hU hsT f hf u hclose hQ hid hK hKU
  refine ⟨M, hM, ?_⟩
  let ε : ℕ → ℝ := fun n => ε₀ / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < ε n := fun n => div_pos hε₀ (by positivity)
  have hεle : ∀ n, ε n ≤ ε₀ := fun n =>
    div_le_self hε₀.le (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hεle1 : ∀ n, ε n ≤ 1 := fun n => (hεle n).trans hε₀1
  have hεtendsto : Tendsto ε atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε₀
    simp only [mul_zero] at h
    refine h.congr fun n => ?_
    simp only [ε]
    ring
  choose w hw using fun n => hbound (ε n) (hεpos n) (hεle n)
  have hKint : ∀ n, K ⊆ interiorSet U (ε n) := by
    intro n x hx
    exact (closedBall_subset_cthickening hx (ε n)).trans
      ((cthickening_mono (hεle n) K).trans hε₀U)
  -- for almost every `t`, `w n (·, t) = u_{ε n}(·, t)` almost everywhere on `K`, for every `n`
  have hscale : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc s T)), ∀ᵐ x ∂(volume.restrict K),
      w n (x, t) = mollT (ε n) univ (cauchyEnergyValue u) (x, t) := by
    intro n
    have h1 : ∀ᵐ z ∂(volume.restrict (K ×ˢ Icc s T)),
        w n z = mollT (ε n) univ (cauchyEnergyValue u) z :=
      ae_mono (Measure.restrict_mono (prod_mono (hKint n) subset_rfl) le_rfl) (hw n).2.1
    rw [PDE.Parabolic.Energy.volume_restrict_prod] at h1
    exact PDE.Parabolic.Energy.ae_ae_swap h1
  have hall := ae_all_iff.2 hscale
  have hnotS : ∀ᵐ t ∂(volume.restrict (Icc s T)), t ≠ s := by
    refine (ae_restrict_iff' measurableSet_Icc).2 ?_
    have : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ s :=
      (measure_eq_zero_iff_ae_notMem.1 (measure_singleton s)).mono fun t ht => ht
    exact this.mono fun t ht _ => ht
  filter_upwards [cauchyEnergyValue_ae_sliceMemLp u, hall, hnotS,
    ae_restrict_mem (measurableSet_Icc : MeasurableSet (Icc s T))] with t hrawL2 hscaleEq hts ht
  have hst : s < t := lt_of_le_of_ne ht.1 (Ne.symm hts)
  set g : Vec d → ℝ := fun x => cauchyEnergyValue u (x, t) with hg
  have hεconv : Tendsto (fun n => eLpNorm (PDE.wholeSpaceMollify (ε n) g - g) 2 volume) atTop
      (𝓝 0) :=
    PDE.tendsto_eLpNorm_wholeSpaceMollify_sub (p := 2) (by norm_num) (by norm_num) hrawL2
      hεpos hεle1 hεtendsto
  have hmollEq : ∀ n, (fun x : Vec d => mollT (ε n) univ (cauchyEnergyValue u) (x, t)) =
      PDE.wholeSpaceMollify (ε n) g := by
    intro n
    funext x
    simp [mollT, g]
  -- the bound of `w n (·, t)` on `K`
  have hmollBound : ∀ n, eLpNorm (PDE.wholeSpaceMollify (ε n) g) 2 (volume.restrict K) ≤
      ENNReal.ofReal (Real.sqrt M) := by
    intro n
    obtain ⟨hmem, hint⟩ := (hw n).2.2 t ⟨hst, ht.2⟩
    have hsq : (eLpNorm (fun x => w n (x, t)) 2 (volume.restrict K)).toReal ^ 2 ≤ M := by
      rw [PDE.toReal_eLpNorm_two_sq_eq_integral_sq hmem]
      exact hint
    have hroot : (eLpNorm (fun x => w n (x, t)) 2 (volume.restrict K)).toReal ≤ Real.sqrt M :=
      Real.le_sqrt_of_sq_le hsq
    have hsliceEq : (fun x => w n (x, t)) =ᵐ[volume.restrict K]
        PDE.wholeSpaceMollify (ε n) g := by
      filter_upwards [hscaleEq n] with x hx
      rw [hx, ← hmollEq n]
    rw [← eLpNorm_congr_ae hsliceEq, ← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hroot
  have htri : ∀ n, eLpNorm g 2 (volume.restrict K) ≤
      eLpNorm (PDE.wholeSpaceMollify (ε n) g - g) 2 volume + ENNReal.ofReal (Real.sqrt M) := by
    intro n
    have hdecomp : g = -(PDE.wholeSpaceMollify (ε n) g - g) + PDE.wholeSpaceMollify (ε n) g := by
      funext x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
      ring
    calc eLpNorm g 2 (volume.restrict K)
        = eLpNorm (-(PDE.wholeSpaceMollify (ε n) g - g) + PDE.wholeSpaceMollify (ε n) g) 2
            (volume.restrict K) := by rw [← hdecomp]
      _ ≤ eLpNorm (-(PDE.wholeSpaceMollify (ε n) g - g)) 2 (volume.restrict K) +
            eLpNorm (PDE.wholeSpaceMollify (ε n) g) 2 (volume.restrict K) :=
          eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ ≤ eLpNorm (PDE.wholeSpaceMollify (ε n) g - g) 2 volume + ENNReal.ofReal (Real.sqrt M) := by
          rw [eLpNorm_neg]
          exact add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self) (hmollBound n)
  have hsumConv : Tendsto (fun n =>
      eLpNorm (PDE.wholeSpaceMollify (ε n) g - g) 2 volume + ENNReal.ofReal (Real.sqrt M))
      atTop (𝓝 (ENNReal.ofReal (Real.sqrt M))) := by
    simpa using hεconv.add tendsto_const_nhds
  exact ge_of_tendsto hsumConv (Eventually.of_forall htri)

/-- The source-free case `Q = a∇u` of `domainEnergyValue_ae_slice_bound_flux`. -/
theorem domainEnergyValue_ae_slice_bound {U : Set (Vec d)} (hU : IsOpen U)
    {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : CauchyClosure u u₀) (hrep : DomainRepresents U ha f hf u) {K : Set (Vec d)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂(volume.restrict (Icc s T)),
      eLpNorm (fun x => cauchyEnergyValue u (x, t)) 2 (volume.restrict K) ≤
        ENNReal.ofReal (Real.sqrt M) :=
  domainEnergyValue_ae_slice_bound_flux hU hsT f hf u hclose (isSlabFlux_energyFlux ha u)
      hrep.fluxIdentity hK hKU

/-- **The pairings are bounded at every time.** For a compact `K ⊆ U` there is `M ≥ 0` such that for
every `ψ ∈ C¹_c` with `tsupport ψ ⊆ K`, every continuous `v` with `v = ∫ u(·, t) ψ` for almost every
`t ∈ [s, T]` satisfies `|v(t)| ≤ √M ‖ψ‖_{L²}` for EVERY `t ∈ [s, T]`. -/
theorem domain_pairing_bound_flux {U : Set (Vec d)} (hU : IsOpen U)
    {s T : ℝ} (hsT : s < T)
    (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : CauchyClosure u u₀)
    {Q : Vec d × ℝ → Vec d} (hQ : IsSlabFlux s T Q)
    (hid : DomainFluxIdentity U f u Q) {K : Set (Vec d)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ψ : Vec d → ℝ, MemLp ψ 2 (volume : Measure (Vec d)) →
      (∀ x, x ∉ K → ψ x = 0) → ∀ v : ℝ → ℝ, ContinuousOn v (Icc s T) →
      cauchyValuePairing u ψ =ᵐ[volume.restrict (Icc s T)] v →
      ∀ t ∈ Icc s T, |v t| ≤ Real.sqrt M * (eLpNorm ψ 2 volume).toReal := by
  obtain ⟨M, hM, hae⟩ := domainEnergyValue_ae_slice_bound_flux hU hsT f hf u hclose hQ hid hK hKU
  refine ⟨M, hM, fun ψ hψ hψK v hv hpair => ?_⟩
  set c := Real.sqrt M * (eLpNorm ψ 2 volume).toReal with hc
  have hKm : MeasurableSet K := hK.measurableSet
  -- the bound at almost every time
  have hbd : ∀ᵐ t ∂(volume.restrict (Icc s T)), |v t| ≤ c := by
    filter_upwards [hae, hpair, cauchyEnergyValue_ae_sliceMemLp u] with t ht hpt hmem
    rw [← hpt]
    have hsupp : cauchyValuePairing u ψ t = ∫ x in K, cauchyEnergyValue u (x, t) * ψ x := by
      rw [cauchyValuePairing, ← integral_indicator hKm]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, hψK x hx]
    rw [hsupp]
    have hmemK : MemLp (fun x => cauchyEnergyValue u (x, t)) 2 (volume.restrict K) :=
      hmem.mono_measure Measure.restrict_le_self
    refine (PDE.abs_integral_mul_le_eLpNorm_two hmemK
      (hψ.mono_measure Measure.restrict_le_self)).trans ?_
    have h1 : (eLpNorm (fun x => cauchyEnergyValue u (x, t)) 2 (volume.restrict K)).toReal ≤
        Real.sqrt M := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
      rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg M)] at this
    have h2 : (eLpNorm ψ 2 (volume.restrict K)).toReal ≤ (eLpNorm ψ 2 volume).toReal :=
      ENNReal.toReal_mono hψ.eLpNorm_ne_top (eLpNorm_mono_measure _ Measure.restrict_le_self)
    exact mul_le_mul h1 h2 ENNReal.toReal_nonneg (Real.sqrt_nonneg M)
  -- every time, by continuity
  have hcont : ContinuousOn (fun t => max (|v t| - c) 0) (Icc s T) :=
    ContinuousOn.sup' (hv.abs.sub continuousOn_const) continuousOn_const
  have hzero : (fun t => max (|v t| - c) 0) =ᵐ[volume.restrict (Icc s T)] fun _ => (0 : ℝ) := by
    filter_upwards [hbd] with t ht
    exact max_eq_right (by linarith)
  intro t ht
  have h := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hsT.ne hzero hcont continuousOn_const ht
  simp only at h
  have := le_max_left (|v t| - c) 0
  linarith

/-- The source-free case `Q = a∇u` of `domain_pairing_bound_flux`. -/
theorem domain_pairing_bound {U : Set (Vec d)} (hU : IsOpen U)
    {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) {u₀ : CauchyY d}
    (hclose : CauchyClosure u u₀) (hrep : DomainRepresents U ha f hf u) {K : Set (Vec d)}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ψ : Vec d → ℝ, MemLp ψ 2 (volume : Measure (Vec d)) →
      (∀ x, x ∉ K → ψ x = 0) → ∀ v : ℝ → ℝ, ContinuousOn v (Icc s T) →
      cauchyValuePairing u ψ =ᵐ[volume.restrict (Icc s T)] v →
      ∀ t ∈ Icc s T, |v t| ≤ Real.sqrt M * (eLpNorm ψ 2 volume).toReal :=
  domain_pairing_bound_flux hU hsT f hf u hclose (isSlabFlux_energyFlux ha u) hrep.fluxIdentity hK
      hKU

end QSH.CauchyDirichlet
