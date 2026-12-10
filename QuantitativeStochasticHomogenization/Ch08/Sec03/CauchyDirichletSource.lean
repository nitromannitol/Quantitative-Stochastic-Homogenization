import QuantitativeStochasticHomogenization.AppE.CauchyDirichletSlices

/-!
# The Cauchy–Dirichlet problem on a domain with a source: the Lions pair and its weak identity

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, the existence for the Cauchy–Dirichlet problem (`cauchy_dirichlet_existence_statement`,
plan row T7). Filled gap: no printed proof (the analogue of the elliptic Dirichlet problem in the
proof of Theorem 3.3).

The difference `z = f - u` solves `∂ₜz = ∇·(A∇z + H)` with zero lateral and initial data. This
file gives the parts of its construction with the source `H` that follow the source-free ones of
`AppE/CauchyDirichletLions.lean`:

* `exists_domain_lions_pair_sourceDatum`: Lions' projection theorem on the tests of `U` with the datum
  `(F, f)` in place of `(0, f)`: `⟪u, Tφ⟫ = ⟪F, Jφ⟫ + ⟪f, γφ⟫`
  (`lions_representation_with_norm_bound` for the joint graph map, as in
  `lions_representation_initial_trace_components_norm_bound`);
* the slices of the Lions field lie in `H¹₀(U)` for almost every time: this is
  `domainClosure_ae_energySliceH01`, which uses only the closure, so it applies unchanged;
* `domain_testIdentity_source`, `domain_interiorWeakEquation_source`: the undamped weak identity
  with the source term `-∫ H·∇φ`, for `F = (0, -e^{-(t-s)} H)` (copies of `domain_testIdentity`
  and `domain_interiorWeakEquation`);
* `memLp_domainSourceFun`: that `F` is in `L²` when `H` is.
-/

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

namespace QSH.CauchyDirichlet

open PDE.Parabolic.Lions

variable {d : ℕ}

/-- The representation property with the source datum `F` against the tests of `U`. -/
def DomainRepresentsSourceDatum (U : Set (Vec d)) {lam Lam s T : ℝ} {a : PDE.ParCoeffField d}
    (ha : PDE.IsParabolicCoeff lam Lam a univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (F u : CauchyX d s T) : Prop :=
  ∀ φ : domainTestSpace U s T,
    inner ℝ u (cauchyT (c := 1) ha (φ : CauchyTestSpace d s T)) =
      inner ℝ F (cauchyJ (φ : CauchyTestSpace d s T)) +
        inner ℝ (hf.toLp f) (cauchyGamma (φ : CauchyTestSpace d s T))

section Abstract

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `lions_representation_initial_trace_components_norm_bound` with the datum `(F, f)` in place of
`(0, f)`: `⟪z, Tφ⟫ = ⟪F, Jφ⟫ + ⟪f, γφ⟫` (same proof). -/
theorem lions_representation_source (J T : V →ₗ[ℝ] X) (γ : V →ₗ[ℝ] Y) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ φ, α * (‖J φ‖ ^ 2 + ‖γ φ‖ ^ 2) ≤ ⟪J φ, T φ⟫_ℝ) (F : X) (f : Y) :
    ∃ z : X, ∃ z₀ : Y,
      WithLp.toLp 2 (z, z₀) ∈ (LinearMap.range (initialTraceMap J γ)).topologicalClosure ∧
      (∀ φ, ⟪z, T φ⟫_ℝ = ⟪F, J φ⟫_ℝ + ⟪f, γ φ⟫_ℝ) ∧
      ‖WithLp.toLp 2 (z, z₀)‖ ≤ ‖WithLp.toLp 2 (F, f)‖ / α := by
  let J' : V →ₗ[ℝ] WithLp 2 (X × Y) := initialTraceMap J γ
  let T' : V →ₗ[ℝ] WithLp 2 (X × Y) := initialTraceOperator T
  have hcoer' : ∀ φ, α * ‖J' φ‖ ^ 2 ≤ ⟪J' φ, T' φ⟫_ℝ := by
    intro φ
    have hnorm : ‖J' φ‖ ^ 2 = ‖J φ‖ ^ 2 + ‖γ φ‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [hnorm, WithLp.prod_inner_apply]
    simpa [J', T', initialTraceMap, initialTraceOperator] using hcoer φ
  obtain ⟨w, hw, hrep, hnorm⟩ :=
    lions_representation_with_norm_bound J' T' hα hcoer' (WithLp.toLp 2 (F, f))
  let p := WithLp.ofLp w
  refine ⟨p.1, p.2, ?_, ?_, ?_⟩
  · change WithLp.toLp 2 (WithLp.ofLp w) ∈ _
    simpa using hw
  · intro φ
    have h := hrep φ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
    simpa [p, J', T', initialTraceMap, initialTraceOperator] using h
  · have hp : WithLp.toLp 2 (p.1, p.2) = w := by
      change WithLp.toLp 2 (WithLp.ofLp w) = w
      simp
    rw [hp]
    exact hnorm

/-- `lions_representation_source` for the restriction of the maps to a subspace `S` of the
tests (as `lions_representation_restrict`). -/
theorem lions_representation_source_restrict (S : Submodule ℝ V)
    (J T : V →ₗ[ℝ] X) (γ : V →ₗ[ℝ] Y) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ φ, α * (‖J φ‖ ^ 2 + ‖γ φ‖ ^ 2) ≤ ⟪J φ, T φ⟫_ℝ) (F : X) (f : Y) :
    ∃ z : X, ∃ z₀ : Y,
      WithLp.toLp 2 (z, z₀) ∈
        (LinearMap.range (initialTraceMap (J.comp S.subtype) (γ.comp S.subtype))).topologicalClosure ∧
      (∀ φ : S, ⟪z, T φ⟫_ℝ = ⟪F, J φ⟫_ℝ + ⟪f, γ φ⟫_ℝ) ∧
      ‖WithLp.toLp 2 (z, z₀)‖ ≤ ‖WithLp.toLp 2 (F, f)‖ / α :=
  lions_representation_source (J.comp S.subtype) (T.comp S.subtype) (γ.comp S.subtype) hα
    (fun φ => hcoer φ) F f

end Abstract

/-- **Lions' projection theorem on the tests of `U` with a source**: for `F ∈ X` and `f ∈ L²` there
is a pair `(u, u₀)` in the closure of the joint graph over the tests of `U` with
`⟪u, Tφ⟫ = ⟪F, Jφ⟫ + ⟪f, γφ⟫` for every test `φ` of `U`, and `‖(u, u₀)‖ ≤ ‖(F, f)‖ / min(λ, 1/2)`. -/
theorem exists_domain_lions_pair_sourceDatum (U : Set (Vec d)) {lam Lam s T : ℝ}
    {a : PDE.ParCoeffField d} (hsT : s < T) (ha : PDE.IsParabolicCoeff lam Lam a univ (Icc s T))
    (F : CauchyX d s T) (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d))) :
    ∃ u : CauchyX d s T, ∃ u₀ : CauchyY d,
      WithLp.toLp 2 (u, u₀) ∈ (LinearMap.range (domainTraceMap U s T)).topologicalClosure ∧
      DomainRepresentsSourceDatum U ha f hf F u ∧
      ‖WithLp.toLp 2 (u, u₀)‖ ≤ ‖WithLp.toLp 2 (F, hf.toLp f)‖ / min lam (1 / 2 : ℝ) := by
  obtain ⟨hα, hcoer⟩ := cauchy_coercivity hsT ha
  obtain ⟨u, u₀, hclose, hrep, hnorm⟩ := lions_representation_source_restrict
    (domainTestSpace U s T) (cauchyJ (d := d) (s := s) (T := T)) (cauchyT (c := 1) ha)
    (cauchyGamma (d := d) (s := s) (T := T)) hα hcoer F (hf.toLp f)
  refine ⟨u, u₀, ?_, hrep, hnorm⟩
  rw [domainTraceMap_eq]
  exact hclose

/-- **The source datum** `F = (0, -e^{-(t-s)} H)` of the undamped source `∇·H`. -/
def domainSourceFun (s : ℝ) (H : Vec d × ℝ → Vec d) (z : Vec d × ℝ) :
    WithLp 2 (ℝ × PDE.HilbertVec d) :=
  WithLp.toLp 2 (0, PDE.Vec.toHilbertVec (-Real.exp (-(z.2 - s)) • H z))

/-- The source datum is in `L²` of the slab when `H` is. -/
theorem memLp_domainSourceFun {s T : ℝ} {H : Vec d × ℝ → Vec d}
    (hH : MemLp (fun z => PDE.Vec.toHilbertVec (H z)) 2 (slabMeasure d s T)) :
    MemLp (domainSourceFun s H) 2 (slabMeasure d s T) := by
  let L : PDE.HilbertVec d →L[ℝ] WithLp 2 (ℝ × PDE.HilbertVec d) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (PDE.HilbertVec d)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ ℝ (PDE.HilbertVec d))
  have hc : Continuous fun z : Vec d × ℝ => -Real.exp (-(z.2 - s)) := by fun_prop
  have hm : MemLp (fun z => (-Real.exp (-(z.2 - s))) • PDE.Vec.toHilbertVec (H z)) 2
      (slabMeasure d s T) := by
    refine hH.of_le (hc.aestronglyMeasurable.smul hH.aestronglyMeasurable) ?_
    have hmeas : MeasurableSet ((univ : Set (Vec d)) ×ˢ Icc s T) :=
      MeasurableSet.univ.prod measurableSet_Icc
    filter_upwards [ae_restrict_mem hmeas] with z hz
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_neg, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith [hz.2.1]
  have heq : domainSourceFun s H =
      fun z => L ((-Real.exp (-(z.2 - s))) • PDE.Vec.toHilbertVec (H z)) := by
    funext z
    simp [L, domainSourceFun, PDE.Vec.toHilbertVec]
  rw [heq]
  exact L.comp_memLp' hm

private theorem vecDot_matVecMul_transpose_src (x y : Vec d) (A : PDE.Mat d) :
    PDE.vecDot x (PDE.matVecMul (PDE.matTranspose A) y) =
      PDE.vecDot (PDE.matVecMul A x) y := by
  calc
    PDE.vecDot x (PDE.matVecMul (PDE.matTranspose A) y) =
      ∑ i : Fin d, ∑ j : Fin d, x i * (A j i * y j) := by
      unfold PDE.vecDot PDE.matVecMul PDE.matTranspose
      congr with i
      rw [Finset.mul_sum]
      simp only [Matrix.transpose_apply]
    _ = ∑ j, ∑ i, (A j i * x i) * y j := by
      rw [Finset.sum_comm]
      congr with j
      congr with i
      ring
    _ = ∑ j, (∑ i, A j i * x i) * y j := by
      congr with j
      exact (Finset.sum_mul Finset.univ (fun i => A j i * x i) (y j)).symm
    _ = PDE.vecDot (PDE.matVecMul A x) y := rfl

private theorem real_inner_src (x y : ℝ) : inner ℝ x y = x * y := by
  simp [inner]
  ring

private theorem timeShift_contDiff_src {s : ℝ} :
    ContDiff ℝ 1 (fun z : Vec d × ℝ => z.2 - s) := by
  have hfst : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d × ℝ => z.2) := contDiff_snd
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Vec d × ℝ => s) := contDiff_const
  exact (hfst.sub hc).of_le (by norm_num)

private theorem weight_contDiff_src {s : ℝ} :
    ContDiff ℝ 1 (cauchyWeight (s := s) : Vec d × ℝ → ℝ) := by
  change ContDiff ℝ 1 (Real.exp ∘ fun z : Vec d × ℝ => z.2 - s)
  have hexpTop : ContDiff ℝ (⊤ : ℕ∞) Real.exp := Real.contDiff_exp
  exact (hexpTop.of_le (by norm_num)).comp timeShift_contDiff_src

private theorem weight_timeDeriv_src {s : ℝ} (z : Vec d × ℝ) :
    PDE.parTimeDeriv (cauchyWeight (s := s) : Vec d × ℝ → ℝ) z =
      cauchyWeight (s := s) z := by
  have hw := timeShift_contDiff_src (d := d) (s := s)
  have hexp : ContDiff ℝ 1 Real.exp :=
    (Real.contDiff_exp : ContDiff ℝ (⊤ : ℕ∞) Real.exp).of_le (by norm_num)
  change PDE.parTimeDeriv (Real.exp ∘ fun y : Vec d × ℝ => y.2 - s) z = _
  rw [PDE.Parabolic.Chain.parTimeDeriv_comp hexp hw z]
  simp [cauchyWeight, PDE.parTimeDeriv, fderiv_sub_const, fderiv_snd, Real.deriv_exp]

private theorem weight_spaceGrad_src {s : ℝ} (z : Vec d × ℝ) :
    PDE.parSpaceGrad (cauchyWeight (s := s) : Vec d × ℝ → ℝ) z = 0 := by
  have hw := timeShift_contDiff_src (d := d) (s := s)
  have hexp : ContDiff ℝ 1 Real.exp :=
    (Real.contDiff_exp : ContDiff ℝ (⊤ : ℕ∞) Real.exp).of_le (by norm_num)
  change PDE.parSpaceGrad (Real.exp ∘ fun y : Vec d × ℝ => y.2 - s) z = _
  rw [PDE.Parabolic.Chain.parSpaceGrad_comp hexp hw z]
  have hwspace : PDE.parSpaceGrad (fun y : Vec d × ℝ => y.2 - s) z = 0 := by
    ext i
    simp [PDE.parSpaceGrad, fderiv_sub_const, fderiv_snd]
  simp [hwspace]

private theorem weightedTestSpaceGrad_src {s : ℝ}
    (φ : Vec d × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (z : Vec d × ℝ) :
    PDE.parSpaceGrad (fun y => cauchyWeight (s := s) y * φ y) z =
      cauchyWeight (s := s) z • PDE.parSpaceGrad φ z := by
  rw [PDE.Parabolic.Chain.parSpaceGrad_mul weight_contDiff_src hφ z, weight_spaceGrad_src]
  simp

private theorem weightedTestTimeDeriv_src {s : ℝ}
    (φ : Vec d × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun y => cauchyWeight (s := s) y * φ y) z =
      cauchyWeight (s := s) z * PDE.parTimeDeriv φ z +
        cauchyWeight (s := s) z * φ z := by
  rw [PDE.Parabolic.Chain.parTimeDeriv_mul weight_contDiff_src hφ z, weight_timeDeriv_src (s := s) z]
  ring

private theorem weightedTest_hasCompactSupport_src {s : ℝ}
    {φ : Vec d × ℝ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun z => cauchyWeight (s := s) z * φ z) := by
  apply HasCompactSupport.of_support_subset_isCompact hφ.isCompact
  intro z hz
  by_contra hzφ
  exact hz (by simp [image_eq_zero_of_notMem_tsupport hzφ])


/-- The pairing of the source datum with the graph of the weighted test `e^{t-s} φ` is
`-H·∇φ`, pointwise. -/
private theorem inner_domainSourceFun_weighted {s : ℝ} (H : Vec d × ℝ → Vec d)
    (φ : Vec d × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (z : Vec d × ℝ) :
    inner ℝ (domainSourceFun s H z)
        (cauchyJFun (fun y => cauchyWeight (s := s) y * φ y) z) =
      -PDE.vecDot (H z) (PDE.parSpaceGrad φ z) := by
  rw [cauchyJFun, domainSourceFun, WithLp.prod_inner_apply]
  simp only [inner_zero_left, zero_add]
  rw [weightedTestSpaceGrad_src φ hφ z, PDE.inner_toHilbertVec_eq_vecDot]
  have hw : Real.exp (-(z.2 - s)) * cauchyWeight (s := s) z = 1 := by
    rw [cauchyWeight, ← Real.exp_add]
    simp
  simp only [PDE.vecDot, Pi.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  linear_combination (-(H z i * PDE.parSpaceGrad φ z i)) * hw

/-- **The undamped weak identity with a source against the tests of `U`** (copy of
`domain_testIdentity`): for the Lions field `u` of the datum `(F, f)` with
`F = (0, -e^{-(t-s)} H)`, every test `φ` of `U` satisfies
`∫ (-u ∂ₜφ + a∇u·∇φ) = -∫ H·∇φ + ∫ f φ(·, s)` on `ℝ^d × [s, T]`. -/
theorem domain_testIdentity_source (U : Set (Vec d)) {lam Lam s T : ℝ} {a : PDE.ParCoeffField d}
    (ha : PDE.IsParabolicCoeff lam Lam a univ (Icc s T))
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d))) (H : Vec d × ℝ → Vec d)
    (F : CauchyX d s T) (hF : F =ᵐ[slabMeasure d s T] domainSourceFun s H)
    (u : CauchyX d s T) (hrep : DomainRepresentsSourceDatum U ha f hf F u)
    (φ : domainTestSpace U s T) :
    ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
      -(cauchyEnergyValue u z *
          PDE.parTimeDeriv ((φ : CauchyTestSpace d s T) : Vec d × ℝ → ℝ) z) +
        PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z))
          (PDE.parSpaceGrad ((φ : CauchyTestSpace d s T) : Vec d × ℝ → ℝ) z) =
      (∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
        -PDE.vecDot (H z) (PDE.parSpaceGrad ((φ : CauchyTestSpace d s T) : Vec d × ℝ → ℝ) z)) +
      ∫ x, f x * ((φ : CauchyTestSpace d s T) : Vec d × ℝ → ℝ) (x, s) := by
  let φ₀ : CauchyTestSpace d s T := φ
  let φfun : Vec d × ℝ → ℝ := φ₀
  let Φ₀ : CauchyTestSpace d s T := ⟨
    (fun z => cauchyWeight (s := s) z * φfun z), by
      refine ⟨(weight_contDiff_src.mul φ₀.property.1),
        weightedTest_hasCompactSupport_src φ₀.property.2.1, ?_⟩
      intro x
      simp [φfun, cauchyWeight, φ₀.property.2.2 x]
    ⟩
  have hΦU : Φ₀ ∈ domainTestSpace U s T := by
    obtain ⟨K, hK, hKU, hzero⟩ := φ.property
    refine ⟨K, hK, hKU, fun z hz => ?_⟩
    change cauchyWeight (s := s) z * φfun z = 0
    rw [show φfun z = 0 from hzero z hz, mul_zero]
  let Φ : domainTestSpace U s T := ⟨Φ₀, hΦU⟩
  have htrace : inner ℝ (hf.toLp f) (cauchyGamma Φ₀) =
      ∫ x, f x * φfun (x, s) := by
    rw [cauchyGamma_apply, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, (cauchyTraceFun_memLp Φ₀).coeFn_toLp] with x hx hftrace
    rw [hx, hftrace]
    simp [cauchyTraceFun, Φ₀, φfun, cauchyWeight]
    ring
  have hsource : inner ℝ F (cauchyJ Φ₀) =
      ∫ z, -PDE.vecDot (H z) (PDE.parSpaceGrad φfun z) ∂slabMeasure d s T := by
    rw [cauchyJ_apply, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF, (cauchyJFun_memLp Φ₀).coeFn_toLp] with z hz hJ
    rw [hz, hJ]
    exact inner_domainSourceFun_weighted H φfun φ₀.property.1 z
  have hTmem := cauchyTFun_memLp (c := 1) ha Φ₀
  have hinner : inner ℝ u (cauchyT (c := 1) ha Φ₀) =
      ∫ z, inner ℝ (u z) (cauchyTFun 1 a (Φ₀ : Vec d × ℝ → ℝ) z)
        ∂slabMeasure d s T := by
    rw [cauchyT_apply, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hTmem.coeFn_toLp] with z hz
    rw [hz]
  have hpoint (z : Vec d × ℝ) :
      inner ℝ (u z) (cauchyTFun 1 a (Φ₀ : Vec d × ℝ → ℝ) z) =
        -(cauchyEnergyValue u z * PDE.parTimeDeriv φfun z) +
          PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z))
            (PDE.parSpaceGrad φfun z) := by
    rw [cauchyTFun, WithLp.prod_inner_apply]
    simp only [Φ₀, cauchyEnergyValue, cauchyEnergyGradient,
      cauchyJointValue, cauchyJointGradient]
    have hspace := weightedTestSpaceGrad_src (s := s) φfun φ₀.property.1 z
    have htime := weightedTestTimeDeriv_src (s := s) φfun φ₀.property.1 z
    rw [htime, hspace]
    rw [← PDE.Vec.toHilbertVec_toVec ((u z).ofLp.2), PDE.inner_toHilbertVec_eq_vecDot,
      vecDot_matVecMul_transpose_src]
    have hmatrix : PDE.matVecMul (a z) (cauchyWeight (s := s) z • (u z).snd.toVec) =
        cauchyWeight (s := s) z • PDE.matVecMul (a z) (u z).snd.toVec := by
      ext i
      simp only [PDE.matVecMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [hmatrix]
    have hvec (m g : Vec d) (w : ℝ) : PDE.vecDot (w • m) g = w * PDE.vecDot m g := by
      rw [PDE.vecDot_comm, PDE.Parabolic.WeakSlice.vecDot_smul_right', PDE.vecDot_comm]
    rw [PDE.Parabolic.WeakSlice.vecDot_smul_right', hvec]
    rw [real_inner_src]
    simp only [WithLp.fst, WithLp.snd]
    ring_nf
  have hglobal : ∫ z, -(cauchyEnergyValue u z * PDE.parTimeDeriv φfun z) +
      PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z))
        (PDE.parSpaceGrad φfun z) ∂slabMeasure d s T =
      (∫ z, -PDE.vecDot (H z) (PDE.parSpaceGrad φfun z) ∂slabMeasure d s T) +
        ∫ x, f x * φfun (x, s) := by
    calc
      ∫ z, -(cauchyEnergyValue u z * PDE.parTimeDeriv φfun z) +
          PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z))
            (PDE.parSpaceGrad φfun z) ∂slabMeasure d s T =
        ∫ z, inner ℝ (u z) (cauchyTFun 1 a (Φ₀ : Vec d × ℝ → ℝ) z)
            ∂slabMeasure d s T := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun z => (hpoint z).symm
      _ = inner ℝ u (cauchyT (c := 1) ha Φ₀) := hinner.symm
      _ = inner ℝ F (cauchyJ Φ₀) + inner ℝ (hf.toLp f) (cauchyGamma Φ₀) := hrep Φ
      _ = _ := by rw [hsource, htrace]
  simpa only [slabMeasure] using hglobal

/-- **The weak equation with a source in the interior of `(s, T) × U`** (copy of
`domain_interiorWeakEquation`): `∫ (-u ∂ₜφ + a∇u·∇φ) = -∫ H·∇φ` for the tests of
`U × (s, T)`. -/
theorem domain_interiorWeakEquation_source (U : Set (Vec d)) {lam Lam s T : ℝ}
    {a : PDE.ParCoeffField d} (ha : PDE.IsParabolicCoeff lam Lam a univ (Icc s T))
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d))) (H : Vec d × ℝ → Vec d)
    (F : CauchyX d s T) (hF : F =ᵐ[slabMeasure d s T] domainSourceFun s H)
    (u : CauchyX d s T) (hrep : DomainRepresentsSourceDatum U ha f hf F u)
    (φ : PDE.ParTestFunction U (interior (Icc s T))) :
    ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
      -(cauchyEnergyValue u z * PDE.parTimeDeriv φ.toFun z) +
        PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z))
          (PDE.parSpaceGrad φ.toFun z) =
      ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T, -PDE.vecDot (H z) (PDE.parSpaceGrad φ.toFun z) := by
  have hsnot : s ∉ interior (Icc s T) := by
    rw [interior_Icc]
    simp
  have hTnot : T ∉ interior (Icc s T) := by
    rw [interior_Icc]
    simp
  let ψ₀ : CauchyTestSpace d s T := ⟨φ.toFun, by
    refine ⟨φ.contDiff, φ.hasCompactSupport, ?_⟩
    intro x
    have hznot : (x, T) ∉ tsupport φ.toFun := fun hz => hTnot ((φ.tsupport_subset hz).2)
    exact image_eq_zero_of_notMem_tsupport hznot⟩
  have hψU : ψ₀ ∈ domainTestSpace U s T := by
    refine ⟨Prod.fst '' tsupport φ.toFun, φ.hasCompactSupport.isCompact.image continuous_fst,
      ?_, fun z hz => ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact (φ.tsupport_subset hw).1
    · change φ.toFun z = 0
      exact image_eq_zero_of_notMem_tsupport fun hzs => hz ⟨z, hzs, rfl⟩
  have h := domain_testIdentity_source U ha f hf H F hF u hrep ⟨ψ₀, hψU⟩
  have hz : ∫ x, f x * (ψ₀ : Vec d × ℝ → ℝ) (x, s) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    have hxs : (x, s) ∉ tsupport φ.toFun := fun hz => hsnot ((φ.tsupport_subset hz).2)
    change f x * φ.toFun (x, s) = 0
    rw [image_eq_zero_of_notMem_tsupport hxs, mul_zero]
  rw [h, hz, add_zero]

end QSH.CauchyDirichlet
