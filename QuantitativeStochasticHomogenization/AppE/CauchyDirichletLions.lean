import QuantitativeStochasticHomogenization.AppE.MaximumPrinciple
import EllipticRegularity.Parabolic.Cauchy.Lions.Existence
import EllipticRegularity.Parabolic.Cauchy.Lions.WeakEquation

/-!
# The Cauchy–Dirichlet problem on `(s, T) × U`: Lions' projection theorem on the tests of `U`

Library lemmas (no book statement), the existence input of Lemma E.8, Step 1 (AKM.txt 30656–30667:
"let `u_δ` solve (E.34)"). We restrict the whole-space Lions construction of the
`elliptic_regularity` library (`PDE.Parabolic.Lions`, the maps `cauchyJ`, `cauchyT`, `cauchyGamma`
on `CauchyTestSpace`) to the tests whose spatial support lies in a compact subset of an open set
`U` (`domainTestSpace`). The coercivity `cauchy_coercivity` restricts, and the abstract theorem
`lions_representation_initial_trace_components_norm_bound` gives a pair `(u, u₀)` in the closure
of the joint graph over the tests of `U`, solving the (damped) equation against every test of `U`,
with the norm bound `‖(u, u₀)‖ ≤ ‖f‖ / min(λ, 1/2)` (`exists_domain_lions_pair`). The closure over
the tests of `U` lies in the whole-space closure (`domain_closure_le`), so every property of the
library that uses only the closure applies to `u`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section

namespace QSH.CauchyDirichlet

open PDE.Parabolic.Lions

variable {d : ℕ}

/-- **The tests of `U`**: the Cauchy tests (`C¹`, compact support, zero at the final time) whose
spatial support lies in a compact subset of `U`. -/
def domainTestSpace (U : Set (Vec d)) (s T : ℝ) : Submodule ℝ (CauchyTestSpace d s T) where
  carrier := {φ | ∃ K : Set (Vec d), IsCompact K ∧ K ⊆ U ∧
    ∀ z : Vec d × ℝ, z.1 ∉ K → (φ : Vec d × ℝ → ℝ) z = 0}
  add_mem' := by
    rintro φ ψ ⟨K₁, hK₁, hK₁U, h₁⟩ ⟨K₂, hK₂, hK₂U, h₂⟩
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, union_subset hK₁U hK₂U, fun z hz => ?_⟩
    rw [mem_union, not_or] at hz
    change (φ : Vec d × ℝ → ℝ) z + (ψ : Vec d × ℝ → ℝ) z = 0
    rw [h₁ z hz.1, h₂ z hz.2, add_zero]
  zero_mem' := ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c φ ⟨K, hK, hKU, h⟩
    refine ⟨K, hK, hKU, fun z hz => ?_⟩
    change c * (φ : Vec d × ℝ → ℝ) z = 0
    rw [h z hz, mul_zero]

/-- The graph map `φ ↦ ((φ, ∇φ), φ(·, s))` restricted to the tests of `U`. -/
def domainTraceMap (U : Set (Vec d)) (s T : ℝ) :
    domainTestSpace U s T →ₗ[ℝ] WithLp 2 (CauchyX d s T × CauchyY d) :=
  initialTraceMap (V := domainTestSpace U s T) ((cauchyJ (d := d) (s := s) (T := T)).comp (domainTestSpace U s T).subtype)
    ((cauchyGamma (d := d) (s := s) (T := T)).comp (domainTestSpace U s T).subtype)

/-- `domainTraceMap` unfolded: the initial-trace map of the restricted `J` and `γ`. -/
theorem domainTraceMap_eq (U : Set (Vec d)) (s T : ℝ) :
    domainTraceMap U s T =
      initialTraceMap (V := domainTestSpace U s T)
        ((cauchyJ (d := d) (s := s) (T := T)).comp (domainTestSpace U s T).subtype)
        ((cauchyGamma (d := d) (s := s) (T := T)).comp (domainTestSpace U s T).subtype) := rfl

/-- `domainTraceMap` at a test of `U` is the whole-space graph map at the same test. -/
theorem domainTraceMap_apply (U : Set (Vec d)) (s T : ℝ) (φ : domainTestSpace U s T) :
    domainTraceMap U s T φ =
      initialTraceMap (cauchyJ (d := d) (s := s) (T := T)) (cauchyGamma (d := d) (s := s) (T := T))
        (φ : CauchyTestSpace d s T) := rfl

/-- **The closure over the tests of `U` lies in the whole-space closure.** -/
theorem domain_closure_le (U : Set (Vec d)) (s T : ℝ) :
    (LinearMap.range (domainTraceMap U s T)).topologicalClosure ≤
      (LinearMap.range (initialTraceMap (cauchyJ (d := d) (s := s) (T := T))
        (cauchyGamma (d := d) (s := s) (T := T)))).topologicalClosure := by
  refine Submodule.topologicalClosure_mono ?_
  rintro w ⟨φ, rfl⟩
  exact ⟨(φ : CauchyTestSpace d s T), (domainTraceMap_apply U s T φ).symm⟩

/-- The representation property against the tests of `U`. -/
def DomainRepresents (U : Set (Vec d)) {lam Lam s T : ℝ} {a : PDE.ParCoeffField d}
    (ha : PDE.IsParabolicCoeff lam Lam a univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) (u : CauchyX d s T) : Prop :=
  ∀ φ : domainTestSpace U s T,
    inner ℝ u (cauchyT (c := 1) ha (φ : CauchyTestSpace d s T)) =
      inner ℝ (hf.toLp f) (cauchyGamma (φ : CauchyTestSpace d s T))

/-- **`L²` flux fields on the slab** (library fill for the source term, no book step): the
coordinates of `Φ` are in `L²((s, T) × ℝ^d)`. The source-free flux is `a∇u`
(`isSlabFlux_energyFlux`, in `CauchyDirichletPairing`); with a source `H` it is `a∇u + H`. -/
def IsSlabFlux (s T : ℝ) (Φ : Vec d × ℝ → Vec d) : Prop :=
  ∀ i, MemLp (fun z => Φ z i) 2 (slabMeasure d s T)

/-- **The weak identity with flux `Φ` against the tests of `U`** (library fill for the source
term, no book step): `∫ -u ∂ₜφ + Φ·∇φ = ∫ f φ(·, s)` for every test `φ` of `U`, `u` the energy
value of the Lions field. For `Φ = a∇u` it is the consequence `domain_testIdentity` of
`DomainRepresents`; for `Φ = a∇u + H` it is the equation `∂ₜu = ∇·(a∇u + H)`. -/
def DomainFluxIdentity (U : Set (Vec d)) {s T : ℝ} (f : Vec d → ℝ) (u : CauchyX d s T)
    (Φ : Vec d × ℝ → Vec d) : Prop :=
  ∀ φ : domainTestSpace U s T,
    ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
      -(cauchyEnergyValue u z *
          PDE.parTimeDeriv ((φ : CauchyTestSpace d s T) : Vec d × ℝ → ℝ) z) +
        PDE.vecDot (Φ z) (PDE.parSpaceGrad ((φ : CauchyTestSpace d s T) : Vec d × ℝ → ℝ) z) =
      ∫ x, f x * ((φ : CauchyTestSpace d s T) : Vec d × ℝ → ℝ) (x, s)

section Abstract

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `lions_representation_initial_trace_components_norm_bound` for the restriction of the maps
to a subspace `S` of the tests: the coercivity restricts. -/
theorem lions_representation_restrict (S : Submodule ℝ V)
    (J T : V →ₗ[ℝ] X) (γ : V →ₗ[ℝ] Y) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ φ, α * (‖J φ‖ ^ 2 + ‖γ φ‖ ^ 2) ≤ ⟪J φ, T φ⟫_ℝ) (f : Y) :
    ∃ z : X, ∃ z₀ : Y,
      WithLp.toLp 2 (z, z₀) ∈
        (LinearMap.range (initialTraceMap (J.comp S.subtype) (γ.comp S.subtype))).topologicalClosure ∧
      (∀ φ : S, ⟪z, T φ⟫_ℝ = ⟪f, γ φ⟫_ℝ) ∧
      ‖WithLp.toLp 2 (z, z₀)‖ ≤ ‖f‖ / α :=
  lions_representation_initial_trace_components_norm_bound (J.comp S.subtype) (T.comp S.subtype)
    (γ.comp S.subtype) hα (fun φ => hcoer φ) f

/-- `lions_representation_restrict` with the right side `(g, f)` paired with the joint graph
`(Jφ, γφ)` (library fill for the source term). -/
theorem lions_representation_restrict_pair (S : Submodule ℝ V)
    (J T : V →ₗ[ℝ] X) (γ : V →ₗ[ℝ] Y) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ φ, α * (‖J φ‖ ^ 2 + ‖γ φ‖ ^ 2) ≤ ⟪J φ, T φ⟫_ℝ) (g : X) (f : Y) :
    ∃ z : X, ∃ z₀ : Y,
      WithLp.toLp 2 (z, z₀) ∈
        (LinearMap.range
          (initialTraceMap (J.comp S.subtype) (γ.comp S.subtype))).topologicalClosure ∧
      ∀ φ : S, ⟪z, T φ⟫_ℝ = ⟪f, γ φ⟫_ℝ + ⟪g, J φ⟫_ℝ := by
  have hcoer' : ∀ φ : S, α * ‖initialTraceMap (J.comp S.subtype) (γ.comp S.subtype) φ‖ ^ 2 ≤
      ⟪initialTraceMap (J.comp S.subtype) (γ.comp S.subtype) φ,
        initialTraceOperator (Y := Y) (T.comp S.subtype) φ⟫_ℝ := by
    intro φ
    have hnorm : ‖initialTraceMap (J.comp S.subtype) (γ.comp S.subtype) φ‖ ^ 2 =
        ‖J φ‖ ^ 2 + ‖γ φ‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      rfl
    rw [hnorm, WithLp.prod_inner_apply]
    simpa [initialTraceMap, initialTraceOperator] using hcoer φ
  obtain ⟨w, hw, hrep, -⟩ := lions_representation_with_norm_bound
    (initialTraceMap (J.comp S.subtype) (γ.comp S.subtype))
    (initialTraceOperator (Y := Y) (T.comp S.subtype)) hα hcoer' (WithLp.toLp 2 (g, f))
  refine ⟨(WithLp.ofLp w).1, (WithLp.ofLp w).2, ?_, fun φ => ?_⟩
  · change WithLp.toLp 2 (WithLp.ofLp w) ∈ _
    simpa using hw
  · have h := hrep φ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at h
    simp [initialTraceMap, initialTraceOperator] at h
    exact h.trans (add_comm _ _)

end Abstract

/-- **Lions' projection theorem on the tests of `U`**: for `f ∈ L²(ℝ^d)` there is a pair
`(u, u₀)` in the closure of the joint graph over the tests of `U` with
`⟪u, (φ - ∂ₜφ, aᵀ∇φ)⟫ = ⟪f, φ(·, s)⟫` for every test `φ` of `U` and
`‖(u, u₀)‖ ≤ ‖f‖ / min(λ, 1/2)`. -/
theorem exists_domain_lions_pair (U : Set (Vec d)) {lam Lam s T : ℝ} {a : PDE.ParCoeffField d}
    (hsT : s < T) (ha : PDE.IsParabolicCoeff lam Lam a univ (Icc s T))
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d))) :
    ∃ u : CauchyX d s T, ∃ u₀ : CauchyY d,
      WithLp.toLp 2 (u, u₀) ∈ (LinearMap.range (domainTraceMap U s T)).topologicalClosure ∧
      DomainRepresents U ha f hf u ∧
      ‖WithLp.toLp 2 (u, u₀)‖ ≤ ‖hf.toLp f‖ / min lam (1 / 2 : ℝ) := by
  obtain ⟨hα, hcoer⟩ := cauchy_coercivity hsT ha
  obtain ⟨u, u₀, hclose, hrep, hnorm⟩ := lions_representation_restrict (domainTestSpace U s T)
    (cauchyJ (d := d) (s := s) (T := T)) (cauchyT (c := 1) ha)
    (cauchyGamma (d := d) (s := s) (T := T)) hα hcoer (hf.toLp f)
  refine ⟨u, u₀, ?_, hrep, hnorm⟩
  rw [domainTraceMap_eq]
  exact hclose

/-- The pair of `exists_domain_lions_pair` lies in the whole-space closure. -/
theorem mem_cauchy_closure_of_domain {U : Set (Vec d)} {s T : ℝ} {u : CauchyX d s T}
    {u₀ : CauchyY d}
    (h : WithLp.toLp 2 (u, u₀) ∈ (LinearMap.range (domainTraceMap U s T)).topologicalClosure) :
    WithLp.toLp 2 (u, u₀) ∈
      (LinearMap.range (initialTraceMap (cauchyJ (d := d) (s := s) (T := T))
        (cauchyGamma (d := d) (s := s) (T := T)))).topologicalClosure :=
  domain_closure_le U s T h


/-! ### The undamped weak identity against the tests of `U`

Copies of `PDE.Parabolic.Lions.cauchyLions_testIdentity` and
`cauchyLions_interiorWeakEquation` with the representation hypothesis restricted to the tests of
`U`: the library proofs use it only at `e^{t-s} φ`, which is a test of `U` when `φ` is. -/

private theorem vecDot_matVecMul_transpose' (x y : Vec d) (A : PDE.Mat d) :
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

private theorem real_inner' (x y : ℝ) : inner ℝ x y = x * y := by
  simp [inner]
  ring

private theorem timeShift_contDiff {s : ℝ} :
    ContDiff ℝ 1 (fun z : Vec d × ℝ => z.2 - s) := by
  have hfst : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec d × ℝ => z.2) := contDiff_snd
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Vec d × ℝ => s) := contDiff_const
  exact (hfst.sub hc).of_le (by norm_num)

private theorem weight_contDiff {s : ℝ} :
    ContDiff ℝ 1 (cauchyWeight (s := s) : Vec d × ℝ → ℝ) := by
  change ContDiff ℝ 1 (Real.exp ∘ fun z : Vec d × ℝ => z.2 - s)
  have hexpTop : ContDiff ℝ (⊤ : ℕ∞) Real.exp := Real.contDiff_exp
  exact (hexpTop.of_le (by norm_num)).comp timeShift_contDiff

private theorem weight_timeDeriv {s : ℝ} (z : Vec d × ℝ) :
    PDE.parTimeDeriv (cauchyWeight (s := s) : Vec d × ℝ → ℝ) z =
      cauchyWeight (s := s) z := by
  have hw := timeShift_contDiff (d := d) (s := s)
  have hexp : ContDiff ℝ 1 Real.exp :=
    (Real.contDiff_exp : ContDiff ℝ (⊤ : ℕ∞) Real.exp).of_le (by norm_num)
  change PDE.parTimeDeriv (Real.exp ∘ fun y : Vec d × ℝ => y.2 - s) z = _
  rw [PDE.Parabolic.Chain.parTimeDeriv_comp hexp hw z]
  simp [cauchyWeight, PDE.parTimeDeriv, fderiv_sub_const, fderiv_snd, Real.deriv_exp]

private theorem weight_spaceGrad {s : ℝ} (z : Vec d × ℝ) :
    PDE.parSpaceGrad (cauchyWeight (s := s) : Vec d × ℝ → ℝ) z = 0 := by
  have hw := timeShift_contDiff (d := d) (s := s)
  have hexp : ContDiff ℝ 1 Real.exp :=
    (Real.contDiff_exp : ContDiff ℝ (⊤ : ℕ∞) Real.exp).of_le (by norm_num)
  change PDE.parSpaceGrad (Real.exp ∘ fun y : Vec d × ℝ => y.2 - s) z = _
  rw [PDE.Parabolic.Chain.parSpaceGrad_comp hexp hw z]
  have hwspace : PDE.parSpaceGrad (fun y : Vec d × ℝ => y.2 - s) z = 0 := by
    ext i
    simp [PDE.parSpaceGrad, fderiv_sub_const, fderiv_snd]
  simp [hwspace]

private theorem weightedTestSpaceGrad {s : ℝ}
    (φ : Vec d × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (z : Vec d × ℝ) :
    PDE.parSpaceGrad (fun y => cauchyWeight (s := s) y * φ y) z =
      cauchyWeight (s := s) z • PDE.parSpaceGrad φ z := by
  rw [PDE.Parabolic.Chain.parSpaceGrad_mul weight_contDiff hφ z, weight_spaceGrad]
  simp

private theorem weightedTestTimeDeriv {s : ℝ}
    (φ : Vec d × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun y => cauchyWeight (s := s) y * φ y) z =
      cauchyWeight (s := s) z * PDE.parTimeDeriv φ z +
        cauchyWeight (s := s) z * φ z := by
  rw [PDE.Parabolic.Chain.parTimeDeriv_mul weight_contDiff hφ z, weight_timeDeriv (s := s) z]
  ring

private theorem weightedTest_hasCompactSupport {s : ℝ}
    {φ : Vec d × ℝ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun z => cauchyWeight (s := s) z * φ z) := by
  apply HasCompactSupport.of_support_subset_isCompact hφ.isCompact
  intro z hz
  by_contra hzφ
  exact hz (by simp [image_eq_zero_of_notMem_tsupport hzφ])

/-- **The undamped weak identity against the tests of `U`** (copy of
`cauchyLions_testIdentity`, the representation used only at the test `e^{t-s} φ` of `U`). -/
theorem domain_testIdentity (U : Set (Vec d)) {lam Lam s T : ℝ} {a : PDE.ParCoeffField d}
    (ha : PDE.IsParabolicCoeff lam Lam a univ (Icc s T))
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d)))
    (u : CauchyX d s T) (hrep : DomainRepresents U ha f hf u)
    (φ : domainTestSpace U s T) :
    ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
      -(cauchyEnergyValue u z *
          PDE.parTimeDeriv ((φ : CauchyTestSpace d s T) : Vec d × ℝ → ℝ) z) +
        PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z))
          (PDE.parSpaceGrad ((φ : CauchyTestSpace d s T) : Vec d × ℝ → ℝ) z) =
      ∫ x, f x * ((φ : CauchyTestSpace d s T) : Vec d × ℝ → ℝ) (x, s) := by
  let φ₀ : CauchyTestSpace d s T := φ
  let φfun : Vec d × ℝ → ℝ := φ₀
  let Φ₀ : CauchyTestSpace d s T := ⟨
    (fun z => cauchyWeight (s := s) z * φfun z), by
      refine ⟨(weight_contDiff.mul φ₀.property.1),
        weightedTest_hasCompactSupport φ₀.property.2.1, ?_⟩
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
    have hspace := weightedTestSpaceGrad (s := s) φfun φ₀.property.1 z
    have htime := weightedTestTimeDeriv (s := s) φfun φ₀.property.1 z
    rw [htime, hspace]
    rw [← PDE.Vec.toHilbertVec_toVec ((u z).ofLp.2), PDE.inner_toHilbertVec_eq_vecDot,
      vecDot_matVecMul_transpose']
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
    rw [real_inner']
    simp only [WithLp.fst, WithLp.snd]
    ring_nf
  have hglobal : ∫ z, -(cauchyEnergyValue u z * PDE.parTimeDeriv φfun z) +
      PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z))
        (PDE.parSpaceGrad φfun z) ∂slabMeasure d s T =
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
      _ = inner ℝ (hf.toLp f) (cauchyGamma Φ₀) := hrep Φ
      _ = ∫ x, f x * φfun (x, s) := htrace
  simpa only [slabMeasure] using hglobal


/-- `DomainRepresents` gives the weak identity with the source-free flux `a∇u`. -/
theorem DomainRepresents.fluxIdentity {U : Set (Vec d)} {lam Lam s T : ℝ}
    {a : PDE.ParCoeffField d} {ha : PDE.IsParabolicCoeff lam Lam a univ (Icc s T)}
    {f : Vec d → ℝ} {hf : MemLp f 2 (volume : Measure (Vec d))} {u : CauchyX d s T}
    (hrep : DomainRepresents U ha f hf u) :
    DomainFluxIdentity U f u (fun z => PDE.matVecMul (a z) (cauchyEnergyGradient u z)) :=
  fun φ => domain_testIdentity U ha f hf u hrep φ

/-! ### The source term (library fill, no book step)

The Lions pair with a source `H ∈ L²((s, T) × ℝ^d)^d`: the right side of the representation gains
the pairing of the damped source field `(0, -e^{-(t-s)} H)` with `Jφ = (φ, ∇φ)`, so that the
undamped field solves `∂ₜu = ∇·(a∇u + H)` against the tests of `U`
(`DomainRepresentsSource.fluxIdentity`). -/

/-- The damped source field `z ↦ (0, -e^{-(t-s)} H(z))`. -/
def sourceField (s : ℝ) (H : Vec d × ℝ → Vec d) (z : Vec d × ℝ) :
    WithLp 2 (ℝ × PDE.HilbertVec d) :=
  WithLp.toLp 2 (0, PDE.Vec.toHilbertVec (-Real.exp (-(z.2 - s)) • H z))

/-- The damped source field of an `L²` flux field is in `L²` of the slab. -/
theorem sourceField_memLp {s T : ℝ} {H : Vec d × ℝ → Vec d} (hH : IsSlabFlux s T H) :
    MemLp (sourceField s H) 2 (slabMeasure d s T) := by
  have hcoord : ∀ i, MemLp (fun z => (-Real.exp (-(z.2 - s)) • H z) i) 2
      (slabMeasure d s T) := by
    intro i
    have hw : Continuous (fun z : Vec d × ℝ => -Real.exp (-(z.2 - s))) := by fun_prop
    refine (hH i).of_le_mul (c := 1)
      (hw.aestronglyMeasurable.mul (hH i).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_neg, Real.abs_exp,
      one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (by linarith [hz.2.1]))
  rw [MeasureTheory.memLp_prodLp_iff]
  constructor
  · simp [sourceField]
  · simpa [sourceField] using memLp_hilbertVec_sum hcoord

/-- The representation property with a source `H` against the tests of `U`:
`⟪u, Tφ⟫ = ⟪f, φ(·, s)⟫ + ⟪(0, -e^{-(t-s)} H), Jφ⟫`. -/
def DomainRepresentsSource (U : Set (Vec d)) {lam Lam s T : ℝ} {a : PDE.ParCoeffField d}
    (ha : PDE.IsParabolicCoeff lam Lam a univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) {H : Vec d × ℝ → Vec d}
    (hH : IsSlabFlux s T H) (u : CauchyX d s T) : Prop :=
  ∀ φ : domainTestSpace U s T,
    inner ℝ u (cauchyT (c := 1) ha (φ : CauchyTestSpace d s T)) =
      inner ℝ (hf.toLp f) (cauchyGamma (φ : CauchyTestSpace d s T)) +
        inner ℝ ((sourceField_memLp hH).toLp (sourceField s H))
          (cauchyJ (φ : CauchyTestSpace d s T))

/-- **Lions' projection theorem on the tests of `U` with a source** (library fill): for
`f ∈ L²(ℝ^d)` and `H ∈ L²` there is a pair `(u, u₀)` in the closure of the joint graph over the
tests of `U` with `DomainRepresentsSource`. The right side `(g, f)`, `g` the damped source field,
is paired with the joint graph `(Jφ, φ(·, s))`, coercive as in `exists_domain_lions_pair`. -/
theorem exists_domain_lions_pair_source (U : Set (Vec d)) {lam Lam s T : ℝ}
    {a : PDE.ParCoeffField d} (hsT : s < T) (ha : PDE.IsParabolicCoeff lam Lam a univ (Icc s T))
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d))) {H : Vec d × ℝ → Vec d}
    (hH : IsSlabFlux s T H) :
    ∃ u : CauchyX d s T, ∃ u₀ : CauchyY d,
      WithLp.toLp 2 (u, u₀) ∈ (LinearMap.range (domainTraceMap U s T)).topologicalClosure ∧
      DomainRepresentsSource U ha f hf hH u := by
  obtain ⟨hα, hcoer⟩ := cauchy_coercivity hsT ha
  obtain ⟨u, u₀, hclose, hrep⟩ := lions_representation_restrict_pair (domainTestSpace U s T)
    (cauchyJ (d := d) (s := s) (T := T)) (cauchyT (c := 1) ha)
    (cauchyGamma (d := d) (s := s) (T := T)) hα hcoer
    ((sourceField_memLp hH).toLp (sourceField s H)) (hf.toLp f)
  refine ⟨u, u₀, ?_, hrep⟩
  rw [domainTraceMap_eq]
  exact hclose

/-- **The undamped weak identity with a source** (copy of `domain_testIdentity`):
`DomainRepresentsSource` gives the weak identity with the flux `a∇u + H`. -/
theorem DomainRepresentsSource.fluxIdentity {U : Set (Vec d)} {lam Lam s T : ℝ}
    {a : PDE.ParCoeffField d} {ha : PDE.IsParabolicCoeff lam Lam a univ (Icc s T)}
    {f : Vec d → ℝ} {hf : MemLp f 2 (volume : Measure (Vec d))} {H : Vec d × ℝ → Vec d}
    {hH : IsSlabFlux s T H} {u : CauchyX d s T} (hrep : DomainRepresentsSource U ha f hf hH u) :
    DomainFluxIdentity U f u
      (fun z => PDE.matVecMul (a z) (cauchyEnergyGradient u z) + H z) := by
  intro φ
  let φ₀ : CauchyTestSpace d s T := φ
  let φfun : Vec d × ℝ → ℝ := φ₀
  let Φ₀ : CauchyTestSpace d s T := ⟨
    (fun z => cauchyWeight (s := s) z * φfun z), by
      refine ⟨(weight_contDiff.mul φ₀.property.1),
        weightedTest_hasCompactSupport φ₀.property.2.1, ?_⟩
      intro x
      simp [φfun, cauchyWeight, φ₀.property.2.2 x]
    ⟩
  have hΦU : Φ₀ ∈ domainTestSpace U s T := by
    obtain ⟨K, hK, hKU, hzero⟩ := φ.property
    refine ⟨K, hK, hKU, fun z hz => ?_⟩
    change cauchyWeight (s := s) z * φfun z = 0
    rw [show φfun z = 0 from hzero z hz, mul_zero]
  let Φ : domainTestSpace U s T := ⟨Φ₀, hΦU⟩
  have htrace : inner ℝ (hf.toLp f) (cauchyGamma Φ₀) = ∫ x, f x * φfun (x, s) := by
    rw [cauchyGamma_apply, MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, (cauchyTraceFun_memLp Φ₀).coeFn_toLp] with x hx hftrace
    rw [hx, hftrace]
    simp [cauchyTraceFun, Φ₀, φfun, cauchyWeight]
    ring
  have hTmem := cauchyTFun_memLp (c := 1) ha Φ₀
  have hJmem := cauchyJFun_memLp Φ₀
  have hgmem := sourceField_memLp hH
  have hpoint (z : Vec d × ℝ) :
      inner ℝ (u z) (cauchyTFun 1 a (Φ₀ : Vec d × ℝ → ℝ) z) =
        -(cauchyEnergyValue u z * PDE.parTimeDeriv φfun z) +
          PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z))
            (PDE.parSpaceGrad φfun z) := by
    rw [cauchyTFun, WithLp.prod_inner_apply]
    simp only [Φ₀, cauchyEnergyValue, cauchyEnergyGradient,
      cauchyJointValue, cauchyJointGradient]
    have hspace := weightedTestSpaceGrad (s := s) φfun φ₀.property.1 z
    have htime := weightedTestTimeDeriv (s := s) φfun φ₀.property.1 z
    rw [htime, hspace]
    rw [← PDE.Vec.toHilbertVec_toVec ((u z).ofLp.2), PDE.inner_toHilbertVec_eq_vecDot,
      vecDot_matVecMul_transpose']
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
    rw [real_inner']
    simp only [WithLp.fst, WithLp.snd]
    ring_nf
  have hgpoint (z : Vec d × ℝ) :
      inner ℝ (sourceField s H z) (cauchyJFun (Φ₀ : Vec d × ℝ → ℝ) z) =
        -PDE.vecDot (H z) (PDE.parSpaceGrad φfun z) := by
    rw [cauchyJFun, sourceField, WithLp.prod_inner_apply]
    have hspace := weightedTestSpaceGrad (s := s) φfun φ₀.property.1 z
    simp only [Φ₀] at hspace ⊢
    rw [hspace, PDE.inner_toHilbertVec_eq_vecDot, PDE.Parabolic.WeakSlice.vecDot_smul_right']
    have hvec (m g : Vec d) (w : ℝ) : PDE.vecDot (w • m) g = w * PDE.vecDot m g := by
      rw [PDE.vecDot_comm, PDE.Parabolic.WeakSlice.vecDot_smul_right', PDE.vecDot_comm]
    rw [hvec, inner_zero_left, zero_add]
    have hexp : Real.exp (-(z.2 - s)) * cauchyWeight (s := s) z = 1 := by
      rw [cauchyWeight, ← Real.exp_add]
      simp
    linear_combination (-PDE.vecDot (H z) (PDE.parSpaceGrad φfun z)) * hexp
  have hdot (z : Vec d × ℝ) :
      PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z) + H z)
          (PDE.parSpaceGrad φfun z) =
        PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z))
            (PDE.parSpaceGrad φfun z) +
          PDE.vecDot (H z) (PDE.parSpaceGrad φfun z) := by
    simp only [PDE.vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hglobal : ∫ z, -(cauchyEnergyValue u z * PDE.parTimeDeriv φfun z) +
      PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z) + H z)
        (PDE.parSpaceGrad φfun z) ∂slabMeasure d s T =
      ∫ x, f x * φfun (x, s) := by
    have hcongr : (fun z => -(cauchyEnergyValue u z * PDE.parTimeDeriv φfun z) +
        PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z) + H z)
          (PDE.parSpaceGrad φfun z)) =ᵐ[slabMeasure d s T]
        fun z => inner ℝ (u z) ((hTmem.toLp _ : CauchyX d s T) z) -
          inner ℝ ((hgmem.toLp _ : CauchyX d s T) z) ((hJmem.toLp _ : CauchyX d s T) z) := by
      filter_upwards [hTmem.coeFn_toLp, hJmem.coeFn_toLp, hgmem.coeFn_toLp] with z hT hJ hg
      rw [hT, hJ, hg, hpoint, hgpoint, hdot]
      ring
    rw [integral_congr_ae hcongr, integral_sub (L2.integrable_inner _ _)
      (L2.integrable_inner _ _), ← MeasureTheory.L2.inner_def, ← MeasureTheory.L2.inner_def]
    have h := hrep Φ
    rw [← cauchyT_apply, ← cauchyJ_apply, ← htrace]
    change inner ℝ u (cauchyT (c := 1) ha Φ₀) - inner ℝ _ (cauchyJ Φ₀) = _
    rw [h]
    ring
  simpa only [slabMeasure] using hglobal

/-- **The weak equation with flux `Φ` in the interior of `(s, T) × U`** (library fill for the
source term): a test of `U × (s, T)` is a test of `U` with zero initial trace. -/
theorem domain_interiorWeakEquation_flux (U : Set (Vec d)) {s T : ℝ} (f : Vec d → ℝ)
    (u : CauchyX d s T) {Φ : Vec d × ℝ → Vec d} (hid : DomainFluxIdentity U f u Φ)
    (φ : PDE.ParTestFunction U (interior (Icc s T))) :
    ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
      -(cauchyEnergyValue u z * PDE.parTimeDeriv φ.toFun z) +
        PDE.vecDot (Φ z) (PDE.parSpaceGrad φ.toFun z) = 0 := by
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
  have h := hid ⟨ψ₀, hψU⟩
  have hz : ∫ x, f x * (ψ₀ : Vec d × ℝ → ℝ) (x, s) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    have hxs : (x, s) ∉ tsupport φ.toFun := fun hz => hsnot ((φ.tsupport_subset hz).2)
    change f x * φ.toFun (x, s) = 0
    rw [image_eq_zero_of_notMem_tsupport hxs, mul_zero]
  exact h.trans hz

/-- **The homogeneous weak equation in the interior of `(s, T) × U`** (copy of
`cauchyLions_interiorWeakEquation` for the tests of `U`): a test of `U × (s, T)` is a test of `U`
with zero initial trace. -/
theorem domain_interiorWeakEquation (U : Set (Vec d)) {lam Lam s T : ℝ}
    {a : PDE.ParCoeffField d} (ha : PDE.IsParabolicCoeff lam Lam a univ (Icc s T))
    (f : Vec d → ℝ) (hf : MemLp f 2 (volume : Measure (Vec d)))
    (u : CauchyX d s T) (hrep : DomainRepresents U ha f hf u)
    (φ : PDE.ParTestFunction U (interior (Icc s T))) :
    ∫ z in (univ : Set (Vec d)) ×ˢ Icc s T,
      -(cauchyEnergyValue u z * PDE.parTimeDeriv φ.toFun z) +
        PDE.vecDot (PDE.matVecMul (a z) (cauchyEnergyGradient u z))
          (PDE.parSpaceGrad φ.toFun z) = 0 :=
  domain_interiorWeakEquation_flux U f u hrep.fluxIdentity φ

end QSH.CauchyDirichlet
