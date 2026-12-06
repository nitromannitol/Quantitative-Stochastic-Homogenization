import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlIdentity
import QuantitativeStochasticHomogenization.Ch01.Sec05.HomogenizedInterior
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallDirichlet
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffTestIdentity
import QuantitativeStochasticHomogenization.Ch06.Sec01.SmoothGradBounds
import Homogenization.Sobolev.Foundations.QuantitativeCutoff

/-!
# Cutoffs and the product rule for `H¹(U)`, the tools of Lemma 10.8

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 10.8 (Steps 1 and 3).

* `H1.smooth_mul`: the product rule `H1 U u g → H1 U (η u) (η g + u ∇η)` for `η` smooth, bounded,
  with bounded gradient;
* `H1.ofPDEH1Function`, `H1.toPDEH1Function_toFun`, `H1.toPDEH1Function_grad`: the bridge between
  `H1 U u g` and the `H¹` functions of the elliptic regularity library;
* `IsSpatialTest.toH10`: a smooth function with compact support in `U` is an `H¹₀(U)` function;
* `H1.exists_h10_of_hasCompactSupport`: an `H¹(U)` function with compact support in `U` is an
  `H¹₀(U)` function;
* `cubeCutoff`, the cutoffs between concentric subcubes of `□_m = cube 0 (3^m)` of arbitrary
  relative sides `ρ₁ < ρ₂` (`QuantitativeCubeCutoff.canonicalFun`), with the plateau, support and
  gradient bound `K / 3^m`, and the three cutoffs `lemma108Eta`, `lemma108EtaCaccioppoli` and
  `lemma108EtaOuter` of relative sides `(2/5, 1/2)`, `(1/2, 3/5)` and `(7/10, 4/5)`.
-/

open MeasureTheory Filter Topology
open scoped Manifold

noncomputable section

namespace QSH

open _root_.Homogenization hiding euclideanBall Vec Mat

variable {d : ℕ}

/-! ## The product rule -/

/-- The product rule for the coordinate derivative of a product of two differentiable functions. -/
theorem coordinateDerivative_fun_mul {f g : Vec d → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (k : Fin d) (y : Vec d) :
    coordinateDerivative k (fun z => f z * g z) y =
      f y * coordinateDerivative k g y + g y * coordinateDerivative k f y := by
  unfold coordinateDerivative
  show (fderiv ℝ (f * g) y) (unitVector k) = _
  rw [((hf y).hasFDerivAt.mul (hg y).hasFDerivAt).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]

theorem abs_coordinateDerivative_le (f : Vec d → ℝ) (x : Vec d) (i : Fin d) :
    |coordinateDerivative i f x| ≤ ‖fderiv ℝ f x‖ :=
  abs_fderiv_apply_basisVec_le f x i

theorem LocallyIntegrableOn.bdd_mul {U : Set (Vec d)} {f ψ : Vec d → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hψ : Continuous ψ) {C : ℝ}
    (hb : ∀ x, ‖ψ x‖ ≤ C) : LocallyIntegrableOn (fun x => ψ x * f x) U volume := by
  intro x hx
  obtain ⟨t, ht, hft⟩ := hf x hx
  exact ⟨t, ht, hft.bdd_mul hψ.aestronglyMeasurable (Eventually.of_forall hb)⟩

theorem LocallyIntegrableOn.mul_bdd {U : Set (Vec d)} {f ψ : Vec d → ℝ}
    (hf : LocallyIntegrableOn f U volume) (hψ : Continuous ψ) {C : ℝ}
    (hb : ∀ x, ‖ψ x‖ ≤ C) : LocallyIntegrableOn (fun x => f x * ψ x) U volume := by
  simpa only [mul_comm] using LocallyIntegrableOn.bdd_mul hf hψ hb

/-- **Product rule.** If `u ∈ H¹(U)` has weak gradient `g` and `η` is smooth, bounded, with bounded
gradient, then `η u ∈ H¹(U)` with weak gradient `η g + u ∇η`. -/
theorem H1.smooth_mul {U : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H1 U u g)
    {η : Vec d → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hηb : ∃ C, ∀ x, ‖η x‖ ≤ C)
    (hηg : ∃ C, ∀ x, ‖fderiv ℝ η x‖ ≤ C) :
    H1 U (fun x => η x * u x) (fun x => η x • g x + u x • gradient η x) := by
  obtain ⟨C, hC⟩ := hηb
  obtain ⟨C', hC'⟩ := hηg
  have hηc : Continuous η := hη.continuous
  have hηd : Differentiable ℝ η := hη.differentiable (by simp)
  have hdη : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i η) := fun i =>
    (contDiff_infty_iff_fderiv.mp hη).2.clm_apply contDiff_const
  have hdc : ∀ i, Continuous (coordinateDerivative i η) := fun i => (hdη i).continuous
  have hdb : ∀ i x, ‖coordinateDerivative i η x‖ ≤ C' := fun i x => by
    rw [Real.norm_eq_abs]
    exact (abs_coordinateDerivative_le η x i).trans (hC' x)
  refine ⟨?_, ?_, ?_⟩
  · refine MemLp.of_le_mul (c := C) hu.1 (hηc.aestronglyMeasurable.mul hu.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  · refine MemLp.of_eval fun i => ?_
    have h1 : MemLp (fun x => η x * g x i) 2 (volume.restrict U) :=
      MemLp.of_le_mul (c := C) (hu.2.1.eval i)
        (hηc.aestronglyMeasurable.mul (hu.2.1.eval i).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
    have h2 : MemLp (fun x => u x * coordinateDerivative i η x) 2 (volume.restrict U) :=
      MemLp.of_le_mul (c := C') hu.1
        (hu.1.aestronglyMeasurable.mul (hdc i).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hdb i x) (norm_nonneg _))
    exact h1.add h2
  · intro i
    have hlocηu : LocallyIntegrableOn (fun x => η x * u x) U volume :=
      LocallyIntegrableOn.bdd_mul (hu.2.2 i).1 hηc hC
    have hlocG : LocallyIntegrableOn (fun x => η x * g x i + u x * coordinateDerivative i η x) U
        volume :=
      (LocallyIntegrableOn.bdd_mul (hu.2.2 i).2.1 hηc hC).add
        (LocallyIntegrableOn.mul_bdd (hu.2.2 i).1 (hdc i) (hdb i))
    refine ⟨hlocηu, hlocG, fun φ hφ => ?_⟩
    have hw1 : IsSpatialTest U (fun x => η x * φ x) :=
      ⟨hη.mul hφ.1, hφ.2.1.mul_left, tsupport_mul_subset_right.trans hφ.2.2⟩
    have hw2 : IsSpatialTest U (fun x => coordinateDerivative i η x * φ x) :=
      ⟨(hdη i).mul hφ.1, hφ.2.1.mul_left, tsupport_mul_subset_right.trans hφ.2.2⟩
    have hderiv : ∀ x, coordinateDerivative i (fun z => η z * φ z) x =
        η x * coordinateDerivative i φ x + coordinateDerivative i η x * φ x := fun x => by
      rw [coordinateDerivative_fun_mul hηd (hφ.1.differentiable (by simp)) i x]
      ring
    have e := (hu.2.2 i).2.2 _ hw1
    have I2 : IntegrableOn (fun x => (η x * u x) * coordinateDerivative i φ x) U :=
      integrableOn_mul_spatialTest hlocηu (isSpatialTest_coordinateDerivative hφ i)
    have I3 : IntegrableOn (fun x => u x * (coordinateDerivative i η x * φ x)) U :=
      integrableOn_mul_spatialTest (hu.2.2 i).1 hw2
    have I4 : IntegrableOn (fun x => g x i * (η x * φ x)) U :=
      integrableOn_mul_spatialTest (hu.2.2 i).2.1 hw1
    have key1 : ∫ x in U, u x * coordinateDerivative i (fun z => η z * φ z) x =
        (∫ x in U, (η x * u x) * coordinateDerivative i φ x) +
          ∫ x in U, u x * (coordinateDerivative i η x * φ x) := by
      rw [← integral_add I2 I3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hderiv x]
      ring
    have key2 : ∫ x in U, (η x • g x + u x • gradient η x) i * φ x =
        (∫ x in U, g x i * (η x * φ x)) +
          ∫ x in U, u x * (coordinateDerivative i η x * φ x) := by
      rw [← integral_add I4 I3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradient]
      ring
    rw [key2]
    simp only at e
    linarith

/-! ## The bridge with the `H¹` functions of the elliptic regularity library -/

@[simp] theorem H1.toPDEH1Function_toFun {U : Set (Vec d)} {u : Vec d → ℝ} {G : Vec d → Vec d}
    (hu : H1 U u G) : hu.toPDEH1Function.toFun = u := rfl

@[simp] theorem H1.toPDEH1Function_grad {U : Set (Vec d)} {u : Vec d → ℝ} {G : Vec d → Vec d}
    (hu : H1 U u G) : hu.toPDEH1Function.grad = G := rfl

/-- An `H¹(U)` function of the elliptic regularity library on a set of finite measure lies in
`H¹(U)`. -/
theorem H1.ofPDEH1Function {U : Set (Vec d)} (hU : volume U ≠ ⊤) (w : PDE.H1Function U) :
    H1 U w.toFun w.grad := by
  have := isFiniteMeasure_restrict.mpr hU
  exact ⟨w.memL2, MemLp.of_eval w.gradMemL2,
    hasWeakGradient_of_pdeHasWeakGradientOn w.hasWeakGradient
      (IntegrableOn.locallyIntegrableOn (w.memL2.integrable one_le_two))
      fun i => IntegrableOn.locallyIntegrableOn ((w.gradMemL2 i).integrable one_le_two)⟩

/-- An `H¹₀(U)` function of the elliptic regularity library on a set of finite measure lies in
`H¹(U)`. -/
theorem H1.ofPDEH10Function {U : Set (Vec d)} (hU : volume U ≠ ⊤) (w : PDE.H10Function U) :
    H1 U w.toH1Function.toFun w.toH1Function.grad :=
  H1.ofPDEH1Function hU w.toH1Function

/-! ## Compactly supported functions as `H¹₀` functions -/

/-- A smooth function with compact support in `U` is an `H¹₀(U)` function (the product of the
constant `1 ∈ H¹(U)` and the multiplier `ψ`). -/
def IsSpatialTest.toH10 {U : Set (Vec d)} (hU : PDE.IsOpenBoundedConvexDomain U) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest U ψ) : PDE.H10Function U :=
  haveI : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr (volume_lt_top_of_isBoundedDomain hU.2.1).ne
  cutoffH10 hU (u := fun _ => (1 : ℝ)) (g := fun _ => 0) (memLp_const 1)
    (fun _ => memLp_const 0) ((hasWeakGradient_const 1).mono_univ) hψ.1 hψ.2.1 hψ.2.2

theorem IsSpatialTest.toH10_toFun {U : Set (Vec d)} (hU : PDE.IsOpenBoundedConvexDomain U)
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) : (hψ.toH10 hU).toH1Function.toFun = ψ := by
  unfold IsSpatialTest.toH10
  rw [cutoffH10_toFun]
  funext x
  simp

theorem IsSpatialTest.toH10_grad {U : Set (Vec d)} (hU : PDE.IsOpenBoundedConvexDomain U)
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) : (hψ.toH10 hU).toH1Function.grad = gradient ψ := by
  unfold IsSpatialTest.toH10
  rw [cutoffH10_grad]
  funext x
  simp

/-- **An `H¹(U)` function with compact support in `U` is an `H¹₀(U)` function**, with the same
value and (almost everywhere on `U`) the same gradient. -/
theorem H1.exists_h10_of_hasCompactSupport {U : Set (Vec d)}
    (hU : PDE.IsOpenBoundedConvexDomain U) {v : Vec d → ℝ} {G : Vec d → Vec d} (hv : H1 U v G)
    (hc : HasCompactSupport v) (hvU : tsupport v ⊆ U) :
    ∃ w : PDE.H10Function U, w.toH1Function.toFun = v ∧
      ∀ᵐ x ∂(volume.restrict U), w.toH1Function.grad x = G x := by
  obtain ⟨L, hLc, hLcl, hKL, hLU⟩ := exists_compact_closed_between hc hU.1 hvU
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (I := 𝓘(ℝ, Vec d))
      (isClosed_tsupport v) hKL
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := χ.contMDiff.contDiff
  have hχsupp : Function.support χ ⊆ L := fun x hx => by
    by_contra h
    exact hx (hχ0 x h)
  have hχc : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact hLc hχsupp
  have hχU : tsupport χ ⊆ U := (closure_minimal hχsupp hLcl).trans hLU
  have hvg : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict U) := fun i => hv.2.1.eval i
  refine ⟨cutoffH10 hU hv.1 hvg hv.2.2 hχs hχc hχU, ?_, ?_⟩
  · rw [cutoffH10_toFun]
    funext x
    by_cases hx : x ∈ tsupport v
    · rw [hχ1.self_of_nhdsSet x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  · rw [cutoffH10_grad]
    have hV : IsOpen (U \ tsupport v) := hU.1.sdiff (isClosed_tsupport v)
    have hGV : HasWeakGradient (U \ tsupport v) v G :=
      hasWeakGradient_mono Set.sdiff_subset hv.2.2
    have h0 := TwoScale.ae_gradient_eq_of_ae_eq hV hGV (φ := fun _ => (0 : ℝ)) contDiff_const
      ((ae_restrict_iff' hV.measurableSet).2 (Eventually.of_forall fun x hx =>
        (image_eq_zero_of_notMem_tsupport hx.2).symm))
    have h1 := (ae_restrict_iff' hV.measurableSet).1 h0
    rw [ae_restrict_iff' hU.1.measurableSet]
    filter_upwards [h1] with x hx hxU
    by_cases hxK : x ∈ tsupport v
    · have hev : ∀ᶠ y in 𝓝 x, χ y = 1 := hχ1.filter_mono (nhds_le_nhdsSet hxK)
      have hgrad : gradient χ x = 0 := by
        funext i
        have hev' : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := hev
        have h2 : fderiv ℝ χ x = 0 := by
          rw [hev'.fderiv_eq]
          exact fderiv_const_apply _
        simp [gradient, coordinateDerivative, h2]
      simp [hχ1.self_of_nhdsSet x hxK, hgrad]
    · have hz : G x = 0 := by
        have := hx ⟨hxU, hxK⟩
        rw [← this]
        funext i
        simp [gradient, coordinateDerivative]
      simp [image_eq_zero_of_notMem_tsupport hxK, hz]

/-! ## The cutoffs of Lemma 10.8 -/

/-- The smooth cutoff of the concentric subcubes of relative sides `ρ₁ < ρ₂` of `□_m`. -/
def cubeCutoff (d m : ℕ) (ρ₁ ρ₂ : ℝ) : Vec d → ℝ :=
  QuantitativeCubeCutoff.canonicalFun (originCube d (m : ℤ)) ρ₁ ρ₂

/-- The constant `4 d c / (ρ₂ - ρ₁)` of the gradient bound `K / 3^m` of `cubeCutoff`, `c` the bound
of the derivative of the transition profile. -/
def cubeCutoffGradConst (d : ℕ) (ρ₁ ρ₂ : ℝ) : ℝ :=
  4 * d * smoothTransitionProfile.derivBound / (ρ₂ - ρ₁)

section CubeCutoff

variable {m : ℕ} {ρ₁ ρ₂ : ℝ}

theorem mem_scaledClosedCubeSet_originCube_iff (m : ℕ) (ρ : ℝ) (x : Vec d) :
    x ∈ scaledClosedCubeSet (originCube d (m : ℤ)) ρ ↔ ∀ i, |x i| ≤ ρ * (3 : ℝ) ^ m / 2 := by
  have hr : cubeRadius (originCube d (m : ℤ)) = (3 : ℝ) ^ m / 2 := by
    simp only [cubeRadius, cubeScaleFactor_originCube]
    ring
  have hc : ∀ i, cubeCenter (originCube d (m : ℤ)) i = 0 := fun i => by
    simp [cubeCenter, originCube]
  simp only [scaledClosedCubeSet, Set.mem_ofPred_eq, hr, hc, sub_zero]
  refine forall_congr' fun i => ?_
  rw [show ρ * ((3 : ℝ) ^ m / 2) = ρ * (3 : ℝ) ^ m / 2 by ring]

theorem cubeCutoff_smooth (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) :
    ContDiff ℝ (⊤ : ℕ∞) (cubeCutoff d m ρ₁ ρ₂) :=
  QuantitativeCubeCutoff.canonicalFun_smooth _ hρ₁ hρ

theorem cubeCutoff_hasCompactSupport (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) :
    HasCompactSupport (cubeCutoff d m ρ₁ ρ₂) :=
  QuantitativeCubeCutoff.canonicalFun_hasCompactSupport _ hρ₁ hρ

theorem cubeCutoff_nonneg (x : Vec d) : 0 ≤ cubeCutoff d m ρ₁ ρ₂ x :=
  QuantitativeCubeCutoff.canonicalFun_nonneg _ _ _ x

theorem cubeCutoff_le_one (x : Vec d) : cubeCutoff d m ρ₁ ρ₂ x ≤ 1 :=
  QuantitativeCubeCutoff.canonicalFun_le_one _ _ _ x

theorem abs_cubeCutoff_le_one (x : Vec d) : ‖cubeCutoff d m ρ₁ ρ₂ x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (cubeCutoff_nonneg x)]
  exact cubeCutoff_le_one x

/-- **Plateau.** The cutoff is `1` on the closed concentric cube of relative side `ρ₁`. -/
theorem cubeCutoff_eq_one_of_forall_abs_le (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) {x : Vec d}
    (hx : ∀ i, |x i| ≤ ρ₁ * (3 : ℝ) ^ m / 2) : cubeCutoff d m ρ₁ ρ₂ x = 1 :=
  QuantitativeCubeCutoff.canonicalFun_eq_one_on_inner hρ₁ hρ
    ((mem_scaledClosedCubeSet_originCube_iff m ρ₁ x).2 hx)

/-- The cutoff is `1` on the open cube `□_{ρ₁ 3^m}`. -/
theorem cubeCutoff_eq_one_of_mem_cube (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) {x : Vec d}
    (hx : x ∈ cube 0 (ρ₁ * (3 : ℝ) ^ m)) : cubeCutoff d m ρ₁ ρ₂ x = 1 :=
  cubeCutoff_eq_one_of_forall_abs_le hρ₁ hρ fun i => by
    have h := hx i
    simp only [Pi.zero_apply, sub_zero] at h
    exact h.le

/-- **Support.** The topological support lies in the closed concentric cube of relative side `ρ₂`. -/
theorem abs_le_of_mem_tsupport_cubeCutoff (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) {x : Vec d}
    (hx : x ∈ tsupport (cubeCutoff d m ρ₁ ρ₂)) (i : Fin d) : |x i| ≤ ρ₂ * (3 : ℝ) ^ m / 2 :=
  (mem_scaledClosedCubeSet_originCube_iff m ρ₂ x).1
    (QuantitativeCubeCutoff.canonicalFun_tsupport_subset_scaledClosedCubeSet hρ₁ hρ hx) i

/-- The topological support lies in the open cube `□_{ρ 3^m}` for every `ρ > ρ₂`. -/
theorem tsupport_cubeCutoff_subset_cube (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) {ρ : ℝ} (hρρ : ρ₂ < ρ) :
    tsupport (cubeCutoff d m ρ₁ ρ₂) ⊆ cube 0 (ρ * (3 : ℝ) ^ m) := fun x hx i => by
  have h := abs_le_of_mem_tsupport_cubeCutoff hρ₁ hρ hx i
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  simp only [Pi.zero_apply, sub_zero]
  nlinarith

/-- **Gradient bound.** `‖∇η‖ ≤ K / 3^m` with `K = 4 d c / (ρ₂ - ρ₁)`. -/
theorem norm_fderiv_cubeCutoff_le (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (x : Vec d) :
    ‖fderiv ℝ (cubeCutoff d m ρ₁ ρ₂) x‖ ≤ cubeCutoffGradConst d ρ₁ ρ₂ / (3 : ℝ) ^ m := by
  have h := QuantitativeCubeCutoff.canonicalFun_gradient_bound (originCube d (m : ℤ)) hρ₁ hρ x
  have hr : cubeRadius (originCube d (m : ℤ)) = (3 : ℝ) ^ m / 2 := by
    simp only [cubeRadius, cubeScaleFactor_originCube]
    ring
  rw [hr] at h
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hne : ρ₂ - ρ₁ ≠ 0 := (sub_pos.2 hρ).ne'
  refine h.trans (le_of_eq ?_)
  unfold cubeCutoffGradConst
  field_simp
  ring

theorem abs_coordinateDerivative_cubeCutoff_le (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (i : Fin d)
    (x : Vec d) :
    |coordinateDerivative i (cubeCutoff d m ρ₁ ρ₂) x| ≤
      cubeCutoffGradConst d ρ₁ ρ₂ / (3 : ℝ) ^ m :=
  (abs_coordinateDerivative_le _ x i).trans (norm_fderiv_cubeCutoff_le hρ₁ hρ x)

theorem euclideanSq_gradient_cubeCutoff_le (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) (x : Vec d) :
    euclideanSq (gradient (cubeCutoff d m ρ₁ ρ₂) x) ≤
      d * (cubeCutoffGradConst d ρ₁ ρ₂ / (3 : ℝ) ^ m) ^ 2 := by
  have h1 := vecNormSq_smoothGrad_le (cubeCutoff d m ρ₁ ρ₂) x
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_cubeCutoff_le (m := m) hρ₁ hρ x) 2
  have hgrad : euclideanSq (gradient (cubeCutoff d m ρ₁ ρ₂) x) =
      vecNormSq (_root_.Homogenization.HighContrast.smoothGrad (cubeCutoff d m ρ₁ ρ₂) x) := rfl
  rw [hgrad]
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d))

/-- The cutoff as a `PDE.QuantitativeSmoothCutoff` between the open cubes `□_{ρ₁ 3^m}` and
`□_{ρ 3^m}`, `ρ₂ < ρ`. -/
def cubeCutoff.toQuantitativeSmoothCutoff (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) {ρ : ℝ}
    (hρρ : ρ₂ < ρ) :
    PDE.QuantitativeSmoothCutoff (cube 0 (ρ₁ * (3 : ℝ) ^ m) : Set (Vec d))
      (cube 0 (ρ * (3 : ℝ) ^ m)) (Real.sqrt (d * (cubeCutoffGradConst d ρ₁ ρ₂ / (3 : ℝ) ^ m) ^ 2))
    where
  toFun := cubeCutoff d m ρ₁ ρ₂
  smooth := cubeCutoff_smooth hρ₁ hρ
  hasCompactSupport := cubeCutoff_hasCompactSupport hρ₁ hρ
  tsupport_subset := tsupport_cubeCutoff_subset_cube hρ₁ hρ hρρ
  nonneg := cubeCutoff_nonneg
  le_one := cubeCutoff_le_one
  eq_one_on_inner := fun _ hx => cubeCutoff_eq_one_of_mem_cube hρ₁ hρ hx
  gradient_bound := fun x => by
    show Real.sqrt (euclideanSq (gradient (cubeCutoff d m ρ₁ ρ₂) x)) ≤ _
    exact Real.sqrt_le_sqrt (euclideanSq_gradient_cubeCutoff_le hρ₁ hρ x)

end CubeCutoff

/-- The cutoff `η` of Lemma 10.8, Step 1: relative sides `(2/5, 1/2)`; it is `1` on `□_n` for
`m = n + 1`. -/
def lemma108Eta (d m : ℕ) : Vec d → ℝ := cubeCutoff d m (2 / 5) (1 / 2)

/-- The cutoff of the Caccioppoli inequality: relative sides `(1/2, 3/5)`. -/
def lemma108EtaCaccioppoli (d m : ℕ) : Vec d → ℝ := cubeCutoff d m (1 / 2) (3 / 5)

/-- The cutoff `η'` applied to `g` in Step 1: relative sides `(7/10, 4/5)`. -/
def lemma108EtaOuter (d m : ℕ) : Vec d → ℝ := cubeCutoff d m (7 / 10) (4 / 5)

theorem lemma108Eta_eq_one_on_triadicCube (n : ℕ) {x : Vec d} (hx : x ∈ triadicCube d n) :
    lemma108Eta d (n + 1) x = 1 := by
  refine cubeCutoff_eq_one_of_forall_abs_le (by norm_num) (by norm_num) fun i => ?_
  rw [triadicCube_eq_cube] at hx
  have h := hx i
  simp only [Pi.zero_apply, sub_zero] at h
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  rw [pow_succ]
  nlinarith [h.le]

theorem lemma108EtaCaccioppoli_eq_one_on_tsupport {m : ℕ} {x : Vec d}
    (hx : x ∈ tsupport (lemma108Eta d m)) : lemma108EtaCaccioppoli d m x = 1 :=
  cubeCutoff_eq_one_of_forall_abs_le (by norm_num) (by norm_num) fun i =>
    abs_le_of_mem_tsupport_cubeCutoff (ρ₁ := 2 / 5) (ρ₂ := 1 / 2) (by norm_num) (by norm_num) hx i

theorem lemma108EtaOuter_eq_one_on_tsupport {m : ℕ} {x : Vec d}
    (hx : x ∈ tsupport (lemma108EtaCaccioppoli d m)) : lemma108EtaOuter d m x = 1 := by
  refine cubeCutoff_eq_one_of_forall_abs_le (by norm_num) (by norm_num) fun i => ?_
  have h := abs_le_of_mem_tsupport_cubeCutoff (ρ₁ := 1 / 2) (ρ₂ := 3 / 5) (by norm_num)
    (by norm_num) hx i
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  nlinarith

theorem tsupport_lemma108EtaOuter_subset_triadicCube (m : ℕ) :
    tsupport (lemma108EtaOuter d m) ⊆ triadicCube d m := by
  rw [triadicCube_eq_cube]
  have := tsupport_cubeCutoff_subset_cube (d := d) (m := m) (ρ₁ := 7 / 10) (ρ₂ := 4 / 5)
    (by norm_num) (by norm_num) (ρ := 1) (by norm_num)
  unfold lemma108EtaOuter
  simpa using this

end QSH
