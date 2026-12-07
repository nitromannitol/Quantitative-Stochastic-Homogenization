import QuantitativeStochasticHomogenization.AppB.W2p
import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroBoundaryExtension

/-!
# Difference quotients in `H¹`

Armstrong–Kuusi–Mourrat, Appendix B: the difference quotient method behind Proposition B.18 on
`C^{1,1}` domains (Grisvard 2.4.2.5: tangential difference quotients after flattening the
boundary, and the interior estimate of Lemma B.17).

With `D_h^k u(x) = (u(x + h e_k) - u(x))/h` (`differenceQuotient k h u`):

* `differenceQuotient_mul`, `integral_differenceQuotient_mul_eq_neg`,
  `integral_differenceQuotient_mul_eq_neg_of_tsupport`: the product rule
  `D_h^k (f g)(x) = D_h^k f(x) g(x + h e_k) + f(x) D_h^k g(x)` and the discrete integration by parts
  `∫ (D_h^k f) g = -∫ f (D_{-h}^k g)`;
* `eLpNorm_differenceQuotient_le`: if `u ∈ L²(U)` has the weak derivative `∂_k u ∈ L²(U)` and
  `V + t e_k ⊆ U` for `|t| ≤ |h|`, then `‖D_h^k u‖_{L²(V)} ≤ ‖∂_k u‖_{L²(U)}`;
  `eLpNorm_differenceQuotient_indicator_le` is the same bound on all of `ℝ^d` for the extension by
  zero of `u ∈ H¹₀(U)`;
* `exists_hasWeakPartialDerivative_of_eLpNorm_differenceQuotient_le`: the converse, if
  `‖D_h^k u‖_{L²(V)} ≤ M` for all such `V` and all small `h ≠ 0`, then `u` has a weak derivative
  `∂_k u ∈ L²(U)` with `‖∂_k u‖_{L²(U)} ≤ M`; `exists_isW2p_of_eLpNorm_differenceQuotient_le`
  applies it to the derivatives of `u ∈ H¹(U)` and gives `u ∈ H²(U)`.

The bound is proved by duality: for a test function `φ`, `s ↦ ∫ u(x + s e_k) φ(x) dx` has the
derivative `∫ ∂_k u(x + s e_k) φ(x) dx`, of size at most `‖∂_k u‖_{L²(U)} ‖φ‖_{L²}`, and the test
functions are dense in `L²(V)` (`denseRange_spatialTestToL2`, from the fundamental lemma of the
calculus of variations). The converse represents the functional `φ ↦ -∫ u ∂_k φ`, bounded by
`M ‖φ‖_{L²(U)}`, by an `L²(U)` function (Riesz, `exists_memLp_eq_integral_mul`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### The difference quotient, the product rule and the discrete integration by parts -/

/-- The difference quotient `D_h^k u(x) = (u(x + h e_k) - u(x))/h`. -/
def differenceQuotient (k : Fin d) (h : ℝ) (u : Vec d → ℝ) (x : Vec d) : ℝ :=
  (u (x + h • unitVector k) - u x) / h

/-- The product rule `D_h^k (f g)(x) = D_h^k f(x) g(x + h e_k) + f(x) D_h^k g(x)`. -/
theorem differenceQuotient_mul (k : Fin d) (h : ℝ) (f g : Vec d → ℝ) (x : Vec d) :
    differenceQuotient k h (fun y => f y * g y) x =
      differenceQuotient k h f x * g (x + h • unitVector k) + f x * differenceQuotient k h g x := by
  simp only [differenceQuotient]
  ring

private theorem norm_unitVector (k : Fin d) : ‖unitVector k‖ = 1 := by
  simp [unitVector, Pi.norm_single]

private theorem norm_smul_unitVector (t : ℝ) (k : Fin d) : ‖t • unitVector k‖ = |t| := by
  rw [norm_smul, norm_unitVector, mul_one, Real.norm_eq_abs]

/-- `∫ D_h^k u φ = h⁻¹ (∫ u(x + h e_k) φ(x) dx - ∫ u φ)`. -/
private theorem integral_differenceQuotient_mul_eq {k : Fin d} {h : ℝ} {u φ : Vec d → ℝ}
    (h1 : Integrable fun x => u (x + h • unitVector k) * φ x)
    (h0 : Integrable fun x => u x * φ x) :
    ∫ x, differenceQuotient k h u x * φ x =
      h⁻¹ * ((∫ x, u (x + h • unitVector k) * φ x) - ∫ x, u x * φ x) := by
  rw [← integral_sub h1 h0, ← integral_const_mul]
  congr 1 with x
  simp only [differenceQuotient]
  ring

/-- **Discrete integration by parts** on `ℝ^d`: `∫ (D_h^k f) g = -∫ f (D_{-h}^k g)`. -/
theorem integral_differenceQuotient_mul_eq_neg {k : Fin d} {h : ℝ} {f g : Vec d → ℝ}
    (hfg : Integrable fun x => f x * g x)
    (hfg' : Integrable fun x => f x * g (x - h • unitVector k)) :
    ∫ x, differenceQuotient k h f x * g x = -∫ x, f x * differenceQuotient k (-h) g x := by
  have hshift : Integrable fun x => f (x + h • unitVector k) * g x := by
    simpa using hfg'.comp_add_right (h • unitVector k)
  have htr : ∫ x, f (x + h • unitVector k) * g x = ∫ x, f x * g (x - h • unitVector k) := by
    simpa using integral_add_right_eq_self (μ := volume)
      (fun x => f x * g (x - h • unitVector k)) (h • unitVector k)
  have e2 : (fun x => f x * differenceQuotient k (-h) g x) =
      fun x => -h⁻¹ * (f x * g (x - h • unitVector k) - f x * g x) := by
    funext x
    simp only [differenceQuotient, neg_smul, ← sub_eq_add_neg, div_neg]
    ring
  rw [integral_differenceQuotient_mul_eq hshift hfg, e2, integral_const_mul,
    integral_sub hfg' hfg, htr]
  ring

/-- A locally integrable function on `U` times a continuous function vanishing outside a compact
`K ⊆ U` is integrable. -/
private theorem integrable_mul_of_locallyIntegrableOn {U K : Set (Vec d)} {u ψ : Vec d → ℝ}
    (hu : LocallyIntegrableOn u U) (hK : IsCompact K) (hKU : K ⊆ U) (hψ : Continuous ψ)
    (hψK : ∀ x ∉ K, ψ x = 0) : Integrable fun x => u x * ψ x := by
  have h1 : IntegrableOn (fun x => u x * ψ x) K :=
    (hu.integrableOn_compact_subset hKU hK).mul_continuousOn hψ.continuousOn hK
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  intro x hx
  by_contra hxK
  exact hx (by simp [hψK x hxK])

private theorem tsupport_comp_sub_subset {φ : Vec d → ℝ} {a : Vec d} {K : Set (Vec d)}
    (hK : ∀ x ∈ tsupport φ, x + a ∈ K) : tsupport (fun y => φ (y - a)) ⊆ K := by
  intro y hy
  have hy' : y - a ∈ tsupport φ :=
    closure_minimal (t := (fun y => y - a) ⁻¹' tsupport φ) (fun z hz => subset_tsupport φ hz)
      ((isClosed_tsupport φ).preimage (continuous_sub_right a)) hy
  simpa using hK _ hy'

private theorem hasCompactSupport_comp_sub {φ : Vec d → ℝ} (hφc : HasCompactSupport φ)
    (a : Vec d) : HasCompactSupport fun y => φ (y - a) :=
  IsCompact.of_isClosed_subset (IsCompact.image hφc ((continuous_id.add continuous_const : Continuous fun x : Vec d => x + a)))
    (isClosed_tsupport _) (tsupport_comp_sub_subset fun x hx => ⟨x, hx, rfl⟩)

/-- `x ↦ u(x + a) φ(x)` is integrable when `u` is locally integrable on `U` and
`tsupport φ + a ⊆ U`. -/
private theorem integrable_shift_mul {U : Set (Vec d)} {u φ : Vec d → ℝ}
    (hu : LocallyIntegrableOn u U) (hφ : Continuous φ) (hφc : HasCompactSupport φ) {a : Vec d}
    (ha : ∀ x ∈ tsupport φ, x + a ∈ U) : Integrable fun x => u (x + a) * φ x := by
  have : Integrable fun y => u y * φ (y - a) :=
    integrable_mul_of_locallyIntegrableOn hu (IsCompact.image hφc ((continuous_id.add continuous_const : Continuous fun x : Vec d => x + a)))
      (by rintro _ ⟨x, hx, rfl⟩; exact ha x hx) (hφ.comp (continuous_sub_right a))
      fun y hy => image_eq_zero_of_notMem_tsupport fun h' => hy ⟨y - a, h', by simp⟩
  simpa using this.comp_add_right a

/-- **Discrete integration by parts** for a locally integrable `f` on `U` and a continuous `g`
with compact support such that `tsupport g` and `tsupport g + h e_k` lie in `U`. -/
theorem integral_differenceQuotient_mul_eq_neg_of_tsupport {U : Set (Vec d)} {k : Fin d} {h : ℝ}
    {f g : Vec d → ℝ} (hf : LocallyIntegrableOn f U) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hsupp : ∀ x ∈ tsupport g, x ∈ U ∧ x + h • unitVector k ∈ U) :
    ∫ x, differenceQuotient k h f x * g x = -∫ x, f x * differenceQuotient k (-h) g x := by
  refine integral_differenceQuotient_mul_eq_neg ?_ ?_
  · exact integrable_mul_of_locallyIntegrableOn hf hgc (fun x hx => (hsupp x hx).1) hg
      fun x hx => image_eq_zero_of_notMem_tsupport hx
  · exact integrable_mul_of_locallyIntegrableOn hf
      (IsCompact.image hgc ((continuous_id.add continuous_const : Continuous fun x : Vec d => x + h • unitVector k)))
      (by rintro _ ⟨x, hx, rfl⟩; exact (hsupp x hx).2) (hg.comp (continuous_sub_right _))
      fun y hy => image_eq_zero_of_notMem_tsupport fun h' => hy ⟨_, h', by simp⟩

/-! ### Test functions in `L²(U)`: density and the Riesz representation -/

/-- The smooth compactly supported tests in `U`, as a subspace of the functions on `ℝ^d`. -/
def spatialTestSubmodule (U : Set (Vec d)) : Submodule ℝ (Vec d → ℝ) where
  carrier := {φ | IsSpatialTest U φ}
  add_mem' := fun {φ ψ} hφ hψ => ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
    (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  smul_mem' := fun c φ hφ => ⟨hφ.1.const_smul c,
    hφ.2.1.mono (Function.support_const_smul_subset c φ),
    (closure_mono (Function.support_const_smul_subset c φ)).trans hφ.2.2⟩

private theorem isSpatialTest_coe {U : Set (Vec d)} (φ : spatialTestSubmodule U) :
    IsSpatialTest U φ :=
  φ.2

private theorem memLp_two_of_isSpatialTest {U : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : IsSpatialTest U φ) (V : Set (Vec d)) : MemLp φ 2 (volume.restrict V) :=
  (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict V

private theorem memLp_two_coordinateDerivative {U : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : IsSpatialTest U φ) (k : Fin d) (V : Set (Vec d)) :
    MemLp (coordinateDerivative k φ) 2 (volume.restrict V) :=
  (((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    (hφ.2.1.fderiv_apply (𝕜 := ℝ) (unitVector k))).restrict V

/-- The class in `L²(U)` of a test function in `U`. -/
def spatialTestToL2 (U : Set (Vec d)) :
    spatialTestSubmodule U →ₗ[ℝ] Lp ℝ 2 (volume.restrict U) where
  toFun φ := (memLp_two_of_isSpatialTest (isSpatialTest_coe φ) U).toLp φ
  map_add' φ ψ := MemLp.toLp_add (memLp_two_of_isSpatialTest (isSpatialTest_coe φ) U)
    (memLp_two_of_isSpatialTest (isSpatialTest_coe ψ) U)
  map_smul' c φ := MemLp.toLp_const_smul c (memLp_two_of_isSpatialTest (isSpatialTest_coe φ) U)

theorem norm_spatialTestToL2 {U : Set (Vec d)} (φ : spatialTestSubmodule U) :
    ‖spatialTestToL2 U φ‖ = (eLpNorm (φ : Vec d → ℝ) 2 (volume.restrict U)).toReal :=
  Lp.norm_toLp _ (memLp_two_of_isSpatialTest (isSpatialTest_coe φ) U)

theorem inner_spatialTestToL2 {U : Set (Vec d)} (F : Lp ℝ 2 (volume.restrict U))
    (φ : spatialTestSubmodule U) : inner ℝ F (spatialTestToL2 U φ) = ∫ x in U, F x * (φ : Vec d → ℝ) x := by
  change inner ℝ F ((memLp_two_of_isSpatialTest (isSpatialTest_coe φ) U).toLp φ) = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_two_of_isSpatialTest (isSpatialTest_coe φ) U)]
    with x hx
  rw [hx]
  simp [mul_comm]

/-- The test functions are dense in `L²(U)` for an open `U`. -/
theorem denseRange_spatialTestToL2 {U : Set (Vec d)} (hU : IsOpen U) :
    DenseRange (spatialTestToL2 U) := by
  have hcl : (LinearMap.range (spatialTestToL2 U)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro F hF
    rw [Submodule.mem_orthogonal] at hF
    have hzero : ∀ φ : spatialTestSubmodule U, ∫ x in U, F x * (φ : Vec d → ℝ) x = 0 := fun φ => by
      rw [← inner_spatialTestToL2, real_inner_comm]
      exact hF _ (LinearMap.mem_range_self _ φ)
    have hloc : LocallyIntegrableOn (F : Vec d → ℝ) U (volume.restrict U) :=
      ((Lp.memLp F).locallyIntegrable one_le_two).locallyIntegrableOn U
    have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgU => by
      simpa [smul_eq_mul, mul_comm] using hzero ⟨g, hg, hgc, hgU⟩
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [hae, ae_restrict_mem hU.measurableSet] with x hx hxU
    exact hx hxU
  have := Submodule.dense_iff_topologicalClosure_eq_top.2 hcl
  rwa [LinearMap.coe_range] at this

private theorem ofReal_le_of_sq_le {a M : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ M * a) :
    ENNReal.ofReal a ≤ ENNReal.ofReal M := by
  rcases ha.eq_or_lt with h0 | hpos
  · simp [← h0]
  · exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-- The Cauchy–Schwarz inequality `|∫_V f ψ| ≤ ‖f‖_{L²(V)} ‖ψ‖_{L²(V)}`. -/
private theorem abs_setIntegral_mul_le_eLpNorm {V : Set (Vec d)} {f ψ : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict V)) (hψ : MemLp ψ 2 (volume.restrict V)) :
    |∫ x in V, f x * ψ x| ≤
      (eLpNorm f 2 (volume.restrict V)).toReal * (eLpNorm ψ 2 (volume.restrict V)).toReal := by
  have hint : ∫ x in V, f x * ψ x = inner ℝ (hf.toLp f) (hψ.toLp ψ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hψ.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp [mul_comm]
  rw [hint]
  have h := abs_real_inner_le_norm (hf.toLp f) (hψ.toLp ψ)
  rwa [Lp.norm_toLp, Lp.norm_toLp] at h

/-- **The `L²` norm by duality**: on an open `U`, if `|∫_U f φ| ≤ M ‖φ‖_{L²(U)}` for every test
function `φ` in `U`, then `‖f‖_{L²(U)} ≤ M`. -/
theorem eLpNorm_le_of_abs_integral_mul_le {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict U)) {M : ℝ}
    (hM : ∀ φ, IsSpatialTest U φ →
      |∫ x in U, f x * φ x| ≤ M * (eLpNorm φ 2 (volume.restrict U)).toReal) :
    eLpNorm f 2 (volume.restrict U) ≤ ENNReal.ofReal M := by
  have hall : ∀ G : Lp ℝ 2 (volume.restrict U), |inner ℝ (hf.toLp f) G| ≤ M * ‖G‖ := by
    intro G
    refine (denseRange_spatialTestToL2 hU).induction_on G ?_ ?_
    · exact isClosed_le (continuous_const.inner continuous_id).abs
        (continuous_const.mul continuous_norm)
    · intro φ
      rw [inner_spatialTestToL2, norm_spatialTestToL2]
      have : ∫ x in U, hf.toLp f x * (φ : Vec d → ℝ) x = ∫ x in U, f x * (φ : Vec d → ℝ) x :=
        integral_congr_ae (by filter_upwards [hf.coeFn_toLp] with x hx; rw [hx])
      rw [this]
      exact hM φ (isSpatialTest_coe φ)
  have h1 := hall (hf.toLp f)
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h1
  have h2 : eLpNorm f 2 (volume.restrict U) = ENNReal.ofReal ‖hf.toLp f‖ := by
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
  rw [h2]
  exact ofReal_le_of_sq_le (norm_nonneg _) h1

/-- **Riesz representation on test functions**: on an open `U`, a linear functional `L` on the
test functions with `|L φ| ≤ M ‖φ‖_{L²(U)}` is `L φ = ∫_U g φ` for some `g ∈ L²(U)` with
`‖g‖_{L²(U)} ≤ M`. -/
theorem exists_memLp_eq_integral_mul {U : Set (Vec d)} (hU : IsOpen U)
    (L : spatialTestSubmodule U →ₗ[ℝ] ℝ) {M : ℝ}
    (hL : ∀ φ : spatialTestSubmodule U,
      |L φ| ≤ M * (eLpNorm (φ : Vec d → ℝ) 2 (volume.restrict U)).toReal) :
    ∃ g : Vec d → ℝ, MemLp g 2 (volume.restrict U) ∧
      eLpNorm g 2 (volume.restrict U) ≤ ENNReal.ofReal M ∧
      ∀ φ : spatialTestSubmodule U, L φ = ∫ x in U, g x * (φ : Vec d → ℝ) x := by
  have hbd : ∀ φ, ‖L φ‖ ≤ M * ‖spatialTestToL2 U φ‖ := fun φ => by
    rw [Real.norm_eq_abs, norm_spatialTestToL2]
    exact hL φ
  have hdense := denseRange_spatialTestToL2 hU
  obtain ⟨G, hG⟩ : ∃ G : Lp ℝ 2 (volume.restrict U),
      ∀ x, inner ℝ G x = L.extendOfNorm (spatialTestToL2 U) x :=
    ⟨_, fun _ => InnerProductSpace.toDual_symm_apply⟩
  refine ⟨G, Lp.memLp G, ?_, fun φ => ?_⟩
  · have h1 : ‖G‖ ^ 2 ≤ M * ‖G‖ := by
      rw [← real_inner_self_eq_norm_sq, hG]
      refine (le_abs_self _).trans ?_
      simpa [Real.norm_eq_abs] using LinearMap.norm_extendOfNorm_apply_le hdense M hbd G
    have h2 : eLpNorm (G : Vec d → ℝ) 2 (volume.restrict U) = ENNReal.ofReal ‖G‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G)]
    rw [h2]
    exact ofReal_le_of_sq_le (norm_nonneg _) h1
  · rw [← LinearMap.extendOfNorm_eq hdense ⟨M, hbd⟩ φ, ← hG, inner_spatialTestToL2]

/-! ### The shifted pairing `s ↦ ∫ u(x + s e_k) φ(x) dx` -/

private theorem coordinateDerivative_comp_sub {φ : Vec d → ℝ} (hφ : Differentiable ℝ φ)
    (k : Fin d) (a y : Vec d) :
    coordinateDerivative k (fun z => φ (z - a)) y = coordinateDerivative k φ (y - a) := by
  have h := (hφ (y - a)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const a)
  simp only [coordinateDerivative]
  rw [show (fun z => φ (z - a)) = φ ∘ (fun z => id z - a) from rfl, h.fderiv]
  simp

/-- `s ↦ ∫_K u(y) φ(y - s e_k) dy` has the derivative `-∫_K u(y) ∂_k φ(y - s e_k) dy`. -/
private theorem hasDerivAt_shiftPairing {K : Set (Vec d)} (hK : IsCompact K) {u φ : Vec d → ℝ}
    (hu : IntegrableOn u K) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (k : Fin d)
    (s : ℝ) :
    HasDerivAt (fun t => ∫ y in K, u y * φ (y - t • unitVector k))
      (∫ y in K, u y * -coordinateDerivative k φ (y - s • unitVector k)) s := by
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdc : Continuous (coordinateDerivative k φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hdc.bounded_above_of_compact_support
    (hφc.fderiv_apply (𝕜 := ℝ) (unitVector k))
  have hcont : ∀ t : ℝ, Continuous fun y => φ (y - t • unitVector k) := fun t =>
    hφ.continuous.comp (continuous_sub_right _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
    (F := fun t y => u y * φ (y - t • unitVector k))
    (F' := fun t y => u y * -coordinateDerivative k φ (y - t • unitVector k))
    (bound := fun y => ‖u y‖ * C) (x₀ := s) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun t => hu.aestronglyMeasurable.mul (hcont t).aestronglyMeasurable
  · exact hu.mul_continuousOn (hcont s).continuousOn hK
  · exact hu.aestronglyMeasurable.mul
      ((hdc.comp (continuous_sub_right _)).neg).aestronglyMeasurable
  · refine Eventually.of_forall fun y t _ => ?_
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  · exact hu.norm.mul_const C
  · refine Eventually.of_forall fun y t _ => ?_
    have hline : HasDerivAt (fun t : ℝ => y - t • unitVector k) (-unitVector k) t := by
      simpa using ((hasDerivAt_id t).smul_const (unitVector k)).const_sub y
    have := ((hφ1 (y - t • unitVector k)).hasFDerivAt.comp_hasDerivAt t hline).const_mul (u y)
    simpa [coordinateDerivative, Function.comp_def] using this

/-- `∫_K u(y) φ(y - s e_k) dy = ∫ u(x + s e_k) φ(x) dx` when `tsupport φ + s e_k ⊆ K`. -/
private theorem setIntegral_shift_eq {K : Set (Vec d)} {u φ : Vec d → ℝ} (k : Fin d) (s : ℝ)
    (hK : ∀ x ∈ tsupport φ, x + s • unitVector k ∈ K) :
    ∫ y in K, u y * φ (y - s • unitVector k) = ∫ x, u (x + s • unitVector k) * φ x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa using (integral_add_right_eq_self (μ := volume)
      (fun y => u y * φ (y - s • unitVector k)) (s • unitVector k)).symm
  · intro y hy
    have : y - s • unitVector k ∉ tsupport φ := fun h => hy (by simpa using hK _ h)
    simp [image_eq_zero_of_notMem_tsupport this]

/-- The derivative of the shifted pairing is `∫_U ∂_k u(y) φ(y - s e_k) dy`. -/
private theorem shiftPairing_deriv_eq {U K : Set (Vec d)} {k : Fin d} {u g φ : Vec d → ℝ}
    (hu : HasWeakPartialDerivative U k u g) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hKU : K ⊆ U) {s : ℝ}
    (hK : ∀ x ∈ tsupport φ, x + s • unitVector k ∈ K) :
    ∫ y in K, u y * -coordinateDerivative k φ (y - s • unitVector k) =
      ∫ y in U, g y * φ (y - s • unitVector k) := by
  have hts : tsupport (fun y => φ (y - s • unitVector k)) ⊆ K := tsupport_comp_sub_subset hK
  have hψtest : IsSpatialTest U fun y => φ (y - s • unitVector k) :=
    ⟨hφ.comp (contDiff_id.sub contDiff_const), hasCompactSupport_comp_sub hφc _, hts.trans hKU⟩
  have hdψ := coordinateDerivative_comp_sub (hφ.differentiable (by simp)) k (s • unitVector k)
  have hw := hu.2.2 _ hψtest
  have hvan : ∀ y ∉ K,
      u y * coordinateDerivative k (fun z => φ (z - s • unitVector k)) y = 0 := fun y hy => by
    simp [coordinateDerivative, fderiv_of_notMem_tsupport ℝ (fun h => hy (hts h))]
  have hvanU : ∀ y ∉ U,
      u y * coordinateDerivative k (fun z => φ (z - s • unitVector k)) y = 0 :=
    fun y hy => hvan y fun h => hy (hKU h)
  calc ∫ y in K, u y * -coordinateDerivative k φ (y - s • unitVector k)
      = -∫ y in K, u y * coordinateDerivative k (fun z => φ (z - s • unitVector k)) y := by
        rw [← integral_neg]
        simp [hdψ]
    _ = -∫ y in U, u y * coordinateDerivative k (fun z => φ (z - s • unitVector k)) y := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
          setIntegral_eq_integral_of_forall_compl_eq_zero hvanU]
    _ = ∫ y in U, g y * φ (y - s • unitVector k) := by rw [hw, neg_neg]

private theorem eLpNorm_shift_restrict_le {φ : Vec d → ℝ} (hφ : Continuous φ) (a : Vec d)
    (V : Set (Vec d)) :
    eLpNorm (fun y => φ (y - a)) 2 (volume.restrict V) ≤ eLpNorm φ 2 volume :=
  (eLpNorm_restrict_le _ _ _ _).trans (eLpNorm_comp_measurePreserving hφ.aestronglyMeasurable
    (measurePreserving_sub_right volume a)).le

/-! ### Difference quotients are bounded by the derivative -/

/-- **The dual form of the difference quotient bound**: if `∂_k u = g` weakly in `U` and
`tsupport φ + t e_k ⊆ U` for `t` between `0` and `h`, then
`|∫ D_h^k u φ| ≤ ‖g‖_{L²(U)} ‖φ‖_{L²}`. -/
theorem abs_integral_differenceQuotient_mul_le {U : Set (Vec d)} {k : Fin d}
    {u g φ : Vec d → ℝ} (hu : HasWeakPartialDerivative U k u g)
    (hg : MemLp g 2 (volume.restrict U)) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) {h : ℝ}
    (hsupp : ∀ t ∈ uIcc 0 h, ∀ x ∈ tsupport φ, x + t • unitVector k ∈ U) :
    |∫ x, differenceQuotient k h u x * φ x| ≤
      (eLpNorm g 2 (volume.restrict U)).toReal * (eLpNorm φ 2 volume).toReal := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [differenceQuotient, div_zero, zero_mul, integral_zero, abs_zero]
    positivity
  have hφL : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  set K := (fun p : ℝ × Vec d => p.2 + p.1 • unitVector k) '' (uIcc 0 h ×ˢ tsupport φ)
  have hKc : IsCompact K := (isCompact_uIcc.prod hφc).image (by fun_prop)
  have hKU : K ⊆ U := by
    rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
    exact hsupp t ht x hx
  have hmemK : ∀ t ∈ uIcc 0 h, ∀ x ∈ tsupport φ, x + t • unitVector k ∈ K :=
    fun t ht x hx => ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  have huK : IntegrableOn u K := hu.1.integrableOn_compact_subset hKU hKc
  have hQ' : ∀ s ∈ uIcc 0 h,
      ‖∫ y in K, u y * -coordinateDerivative k φ (y - s • unitVector k)‖ ≤
        (eLpNorm g 2 (volume.restrict U)).toReal * (eLpNorm φ 2 volume).toReal := by
    intro s hs
    rw [shiftPairing_deriv_eq hu hφ hφc hKU (hmemK s hs), Real.norm_eq_abs]
    refine (abs_setIntegral_mul_le_eLpNorm hg (((hφ.continuous.comp
      (continuous_sub_right _)).memLp_of_hasCompactSupport
        (hasCompactSupport_comp_sub hφc _)).restrict U)).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hφL.eLpNorm_ne_top
      (eLpNorm_shift_restrict_le hφ.continuous _ U)) ENNReal.toReal_nonneg
  have hmvt := (convex_uIcc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hasDerivAt_shiftPairing hKc huK hφ hφc k s).hasDerivWithinAt) hQ'
    left_mem_uIcc right_mem_uIcc
  beta_reduce at hmvt
  rw [setIntegral_shift_eq k h (hmemK h right_mem_uIcc),
    setIntegral_shift_eq k 0 (hmemK 0 left_mem_uIcc)] at hmvt
  simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at hmvt
  have h1 : Integrable fun x => u (x + h • unitVector k) * φ x :=
    integrable_shift_mul hu.1 hφ.continuous hφc fun x hx => hKU (hmemK h right_mem_uIcc x hx)
  have h0 : Integrable fun x => u x * φ x := by
    simpa using integrable_shift_mul hu.1 hφ.continuous hφc (a := 0)
      fun x hx => by simpa using hKU (hmemK 0 left_mem_uIcc x hx)
  rw [integral_differenceQuotient_mul_eq h1 h0, abs_mul, abs_inv]
  calc |h|⁻¹ * |(∫ x, u (x + h • unitVector k) * φ x) - ∫ x, u x * φ x|
      ≤ |h|⁻¹ * ((eLpNorm g 2 (volume.restrict U)).toReal * (eLpNorm φ 2 volume).toReal * |h|) :=
        mul_le_mul_of_nonneg_left hmvt (by positivity)
    _ = (eLpNorm g 2 (volume.restrict U)).toReal * (eLpNorm φ 2 volume).toReal := by
        field_simp

private theorem isOpen_setOf_forall_add_smul_mem {U : Set (Vec d)} (hU : IsOpen U) (k : Fin d)
    (r : ℝ) : IsOpen {x : Vec d | ∀ t, |t| ≤ r → x + t • unitVector k ∈ U} := by
  rw [Metric.isOpen_iff]
  intro x hx
  set S := (fun t : ℝ => x + t • unitVector k) '' Icc (-r) r
  have hS : IsCompact S := isCompact_Icc.image (by fun_prop)
  have hSU : S ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hx t (abs_le.2 ht)
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hU hSU
  refine ⟨δ, hδ, fun y hy t ht => hδU (Metric.mem_cthickening_of_dist_le _ (x + t • unitVector k)
    δ S ⟨t, abs_le.1 ht, rfl⟩ ?_)⟩
  rw [dist_add_right]
  exact (Metric.mem_ball.1 hy).le

private theorem memLp_differenceQuotient {U V : Set (Vec d)} (hU : MeasurableSet U) {k : Fin d}
    {h : ℝ} {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict U))
    (hV : ∀ x ∈ V, x ∈ U ∧ x + h • unitVector k ∈ U) :
    MemLp (differenceQuotient k h u) 2 (volume.restrict V) := by
  have hT := (measurePreserving_add_right volume (h • unitVector k)).restrict_preimage hU
  have h1 : MemLp (fun x => u (x + h • unitVector k)) 2 (volume.restrict V) :=
    (hu.comp_measurePreserving hT).mono_measure
      (Measure.restrict_mono (fun x hx => (hV x hx).2) le_rfl)
  have h0 : MemLp u 2 (volume.restrict V) :=
    hu.mono_measure (Measure.restrict_mono (fun x hx => (hV x hx).1) le_rfl)
  convert (h1.sub h0).mul_const h⁻¹ using 1
  funext x
  simp [differenceQuotient, div_eq_mul_inv]

/-- **Difference quotients are bounded by the derivative**: if `u ∈ L²(U)` has the weak derivative
`∂_k u = g ∈ L²(U)` on an open `U`, and `V + t e_k ⊆ U` for `|t| ≤ |h|`, then
`‖D_h^k u‖_{L²(V)} ≤ ‖∂_k u‖_{L²(U)}`. -/
theorem eLpNorm_differenceQuotient_le {U V : Set (Vec d)} (hU : IsOpen U) {k : Fin d}
    {u g : Vec d → ℝ} (hu : HasWeakPartialDerivative U k u g)
    (huL : MemLp u 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) {h : ℝ}
    (hV : ∀ t, |t| ≤ |h| → ∀ x ∈ V, x + t • unitVector k ∈ U) :
    eLpNorm (differenceQuotient k h u) 2 (volume.restrict V) ≤ eLpNorm g 2 (volume.restrict U) := by
  set W := {x : Vec d | ∀ t, |t| ≤ |h| → x + t • unitVector k ∈ U}
  have hVW : V ⊆ W := fun x hx t ht => hV t ht x hx
  have hWo : IsOpen W := isOpen_setOf_forall_add_smul_mem hU k |h|
  refine (eLpNorm_mono_measure _ (Measure.restrict_mono hVW le_rfl)).trans ?_
  have hmem : MemLp (differenceQuotient k h u) 2 (volume.restrict W) :=
    memLp_differenceQuotient hU.measurableSet huL fun x hx =>
      ⟨by simpa using hx 0 (by simp), hx h le_rfl⟩
  have := eLpNorm_le_of_abs_integral_mul_le hWo hmem
    (M := (eLpNorm g 2 (volume.restrict U)).toReal) fun φ hφ => by
      have hsW : ∀ x ∉ W, differenceQuotient k h u x * φ x = 0 := fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hφ.2.2 h')), mul_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsW,
        eLpNorm_restrict_eq_of_support_subset hφ.1.continuous.aestronglyMeasurable
          ((subset_tsupport φ).trans hφ.2.2)]
      exact abs_integral_differenceQuotient_mul_le hu hg hφ.1 hφ.2.1 fun t ht x hx =>
        hφ.2.2 hx t (by simpa using Set.abs_sub_left_of_mem_uIcc ht)
  rwa [ENNReal.ofReal_toReal hg.eLpNorm_ne_top] at this

/-- `eLpNorm_differenceQuotient_le` for `u ∈ H¹(U)` with weak gradient `Du`. -/
theorem IsW1p.eLpNorm_differenceQuotient_le {U V : Set (Vec d)} (hU : IsOpen U)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : IsW1p U 2 u Du) (k : Fin d) {h : ℝ}
    (hV : ∀ t, |t| ≤ |h| → ∀ x ∈ V, x + t • unitVector k ∈ U) :
    eLpNorm (differenceQuotient k h u) 2 (volume.restrict V) ≤
      eLpNorm (fun x => Du x k) 2 (volume.restrict U) :=
  QSH.eLpNorm_differenceQuotient_le hU (hu.2.2 k) hu.1 (hu.2.1.eval k) hV

/-- **The bound for `H¹₀` extended by zero**: for `u ∈ H¹₀(U)` on a bounded open `U` and every
direction `k` and step `h`, the extension by zero `ũ` satisfies
`‖D_h^k ũ‖_{L²(ℝ^d)} ≤ ‖∂_k u‖_{L²(U)}`. -/
theorem eLpNorm_differenceQuotient_indicator_le {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : H01 U u Du)
    (k : Fin d) (h : ℝ) :
    eLpNorm (differenceQuotient k h (U.indicator u)) 2 volume ≤
      eLpNorm (fun x => Du x k) 2 (volume.restrict U) := by
  obtain ⟨R, hR⟩ := hUb.subset_ball 0
  have hR' : ∀ x ∈ U, ‖x‖ < R := fun x hx => by simpa using hR hx
  have hUB₂ : U ⊆ Metric.ball (0 : Vec d) (R + 2 * |h|) := fun x hx => by
    simpa using (hR' x hx).trans_le (by linarith [abs_nonneg h])
  have hext := hu.zero_extend hU Metric.isOpen_ball Metric.isBounded_ball hUB₂
  have hind : (fun x => U.indicator Du x k) = U.indicator fun x => Du x k := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  have hwk := hext.2.2.1 k
  rw [hind] at hwk
  have hgL : MemLp (U.indicator fun x => Du x k) 2
      (volume.restrict (Metric.ball (0 : Vec d) (R + 2 * |h|))) := by
    rw [← hind]
    exact hext.2.1.eval k
  have hmain := QSH.eLpNorm_differenceQuotient_le Metric.isOpen_ball hwk hext.1 hgL
    (V := Metric.ball (0 : Vec d) (R + |h|)) (h := h) fun t ht x hx => by
      have hx' : ‖x‖ < R + |h| := by simpa using hx
      have : ‖x + t • unitVector k‖ < R + 2 * |h| :=
        calc ‖x + t • unitVector k‖ ≤ ‖x‖ + ‖t • unitVector k‖ := norm_add_le _ _
          _ < R + 2 * |h| := by rw [norm_smul_unitVector]; linarith
      simpa using this
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet,
    Measure.restrict_restrict hU.measurableSet, inter_eq_left.2 hUB₂] at hmain
  have hum : AEStronglyMeasurable (U.indicator u) volume :=
    (aestronglyMeasurable_indicator_iff hU.measurableSet).2 hu.1.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (differenceQuotient k h (U.indicator u)) volume := by
    have := ((hum.comp_measurePreserving
      (measurePreserving_add_right volume (h • unitVector k))).sub hum).mul_const h⁻¹
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp [differenceQuotient, div_eq_mul_inv]
  have hsupp : Function.support (differenceQuotient k h (U.indicator u)) ⊆
      Metric.ball (0 : Vec d) (R + |h|) := by
    intro x hx
    by_contra hxB
    have hxB' : ¬ ‖x‖ < R + |h| := by simpa using hxB
    apply hx
    have hx0 : x ∉ U := fun h' => hxB' ((hR' x h').trans_le (by linarith [abs_nonneg h]))
    have hx1 : x + h • unitVector k ∉ U := fun h' => hxB' (by
      have h1 := hR' _ h'
      calc ‖x‖ = ‖(x + h • unitVector k) - h • unitVector k‖ := by simp
        _ ≤ ‖x + h • unitVector k‖ + ‖h • unitVector k‖ := norm_sub_le _ _
        _ < R + |h| := by rw [norm_smul_unitVector]; linarith)
    simp [differenceQuotient, indicator_of_notMem hx0, indicator_of_notMem hx1]
  rwa [eLpNorm_restrict_eq_of_support_subset hmeas hsupp] at hmain

/-! ### The converse: bounded difference quotients give a weak derivative -/

/-- **Bounded difference quotients give a weak derivative**: on an open `U`, if `u ∈ L²(U)` and
`‖D_h^k u‖_{L²(V)} ≤ M` for every `0 < |h| < h₀` and every `V` with `V + t e_k ⊆ U` for
`|t| ≤ |h|`, then `u` has a weak derivative `∂_k u ∈ L²(U)` in `U` with
`‖∂_k u‖_{L²(U)} ≤ M`. -/
theorem exists_hasWeakPartialDerivative_of_eLpNorm_differenceQuotient_le {U : Set (Vec d)}
    (hU : IsOpen U) {k : Fin d} {u : Vec d → ℝ} (hu : MemLp u 2 (volume.restrict U))
    {M : ℝ≥0∞} (hM : M ≠ ⊤) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hbound : ∀ h : ℝ, h ≠ 0 → |h| < h₀ → ∀ V : Set (Vec d),
      (∀ t, |t| ≤ |h| → ∀ x ∈ V, x + t • unitVector k ∈ U) →
        eLpNorm (differenceQuotient k h u) 2 (volume.restrict V) ≤ M) :
    ∃ g : Vec d → ℝ, MemLp g 2 (volume.restrict U) ∧ eLpNorm g 2 (volume.restrict U) ≤ M ∧
      HasWeakPartialDerivative U k u g := by
  have huloc : LocallyIntegrableOn u U :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable one_le_two)
  have hint : ∀ φ : spatialTestSubmodule U,
      Integrable (fun x => u x * coordinateDerivative k φ x) (volume.restrict U) := fun φ =>
    hu.integrable_mul (memLp_two_coordinateDerivative (isSpatialTest_coe φ) k U)
  let L : spatialTestSubmodule U →ₗ[ℝ] ℝ :=
    { toFun := fun φ => -∫ x in U, u x * coordinateDerivative k φ x
      map_add' := fun φ ψ => by
        have hd : ∀ x, coordinateDerivative k ((φ + ψ : spatialTestSubmodule U) : Vec d → ℝ) x =
            coordinateDerivative k φ x + coordinateDerivative k ψ x := fun x => by
          have h1 := (((isSpatialTest_coe φ).1.differentiable (by simp) x).hasFDerivAt.add
            ((isSpatialTest_coe ψ).1.differentiable (by simp) x).hasFDerivAt).fderiv
          simp only [coordinateDerivative, Submodule.coe_add, h1]
          simp
        simp only [hd, mul_add]
        rw [integral_add (hint φ) (hint ψ)]
        ring
      map_smul' := fun c φ => by
        have hd : ∀ x, coordinateDerivative k ((c • φ : spatialTestSubmodule U) : Vec d → ℝ) x =
            c * coordinateDerivative k φ x := fun x => by
          have h1 := (((isSpatialTest_coe φ).1.differentiable (by simp) x).hasFDerivAt.const_smul
            c).fderiv
          simp only [coordinateDerivative, Submodule.coe_smul, h1]
          simp
        have hc : ∀ x, u x * (c * coordinateDerivative k φ x) =
            c * (u x * coordinateDerivative k φ x) := fun x => by ring
        simp only [hd, hc, integral_const_mul, RingHom.id_apply, smul_eq_mul]
        ring }
  have hL : ∀ φ : spatialTestSubmodule U,
      |L φ| ≤ M.toReal * (eLpNorm (φ : Vec d → ℝ) 2 (volume.restrict U)).toReal := by
    intro φ
    obtain ⟨hφs, hφc, hφU⟩ := isSpatialTest_coe φ
    change |-∫ x in U, u x * coordinateDerivative k φ x| ≤ _
    obtain ⟨δ, hδ, hδU⟩ := IsCompact.exists_cthickening_subset_open hφc hU hφU
    have hKc : IsCompact (Metric.cthickening δ (tsupport (φ : Vec d → ℝ))) :=
      IsCompact.cthickening hφc
    have huK : IntegrableOn u (Metric.cthickening δ (tsupport (φ : Vec d → ℝ))) :=
      huloc.integrableOn_compact_subset hδU hKc
    have hshK : ∀ s : ℝ, |s| ≤ δ → ∀ x ∈ tsupport (φ : Vec d → ℝ),
        x + s • unitVector k ∈ Metric.cthickening δ (tsupport (φ : Vec d → ℝ)) :=
      fun s hs x hx => Metric.mem_cthickening_of_dist_le _ x δ _ hx (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul_unitVector]
        exact hs)
    have hvan : ∀ S : Set (Vec d), tsupport (φ : Vec d → ℝ) ⊆ S →
        ∫ y in S, u y * coordinateDerivative k φ y =
          ∫ y, u y * coordinateDerivative k φ y := fun S hS =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        simp [coordinateDerivative, fderiv_of_notMem_tsupport ℝ (fun h => hy (hS h))]
    have hval : ∫ y in Metric.cthickening δ (tsupport (φ : Vec d → ℝ)),
        u y * -coordinateDerivative k φ (y - (0 : ℝ) • unitVector k) =
          -∫ x in U, u x * coordinateDerivative k φ x := by
      simp only [zero_smul, sub_zero, mul_neg, integral_neg]
      rw [hvan _ (Metric.self_subset_cthickening _), hvan U hφU]
    have hlim := (hasDerivAt_shiftPairing hKc huK hφs hφc k 0).tendsto_slope_zero
    rw [hval] at hlim
    refine le_of_tendsto hlim.abs ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (lt_min hh₀ hδ))] with t ht0 htb
    have ht0' : t ≠ 0 := ht0
    have hta : |t| < min h₀ δ := by simpa [Real.dist_eq] using htb
    have htδ : |t| ≤ δ := (hta.trans_le (min_le_right _ _)).le
    have hth₀ : |t| < h₀ := hta.trans_le (min_le_left _ _)
    rw [zero_add, setIntegral_shift_eq k t (hshK t htδ),
      setIntegral_shift_eq k 0 (hshK 0 (by simp [hδ.le]))]
    simp only [zero_smul, add_zero, smul_eq_mul]
    have hVK : ∀ s, |s| ≤ |t| → ∀ x ∈ tsupport (φ : Vec d → ℝ), x + s • unitVector k ∈ U :=
      fun s hs x hx => hδU (hshK s (hs.trans htδ) x hx)
    have h1 : Integrable fun x => u (x + t • unitVector k) * (φ : Vec d → ℝ) x :=
      integrable_shift_mul huloc hφs.continuous hφc fun x hx => hVK t le_rfl x hx
    have h0 : Integrable fun x => u x * (φ : Vec d → ℝ) x := by
      simpa using integrable_shift_mul huloc hφs.continuous hφc (a := 0)
        fun x hx => by simpa using hφU hx
    rw [← integral_differenceQuotient_mul_eq h1 h0]
    have hsV : ∀ x ∉ tsupport (φ : Vec d → ℝ), differenceQuotient k t u x * (φ : Vec d → ℝ) x = 0 :=
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsV]
    have hDb := hbound t ht0' hth₀ _ hVK
    have hDm : MemLp (differenceQuotient k t u) 2
        (volume.restrict (tsupport (φ : Vec d → ℝ))) :=
      memLp_differenceQuotient hU.measurableSet hu fun x hx => ⟨hφU hx, hVK t le_rfl x hx⟩
    refine (abs_setIntegral_mul_le_eLpNorm hDm
      (memLp_two_of_isSpatialTest (isSpatialTest_coe φ) _)).trans ?_
    rw [eLpNorm_restrict_eq_of_support_subset hφs.continuous.aestronglyMeasurable
        (subset_tsupport _),
      ← eLpNorm_restrict_eq_of_support_subset (s := U) hφs.continuous.aestronglyMeasurable
        ((subset_tsupport _).trans hφU)]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hM hDb) ENNReal.toReal_nonneg
  obtain ⟨g, hgL, hgM, hgrep⟩ := exists_memLp_eq_integral_mul hU L hL
  refine ⟨g, hgL, by rwa [ENNReal.ofReal_toReal hM] at hgM, huloc,
    locallyIntegrableOn_of_locallyIntegrable_restrict (hgL.locallyIntegrable one_le_two),
    fun φ hφ => ?_⟩
  have := hgrep ⟨φ, hφ⟩
  change -∫ x in U, u x * coordinateDerivative k φ x = _ at this
  linarith

/-- **Bounded difference quotients of the derivatives give `H²`**: on an open `U`, if
`u ∈ H¹(U)` with weak gradient `Du` and `‖D_h^k ∂_j u‖_{L²(V)} ≤ M j k` for every `j`, `k`, every
`0 < |h| < h₀` and every `V` with `V + t e_k ⊆ U` for `|t| ≤ |h|`, then `u ∈ H²(U)` with
`‖∂_k ∂_j u‖_{L²(U)} ≤ M j k`. -/
theorem exists_isW2p_of_eLpNorm_differenceQuotient_le {U : Set (Vec d)} (hU : IsOpen U)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : IsW1p U 2 u Du) {M : Fin d → Fin d → ℝ≥0∞}
    (hM : ∀ j k, M j k ≠ ⊤) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hbound : ∀ j k : Fin d, ∀ h : ℝ, h ≠ 0 → |h| < h₀ → ∀ V : Set (Vec d),
      (∀ t, |t| ≤ |h| → ∀ x ∈ V, x + t • unitVector k ∈ U) →
        eLpNorm (differenceQuotient k h fun x => Du x j) 2 (volume.restrict V) ≤ M j k) :
    ∃ D2u : Fin d → Vec d → Vec d, IsW2p U 2 u Du D2u ∧
      ∀ j k, eLpNorm (fun x => D2u j x k) 2 (volume.restrict U) ≤ M j k := by
  have hex : ∀ j k : Fin d, ∃ g : Vec d → ℝ, MemLp g 2 (volume.restrict U) ∧
      eLpNorm g 2 (volume.restrict U) ≤ M j k ∧
        HasWeakPartialDerivative U k (fun x => Du x j) g := fun j k =>
    exists_hasWeakPartialDerivative_of_eLpNorm_differenceQuotient_le hU (hu.2.1.eval j)
      (hM j k) hh₀ (hbound j k)
  choose G hGL hGM hGw using hex
  exact ⟨fun j x k => G j k x,
    ⟨hu, fun j => ⟨hu.2.1.eval j, MemLp.of_eval fun k => hGL j k, fun k => hGw j k⟩⟩,
    fun j k => hGM j k⟩

end QSH
