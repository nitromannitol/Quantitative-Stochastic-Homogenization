import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# A continuous linear functional on `𝓓_K` through an integral of tests

Filled gap: the pairing of a distribution with a heat-represented test, used implicitly in D.1
for `u ∈ W^{-α,p}` (AKM 29087-29105) and in Proposition 5.21 Step 1 (AKM 13375-13382); ruling
FILL of lc-chk3 on qa-275e-form.

Let `T` be a continuous linear functional on `𝓓_K = C_c^∞` functions supported in a compact `K`,
and `(F x)_{x ∈ X}` a family in `𝓓_K` whose derivatives of every order are Bochner integrable as
bounded continuous functions. If `ψ ∈ 𝓓_K` is the pointwise integral, `ψ(z) = ∫ F x z dμ`, then
`T(ψ) = ∫ T(F x) dμ` (`map_eq_integral_of_apply_eq_integral`).

Proof. `T` is bounded by finitely many of the seminorms `sup |D^i f|`
(`Seminorm.bound_of_continuous`). So `T` factors through the map `J f = (D^i f)_{i ∈ s}` into a
finite product of Banach spaces of bounded continuous functions, and extends to a continuous
functional `g` on that product (Hahn–Banach). The derivatives of `ψ` are the integrals of the
derivatives of `F x` (`iteratedFDeriv_integral_eq`, differentiation under the integral sign), so
`J ψ = ∫ J (F x) dμ` in the product, and `T ψ = g (J ψ) = ∫ g (J (F x)) dμ = ∫ T (F x) dμ`.
-/

open MeasureTheory Function
open scoped Distributions ContDiff BoundedContinuousFunction

noncomputable section

namespace QSH

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : TopologicalSpace.Compacts E}
  {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-! Shortcut instances (the generic search does not reach them within its limits). -/

instance instNormedAddCommGroupBCFMultilinear (i : ℕ) :
    NormedAddCommGroup (E →ᵇ (E [×i]→L[ℝ] ℝ)) := inferInstance

instance instNormedSpaceBCFMultilinear (i : ℕ) : NormedSpace ℝ (E →ᵇ (E [×i]→L[ℝ] ℝ)) :=
  inferInstance

instance instCompleteSpaceBCFMultilinear (i : ℕ) : CompleteSpace (E →ᵇ (E [×i]→L[ℝ] ℝ)) :=
  inferInstance

instance instNormedAddCommGroupCLMMultilinear (i : ℕ) :
    NormedAddCommGroup (E →L[ℝ] E [×i]→L[ℝ] ℝ) := inferInstance

instance instNormedSpaceCLMMultilinear (i : ℕ) : NormedSpace ℝ (E →L[ℝ] E [×i]→L[ℝ] ℝ) :=
  inferInstance

instance instCompleteSpaceCLMMultilinear (i : ℕ) : CompleteSpace (E →L[ℝ] E [×i]→L[ℝ] ℝ) :=
  inferInstance

/-- The `i`-th derivative of a test, as a bounded continuous function. -/
abbrev testDerivBCF (i : ℕ) : 𝓓_{K}(E, ℝ) →L[ℝ] E →ᵇ (E [×i]→L[ℝ] ℝ) :=
  ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i

theorem testDerivBCF_apply (i : ℕ) (f : 𝓓_{K}(E, ℝ)) (z : E) :
    testDerivBCF i f z = iteratedFDeriv ℝ i f z := by
  rw [testDerivBCF, ContDiffMapSupportedIn.structureMapCLM_top_apply]

/-- `∫ D^i (F x) dμ` evaluated at `z` is `∫ D^i (F x) z dμ`. -/
theorem integral_testDerivBCF_apply {F : X → 𝓓_{K}(E, ℝ)} {i : ℕ}
    (hI : Integrable (fun x => testDerivBCF i (F x)) μ) (z : E) :
    (∫ x, testDerivBCF i (F x) ∂μ) z = ∫ x, iteratedFDeriv ℝ i (F x) z ∂μ := by
  rw [← BoundedContinuousFunction.evalCLM_apply ℝ z,
    ← ContinuousLinearMap.integral_comp_comm _ hI]
  simp only [BoundedContinuousFunction.evalCLM_apply, testDerivBCF_apply]

/-- **Differentiation under the integral sign, all orders.** If the derivatives of every order of
the tests `F x` are Bochner integrable as bounded continuous functions, the derivatives of
`z ↦ ∫ F x z dμ` are the integrals of the derivatives. -/
theorem iteratedFDeriv_integral_eq {F : X → 𝓓_{K}(E, ℝ)}
    (hI : ∀ i, Integrable (fun x => testDerivBCF i (F x)) μ) (i : ℕ) :
    iteratedFDeriv ℝ i (fun z => ∫ x, F x z ∂μ) = fun z => ∫ x, iteratedFDeriv ℝ i (F x) z ∂μ := by
  induction i with
  | zero =>
    funext z
    rw [iteratedFDeriv_zero_eq_comp]
    simp only [comp_apply, iteratedFDeriv_zero_eq_comp]
    exact (LinearIsometry.integral_comp_comm
      (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toLinearIsometry (fun x => F x z)).symm
  | succ i ih =>
    funext z
    rw [iteratedFDeriv_succ_eq_comp_left, ih, comp_apply]
    have hev : ∀ (j : ℕ) (y : E), AEStronglyMeasurable (fun x => iteratedFDeriv ℝ j (F x) y) μ :=
      fun j y => by
        have h := ((BoundedContinuousFunction.evalCLM ℝ y).continuous.comp_aestronglyMeasurable
          (hI j).aestronglyMeasurable)
        simpa only [comp_apply, BoundedContinuousFunction.evalCLM_apply, testDerivBCF_apply]
          using h
    have hle : ∀ (j : ℕ) (x : X) (y : E),
        ‖iteratedFDeriv ℝ j (F x) y‖ ≤ ‖testDerivBCF j (F x)‖ := fun j x y => by
      rw [← testDerivBCF_apply]
      exact BoundedContinuousFunction.norm_coe_le_norm _ _
    have hderiv : HasFDerivAt (fun y => ∫ x, iteratedFDeriv ℝ i (F x) y ∂μ)
        (∫ x, fderiv ℝ (iteratedFDeriv ℝ i (F x)) z ∂μ) z := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (s := Set.univ)
        (F' := fun y x => fderiv ℝ (iteratedFDeriv ℝ i (F x)) y)
        (bound := fun x => ‖testDerivBCF (i + 1) (F x)‖) Filter.univ_mem
        (Filter.Eventually.of_forall fun y => hev i y)
        ((hI i).norm.mono' (hev i z) (Filter.Eventually.of_forall fun x => hle i x z)) ?_
        (Filter.Eventually.of_forall fun x y _ => ?_) (hI (i + 1)).norm
        (Filter.Eventually.of_forall fun x y _ => ?_)
      · have h := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) ℝ
          ).continuous.comp_aestronglyMeasurable (hev (i + 1) z)
        refine h.congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [comp_apply, iteratedFDeriv_succ_eq_comp_left,
          LinearIsometryEquiv.apply_symm_apply]
      · rw [norm_fderiv_iteratedFDeriv]
        exact hle (i + 1) x y
      · exact (((F x).contDiff.differentiable_iteratedFDeriv
          (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top i))) y).hasFDerivAt
    rw [hderiv.fderiv]
    have hint : Integrable (fun x => fderiv ℝ (iteratedFDeriv ℝ i (F x)) z) μ := by
      refine (hI (i + 1)).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have h := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) ℝ
          ).continuous.comp_aestronglyMeasurable (hev (i + 1) z)
        refine h.congr (Filter.Eventually.of_forall fun x => ?_)
        simp only [comp_apply, iteratedFDeriv_succ_eq_comp_left,
          LinearIsometryEquiv.apply_symm_apply]
      · rw [norm_fderiv_iteratedFDeriv]
        exact hle (i + 1) x z
    have hc := ContinuousLinearMap.integral_comp_comm
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) ℝ).symm :
        (E →L[ℝ] E [×i]→L[ℝ] ℝ) →L[ℝ] E [×(i + 1)]→L[ℝ] ℝ) hint
    refine hc.symm.trans ?_
    simp only [iteratedFDeriv_succ_eq_comp_left, comp_apply]
    rfl

/-- **A continuous linear functional on `𝓓_K` commutes with the integral of a family of tests.**
Filled gap: the pairing of a distribution with a heat-represented test, used implicitly in D.1 for
`u ∈ W^{-α,p}` (AKM 29087-29105) and in Proposition 5.21 Step 1 (AKM 13375-13382). -/
theorem map_eq_integral_of_apply_eq_integral (T : 𝓓_{K}(E, ℝ) →L[ℝ] ℝ) {F : X → 𝓓_{K}(E, ℝ)}
    (hI : ∀ i, Integrable (fun x => testDerivBCF i (F x)) μ) {ψ : 𝓓_{K}(E, ℝ)}
    (hψ : ∀ z, ψ z = ∫ x, F x z ∂μ) :
    T ψ = ∫ x, T (F x) ∂μ := by
  classical
  -- `T` is bounded by finitely many derivative seminorms.
  obtain ⟨s₀, C, -, hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K)
    ((normSeminorm ℝ ℝ).comp T.toLinearMap) (continuous_norm.comp T.continuous)
  set s : Finset ℕ := insert 0 s₀
  let J : 𝓓_{K}(E, ℝ) →L[ℝ] ((i : s) → E →ᵇ (E [×(i : ℕ)]→L[ℝ] ℝ)) :=
    ContinuousLinearMap.pi fun i => testDerivBCF (i : ℕ)
  have hJ : ∀ f, ‖T f‖ ≤ C * ‖J f‖ := fun f => by
    have h := hC f
    simp only [Seminorm.comp_apply, coe_normSeminorm, ContinuousLinearMap.coe_coe,
      smul_apply, NNReal.smul_def, smul_eq_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ C.2)
    refine Seminorm.finset_sup_apply_le (norm_nonneg _) fun i hi => ?_
    rw [ContDiffMapSupportedIn.seminorm_apply]
    exact norm_le_pi_norm (J f) ⟨i, Finset.mem_insert_of_mem hi⟩
  have hinj : Injective J := fun f g hfg =>
    ContDiffMapSupportedIn.structureMapCLM_zero_injective ℝ
      (congrFun hfg ⟨0, Finset.mem_insert_self 0 s₀⟩)
  -- Hahn–Banach: `T ∘ J⁻¹` on the range of `J` extends to `B`.
  let e := LinearEquiv.ofInjective J.toLinearMap hinj
  let ℓ₀ : LinearMap.range J.toLinearMap →ₗ[ℝ] ℝ := T.toLinearMap ∘ₗ e.symm.toLinearMap
  have hℓ₀ : ∀ y, ‖ℓ₀ y‖ ≤ C * ‖y‖ := fun y => by
    have h := hJ (e.symm y)
    have hy : J (e.symm y) = (y : (i : s) → E →ᵇ (E [×(i : ℕ)]→L[ℝ] ℝ)) :=
      LinearEquiv.ofInjective_symm_apply (f := J.toLinearMap) y
    rw [hy] at h
    exact h
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq _ (ℓ₀.mkContinuous C hℓ₀)
  have hgJ : ∀ f, g (J f) = T f := fun f => by
    have h := hg (e f)
    rw [LinearMap.mkContinuous_apply] at h
    simpa [ℓ₀, e] using h
  -- `J ψ = ∫ J (F x) dμ`.
  have hJI : Integrable (fun x => J (F x)) μ := Integrable.of_eval fun i => hI i
  have hJψ : J ψ = ∫ x, J (F x) ∂μ := by
    funext i
    rw [← ContinuousLinearMap.proj_apply (R := ℝ) i (∫ x, J (F x) ∂μ),
      ← ContinuousLinearMap.integral_comp_comm _ hJI]
    ext z : 1
    change testDerivBCF (i : ℕ) ψ z = _
    simp only [ContinuousLinearMap.proj_apply]
    change _ = (∫ x, testDerivBCF (i : ℕ) (F x) ∂μ) z
    rw [integral_testDerivBCF_apply (hI i), testDerivBCF_apply]
    have hψf : (ψ : E → ℝ) = fun z => ∫ x, F x z ∂μ := funext hψ
    rw [hψf, iteratedFDeriv_integral_eq hI]
  rw [← hgJ, hJψ, ← ContinuousLinearMap.integral_comp_comm g hJI]
  simp only [hgJ]

end QSH
