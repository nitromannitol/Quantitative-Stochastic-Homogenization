import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma84

/-!
# Section 8.2: Lemma 8.6

Armstrong–Kuusi–Mourrat, Section 8.2, Lemma 8.6 (AKM 19363-19456): the difference `w^ε - u` in
weak norms, from the identity `∇w^ε - ∇u = ∑_k (ψ_k ∇φ_{e_k}(·/ε) + εφ̃^ε_k ∇ψ_k)` of the proof
of Lemma 8.4 (`ae_grad_eq_lemma84Gradient`), the multipliers `ψ_k = η ∂_{x_k} u` of (8.15) and
(8.16) (`exists_lemma84_multipliers`), the definition of `E(ε)` and (8.19), and the global
Meyers estimate (8.17) as a hypothesis.

This file, step 1 of the printed proof (AKM 19372-19385): at one time, the `H̲⁻¹(U)` norm of a
coordinate of `∇w^ε - ∇u` is at most
`∑_k ‖ψ_k‖_{L^∞(W^{1,∞})} ‖∂_i φ_{e_k}(·/ε)‖_{H̲⁻¹(□₀)} + ∑_k ‖∇ψ_k‖_{L^∞} ‖εφ̃^ε_k‖_{L̲²(U)}`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The `H̲⁻¹(U)` norm of an `L²(U)` function times a bounded multiplier:
`‖Φ m‖_{H̲⁻¹(U)} ≤ |U|^{1/d} B ‖Φ‖_{L̲²(U)}` for `|m| ≤ B` on `U`. -/
theorem negativeSobolevOneNorm_mul_le_of_abs_le {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) (hUm : MeasurableSet U) {Φ m : Vec d → ℝ}
    (hΦ : MemLp Φ 2 (volume.restrict U)) (hm : AEStronglyMeasurable m (volume.restrict U))
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x ∈ U, |m x| ≤ B) :
    negativeSobolevOneNorm 2 U (fun x => Φ x * m x) 0 ≤
      ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d)) *
        (ENNReal.ofReal B * PDE.eLpMeanNormOn U 2 Φ) := by
  have hΦm : MemLp (fun x => Φ x * m x) 2 (volume.restrict U) := by
    refine MemLp.of_le (g := fun x => B * Φ x) (hΦ.const_mul B) (hΦ.aestronglyMeasurable.mul hm)
      ((ae_restrict_mem hUm).mono fun x hx => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hB0, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg _)
  refine (negativeSobolevOneNorm_two_le hU0 hUt hΦm).trans ?_
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  gcongr
  exact ENNReal.ofReal_toReal_le.trans (eLpMeanNormOn_mul_le_of_abs_le hUm hΦ.aestronglyMeasurable hm hB)

/-- **Step 1 of the proof of Lemma 8.6, at one time** (AKM 19372-19385). With `g_k` the slice of
`ψ_k` (`C¹` on `ℝ^d`, `|g_k| ≤ M₀`, `|∂_j g_k| ≤ M₁` on `U`), `D_k` the coordinate `∂_iφ_{e_k}(·/ε)`
(in `L²(□₀)`), `Φ_k = εφ̃^ε_k` and `h_k` the coordinate `∂_iψ_k` of the slice (`|h_k| ≤ B` on `U`),
`‖∑_k (g_k D_k + Φ_k h_k)‖_{H̲⁻¹(U)} ≤ ∑_k C(U)(2M₀ + dM₁) ‖D_k‖_{H̲⁻¹(□₀)}
+ ∑_k |U|^{1/d} B ‖Φ_k‖_{L̲²(U)}`: the first sum is the term
`‖η∇u‖_{L^∞(I;W^{1,∞}(U))} ‖∇φ_{e_k}(·/ε)‖_{H⁻¹(U)}` of the print
(`negativeSobolevOneNorm_mul_le_cube`), the second the term `‖∇(η∇u)‖_{L^∞} ‖εφ̃^ε_k‖_{L²(U)}`. -/
theorem negativeSobolevOneNorm_lemma86GradSlice_le {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) (hUm : MeasurableSet U) (hUsub : U ⊆ triadicCube d 0)
    {g Φ D h : Fin d → Vec d → ℝ} {M₀ M₁ B : ℝ} (hB0 : 0 ≤ B)
    (hg : ∀ k, ContDiff ℝ 1 (g k)) (hM₀ : ∀ k, ∀ x ∈ U, |g k x| ≤ M₀)
    (hM₁ : ∀ k, ∀ x ∈ U, ∀ j, |coordinateDerivative j (g k) x| ≤ M₁)
    (hD : ∀ k, MemLp (D k) 2 (volume.restrict (triadicCube d 0)))
    (hΦ : ∀ k, MemLp (Φ k) 2 (volume.restrict U))
    (hh : ∀ k, AEStronglyMeasurable (h k) (volume.restrict U)) (hB : ∀ k, ∀ x ∈ U, |h k x| ≤ B)
    (hgD : ∀ k, IntegrableOn (fun x => g k x * D k x) U)
    (hΦh : ∀ k, IntegrableOn (fun x => Φ k x * h k x) U) :
    negativeSobolevOneNorm 2 U (fun x => ∑ k, (g k x * D k x + Φ k x * h k x)) 0 ≤
      ∑ k, ENNReal.ofReal (volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M₀ + d * M₁)) *
          negativeSobolevOneNorm 2 (triadicCube d 0) (D k) 0 +
        ∑ k, ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d)) *
          (ENNReal.ofReal B * PDE.eLpMeanNormOn U 2 (Φ k)) := by
  have h0v : ∀ i : Fin d, IntegrableOn (fun x => (0 : Vec d → Vec d) x i) U := fun _ =>
    integrableOn_zero
  have e : (fun x => ∑ k, (g k x * D k x + Φ k x * h k x)) =
      fun x => (∑ k, g k x * D k x) + ∑ k, Φ k x * h k x := by
    funext x
    exact Finset.sum_add_distrib
  rw [e]
  calc negativeSobolevOneNorm 2 U (fun x => (∑ k, g k x * D k x) + ∑ k, Φ k x * h k x) 0
      = negativeSobolevOneNorm 2 U (fun x => (∑ k, g k x * D k x) + ∑ k, Φ k x * h k x)
          (fun x => (0 : Vec d → Vec d) x + (0 : Vec d → Vec d) x) := by
        congr 1
        funext x
        simp
    _ ≤ negativeSobolevOneNorm 2 U (fun x => ∑ k, g k x * D k x) 0 +
          negativeSobolevOneNorm 2 U (fun x => ∑ k, Φ k x * h k x) 0 :=
        negativeSobolevOneNorm_add_add_le (integrable_finsetSum _ fun k _ => hgD k)
          (integrable_finsetSum _ fun k _ => hΦh k) h0v h0v
    _ ≤ _ := by
        refine add_le_add ((negativeSobolevOneNorm_sum_zero_le Finset.univ fun k _ => hgD k).trans
          (Finset.sum_le_sum fun k _ => ?_))
          ((negativeSobolevOneNorm_sum_zero_le Finset.univ fun k _ => hΦh k).trans
          (Finset.sum_le_sum fun k _ => ?_))
        · exact negativeSobolevOneNorm_mul_le_cube hU0 hUsub (hg k) (hM₀ k) (hM₁ k) (hD k)
        · exact negativeSobolevOneNorm_mul_le_of_abs_le hU0 hUt hUm (hΦ k) (hh k) hB0 (hB k)

/-- **The `H̲⁻¹` norm of the corrector gradient**, the term `‖∇φ_{e_k}(·/ε)‖_{H⁻¹}` of step 1 bounded
as in (8.19) by the definition of `E(ε)` (ruling 3 of the section plan: the printed term is at most
the oscillation term of `E(ε)`): `∂_iφ_{e_k}(·/ε)` is the weak derivative of `Φ_k = εφ̃^ε_k`
(`hasWeakGradient_lemma84Corrector`), so `‖∂_iφ_{e_k}(·/ε)‖_{H̲⁻¹(V)} ≤ ‖Φ_k‖_{L̲²(V)}`. -/
theorem negativeSobolevOneNorm_correctorGrad_le {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) (k i : Fin d) {V : Set (Vec d)} (hV0 : volume V ≠ 0)
    (hΦ : MemLp (lemma84Corrector ε φ k) 2 (volume.restrict V)) :
    negativeSobolevOneNorm 2 V (fun x => Dφ (unitVector k) (ε⁻¹ • x) i) 0 ≤
      PDE.eLpMeanNormOn V 2 (lemma84Corrector ε φ k) := by
  refine negativeSobolevOneNorm_two_le_of_weakPartial hV0 i hΦ fun ψ hψ => ?_
  have h := (hasWeakGradient_lemma84Corrector hφ hε k i).2.2 ψ ⟨hψ.1, hψ.2.1, subset_univ _⟩
  simp only [Measure.restrict_univ] at h
  have hψ0 : ∀ x, x ∉ V → ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hψ.2.2 h')
  have hDψ0 : ∀ x, x ∉ V → coordinateDerivative i ψ x = 0 := fun x hx => by
    unfold coordinateDerivative
    rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hψ.2.2 (tsupport_fderiv_subset ℝ h'))),
      zero_apply]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hψ0 x hx, mul_zero],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hDψ0 x hx, mul_zero], h,
    neg_neg]

/-- ROUTE DEVIATION (erratum E7): the print (AKM 19386-19388) bounds `‖w^ε - u‖_{L²(I×U)}` by
"`‖w^ε - u‖_{L²(I×U)} ⩽ C‖∇w^ε - ∇u‖_{L²(I;H⁻¹(U))}`", which does not hold with `C` independent of
`r` (for `g ∈ H¹₀(U)`, `‖∇g‖_{H⁻¹(U)} ≤ √d ‖g - (g)_U‖_{L²(U)}`, which is `O(r^{1/2})` for a cutoff
`g = ζ_r` while `‖g‖_{L²} ≥ c`). Replacement (plan E7): `w^ε - u = ∑_k ψ_k Φ_k` with
`ψ_k = η∂_{x_k}u` and `Φ_k = εφ̃^ε_k`, so `‖w^ε - u‖ ≤ ∑_k ‖ψ_k‖_{L^∞} ‖Φ_k‖`, which (8.16) and the
definition of `E(ε)` bound by `C r^{-(2+d)/2} E(ε) ‖f‖`.

**Step 2 of the proof of Lemma 8.6, the product bound**: for `|ψ_k| ≤ B` on `V`,
`‖∑_k ψ_k Φ_k‖_{L̲²(V)} ≤ ∑_k B ‖Φ_k‖_{L̲²(V)}` (normalized norms on `V = U × I`). -/
theorem spaceTimeMeanLpNorm_sum_mul_le {V : Set (Vec d × ℝ)} (hVm : MeasurableSet V)
    {ψ : Fin d → Vec d × ℝ → ℝ} {Φ : Fin d → Vec d → ℝ} {B : ℝ}
    (hψm : ∀ k, AEStronglyMeasurable (ψ k) (volume.restrict V))
    (hΦm : ∀ k, AEStronglyMeasurable (fun z : Vec d × ℝ => Φ k z.1) (volume.restrict V))
    (hB : ∀ k, ∀ z ∈ V, |ψ k z| ≤ B) :
    spaceTimeMeanLpNorm V 2 (fun z => ∑ k, ψ k z * Φ k z.1) ≤
      ∑ k, ENNReal.ofReal B * spaceTimeMeanLpNorm V 2 (fun z : Vec d × ℝ => Φ k z.1) := by
  unfold spaceTimeMeanLpNorm
  have e : (fun z => ∑ k, ψ k z * Φ k z.1) = ∑ k, fun z : Vec d × ℝ => ψ k z * Φ k z.1 := by
    funext z
    simp [Finset.sum_apply]
  rw [e]
  refine (eLpNorm_sum_le one_le_two).trans
    (Finset.sum_le_sum fun k _ => ?_)
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (((hψm k).mul (hΦm k)).smul_measure _)
    (Measure.ae_smul_measure ((ae_restrict_mem hVm).mono fun z hz => ?_) _) 2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  exact mul_le_mul_of_nonneg_right (hB k z hz) (abs_nonneg _)

/-- The difference `w^ε - u = ∑_k (η ∂_{x_k}u) εφ̃^ε_k` of the two-scale expansion. -/
theorem parabolicTwoScaleExpansion_sub (ε : ℝ) (η : Vec d × ℝ → ℝ) (u : Vec d × ℝ → ℝ)
    (Du : Vec d × ℝ → Vec d) (φ : Vec d → Vec d → ℝ) (z : Vec d × ℝ) :
    parabolicTwoScaleExpansion ε η u Du φ z - u z =
      ∑ k, η z * Du z k * lemma84Corrector ε φ k z.1 := by
  simp only [parabolicTwoScaleExpansion, lemma84Corrector, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-! ## The fluxes -/

/-- A matrix applied to `v` is `∑_k v_k M e_k`. -/
private theorem mulVec_eq_sum_l86 (M : Mat d) (v : Vec d) :
    M.mulVec v = ∑ k : Fin d, v k • M.mulVec (unitVector k) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    unitVector, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem sum_smul_mulVec_unitVector_l86 (M : Mat d) (v : Vec d) (c : ℝ) {p : Fin d → ℝ}
    (hp : ∀ k, p k = c * v k) : ∑ k, p k • M.mulVec (unitVector k) = c • M.mulVec v := by
  rw [mulVec_eq_sum_l86 M v, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [hp k, mul_smul]

/-- **The flux identity of the proof of Lemma 8.6** (AKM 19392-19405), at a point where
`ψ_k = η ∂_{x_k}u`: with `∇w^ε = ∇u + ∑_k (ψ_k ∇φ_{e_k}(·/ε) + εφ̃^ε_k ∇ψ_k)`,
`a^ε∇w^ε - aBar∇u = ∑_k ψ_k (a^ε(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k) + ∑_k εφ̃^ε_k a^ε∇ψ_k
+ (1 - η)(a^ε - aBar)∇u`. The third term is `(1 - η)(a^ε - aBar)∇u` (the print:
`(1 - η)aBar∇u`, see `lemma_8_6_statement`). -/
theorem mulVec_lemma84Gradient_sub {Λ : ℝ} (a : CoefficientField d Λ) (aBar : Mat d) (ε : ℝ)
    (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) (η : Vec d × ℝ → ℝ)
    (ψ : Fin d → Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d) (z : Vec d × ℝ)
    (hψ : ∀ k, ψ k z = η z * Du z k) :
    (a (ε⁻¹ • z.1)).mulVec (lemma84Gradient ε φ Dφ ψ Du z) - aBar.mulVec (Du z) =
      ∑ k, ψ k z • lemma84Flux a aBar ε Dφ k z.1 +
        ∑ k, lemma84Corrector ε φ k z.1 • (a (ε⁻¹ • z.1)).mulVec (PDE.parSpaceGrad (ψ k) z) +
        (1 - η z) • ((a (ε⁻¹ • z.1)).mulVec (Du z) - aBar.mulVec (Du z)) := by
  have hA := sum_smul_mulVec_unitVector_l86 (a (ε⁻¹ • z.1)) (Du z) (η z) hψ
  have hB := sum_smul_mulVec_unitVector_l86 aBar (Du z) (η z) hψ
  simp only [lemma84Gradient, lemma84Flux, Matrix.mulVec_add, Matrix.mulVec_sum,
    Matrix.mulVec_smul, smul_sub, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, hA,
    hB, sub_smul, one_smul]
  abel

/-- **The flux identity of the proof of Lemma 8.6**, almost everywhere in `U × I`
(AKM 19392-19405). -/
theorem ae_flux_sub_eq_lemma86 {Λ : ℝ} {a : CoefficientField d Λ} (aBar : Mat d)
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    {η : Vec d × ℝ → ℝ} {ψ : Fin d → Vec d × ℝ → ℝ}
    (hψ : ∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁)) (u w : PDE.ParH1Function U (Ioo t₀ t₁))
    (hψu : ∀ k, ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), ψ k z = η z * u.grad z k)
    (hw : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) :
    ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      (a (ε⁻¹ • z.1)).mulVec (w.grad z) - aBar.mulVec (u.grad z) =
        ∑ k, ψ k z • lemma84Flux a aBar ε Dφ k z.1 +
          ∑ k, lemma84Corrector ε φ k z.1 •
            (a (ε⁻¹ • z.1)).mulVec (PDE.parSpaceGrad (ψ k) z) +
          (1 - η z) • ((a (ε⁻¹ • z.1)).mulVec (u.grad z) - aBar.mulVec (u.grad z)) := by
  filter_upwards [ae_grad_eq_lemma84Gradient hφ hε hU hψ u w hψu hw, ae_all_iff.2 hψu] with z hz hk
  rw [hz]
  exact mulVec_lemma84Gradient_sub a aBar ε φ Dφ η ψ u.grad z hk

end QSH
