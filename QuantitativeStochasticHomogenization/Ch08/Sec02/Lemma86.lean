import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma84

/-!
# Section 8.2: Lemma 8.6

Armstrong–Kuusi–Mourrat, Section 8.2, Lemma 8.6 (AKM 19363-19456): the difference `w^ε - u` in
weak norms, from the identity `∇w^ε - ∇u = ∑_k (ψ_k ∇φ_{e_k}(·/ε) + εφ̃^ε_k ∇ψ_k)` of the proof
of Lemma 8.4 (`ae_grad_eq_lemma84Gradient`), the multipliers `ψ_k = η ∂_{x_k} u` of (8.15) and
(8.16) (`exists_lemma84_multipliers`), the definition of `E(ε)` and (8.19), and the global
Meyers estimate (8.17) as a hypothesis.

The steps of the printed proof, in its order:
* step 1 (AKM 19372-19385): at one time, the `H̲⁻¹(U)` norm of a coordinate of `∇w^ε - ∇u` is at
  most `∑_k ‖ψ_k‖_{L^∞(W^{1,∞})} ‖∂_i φ_{e_k}(·/ε)‖_{H̲⁻¹(□₀)} + ∑_k ‖∇ψ_k‖_{L^∞} ‖εφ̃^ε_k‖_{L̲²(U)}`
  (`negativeSobolevOneNorm_lemma86GradSlice_le`), then over time
  (`timeVectorNegativeSobolevNorm_lemma86Grad_le`);
* step 2 (AKM 19386-19388), route deviation by erratum E7: `w^ε - u = ∑_k ψ_k εφ̃^ε_k` bounded
  directly (`ofReal_scalarRms_lemma86_le`);
* the fluxes (AKM 19389-19453): the identity of the print with the third term
  `(1 - η)(a^ε - aBar)∇u` (`ae_flux_sub_eq_lemma86`), the first two terms at one time
  (`negativeSobolevOneNorm_lemma86Flux_le`), the third by Hölder's inequality and (8.17)
  (`timeMeanL2_lemma84Term4_le`), over time (`timeVectorNegativeSobolevNorm_lemma86Flux_le`);
* the assembly `lemma_8_6_of_inputs`, with the global Meyers estimate (8.17) as the hypothesis
  `meyers_8_17_statement`, as for Lemma 8.4.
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
(`hasWeakGradient_lemma84Corrector`), so `‖∂_iφ_{e_k}(·/ε)‖_{H̲⁻¹(V)} ≤ ‖Φ_k‖_{L̲²(V)}`.

FORM (checked lc-chk3, ra73-1): "the definition of E(ε)" (AKM 19376, 19383) with the approved `E(ε)`
of RULING-8-2 item 3 (oscillation term): the printed `‖∇φ_{e_k}(·/ε)‖_{H⁻¹}` is bounded by
`‖εφ̃^ε_k‖_{L̲²}`, the weak derivative bound. -/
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

/-! ## Step 1 over time -/

/-- `U ⊆ □₀` of positive measure has `0 < |U| ≤ 1`. -/
private theorem volume_facts_l86 {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUsub : U ⊆ triadicCube d 0) :
    volume U ≠ ⊤ ∧ 0 < volume.real U ∧ volume.real U ≤ 1 ∧ volume (triadicCube d 0) = 1 := by
  have hQvol : volume (triadicCube d 0) = 1 := by rw [volume_triadicCube]; simp
  have hUle : volume U ≤ 1 := (measure_mono hUsub).trans_eq hQvol
  have hUt : volume U ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hUle
  refine ⟨hUt, ENNReal.toReal_pos hU0 hUt, ?_, hQvol⟩
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hUle)

/-- A bounded measurable factor preserves square integrability. -/
private theorem memLp_bdd_mul_l86 {μ : Measure (Vec d)} {c g : Vec d → ℝ} (hg : MemLp g 2 μ)
    (hc : AEStronglyMeasurable c μ) {M : ℝ} (hM : ∀ᵐ x ∂μ, |c x| ≤ M) :
    MemLp (fun x => c x * g x) 2 μ :=
  hg.of_le_mul (hc.mul hg.aestronglyMeasurable) (hM.mono fun x hx => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))

/-- The slices of the derivatives of a `C¹` function on `U × I` are continuous on `U`. -/
private theorem continuousOn_fderiv_slice_l86 {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    {Ψ : Vec d × ℝ → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ (U ×ˢ Ioo t₀ t₁)) (v : Vec d × ℝ) {t : ℝ}
    (ht : t ∈ Ioo t₀ t₁) : ContinuousOn (fun x => fderiv ℝ Ψ (x, t) v) U :=
  ((hΨ.continuousOn_fderiv_of_isOpen (hU.prod isOpen_Ioo) le_rfl).clm_apply
    continuousOn_const).comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx => ⟨hx, ht⟩

/-- The coordinates of `∇φ_{e_k}(·/ε)` are square integrable on `□₀`. -/
private theorem memLp_correctorGrad_l86 (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) (k i : Fin d) :
    MemLp (fun x => Dφ (unitVector k) (ε⁻¹ • x) i) 2 (volume.restrict (triadicCube d 0)) := by
  have hR : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hε
  have hsub : triadicCube d 0 ⊆ {y : Vec d | ε⁻¹ • y ∈ ball 0 (Real.sqrt d / ε)} := fun y hy => by
    show euclideanNorm (ε⁻¹ • y - 0) < Real.sqrt d / ε
    have hy' : euclideanNorm (y - 0) < Real.sqrt d * (3 : ℝ) ^ 0 := triadicCube_subset_ball hd 0 hy
    rw [sub_zero, pow_zero, mul_one] at hy'
    rw [sub_zero, euclideanNorm_smul, abs_of_pos (inv_pos.2 hε), div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left hy' (inv_pos.2 hε)
  have hD : MemLp (fun x => Dφ (unitVector k) (ε⁻¹ • x)) 2 (volume.restrict (triadicCube d 0)) :=
    (MemLp.comp_smul_preimage (inv_pos.2 hε) ((hφ k).1.1 _ hR).2).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  exact hD.eval i

/-- `E(ε)` as the sum over `k` of the corrector term and the components of the field. -/
private theorem cauchyDirichletCorrectorError_eq_l86 {Λ : ℝ} (a : CoefficientField d Λ)
    (aBar : Mat d) (ε : ℝ) (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) :
    cauchyDirichletCorrectorError a aBar ε φ Dφ =
      ∑ k, (ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) +
        ∑ i, negativeSobolevOneNorm 2 (triadicCube d 0)
          (fun x => lemma84Flux a aBar ε Dφ k x i) 0) :=
  rfl

/-- Slices of an almost-everywhere statement on `U × I` hold for almost every time. -/
private theorem ae_ae_slice_l86 {U : Set (Vec d)} {I : Set ℝ} {p : Vec d × ℝ → Prop}
    (h : ∀ᵐ z ∂(volume.restrict (U ×ˢ I)), p z) :
    ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict U), p (x, t) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  have h2 : ∀ᵐ w ∂((volume.restrict I).prod (volume.restrict U)), p w.swap :=
    (Measure.measurePreserving_swap (μ := volume.restrict I)
      (ν := volume.restrict U)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h2

/-- The `H̲⁻¹(U)` norm of `f` only depends on `f` almost everywhere on `U`. -/
theorem negativeSobolevOneNorm_congr_ae_zero {U : Set (Vec d)} {s : ℝ} {f g : Vec d → ℝ}
    (h : ∀ᵐ x ∂(volume.restrict U), f x = g x) :
    negativeSobolevOneNorm s U f 0 = negativeSobolevOneNorm s U g 0 := by
  unfold negativeSobolevOneNorm
  refine iSup_congr fun ψ => ?_
  congr 2
  unfold distributionPairing
  exact average_congr (h.mono fun x hx => by simp only [hx])

/-- **Step 1 of the proof of Lemma 8.6 at a time, in terms of `E(ε)`** (AKM 19372-19385). Let
`t ∈ I`, let the slice `ψ_k(·, t)` be `C¹` on `ℝ^d` with `|ψ_k|`, `|∂_jψ_k| ≤ M` on `U`, and let
`f = ∑_k (ψ_k ∂_iφ_{e_k}(·/ε) + εφ̃^ε_k ∂_iψ_k)` almost everywhere on `U` (the `i`-th coordinate
of `∇w^ε - ∇u` at the time `t`). Then `‖f‖_{H̲⁻¹(U)} ≤ (3 + d) M |U|⁻¹ E(ε)`: the product bound
`negativeSobolevOneNorm_lemma86GradSlice_le`, then `‖∂_iφ_{e_k}(·/ε)‖_{H̲⁻¹(□₀)} ≤
‖εφ̃^ε_k‖_{L̲²(□₀)}` and (8.19) on `U`. -/
theorem negativeSobolevOneNorm_lemma86Grad_le (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    (aBar : Mat d) {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d}
    (hφ : IsCoordinateCorrectorFamily a φ Dφ) {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)}
    (hU : IsOpen U) (hU0 : volume U ≠ 0) (hUsub : U ⊆ triadicCube d 0) {t₀ t₁ : ℝ}
    {ψ : Fin d → Vec d × ℝ → ℝ} (hψ : ∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁)) {M t : ℝ}
    (ht : t ∈ Ioo t₀ t₁) (hψs : ∀ k, ContDiff ℝ 1 (fun x => ψ k (x, t)))
    (hM : ∀ k, ∀ x ∈ U, |ψ k (x, t)| ≤ M ∧
      (∀ j, |coordinateDerivative j (fun y => ψ k (y, t)) x| ≤ M) ∧
      ∀ j, |PDE.parSpaceGrad (ψ k) (x, t) j| ≤ M)
    (i : Fin d) {f : Vec d → ℝ}
    (hf : ∀ᵐ x ∂(volume.restrict U), f x = ∑ k, (ψ k (x, t) * Dφ (unitVector k) (ε⁻¹ • x) i +
      lemma84Corrector ε φ k x * PDE.parSpaceGrad (ψ k) (x, t) i)) :
    negativeSobolevOneNorm 2 U f 0 ≤
      ENNReal.ofReal ((3 + d) * M * (volume.real U)⁻¹) *
        cauchyDirichletCorrectorError a aBar ε φ Dφ := by
  have hUm : MeasurableSet U := hU.measurableSet
  obtain ⟨hUt, hUr, hUr1, hQvol⟩ := volume_facts_l86 hU0 hUsub
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hQ0 : volume (triadicCube d 0) ≠ 0 := by rw [hQvol]; exact one_ne_zero
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hU0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, hd⟩ x₀ hx₀).1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hUmem : ∀ᵐ x ∂(volume.restrict U), x ∈ U := ae_restrict_mem hUm
  have hΦQ := fun k => memLp_lemma84Corrector hd hφ hε k
  have hΦ : ∀ k, MemLp (lemma84Corrector ε φ k) 2 (volume.restrict U) := fun k =>
    (hΦQ k).mono_measure (Measure.restrict_mono hUsub le_rfl)
  have hDQ := fun k => memLp_correctorGrad_l86 hd hφ hε k i
  have hDU : ∀ k, MemLp (fun x => Dφ (unitVector k) (ε⁻¹ • x) i) 2 (volume.restrict U) := fun k =>
    (hDQ k).mono_measure (Measure.restrict_mono hUsub le_rfl)
  have hh : ∀ k, AEStronglyMeasurable (fun x => PDE.parSpaceGrad (ψ k) (x, t) i)
      (volume.restrict U) := fun k =>
    (continuousOn_fderiv_slice_l86 hU (hψ k) (PDE.basisVec i, 0) ht).aestronglyMeasurable hUm
  have hgD : ∀ k, IntegrableOn (fun x => ψ k (x, t) * Dφ (unitVector k) (ε⁻¹ • x) i) U :=
    fun k => (memLp_bdd_mul_l86 (hDU k) (hψs k).continuous.aestronglyMeasurable
      (hUmem.mono fun x hx => (hM k x hx).1)).integrable one_le_two
  have hΦh : ∀ k, IntegrableOn (fun x => lemma84Corrector ε φ k x *
      PDE.parSpaceGrad (ψ k) (x, t) i) U := fun k =>
    ((memLp_bdd_mul_l86 (hΦ k) (hh k) (hUmem.mono fun x hx => (hM k x hx).2.2 i)).ae_eq
      (ae_of_all _ fun x => mul_comm _ _)).integrable one_le_two
  rw [negativeSobolevOneNorm_congr_ae_zero hf]
  refine (negativeSobolevOneNorm_lemma86GradSlice_le hU0 hUt hUm hUsub hM0
    (g := fun k x => ψ k (x, t)) (Φ := fun k => lemma84Corrector ε φ k)
    (D := fun k x => Dφ (unitVector k) (ε⁻¹ • x) i)
    (h := fun k x => PDE.parSpaceGrad (ψ k) (x, t) i) hψs (fun k x hx => (hM k x hx).1)
    (fun k x hx j => (hM k x hx).2.1 j) hDQ hΦ hh (fun k x hx => (hM k x hx).2.2 i) hgD hΦh).trans ?_
  -- the constants
  have hp : volume.real U ^ (-(1 / 2 : ℝ)) ≤ (volume.real U)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hUr hUr1 (by norm_num)
  have hq0 : 0 ≤ (volume U).toReal ^ ((1 : ℝ) / d) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hq1 : (volume U).toReal ^ ((1 : ℝ) / d) ≤ 1 :=
    Real.rpow_le_one ENNReal.toReal_nonneg (by rw [← measureReal_def]; exact hUr1) (by positivity)
  have hv0 : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.2 hUr.le
  have hc1 : 0 ≤ volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M) :=
    mul_nonneg (Real.rpow_nonneg hUr.le _) (by positivity)
  have hMv : 0 ≤ M * (volume.real U)⁻¹ := mul_nonneg hM0 hv0
  have key : volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M) +
      (volume U).toReal ^ ((1 : ℝ) / d) * (M * (volume.real U)⁻¹) ≤
      (3 + d) * M * (volume.real U)⁻¹ := by
    have h1 : volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M) ≤
        (volume.real U)⁻¹ * (2 * M + d * M) :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    have h2 : (volume U).toReal ^ ((1 : ℝ) / d) * (M * (volume.real U)⁻¹) ≤
        1 * (M * (volume.real U)⁻¹) := mul_le_mul_of_nonneg_right hq1 hMv
    nlinarith
  rw [cauchyDirichletCorrectorError_eq_l86, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have e1 : negativeSobolevOneNorm 2 (triadicCube d 0)
      (fun x => Dφ (unitVector k) (ε⁻¹ • x) i) 0 ≤
      ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) :=
    (negativeSobolevOneNorm_correctorGrad_le hφ hε k i hQ0 (hΦQ k)).trans_eq
      (eLpMeanNormOn_two_eq_ofReal_scalarRms hQ0 (hΦQ k))
  have e2 : PDE.eLpMeanNormOn U 2 (lemma84Corrector ε φ k) ≤
      ENNReal.ofReal ((volume.real U)⁻¹) *
        ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) := by
    have h := eLpMeanNormOn_lemma84Corrector_mul_le hd hφ hε hUm hU0 hUsub k
      (m := fun _ => 1) aestronglyMeasurable_const (B := 1) (fun x _ => by simp)
    simpa only [mul_one, one_mul] using h
  calc ENNReal.ofReal (volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M)) *
        negativeSobolevOneNorm 2 (triadicCube d 0) (fun x => Dφ (unitVector k) (ε⁻¹ • x) i) 0 +
      ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d)) *
        (ENNReal.ofReal M * PDE.eLpMeanNormOn U 2 (lemma84Corrector ε φ k))
      ≤ ENNReal.ofReal (volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M)) *
          ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) +
        ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d)) *
          (ENNReal.ofReal M * (ENNReal.ofReal ((volume.real U)⁻¹) *
            ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)))) := by
        gcongr
    _ = ENNReal.ofReal (volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M) +
          (volume U).toReal ^ ((1 : ℝ) / d) * (M * (volume.real U)⁻¹)) *
          ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) := by
        rw [ENNReal.ofReal_add hc1 (mul_nonneg hq0 hMv), ENNReal.ofReal_mul hq0,
          ENNReal.ofReal_mul hM0]
        ring
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal key) le_self_add

/-- **Step 1 of the proof of Lemma 8.6** (AKM 19372-19385), over time: with the multipliers
`ψ_k = η∂_{x_k}u` (almost everywhere), `C¹` on `U × I`, with `C¹` slices and `|ψ_k|`,
`|∂_jψ_k| ≤ M` on `U × I`,
`‖∇w^ε - ∇u‖_{L̲²(I; H̲⁻¹(U))} ≤ d (3 + d) M |U|⁻¹ E(ε)`. -/
theorem timeVectorNegativeSobolevNorm_lemma86Grad_le (hd : 0 < d) {Λ : ℝ}
    {a : CoefficientField d Λ} (aBar : Mat d) {φ : Vec d → Vec d → ℝ}
    {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ) {ε : ℝ} (hε : 0 < ε)
    {U : Set (Vec d)} (hU : IsOpen U) (hU0 : volume U ≠ 0) (hUsub : U ⊆ triadicCube d 0)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {η : Vec d × ℝ → ℝ} {ψ : Fin d → Vec d × ℝ → ℝ}
    (hψ : ∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁))
    (hψs : ∀ k, ∀ t ∈ Ioo t₀ t₁, ContDiff ℝ 1 (fun x => ψ k (x, t))) {M : ℝ}
    (hM : ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ k z| ≤ M ∧
      (∀ j, |coordinateDerivative j (fun y => ψ k (y, z.2)) z.1| ≤ M) ∧
      ∀ j, |PDE.parSpaceGrad (ψ k) z j| ≤ M)
    (u w : PDE.ParH1Function U (Ioo t₀ t₁))
    (hψu : ∀ k, ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), ψ k z = η z * u.grad z k)
    (hw : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) :
    timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => w.grad z - u.grad z) ≤
      ENNReal.ofReal (d * ((3 + d) * M * (volume.real U)⁻¹)) *
        cauchyDirichletCorrectorError a aBar ε φ Dφ := by
  have hI0 : volume (Ioo t₀ t₁) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hIt : volume (Ioo t₀ t₁) ≠ ⊤ := measure_Ioo_lt_top.ne
  rw [timeVectorNegativeSobolevNorm_eq_timeMeanL2]
  refine (timeMeanL2_mono_ae ?_).trans_eq (timeMeanL2_const hI0 hIt _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_ae_slice_l86 (ae_grad_eq_lemma84Gradient hφ hε hU hψ u w hψu hw)] with t ht hgt
  unfold vectorNegativeSobolevOneNorm
  have hone : ∀ i, negativeSobolevOneNorm 2 U (fun x => (w.grad (x, t) - u.grad (x, t)) i) 0 ≤
      ENNReal.ofReal ((3 + d) * M * (volume.real U)⁻¹) *
        cauchyDirichletCorrectorError a aBar ε φ Dφ := fun i =>
    negativeSobolevOneNorm_lemma86Grad_le hd aBar hφ hε hU hU0 hUsub hψ ht
      (fun k => hψs k t ht) (fun k x hx => hM k (x, t) ⟨hx, ht⟩) i
      (hgt.mono fun x hx => by
        simp only [hx, lemma84Gradient, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, add_sub_cancel_left])
  refine (Finset.sum_le_sum fun i _ => hone i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
  exact (mul_assoc _ _ _).symm

/-! ## Step 2: the `L²` norm of `w^ε - u` (erratum E7) -/

/-- `‖f‖_{L̲²(V)}` as the root mean square of `f`, for `f ∈ L²(V)`. -/
theorem ofReal_scalarRms_eq_spaceTimeMeanLpNorm {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0)
    {f : Vec d × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict V)) :
    ENNReal.ofReal (scalarRms volume V f) = spaceTimeMeanLpNorm V 2 f := by
  unfold spaceTimeMeanLpNorm
  have hint : ∫ z in V, ‖f z‖ ^ (2 : ℝ) = ∫ z in V, f z ^ 2 :=
    integral_congr_ae (ae_of_all _ fun z => by
      dsimp only
      rw [Real.norm_eq_abs, Real.rpow_two, sq_abs])
  rw [(hf.smul_measure (ENNReal.inv_ne_top.2 hV0)).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, integral_smul_measure, ENNReal.toReal_ofNat, hint, scalarRms,
    setAverage_eq, ENNReal.toReal_inv, ← measureReal_def, Real.sqrt_eq_rpow, one_div]

/-- ROUTE DEVIATION (erratum E7): the print (AKM 19386-19388) deduces the bound of
`‖w^ε - u‖_{L²(I×U)}` from "`‖w^ε - u‖_{L²(I×U)} ⩽ C‖∇w^ε - ∇u‖_{L²(I;H⁻¹(U))}`", which does not
hold with `C` independent of `r` (see `spaceTimeMeanLpNorm_sum_mul_le`). Replacement (plan E7):
`w^ε - u = ∑_k ψ_k Φ_k` (`parabolicTwoScaleExpansion_sub`) with `|ψ_k| ≤ M`, so
`‖w^ε - u‖_{L̲²(U × I)} ≤ ∑_k M ‖Φ_k‖_{L̲²(U)}`, and (8.19) on `U`.

**Step 2 of the proof of Lemma 8.6**: with the multipliers `ψ_k = η∂_{x_k}u` (almost everywhere),
continuous on `U × I` with `|ψ_k| ≤ M` there, `‖w^ε - u‖_{L̲²(U × I)} ≤ M |U|⁻¹ E(ε)`. -/
theorem ofReal_scalarRms_lemma86_le (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    (aBar : Mat d) {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d}
    (hφ : IsCoordinateCorrectorFamily a φ Dφ) {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)}
    (hU : IsOpen U) (hU0 : volume U ≠ 0) (hUsub : U ⊆ triadicCube d 0) {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {η : Vec d × ℝ → ℝ} {ψ : Fin d → Vec d × ℝ → ℝ}
    (hψ : ∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁)) {M : ℝ}
    (hM : ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ k z| ≤ M) (u w : PDE.ParH1Function U (Ioo t₀ t₁))
    (hψu : ∀ k, ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), ψ k z = η z * u.grad z k)
    (hw : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) :
    ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) (fun z => w.toFun z - u.toFun z)) ≤
      ENNReal.ofReal (M * (volume.real U)⁻¹) * cauchyDirichletCorrectorError a aBar ε φ Dφ := by
  have hUm : MeasurableSet U := hU.measurableSet
  obtain ⟨hUt, hUr, -, -⟩ := volume_facts_l86 hU0 hUsub
  have hVm : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hUm.prod measurableSet_Ioo
  have hI0 : volume (Ioo t₀ t₁) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hIt : volume (Ioo t₀ t₁) ≠ ⊤ := measure_Ioo_lt_top.ne
  have hV0 : volume (U ×ˢ Ioo t₀ t₁) ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact mul_ne_zero hU0 hI0
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hU0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (hM ⟨0, hd⟩ (x₀, (t₀ + t₁) / 2) ⟨hx₀, by constructor <;> linarith⟩)
  have hΦU : ∀ k, MemLp (lemma84Corrector ε φ k) 2 (volume.restrict U) := fun k =>
    (memLp_lemma84Corrector hd hφ hε k).mono_measure (Measure.restrict_mono hUsub le_rfl)
  have hΦV : ∀ k, AEStronglyMeasurable (fun z : Vec d × ℝ => lemma84Corrector ε φ k z.1)
      (volume.restrict (U ×ˢ Ioo t₀ t₁)) := fun k => by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hΦU k).aestronglyMeasurable.comp_fst
  have hae : (fun z => w.toFun z - u.toFun z) =ᵐ[volume.restrict (U ×ˢ Ioo t₀ t₁)]
      fun z => ∑ k, ψ k z * lemma84Corrector ε φ k z.1 := by
    filter_upwards [hw, ae_all_iff.2 hψu] with z hz hk
    rw [hz, parabolicTwoScaleExpansion_sub]
    exact Finset.sum_congr rfl fun k _ => by rw [hk k]
  rw [ofReal_scalarRms_eq_spaceTimeMeanLpNorm hV0 (f := fun z => w.toFun z - u.toFun z)
    (w.memL2.sub u.memL2)]
  have hcongr : spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) 2 (fun z => w.toFun z - u.toFun z) =
      spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) 2
        (fun z => ∑ k, ψ k z * lemma84Corrector ε φ k z.1) :=
    eLpNorm_congr_ae (Measure.ae_smul_measure hae _)
  rw [hcongr]
  refine (spaceTimeMeanLpNorm_sum_mul_le hVm
    (fun k => (hψ k).continuousOn.aestronglyMeasurable hVm) hΦV hM).trans ?_
  have hk : ∀ k, spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) 2
      (fun z : Vec d × ℝ => lemma84Corrector ε φ k z.1) ≤
      ENNReal.ofReal ((volume.real U)⁻¹) *
        ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) := by
    intro k
    obtain ⟨-, heq⟩ := timeMeanL2_eLpMeanNormOn_eq hU0 hUt (hΦV k)
    have h2 := timeMeanL2_const hI0 hIt (PDE.eLpMeanNormOn U 2 (lemma84Corrector ε φ k))
    have e2 : PDE.eLpMeanNormOn U 2 (lemma84Corrector ε φ k) ≤
        ENNReal.ofReal ((volume.real U)⁻¹) *
          ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) := by
      have h := eLpMeanNormOn_lemma84Corrector_mul_le hd hφ hε hUm hU0 hUsub k
        (m := fun _ => 1) aestronglyMeasurable_const (B := 1) (fun x _ => by simp)
      simpa only [mul_one, one_mul] using h
    rw [← heq]
    exact (le_of_eq h2).trans e2
  calc ∑ k, ENNReal.ofReal M * spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) 2
        (fun z : Vec d × ℝ => lemma84Corrector ε φ k z.1)
      ≤ ∑ k, ENNReal.ofReal (M * (volume.real U)⁻¹) *
          ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) :=
        Finset.sum_le_sum fun k _ => by
          rw [ENNReal.ofReal_mul hM0, mul_assoc]
          exact mul_le_mul' le_rfl (hk k)
    _ ≤ _ := by
        rw [← Finset.mul_sum, cauchyDirichletCorrectorError_eq_l86]
        exact mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => le_self_add)

/-! ## The bounds of the fluxes -/

private theorem locallyIntegrable_comp_inv_smul_l86 {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) {ε : ℝ} (hε : 0 < ε) :
    LocallyIntegrable (fun x => f (ε⁻¹ • x)) volume := by
  have h := LocallyIntegrableOn.comp_smul_preimage (inv_pos.2 hε)
    (hf.locallyIntegrableOn Set.univ)
  rw [← locallyIntegrableOn_univ]
  simpa using h

/-- The entries of `a(·/ε)` are measurable on every set. -/
private theorem aestronglyMeasurable_entry_l86 {Λ : ℝ} (a : CoefficientField d Λ) {ε : ℝ}
    (hε : 0 < ε) (U : Set (Vec d)) (i j : Fin d) :
    AEStronglyMeasurable (fun x : Vec d => a (ε⁻¹ • x) i j) (volume.restrict U) :=
  (locallyIntegrable_comp_inv_smul_l86 (a.locally_integrable i j) hε).aestronglyMeasurable.restrict

/-- `|(A v)_i| ≤ d Λ M` when `|A_{ij}| ≤ Λ` and `|v_j| ≤ M`. -/
private theorem abs_mulVec_apply_le_l86 {A : Mat d} {v : Vec d} {Λ M : ℝ}
    (hA : ∀ i j, |A i j| ≤ Λ) (hv : ∀ j, |v j| ≤ M) (i : Fin d) :
    |A.mulVec v i| ≤ d * (Λ * M) := by
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ j, A i j * v j| ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, Λ * M := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hA i j))
    _ = d * (Λ * M) := by simp

/-- **The fluxes at a time** (AKM 19406-19453, first and second terms at a time). Let `t ∈ I`, the
slice `ψ_k(·, t)` be `C¹` on `ℝ^d` with `|ψ_k|`, `|∂_jψ_k| ≤ M` on `U`, `T ∈ L²(U)`, and
`f = ∑_k (ψ_k (a^ε(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k)_i + εφ̃^ε_k (a^ε∇ψ_k)_i) + T` almost everywhere
on `U` (the `i`-th coordinate of `a^ε∇w^ε - aBar∇u` at the time `t`, by
`ae_flux_sub_eq_lemma86`). Then `‖f‖_{H̲⁻¹(U)} ≤ (3 + d + d²Λ) M |U|⁻¹ E(ε) + ‖T‖_{L̲²(U)}`: the first
term by `‖η∇u‖_{L^∞(I;W^{1,∞}(U))}` and the field term of `E(ε)`
(`negativeSobolevOneNorm_mul_le_cube`), the second in `L²(U)` by `‖∇(η∇u)‖_{L^∞}` and (8.19),
the third in `L²(U)`. -/
theorem negativeSobolevOneNorm_lemma86Flux_le (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    (aBar : Mat d) {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d}
    (hφ : IsCoordinateCorrectorFamily a φ Dφ) {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)}
    (hU : IsOpen U) (hU0 : volume U ≠ 0) (hUsub : U ⊆ triadicCube d 0) {t₀ t₁ : ℝ}
    {ψ : Fin d → Vec d × ℝ → ℝ} (hψ : ∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁)) {M t : ℝ}
    (ht : t ∈ Ioo t₀ t₁) (hψs : ∀ k, ContDiff ℝ 1 (fun x => ψ k (x, t)))
    (hM : ∀ k, ∀ x ∈ U, |ψ k (x, t)| ≤ M ∧
      (∀ j, |coordinateDerivative j (fun y => ψ k (y, t)) x| ≤ M) ∧
      ∀ j, |PDE.parSpaceGrad (ψ k) (x, t) j| ≤ M)
    (i : Fin d) {T f : Vec d → ℝ} (hT : MemLp T 2 (volume.restrict U))
    (hf : ∀ᵐ x ∂(volume.restrict U), f x =
      ∑ k, (ψ k (x, t) * lemma84Flux a aBar ε Dφ k x i +
        lemma84Corrector ε φ k x * (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)) i) +
      T x) :
    negativeSobolevOneNorm 2 U f 0 ≤
      ENNReal.ofReal ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) *
          cauchyDirichletCorrectorError a aBar ε φ Dφ +
        PDE.eLpMeanNormOn U 2 T := by
  have hUm : MeasurableSet U := hU.measurableSet
  obtain ⟨hUt, hUr, hUr1, -⟩ := volume_facts_l86 hU0 hUsub
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hU0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, hd⟩ x₀ hx₀).1
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (abs_coefficient_entry_le a 0 ⟨0, hd⟩ ⟨0, hd⟩)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hUmem : ∀ᵐ x ∂(volume.restrict U), x ∈ U := ae_restrict_mem hUm
  have hΦ : ∀ k, MemLp (lemma84Corrector ε φ k) 2 (volume.restrict U) := fun k =>
    (memLp_lemma84Corrector hd hφ hε k).mono_measure (Measure.restrict_mono hUsub le_rfl)
  have hFQ := fun k => memLp_lemma84Flux hd aBar hφ hε k i
  have hFU : ∀ k, MemLp (fun x => lemma84Flux a aBar ε Dφ k x i) 2 (volume.restrict U) :=
    fun k => (hFQ k).mono_measure (Measure.restrict_mono hUsub le_rfl)
  have hh : ∀ k, AEStronglyMeasurable
      (fun x => (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)) i) (volume.restrict U) := by
    intro k
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.aestronglyMeasurable_fun_sum (f := fun j x => a (ε⁻¹ • x) i j *
      PDE.parSpaceGrad (ψ k) (x, t) j) Finset.univ fun j _ =>
        (aestronglyMeasurable_entry_l86 a hε U i j).mul
          ((continuousOn_fderiv_slice_l86 hU (hψ k) (PDE.basisVec j, 0) ht).aestronglyMeasurable
            hUm)
  have hB : ∀ k, ∀ x ∈ U,
      |(a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)) i| ≤ d * (Λ * M) :=
    fun k x hx => abs_mulVec_apply_le_l86 (fun i j => abs_coefficient_entry_le a _ i j)
      (fun j => (hM k x hx).2.2 j) i
  have hgD : ∀ k, IntegrableOn (fun x => ψ k (x, t) * lemma84Flux a aBar ε Dφ k x i) U :=
    fun k => (memLp_bdd_mul_l86 (hFU k) (hψs k).continuous.aestronglyMeasurable
      (hUmem.mono fun x hx => (hM k x hx).1)).integrable one_le_two
  have hΦh : ∀ k, IntegrableOn (fun x => lemma84Corrector ε φ k x *
      (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)) i) U := fun k =>
    ((memLp_bdd_mul_l86 (hΦ k) (hh k) (hUmem.mono fun x hx => hB k x hx)).ae_eq
      (ae_of_all _ fun x => mul_comm _ _)).integrable one_le_two
  have hS : IntegrableOn (fun x => ∑ k, (ψ k (x, t) * lemma84Flux a aBar ε Dφ k x i +
      lemma84Corrector ε φ k x * (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)) i)) U :=
    integrable_finsetSum _ fun k _ => (hgD k).add (hΦh k)
  have h0v : ∀ j : Fin d, IntegrableOn (fun x => (0 : Vec d → Vec d) x j) U := fun _ =>
    integrableOn_zero
  rw [negativeSobolevOneNorm_congr_ae_zero hf]
  have hsplit : negativeSobolevOneNorm 2 U (fun x =>
      ∑ k, (ψ k (x, t) * lemma84Flux a aBar ε Dφ k x i +
        lemma84Corrector ε φ k x * (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)) i) +
      T x) 0 ≤
      negativeSobolevOneNorm 2 U (fun x =>
        ∑ k, (ψ k (x, t) * lemma84Flux a aBar ε Dφ k x i +
          lemma84Corrector ε φ k x * (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)) i)) 0 +
        negativeSobolevOneNorm 2 U T 0 := by
    have h := negativeSobolevOneNorm_add_add_le (s := 2) hS (hT.integrable one_le_two) h0v h0v
    have e : (fun x => (0 : Vec d → Vec d) x + (0 : Vec d → Vec d) x) = 0 := by
      funext x
      simp
    rw [e] at h
    exact h
  refine hsplit.trans (add_le_add ?_ ?_)
  · refine (negativeSobolevOneNorm_lemma86GradSlice_le hU0 hUt hUm hUsub
      (mul_nonneg hd0 (mul_nonneg hΛ0 hM0))
      (g := fun k x => ψ k (x, t)) (Φ := fun k => lemma84Corrector ε φ k)
      (D := fun k x => lemma84Flux a aBar ε Dφ k x i)
      (h := fun k x => (a (ε⁻¹ • x)).mulVec (PDE.parSpaceGrad (ψ k) (x, t)) i) hψs
      (fun k x hx => (hM k x hx).1) (fun k x hx j => (hM k x hx).2.1 j) hFQ hΦ hh hB hgD
      hΦh).trans ?_
    -- the constants
    have hp : volume.real U ^ (-(1 / 2 : ℝ)) ≤ (volume.real U)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hUr hUr1 (by norm_num)
    have hq0 : 0 ≤ (volume U).toReal ^ ((1 : ℝ) / d) := Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hq1 : (volume U).toReal ^ ((1 : ℝ) / d) ≤ 1 :=
      Real.rpow_le_one ENNReal.toReal_nonneg (by rw [← measureReal_def]; exact hUr1)
        (by positivity)
    have hv0 : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.2 hUr.le
    have hMv : 0 ≤ M * (volume.real U)⁻¹ := mul_nonneg hM0 hv0
    have hdΛM : 0 ≤ (d : ℝ) * (Λ * M) := mul_nonneg hd0 (mul_nonneg hΛ0 hM0)
    have hX : 0 ≤ (d : ℝ) * (d - 1) * Λ * (M * (volume.real U)⁻¹) :=
      mul_nonneg (mul_nonneg (mul_nonneg hd0 (sub_nonneg.2 hd1)) hΛ0) hMv
    have hY : 0 ≤ (d : ℝ) * Λ * (M * (volume.real U)⁻¹) := mul_nonneg (mul_nonneg hd0 hΛ0) hMv
    have hA1 : volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M) ≤
        (3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹ := by
      have h1 : volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M) ≤
          (volume.real U)⁻¹ * (2 * M + d * M) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
      nlinarith
    have hA2 : (volume U).toReal ^ ((1 : ℝ) / d) * (d * (Λ * M) * (volume.real U)⁻¹) ≤
        (3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹ := by
      have h2 : (volume U).toReal ^ ((1 : ℝ) / d) * (d * (Λ * M) * (volume.real U)⁻¹) ≤
          d * (Λ * M) * (volume.real U)⁻¹ :=
        mul_le_of_le_one_left (mul_nonneg hdΛM hv0) hq1
      nlinarith
    rw [cauchyDirichletCorrectorError_eq_l86, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have e1 : negativeSobolevOneNorm 2 (triadicCube d 0)
        (fun x => lemma84Flux a aBar ε Dφ k x i) 0 ≤
        ∑ i', negativeSobolevOneNorm 2 (triadicCube d 0)
          (fun x => lemma84Flux a aBar ε Dφ k x i') 0 :=
      Finset.single_le_sum (f := fun i' => negativeSobolevOneNorm 2 (triadicCube d 0)
        (fun x => lemma84Flux a aBar ε Dφ k x i') 0) (fun _ _ => zero_le) (Finset.mem_univ i)
    have e2 : PDE.eLpMeanNormOn U 2 (lemma84Corrector ε φ k) ≤
        ENNReal.ofReal ((volume.real U)⁻¹) *
          ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) := by
      have h := eLpMeanNormOn_lemma84Corrector_mul_le hd hφ hε hUm hU0 hUsub k
        (m := fun _ => 1) aestronglyMeasurable_const (B := 1) (fun x _ => by simp)
      simpa only [mul_one, one_mul] using h
    have e3 : ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d)) *
        (ENNReal.ofReal (d * (Λ * M)) * PDE.eLpMeanNormOn U 2 (lemma84Corrector ε φ k)) ≤
        ENNReal.ofReal ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) *
          ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) := by
      calc ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d)) *
            (ENNReal.ofReal (d * (Λ * M)) * PDE.eLpMeanNormOn U 2 (lemma84Corrector ε φ k))
          ≤ ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d)) *
            (ENNReal.ofReal (d * (Λ * M)) * (ENNReal.ofReal ((volume.real U)⁻¹) *
              ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)))) := by
            gcongr
        _ = ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d) *
              (d * (Λ * M) * (volume.real U)⁻¹)) *
            ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) := by
            rw [ENNReal.ofReal_mul hq0, ENNReal.ofReal_mul hdΛM]
            ring
        _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hA2) le_rfl
    calc ENNReal.ofReal (volume.real U ^ (-(1 / 2 : ℝ)) * (2 * M + d * M)) *
          negativeSobolevOneNorm 2 (triadicCube d 0) (fun x => lemma84Flux a aBar ε Dφ k x i) 0 +
        ENNReal.ofReal ((volume U).toReal ^ ((1 : ℝ) / d)) *
          (ENNReal.ofReal (d * (Λ * M)) * PDE.eLpMeanNormOn U 2 (lemma84Corrector ε φ k))
        ≤ ENNReal.ofReal ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) *
            ∑ i', negativeSobolevOneNorm 2 (triadicCube d 0)
              (fun x => lemma84Flux a aBar ε Dφ k x i') 0 +
          ENNReal.ofReal ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) *
            ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) :=
          add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hA1) e1) e3
      _ = _ := by ring
  · refine (negativeSobolevOneNorm_two_le hU0 hUt hT).trans ?_
    have h1 : (volume U).toReal ^ ((1 : ℝ) / d) ≤ 1 :=
      Real.rpow_le_one ENNReal.toReal_nonneg (by rw [← measureReal_def]; exact hUr1)
        (by positivity)
    exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left ENNReal.toReal_nonneg h1)).trans
      ENNReal.ofReal_toReal_le

/-- **The fluxes over time** (AKM 19406-19453). With the multipliers `ψ_k = η∂_{x_k}u` (almost
everywhere), `C¹` on `U × I`, with `C¹` slices and `|ψ_k|`, `|∂_jψ_k|`, `|∂ₜψ_k| ≤ M` on `U × I`,
a continuous cutoff with `|1 - η| ≤ 1` and a measurable time norm `P(t)` of the third term,
`‖a^ε∇w^ε - aBar∇u‖_{L̲²(I; H̲⁻¹(U))} ≤ d (3 + d + d²Λ) M |U|⁻¹ E(ε) +
d (⨍_I ‖(1 - η)(a^ε - aBar)∇u(·, t)‖²_{L̲²(U)} dt)^{1/2}`. -/
theorem timeVectorNegativeSobolevNorm_lemma86Flux_le (hd : 0 < d) {Λ : ℝ}
    {a : CoefficientField d Λ} {aBar : Mat d} {φ : Vec d → Vec d → ℝ}
    {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ) {ε : ℝ} (hε : 0 < ε)
    {U : Set (Vec d)} (hU : IsOpen U) (hU0 : volume U ≠ 0) (hUsub : U ⊆ triadicCube d 0)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {η : Vec d × ℝ → ℝ} (hηc : Continuous η)
    (hη1 : ∀ z, |1 - η z| ≤ 1) {ψ : Fin d → Vec d × ℝ → ℝ}
    (hψ : ∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁))
    (hψs : ∀ k, ∀ t ∈ Ioo t₀ t₁, ContDiff ℝ 1 (fun x => ψ k (x, t))) {M : ℝ}
    (hM : ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ k z| ≤ M ∧
      (∀ j, |coordinateDerivative j (fun y => ψ k (y, z.2)) z.1| ≤ M) ∧
      ∀ j, |PDE.parSpaceGrad (ψ k) z j| ≤ M)
    (hMt : ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |PDE.parTimeDeriv (ψ k) z| ≤ M)
    (u w : PDE.ParH1Function U (Ioo t₀ t₁))
    (hψu : ∀ k, ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), ψ k z = η z * u.grad z k)
    (hw : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z)
    (hPm : AEMeasurable (fun t => PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (-((1 - η (x, t)) •
      ((a (ε⁻¹ • x)).mulVec (u.grad (x, t)) - aBar.mulVec (u.grad (x, t)))))))
      (volume.restrict (Ioo t₀ t₁))) :
    timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U
        (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z) - aBar.mulVec (u.grad z)) ≤
      ENNReal.ofReal (d * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹)) *
          cauchyDirichletCorrectorError a aBar ε φ Dφ +
        (d : ℝ≥0∞) * timeMeanL2 (Ioo t₀ t₁) (fun t => PDE.eLpMeanNormOn U 2 (fun x =>
          euclideanNorm (-((1 - η (x, t)) •
            ((a (ε⁻¹ • x)).mulVec (u.grad (x, t)) - aBar.mulVec (u.grad (x, t))))))) := by
  have hUm : MeasurableSet U := hU.measurableSet
  have hI0 : volume (Ioo t₀ t₁) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hIt : volume (Ioo t₀ t₁) ≠ ⊤ := measure_Ioo_lt_top.ne
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)),
      vectorNegativeSobolevOneNorm 2 U
          (fun x => (a (ε⁻¹ • x)).mulVec (w.grad (x, t)) - aBar.mulVec (u.grad (x, t))) ≤
        ENNReal.ofReal (d * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹)) *
            cauchyDirichletCorrectorError a aBar ε φ Dφ +
          ∑ _i : Fin d, PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (-((1 - η (x, t)) •
            ((a (ε⁻¹ • x)).mulVec (u.grad (x, t)) - aBar.mulVec (u.grad (x, t)))))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_ae_slice_l86 (ae_flux_sub_eq_lemma86 aBar hφ hε hU hψ u w hψu hw),
      ae_all_iff.2 fun i => ae_slice_memLp_restrict hUm (u.gradMemL2 i)] with t ht hgt hDu
    obtain ⟨-, -, -, h₄⟩ := memLp_lemma84Slices hd (aBar := aBar) hφ hε hU hUsub hηc hη1 hψ
      (fun k z hz => ⟨hMt k z hz, (hM k z hz).2.2⟩) ht hDu
    unfold vectorNegativeSobolevOneNorm
    have hone : ∀ i, negativeSobolevOneNorm 2 U (fun x =>
        ((a (ε⁻¹ • x)).mulVec (w.grad (x, t)) - aBar.mulVec (u.grad (x, t))) i) 0 ≤
        ENNReal.ofReal ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) *
            cauchyDirichletCorrectorError a aBar ε φ Dφ +
          PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (-((1 - η (x, t)) •
            ((a (ε⁻¹ • x)).mulVec (u.grad (x, t)) - aBar.mulVec (u.grad (x, t)))))) := by
      intro i
      have hT : MemLp (fun x => ((1 - η (x, t)) •
          ((a (ε⁻¹ • x)).mulVec (u.grad (x, t)) - aBar.mulVec (u.grad (x, t)))) i) 2
          (volume.restrict U) :=
        (h₄ i).neg.ae_eq (ae_of_all _ fun x => by simp)
      refine (negativeSobolevOneNorm_lemma86Flux_le hd aBar hφ hε hU hU0 hUsub hψ ht
        (fun k => hψs k t ht) (fun k x hx => hM k (x, t) ⟨hx, ht⟩) i hT
        (hgt.mono fun x hx => (congrFun hx i).trans (by
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib]))).trans (add_le_add le_rfl ?_)
      rw [PDE.eLpMeanNormOn, PDE.eLpMeanNormOn]
      refine eLpNorm_mono_real (hT.aestronglyMeasurable.smul_measure _) fun x => ?_
      have h := abs_apply_le_euclideanNorm'' (-((1 - η (x, t)) •
        ((a (ε⁻¹ • x)).mulVec (u.grad (x, t)) - aBar.mulVec (u.grad (x, t))))) i
      rwa [Pi.neg_apply, abs_neg, ← Real.norm_eq_abs] at h
    refine (Finset.sum_le_sum fun i _ => hone i).trans_eq ?_
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
    exact (mul_assoc _ _ _).symm
  rw [timeVectorNegativeSobolevNorm_eq_timeMeanL2]
  refine (timeMeanL2_mono_ae hae).trans ((timeMeanL2_add_le aemeasurable_const
    (Finset.aemeasurable_fun_sum Finset.univ fun _ _ => hPm)).trans ?_)
  rw [timeMeanL2_const hI0 hIt]
  refine add_le_add le_rfl ((timeMeanL2_sum_le Finset.univ fun _ _ => hPm).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Lemma 8.6 from the global Meyers estimate -/

private theorem final_algebra_l86 {Ca Cb CE CH ρ ρe N : ℝ} (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb)
    (hCE : 0 ≤ CE) (hCH : 0 ≤ CH) (hρ : 0 ≤ ρ) {E P F : ℝ≥0∞}
    (hNF : ENNReal.ofReal N ≤ ENNReal.ofReal CE * F) (hP : P ≤ ENNReal.ofReal CH * F) :
    ENNReal.ofReal (Ca * ρ * N) * E + ENNReal.ofReal Cb * ENNReal.ofReal ρe * P ≤
      ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) * (ENNReal.ofReal ρe + ENNReal.ofReal ρ * E) *
        F := by
  have hb := mul_nonneg (by linarith : (0 : ℝ) ≤ Cb + 1) hCH
  have hae := mul_nonneg hCa hCE
  have h1 : ENNReal.ofReal Ca * ENNReal.ofReal CE ≤ ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) := by
    rw [← ENNReal.ofReal_mul hCa]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : ENNReal.ofReal Cb * ENNReal.ofReal CH ≤ ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) := by
    rw [← ENNReal.ofReal_mul hCb]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  rw [ENNReal.ofReal_mul (mul_nonneg hCa hρ), ENNReal.ofReal_mul hCa]
  calc ENNReal.ofReal Ca * ENNReal.ofReal ρ * ENNReal.ofReal N * E +
        ENNReal.ofReal Cb * ENNReal.ofReal ρe * P
      ≤ ENNReal.ofReal Ca * ENNReal.ofReal ρ * (ENNReal.ofReal CE * F) * E +
          ENNReal.ofReal Cb * ENNReal.ofReal ρe * (ENNReal.ofReal CH * F) := by
        gcongr
    _ = (ENNReal.ofReal Ca * ENNReal.ofReal CE) * (ENNReal.ofReal ρ * E * F) +
          (ENNReal.ofReal Cb * ENNReal.ofReal CH) * (ENNReal.ofReal ρe * F) := by ring
    _ ≤ ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) * (ENNReal.ofReal ρ * E * F) +
          ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) * (ENNReal.ofReal ρe * F) := by
        gcongr
    _ = ENNReal.ofReal (Ca * CE + (Cb + 1) * CH) * (ENNReal.ofReal ρe + ENNReal.ofReal ρ * E) *
          F := by ring

/-- **Lemma 8.6** (AKM 19363-19456), from the global Meyers estimate (8.17), as Lemma 8.4
(`lemma_8_4_of_inputs`): `δ₀` is the exponent of (8.17); the multipliers `ψ_k = η∂_{x_k}u` with
the bounds (8.16) (`exists_lemma84_multipliers_slices`), all at most
`M = C r^{-2-(2+d)/2} ‖∇u‖_{L̲²(I × U)}` for `r < 1`; step 1
(`timeVectorNegativeSobolevNorm_lemma86Grad_le`); step 2 by erratum E7
(`ofReal_scalarRms_lemma86_le`); the three terms of the fluxes
(`timeVectorNegativeSobolevNorm_lemma86Flux_le`), the third by Hölder's inequality with
`|{η ≠ 1}| ≤ C r` and (8.17) (`timeMeanL2_lemma84Term4_le`); the factor `‖∇u‖_{L̲²(I × U)}` by the
energy estimate and `‖f‖_{W̲^{1,2+δ}_par}`, as in the proof of Lemma 8.4. -/
theorem lemma_8_6_of_inputs (h3 : meyers_8_17_statement) : lemma_8_6_statement := by
  intro d Λ hd U hUL hUsub
  obtain ⟨δ₀, hδ₀, hM3⟩ := h3 d Λ hd U hUL hUsub
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁ K hK => ?_⟩
  obtain ⟨CH, hCH, hH⟩ := hM3 δ hδ hδδ₀ t₀ t₁ ht₀ ht₀₁ ht₁
  have hd0 : 0 < d := by omega
  have : NeZero d := ⟨by omega⟩
  have hU : IsOpen U := hUL.1
  have hUm : MeasurableSet U := hU.measurableSet
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUsub
  have hU0 : volume U ≠ 0 := hU.measure_ne_zero volume hUL.2.1.nonempty
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hUr : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hVeq : volume (U ×ˢ Ioo t₀ t₁) = volume U * ENNReal.ofReal (t₁ - t₀) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  have hV0 : volume (U ×ˢ Ioo t₀ t₁) ≠ 0 := by
    rw [hVeq]
    exact mul_ne_zero hU0 (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hVt : volume (U ×ˢ Ioo t₀ t₁) ≠ ⊤ := by
    rw [hVeq]
    exact ENNReal.mul_ne_top hUt ENNReal.ofReal_ne_top
  have hVr : 0 < volume.real (U ×ˢ Ioo t₀ t₁) := ENNReal.toReal_pos hV0 hVt
  by_cases hΛ : 1 ≤ Λ
  swap
  · refine ⟨1, one_pos, fun a aBar _ haBar => ?_⟩
    exfalso
    have h := haBar (unitVector ⟨0, hd0⟩)
    have h1 : euclideanSq (unitVector (⟨0, hd0⟩ : Fin d)) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    rw [h1] at h
    linarith [h.1.trans h.2]
  obtain ⟨CM, hCM, hmult⟩ := exists_lemma84_multipliers_slices d hΛ U hU hUb t₀ t₁ K hK.le
  obtain ⟨CS, hCS, hS⟩ := exists_volume_cauchyDirichletCutoff_ne_one_le hUL hUb ht₀₁.le
  have hd0' : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hv0 : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.2 hUr.le
  have hc3 : (0 : ℝ) ≤ 3 + d + d * (d * Λ) := by
    have := mul_nonneg hd0' (mul_nonneg hd0' hΛ0)
    linarith
  obtain ⟨Ka, hKa⟩ : ∃ Ka : ℝ,
      Ka = (1 + d * (3 + d) + d * (3 + d + d * (d * Λ))) * (volume.real U)⁻¹ * CM := ⟨_, rfl⟩
  have hKa0 : 0 ≤ Ka := by
    rw [hKa]
    have : (0 : ℝ) ≤ 1 + d * (3 + d) + d * (3 + d + d * (d * Λ)) := by
      have := mul_nonneg hd0' hc3
      have := mul_nonneg hd0' (by linarith : (0 : ℝ) ≤ 3 + d)
      linarith
    exact mul_nonneg (mul_nonneg this hv0) hCM.le
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = d * (2 * d * (d * Λ) *
      (CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ))) := ⟨_, rfl⟩
  have hc4 : 0 ≤ 2 * d * (d * Λ) * (CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hd0') (mul_nonneg hd0' hΛ0))
      (Real.rpow_nonneg (div_nonneg hCS.le hVr.le) _)
  have hKb0 : 0 ≤ Kb := by rw [hKb]; exact mul_nonneg hd0' hc4
  have hCE : (0 : ℝ) ≤ 2 * |Λ| + 2 := by positivity
  refine ⟨Ka * (2 * |Λ| + 2) + (Kb + 1) * CH,
    by nlinarith [mul_nonneg hKa0 hCE, mul_pos (by linarith : (0 : ℝ) < Kb + 1) hCH], ?_⟩
  intro a aBar hsym haBar φ Dφ hφ ε hε hε2 r hεr hr1 η hη f G hfG u hDir hu w hw
  have hr : 0 < r := hε.trans_le hεr
  obtain ⟨ψ, hψ, hψu, -, hψs, hψb⟩ := hmult aBar hsym haBar r hr η hη u hu
  have hη1 : ∀ z, |1 - η z| ≤ 1 := fun z =>
    abs_le.mpr ⟨by linarith [(hη.2.1 z).2], by linarith [(hη.2.1 z).1]⟩
  have hN0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad := Real.sqrt_nonneg _
  have hρ : 0 ≤ r ^ (-(2 + (2 + (d : ℝ)) / 2)) := Real.rpow_nonneg hr.le _
  have hp0 : r ^ (-((2 + (d : ℝ)) / 2)) ≤ r ^ (-(2 + (2 + (d : ℝ)) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
  have hp1 : r ^ (-(1 + (2 + (d : ℝ)) / 2)) ≤ r ^ (-(2 + (2 + (d : ℝ)) / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = CM * r ^ (-(2 + (2 + (d : ℝ)) / 2)) *
      vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact mul_nonneg (mul_nonneg hCM.le hρ) hN0
  have hle : ∀ {s : ℝ}, r ^ s ≤ r ^ (-(2 + (2 + (d : ℝ)) / 2)) →
      CM * r ^ s * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad ≤ M := fun h => by
    rw [hM]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hCM.le) hN0
  have hMb : ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |ψ k z| ≤ M ∧
      (∀ j, |coordinateDerivative j (fun y => ψ k (y, z.2)) z.1| ≤ M) ∧
      ∀ j, |PDE.parSpaceGrad (ψ k) z j| ≤ M := by
    intro k z hz
    obtain ⟨h0, h1, -, h3, -, -⟩ := hψb k z hz
    exact ⟨h1.trans (hle hp0), fun j => (h0 j).trans (hle hp1), fun j => (h3 j).trans (hle hp1)⟩
  have hMt : ∀ k, ∀ z ∈ U ×ˢ Ioo t₀ t₁, |PDE.parTimeDeriv (ψ k) z| ≤ M := fun k z hz =>
    (hψb k z hz).2.2.1.trans (hle le_rfl)
  -- `|aBar_{ij}| ≤ Λ`, from the constant coefficient field `aBar`
  have haBar' : ∀ i j, |aBar i j| ≤ Λ := fun i j =>
    abs_coefficient_entry_le (⟨fun _ => aBar, fun _ _ => locallyIntegrable_const _,
      fun _ => hsym, fun _ => haBar⟩ : CoefficientField d Λ) 0 i j
  -- step 2 (erratum E7), step 1, and the fluxes
  have hL2 := ofReal_scalarRms_lemma86_le hd0 aBar hφ hε hU hU0 hUsub ht₀₁ hψ
    (fun k z hz => (hMb k z hz).1) u w hψu hw
  have hGr := timeVectorNegativeSobolevNorm_lemma86Grad_le hd0 aBar hφ hε hU hU0 hUsub ht₀₁ hψ
    hψs hMb u w hψu hw
  obtain ⟨hLm, hL⟩ := timeMeanL2_lemma84Term4_le hd0 haBar' hε hUm hUb hU0 ht₀₁
    hη.1.continuous hη1 hCS hr (hS r K η hr hr1.le hη) hδ (Du := u.grad) u.gradMemL2
  have hFl := timeVectorNegativeSobolevNorm_lemma86Flux_le hd0 hφ hε hU hU0 hUsub ht₀₁
    hη.1.continuous hη1 hψ hψs hMb hMt u w hψu hw hLm
  -- the factor `‖∇u‖_{L̲²}` by the energy estimate, and (8.17) for the third flux term
  have hP := hH aBar hsym haBar f G hfG u hDir hu
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have : IsFiniteMeasure (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    isFiniteMeasure_restrict.2 hVt
  have hG2 : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)) :=
    fun i => (hfG.2.2.1 i).mono_exponent hq2
  have hE := vectorRms_grad_le_of_parabolicDirichlet hU ht₀₁ hsym haBar f u hG2 hfG.2.2.2 hDir hu
  have hJ := ofReal_vectorRms_add_le_parabolicSobolevNorm (f := f.toFun) hV0 hVt f.gradMemL2 hG2
    hq2
  have hNF : ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad) ≤
      ENNReal.ofReal (2 * |Λ| + 2) *
        parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G := by
    have hf0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) f.grad := Real.sqrt_nonneg _
    have hG0 : 0 ≤ vectorRms volume (U ×ˢ Ioo t₀ t₁) G := Real.sqrt_nonneg _
    have h2 : (2 : ℝ) * vectorRms volume (U ×ˢ Ioo t₀ t₁) G ≤
        (2 * |Λ| + 2) * vectorRms volume (U ×ˢ Ioo t₀ t₁) G :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg Λ]) hG0
    calc ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad)
        ≤ ENNReal.ofReal ((2 * |Λ| + 2) * vectorRms volume (U ×ˢ Ioo t₀ t₁) f.grad +
            (2 * |Λ| + 2) * vectorRms volume (U ×ˢ Ioo t₀ t₁) G) :=
          ENNReal.ofReal_le_ofReal (hE.trans (add_le_add le_rfl h2))
      _ = ENNReal.ofReal (2 * |Λ| + 2) *
            (ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) f.grad) +
              ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) G)) := by
          rw [← mul_add, ENNReal.ofReal_mul hCE, ENNReal.ofReal_add hf0 hG0]
      _ ≤ _ := mul_le_mul' le_rfl hJ
  -- the assembly
  have h1n : 0 ≤ M * (volume.real U)⁻¹ := mul_nonneg hM0 hv0
  have h2n : 0 ≤ (d : ℝ) * ((3 + d) * M * (volume.real U)⁻¹) :=
    mul_nonneg hd0' (mul_nonneg (mul_nonneg (by positivity) hM0) hv0)
  have h3n : 0 ≤ (d : ℝ) * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) :=
    mul_nonneg hd0' (mul_nonneg (mul_nonneg hc3 hM0) hv0)
  have hsum : M * (volume.real U)⁻¹ + d * ((3 + d) * M * (volume.real U)⁻¹) +
      d * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹) =
      Ka * r ^ (-(2 + (2 + (d : ℝ)) / 2)) * vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad := by
    rw [hM, hKa]
    ring
  have hKbE : ENNReal.ofReal Kb = (d : ℝ≥0∞) *
      ENNReal.ofReal (2 * d * (d * Λ) * (CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ))) := by
    rw [hKb, ENNReal.ofReal_mul hd0', ENNReal.ofReal_natCast]
  calc ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) (fun z => w.toFun z - u.toFun z)) +
        timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => w.grad z - u.grad z) +
        timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U
          (fun z => (a (ε⁻¹ • z.1)).mulVec (w.grad z) - aBar.mulVec (u.grad z))
      ≤ ENNReal.ofReal (M * (volume.real U)⁻¹) * cauchyDirichletCorrectorError a aBar ε φ Dφ +
          ENNReal.ofReal (d * ((3 + d) * M * (volume.real U)⁻¹)) *
            cauchyDirichletCorrectorError a aBar ε φ Dφ +
          (ENNReal.ofReal (d * ((3 + d + d * (d * Λ)) * M * (volume.real U)⁻¹)) *
              cauchyDirichletCorrectorError a aBar ε φ Dφ +
            (d : ℝ≥0∞) * (ENNReal.ofReal (2 * d * (d * Λ) *
                (CS / volume.real (U ×ˢ Ioo t₀ t₁)) ^ (δ / (4 + 2 * δ))) *
              ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) *
              spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ))
                (fun z => euclideanNorm (u.grad z)))) :=
        add_le_add (add_le_add hL2 hGr) (hFl.trans (add_le_add le_rfl (mul_le_mul' le_rfl hL)))
    _ = ENNReal.ofReal (Ka * r ^ (-(2 + (2 + (d : ℝ)) / 2)) *
            vectorRms volume (U ×ˢ Ioo t₀ t₁) u.grad) *
          cauchyDirichletCorrectorError a aBar ε φ Dφ +
        ENNReal.ofReal Kb * ENNReal.ofReal (r ^ (δ / (4 + 2 * δ))) *
          spaceTimeMeanLpNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ))
            (fun z => euclideanNorm (u.grad z)) := by
        rw [← hsum, ENNReal.ofReal_add (add_nonneg h1n h2n) h3n, ENNReal.ofReal_add h1n h2n, hKbE]
        ring
    _ ≤ _ := final_algebra_l86 hKa0 hKb0 hCE hCH.le hρ hNF hP

end QSH
