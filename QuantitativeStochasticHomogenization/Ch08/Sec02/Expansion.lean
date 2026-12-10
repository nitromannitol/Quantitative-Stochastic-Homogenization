import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma84
import QuantitativeStochasticHomogenization.Ch08.Sec02.DirichletZero
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Product
import QuantitativeStochasticHomogenization.AppB.SobolevSpaces

/-!
# Section 8.2: the two-scale expansion is in `H¹_par`

Armstrong–Kuusi–Mourrat, Section 8.2, the modified two-scale expansion (8.14) (AKM 19091-19095)
`w^ε = u + ε η ∑_k ∂_{x_k}u φ̃^ε_{e_k}`, with the cutoff `η` of (8.15) and `u` a solution of
`∂ₜu - ∇·aBar∇u = 0` in `I × U`. Lemmas 8.4-8.6 are stated for an `H¹_par(I × U)` function `w`
equal almost everywhere to the expansion; the print uses `w^ε` as such a function. This file
proves that there is one (`expansion_exists`).

With the multipliers `ψ_k = η ∂_k u` of the proof of Lemma 8.4 (`exists_lemma84_multipliers_slices`:
`C¹` in `U × I`, bounded with their spatial gradients there by the interior regularity (8.16),
with `C¹` spatial slices on `ℝ^d`) and `Φ_k = ε φ̃^ε_{e_k}` (`lemma84Corrector`, in `H¹_loc(ℝ^d)`),
`w = u + ∑_k ψ_k Φ_k` has spatial gradient `∇u + ∑_k (ψ_k ∇φ_{e_k}(·/ε) + Φ_k ∇ψ_k)` at almost
every time (product rule `HasWeakGradient.mul_contDiff_one`), and the weak continuity in time of
`∫_U w(x, t) ψ(x) dx` follows from that of `u` and dominated convergence for the bounded
continuous `ψ_k`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The expansion (8.14) is in `H¹_par(I × U)`**: for `U` open in `□₀`, a cutoff `η` of (8.15),
a corrector family `φ`, `ε > 0` and a solution `u` of `∂ₜu - ∇·aBar∇u = 0` in `I × U`, there is
`w ∈ H¹_par(I × U)` equal to `u + ε η ∑_k ∂_{x_k}u φ̃^ε_{e_k}` almost everywhere in `U × I`. -/
def expansion_exists_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ →
  ∀ U : Set (Vec d), IsOpen U → U ⊆ triadicCube d 0 →
  ∀ t₀ t₁ r K : ℝ, 0 < r → 0 ≤ K →
  ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    HomogenizedMatrixBounds aBar Λ →
    ∀ (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ →
    ∀ ε : ℝ, 0 < ε → ∀ η : Vec d × ℝ → ℝ, IsCauchyDirichletCutoff U t₀ t₁ r K η →
    ∀ u : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)) →
    ∃ w : PDE.ParH1Function U (Ioo t₀ t₁),
      ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
        w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z

/-! ## Slices and products -/

private theorem volume_restrict_prod_ex (U : Set (Vec d)) (I : Set ℝ) :
    volume.restrict (U ×ˢ I) = (volume.restrict U).prod (volume.restrict I) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- The slices of a function of `L²(U × I)` are in `L²(U)` at almost every time. -/
theorem ae_memLp_slice {U : Set (Vec d)} {I : Set ℝ} {G : Vec d × ℝ → ℝ}
    (hG : MemLp G 2 (volume.restrict (U ×ˢ I))) :
    ∀ᵐ t ∂(volume.restrict I), MemLp (fun x => G (x, t)) 2 (volume.restrict U) := by
  obtain ⟨G', hG'm, hGG'⟩ := hG.aestronglyMeasurable
  have hG' : MemLp G' 2 (volume.restrict (U ×ˢ I)) := hG.ae_eq hGG'
  have hsq : Integrable (fun z => G' z ^ 2) ((volume.restrict U).prod (volume.restrict I)) := by
    rw [← volume_restrict_prod_ex]
    exact (memLp_two_iff_integrable_sq hG'.aestronglyMeasurable).1 hG'
  have hslice : ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict U),
      G (x, t) = G' (x, t) := by
    rw [volume_restrict_prod_ex] at hGG'
    have h2 : ∀ᵐ w ∂((volume.restrict I).prod (volume.restrict U)), G w.swap = G' w.swap :=
      (Measure.measurePreserving_swap (μ := volume.restrict I)
        (ν := volume.restrict U)).quasiMeasurePreserving.ae hGG'
    exact Measure.ae_ae_of_ae_prod h2
  filter_upwards [hsq.prod_left_ae, hslice] with t ht ht2
  have hsm : AEStronglyMeasurable (fun x => G' (x, t)) (volume.restrict U) :=
    (hG'm.comp_measurable measurable_prodMk_right).aestronglyMeasurable
  exact ((memLp_two_iff_integrable_sq hsm).2 ht).ae_eq (ht2.mono fun x hx => hx.symm)

/-- A function of `x` in `L²(U)` is in `L²(U × I)` for `I` of finite measure. -/
theorem memLp_comp_fst_of_memLp {U : Set (Vec d)} {I : Set ℝ} (hIt : volume I ≠ ⊤)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) :
    MemLp (fun z : Vec d × ℝ => f z.1) 2 (volume.restrict (U ×ˢ I)) := by
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.2 hIt
  rw [volume_restrict_prod_ex]
  have hm : AEStronglyMeasurable (fun z : Vec d × ℝ => f z.1)
      ((volume.restrict U).prod (volume.restrict I)) := hf.aestronglyMeasurable.comp_fst
  refine (memLp_two_iff_integrable_sq hm).2 ?_
  have h := Integrable.mul_prod ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf)
    (integrable_const (1 : ℝ) (μ := volume.restrict I))
  simpa using h

private theorem locallyIntegrableOn_of_memLp_ex {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict U)) : LocallyIntegrableOn f U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (hf.mono_measure (Measure.restrict_mono hKU le_rfl)).integrable one_le_two

/-- `f c` is integrable for `f ∈ L¹_loc(ℝ^d)` and `c` continuous with compact support. -/
private theorem integrable_mul_continuous_ex {f : Vec d → ℝ} (hf : LocallyIntegrable f volume)
    {c : Vec d → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c) :
    Integrable (fun x => f x * c x) volume :=
  ((hf.integrableOn_isCompact hcs).mul_continuousOn hc.continuousOn
    hcs).integrable_of_forall_notMem_eq_zero
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- **The product rule with a `C¹` factor**: if `∇f = g` weakly in `ℝ^d` and `c ∈ C¹(ℝ^d)`, then
`∇(c f) = c g + f ∇c` weakly in `ℝ^d`. -/
theorem HasWeakGradient.mul_contDiff_one {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hf : HasWeakGradient Set.univ f g) {c : Vec d → ℝ} (hc : ContDiff ℝ 1 c) :
    HasWeakGradient Set.univ (fun x => c x * f x) (fun x => c x • g x + f x • gradient c x) := by
  intro i
  have hdc : Continuous (fun x => coordinateDerivative i c x) :=
    (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hfl : LocallyIntegrable f volume := locallyIntegrableOn_univ.1 (hf i).1
  refine ⟨locallyIntegrableOn_univ_continuous_mul (hf i).1 hc.continuous, ?_, fun χ hχ => ?_⟩
  · exact (locallyIntegrableOn_univ_continuous_mul (hf i).2.1 hc.continuous).add
      (locallyIntegrableOn_univ_mul_continuous (hf i).1 hdc)
  · have hχ1 : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
    have hθ : ContDiff ℝ 1 (fun x => c x * χ x) := hc.mul hχ1
    have hθc : HasCompactSupport (fun x => c x * χ x) := hχ.2.1.mul_left
    have hW := (hf i).integral_of_contDiff_one isOpen_univ hθ hθc (subset_univ _)
    simp only [Measure.restrict_univ] at hW ⊢
    have hdθ : ∀ x, coordinateDerivative i (fun x => c x * χ x) x =
        c x * coordinateDerivative i χ x + χ x * coordinateDerivative i c x := by
      intro x
      simp only [coordinateDerivative]
      rw [show (fun x => c x * χ x) = c * χ from rfl,
        (((hc.differentiable one_ne_zero x).hasFDerivAt).mul
          ((hχ1.differentiable one_ne_zero x).hasFDerivAt)).fderiv]
      rfl
    have hcχ : Continuous fun x => coordinateDerivative i c x * χ x := hdc.mul hχ1.continuous
    have hI1 : Integrable (fun x => f x * coordinateDerivative i (fun x => c x * χ x) x) volume :=
      integrable_mul_continuous_ex hfl ((hθ.continuous_fderiv one_ne_zero).clm_apply
        continuous_const) (hθc.fderiv_apply (𝕜 := ℝ) _)
    have hI2 : Integrable (fun x => f x * (coordinateDerivative i c x * χ x)) volume :=
      integrable_mul_continuous_ex hfl hcχ hχ.2.1.mul_left
    have hI3 : Integrable (fun x => g x i * (c x * χ x)) volume :=
      integrable_mul_continuous_ex (locallyIntegrableOn_univ.1 (hf i).2.1) hθ.continuous hθc
    have e1 : (fun x => c x * f x * coordinateDerivative i χ x) = fun x =>
        f x * coordinateDerivative i (fun x => c x * χ x) x -
          f x * (coordinateDerivative i c x * χ x) := by
      funext x
      rw [hdθ x]
      ring
    have e2 : (fun x => (c x • g x + f x • gradient c x) i * χ x) =
        fun x => g x i * (c x * χ x) + f x * (coordinateDerivative i c x * χ x) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gradient]
      ring
    rw [e1, e2, integral_sub hI1 hI2, integral_add hI3 hI2, hW]
    ring

/-- The weak gradient of the elliptic regularity library from `HasWeakGradient`. -/
theorem pdeHasWeakGradientOn_of_hasWeakGradient {U : Set (Vec d)} {f : Vec d → ℝ}
    {g : Vec d → Vec d} (h : HasWeakGradient U f g) : PDE.HasWeakGradientOn U f g :=
  fun i φ h1 h2 h3 => by
    simpa only [coordinateDerivative, unitVector, PDE.basisVec] using (h i).2.2 φ ⟨h1, h2, h3⟩

/-! ## The corrector terms -/

private theorem cube_subset_preimage_ex (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    triadicCube d 0 ⊆ {y : Vec d | ε⁻¹ • y ∈ ball 0 (Real.sqrt d / ε)} := fun y hy => by
  show euclideanNorm (ε⁻¹ • y - 0) < Real.sqrt d / ε
  have hy' : euclideanNorm (y - 0) < Real.sqrt d * (3 : ℝ) ^ 0 := triadicCube_subset_ball hd 0 hy
  rw [sub_zero, pow_zero, mul_one] at hy'
  rw [sub_zero, euclideanNorm_smul, abs_of_pos (inv_pos.2 hε), div_eq_inv_mul]
  exact mul_lt_mul_of_pos_left hy' (inv_pos.2 hε)

/-- `∂_i φ_{e_k}(·/ε)` is square integrable on `□₀`. -/
theorem memLp_correctorGrad_cube (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) (k i : Fin d) :
    MemLp (fun x => Dφ (unitVector k) (ε⁻¹ • x) i) 2 (volume.restrict (triadicCube d 0)) := by
  have hR : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hε
  have hD : MemLp (fun x => Dφ (unitVector k) (ε⁻¹ • x)) 2 (volume.restrict (triadicCube d 0)) :=
    (MemLp.comp_smul_preimage (inv_pos.2 hε) ((hφ k).1.1 _ hR).2).mono_measure
      (Measure.restrict_mono (cube_subset_preimage_ex hd hε) le_rfl)
  exact hD.eval i

/-! ## The expansion -/

/-- **The expansion (8.14) is in `H¹_par(I × U)`.** -/
theorem expansion_exists : expansion_exists_statement := by
  intro d Λ hd hΛ U hU hUsub t₀ t₁ r K hr hK a aBar hsym hbd φ Dφ hφ ε hε η hη u hu
  have hd0 : 0 < d := by omega
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUsub
  set V := U ×ˢ Ioo t₀ t₁ with hV
  have hVo : IsOpen V := hU.prod isOpen_Ioo
  have hVm : MeasurableSet V := hVo.measurableSet
  have hIt : volume (Ioo t₀ t₁) ≠ ⊤ := measure_Ioo_lt_top.ne
  obtain ⟨C, -, hmult⟩ := exists_lemma84_multipliers_slices d hΛ U hU hUb t₀ t₁ K hK
  obtain ⟨ψ, hψ, hψu, -, hψs, hψb⟩ := hmult aBar hsym hbd r hr η hη u hu
  set N := vectorRms volume V u.grad
  set M₀ := C * r ^ (-((2 + (d : ℝ)) / 2)) * N
  set M₁ := C * r ^ (-(1 + (2 + (d : ℝ)) / 2)) * N
  have hB0 : ∀ k, ∀ z ∈ V, |ψ k z| ≤ M₀ := fun k z hz => (hψb k z hz).2.1
  have hB1 : ∀ k i, ∀ z ∈ V, |PDE.parSpaceGrad (ψ k) z i| ≤ M₁ := fun k i z hz =>
    (hψb k z hz).2.2.2.1 i
  set Φ : Fin d → Vec d → ℝ := fun k => lemma84Corrector ε φ k with hΦ
  have hΦU : ∀ k, MemLp (Φ k) 2 (volume.restrict U) := fun k =>
    (memLp_lemma84Corrector hd0 hφ hε k).mono_measure (Measure.restrict_mono hUsub le_rfl)
  have hDU : ∀ k i, MemLp (fun x => Dφ (unitVector k) (ε⁻¹ • x) i) 2 (volume.restrict U) :=
    fun k i => (memLp_correctorGrad_cube hd0 hφ hε k i).mono_measure
      (Measure.restrict_mono hUsub le_rfl)
  have hψm : ∀ k, AEStronglyMeasurable (ψ k) (volume.restrict V) := fun k =>
    (hψ k).continuousOn.aestronglyMeasurable hVm
  have hψgm : ∀ k i, AEStronglyMeasurable (fun z => PDE.parSpaceGrad (ψ k) z i)
      (volume.restrict V) := fun k i =>
    (measurable_fderiv_apply_const ℝ (ψ k) _).aestronglyMeasurable.restrict
  -- a bounded function on `V` times an `L²(U × I)` function
  have hbdd : ∀ {c g : Vec d × ℝ → ℝ} {B : ℝ}, AEStronglyMeasurable c (volume.restrict V) →
      (∀ z ∈ V, |c z| ≤ B) → MemLp g 2 (volume.restrict V) →
      MemLp (fun z => c z * g z) 2 (volume.restrict V) := by
    intro c g B hc hcB hg
    refine (hg.const_mul B).of_le (hc.mul hg.aestronglyMeasurable)
      ((ae_restrict_mem hVm).mono fun z hz => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hcB z hz).trans (le_abs_self B)) (abs_nonneg _)
  -- the function and its gradient
  set W : Vec d × ℝ → ℝ := fun z => u.toFun z + ∑ k, ψ k z * Φ k z.1 with hW
  set DW : Vec d × ℝ → Vec d := lemma84Gradient ε φ Dφ ψ u.grad with hDW
  have hWL : MemLp W 2 (volume.restrict V) := u.memL2.add
    (memLp_finsetSum Finset.univ fun k _ => hbdd (hψm k) (hB0 k)
      (memLp_comp_fst_of_memLp hIt (hΦU k)))
  have hDWL : ∀ i, MemLp (fun z => DW z i) 2 (volume.restrict V) := by
    intro i
    have e : (fun z => DW z i) = fun z => u.grad z i +
        ∑ k, (ψ k z * Dφ (unitVector k) (ε⁻¹ • z.1) i +
          Φ k z.1 * PDE.parSpaceGrad (ψ k) z i) := by
      funext z
      simp [hDW, lemma84Gradient, Finset.sum_apply, hΦ]
    rw [e]
    refine (u.gradMemL2 i).add (memLp_finsetSum Finset.univ fun k _ => ?_)
    refine (hbdd (hψm k) (hB0 k) (memLp_comp_fst_of_memLp hIt (hDU k i))).add ?_
    have h := hbdd (hψgm k i) (hB1 k i) (memLp_comp_fst_of_memLp hIt (hΦU k))
    exact h.ae_eq (ae_of_all _ fun z => mul_comm _ _)
  -- the slices
  have hslice : ∀ t ∈ (Ioo t₀ t₁), HasWeakGradient U (fun x => ∑ k, ψ k (x, t) * Φ k x)
      (fun x => ∑ k, (ψ k (x, t) • Dφ (unitVector k) (ε⁻¹ • x) +
        Φ k x • PDE.parSpaceGrad (ψ k) (x, t))) := by
    intro t ht
    have hsum := hasWeakGradient_finset_sum_const_mul (U := U) Finset.univ (fun _ => (1 : ℝ))
      (fun k _ => ((hasWeakGradient_lemma84Corrector hφ hε k).mul_contDiff_one
        (hψs k t ht)).mono (subset_univ U))
    have hgrad : ∀ x ∈ U, ∀ k,
        gradient (fun y => ψ k (y, t)) x = PDE.parSpaceGrad (ψ k) (x, t) := by
      intro x hx k
      funext i
      have hdiff : DifferentiableAt ℝ (ψ k) (x, t) :=
        ((hψ k).contDiffAt (hVo.mem_nhds ⟨hx, ht⟩)).differentiableAt one_ne_zero
      have hc : HasFDerivAt (fun y : Vec d => ψ k (y, t))
          ((fderiv ℝ (ψ k) (x, t)).comp (ContinuousLinearMap.inl ℝ (Vec d) ℝ)) x :=
        hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
      simp only [gradient, coordinateDerivative, PDE.parSpaceGrad, hc.fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      rfl
    refine hasWeakGradient_congr_ae hU hsum (ae_of_all _ fun x => ?_)
      ((ae_restrict_mem hU.measurableSet).mono fun x hx => ?_)
    · simp only [one_mul, hΦ]
    · simp only [one_smul, hΦ, hgrad x hx]
  refine ⟨⟨W, DW, hWL, hDWL, ?_, ?_, ?_⟩, ?_⟩
  · -- the slices have weak gradients at almost every time
    filter_upwards [ae_restrict_mem measurableSet_Ioo, u.sliceWeakGradient,
      ae_all_iff.2 fun i => ae_memLp_slice (u.gradMemL2 i)] with t ht hut hul
    have huG : HasWeakGradient U (fun x => u.toFun (x, t)) (fun x => u.grad (x, t)) := by
      refine hasWeakGradient_of_pdeHasWeakGradientOn hut ?_ fun i =>
        locallyIntegrableOn_of_memLp_ex hU (hul i)
      rw [locallyIntegrableOn_iff hU.isLocallyClosed]
      intro K' hKU hK'
      have : IsFiniteMeasure (volume.restrict K') :=
        isFiniteMeasure_restrict.2 hK'.measure_lt_top.ne
      exact (u.sliceL2loc t ht K' hK' hKU).integrable one_le_two
    refine pdeHasWeakGradientOn_of_hasWeakGradient ?_
    have h := hasWeakGradient_add huG (hslice t ht)
    exact h
  · -- the slices are in `L²_loc(U)` at every time
    intro t ht K' hK' hKU
    have hKm : MeasurableSet K' := hK'.isClosed.measurableSet
    have : IsFiniteMeasure (volume.restrict K') :=
      isFiniteMeasure_restrict.2 hK'.measure_lt_top.ne
    show MemLp (fun x => u.toFun (x, t) + ∑ k, ψ k (x, t) * Φ k x) 2 (volume.restrict K')
    refine (u.sliceL2loc t ht K' hK' hKU).add (memLp_finsetSum Finset.univ fun k _ => ?_)
    have hc : Continuous fun x => ψ k (x, t) := (hψs k t ht).continuous
    refine ((hΦU k).mono_measure (Measure.restrict_mono hKU le_rfl) |>.const_mul M₀).of_le
      (hc.aestronglyMeasurable.mul ((hΦU k).mono_measure
        (Measure.restrict_mono hKU le_rfl)).aestronglyMeasurable)
      ((ae_restrict_mem hKm).mono fun x hx => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hB0 k (x, t) ⟨hKU hx, ht⟩).trans (le_abs_self _))
      (abs_nonneg _)
  · -- the weak continuity in time
    intro χ hχ
    have hχ2 : MemLp χ 2 (volume.restrict U) := hχ.1
    have hint : ∀ k, Integrable (fun x => Φ k x * χ x) (volume.restrict U) := fun k =>
      (hΦU k).integrable_mul hχ2
    have hcont : ∀ k,
        ContinuousOn (fun t => ∫ x in U, ψ k (x, t) * (Φ k x * χ x)) (Ioo t₀ t₁) := by
      intro k
      refine continuousOn_of_dominated (bound := fun x => M₀ * |Φ k x * χ x|) ?_ ?_
        ((hint k).abs.const_mul M₀) ?_
      · intro t ht
        exact (hψs k t ht).continuous.aestronglyMeasurable.mul (hint k).aestronglyMeasurable
      · intro t ht
        filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hB0 k (x, t) ⟨hx, ht⟩) (abs_nonneg _)
      · filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
        refine ContinuousOn.mul ?_ continuousOn_const
        exact (hψ k).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht => ⟨hx, ht⟩
    refine ((u.weakCont χ hχ).add (continuousOn_finsetSum Finset.univ fun k _ => hcont k)).congr
      fun t ht => ?_
    have hu' := integrable_parSlice_mul_of_isL2c u ht hχ
    have hk : ∀ k ∈ Finset.univ, Integrable (fun x => ψ k (x, t) * (Φ k x * χ x))
        (volume.restrict U) := fun k _ =>
      ((hint k).abs.const_mul M₀).mono' ((hψs k t ht).continuous.aestronglyMeasurable.mul
        (hint k).aestronglyMeasurable) ((ae_restrict_mem hU.measurableSet).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hB0 k (x, t) ⟨hx, ht⟩) (abs_nonneg _))
    have e : (fun x => W (x, t) * χ x) = fun x => u.toFun (x, t) * χ x +
        ∑ k, ψ k (x, t) * (Φ k x * χ x) := by
      funext x
      simp only [hW, add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [Pi.add_apply]
    rw [e, integral_add hu' (integrable_finsetSum _ hk), integral_finsetSum _ hk]
  · -- the expansion
    filter_upwards [ae_all_iff.2 hψu] with z hk
    simp only [hW, parabolicTwoScaleExpansion, hΦ, lemma84Corrector, hk, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

end QSH
