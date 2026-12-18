import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricGrowth
import QuantitativeStochasticHomogenization.Ch08.Sec03.Lemma811

/-!
# Subtracting a caloric polynomial from a weak solution (Lemma 8.11)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, proof of Lemma 8.11 (p. 319: "The proof is similar to that of Lemma 3.6"),
the step of the proof of Lemma 3.6 (p. 78) that applies (3.24), here (8.33), to
`w_r - p` for `p ∈ Ā_k`: the print uses without comment that `w_r - p` is again a solution.

Filled gap (pp. 78, 319): for a constant matrix `A`, a space-time polynomial `P`
with `∂ₜP - ∑ᵢⱼ Aᵢⱼ ∂ⱼ∂ᵢP = 0` everywhere and a weak solution `w ∈ H¹_par` of
`∂ₜw - ∇·(A∇w) = 0` in `B_ρ × (a, b]`, the difference `w - P` lies in `H¹_par`
(`subCaloricPolyParH1`) and is a weak solution (`isParabolicWeakSolution_subCaloricPolyParH1`):
the extra term `∫ (P ∂ₜφ - A∇P·∇φ)` is, after one integration by parts in `t` and one in each
`xᵢ`, `-∫ (∂ₜP - ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼP) φ = 0` (partial derivatives of a polynomial commute, so no
symmetry of `A` is needed). This is the polynomial version of
`isParabolicWeakSolution_subAffineParH1` (`Ch08/Sec03/CaloricAffineImprovement.lean`).

This proves the input `caloricPolys_subWeakSolution_statement` of `Ch08/Sec03/Lemma811.lean`
(`caloricPolys_subWeakSolution`), so Lemma 8.11 holds with (8.33) as its only input
(`lemma_8_11_of_833`, `lemma_8_11_zero'`).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Continuous functions on balls and cylinders -/

theorem norm_le_of_mem_ball_zero {ρ : ℝ} {x : Vec d} (hx : x ∈ ball (0 : Vec d) ρ) : ‖x‖ ≤ ρ := by
  have h := PDE.norm_le_vecEuclideanNorm x
  have he : PDE.vecEuclideanNorm x = euclideanNorm x := rfl
  have hx' : euclideanNorm x < ρ := by simpa [ball] using hx
  rw [he] at h
  exact h.trans hx'.le

/-- A continuous function is bounded on `B_ρ × (a, b]`. -/
theorem exists_abs_le_ball_prod_Ioc {f : Vec d × ℝ → ℝ} (hf : Continuous f) (ρ a b : ℝ) :
    ∃ M : ℝ, ∀ z ∈ ball (0 : Vec d) ρ ×ˢ Ioc a b, |f z| ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Vec d) ρ).prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M, fun z hz => ?_⟩
  have h := hM z ⟨mem_closedBall_zero_iff.2 (norm_le_of_mem_ball_zero hz.1),
    Ioc_subset_Icc_self hz.2⟩
  rwa [Real.norm_eq_abs] at h

/-- A continuous function lies in `L²(B_ρ × (a, b])`. -/
theorem memLp_ball_prod_Ioc_of_continuous {f : Vec d × ℝ → ℝ} (hf : Continuous f) (ρ a b : ℝ) :
    MemLp f 2 (volume.restrict (ball (0 : Vec d) ρ ×ˢ Ioc a b)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ ×ˢ Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_prod_Ioc_lt_top ρ a b).ne
  obtain ⟨M, hM⟩ := exists_abs_le_ball_prod_Ioc hf ρ a b
  refine MemLp.of_bound hf.aestronglyMeasurable M ?_
  have hm : MeasurableSet (ball (0 : Vec d) ρ ×ˢ Ioc a b) :=
    (measurableSet_ball' 0 ρ).prod measurableSet_Ioc
  filter_upwards [ae_restrict_mem hm] with z hz
  rw [Real.norm_eq_abs]
  exact hM z hz

/-- A continuous function lies in `L²(B_ρ)`. -/
theorem memLp_ball_of_continuous {g : Vec d → ℝ} (hg : Continuous g) (ρ : ℝ) :
    MemLp g 2 (volume.restrict (ball (0 : Vec d) ρ)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 ρ)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) ρ).exists_bound_of_continuousOn
    hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball' (0 : Vec d) ρ)] with x hx
  exact hM x (mem_closedBall_zero_iff.2 (norm_le_of_mem_ball_zero hx))

/-- For `f` continuous and `ψ ∈ L²(B_ρ)`, `t ↦ ∫_{B_ρ} f(x, t) ψ(x) dx` is continuous on
`(a, b]` (dominated convergence, `|f| ≤ M` on `B_ρ × (a, b]`). -/
theorem continuousOn_integral_mul_slice {f : Vec d × ℝ → ℝ} (hf : Continuous f) {ρ a b : ℝ}
    {ψ : Vec d → ℝ} (hψ : MemLp ψ 2 (volume.restrict (ball (0 : Vec d) ρ))) :
    ContinuousOn (fun t => ∫ x in ball (0 : Vec d) ρ, f (x, t) * ψ x) (Ioc a b) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 ρ)
  obtain ⟨M, hM⟩ := exists_abs_le_ball_prod_Ioc hf ρ a b
  have hψi : Integrable ψ (volume.restrict (ball (0 : Vec d) ρ)) := hψ.integrable one_le_two
  refine continuousOn_of_dominated (bound := fun x => |M| * ‖ψ x‖) ?_ ?_
    (hψi.norm.const_mul _) ?_
  · intro t _
    exact (hf.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable.mul
      hψ.aestronglyMeasurable
  · intro t ht
    filter_upwards [ae_restrict_mem (measurableSet_ball' (0 : Vec d) ρ)] with x hx
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((hM (x, t) ⟨hx, ht⟩).trans (le_abs_self M))
      (norm_nonneg _)
  · exact ae_of_all _ fun x =>
      ((hf.comp (continuous_const.prodMk continuous_id)).mul continuous_const).continuousOn

/-! ### Derivatives of space-time polynomials -/

theorem continuous_evalSpaceTime (P : MvPolynomial (Option (Fin d)) ℝ) :
    Continuous (evalSpaceTime P) :=
  (contDiff_evalSpaceTime (n := 0) P).continuous

theorem continuous_evalSpaceTime_slice (P : MvPolynomial (Option (Fin d)) ℝ) (t : ℝ) :
    Continuous (fun x : Vec d => evalSpaceTime P (x, t)) :=
  (continuous_evalSpaceTime P).comp (continuous_id.prodMk continuous_const)

/-- The derivative of a space-time polynomial in the direction `(eᵢ, 0)` is `∂ᵢP`. -/
theorem fderiv_evalSpaceTime_space (P : MvPolynomial (Option (Fin d)) ℝ) (i : Fin d)
    (z : Vec d × ℝ) :
    fderiv ℝ (evalSpaceTime P) z (PDE.basisVec i, 0) =
      evalSpaceTime (MvPolynomial.pderiv (some i) P) z := by
  have hd : DifferentiableAt ℝ (evalSpaceTime P) z :=
    (contDiff_evalSpaceTime (n := 1) P).differentiable (by simp) z
  have h := hd.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  rw [Function.comp_def] at h
  have h2 := congrFun (euclideanCoordDeriv_evalSpaceTime P i z.2) z.1
  unfold PDE.euclideanCoordDeriv at h2
  rw [h.fderiv] at h2
  simpa using h2

/-- **Integration by parts** on `ℝ^d × ℝ` against a `C¹` function with compact support. -/
theorem integral_mul_fderiv_eq_neg_of_hasCompactSupport {f φ : Vec d × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v : Vec d × ℝ) :
    ∫ z, f z * fderiv ℝ φ z v = -∫ z, fderiv ℝ f z v * φ z := by
  have : (volume : Measure (Vec d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hf' : Continuous (fun z => fderiv ℝ f z v) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ' : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ'c : HasCompactSupport (fun z => fderiv ℝ φ z v) := hφc.fderiv_apply (𝕜 := ℝ) v
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hf'.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    ((hf.continuous.mul hφ').integrable_of_hasCompactSupport hφ'c.mul_left)
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
    (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => (hφ.differentiable (by simp)) x)

/-! ### `w - P` in `H¹_par` -/

/-- The parabolic energy function `w - P` on `B_ρ × (a, b]`, for a space-time polynomial `P`,
with spatial gradient `∇w - ∇ₓP`. -/
def subCaloricPolyParH1 {ρ a b : ℝ} (w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc a b))
    (P : MvPolynomial (Option (Fin d)) ℝ) :
    PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc a b) where
  toFun z := w.toFun z - evalSpaceTime P z
  grad z := w.grad z - fun i => evalSpaceTime (MvPolynomial.pderiv (some i) P) z
  memL2 := w.memL2.sub (memLp_ball_prod_Ioc_of_continuous (continuous_evalSpaceTime P) ρ a b)
  gradMemL2 i :=
    (w.gradMemL2 i).sub (memLp_ball_prod_Ioc_of_continuous (continuous_evalSpaceTime _) ρ a b)
  sliceWeakGradient := by
    have hU := measurableSet_ball' (0 : Vec d) ρ
    have h1 := PDE.Parabolic.Energy.ae_slice_memLp hU w.memL2
    have h3 := ae_all_iff.2 fun i => PDE.Parabolic.Energy.ae_slice_memLp hU (w.gradMemL2 i)
    filter_upwards [h1, h3, w.sliceWeakGradient] with t ht1 ht3 ht4
    have m1 := (memLp_indicator_iff_restrict hU).1 ht1
    have m3 := fun i => (memLp_indicator_iff_restrict hU).1 (ht3 i)
    have hcs : ContDiff ℝ 1 (fun x : Vec d => evalSpaceTime P (x, t)) :=
      (contDiff_evalSpaceTime P).comp (contDiff_id.prodMk contDiff_const)
    have hl := PDE.HasWeakGradientOn.of_contDiff (U := ball (0 : Vec d) ρ) hcs
    have hg : (fun (x : Vec d) (i : Fin d) =>
        fderiv ℝ (fun x : Vec d => evalSpaceTime P (x, t)) x (PDE.basisVec i)) =
        fun x i => evalSpaceTime (MvPolynomial.pderiv (some i) P) (x, t) :=
      funext fun x => funext fun i => congrFun (euclideanCoordDeriv_evalSpaceTime P i t) x
    rw [hg] at hl
    exact ht4.sub hl (m1.locallyIntegrable (by norm_num))
      (continuous_evalSpaceTime_slice P t).locallyIntegrable
      (fun i => (m3 i).locallyIntegrable (by norm_num))
      (fun i => (continuous_evalSpaceTime_slice _ t).locallyIntegrable)
  sliceL2loc t ht K hK hKU :=
    (w.sliceL2loc t ht K hK hKU).sub
      ((memLp_ball_of_continuous (continuous_evalSpaceTime_slice P t) ρ).mono_measure
        (Measure.restrict_mono hKU le_rfl))
  weakCont ψ hψ := by
    obtain ⟨hψL2, K, hK, hKU, hψ0⟩ := hψ
    have hψK : MemLp ψ 2 (volume.restrict K) :=
      hψL2.mono_measure (Measure.restrict_mono hKU le_rfl)
    have hP := continuousOn_integral_mul_slice (a := a) (b := b)
      (continuous_evalSpaceTime P) hψL2
    refine ((w.weakCont ψ ⟨hψL2, K, hK, hKU, hψ0⟩).sub hP).congr fun t ht => ?_
    have hwK : IntegrableOn (fun x : Vec d => w.toFun (x, t) * ψ x) K :=
      PDE.integrableOn_mul_of_memL2On (w.sliceL2loc t ht K hK hKU) hψK
    have hw : IntegrableOn (fun x : Vec d => w.toFun (x, t) * ψ x) (ball (0 : Vec d) ρ) :=
      hwK.of_forall_sdiff_eq_zero (measurableSet_ball' (0 : Vec d) ρ) (by
        intro x hx
        simp [hψ0 x hx.2])
    have hl : IntegrableOn (fun x : Vec d => evalSpaceTime P (x, t) * ψ x)
        (ball (0 : Vec d) ρ) :=
      PDE.integrableOn_mul_of_memL2On
        (memLp_ball_of_continuous (continuous_evalSpaceTime_slice P t) ρ) hψL2
    simp only [Pi.sub_apply]
    rw [← integral_sub hw hl]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)

@[simp] theorem subCaloricPolyParH1_toFun {ρ a b : ℝ}
    (w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc a b)) (P : MvPolynomial (Option (Fin d)) ℝ) :
    (subCaloricPolyParH1 w P).toFun = fun z => w.toFun z - evalSpaceTime P z := rfl

/-! ### `w - P` is a weak solution -/

/-- The partial derivatives of a polynomial commute: `∂ᵢ∂ⱼP = ∂ⱼ∂ᵢP`. -/
theorem pderiv_pderiv_comm {σ : Type*} (i j : σ) (P : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k h =>
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, h, Pi.single_apply]
    split_ifs <;> simp
    ring

/-- The caloric identity of `P` in divergence form: `∂ₜP = ∑ᵢ ∂ᵢ(∑ⱼ Aᵢⱼ ∂ⱼP)` (the print's
`∂ₜP - ∇·(A∇P) = 0`), for every constant matrix `A`: the residual has `∂ⱼ∂ᵢP`, the divergence
form `∂ᵢ∂ⱼP`, and these agree (`pderiv_pderiv_comm`). -/
theorem evalSpaceTime_pderiv_time_eq_sum {A : Mat d}
    {P : MvPolynomial (Option (Fin d)) ℝ}
    (hP : ∀ z, caloricResidual A (evalSpaceTime P) z = 0) (z : Vec d × ℝ) :
    evalSpaceTime (MvPolynomial.pderiv none P) z =
      ∑ i, evalSpaceTime (MvPolynomial.pderiv (some i)
        (∑ j, MvPolynomial.C (A i j) * MvPolynomial.pderiv (some j) P)) z := by
  have h := hP z
  unfold caloricResidual at h
  simp_rw [parTimeDeriv_evalSpaceTime, euclideanCoordSecondDeriv_evalSpaceTime] at h
  rw [sub_eq_zero] at h
  have hQ : ∀ i, evalSpaceTime (MvPolynomial.pderiv (some i)
      (∑ j, MvPolynomial.C (A i j) * MvPolynomial.pderiv (some j) P)) z =
      ∑ j, A i j * evalSpaceTime
        (MvPolynomial.pderiv (some j) (MvPolynomial.pderiv (some i) P)) z := fun i => by
    simp [evalSpaceTime, map_sum, pderiv_pderiv_comm (some i)]
  rw [h, Finset.sum_congr rfl fun i _ => hQ i]

/-- **`w - P` is a weak solution** of `∂ₜv - ∇·(A∇v) = 0` in `B_ρ × (a, b]` when `w` is one and
`P` is an `A`-caloric polynomial, `A` a constant matrix.

Filled gap (pp. 78, 319): the print applies (3.24) to `w_r - p` without comment.
The extra term of the weak formulation is `E = P ∂ₜφ - ∑ᵢ (A∇P)ᵢ ∂ᵢφ`; integrating by parts,
`∫ E = -∫ (∂ₜP - ∑ᵢ ∂ᵢ(A∇P)ᵢ) φ = 0`. -/
theorem isParabolicWeakSolution_subCaloricPolyParH1 {A : Mat d}
    {ρ a b : ℝ} (w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc a b))
    {P : MvPolynomial (Option (Fin d)) ℝ}
    (hP : ∀ z, caloricResidual A (evalSpaceTime P) z = 0)
    (hw : PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) ρ) (Ioc a b) w) :
    PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) ρ) (Ioc a b)
      (subCaloricPolyParH1 w P) := by
  intro φ
  obtain ⟨hint, hzero⟩ := hw φ
  have hφ : ContDiff ℝ 1 φ.toFun := φ.contDiff
  have hφc : HasCompactSupport φ.toFun := φ.hasCompactSupport
  obtain ⟨Q, hQdef⟩ : ∃ Q : Fin d → MvPolynomial (Option (Fin d)) ℝ,
      Q = fun i => ∑ j, MvPolynomial.C (A i j) * MvPolynomial.pderiv (some j) P := ⟨_, rfl⟩
  have hQ : ∀ i z, evalSpaceTime (Q i) z =
      ∑ j, A i j * evalSpaceTime (MvPolynomial.pderiv (some j) P) z := fun i z => by
    rw [hQdef]
    simp [evalSpaceTime, map_sum]
  set E : Vec d × ℝ → ℝ := fun z => evalSpaceTime P z * PDE.parTimeDeriv φ.toFun z -
    ∑ i, evalSpaceTime (Q i) z * PDE.parSpaceGrad φ.toFun z i with hE
  have hpt : ∀ z, PDE.parWeakIntegrand (fun _ => A) (subCaloricPolyParH1 w P) φ.toFun z =
      PDE.parWeakIntegrand (fun _ => A) w φ.toFun z + E z := by
    intro z
    simp only [PDE.parWeakIntegrand, subCaloricPolyParH1, hE, hQ, PDE.vecDot, PDE.matVecMul,
      Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  have hT : Continuous (PDE.parTimeDeriv φ.toFun) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hTc : HasCompactSupport (PDE.parTimeDeriv φ.toFun) := hφc.fderiv_apply (𝕜 := ℝ) (0, 1)
  have hS : ∀ i, Continuous (fun z => PDE.parSpaceGrad φ.toFun z i) := fun i =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hSc : ∀ i, HasCompactSupport (fun z => PDE.parSpaceGrad φ.toFun z i) := fun i =>
    hφc.fderiv_apply (𝕜 := ℝ) (PDE.basisVec i, 0)
  have hI1 : Integrable (fun z => evalSpaceTime P z * PDE.parTimeDeriv φ.toFun z) :=
    ((continuous_evalSpaceTime P).mul hT).integrable_of_hasCompactSupport hTc.mul_left
  have hI2 : ∀ i, Integrable (fun z => evalSpaceTime (Q i) z * PDE.parSpaceGrad φ.toFun z i) :=
    fun i => ((continuous_evalSpaceTime _).mul (hS i)).integrable_of_hasCompactSupport
      (hSc i).mul_left
  have hIφ : ∀ R : MvPolynomial (Option (Fin d)) ℝ,
      Integrable (fun z => evalSpaceTime R z * φ.toFun z) := fun R =>
    ((continuous_evalSpaceTime R).mul hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  have hEint : Integrable E := hI1.sub (integrable_finsetSum _ fun i _ => hI2 i)
  have hEout : ∀ z ∉ ball (0 : Vec d) ρ ×ˢ Ioc a b, E z = 0 := by
    intro z hz
    have hzt : z ∉ tsupport φ.toFun := fun h =>
      hz ⟨(φ.tsupport_subset h).1, interior_subset (φ.tsupport_subset h).2⟩
    have h0 : fderiv ℝ φ.toFun z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hzt
    simp [hE, PDE.parTimeDeriv, PDE.parSpaceGrad, h0]
  -- one integration by parts in `t`, one in each `xᵢ`
  have h1 : ∫ z, evalSpaceTime P z * PDE.parTimeDeriv φ.toFun z =
      -∫ z, evalSpaceTime (MvPolynomial.pderiv none P) z * φ.toFun z := by
    show ∫ z, evalSpaceTime P z * fderiv ℝ φ.toFun z (0, 1) = _
    rw [integral_mul_fderiv_eq_neg_of_hasCompactSupport (contDiff_evalSpaceTime P) hφ hφc]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h := parTimeDeriv_evalSpaceTime P z
    unfold PDE.parTimeDeriv at h
    simp only [h]
  have h2 : ∀ i, ∫ z, evalSpaceTime (Q i) z * PDE.parSpaceGrad φ.toFun z i =
      -∫ z, evalSpaceTime (MvPolynomial.pderiv (some i) (Q i)) z * φ.toFun z := by
    intro i
    show ∫ z, evalSpaceTime (Q i) z * fderiv ℝ φ.toFun z (PDE.basisVec i, 0) = _
    rw [integral_mul_fderiv_eq_neg_of_hasCompactSupport (contDiff_evalSpaceTime _) hφ hφc]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [fderiv_evalSpaceTime_space]
  have h3 : ∫ z, evalSpaceTime (MvPolynomial.pderiv none P) z * φ.toFun z =
      ∑ i, ∫ z, evalSpaceTime (MvPolynomial.pderiv (some i) (Q i)) z * φ.toFun z := by
    rw [← integral_finsetSum _ fun i _ => hIφ _]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have h : evalSpaceTime (MvPolynomial.pderiv none P) z =
        ∑ i, evalSpaceTime (MvPolynomial.pderiv (some i) (Q i)) z := by
      rw [hQdef]
      exact evalSpaceTime_pderiv_time_eq_sum hP z
    simp only [h, Finset.sum_mul]
  have hEzero : ∫ z, E z = 0 := by
    rw [show E = fun z => evalSpaceTime P z * PDE.parTimeDeriv φ.toFun z -
      ∑ i, evalSpaceTime (Q i) z * PDE.parSpaceGrad φ.toFun z i from rfl,
      integral_sub hI1 (integrable_finsetSum _ fun i _ => hI2 i),
      integral_finsetSum _ fun i _ => hI2 i, h1, h3]
    simp only [h2, Finset.sum_neg_distrib]
    ring
  have hfun : PDE.parWeakIntegrand (fun _ => A) (subCaloricPolyParH1 w P) φ.toFun =
      fun z => PDE.parWeakIntegrand (fun _ => A) w φ.toFun z + E z := funext hpt
  rw [hfun]
  refine ⟨hint.add hEint.integrableOn, ?_⟩
  rw [integral_add hint hEint.integrableOn, hzero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hEout, hEzero, add_zero]

/-! ### `caloricPolys_subWeakSolution` and Lemma 8.11 without the hypothesis -/

/-- **A weak solution minus a caloric polynomial** (`caloricPolys_subWeakSolution_statement`,
pp. 78, 319): for a
weak solution `w` of `∂ₜw - ∇·(A∇w) = 0` in `B_ρ × (-ρ², 0]` and an `A`-caloric polynomial
`p`, the difference `w - p` is again a weak solution there, for every constant matrix `A`. -/
theorem caloricPolys_subWeakSolution : caloricPolys_subWeakSolution_statement d := by
  intro A k p hp ρ w hw
  obtain ⟨⟨P, -, hPe⟩, hres⟩ := hp
  have hpP : p = evalSpaceTime P := funext hPe
  subst hpP
  exact ⟨subCaloricPolyParH1 w P, fun z => rfl,
    isParabolicWeakSolution_subCaloricPolyParH1 w hres hw⟩

/-- Lemma 8.11 (p. 319) from (8.33) alone: `lemma_8_11` with `caloricPolys_subWeakSolution_statement` discharged by
`caloricPolys_subWeakSolution`. -/
theorem lemma_8_11_of_833 {Λ : ℝ} {k : ℕ} (hT6 : caloricPolyApproximation_statement d Λ k)
    (α : ℝ) : lemma_8_11_statement d Λ α k :=
  lemma_8_11 caloricPolys_subWeakSolution hT6 α

/-- The case `α = 0` of Lemma 8.11 from (8.33) alone: `lemma_8_11_zero` with `caloricPolys_subWeakSolution_statement` discharged
by `caloricPolys_subWeakSolution`. -/
theorem lemma_8_11_zero' {Λ : ℝ} {k : ℕ} (hT6 : caloricPolyApproximation_statement d Λ k) :
    lemma_8_11_zero_statement d Λ k :=
  lemma_8_11_zero caloricPolys_subWeakSolution hT6

end QSH
