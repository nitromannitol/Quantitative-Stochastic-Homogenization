import QuantitativeStochasticHomogenization.Ch08.Sec02.ParabolicResidual
import QuantitativeStochasticHomogenization.Ch08.Sec02.DirichletZero

/-!
# Section 8.2: an `L²` representative of the parabolic residual

Armstrong–Kuusi–Mourrat, Section 8.2, proof of Lemma 8.5 (AKM 19333-19335): the pairing of
`z ∈ L²(I; H¹₀(U))` with `(∂ₜ - ∇·aε∇)wε ∈ L²(I; H⁻¹(U))`. The library's norm of `∂ₜv - ∇·Φ`
(`parabolicResidualNorm`) is an infimum over fields `F₀` with `∂ₜv = ∇·(Φ + F₀)`; the pairing
goes through an `L²` representative of the residual.

* **Smooth tests suffice.** For `v` and `G` integrable on `U × I`, the weak equation `∂ₜv = ∇·G`
  against the `C^∞` tests implies it against the `C¹` tests
  (`hasTimeDerivativeDivergence_of_smooth`), by mollifying the test (`bumpMollify`): the
  derivatives of the mollified test converge pointwise and stay bounded, and dominated convergence
  applies.
* **The pairing at a fixed time** (`ofReal_abs_integral_slice_le`): the slices of a smooth test of
  `U × I` are spatial tests, and the `H⁻¹(U)` bound with the Poincaré inequality for tests
  (`sobolevOneTestNorm_two_le_grad`) controls `∫_U F · ∇ₓφ(·, t)`.
* **The pairing on `U × I`** (`ofReal_abs_integral_dot_le`): Fubini, the bound at each time and
  Young's inequality, with lower integrals in time (no measurability in time of the `H⁻¹(U)`
  norm is needed).
* **The representative** (`parabolicResidualNorm_l2Representative`, statement
  `parabolicResidualNorm_l2Representative_statement`): the Riesz representation of the functional
  `φ ↦ ⨍ (v ∂ₜφ - Φ · ∇ₓφ)` on the closure of the spatial gradients of smooth tests in
  `L²(U × I)`.
* **A difference of two functions of `H¹_par(I × U)`** (`parH1Sub`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Smooth tests suffice for integrable data -/

/-- Lebesgue measure on space-time is an additive Haar measure. -/
private theorem isAddHaarMeasure_volume_spaceTime :
    (volume : Measure (Vec d × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

attribute [local instance] isAddHaarMeasure_volume_spaceTime

section Mollify

/-- The mollification `ρ ⋆ φ` of a space-time function by a normalized bump `ρ`. -/
def bumpMollify (ρ : ContDiffBump (0 : Vec d × ℝ)) (φ : Vec d × ℝ → ℝ) : Vec d × ℝ → ℝ :=
  (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ : Vec d × ℝ → ℝ)

theorem contDiff_bumpMollify (ρ : ContDiffBump (0 : Vec d × ℝ)) {φ : Vec d × ℝ → ℝ}
    (hφ : Continuous φ) : ContDiff ℝ (⊤ : ℕ∞) (bumpMollify ρ φ) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
    hφ.locallyIntegrable

theorem hasCompactSupport_bumpMollify (ρ : ContDiffBump (0 : Vec d × ℝ))
    {φ : Vec d × ℝ → ℝ} (hφc : HasCompactSupport φ) : HasCompactSupport (bumpMollify ρ φ) :=
  ρ.hasCompactSupport_normed.convolution _ hφc

theorem tsupport_bumpMollify_subset (ρ : ContDiffBump (0 : Vec d × ℝ)) (φ : Vec d × ℝ → ℝ) :
    tsupport (bumpMollify ρ φ) ⊆ Metric.cthickening ρ.rOut (tsupport φ) := by
  refine closure_minimal ?_ Metric.isClosed_cthickening
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := support_convolution_subset _ hz
  rw [ρ.support_normed_eq] at ha
  refine Metric.mem_cthickening_of_dist_le _ b _ _ (subset_tsupport _ hb) ?_
  rw [dist_eq_norm, add_sub_cancel_right]
  exact (mem_ball_zero_iff.mp ha).le

/-- The derivative of the mollified test is the mollified derivative. -/
theorem fderiv_bumpMollify (ρ : ContDiffBump (0 : Vec d × ℝ)) {φ : Vec d × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (z : Vec d × ℝ) :
    fderiv ℝ (bumpMollify ρ φ) z =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ φ :
        Vec d × ℝ → (Vec d × ℝ →L[ℝ] ℝ)) z := by
  rw [bumpMollify,
    (hφc.hasFDerivAt_convolution_right _ ρ.integrable_normed.locallyIntegrable hφ z).fderiv]
  simp only [convolution_def]
  congr 1

theorem tendsto_fderiv_bumpMollify {ρ : ℕ → ContDiffBump (0 : Vec d × ℝ)}
    (hρ : Tendsto (fun n => (ρ n).rOut) atTop (𝓝 0)) {φ : Vec d × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (z : Vec d × ℝ) :
    Tendsto (fun n => fderiv ℝ (bumpMollify (ρ n) φ) z) atTop (𝓝 (fderiv ℝ φ z)) := by
  simp only [fderiv_bumpMollify _ hφ hφc]
  exact ContDiffBump.convolution_tendsto_right_of_continuous hρ (hφ.continuous_fderiv one_ne_zero) z

theorem norm_fderiv_bumpMollify_le (ρ : ContDiffBump (0 : Vec d × ℝ)) {φ : Vec d × ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ φ z‖ ≤ M) (z : Vec d × ℝ) :
    ‖fderiv ℝ (bumpMollify ρ φ) z‖ ≤ M := by
  rw [fderiv_bumpMollify ρ hφ hφc, convolution_lsmul]
  calc ‖∫ t, ρ.normed volume t • fderiv ℝ φ (z - t)‖ ≤ ∫ t, ρ.normed volume t * M :=
        norm_integral_le_of_norm_le (ρ.integrable_normed.mul_const M)
          (Eventually.of_forall fun t => by
            rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
            exact mul_le_mul_of_nonneg_left (hM _) (ρ.nonneg_normed t))
    _ = M := by rw [integral_mul_const, ρ.integral_normed, one_mul]

/-- Bumps of radii `1/(n+2) < 1/(n+1)`. -/
def bumpSeq (n : ℕ) : ContDiffBump (0 : Vec d × ℝ) :=
  ⟨1 / ((n : ℝ) + 2), 1 / ((n : ℝ) + 1), by positivity,
    one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩

theorem tendsto_bumpSeq_rOut :
    Tendsto (fun n => (bumpSeq (d := d) n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

end Mollify

/-- The integrand of the weak equation against a `C¹` function with bounded derivative is
integrable on `U × I` when `v` and `G` are. -/
theorem integrableOn_parWeakIntegrand {U : Set (Vec d)} {I : Set ℝ} {v : Vec d × ℝ → ℝ}
    {G : Vec d × ℝ → Vec d} (hv : IntegrableOn v (U ×ˢ I))
    (hG : ∀ i, IntegrableOn (fun z => G z i) (U ×ˢ I)) {ψ : Vec d × ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {M : ℝ} (hM : ∀ z, ‖fderiv ℝ ψ z‖ ≤ M) :
    IntegrableOn (fun z => -(v z * PDE.parTimeDeriv ψ z) + dot (G z) (PDE.parSpaceGrad ψ z))
      (U ×ˢ I) := by
  have hc : ∀ w, Continuous fun z => fderiv ℝ ψ z w := fun w =>
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hb : ∀ w z, ‖fderiv ℝ ψ z w‖ ≤ M * ‖w‖ := fun w z =>
    ((fderiv ℝ ψ z).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg w))
  refine Integrable.add (Integrable.neg ?_) ?_
  · exact (hv.bdd_mul (hc _).aestronglyMeasurable (Eventually.of_forall (hb _))).congr
      (Eventually.of_forall fun z => mul_comm _ _)
  · have h : IntegrableOn (fun z => ∑ i, G z i * PDE.parSpaceGrad ψ z i) (U ×ˢ I) :=
      integrable_finsetSum _ fun i _ =>
        ((hG i).bdd_mul (hc _).aestronglyMeasurable (Eventually.of_forall (hb _))).congr
          (Eventually.of_forall fun z => mul_comm _ _)
    exact h

/-- **Smooth tests suffice.** If `v` and `G` are integrable on `U × I` (`U` open) and
`∫ (-v ∂ₜφ + G · ∇φ) = 0` for every `C^∞` test `φ`, then `∂ₜv = ∇·G` weakly in `I × U`: the
identity holds for every `C¹` test, by mollifying the test. -/
theorem hasTimeDerivativeDivergence_of_smooth {U : Set (Vec d)} (hU : IsOpen U) {I : Set ℝ}
    {v : Vec d × ℝ → ℝ} {G : Vec d × ℝ → Vec d} (hv : IntegrableOn v (U ×ˢ I))
    (hG : ∀ i, IntegrableOn (fun z => G z i) (U ×ˢ I))
    (hsmooth : ∀ φ : PDE.ParTestFunction U (interior I), ContDiff ℝ (⊤ : ℕ∞) φ.toFun →
      ∫ z in U ×ˢ I, (-(v z * PDE.parTimeDeriv φ.toFun z) +
        dot (G z) (PDE.parSpaceGrad φ.toFun z)) = 0) :
    HasTimeDerivativeDivergence U I v G := by
  intro φ
  obtain ⟨M, hM⟩ := (φ.contDiff.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨integrableOn_parWeakIntegrand hv hG φ.contDiff hM, ?_⟩
  have hW : IsOpen (U ×ˢ interior I) := hU.prod isOpen_interior
  obtain ⟨δ, hδ, hδW⟩ :=
    φ.hasCompactSupport.isCompact.exists_cthickening_subset_open hW φ.tsupport_subset
  set ψ : ℕ → Vec d × ℝ → ℝ := fun n => bumpMollify (bumpSeq n) φ.toFun with hψdef
  have hψc : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) := fun n =>
    contDiff_bumpMollify _ φ.contDiff.continuous
  have hψ1 : ∀ n, ContDiff ℝ 1 (ψ n) := fun n => (hψc n).of_le (by exact_mod_cast le_top)
  have hψM : ∀ n z, ‖fderiv ℝ (ψ n) z‖ ≤ M := fun n =>
    norm_fderiv_bumpMollify_le _ φ.contDiff φ.hasCompactSupport hM
  have hev : ∀ᶠ n in atTop, (bumpSeq (d := d) n).rOut ≤ δ :=
    tendsto_bumpSeq_rOut.eventually (ge_mem_nhds hδ)
  have hzero : ∀ᶠ n in atTop, ∫ z in U ×ˢ I, (-(v z * PDE.parTimeDeriv (ψ n) z) +
      dot (G z) (PDE.parSpaceGrad (ψ n) z)) = 0 :=
    hev.mono fun n hn => hsmooth ⟨ψ n, hψ1 n,
      hasCompactSupport_bumpMollify _ φ.hasCompactSupport,
      (tsupport_bumpMollify_subset _ _).trans ((Metric.cthickening_mono hn _).trans hδW)⟩ (hψc n)
  set w₀ : Vec d × ℝ := ((0 : Vec d), (1 : ℝ))
  set bound : Vec d × ℝ → ℝ := fun z =>
    ‖v z‖ * (M * ‖w₀‖) + ∑ i, ‖G z i‖ * (M * ‖((PDE.basisVec i : Vec d), (0 : ℝ))‖)
  have hlim : Tendsto (fun n => ∫ z in U ×ˢ I, (-(v z * PDE.parTimeDeriv (ψ n) z) +
      dot (G z) (PDE.parSpaceGrad (ψ n) z))) atTop
      (𝓝 (∫ z in U ×ˢ I, (-(v z * PDE.parTimeDeriv φ.toFun z) +
        dot (G z) (PDE.parSpaceGrad φ.toFun z)))) := by
    refine tendsto_integral_of_dominated_convergence bound
      (fun n => (integrableOn_parWeakIntegrand hv hG (hψ1 n) (hψM n)).aestronglyMeasurable)
      ((hv.norm.mul_const _).add (integrable_finsetSum _ fun i _ => (hG i).norm.mul_const _))
      (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · have hb : ∀ w, ‖fderiv ℝ (ψ n) z w‖ ≤ M * ‖w‖ := fun w =>
        ((fderiv ℝ (ψ n) z).le_opNorm w).trans
          (mul_le_mul_of_nonneg_right (hψM n z) (norm_nonneg w))
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg, norm_mul]
        exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    · have h1 : ∀ w, Tendsto (fun n => fderiv ℝ (ψ n) z w) atTop (𝓝 (fderiv ℝ φ.toFun z w)) :=
        fun w => ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto _).comp
          (tendsto_fderiv_bumpMollify tendsto_bumpSeq_rOut φ.contDiff φ.hasCompactSupport z)
      exact ((tendsto_const_nhds.mul (h1 _)).neg).add
        (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul (h1 _))
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun n h => h.symm))

/-! ## The smooth tests of `U × J` and their slices -/

/-- The `C^∞` space-time tests with compact support in `U × J`, as a subspace. -/
def smoothParTests (U : Set (Vec d)) (J : Set ℝ) : Submodule ℝ (Vec d × ℝ → ℝ) where
  carrier := {φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ×ˢ J}
  add_mem' := fun {φ ψ} hφ hψ => ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
    (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩
  zero_mem' := ⟨contDiff_const, by simp [HasCompactSupport], by simp⟩
  smul_mem' := fun c φ hφ => ⟨hφ.1.const_smul c,
    hφ.2.1.mono' ((Function.support_const_smul_subset c φ).trans subset_closure),
    (closure_mono (Function.support_const_smul_subset c φ)).trans hφ.2.2⟩

/-- The smooth tests of `U × J` as a vector space without a topology: the proof of
`parabolicResidualNorm_l2Representative` puts the norm of the gradients on it. -/
def SmoothParTestSpace (U : Set (Vec d)) (J : Set ℝ) : Type := smoothParTests U J

instance (U : Set (Vec d)) (J : Set ℝ) : AddCommGroup (SmoothParTestSpace U J) :=
  inferInstanceAs (AddCommGroup (smoothParTests U J))

instance (U : Set (Vec d)) (J : Set ℝ) : Module ℝ (SmoothParTestSpace U J) :=
  inferInstanceAs (Module ℝ (smoothParTests U J))

theorem mem_smoothParTests {U : Set (Vec d)} {J : Set ℝ} {φ : Vec d × ℝ → ℝ} :
    φ ∈ smoothParTests U J ↔
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U ×ˢ J :=
  Iff.rfl

theorem fderiv_spaceSlice_apply {φ : Vec d × ℝ → ℝ} (hφ : Differentiable ℝ φ) (x : Vec d) (t : ℝ)
    (w : Vec d) : fderiv ℝ (fun y => φ (y, t)) x w = fderiv ℝ φ (x, t) (w, 0) := by
  have hj : HasFDerivAt (fun y : Vec d => (y, t)) (ContinuousLinearMap.inl ℝ (Vec d) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  rw [show fderiv ℝ (fun y => φ (y, t)) x =
      (fderiv ℝ φ (x, t)).comp (ContinuousLinearMap.inl ℝ (Vec d) ℝ) from
    ((hφ (x, t)).hasFDerivAt.comp x hj).fderiv]
  rfl

theorem gradient_slice {φ : Vec d × ℝ → ℝ} (hφ : Differentiable ℝ φ) (t : ℝ) (x : Vec d) :
    gradient (fun y => φ (y, t)) x = PDE.parSpaceGrad φ (x, t) := by
  funext i
  exact fderiv_spaceSlice_apply hφ x t (unitVector i)

theorem isSpatialTest_slice {U : Set (Vec d)} {J : Set ℝ} {φ : Vec d × ℝ → ℝ}
    (hφ : φ ∈ smoothParTests U J) (t : ℝ) : IsSpatialTest U (fun x => φ (x, t)) := by
  have hpre : tsupport (fun x => φ (x, t)) ⊆ (fun x : Vec d => (x, t)) ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ (continuous_id.prodMk continuous_const)
  refine ⟨hφ.1.comp (contDiff_id.prodMk contDiff_const), ?_, hpre.trans fun x hx => (hφ.2.2 hx).1⟩
  exact IsCompact.of_isClosed_subset (hφ.2.1.image continuous_fst) (isClosed_tsupport _)
    (hpre.trans fun x hx => ⟨(x, t), hx, rfl⟩)

/-- The normalized test norm of `H¹₀(U)`, `p = 2`, is controlled by the gradient (Poincaré), as in
Remark B.6: `‖ψ‖_{W̲^{1,2}(U)} ≤ C ‖∇ψ‖_{L̲²(U)}`, `C = 2 (2^d + 1) R |U|^{-1/d} + d`. -/
theorem sobolevOneTestNorm_two_le_grad (hd : 0 < d) {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) (z : Vec d) {R : ℝ} (hR : 0 < R) (hUB : U ⊆ ball z R)
    (ψ : PDE.WeakTestFunction U) :
    sobolevOneTestNorm (ENNReal.ofReal (2 / (2 - 1))) U ψ.toFun ≤
      boundedDivergenceRepresentationConstant d U R *
        (PDE.eLpMeanNormOn U (ENNReal.ofReal (2 / (2 - 1)))
          (fun x => PDE.vecEuclideanNorm (gradient ψ.toFun x))).toReal := by
  have hq1 : (1 : ℝ) < 2 / (2 - 1) := by norm_num
  set q := ENNReal.ofReal (2 / (2 - 1)) with hq
  have hUpos : 0 < volume U := pos_iff_ne_zero.mpr hU0
  have hgradc : Continuous (gradient ψ.toFun) := continuous_pi fun i =>
    continuous_coordinateDerivative_weakTestFunction ψ i
  have hgi : PDE.GradMemLpOn U q (gradient ψ.toFun) := fun i =>
    (continuous_coordinateDerivative_weakTestFunction ψ i).memLp_of_hasCompactSupport
      (hasCompactSupport_coordinateDerivative_weakTestFunction ψ i)
  have hG := PDE.memLp_normalizedVolumeOn_of_memLpOn
    (PDE.gradMemLpOn_iff_memLp_toHilbertVecField.mp hgi) hUpos
  have hfin : PDE.eLpMeanNormOn U q (fun x => PDE.vecEuclideanNorm (gradient ψ.toFun x)) ≠ ⊤ := by
    have h := hG.eLpNorm_ne_top
    rw [PDE.eLpNorm_toHilbertVecField_eq _ _ _ hgradc.aestronglyMeasurable] at h
    exact h
  set M := (PDE.eLpMeanNormOn U q (fun x => PDE.vecEuclideanNorm (gradient ψ.toFun x))).toReal
    with hM
  have h1 : (PDE.eLpMeanNormOn U q ψ.toFun).toReal ≤ ((2 : ℝ) ^ d + 1) * (2 * R) * M := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin)
      (eLpMeanNormOn_weakTestFunction_le hd hUt z hR hUB hq1 ψ)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))] at h
    exact h
  have h2 : ∀ i : Fin d, (PDE.eLpMeanNormOn U q (coordinateDerivative i ψ.toFun)).toReal ≤ M := by
    intro i
    refine ENNReal.toReal_mono hfin (eLpNorm_mono_real
      (continuous_coordinateDerivative_weakTestFunction ψ i).aestronglyMeasurable fun x => ?_)
    rw [Real.norm_eq_abs]
    exact PDE.abs_apply_le_vecEuclideanNorm (gradient ψ.toFun x) i
  have hV : 0 ≤ (volume U).toReal ^ (-(1 : ℝ) / d) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  unfold sobolevOneTestNorm
  calc (volume U).toReal ^ (-(1 : ℝ) / d) * (PDE.eLpMeanNormOn U q ψ.toFun).toReal +
        ∑ i : Fin d, (PDE.eLpMeanNormOn U q (coordinateDerivative i ψ.toFun)).toReal
      ≤ (volume U).toReal ^ (-(1 : ℝ) / d) * (((2 : ℝ) ^ d + 1) * (2 * R) * M) +
        ∑ _i : Fin d, M :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hV) (Finset.sum_le_sum fun i _ => h2 i)
    _ = boundedDivergenceRepresentationConstant d U R * M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          boundedDivergenceRepresentationConstant]
        ring

theorem boundedDivergenceRepresentationConstant_pos (hd : 0 < d) (U : Set (Vec d)) {R : ℝ}
    (hR : 0 ≤ R) : 0 < boundedDivergenceRepresentationConstant d U R :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by positivity)
    (mul_nonneg hR (Real.rpow_nonneg ENNReal.toReal_nonneg _))) (Nat.cast_pos.mpr hd)

/-- **The pairing at a fixed time.** For a smooth test `φ` of `U × J` and a vector field `F` at a
fixed time `t`: `|∫_U F · ∇ₓφ(·, t)| ≤ |U| ‖∇·F‖_{H̲⁻¹(U)} C ‖∇ₓφ(·, t)‖_{L̲²(U)}`. -/
theorem ofReal_abs_integral_slice_le (hd : 0 < d) {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) (z₀ : Vec d) {R : ℝ} (hR : 0 < R) (hUB : U ⊆ ball z₀ R) {J : Set ℝ}
    {φ : Vec d × ℝ → ℝ} (hφ : φ ∈ smoothParTests U J) (F : Vec d → Vec d) (t : ℝ) :
    ENNReal.ofReal |∫ x in U, dot (F x) (PDE.parSpaceGrad φ (x, t))| ≤
      volume U * negativeSobolevOneNorm 2 U (fun _ => 0) F *
        ENNReal.ofReal (boundedDivergenceRepresentationConstant d U R) *
          PDE.eLpMeanNormOn U 2 (fun x => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ (x, t))) := by
  have h2 : ENNReal.ofReal (2 / (2 - 1)) = 2 := by norm_num
  set ψ : Vec d → ℝ := fun x => φ (x, t) with hψdef
  have hψ : IsSpatialTest U ψ := isSpatialTest_slice hφ t
  have hgrad : ∀ x, gradient ψ x = PDE.parSpaceGrad φ (x, t) :=
    gradient_slice (hφ.1.differentiable (by simp)) t
  set G := PDE.eLpMeanNormOn U 2 (fun x => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ (x, t)))
    with hGdef
  set c := boundedDivergenceRepresentationConstant d U R with hcdef
  have hc : 0 < c := boundedDivergenceRepresentationConstant_pos hd U hR.le
  have hT : sobolevOneTestNorm 2 U ψ ≤ c * G.toReal := by
    have h := sobolevOneTestNorm_two_le_grad hd hU0 hUt z₀ hR hUB ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩
    have e : (fun x => PDE.vecEuclideanNorm (gradient ψ x)) =
        fun x => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ (x, t)) := funext fun x => by rw [hgrad]
    rw [e, h2] at h
    exact h
  have hvr : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hp : distributionPairing U (fun _ => 0) F ψ =
      (volume.real U)⁻¹ * -(∫ x in U, dot (F x) (PDE.parSpaceGrad φ (x, t))) := by
    rw [distributionPairing, setAverage_eq, smul_eq_mul, ← integral_neg]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [zero_mul, zero_sub, hgrad]
  have habs : |∫ x in U, dot (F x) (PDE.parSpaceGrad φ (x, t))| =
      volume.real U * |distributionPairing U (fun _ => 0) F ψ| := by
    rw [hp, abs_mul, abs_neg, abs_inv, abs_of_pos hvr, ← mul_assoc, mul_inv_cancel₀ hvr.ne',
      one_mul]
  by_cases hG0 : G = 0
  · have hgc : Continuous fun x => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ (x, t)) := by
      have e : (fun x => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ (x, t))) =
          fun x => PDE.vecEuclideanNorm (gradient ψ x) := funext fun x => by rw [hgrad]
      rw [e]
      exact PDE.continuous_vecEuclideanNorm.comp (continuous_pi fun i =>
        continuous_coordinateDerivative_weakTestFunction ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩ i)
    have hae : (fun x => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ (x, t))) =ᵐ[volume.restrict U]
        0 := by
      have h := (eLpNorm_eq_zero_iff two_ne_zero).mp hG0
      rw [PDE.normalizedVolumeOn] at h
      exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hUt)).mp h
    have hint : ∫ x in U, dot (F x) (PDE.parSpaceGrad φ (x, t)) = 0 := by
      refine integral_eq_zero_of_ae (hae.mono fun x hx => ?_)
      have h0 : PDE.parSpaceGrad φ (x, t) = 0 := PDE.vecEuclideanNorm_eq_zero_iff.mp hx
      simp [h0, dot]
    rw [hint, abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  · by_cases hN : negativeSobolevOneNorm 2 U (fun _ => 0) F = ⊤
    · rw [hN, ENNReal.mul_top hU0, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hc).ne',
        ENNReal.top_mul hG0]
      exact le_top
    · have hb := abs_distributionPairing_le (p := 2) ENNReal.toReal_nonneg
        (ENNReal.ofReal_toReal hN).ge hψ
      rw [h2] at hb
      calc ENNReal.ofReal |∫ x in U, dot (F x) (PDE.parSpaceGrad φ (x, t))|
          ≤ ENNReal.ofReal (volume.real U *
              ((negativeSobolevOneNorm 2 U (fun _ => 0) F).toReal * (c * G.toReal))) := by
            rw [habs]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (hb.trans (mul_le_mul_of_nonneg_left hT ENNReal.toReal_nonneg)) hvr.le)
        _ = volume U * negativeSobolevOneNorm 2 U (fun _ => 0) F * ENNReal.ofReal c *
              ENNReal.ofReal G.toReal := by
            rw [ENNReal.ofReal_mul hvr.le, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hN, measureReal_def,
              ENNReal.ofReal_toReal hUt]
            ring
        _ ≤ volume U * negativeSobolevOneNorm 2 U (fun _ => 0) F * ENNReal.ofReal c * G :=
            mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le zero_le

/-! ## Two elementary inequalities -/

/-- Young's inequality in `[0, ∞]`: `ab ≤ (λ/2) a² + (1/(2λ)) b²`. -/
theorem ennreal_mul_le_young (a b : ℝ≥0∞) {l : ℝ} (hl : 0 < l) :
    a * b ≤ ENNReal.ofReal (l / 2) * a ^ 2 + ENNReal.ofReal (1 / (2 * l)) * b ^ 2 := by
  have h1 : ENNReal.ofReal (l / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have h2 : ENNReal.ofReal (1 / (2 * l)) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rcases eq_or_ne a ⊤ with rfl | ha
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [ENNReal.top_mul hb, ENNReal.top_pow two_ne_zero, ENNReal.mul_top h1, top_add]
  rcases eq_or_ne b ⊤ with rfl | hb
  · rcases eq_or_ne a 0 with rfl | ha'
    · simp
    · rw [ENNReal.mul_top ha', ENNReal.top_pow two_ne_zero, ENNReal.mul_top h2, add_top]
  set x := a.toReal
  set y := b.toReal
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hy : 0 ≤ y := ENNReal.toReal_nonneg
  have key : x * y ≤ l / 2 * x ^ 2 + 1 / (2 * l) * y ^ 2 := by
    have e : l / 2 * x ^ 2 + 1 / (2 * l) * y ^ 2 - x * y = (l * x - y) ^ 2 / (2 * l) := by
      field_simp
      ring
    have : 0 ≤ (l * x - y) ^ 2 / (2 * l) := by positivity
    linarith
  rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_mul hx,
    ← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_pow hy, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

/-- If `X ≤ (λ/2) a² + (1/(2λ)) b²` for every `λ > 0`, then `X ≤ ab`. -/
theorem le_mul_of_forall_young {X a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ l : ℝ, 0 < l → X ≤ l / 2 * a ^ 2 + 1 / (2 * l) * b ^ 2) : X ≤ a * b := by
  by_contra hX
  push Not at hX
  have hX0 : 0 < X := lt_of_le_of_lt (mul_nonneg ha hb) hX
  rcases ha.lt_or_eq with ha' | rfl
  · rcases hb.lt_or_eq with hb' | rfl
    · have h1 := h (b / a) (div_pos hb' ha')
      have e : b / a / 2 * a ^ 2 + 1 / (2 * (b / a)) * b ^ 2 = a * b := by
        field_simp
        ring
      linarith
    · have h1 := h (X / (a ^ 2 + 1)) (by positivity)
      have e : X / (a ^ 2 + 1) / 2 * a ^ 2 ≤ X / 2 := by
        rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, add_zero] at h1
      linarith
  · have h1 := h ((b ^ 2 + 1) / X) (by positivity)
    have e : 1 / (2 * ((b ^ 2 + 1) / X)) * b ^ 2 ≤ X / 2 := by
      rw [show 1 / (2 * ((b ^ 2 + 1) / X)) * b ^ 2 = X * b ^ 2 / (2 * (b ^ 2 + 1)) by
        field_simp]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, mul_zero, zero_add] at h1
    linarith

/-- If `X ≤ K ((λ/2) a² + (1/(2λ)) b²)` for every `λ > 0` and `K ≥ 0`, then `X ≤ K ab`. -/
theorem le_const_mul_of_forall_young {X K a b : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ l : ℝ, 0 < l → X ≤ K * (l / 2 * a ^ 2 + 1 / (2 * l) * b ^ 2)) : X ≤ K * (a * b) := by
  rcases hK.lt_or_eq with hK' | rfl
  · have h1 := le_mul_of_forall_young (X := X / K) ha hb fun l hl => by
      rw [div_le_iff₀ hK']
      linarith [h l hl]
    rw [div_le_iff₀ hK'] at h1
    linarith
  · have h1 := h 1 one_pos
    rw [zero_mul] at h1 ⊢
    exact h1

/-- `‖f‖²_{L²(ν)} = ∫ |f|²`. -/
private theorem eLpNorm_two_sq {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : AEStronglyMeasurable f ν) : eLpNorm f 2 ν ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- A bounded set lies in a ball around the origin. -/
private theorem exists_subset_ball_zero_of_isBounded {U : Set (Vec d)}
    (hb : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 < R ∧ U ⊆ ball 0 R := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hb
  refine ⟨d * |r| + 1, by positivity, fun x hx => ?_⟩
  show euclideanNorm (x - 0) < _
  rw [sub_zero]
  calc euclideanNorm x ≤ ∑ j, |x j| := by
        rw [euclideanNorm, Real.sqrt_le_iff]
        refine ⟨Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
        have h := sum_sq_le_sq_sum_of_nonneg Finset.univ (fun j => |x j|) fun j _ => abs_nonneg _
        simp only [sq_abs] at h
        simpa [euclideanSq, dot, pow_two] using h
    _ ≤ ∑ _j : Fin d, |r| := Finset.sum_le_sum fun j _ => by
        have h1 := norm_le_pi_norm x j
        rw [Real.norm_eq_abs] at h1
        exact h1.trans ((hr x hx).trans (le_abs_self r))
    _ = d * |r| := by simp
    _ < d * |r| + 1 := lt_add_one _

theorem parSpaceGrad_add {φ ψ : Vec d × ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (z : Vec d × ℝ) :
    PDE.parSpaceGrad (φ + ψ) z = PDE.parSpaceGrad φ z + PDE.parSpaceGrad ψ z := by
  funext i
  simp [PDE.parSpaceGrad, fderiv_add (hφ z) (hψ z)]

theorem parSpaceGrad_smul {φ : Vec d × ℝ → ℝ} (hφ : Differentiable ℝ φ) (c : ℝ)
    (z : Vec d × ℝ) : PDE.parSpaceGrad (c • φ) z = c • PDE.parSpaceGrad φ z := by
  funext i
  simp [PDE.parSpaceGrad, fderiv_const_smul (hφ z) c]

theorem parTimeDeriv_add {φ ψ : Vec d × ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (z : Vec d × ℝ) :
    PDE.parTimeDeriv (φ + ψ) z = PDE.parTimeDeriv φ z + PDE.parTimeDeriv ψ z := by
  simp [PDE.parTimeDeriv, fderiv_add (hφ z) (hψ z)]

theorem parTimeDeriv_smul {φ : Vec d × ℝ → ℝ} (hφ : Differentiable ℝ φ) (c : ℝ)
    (z : Vec d × ℝ) : PDE.parTimeDeriv (c • φ) z = c * PDE.parTimeDeriv φ z := by
  simp [PDE.parTimeDeriv, fderiv_const_smul (hφ z) c]

private theorem dot_add_right_rr (a b c : Vec d) : dot a (b + c) = dot a b + dot a c := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot_smul_right_rr (a b : Vec d) (c : ℝ) : dot a (c • b) = c * dot a b := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem dot_add_left_rr (a b c : Vec d) : dot (a + b) c = dot a c + dot b c := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem dot_neg_left_rr (a b : Vec d) : dot (-a) b = -dot a b := by
  simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- A smooth test of `U × J` vanishes when its spatial gradient vanishes on `U × J`. -/
theorem eq_zero_of_parSpaceGrad_eqOn (hd : 0 < d) {U : Set (Vec d)} {J : Set ℝ}
    {φ : Vec d × ℝ → ℝ} (hφ : φ ∈ smoothParTests U J)
    (h0 : EqOn (PDE.parSpaceGrad φ) 0 (U ×ˢ J)) : φ = 0 := by
  have hdiff : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hD : ∀ p : Vec d × ℝ, ∀ w : Vec d, fderiv ℝ φ p (w, 0) = 0 := by
    intro p w
    by_cases hp : p ∈ U ×ˢ J
    · have hw : (w, (0 : ℝ)) = ∑ i, w i • ((PDE.basisVec i : Vec d), (0 : ℝ)) := by
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sum, Prod.smul_fst]
          funext j
          simp [PDE.basisVec, Pi.single_apply, Finset.sum_apply]
        · simp [Prod.snd_sum]
      rw [hw, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul]
      have := congrFun (h0 hp) i
      simp only [Pi.zero_apply] at this
      change w i • PDE.parSpaceGrad φ p i = 0
      rw [this, smul_zero]
    · rw [fderiv_of_notMem_tsupport ℝ (fun h => hp (hφ.2.2 h))]
      rfl
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hφ.2.1.isCompact.isBounded
  funext ⟨x, t⟩
  have hslice : Differentiable ℝ (fun y : Vec d => φ (y, t)) :=
    hdiff.comp (differentiable_id.prodMk (differentiable_const t))
  have hconst := is_const_of_fderiv_eq_zero hslice (fun y => by
    ext w
    rw [fderiv_spaceSlice_apply hdiff y t w, hD]
    rfl) x (fun _ => |r| + 1)
  rw [hconst]
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have h1 := hr _ hmem
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h2 : ‖(fun _ : Fin d => |r| + 1)‖ ≤ ‖((fun _ : Fin d => |r| + 1), t)‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  rw [pi_norm_const, Real.norm_of_nonneg (by positivity)] at h2
  linarith [le_abs_self r]

/-! ## The space-time Riesz representation -/

/-- **The `L²` representative of the residual** (the statement): for an open bounded `U`, there is
`C` such that whenever `v, Φ ∈ L²(U × I)` and `‖∂ₜv - ∇·Φ‖_{L̲²(I; H̲⁻¹(U))} < ∞`, the residual is
`∇·F` for a field `F ∈ L²(U × I)` with `‖F‖_{L̲²(U × I)} ≤ C ‖∂ₜv - ∇·Φ‖_{L̲²(I; H̲⁻¹(U))}`. -/
def parabolicResidualNorm_l2Representative_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ t₀ t₁ : ℝ, t₀ < t₁ →
  ∀ (v : Vec d × ℝ → ℝ) (Φ : Vec d × ℝ → Vec d),
    MemLp v 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)) →
    (∀ i, MemLp (fun z => Φ z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) →
    parabolicResidualNorm U (Ioo t₀ t₁) v Φ ≠ ⊤ →
    ∃ F : Vec d × ℝ → Vec d,
      (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁))) ∧
      HasTimeDerivativeDivergence U (Ioo t₀ t₁) v (fun z => Φ z + F z) ∧
      ENNReal.ofReal (vectorRms volume (U ×ˢ Ioo t₀ t₁) F) ≤
        ENNReal.ofReal C * parabolicResidualNorm U (Ioo t₀ t₁) v Φ

theorem continuous_parSpaceGrad {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (PDE.parSpaceGrad φ) :=
  continuous_pi fun _ => (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_parSpaceGrad {φ : Vec d × ℝ → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (PDE.parSpaceGrad φ) := by
  have h := (hφ.fderiv (𝕜 := ℝ)).comp_left
    (g := fun L : Vec d × ℝ →L[ℝ] ℝ => fun i => L (PDE.basisVec i, 0)) (by funext i; rfl)
  exact h

/-- The integrand of the weak equation against a `C¹` test with compact support is integrable. -/
theorem integrableOn_parWeakIntegrand_of_hasCompactSupport {S : Set (Vec d × ℝ)}
    {v : Vec d × ℝ → ℝ} {G : Vec d × ℝ → Vec d} (hv : IntegrableOn v S)
    (hG : ∀ i, IntegrableOn (fun z => G z i) S) {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) :
    IntegrableOn (fun z => -(v z * PDE.parTimeDeriv ψ z) + dot (G z) (PDE.parSpaceGrad ψ z)) S := by
  obtain ⟨M, hM⟩ := (hψ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  have hc' : ∀ w, Continuous fun z => fderiv ℝ ψ z w := fun w =>
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hb : ∀ w z, ‖fderiv ℝ ψ z w‖ ≤ M * ‖w‖ := fun w z =>
    ((fderiv ℝ ψ z).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hM z) (norm_nonneg w))
  refine Integrable.add (Integrable.neg ?_) ?_
  · exact (hv.bdd_mul (hc' _).aestronglyMeasurable (Eventually.of_forall (hb _))).congr
      (Eventually.of_forall fun z => mul_comm _ _)
  · have h : IntegrableOn (fun z => ∑ i, G z i * PDE.parSpaceGrad ψ z i) S :=
      integrable_finsetSum _ fun i _ =>
        ((hG i).bdd_mul (hc' _).aestronglyMeasurable (Eventually.of_forall (hb _))).congr
          (Eventually.of_forall fun z => mul_comm _ _)
    exact h

theorem integrableOn_dot_parSpaceGrad {S : Set (Vec d × ℝ)} {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, IntegrableOn (fun z => G z i) S) {ψ : Vec d × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) : IntegrableOn (fun z => dot (G z) (PDE.parSpaceGrad ψ z)) S := by
  have h := integrableOn_parWeakIntegrand_of_hasCompactSupport (v := 0) (integrableOn_zero) hG hψ hc
  refine h.congr (Eventually.of_forall fun z => ?_)
  simp

/-- **The pairing on `U × (t₀, t₁)` with a field of finite `L²(I; H⁻¹(U))` norm**, for every
`λ > 0`: `|∫ F · ∇ₓφ| ≤ |U| C (λ/2 |I| ‖∇·F‖² + 1/(2λ) |I| ‖∇ₓφ‖²_{L̲²(U × I)})`. It is the
pairing at each time (`ofReal_abs_integral_slice_le`), integrated in time with Young's inequality;
no measurability in time of the `H⁻¹(U)` norm is used. -/
theorem ofReal_abs_integral_dot_le (hd : 0 < d) {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) (z₀ : Vec d) {R : ℝ} (hR : 0 < R) (hUB : U ⊆ ball z₀ R) {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) {φ : Vec d × ℝ → ℝ} (hφ : φ ∈ smoothParTests U (Ioo t₀ t₁))
    {F : Vec d × ℝ → Vec d}
    (hF : IntegrableOn (fun z => dot (F z) (PDE.parSpaceGrad φ z)) (U ×ˢ Ioo t₀ t₁)) {l : ℝ}
    (hl : 0 < l) :
    ENNReal.ofReal |∫ z in U ×ˢ Ioo t₀ t₁, dot (F z) (PDE.parSpaceGrad φ z)| ≤
      volume U * ENNReal.ofReal (boundedDivergenceRepresentationConstant d U R) *
        (ENNReal.ofReal (l / 2) * (volume (Ioo t₀ t₁) *
            timeNegativeSobolevNorm (Ioo t₀ t₁) U F ^ 2) +
          ENNReal.ofReal (1 / (2 * l)) * (volume (Ioo t₀ t₁) *
            eLpNorm (fun z => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ z)) 2
              ((volume (U ×ˢ Ioo t₀ t₁))⁻¹ • volume.restrict (U ×ˢ Ioo t₀ t₁)) ^ 2)) := by
  set I := Ioo t₀ t₁ with hIdef
  set c := boundedDivergenceRepresentationConstant d U R with hcdef
  have hI0 : volume I ≠ 0 := by
    rw [hIdef, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne'
  have hIt : volume I ≠ ⊤ := by
    rw [hIdef, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hprod : volume.restrict (U ×ˢ I) = (volume.restrict U).prod (volume.restrict I) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hVvol : volume (U ×ˢ I) = volume U * volume I := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
  set h : Vec d × ℝ → ℝ := fun z => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ z) with hhdef
  have hhc : Continuous h :=
    PDE.continuous_vecEuclideanNorm.comp
      (continuous_parSpaceGrad (hφ.1.of_le (by exact_mod_cast le_top)))
  set N : ℝ → ℝ≥0∞ := fun t => negativeSobolevOneNorm 2 U (fun _ => 0) (fun x => F (x, t))
    with hNdef
  set G : ℝ → ℝ≥0∞ := fun t => PDE.eLpMeanNormOn U 2 (fun x => h (x, t)) with hGdef
  -- the square of the slice norm, as a lower integral in space
  have hG2 : ∀ t, G t ^ 2 = (volume U)⁻¹ * ∫⁻ x in U, ‖h (x, t)‖ₑ ^ 2 := by
    intro t
    rw [hGdef]
    simp only [PDE.eLpMeanNormOn]
    rw [eLpNorm_two_sq (f := fun x => h (x, t))
        (hhc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable,
      PDE.normalizedVolumeOn, lintegral_smul_measure]
    rfl
  have hGm : Measurable fun t => G t ^ 2 := by
    simp only [hG2]
    refine Measurable.const_mul ?_ _
    have hm : Measurable fun p : ℝ × Vec d => ‖h (p.2, p.1)‖ₑ ^ 2 :=
      (hhc.comp (continuous_snd.prodMk continuous_fst)).measurable.enorm.pow_const 2
    exact hm.lintegral_prod_right'
  -- Fubini
  have hfub : ∫ z in U ×ˢ I, dot (F z) (PDE.parSpaceGrad φ z) =
      ∫ t in I, ∫ x in U, dot (F (x, t)) (PDE.parSpaceGrad φ (x, t)) := by
    rw [hprod]
    exact integral_prod_symm _ (by rw [← hprod]; exact hF)
  have hlint : ∫⁻ t in I, N t ^ 2 = volume I * timeNegativeSobolevNorm I U F ^ 2 := by
    rw [timeNegativeSobolevNorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one, ← mul_assoc,
      ENNReal.mul_inv_cancel hI0 hIt, one_mul]
  have hlintG : ∫⁻ t in I, G t ^ 2 = volume I *
      eLpNorm h 2 ((volume (U ×ˢ I))⁻¹ • volume.restrict (U ×ˢ I)) ^ 2 := by
    rw [eLpNorm_two_sq hhc.aestronglyMeasurable, lintegral_smul_measure]
    simp only [hG2]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hU0), hprod,
      lintegral_prod_symm (fun z => ‖h z‖ₑ ^ 2) (hhc.measurable.enorm.pow_const 2).aemeasurable, hVvol,
      ENNReal.mul_inv (Or.inl hU0) (Or.inl hUt), smul_eq_mul]
    calc (volume U)⁻¹ * ∫⁻ t in I, ∫⁻ x in U, ‖h (x, t)‖ₑ ^ 2 =
        (volume I * (volume I)⁻¹) * ((volume U)⁻¹ * ∫⁻ t in I, ∫⁻ x in U, ‖h (x, t)‖ₑ ^ 2) := by
          rw [ENNReal.mul_inv_cancel hI0 hIt, one_mul]
      _ = _ := by ring
  have hc : 0 < c := boundedDivergenceRepresentationConstant_pos hd U hR.le
  calc ENNReal.ofReal |∫ z in U ×ˢ I, dot (F z) (PDE.parSpaceGrad φ z)|
      = ‖∫ t in I, ∫ x in U, dot (F (x, t)) (PDE.parSpaceGrad φ (x, t))‖ₑ := by
        rw [hfub, Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ t in I, ‖∫ x in U, dot (F (x, t)) (PDE.parSpaceGrad φ (x, t))‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ t in I, volume U * N t * ENNReal.ofReal c * G t := by
        refine lintegral_mono fun t => ?_
        rw [Real.enorm_eq_ofReal_abs]
        exact ofReal_abs_integral_slice_le hd hU0 hUt z₀ hR hUB hφ (fun x => F (x, t)) t
    _ ≤ ∫⁻ t in I, volume U * ENNReal.ofReal c *
          (ENNReal.ofReal (l / 2) * N t ^ 2 + ENNReal.ofReal (1 / (2 * l)) * G t ^ 2) := by
        refine lintegral_mono fun t => ?_
        calc volume U * N t * ENNReal.ofReal c * G t =
            volume U * ENNReal.ofReal c * (N t * G t) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (ennreal_mul_le_young _ _ hl) zero_le
    _ = volume U * ENNReal.ofReal c *
          (ENNReal.ofReal (l / 2) * (∫⁻ t in I, N t ^ 2) +
            ENNReal.ofReal (1 / (2 * l)) * ∫⁻ t in I, G t ^ 2) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hUt ENNReal.ofReal_ne_top),
          lintegral_add_right _ (hGm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = _ := by rw [hlint, hlintG]


/-- Reading a bound of the shape of `ofReal_abs_integral_dot_le` in the reals. -/
theorem le_of_ofReal_le_young_shape {X u k s T a l₁ l₂ : ℝ} (hu : 0 ≤ u) (hk : 0 ≤ k)
    (hs : 0 ≤ s) (hT : 0 ≤ T) (ha : 0 ≤ a) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (h : ENNReal.ofReal X ≤ ENNReal.ofReal u * ENNReal.ofReal k *
      (ENNReal.ofReal l₁ * (ENNReal.ofReal s * ENNReal.ofReal T ^ 2) +
        ENNReal.ofReal l₂ * (ENNReal.ofReal s * ENNReal.ofReal a ^ 2))) :
    X ≤ u * k * (l₁ * (s * T ^ 2) + l₂ * (s * a ^ 2)) := by
  rw [← ENNReal.ofReal_pow hT, ← ENNReal.ofReal_pow ha, ← ENNReal.ofReal_mul hs,
    ← ENNReal.ofReal_mul hs, ← ENNReal.ofReal_mul hl₁, ← ENNReal.ofReal_mul hl₂,
    ← ENNReal.ofReal_add (mul_nonneg hl₁ (mul_nonneg hs (sq_nonneg T)))
      (mul_nonneg hl₂ (mul_nonneg hs (sq_nonneg a))),
    ← ENNReal.ofReal_mul hu, ← ENNReal.ofReal_mul (mul_nonneg hu hk)] at h
  rcases ENNReal.ofReal_le_ofReal_iff'.mp h with h | h
  · exact h
  · exact h.trans (by positivity)

/-- **The `L²` representative of the residual** (AKM 19333-19335). For an open bounded `U`, there
is `C` such that whenever `v, Φ ∈ L²(U × I)`, `I = (t₀, t₁)`, and `‖∂ₜv - ∇·Φ‖_{L̲²(I; H̲⁻¹(U))}` is
finite, the residual is `∇·F` for a field `F ∈ L²(U × I)` with
`‖F‖_{L̲²(U × I)} ≤ C ‖∂ₜv - ∇·Φ‖_{L̲²(I; H̲⁻¹(U))}`.

Filled gap: the pairing of AKM 19333-19335 for the library's residual norm (an infimum over fields).
The print pairs `z ∈ L²(I; H¹₀(U))` with the residual in `L²(I; H⁻¹(U))` directly; with the norm
an infimum over admissible fields `F₀`, the pairing is the functional
`L φ = ⨍_{U × I} (v ∂ₜφ - Φ · ∇ₓφ)` on the smooth tests, which equals `⨍ F₀ · ∇ₓφ` for every
admissible `F₀`. At each time the `H⁻¹(U)` bound and the Poincaré inequality give
`|∫_U F₀ · ∇ₓφ| ≤ |U| ‖∇·F₀(t)‖ C ‖∇ₓφ(t)‖`, and Young's inequality in time (with the lower
integral, so no measurability in time is needed) gives
`|L φ| ≤ C ‖∇·F₀‖_{L̲²(I; H̲⁻¹(U))} ‖∇ₓφ‖_{L̲²(U × I)}`. The Riesz representation of `L` on the
closure of the gradients in `L²(U × I)` (`PDE.exists_nativeLp_density_through_injective`) gives
`F`, and the weak equation for the smooth tests extends to the `C¹` tests
(`hasTimeDerivativeDivergence_of_smooth`). For `d = 0` or `|U| = 0` an admissible field itself
serves. The constant is `C = 2 (2^d + 1) R |U|^{-1/d} + d + 1` for `U ⊆ B_R(0)`. -/
theorem parabolicResidualNorm_l2Representative :
    parabolicResidualNorm_l2Representative_statement := by
  intro d U hUo hUb
  obtain ⟨R, hR, hUB⟩ := exists_subset_ball_zero_of_isBounded hUb
  obtain ⟨c, hcdef⟩ : ∃ c, c = boundedDivergenceRepresentationConstant d U R := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    exact boundedDivergenceRepresentationConstant_nonneg d U hR.le
  refine ⟨c + 1, by linarith, fun t₀ t₁ ht v Φ hv hΦ hfin => ?_⟩
  have hUt : volume U ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hUB)
    rw [ball_eq_euclideanBall 0 hR]
    exact PDE.volume_euclideanBall_ne_top 0 hR.le
  have hI0 : volume (Ioo t₀ t₁) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne'
  have hIt : volume (Ioo t₀ t₁) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hVvol : volume (U ×ˢ Ioo t₀ t₁) = volume U * volume (Ioo t₀ t₁) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
  have hVt : volume (U ×ˢ Ioo t₀ t₁) ≠ ⊤ := by
    rw [hVvol]
    exact ENNReal.mul_ne_top hUt hIt
  have : IsFiniteMeasure (volume.restrict (U ×ˢ Ioo t₀ t₁)) := isFiniteMeasure_restrict.mpr hVt
  have hadm : ∀ r : ℝ≥0∞, parabolicResidualNorm U (Ioo t₀ t₁) v Φ < r →
      ∃ F₀ : Vec d × ℝ → Vec d,
        HasTimeDerivativeDivergence U (Ioo t₀ t₁) v (fun z => Φ z + F₀ z) ∧
          timeNegativeSobolevNorm (Ioo t₀ t₁) U F₀ < r := by
    intro r hr
    obtain ⟨F₀, hF₀⟩ := iInf_lt_iff.mp hr
    obtain ⟨h1, h2⟩ := iInf_lt_iff.mp hF₀
    exact ⟨F₀, h1, h2⟩
  by_cases hdeg : d = 0 ∨ volume U = 0
  · obtain ⟨F₀, hF₀, -⟩ := hadm ⊤ (lt_top_iff_ne_top.mpr hfin)
    refine ⟨F₀, fun i => ?_, hF₀, ?_⟩
    · rcases hdeg with hd | hU0
      · subst hd
        exact i.elim0
      · have hV0 : volume (U ×ˢ Ioo t₀ t₁) = 0 := by rw [hVvol, hU0, zero_mul]
        rw [Measure.restrict_eq_zero.mpr hV0]
        exact memLp_measure_zero
    · have hrms : vectorRms volume (U ×ˢ Ioo t₀ t₁) F₀ = 0 := by
        rcases hdeg with hd | hU0
        · subst hd
          simp [vectorRms, euclideanSq, dot]
        · have hV0 : volume (U ×ˢ Ioo t₀ t₁) = 0 := by rw [hVvol, hU0, zero_mul]
          have h0 : volume.restrict (U ×ˢ Ioo t₀ t₁) = 0 := Measure.restrict_eq_zero.mpr hV0
          simp [vectorRms, h0]
      rw [hrms, ENNReal.ofReal_zero]
      exact zero_le
  push Not at hdeg
  obtain ⟨hd0, hU0⟩ := hdeg
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hV0 : volume (U ×ˢ Ioo t₀ t₁) ≠ 0 := by
    rw [hVvol]
    exact mul_ne_zero hU0 hI0
  have hVr : 0 < volume.real (U ×ˢ Ioo t₀ t₁) := ENNReal.toReal_pos hV0 hVt
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (Vec d × ℝ),
      μ = (volume (U ×ˢ Ioo t₀ t₁))⁻¹ • volume.restrict (U ×ˢ Ioo t₀ t₁) := ⟨_, rfl⟩
  have : IsProbabilityMeasure μ :=
    ⟨by rw [hμ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hV0 hVt]⟩
  have hrestrict : volume.restrict (U ×ˢ Ioo t₀ t₁) = volume (U ×ˢ Ioo t₀ t₁) • μ := by
    rw [hμ, smul_smul, ENNReal.mul_inv_cancel hV0 hVt, one_smul]
  have hq2 : ENNReal.ofReal (2 / (2 - 1)) = 2 := by
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num]
    exact ENNReal.ofReal_ofNat 2
  have hp2 : ENNReal.ofReal 2 = 2 := ENNReal.ofReal_ofNat 2
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by rw [hp2]; exact one_le_two⟩
  have : Fact (1 ≤ ENNReal.ofReal (2 / (2 - 1))) := ⟨by rw [hq2]; exact one_le_two⟩
  -- the smooth tests and the gradient map
  have hc1 : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁), ContDiff ℝ 1 φ.1 := fun φ =>
    φ.2.1.of_le (by exact_mod_cast le_top)
  have hcs : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁), HasCompactSupport φ.1 :=
    fun φ => φ.2.2.1
  have hdiff : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁), Differentiable ℝ φ.1 :=
    fun φ => φ.2.1.differentiable (by simp)
  have hgc : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁),
      Continuous (PDE.parSpaceGrad φ.1) := fun φ =>
    continuous_parSpaceGrad (hc1 φ)
  have hhc : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁), Continuous fun z => PDE.vecEuclideanNorm
      (PDE.parSpaceGrad φ.1 z) := fun φ =>
    PDE.continuous_vecEuclideanNorm.comp (hgc φ)
  have hmem : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁),
      MemLp (fun z => (PDE.parSpaceGrad φ.1 z).toHilbertVec)
        (ENNReal.ofReal (2 / (2 - 1))) μ := by
    intro φ
    have hcont : Continuous fun z =>
        (PDE.parSpaceGrad φ.1 z).toHilbertVec :=
      Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d => ℝ)) (hgc φ)
    have hsupp : HasCompactSupport fun z =>
        (PDE.parSpaceGrad φ.1 z).toHilbertVec :=
      (hasCompactSupport_parSpaceGrad (hcs φ)).comp_left (g := PDE.Vec.toHilbertVec) rfl
    rw [hμ]
    exact ((hcont.memLp_of_hasCompactSupport hsupp).restrict _).smul_measure
      (ENNReal.inv_ne_top.mpr hV0)
  have heqn : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁),
      eLpNorm (fun z => (PDE.parSpaceGrad φ.1 z).toHilbertVec)
        (ENNReal.ofReal (2 / (2 - 1))) μ =
      eLpNorm (fun z => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ.1 z)) 2 μ := by
    intro φ
    rw [hq2]
    refine eLpNorm_congr_norm_ae
      (Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin d => ℝ))
        (hgc φ)).aestronglyMeasurable (hhc φ).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [← PDE.Vec.vecEuclideanNorm_eq_norm_toHilbertVec, Real.norm_of_nonneg
      (show 0 ≤ PDE.vecEuclideanNorm (PDE.parSpaceGrad φ.1 z) from
        Real.sqrt_nonneg _)]
  let A : SmoothParTestSpace U (Ioo t₀ t₁) →ₗ[ℝ]
      Lp (PDE.HilbertVec d) (ENNReal.ofReal (2 / (2 - 1))) μ :=
    { toFun := fun φ => (hmem φ).toLp _
      map_add' := fun φ ψ => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
        ext i
        change PDE.parSpaceGrad (φ.1 + ψ.1) z i =
          PDE.parSpaceGrad φ.1 z i + PDE.parSpaceGrad ψ.1 z i
        rw [parSpaceGrad_add (hdiff φ) (hdiff ψ)]
        rfl
      map_smul' := fun a φ => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
        ext i
        change PDE.parSpaceGrad (a • φ.1) z i =
          a * PDE.parSpaceGrad φ.1 z i
        rw [parSpaceGrad_smul (hdiff φ)]
        rfl }
  have hnormA : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁), ‖A φ‖ =
      (eLpNorm (fun z => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ.1 z)) 2
        μ).toReal := by
    intro φ
    change ‖(hmem φ).toLp _‖ = _
    rw [Lp.norm_toLp, heqn]
  have hfinA : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁),
      eLpNorm (fun z => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ.1 z)) 2 μ ≠ ⊤ := by
    intro φ
    rw [← heqn φ]
    exact (hmem φ).eLpNorm_ne_top
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).mpr fun φ hφ => ?_
    have h0 : eLpNorm (fun z => PDE.vecEuclideanNorm
        (PDE.parSpaceGrad φ.1 z)) 2 μ = 0 := by
      have h := congrArg norm hφ
      rw [norm_zero, hnormA φ] at h
      exact ((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right (hfinA φ)
    have hae := (eLpNorm_eq_zero_iff two_ne_zero).mp h0
    have hae' : (fun z => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ.1 z))
        =ᵐ[volume.restrict (U ×ˢ Ioo t₀ t₁)] 0 := by
      rw [hrestrict]
      exact Measure.ae_smul_measure hae _
    have heq := Measure.eqOn_open_of_ae_eq hae' (hUo.prod isOpen_Ioo) (hhc φ).continuousOn
      (continuousOn_const : ContinuousOn (fun _ : Vec d × ℝ => (0 : ℝ)) (U ×ˢ Ioo t₀ t₁))
    have hφ0 := eq_zero_of_parSpaceGrad_eqOn hd φ.2 fun z hz => by
      have h1 := heq hz
      simp only [Pi.zero_apply] at h1 ⊢
      exact PDE.vecEuclideanNorm_eq_zero_iff.mp h1
    exact Subtype.ext hφ0
  -- the functional
  have hvi : IntegrableOn v (U ×ˢ Ioo t₀ t₁) := hv.integrable one_le_two
  have hΦi : ∀ i, IntegrableOn (fun z => Φ z i) (U ×ˢ Ioo t₀ t₁) := fun i =>
    (hΦ i).integrable one_le_two
  have hint : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁),
      IntegrableOn (fun z => -(v z * PDE.parTimeDeriv φ.1 z) +
        dot (Φ z) (PDE.parSpaceGrad φ.1 z)) (U ×ˢ Ioo t₀ t₁) := fun φ =>
    integrableOn_parWeakIntegrand_of_hasCompactSupport hvi hΦi (hc1 φ) (hcs φ)
  let L₀ : SmoothParTestSpace U (Ioo t₀ t₁) →ₗ[ℝ] ℝ :=
    { toFun := fun φ => (volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ * ∫ z in U ×ˢ Ioo t₀ t₁,
        (-(v z * PDE.parTimeDeriv φ.1 z) +
          dot (Φ z) (PDE.parSpaceGrad φ.1 z))
      map_add' := fun φ ψ => by
        rw [← mul_add, ← integral_add (hint φ) (hint ψ)]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        change -(v z * PDE.parTimeDeriv (φ.1 + ψ.1) z) +
            dot (Φ z) (PDE.parSpaceGrad (φ.1 + ψ.1) z) = _
        beta_reduce
        rw [parTimeDeriv_add (hdiff φ) (hdiff ψ), parSpaceGrad_add (hdiff φ) (hdiff ψ),
          dot_add_right_rr]
        ring
      map_smul' := fun a φ => by
        rw [RingHom.id_apply, smul_eq_mul, mul_left_comm]
        congr 1
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        change -(v z * PDE.parTimeDeriv (a • φ.1) z) +
            dot (Φ z) (PDE.parSpaceGrad (a • φ.1) z) = _
        beta_reduce
        rw [parTimeDeriv_smul (hdiff φ), parSpaceGrad_smul (hdiff φ), dot_smul_right_rr]
        ring }
  have hL₀ : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁), L₀ φ = (volume.real (U ×ˢ Ioo t₀ t₁))⁻¹ *
      ∫ z in U ×ˢ Ioo t₀ t₁, (-(v z * PDE.parTimeDeriv φ.1 z) +
        dot (Φ z) (PDE.parSpaceGrad φ.1 z)) := fun φ => rfl
  -- a smooth test as a test of the weak equation
  have hint' : interior (Ioo t₀ t₁) = Ioo t₀ t₁ := interior_Ioo
  have toTest : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁), ∃ ψ : PDE.ParTestFunction U
      (interior (Ioo t₀ t₁)), ψ.toFun = φ.1 := fun φ =>
    ⟨⟨φ.1, hc1 φ, hcs φ, by rw [hint']; exact φ.2.2.2⟩, rfl⟩
  -- the pairing with an admissible field
  have hpair : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁), ∀ F₀ : Vec d × ℝ → Vec d,
      HasTimeDerivativeDivergence U (Ioo t₀ t₁) v (fun z => Φ z + F₀ z) →
      IntegrableOn (fun z => dot (F₀ z) (PDE.parSpaceGrad φ.1 z))
        (U ×ˢ Ioo t₀ t₁) ∧
      ∫ z in U ×ˢ Ioo t₀ t₁, (-(v z * PDE.parTimeDeriv φ.1 z) +
          dot (Φ z) (PDE.parSpaceGrad φ.1 z)) =
        -∫ z in U ×ˢ Ioo t₀ t₁, dot (F₀ z) (PDE.parSpaceGrad φ.1 z) := by
    intro φ F₀ hF₀
    obtain ⟨ψ, hψ⟩ := toTest φ
    obtain ⟨hi, h0⟩ := hF₀ ψ
    rw [hψ] at hi h0
    have hFi : IntegrableOn (fun z => dot (F₀ z) (PDE.parSpaceGrad φ.1 z))
        (U ×ˢ Ioo t₀ t₁) :=
      (Integrable.sub hi (hint φ)).congr (Eventually.of_forall fun z => by
        simp only [Pi.sub_apply, dot_add_left_rr]
        ring)
    refine ⟨hFi, ?_⟩
    have h1 : ∫ z in U ×ˢ Ioo t₀ t₁, (-(v z * PDE.parTimeDeriv φ.1 z) +
          dot (Φ z + F₀ z) (PDE.parSpaceGrad φ.1 z)) =
        (∫ z in U ×ˢ Ioo t₀ t₁, (-(v z * PDE.parTimeDeriv φ.1 z) +
          dot (Φ z) (PDE.parSpaceGrad φ.1 z))) +
        ∫ z in U ×ˢ Ioo t₀ t₁, dot (F₀ z) (PDE.parSpaceGrad φ.1 z) := by
      rw [← integral_add (hint φ) hFi]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [dot_add_left_rr]
      ring
    have h0' : ∫ z in U ×ˢ Ioo t₀ t₁, (-(v z * PDE.parTimeDeriv φ.1 z) +
        dot (Φ z + F₀ z) (PDE.parSpaceGrad φ.1 z)) = 0 := h0
    linarith
  -- the bound by one admissible field
  have hone : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁), ∀ F₀ : Vec d × ℝ → Vec d,
      HasTimeDerivativeDivergence U (Ioo t₀ t₁) v (fun z => Φ z + F₀ z) →
      timeNegativeSobolevNorm (Ioo t₀ t₁) U F₀ ≠ ⊤ →
      |L₀ φ| ≤ c * ((timeNegativeSobolevNorm (Ioo t₀ t₁) U F₀).toReal * ‖A φ‖) := by
    intro φ F₀ hF₀ hT
    obtain ⟨hFi, hrep⟩ := hpair φ F₀ hF₀
    have ha0 : 0 ≤ ‖A φ‖ := norm_nonneg _
    have hTa : eLpNorm (fun z => PDE.vecEuclideanNorm (PDE.parSpaceGrad φ.1 z))
        2 μ = ENNReal.ofReal ‖A φ‖ := by
      rw [hnormA φ, ENNReal.ofReal_toReal (hfinA φ)]
    have hlen : volume (Ioo t₀ t₁) = ENNReal.ofReal (t₁ - t₀) := Real.volume_Ioo
    have hUr : volume U = ENNReal.ofReal (volume.real U) := by
      rw [measureReal_def, ENNReal.ofReal_toReal hUt]
    have hTr : timeNegativeSobolevNorm (Ioo t₀ t₁) U F₀ =
        ENNReal.ofReal (timeNegativeSobolevNorm (Ioo t₀ t₁) U F₀).toReal :=
      (ENNReal.ofReal_toReal hT).symm
    have hl0 : 0 ≤ t₁ - t₀ := (sub_pos.mpr ht).le
    have hX : |∫ z in U ×ˢ Ioo t₀ t₁, dot (F₀ z) (PDE.parSpaceGrad φ.1 z)| ≤
        volume.real U * c * (t₁ - t₀) *
          ((timeNegativeSobolevNorm (Ioo t₀ t₁) U F₀).toReal * ‖A φ‖) := by
      refine le_const_mul_of_forall_young (mul_nonneg (mul_nonneg measureReal_nonneg hc0) hl0)
        ENNReal.toReal_nonneg ha0 fun l hl => ?_
      have h := ofReal_abs_integral_dot_le hd hU0 hUt 0 hR hUB ht φ.2 hFi hl
      rw [← hμ, hTa, hlen, hUr, hTr, ← hcdef] at h
      have h' := le_of_ofReal_le_young_shape measureReal_nonneg hc0 hl0 ENNReal.toReal_nonneg ha0
        (by positivity) (by positivity) h
      calc _ ≤ _ := h'
        _ = _ := by ring
    have hVr' : volume.real (U ×ˢ Ioo t₀ t₁) = volume.real U * (t₁ - t₀) := by
      rw [measureReal_def, hVvol, ENNReal.toReal_mul, hlen, ENNReal.toReal_ofReal hl0,
        measureReal_def]
    rw [hL₀, abs_mul, abs_inv, abs_of_pos hVr, hrep, abs_neg, inv_mul_le_iff₀ hVr, hVr']
    calc _ ≤ _ := hX
      _ = _ := by ring
  -- the bound by the residual norm
  have hNr0 : 0 ≤ (parabolicResidualNorm U (Ioo t₀ t₁) v Φ).toReal := ENNReal.toReal_nonneg
  have hbound₀ : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁),
      |L₀ φ| ≤ c * (parabolicResidualNorm U (Ioo t₀ t₁) v Φ).toReal * ‖A φ‖ := by
    intro φ
    have hK0 : 0 ≤ c * ‖A φ‖ := mul_nonneg hc0 (norm_nonneg _)
    have key : ∀ ε : ℝ, 0 < ε → |L₀ φ| ≤ c * ‖A φ‖ *
        (parabolicResidualNorm U (Ioo t₀ t₁) v Φ).toReal + c * ‖A φ‖ * ε := by
      intro ε hε
      have hlt : parabolicResidualNorm U (Ioo t₀ t₁) v Φ <
          ENNReal.ofReal ((parabolicResidualNorm U (Ioo t₀ t₁) v Φ).toReal + ε) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      obtain ⟨F₀, hF₀, hT⟩ := hadm _ hlt
      have hTle : (timeNegativeSobolevNorm (Ioo t₀ t₁) U F₀).toReal ≤
          (parabolicResidualNorm U (Ioo t₀ t₁) v Φ).toReal + ε :=
        ENNReal.toReal_le_of_le_ofReal (by linarith) hT.le
      calc |L₀ φ| ≤ c * ((timeNegativeSobolevNorm (Ioo t₀ t₁) U F₀).toReal * ‖A φ‖) :=
            hone φ F₀ hF₀ (ne_top_of_lt hT)
        _ ≤ c * (((parabolicResidualNorm U (Ioo t₀ t₁) v Φ).toReal + ε) * ‖A φ‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTle (norm_nonneg _)) hc0
        _ = _ := by ring
    have key' : |L₀ φ| ≤ c * ‖A φ‖ * (parabolicResidualNorm U (Ioo t₀ t₁) v Φ).toReal := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h1 := key (ε / (c * ‖A φ‖ + 1)) (by positivity)
      have h2 : c * ‖A φ‖ * (ε / (c * ‖A φ‖ + 1)) ≤ ε := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    calc |L₀ φ| ≤ _ := key'
      _ = _ := by ring
  let : NormedAddCommGroup (SmoothParTestSpace U (Ioo t₀ t₁)) :=
    NormedAddCommGroup.induced (SmoothParTestSpace U (Ioo t₀ t₁))
      (Lp (PDE.HilbertVec d) (ENNReal.ofReal (2 / (2 - 1))) μ) A hA
  let : NormedSpace ℝ (SmoothParTestSpace U (Ioo t₀ t₁)) :=
    NormedSpace.induced ℝ (SmoothParTestSpace U (Ioo t₀ t₁))
      (Lp (PDE.HilbertVec d) (ENNReal.ofReal (2 / (2 - 1))) μ) A
  have hbound : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁),
      ‖L₀ φ‖ ≤ c * (parabolicResidualNorm U (Ioo t₀ t₁) v Φ).toReal * ‖φ‖ := by
    intro φ
    change |L₀ φ| ≤ c * (parabolicResidualNorm U (Ioo t₀ t₁) v Φ).toReal * ‖A φ‖
    exact hbound₀ φ
  let L : SmoothParTestSpace U (Ioo t₀ t₁) →L[ℝ] ℝ :=
    L₀.mkContinuous (c * (parabolicResidualNorm U (Ioo t₀ t₁) v Φ).toReal) hbound
  have hLnorm : ‖L‖ ≤ c * (parabolicResidualNorm U (Ioo t₀ t₁) v Φ).toReal :=
    LinearMap.mkContinuous_norm_le L₀ (mul_nonneg hc0 hNr0) hbound
  obtain ⟨F, hFm, hFLp, hrep, hFnorm⟩ :=
    PDE.exists_nativeLp_density_through_injective (μ := μ) (d := d) (p := 2) one_lt_two A hA L
  -- the field is square integrable
  have hFc : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Ioo t₀ t₁)) := by
    intro i
    have h := hFLp.of_le (hFm i) (Eventually.of_forall fun z => by
      have h0 : 0 ≤ PDE.vecEuclideanNorm (F z) := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
      exact PDE.abs_apply_le_vecEuclideanNorm (F z) i)
    rw [hp2] at h
    rw [hrestrict]
    exact h.smul_measure hVt
  have hFi : ∀ i, IntegrableOn (fun z => F z i) (U ×ˢ Ioo t₀ t₁) := fun i =>
    (hFc i).integrable one_le_two
  -- the representation
  have hrep' : ∀ φ : SmoothParTestSpace U (Ioo t₀ t₁),
      ∫ z in U ×ˢ Ioo t₀ t₁, (-(v z * PDE.parTimeDeriv φ.1 z) +
        dot (Φ z) (PDE.parSpaceGrad φ.1 z)) =
      -∫ z in U ×ˢ Ioo t₀ t₁, dot (F z) (PDE.parSpaceGrad φ.1 z) := by
    intro φ
    have h2 : ∫ z, PDE.vecDot (F z) ((A φ z).toVec) ∂μ =
        ∫ z, dot (F z) (PDE.parSpaceGrad φ.1 z) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hmem φ)] with z hz
      change PDE.vecDot (F z) ((((hmem φ).toLp _) z).toVec) = _
      rw [hz]
      rfl
    have h3 := hrep φ
    have h1 : L φ = L₀ φ := rfl
    rw [h1, hL₀, h2, hμ, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
      ← measureReal_def, ← mul_neg] at h3
    exact mul_left_cancel₀ (inv_ne_zero hVr.ne') h3
  refine ⟨F, hFc, ?_, ?_⟩
  · refine hasTimeDerivativeDivergence_of_smooth hUo hvi
      (fun i => Integrable.add (hΦi i) (hFi i)) fun φ hφ => ?_
    have hts : tsupport φ.toFun ⊆ U ×ˢ Ioo t₀ t₁ := fun z hz => by
      have h := φ.tsupport_subset hz
      rwa [hint'] at h
    have hψ : φ.toFun ∈ smoothParTests U (Ioo t₀ t₁) := ⟨hφ, φ.hasCompactSupport, hts⟩
    have hFφ : IntegrableOn (fun z => dot (F z) (PDE.parSpaceGrad φ.toFun z)) (U ×ˢ Ioo t₀ t₁) :=
      integrableOn_dot_parSpaceGrad hFi φ.contDiff φ.hasCompactSupport
    have h2 : ∫ z in U ×ˢ Ioo t₀ t₁, (-(v z * PDE.parTimeDeriv φ.toFun z) +
          dot (Φ z) (PDE.parSpaceGrad φ.toFun z)) =
        -∫ z in U ×ˢ Ioo t₀ t₁, dot (F z) (PDE.parSpaceGrad φ.toFun z) :=
          hrep' (⟨φ.toFun, hψ⟩ : smoothParTests U (Ioo t₀ t₁))
    have hpart : IntegrableOn (fun z => -(v z * PDE.parTimeDeriv φ.toFun z) +
        dot (Φ z) (PDE.parSpaceGrad φ.toFun z)) (U ×ˢ Ioo t₀ t₁) :=
      hint (⟨φ.toFun, hψ⟩ : smoothParTests U (Ioo t₀ t₁))
    have h1 : ∫ z in U ×ˢ Ioo t₀ t₁, (-(v z * PDE.parTimeDeriv φ.toFun z) +
          dot (Φ z + F z) (PDE.parSpaceGrad φ.toFun z)) =
        (∫ z in U ×ˢ Ioo t₀ t₁, (-(v z * PDE.parTimeDeriv φ.toFun z) +
          dot (Φ z) (PDE.parSpaceGrad φ.toFun z))) +
        ∫ z in U ×ˢ Ioo t₀ t₁, dot (F z) (PDE.parSpaceGrad φ.toFun z) := by
      rw [← integral_add hpart hFφ]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [dot_add_left_rr]
      ring
    change ∫ z in U ×ˢ Ioo t₀ t₁, (-(v z * PDE.parTimeDeriv φ.toFun z) +
      dot (Φ z + F z) (PDE.parSpaceGrad φ.toFun z)) = 0
    rw [h1, h2]
    ring
  · -- the norm
    have hsq : ∀ z, PDE.vecEuclideanNorm (F z) ^ (2 : ℝ) = euclideanSq (F z) := by
      intro z
      rw [Real.rpow_two, PDE.vecEuclideanNorm_sq]
      rfl
    have hrms : vectorRms volume (U ×ˢ Ioo t₀ t₁) F =
        (eLpNorm (fun z => PDE.vecEuclideanNorm (F z)) (ENNReal.ofReal 2) μ).toReal := by
      have hpos : 0 ≤ (∫ z, ‖PDE.vecEuclideanNorm (F z)‖ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ :=
        Real.rpow_nonneg (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg _) _) _
      rw [hFLp.eLpNorm_eq_integral_rpow_norm (by rw [hp2]; exact two_ne_zero)
        (by rw [hp2]; exact ENNReal.ofNat_ne_top), hp2]
      simp only [ENNReal.toReal_ofNat]
      rw [ENNReal.toReal_ofReal hpos, vectorRms, setAverage_eq', ← hμ, Real.sqrt_eq_rpow]
      congr 1
      · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        beta_reduce
        rw [Real.norm_of_nonneg (show 0 ≤ PDE.vecEuclideanNorm (F z) from Real.sqrt_nonneg _),
          hsq]
      · norm_num
    rw [hrms, hFnorm, ← ENNReal.ofReal_toReal hfin,
      ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ c + 1 by linarith)]
    refine ENNReal.ofReal_le_ofReal (hLnorm.trans ?_)
    nlinarith

/-! ## A difference of two functions of `H¹_par(I × U)` -/

/-- The slices of a function of `L²(U × I)` are in `L²(U)` at almost every time of `I`
(Fubini). -/
theorem ae_memLp_parSlice_of_memLp {U : Set (Vec d)} {I : Set ℝ} {f : Vec d × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (U ×ˢ I))) :
    ∀ᵐ t ∂(volume.restrict I), MemLp (fun x => f (x, t)) 2 (volume.restrict U) := by
  have hprod : volume.restrict (U ×ˢ I) = (volume.restrict U).prod (volume.restrict I) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hprod] at hf
  filter_upwards [hf.integrable_sq.prod_left_ae, hf.aestronglyMeasurable.prodMk_right]
    with t ht hmt
  exact (memLp_two_iff_integrable_sq hmt).mpr ht

/-- **A difference of two functions of `H¹_par(I × U)`** is a function of `H¹_par(I × U)`, with
spatial gradient the difference of the gradients. The weak gradient of the slices holds at the
times where the four slices are in `L²(U)` (`ae_memLp_parSlice_of_memLp`), and the pairings
with `L²_c(U)` are integrable at every time of `I` (`integrable_parSlice_mul_of_isL2c`). -/
def parH1Sub {U : Set (Vec d)} {I : Set ℝ} (u w : PDE.ParH1Function U I) :
    PDE.ParH1Function U I where
  toFun z := u.toFun z - w.toFun z
  grad z := u.grad z - w.grad z
  memL2 := u.memL2.sub w.memL2
  gradMemL2 i := (u.gradMemL2 i).sub (w.gradMemL2 i)
  sliceWeakGradient := by
    have hg : ∀ᵐ t ∂(volume.restrict I), ∀ i : Fin d,
        MemLp (fun x => u.grad (x, t) i) 2 (volume.restrict U) ∧
          MemLp (fun x => w.grad (x, t) i) 2 (volume.restrict U) := by
      rw [ae_all_iff]
      intro i
      filter_upwards [ae_memLp_parSlice_of_memLp (u.gradMemL2 i),
        ae_memLp_parSlice_of_memLp (w.gradMemL2 i)] with t h1 h2 using ⟨h1, h2⟩
    filter_upwards [u.sliceWeakGradient, w.sliceWeakGradient, hg,
      ae_memLp_parSlice_of_memLp u.memL2, ae_memLp_parSlice_of_memLp w.memL2]
      with t hu hw hg hu2 hw2
    intro i φ hφ hφc hφU
    have hdφ : MemLp (fun x => fderiv ℝ φ x (PDE.basisVec i)) 2 (volume.restrict U) :=
      (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hφc.fderiv_apply ℝ _)).restrict U
    have hφ2 : MemLp φ 2 (volume.restrict U) :=
      (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict U
    have i1 := hu2.integrable_mul hdφ
    have i2 := hw2.integrable_mul hdφ
    have i3 := (hg i).1.integrable_mul hφ2
    have i4 := (hg i).2.integrable_mul hφ2
    have e1 : ∫ x in U, u.toFun (x, t) * fderiv ℝ φ x (PDE.basisVec i) =
        -∫ x in U, u.grad (x, t) i * φ x := hu i φ hφ hφc hφU
    have e2 : ∫ x in U, w.toFun (x, t) * fderiv ℝ φ x (PDE.basisVec i) =
        -∫ x in U, w.grad (x, t) i * φ x := hw i φ hφ hφc hφU
    calc ∫ x in U, PDE.parSlice (fun z => u.toFun z - w.toFun z) t x *
          fderiv ℝ φ x (PDE.basisVec i)
        = ∫ x in U, (u.toFun (x, t) * fderiv ℝ φ x (PDE.basisVec i) -
            w.toFun (x, t) * fderiv ℝ φ x (PDE.basisVec i)) :=
          integral_congr_ae (Eventually.of_forall fun x => by
            simp only [PDE.parSlice]
            ring)
      _ = (∫ x in U, u.toFun (x, t) * fderiv ℝ φ x (PDE.basisVec i)) -
            ∫ x in U, w.toFun (x, t) * fderiv ℝ φ x (PDE.basisVec i) := integral_sub i1 i2
      _ = -((∫ x in U, u.grad (x, t) i * φ x) - ∫ x in U, w.grad (x, t) i * φ x) := by
          rw [e1, e2]
          ring
      _ = -∫ x in U, (u.grad (x, t) i * φ x - w.grad (x, t) i * φ x) := by
          congr 1
          exact (integral_sub i3 i4).symm
      _ = -∫ x in U, PDE.parSlice (fun z => u.grad z - w.grad z) t x i * φ x := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [PDE.parSlice, Pi.sub_apply]
          ring
  sliceL2loc t ht K hK hKU := (u.sliceL2loc t ht K hK hKU).sub (w.sliceL2loc t ht K hK hKU)
  weakCont ψ hψ := by
    refine ((u.weakCont ψ hψ).sub (w.weakCont ψ hψ)).congr fun t ht => ?_
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub (integrable_parSlice_mul_of_isL2c u ht hψ)
      (integrable_parSlice_mul_of_isL2c w ht hψ)

theorem parH1Sub_toFun {U : Set (Vec d)} {I : Set ℝ} (u w : PDE.ParH1Function U I) :
    (parH1Sub u w).toFun = fun z => u.toFun z - w.toFun z := rfl

theorem parH1Sub_grad {U : Set (Vec d)} {I : Set ℝ} (u w : PDE.ParH1Function U I) :
    (parH1Sub u w).grad = fun z => u.grad z - w.grad z := rfl

end QSH
