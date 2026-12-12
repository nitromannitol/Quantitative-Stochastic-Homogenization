import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma92Of
import QuantitativeStochasticHomogenization.Ch06.Sec02.Bridge
import QuantitativeStochasticHomogenization.Ch01.Sec05.SmoothCutoff
import QuantitativeStochasticHomogenization.Ch04.Sec03.MatrixPerturbation
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import PDEFoundation.Sobolev.OneDimensional.ContinuousWeakIncrement

/-!
# Section 9.1: Lemma 9.8 from Proposition E.1 and the regularity of the solution (9.2)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 9.1, Lemma 9.8, AKM.txt 22367-22405.

The printed proof differentiates `f(t) = ∫ u(t, y) P̄(s + t₂ - t, x - y) dy` in `t`, uses the
equation (9.1) for `u` and the equation of `P̄`, and integrates over `(t₁, t₂)`. For the weak
solution of (9.1) (the open input `semigroupSolution_regular_statement`, batch b16) this is done
as follows.

* `slicePairing_sub_eq_of_isParabolicSolution`: for a bounded weak solution on a cylinder
  `B_R × [t₀, t₁]` and a `C¹` function `Φ(y, t)` vanishing for `y` outside a compact subset of
  `B_R`, `t ↦ ∫ u(t)Φ(t)` is continuous and has weak derivative `∫ u ∂ₜΦ - a∇u · ∇Φ`
  (the equation tested with `θ(t)Φ(y, t)`), hence (one-dimensional fundamental theorem of
  calculus for weak derivatives, `ContinuousOn.increment_eq_intervalIntegral_of_hasWeakDerivOnIoo`)
  `∫ u(t')Φ(t') - ∫ u(t)Φ(t) = ∫_t^{t'} ∫ u ∂ₜΦ - a∇u · ∇Φ`. This is the printed "∂ₜf" step
  integrated over `(t₁, t₂)`.

Filled gap: the printed proof (AKM.txt 22376-22405) tests (9.1) with `P̄(s + t₂ - t, x - ·)` itself
and differentiates `f` in `t`; the equation of b16 is local, so the test is cut off to
`χ_R(y) P̄(s + t₂ - t, x - y)` on the cylinder `B_{R+2} × [t₁, t₂]`, the weak form is integrated in
`t` (above), and `R → ∞` by dominated convergence (`kernel_identity_core`, `Lemma98Kernel.lean`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

section WeakTimeDerivative

/-- One-dimensional weak derivative from the identity against `C¹` compactly supported tests. -/
theorem hasWeakDerivOnIoo_of_forall {s T : ℝ} {F G : ℝ → ℝ}
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ 1 θ → HasCompactSupport θ → tsupport θ ⊆ Ioo s T →
      ∫ t in Ioo s T, F t * deriv θ t = -∫ t in Ioo s T, G t * θ t) :
    PDE.HasWeakDerivOnIoo s T F G := by
  unfold PDE.HasWeakDerivOnIoo
  intro φ hφsmooth hφcompact hφsupport
  let θ : ℝ → ℝ := PDE.scalarPullbackOne φ
  have hφOne : ContDiff ℝ 1 φ := hφsmooth.of_le (by simp)
  have hθsmooth : ContDiff ℝ 1 θ := PDE.ContDiff.scalarPullbackOne hφOne
  have hθsupport : tsupport θ ⊆ Ioo s T := PDE.tsupport_scalarPullbackOne_subset_Ioo hφsupport
  have hθcompact : HasCompactSupport θ := by
    refine HasCompactSupport.of_support_subset_isCompact (K := Icc s T) isCompact_Icc ?_
    intro t ht
    have ht' : t ∈ tsupport θ := subset_tsupport _ ht
    exact ⟨(hθsupport ht').1.le, (hθsupport ht').2.le⟩
  have hleft : (fun x => PDE.liftOneDimensional F x * (fderiv ℝ φ x) (PDE.basisVec (0 : Fin 1))) =
      PDE.liftOneDimensional (fun t => F t * deriv θ t) := by
    funext x
    simp only [PDE.liftOneDimensional]
    rw [← PDE.scalarToVecOne_vecOneCoordinate x]
    dsimp [θ]
    rw [PDE.deriv_scalarPullbackOne_eq_native_directional hφOne (PDE.vecOneCoordinate x)]
  have hright : (fun x => PDE.liftOneDimensional G x * φ x) =
      PDE.liftOneDimensional (fun t => G t * θ t) := by
    funext x
    simp only [PDE.liftOneDimensional, θ, PDE.scalarPullbackOne]
    rw [PDE.scalarToVecOne_vecOneCoordinate]
  calc (∫ x in PDE.oneDimensionalAxisBox s T,
          PDE.liftOneDimensional F x * (fderiv ℝ φ x) (PDE.basisVec (0 : Fin 1)))
      = ∫ t in Ioo s T, F t * deriv θ t := by
        rw [hleft]
        exact PDE.setIntegral_axisBox_one_eq_setIntegral_Ioo s T
    _ = -∫ t in Ioo s T, G t * θ t := h θ hθsmooth hθcompact hθsupport
    _ = -∫ x in PDE.oneDimensionalAxisBox s T, PDE.liftOneDimensional G x * φ x := by
        rw [hright]
        exact congrArg Neg.neg (PDE.setIntegral_axisBox_one_eq_setIntegral_Ioo s T).symm

/-- The derivative of a function vanishing for `z.1` outside a closed set `K` is zero there. -/
theorem fderiv_eq_zero_of_fst_notMem {K : Set (Vec d)} (hK : IsClosed K) {Φ : Vec d × ℝ → ℝ}
    (hΦK : ∀ z : Vec d × ℝ, z.1 ∉ K → Φ z = 0) {z : Vec d × ℝ} (hz : z.1 ∉ K) :
    fderiv ℝ Φ z = 0 := by
  have hopen : IsOpen {w : Vec d × ℝ | w.1 ∉ K} := hK.isOpen_compl.preimage continuous_fst
  have h : Φ =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hz] with w hw using hΦK w hw
  rw [h.fderiv_eq]
  simp

/-- The product rule for `θ(t) Φ(y, t)`. -/
theorem hasFDerivAt_time_mul {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ) {Φ : Vec d × ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun w => θ w.2 * Φ w) z =
        deriv θ z.2 * Φ z + θ z.2 * PDE.parTimeDeriv Φ z ∧
      PDE.parSpaceGrad (fun w => θ w.2 * Φ w) z = θ z.2 • PDE.parSpaceGrad Φ z := by
  have h1 : HasDerivAt θ (deriv θ z.2) z.2 :=
    ((hθ.differentiable one_ne_zero) z.2).hasDerivAt
  have h2 : HasFDerivAt (fun w : Vec d × ℝ => θ w.2)
      (deriv θ z.2 • ContinuousLinearMap.snd ℝ (Vec d) ℝ) z :=
    h1.comp_hasFDerivAt z (hasFDerivAt_snd)
  have h3 : HasFDerivAt Φ (fderiv ℝ Φ z) z := ((hΦ.differentiable one_ne_zero) z).hasFDerivAt
  have h4 := h2.mul h3
  refine ⟨?_, ?_⟩
  · unfold PDE.parTimeDeriv
    rw [show (fun w : Vec d × ℝ => θ w.2 * Φ w) = (fun w => θ w.2) * Φ from rfl, h4.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  · funext i
    unfold PDE.parSpaceGrad
    rw [show (fun w : Vec d × ℝ => θ w.2 * Φ w) = (fun w => θ w.2) * Φ from rfl, h4.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul, Pi.smul_apply]
    ring

end WeakTimeDerivative

section LocalPairing

variable {Λ : ℝ}

/-- Cauchy–Schwarz on a set of finite measure: `∫_U |f| ≤ |U|^{1/2} (∫_U f²)^{1/2}`. -/
theorem setIntegral_abs_le_sqrt_mul_sqrt {U : Set (Vec d)} (hU : volume U < ⊤) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U))
    (hf2 : IntegrableOn (fun x => f x ^ 2) U) :
    ∫ x in U, |f x| ≤ Real.sqrt (volume.real U) * Real.sqrt (∫ x in U, f x ^ 2) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.ne
  have hL2 : MemLp (fun x => |f x|) (ENNReal.ofReal 2) (volume.restrict U) := by
    rw [ENNReal.ofReal_ofNat]
    refine (memLp_two_iff_integrable_sq (continuous_abs.comp_aestronglyMeasurable hf)).2 ?_
    simpa only [Function.comp, sq_abs, IntegrableOn] using hf2
  have h1 : MemLp (fun _ : Vec d => (1 : ℝ)) (ENNReal.ofReal 2) (volume.restrict U) :=
    memLp_const 1
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict U)
    Real.HolderConjugate.two_two (Eventually.of_forall fun x => abs_nonneg (f x))
    (Eventually.of_forall fun _ => zero_le_one) hL2 h1
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul] at hH
  refine hH.trans_eq ?_
  rw [mul_comm, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  congr 2
  · simp [measureReal_def]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Real.rpow_two, sq_abs]

/-- The integrand `u ∂ₜΦ - a∇u · ∇Φ` of the slice pairing. -/
def pairingIntegrand (a : CoefficientField d Λ) (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d)
    (Φ : Vec d × ℝ → ℝ) (z : Vec d × ℝ) : ℝ :=
  u z * PDE.parTimeDeriv Φ z - dot ((a z.1).mulVec (Du z)) (PDE.parSpaceGrad Φ z)

theorem pairingIntegrand_eq_zero (a : CoefficientField d Λ) (u : Vec d × ℝ → ℝ)
    (Du : Vec d × ℝ → Vec d) {Φ : Vec d × ℝ → ℝ} {K : Set (Vec d)} (hKc : IsClosed K)
    (hΦK : ∀ z : Vec d × ℝ, z.1 ∉ K → Φ z = 0) {z : Vec d × ℝ} (hz : z.1 ∉ K) :
    pairingIntegrand a u Du Φ z = 0 := by
  unfold pairingIntegrand PDE.parTimeDeriv PDE.parSpaceGrad
  rw [fderiv_eq_zero_of_fst_notMem hKc hΦK hz]
  simp [dot]

theorem aestronglyMeasurable_pairingIntegrand (a : CoefficientField d Λ)
    (S : Set (Vec d × ℝ)) {u : Vec d × ℝ → ℝ} {Du : Vec d × ℝ → Vec d}
    (hu : AEStronglyMeasurable u (volume.restrict S))
    (hDu : ∀ i, AEStronglyMeasurable (fun z => Du z i) (volume.restrict S))
    {Φ : Vec d × ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) :
    AEStronglyMeasurable (pairingIntegrand a u Du Φ) (volume.restrict S) := by
  have hdc : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  have hT : Continuous (PDE.parTimeDeriv Φ) := by
    unfold PDE.parTimeDeriv
    exact hdc.clm_apply continuous_const
  have hS : ∀ i, Continuous fun z => PDE.parSpaceGrad Φ z i := fun i => by
    unfold PDE.parSpaceGrad
    exact hdc.clm_apply continuous_const
  have hent : ∀ i j, AEStronglyMeasurable (fun z : Vec d × ℝ => a.field z.1 i j)
      (volume.restrict S) := fun i j => by
    have h0 : AEStronglyMeasurable (fun z : Vec d × ℝ => a.field z.1 i j)
        ((volume : Measure (Vec d)).prod (volume : Measure ℝ)) :=
      (a.locally_integrable i j).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Vec d)))
          (ν := (volume : Measure ℝ)))
    have h1 : AEStronglyMeasurable (fun z : Vec d × ℝ => a.field z.1 i j) volume := by
      rw [Measure.volume_eq_prod]
      exact h0
    exact h1.restrict
  have hdot : AEStronglyMeasurable
      (fun z => ∑ i, (∑ j, a.field z.1 i j * Du z j) * PDE.parSpaceGrad Φ z i)
      (volume.restrict S) :=
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
        (hent i j).mul (hDu j)).mul (hS i).aestronglyMeasurable
  exact (hu.mul hT.aestronglyMeasurable).sub hdot

theorem exists_abs_pairingIntegrand_le (a : CoefficientField d Λ) (hΛ : 0 ≤ Λ)
    {U : Set (Vec d)} {t₀ t₁ : ℝ} {u : Vec d × ℝ → ℝ} (Du : Vec d × ℝ → Vec d) {M : ℝ}
    (hM : ∀ z ∈ U ×ˢ Icc t₀ t₁, |u z| ≤ M) {Φ : Vec d × ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    {K : Set (Vec d)} (hK : IsCompact K) (hΦK : ∀ z : Vec d × ℝ, z.1 ∉ K → Φ z = 0) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ z ∈ U ×ˢ Icc t₀ t₁,
      |pairingIntegrand a u Du Φ z| ≤ c₁ + c₂ * ∑ i, |Du z i| := by
  have hdc : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv one_ne_zero
  have hTc : Continuous (PDE.parTimeDeriv Φ) := by
    unfold PDE.parTimeDeriv
    exact hdc.clm_apply continuous_const
  have hSc : Continuous (PDE.parSpaceGrad Φ) := by
    unfold PDE.parSpaceGrad
    exact continuous_pi fun i => hdc.clm_apply continuous_const
  have hKI : IsCompact (K ×ˢ Icc t₀ t₁) := hK.prod isCompact_Icc
  obtain ⟨B1, hB1⟩ := hKI.exists_bound_of_continuousOn hTc.continuousOn
  obtain ⟨B2, hB2⟩ := hKI.exists_bound_of_continuousOn
    (continuous_euclideanNorm_vec.comp hSc).continuousOn
  have hM'0 : 0 ≤ max M 0 := le_max_right _ _
  have hamul : ∀ (x : Vec d) (v : Vec d), euclideanNorm ((a x).mulVec v) ≤ Λ * euclideanNorm v :=
    fun x v => euclideanNorm_mulVec_le_of_abs_dot_le (a.symmetric x) hΛ (fun w => by
      have h1 := (a.elliptic x w).1
      have h2 := (a.elliptic x w).2
      have h0 : 0 ≤ euclideanSq w := euclideanSq_nonneg' w
      rw [abs_of_nonneg (h0.trans h1)]
      exact h2) v
  refine ⟨max M 0 * |B1|, Λ * |B2|, mul_nonneg hM'0 (abs_nonneg _),
    mul_nonneg hΛ (abs_nonneg _), fun z hz => ?_⟩
  by_cases hzK : z.1 ∈ K
  · have hzKI : z ∈ K ×ˢ Icc t₀ t₁ := ⟨hzK, hz.2⟩
    have hT : |PDE.parTimeDeriv Φ z| ≤ |B1| := (hB1 z hzKI).trans (le_abs_self _)
    have hS : euclideanNorm (PDE.parSpaceGrad Φ z) ≤ |B2| := by
      have := hB2 z hzKI
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self _))
    have h1 : |u z * PDE.parTimeDeriv Φ z| ≤ max M 0 * |B1| := by
      rw [abs_mul]
      exact mul_le_mul ((hM z hz).trans (le_max_left _ _)) hT (abs_nonneg _) hM'0
    have h2 : |dot ((a z.1).mulVec (Du z)) (PDE.parSpaceGrad Φ z)| ≤
        Λ * |B2| * ∑ i, |Du z i| := by
      refine (abs_dot_le_euclideanNorm_mul _ _).trans ?_
      have hn := hamul z.1 (Du z)
      have hs := euclideanNorm_le_sum_abs_apply (Du z)
      have hn0 : 0 ≤ euclideanNorm (Du z) := Real.sqrt_nonneg _
      have hS0' : 0 ≤ euclideanNorm (PDE.parSpaceGrad Φ z) := Real.sqrt_nonneg _
      calc euclideanNorm ((a z.1).mulVec (Du z)) * euclideanNorm (PDE.parSpaceGrad Φ z)
          ≤ (Λ * euclideanNorm (Du z)) * |B2| :=
            mul_le_mul hn hS hS0' (mul_nonneg hΛ hn0)
        _ ≤ (Λ * ∑ i, |Du z i|) * |B2| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hΛ) (abs_nonneg _)
        _ = Λ * |B2| * ∑ i, |Du z i| := by ring
    calc |pairingIntegrand a u Du Φ z| ≤ |u z * PDE.parTimeDeriv Φ z| +
          |dot ((a z.1).mulVec (Du z)) (PDE.parSpaceGrad Φ z)| := abs_sub _ _
      _ ≤ max M 0 * |B1| + Λ * |B2| * ∑ i, |Du z i| := add_le_add h1 h2
  · rw [pairingIntegrand_eq_zero a u Du hK.isClosed hΦK hzK, abs_zero]
    exact add_nonneg (mul_nonneg hM'0 (abs_nonneg _))
      (mul_nonneg (mul_nonneg hΛ (abs_nonneg _)) (Finset.sum_nonneg fun i _ => abs_nonneg _))

/-- The pointwise bound `‖∫_U f‖ ≤ c₁|U| + c₂ ∑ |U|^{1/2} (∫_U gᵢ²)^{1/2}` for
`|f| ≤ c₁ + c₂ ∑ |gᵢ|`. -/
theorem norm_setIntegral_le_of_abs_le_sum {U : Set (Vec d)} (hUm : MeasurableSet U)
    (hUfin : volume U < ⊤) {f : Vec d → ℝ} {g : Vec d → Vec d}
    (h1 : ∀ i, Integrable (fun x => g x i) (volume.restrict U))
    (h2 : ∀ i, Integrable (fun x => g x i ^ 2) (volume.restrict U))
    {c₁ c₂ : ℝ} (hc₂ : 0 ≤ c₂) (hle : ∀ x ∈ U, |f x| ≤ c₁ + c₂ * ∑ i, |g x i|) :
    ‖∫ x in U, f x‖ ≤ c₁ * volume.real U +
      c₂ * ∑ i, Real.sqrt (volume.real U) * Real.sqrt (∫ x in U, g x i ^ 2) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUfin.ne
  have habs : ∀ i, Integrable (fun x => |g x i|) (volume.restrict U) := fun i => (h1 i).abs
  have hsum : Integrable (fun x => ∑ i, |g x i|) (volume.restrict U) :=
    integrable_finsetSum _ fun i _ => habs i
  have hbi : Integrable (fun x => c₁ + c₂ * ∑ i, |g x i|) (volume.restrict U) :=
    (integrable_const _).add (hsum.const_mul _)
  have hbd : ∫ x in U, (c₁ + c₂ * ∑ i, |g x i|) =
      c₁ * volume.real U + c₂ * ∑ i, ∫ x in U, |g x i| := by
    rw [integral_add (integrable_const _) (hsum.const_mul _), integral_const_mul,
      integral_finsetSum _ fun i _ => habs i, setIntegral_const, smul_eq_mul]
    ring
  have hn : ‖∫ x in U, f x‖ ≤ ∫ x in U, (c₁ + c₂ * ∑ i, |g x i|) :=
    norm_integral_le_of_norm_le hbi ((ae_restrict_mem hUm).mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact hle x hx)
  have hs : ∑ i, ∫ x in U, |g x i| ≤
      ∑ i, Real.sqrt (volume.real U) * Real.sqrt (∫ x in U, g x i ^ 2) :=
    Finset.sum_le_sum fun i _ =>
      setIntegral_abs_le_sqrt_mul_sqrt hUfin (h1 i).aestronglyMeasurable (h2 i)
  rw [hbd] at hn
  nlinarith [mul_le_mul_of_nonneg_left hs hc₂]

/-- The time slices of a function bounded by `c₁ + c₂ ∑ |gᵢ|` with `gᵢ ∈ L²` have integrals in
`L²` in time. -/
theorem memLp_two_setIntegral_slice {U : Set (Vec d)} {I : Set ℝ} (hUm : MeasurableSet U)
    (hIm : MeasurableSet I) (hUfin : volume U < ⊤) (hIfin : volume I < ⊤)
    {h : Vec d × ℝ → ℝ}
    (hh : AEStronglyMeasurable h ((volume.restrict U).prod (volume.restrict I)))
    {g : Vec d × ℝ → Vec d}
    (hg : ∀ i, MemLp (fun z => g z i) 2 ((volume.restrict U).prod (volume.restrict I)))
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hle : ∀ z ∈ U ×ˢ I, |h z| ≤ c₁ + c₂ * ∑ i, |g z i|) :
    MemLp (fun τ => ∫ x in U, h (x, τ)) 2 (volume.restrict I) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUfin.ne
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.2 hIfin.ne
  have hJ : ∀ i, Integrable (fun τ => ∫ x in U, g (x, τ) i ^ 2) (volume.restrict I) := fun i =>
    (hg i).integrable_sq.integral_prod_right
  have hsqrt : ∀ i, MemLp (fun τ => Real.sqrt (∫ x in U, g (x, τ) i ^ 2)) 2
      (volume.restrict I) := by
    intro i
    have hm : AEStronglyMeasurable (fun τ => Real.sqrt (∫ x in U, g (x, τ) i ^ 2))
        (volume.restrict I) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable (hJ i).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).2 ((hJ i).congr (Eventually.of_forall fun τ => ?_))
    exact (Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)).symm
  have hsum : MemLp (fun τ => ∑ i, Real.sqrt (volume.real U) *
      Real.sqrt (∫ x in U, g (x, τ) i ^ 2)) 2 (volume.restrict I) :=
    memLp_finsetSum Finset.univ fun i _ => (hsqrt i).const_mul (Real.sqrt (volume.real U))
  have hgg : MemLp (fun τ => c₁ * volume.real U + c₂ * ∑ i, Real.sqrt (volume.real U) *
      Real.sqrt (∫ x in U, g (x, τ) i ^ 2)) 2 (volume.restrict I) :=
    (memLp_const (c₁ * volume.real U)).add (hsum.const_mul c₂)
  have hm : AEStronglyMeasurable (fun τ => ∫ x in U, h (x, τ)) (volume.restrict I) :=
    hh.prod_swap.integral_prod_right'
  refine hgg.of_le hm ?_
  have hsl : ∀ i, ∀ᵐ τ ∂(volume.restrict I), Integrable (fun x => g (x, τ) i)
      (volume.restrict U) := fun i => ((hg i).integrable one_le_two).prod_left_ae
  have hsl2 : ∀ i, ∀ᵐ τ ∂(volume.restrict I), Integrable (fun x => g (x, τ) i ^ 2)
      (volume.restrict U) := fun i => (hg i).integrable_sq.prod_left_ae
  filter_upwards [ae_all_iff.2 hsl, ae_all_iff.2 hsl2, ae_restrict_mem hIm] with τ h1 h2 hτ
  have hgτ : 0 ≤ c₁ * volume.real U + c₂ * ∑ i, Real.sqrt (volume.real U) *
      Real.sqrt (∫ x in U, g (x, τ) i ^ 2) :=
    add_nonneg (mul_nonneg hc₁ measureReal_nonneg)
      (mul_nonneg hc₂ (Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)))
  rw [Real.norm_of_nonneg hgτ]
  exact norm_setIntegral_le_of_abs_le_sum (f := fun x => h (x, τ)) (g := fun x => g (x, τ))
    hUm hUfin h1 h2 hc₂ fun x hx => hle (x, τ) ⟨hx, hτ⟩

/-- The slices of `u` against `Φ(·, τ')` are integrable. -/
theorem integrable_slice_mul {U : Set (Vec d)} {I : Set ℝ} (u : PDE.ParH1Function U I)
    {Φ : Vec d × ℝ → ℝ} (hΦc : Continuous Φ) {K : Set (Vec d)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hΦK : ∀ z : Vec d × ℝ, z.1 ∉ K → Φ z = 0) {τ : ℝ} (hτ : τ ∈ I) (τ' : ℝ) :
    Integrable (fun x => u.toFun (x, τ) * Φ (x, τ')) := by
  have hc : Continuous fun x => Φ (x, τ') := hΦc.comp (continuous_id.prodMk continuous_const)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hL : Integrable (fun x => u.toFun (x, τ)) (volume.restrict K) :=
    (u.sliceL2loc τ hτ K hK hKU).integrable one_le_two
  have hKint : IntegrableOn (fun x => u.toFun (x, τ) * Φ (x, τ')) K := by
    have := hL.bdd_mul (c := B) hc.aestronglyMeasurable
      ((ae_restrict_mem hK.isClosed.measurableSet).mono fun x hx => hB x hx)
    exact this.congr (Eventually.of_forall fun x => mul_comm _ _)
  exact hKint.integrable_of_forall_notMem_eq_zero fun x hx => by
    rw [hΦK (x, τ') hx, mul_zero]

/-- The pairing `τ ↦ ∫ u(τ) Φ(τ)` is continuous for a bounded `u` (weak continuity of `u`). -/
theorem continuousOn_slicePairing {U : Set (Vec d)} {I : Set ℝ} (u : PDE.ParH1Function U I)
    {M : ℝ} (hM0 : 0 ≤ M) (huM : ∀ z ∈ U ×ˢ I, |u.toFun z| ≤ M)
    {Φ : Vec d × ℝ → ℝ} (hΦc : Continuous Φ) {K : Set (Vec d)} (hK : IsCompact K)
    (hKU : K ⊆ U) (hΦK : ∀ z : Vec d × ℝ, z.1 ∉ K → Φ z = 0) :
    ContinuousOn (fun τ => ∫ x, u.toFun (x, τ) * Φ (x, τ)) I := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hKind : Integrable (K.indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff hKm).2 (integrableOn_const (C := (1 : ℝ)) hK.measure_lt_top.ne)
  intro τs hτs
  have hψc : Continuous fun x => Φ (x, τs) := hΦc.comp (continuous_id.prodMk continuous_const)
  have hψs : HasCompactSupport fun x => Φ (x, τs) :=
    HasCompactSupport.of_support_subset_isCompact hK
      (fun x hx => by_contra fun hk => hx (hΦK (x, τs) hk))
  have hψL2 : PDE.IsL2c U fun x => Φ (x, τs) :=
    ⟨(hψc.memLp_of_hasCompactSupport hψs).restrict U, K, hK, hKU, fun x hx => hΦK (x, τs) hx⟩
  have hAU : ∀ τ, ∫ x in U, u.toFun (x, τ) * Φ (x, τs) = ∫ x, u.toFun (x, τ) * Φ (x, τs) :=
    fun τ => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hΦK (x, τs) (fun hk => hx (hKU hk)), mul_zero]
  have hA : Tendsto (fun τ => ∫ x, u.toFun (x, τ) * Φ (x, τs)) (𝓝[I] τs)
      (𝓝 (∫ x, u.toFun (x, τs) * Φ (x, τs))) := by
    have := u.weakCont (fun x => Φ (x, τs)) hψL2 τs hτs
    rw [ContinuousWithinAt, hAU τs] at this
    exact this.congr fun τ => hAU τ
  -- the remainder `∫ u(τ)(Φ(τ) - Φ(τs))`
  obtain ⟨B3, hB3⟩ :=
    (hK.prod (isCompact_Icc (a := τs - 1) (b := τs + 1))).exists_bound_of_continuousOn
    hΦc.continuousOn
  have hEcont : ContinuousAt (fun τ => ∫ x, M * |Φ (x, τ) - Φ (x, τs)|) τs := by
    refine continuousAt_of_dominated
      (bound := fun x => M * (2 * |B3|) * K.indicator (fun _ => (1 : ℝ)) x) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun τ => (continuous_const.mul ((hΦc.comp
        (continuous_id.prodMk continuous_const)).sub hψc).abs).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (show τs - 1 < τs by linarith) (show τs < τs + 1 by linarith)]
        with τ hτ
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0, abs_abs]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, mul_one]
        refine mul_le_mul_of_nonneg_left ?_ hM0
        have h1 := (hB3 (x, τ) ⟨hx, hτ⟩).trans (le_abs_self _)
        have h2 := (hB3 (x, τs) ⟨hx, by constructor <;> linarith⟩).trans (le_abs_self _)
        rw [Real.norm_eq_abs] at h1 h2
        calc |Φ (x, τ) - Φ (x, τs)| ≤ |Φ (x, τ)| + |Φ (x, τs)| := abs_sub _ _
          _ ≤ 2 * |B3| := by linarith
      · rw [indicator_of_notMem hx, hΦK (x, τ) hx, hΦK (x, τs) hx, sub_zero, abs_zero,
          mul_zero, mul_zero]
    · exact hKind.const_mul _
    · refine Eventually.of_forall fun x => ?_
      exact (continuous_const.mul ((hΦc.comp (continuous_const.prodMk continuous_id)).sub
        continuous_const).abs).continuousAt
  have hEt : Tendsto (fun τ => ∫ x, M * |Φ (x, τ) - Φ (x, τs)|) (𝓝[I] τs) (𝓝 0) := by
    have h0 : (∫ x, M * |Φ (x, τs) - Φ (x, τs)|) = 0 := by simp
    rw [← h0]
    exact hEcont.tendsto.mono_left nhdsWithin_le_nhds
  have hEint : ∀ τ, Integrable (fun x => M * |Φ (x, τ) - Φ (x, τs)|) := fun τ => by
    refine (continuous_const.mul ((hΦc.comp (continuous_id.prodMk continuous_const)).sub
      hψc).abs).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => by_contra fun hk => hx ?_
    show M * |Φ (x, τ) - Φ (x, τs)| = 0
    rw [hΦK (x, τ) hk, hΦK (x, τs) hk, sub_zero, abs_zero, mul_zero]
  have hD : Tendsto (fun τ => (∫ x, u.toFun (x, τ) * Φ (x, τ)) -
      ∫ x, u.toFun (x, τ) * Φ (x, τs)) (𝓝[I] τs) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hEt
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    rw [← integral_sub (integrable_slice_mul u hΦc hK hKU hΦK hτ τ)
      (integrable_slice_mul u hΦc hK hKU hΦK hτ τs)]
    refine norm_integral_le_of_norm_le (hEint τ) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    by_cases hx : x ∈ K
    · exact mul_le_mul_of_nonneg_right (huM (x, τ) ⟨hKU hx, hτ⟩) (abs_nonneg _)
    · rw [hΦK (x, τ) hx, hΦK (x, τs) hx, sub_zero, abs_zero, mul_zero, mul_zero]
  have h2 := hD.add hA
  rw [zero_add] at h2
  exact h2.congr fun τ => sub_add_cancel _ _

/-- **The weak time derivative of the slice pairing** `τ ↦ ∫ u(τ)Φ(τ)` is `τ ↦ ∫ u∂ₜΦ - a∇u·∇Φ`
(test the equation with `θ(t)Φ(y, t)`). -/
theorem hasWeakDerivOnIoo_slicePairing (a : CoefficientField d Λ) {R t₀ t₁ : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc t₀ t₁) u (fun _ => 0))
    {Φ : Vec d × ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {K : Set (Vec d)} (hK : IsCompact K)
    (hKU : K ⊆ ball (0 : Vec d) R) (hΦK : ∀ z : Vec d × ℝ, z.1 ∉ K → Φ z = 0)
    (hA0 : Integrable (fun z => Φ z * u.toFun z)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)))
    (hh : Integrable (pairingIntegrand a u.toFun u.grad Φ)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁))) :
    PDE.HasWeakDerivOnIoo t₀ t₁ (fun τ => ∫ x, u.toFun (x, τ) * Φ (x, τ))
      (fun τ => ∫ x, pairingIntegrand a u.toFun u.grad Φ (x, τ)) := by
  have hKc : IsClosed K := hK.isClosed
  have hprod : volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) =
      (volume.restrict (ball (0 : Vec d) R)).prod (volume.restrict (Icc t₀ t₁)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hFU : ∀ τ, ∫ x, u.toFun (x, τ) * Φ (x, τ) =
      ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) * Φ (x, τ) := fun τ =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hΦK (x, τ) (fun hk => hx (hKU hk)), mul_zero]).symm
  have hGU : ∀ τ, ∫ x, pairingIntegrand a u.toFun u.grad Φ (x, τ) =
      ∫ x in ball (0 : Vec d) R, pairingIntegrand a u.toFun u.grad Φ (x, τ) := fun τ =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      pairingIntegrand_eq_zero a _ _ hKc hΦK (fun hk => hx (hKU hk))).symm
  refine hasWeakDerivOnIoo_of_forall fun θ hθ hθc hθs => ?_
  obtain ⟨Cθ, hCθ⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  obtain ⟨Cθ', hCθ'⟩ :=
    (hθ.continuous_deriv le_rfl).bounded_above_of_compact_support hθc.deriv
  have hsupp : Function.support (fun z : Vec d × ℝ => θ z.2 * Φ z) ⊆ K ×ˢ tsupport θ := by
    intro z hz
    have hz' : θ z.2 * Φ z ≠ 0 := hz
    refine ⟨by_contra fun hk => hz' (by rw [hΦK z hk, mul_zero]), subset_tsupport _ ?_⟩
    exact fun h0 => hz' (by rw [h0, zero_mul])
  let φ : PDE.ParTestFunction (ball (0 : Vec d) R) (interior (Icc t₀ t₁)) :=
    { toFun := fun z => θ z.2 * Φ z
      contDiff := (hθ.comp contDiff_snd).mul hΦ
      hasCompactSupport := HasCompactSupport.of_support_subset_isCompact (hK.prod hθc) hsupp
      tsupport_subset := by
        refine (closure_minimal hsupp (hKc.prod (isClosed_tsupport θ))).trans ?_
        rw [interior_Icc]
        exact prod_mono hKU hθs }
  obtain ⟨-, hzero⟩ := hu φ
  have hpt : ∀ z : Vec d × ℝ, -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z)
        (PDE.parSpaceGrad φ.toFun z) =
      -(deriv θ z.2 * (Φ z * u.toFun z)) - θ z.2 * pairingIntegrand a u.toFun u.grad Φ z := by
    intro z
    obtain ⟨h1, h2⟩ := hasFDerivAt_time_mul hθ hΦ z
    rw [show φ.toFun = fun w => θ w.2 * Φ w from rfl, h1, h2]
    simp only [pairingIntegrand, add_zero]
    unfold dot
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [show ∑ i, ((a z.1).mulVec (u.grad z)) i * (θ z.2 * PDE.parSpaceGrad Φ z i) =
        θ z.2 * ∑ i, ((a z.1).mulVec (u.grad z)) i * PDE.parSpaceGrad Φ z i by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring]
    ring
  have hA : Integrable (fun z => deriv θ z.2 * (Φ z * u.toFun z))
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) :=
    hA0.bdd_mul (c := Cθ') ((hθ.continuous_deriv le_rfl).comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hCθ' z.2)
  have hB : Integrable (fun z => θ z.2 * pairingIntegrand a u.toFun u.grad Φ z)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) :=
    hh.bdd_mul (c := Cθ) (hθ.continuous.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hCθ z.2)
  have hA' : Integrable (fun z => deriv θ z.2 * (Φ z * u.toFun z))
      ((volume.restrict (ball (0 : Vec d) R)).prod (volume.restrict (Icc t₀ t₁))) := by
    rw [← hprod]
    exact hA
  have hB' : Integrable (fun z => θ z.2 * pairingIntegrand a u.toFun u.grad Φ z)
      ((volume.restrict (ball (0 : Vec d) R)).prod (volume.restrict (Icc t₀ t₁))) := by
    rw [← hprod]
    exact hB
  have hz2 : ∫ z in ball (0 : Vec d) R ×ˢ Icc t₀ t₁,
      (-(deriv θ z.2 * (Φ z * u.toFun z)) - θ z.2 * pairingIntegrand a u.toFun u.grad Φ z) =
      0 := by
    rw [← hzero]
    exact integral_congr_ae (Eventually.of_forall fun z => (hpt z).symm)
  rw [integral_sub (f := fun z => -(deriv θ z.2 * (Φ z * u.toFun z))) hA.neg hB, integral_neg,
    hprod, integral_prod_symm _ hA', integral_prod_symm _ hB'] at hz2
  have hin1 : ∀ τ, ∫ x in ball (0 : Vec d) R, deriv θ τ * (Φ (x, τ) * u.toFun (x, τ)) =
      deriv θ τ * ∫ x, u.toFun (x, τ) * Φ (x, τ) := by
    intro τ
    rw [hFU τ, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hin2 : ∀ τ, ∫ x in ball (0 : Vec d) R, θ τ * pairingIntegrand a u.toFun u.grad Φ (x, τ) =
      θ τ * ∫ x, pairingIntegrand a u.toFun u.grad Φ (x, τ) := by
    intro τ
    rw [hGU τ, integral_const_mul]
  simp only [hin1, hin2] at hz2
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have e1 : ∫ τ in Icc t₀ t₁, (∫ x, u.toFun (x, τ) * Φ (x, τ)) * deriv θ τ =
      ∫ τ in Icc t₀ t₁, deriv θ τ * ∫ x, u.toFun (x, τ) * Φ (x, τ) :=
    integral_congr_ae (Eventually.of_forall fun τ => by ring)
  have e2 : ∫ τ in Icc t₀ t₁, (∫ x, pairingIntegrand a u.toFun u.grad Φ (x, τ)) * θ τ =
      ∫ τ in Icc t₀ t₁, θ τ * ∫ x, pairingIntegrand a u.toFun u.grad Φ (x, τ) :=
    integral_congr_ae (Eventually.of_forall fun τ => by ring)
  rw [e1, e2]
  linarith

/-- **The equation (9.1) integrated in time against a `C¹` test**: for a weak solution `u` of
`(∂ₜ - ∇·a∇)u = 0` on `B_R × [t₀, t₁]`, bounded by `M`, and a `C¹` function `Φ(y, t)` vanishing for
`y` outside a compact `K ⊆ B_R`, for `t, t' ∈ [t₀, t₁]`,
`∫ u(t')Φ(t') - ∫ u(t)Φ(t) = ∫_t^{t'} ∫ u ∂ₜΦ - a∇u · ∇Φ`. -/
theorem slicePairing_sub_eq_of_isParabolicSolution (a : CoefficientField d Λ) (hΛ : 0 ≤ Λ)
    {R t₀ t₁ : ℝ} (h01 : t₀ < t₁) (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc t₀ t₁) u (fun _ => 0))
    {M : ℝ} (hM : ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, |u.toFun z| ≤ M)
    {Φ : Vec d × ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {K : Set (Vec d)} (hK : IsCompact K)
    (hKU : K ⊆ ball (0 : Vec d) R) (hΦK : ∀ z : Vec d × ℝ, z.1 ∉ K → Φ z = 0)
    {t t' : ℝ} (ht : t ∈ Icc t₀ t₁) (ht' : t' ∈ Icc t₀ t₁) :
    (∫ x, u.toFun (x, t') * Φ (x, t')) - ∫ x, u.toFun (x, t) * Φ (x, t) =
      ∫ τ in t..t', ∫ x, (u.toFun (x, τ) * PDE.parTimeDeriv Φ (x, τ) -
        dot ((a x).mulVec (u.grad (x, τ))) (PDE.parSpaceGrad Φ (x, τ))) := by
  have hUm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball _ _).measurableSet
  have hIm : MeasurableSet (Icc t₀ t₁) := measurableSet_Icc
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hUfin : volume (ball (0 : Vec d) R) < ⊤ := (volume_ball_ne_top' 0 R).lt_top
  have hUIfin : volume (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hUfin measure_Icc_lt_top
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) :=
    isFiniteMeasure_restrict.2 hUIfin.ne
  have hprod : volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) =
      (volume.restrict (ball (0 : Vec d) R)).prod (volume.restrict (Icc t₀ t₁)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hΦc : Continuous Φ := hΦ.continuous
  obtain ⟨B0, hB0⟩ := (hK.prod (isCompact_Icc (a := t₀) (b := t₁))).exists_bound_of_continuousOn
    hΦc.continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have huM : ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, |u.toFun z| ≤ max M 0 :=
    fun z hz => (hM z hz).trans (le_max_left _ _)
  obtain ⟨c₁, c₂, hc₁, hc₂, hle⟩ := exists_abs_pairingIntegrand_le a hΛ u.grad hM hΦ hK hΦK
  have hmeas := aestronglyMeasurable_pairingIntegrand a (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)
    u.memL2.aestronglyMeasurable (fun i => (u.gradMemL2 i).aestronglyMeasurable) hΦ
  have hDi_int : ∀ i, Integrable (fun z => u.grad z i)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) :=
    fun i => (u.gradMemL2 i).integrable one_le_two
  have hh_int : Integrable (pairingIntegrand a u.toFun u.grad Φ)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) :=
    ((integrable_const c₁).add ((integrable_finsetSum Finset.univ fun i _ =>
      (hDi_int i).abs).const_mul c₂)).mono' hmeas
      ((ae_restrict_mem (hUm.prod hIm)).mono fun z hz => by
        rw [Real.norm_eq_abs]
        exact hle z hz)
  have hA0 : Integrable (fun z => Φ z * u.toFun z)
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) :=
    (u.memL2.integrable one_le_two).bdd_mul (c := |B0|) hΦc.aestronglyMeasurable
      ((ae_restrict_mem (hUm.prod hIm)).mono fun z hz => by
        by_cases hzK : z.1 ∈ K
        · exact (hB0 z ⟨hzK, hz.2⟩).trans (le_abs_self _)
        · rw [hΦK z hzK, norm_zero]
          exact abs_nonneg _)
  have hweak := hasWeakDerivOnIoo_slicePairing a u hu hΦ hK hKU hΦK hA0 hh_int
  have hFcont := continuousOn_slicePairing u hM0 huM hΦc hK hKU hΦK
  have hFL2 : MemLp (fun τ => ∫ x, u.toFun (x, τ) * Φ (x, τ)) 2
      (volume.restrict (Ioo t₀ t₁)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo t₀ t₁)) :=
      isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
    refine MemLp.of_bound ((hFcont.aestronglyMeasurable hIm).mono_set Ioo_subset_Icc_self)
      (max M 0 * |B0| * volume.real K) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun τ hτ => ?_
    have hτI : τ ∈ Icc t₀ t₁ := Ioo_subset_Icc_self hτ
    refine (norm_integral_le_of_norm_le (g := K.indicator fun _ => max M 0 * |B0|)
      ((integrable_indicator_iff hKm).2
        (integrableOn_const (C := max M 0 * |B0|) hK.measure_lt_top.ne)) ?_).trans_eq ?_
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact mul_le_mul (huM (x, τ) ⟨hKU hx, hτI⟩)
          ((hB0 (x, τ) ⟨hx, hτI⟩).trans (le_abs_self _)) (abs_nonneg _) hM0
      · rw [indicator_of_notMem hx, hΦK (x, τ) hx, abs_zero, mul_zero]
    · rw [integral_indicator hKm, setIntegral_const, smul_eq_mul, mul_comm]
  have hGL2' := memLp_two_setIntegral_slice hUm hIm hUfin measure_Icc_lt_top
    (by rw [← hprod]; exact hmeas) (fun i => by rw [← hprod]; exact u.gradMemL2 i) hc₁ hc₂ hle
  have hGL2 : MemLp (fun τ => ∫ x, pairingIntegrand a u.toFun u.grad Φ (x, τ)) 2
      (volume.restrict (Icc t₀ t₁)) :=
    MemLp.ae_eq (Eventually.of_forall fun τ =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        pairingIntegrand_eq_zero a _ _ hK.isClosed hΦK (fun hk => hx (hKU hk))) hGL2'
  exact PDE.ContinuousOn.increment_eq_intervalIntegral_of_hasWeakDerivOnIoo h01 hFcont hFL2 hGL2
    hweak ht ht'


/-- The flux pairing `τ ↦ ∫ u ∂ₜΦ - a∇u · ∇Φ` of `slicePairing_sub_eq_of_isParabolicSolution`
is integrable on `[t₀, t₁]`. -/
theorem integrableOn_slicePairing_flux (a : CoefficientField d Λ) (hΛ : 0 ≤ Λ) {R t₀ t₁ : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁))
    {M : ℝ} (hM : ∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, |u.toFun z| ≤ M)
    {Φ : Vec d × ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ) {K : Set (Vec d)} (hK : IsCompact K)
    (hKU : K ⊆ ball (0 : Vec d) R) (hΦK : ∀ z : Vec d × ℝ, z.1 ∉ K → Φ z = 0) :
    IntegrableOn (fun τ => ∫ x, pairingIntegrand a u.toFun u.grad Φ (x, τ)) (Icc t₀ t₁) := by
  have hUm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball _ _).measurableSet
  have hUfin : volume (ball (0 : Vec d) R) < ⊤ := (volume_ball_ne_top' 0 R).lt_top
  have hprod : volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) =
      (volume.restrict (ball (0 : Vec d) R)).prod (volume.restrict (Icc t₀ t₁)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have : IsFiniteMeasure (volume.restrict (Icc t₀ t₁)) :=
    isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  obtain ⟨c₁, c₂, hc₁, hc₂, hle⟩ := exists_abs_pairingIntegrand_le a hΛ u.grad hM hΦ hK hΦK
  have hmeas := aestronglyMeasurable_pairingIntegrand a (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)
    u.memL2.aestronglyMeasurable (fun i => (u.gradMemL2 i).aestronglyMeasurable) hΦ
  have hGL2' := memLp_two_setIntegral_slice hUm measurableSet_Icc hUfin measure_Icc_lt_top
    (by rw [← hprod]; exact hmeas) (fun i => by rw [← hprod]; exact u.gradMemL2 i) hc₁ hc₂ hle
  have hGL2 : MemLp (fun τ => ∫ x, pairingIntegrand a u.toFun u.grad Φ (x, τ)) 2
      (volume.restrict (Icc t₀ t₁)) :=
    MemLp.ae_eq (Eventually.of_forall fun τ =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        pairingIntegrand_eq_zero a _ _ hK.isClosed hΦK (fun hk => hx (hKU hk))) hGL2'
  exact hGL2.integrable one_le_two

end LocalPairing

section GaussianWeight

private theorem integral_exp_gaussian' (x : Vec d) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    ∫ y, Real.exp (-β * euclideanSq (x - y) / (4 * t)) =
      (4 * Real.pi * (t / β)) ^ ((d : ℝ) / 2) := by
  set s := t / β with hs
  have hs0 : 0 < s := by positivity
  have hc : 0 < 4 * Real.pi * s := by positivity
  have hpt : ∀ y : Vec d, Real.exp (-β * euclideanSq (x - y) / (4 * t)) =
      (4 * Real.pi * s) ^ ((d : ℝ) / 2) * euclideanHeatKernel s (x - y) := by
    intro y
    unfold euclideanHeatKernel
    rw [← mul_assoc, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hc.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_mul]
    congr 1
    rw [hs]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, integral_sub_left_eq_self (fun z => euclideanHeatKernel s z) volume x,
    integral_euclideanHeatKernel hs0, mul_one]

private theorem integrable_exp_gaussian' (x : Vec d) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    Integrable fun y => Real.exp (-β * euclideanSq (x - y) / (4 * t)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_exp_gaussian' x hβ ht]
  exact (Real.rpow_pos_of_pos (by positivity) _).ne'

/-- The Gaussian weight `y ↦ exp(-β|x - y|²/(4t))` is integrable. -/
theorem integrable_gaussian_weight (x : Vec d) {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    Integrable fun y : Vec d => Real.exp (-β * euclideanSq (x - y) / (4 * t)) :=
  integrable_exp_gaussian' x hβ ht

theorem euclideanSq_add_le_two_mul (a b : Vec d) :
    euclideanSq (a + b) ≤ 2 * euclideanSq a + 2 * euclideanSq b := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (a i - b i)]

/-- The Gaussian weight on a ball `B_ρ(y)` is at most `e^{βρ²/4t}` times the Gaussian of half the
rate at the centre. -/
theorem exp_gaussian_le_of_mem_ball (x : Vec d) {y y' : Vec d} {ρ : ℝ} (hy' : y' ∈ ball y ρ)
    {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    Real.exp (-β * euclideanSq (x - y') / (4 * t)) ≤
      Real.exp (β * ρ ^ 2 / (4 * t)) * Real.exp (-(β / 2) * euclideanSq (x - y) / (4 * t)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := euclideanSq_add_le_two_mul (x - y') (y' - y)
  rw [show x - y' + (y' - y) = x - y by abel] at h1
  have hn : euclideanNorm (y' - y) < ρ := hy'
  have h2 : euclideanSq (y' - y) ≤ ρ ^ 2 := by
    have h0 : 0 ≤ euclideanSq (y' - y) := euclideanSq_nonneg' _
    have hsq := Real.sq_sqrt h0
    have hn0 : 0 ≤ euclideanNorm (y' - y) := Real.sqrt_nonneg _
    unfold euclideanNorm at hn hn0
    nlinarith
  rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hβ.le, mul_le_mul_of_nonneg_left h2 hβ.le]

/-- **Gaussian-weighted `L¹` bound from local `L²` bounds**: if `∫_{B_ρ(y)} f² ≤ M` for every `y`,
then `|B_ρ| ∫ f e^{-β|x-y|²/4t} dy ≤ |B_ρ|^{1/2} M^{1/2} e^{βρ²/4t} (8πt/β)^{d/2}`. -/
theorem lintegral_mul_gaussian_le_of_ball {f : Vec d → ℝ≥0∞} (hf : Measurable f) {ρ : ℝ}
    (hρ : 0 < ρ) {M : ℝ≥0∞} (hM : ∀ y, ∫⁻ y' in ball y ρ, f y' ^ (2 : ℝ) ≤ M) (x : Vec d)
    {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    volume (ball (0 : Vec d) ρ) *
        ∫⁻ y, f y * ENNReal.ofReal (Real.exp (-β * euclideanSq (x - y) / (4 * t))) ≤
      volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) * (M ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (Real.exp (β * ρ ^ 2 / (4 * t)) *
          (4 * Real.pi * (t / (β / 2))) ^ ((d : ℝ) / 2))) := by
  have hWc : Continuous fun y : Vec d => Real.exp (-β * euclideanSq (x - y) / (4 * t)) := by
    unfold euclideanSq dot
    fun_prop
  have hcc : Continuous fun y : Vec d => Real.exp (β * ρ ^ 2 / (4 * t)) *
      Real.exp (-(β / 2) * euclideanSq (x - y) / (4 * t)) := by
    unfold euclideanSq dot
    fun_prop
  have hcint : Integrable fun y : Vec d => Real.exp (β * ρ ^ 2 / (4 * t)) *
      Real.exp (-(β / 2) * euclideanSq (x - y) / (4 * t)) :=
    (integrable_exp_gaussian' x (half_pos hβ) ht).const_mul _
  have hball := lintegral_le_of_ball_L2
    (fun y => f y * ENNReal.ofReal (Real.exp (-β * euclideanSq (x - y) / (4 * t))))
    (hf.mul (ENNReal.measurable_ofReal.comp hWc.measurable)) hρ
    (A := fun y => M ^ (1 / 2 : ℝ) * ENNReal.ofReal (Real.exp (β * ρ ^ 2 / (4 * t)) *
      Real.exp (-(β / 2) * euclideanSq (x - y) / (4 * t)))) ?_
  · refine hball.trans_eq ?_
    rw [lintegral_const_mul _ hcc.measurable.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hcint
        (Eventually.of_forall fun y => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      integral_const_mul, integral_exp_gaussian' x (half_pos hβ) ht]
  · intro y
    set c := ENNReal.ofReal (Real.exp (β * ρ ^ 2 / (4 * t)) *
      Real.exp (-(β / 2) * euclideanSq (x - y) / (4 * t))) with hc
    have hle : ∫⁻ y' in ball y ρ,
        (f y' * ENNReal.ofReal (Real.exp (-β * euclideanSq (x - y') / (4 * t)))) ^ (2 : ℝ) ≤
        ∫⁻ y' in ball y ρ, f y' ^ (2 : ℝ) * c ^ (2 : ℝ) := by
      refine setLIntegral_mono' (isOpen_ball y ρ).measurableSet fun y' hy' => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      refine mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow ?_ (by norm_num)) bot_le
      exact ENNReal.ofReal_le_ofReal (exp_gaussian_le_of_mem_ball x hy' hβ ht)
    rw [lintegral_mul_const _ (hf.pow_const 2)] at hle
    calc (∫⁻ y' in ball y ρ,
          (f y' * ENNReal.ofReal (Real.exp (-β * euclideanSq (x - y') / (4 * t)))) ^ (2 : ℝ)) ^
            (1 / 2 : ℝ)
        ≤ (M * c ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow (hle.trans (mul_le_mul_of_nonneg_right (hM y) bot_le))
            (by norm_num)
      _ = M ^ (1 / 2 : ℝ) * c := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
          norm_num

end GaussianWeight

end QSH
