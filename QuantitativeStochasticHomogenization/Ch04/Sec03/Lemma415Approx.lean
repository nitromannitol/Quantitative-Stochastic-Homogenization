import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallDirichlet
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QuantitativeStochasticHomogenization.Ch03.Sec03.KernelSmoothing
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationTranslation
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch11.Sec04.TranslatedLemma1111
import QuantitativeStochasticHomogenization.Ch11.Sec04.DifferenceEquation
import QuantitativeStochasticHomogenization.Ch11.Sec04.DivergencePairing

/-!
# Lemma 4.15, Step 2: the `ā`-harmonic approximation of `v ∗ Φ_r`, (4.50)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Step 2 of the proof of Lemma 4.15, up to (4.50). Throughout, `A` is a symmetric matrix
with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²` (for instance `ā`), `u ∈ A₁`, `w = u ∗ Φ_r`,
`‖∇u‖_{L²(Φ_{x,r})} = (∫ Φ_{x,r} |∇u|²)^{1/2}` and `H_r(x) = commutatorSup a A x r`.

* (4.46) for every coefficient field and every `ψ ∈ H¹_c(ℝ^d)`, with a general matrix `A`
  (`HarmonicA1.abs_integral_dot_mulVec_gradient_heat_le`): the proof of `lemma_4_14`.
* (4.46) for `ψ ∈ H¹₀(B_t(z))`
  (`HarmonicA1.abs_setIntegral_dot_mulVec_gradient_heat_le_of_H01`): (4.46) holds for the smooth
  approximants `v_n ∈ C^∞_c(B_t(z))` of `ψ`, and both sides are continuous in
  `∇ψ ∈ L²(B_t(z))` because `A∇w` and `x ↦ ‖∇u‖_{L²(Φ_{x,r})} H_r(x)` are bounded on the
  bounded ball.
* The `ā`-harmonic approximation `h_t ∈ (w + H¹₀(B_t(z)))` of `w`
  (`HarmonicA1.exists_harmonicApproximation`): the Dirichlet problem `exists_ballDirichlet` with
  `F = ∇w`, translated to the centre `z` (`exists_ballDirichlet_center`), gives
  `φ ∈ H¹₀(B_t(z))` with `∇·(A(∇φ + ∇w)) = 0`, and `h_t = w + φ`, `∇h_t = ∇w + ∇φ` is in
  `H¹(B_t(z))` with `∇·(A∇h_t) = 0` (the hypotheses of the regularity estimate (4.51)).
* (4.50) (`HarmonicA1.harmonicApproximation_integral_le`): with `ψ = φ = h_t - w`, the equation
  gives `∫ ∇φ·A∇φ = -∫ ∇φ·A∇w`, so that ellipticity, (4.46) and the Cauchy–Schwarz inequality
  give the unnormalized bound
  `‖∇w - ∇h_t‖²_{L²(B_t(z))} ≤ ∫_{B_t(z)} ‖∇u‖²_{L²(Φ_{x,r})} H_r(x)² dx` (constant `1`);
  restricting to `B_{θt}(z)` and normalizing gives the factor `θ^{-d}`
  (`HarmonicA1.harmonicApproximation_setAverage_le`).
* The whole of Step 2 up to (4.50) in one statement: `HarmonicA1.lemma_4_15_harmonicApproximation`.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

namespace Lemma415Approx

/-! ## Elementary facts -/

theorem euclideanNorm_le_card_mul_pi_norm (v : Vec d) : euclideanNorm v ≤ d * ‖v‖ := by
  refine (euclideanNorm_le_sum_abs v).trans ?_
  calc ∑ i, |v i| ≤ ∑ _i : Fin d, ‖v‖ :=
        Finset.sum_le_sum fun i _ => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v i
    _ = d * ‖v‖ := by simp

theorem euclideanNorm_zero_approx : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

theorem abs_euclideanNorm_sub_euclideanNorm_le (v w : Vec d) :
    |euclideanNorm v - euclideanNorm w| ≤ euclideanNorm (v - w) := by
  have hsymm : euclideanNorm (w - v) = euclideanNorm (v - w) := by
    unfold euclideanNorm euclideanSq dot
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
    ring
  have h1 := euclideanNorm_add_le (v - w) w
  have h2 := euclideanNorm_add_le (w - v) v
  rw [sub_add_cancel] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- A continuous function is in `L²(B_t(z))`. -/
theorem memLp_restrict_ball_of_continuous {E : Type*} [NormedAddCommGroup E] {f : Vec d → E}
    (hf : Continuous f) (z : Vec d) (t : ℝ) : MemLp f 2 (volume.restrict (ball z t)) := by
  have : IsFiniteMeasure (volume.restrict (ball z t)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' z t)
  obtain ⟨C, hC⟩ := (isCompact_closedBall z t).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball z t)] with x hx
  exact hC x (ball_subset_closedBall z t hx)

/-- A continuous function is bounded on `B_t(z)`. -/
theorem exists_bound_ball_of_continuous {f : Vec d → ℝ} (hf : Continuous f) (z : Vec d) (t : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ ball z t, |f x| ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall z t).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hC x (ball_subset_closedBall z t hx)).trans (le_max_left _ _)

/-- The Euclidean norm of a field in `L²(B_t(z))` is integrable on `B_t(z)`. -/
theorem integrable_euclideanNorm_of_memLp {z : Vec d} {t : ℝ} {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict (ball z t))) :
    Integrable (fun x => euclideanNorm (G x)) (volume.restrict (ball z t)) := by
  have : IsFiniteMeasure (volume.restrict (ball z t)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' z t)
  have hG1 : Integrable G (volume.restrict (ball z t)) := hG.integrable one_le_two
  refine (hG1.norm.const_mul (d : ℝ)).mono'
    (continuous_euclideanNorm'.comp_aestronglyMeasurable hG.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)]
  exact euclideanNorm_le_card_mul_pi_norm _

/-- The Euclidean norm of a field in `L²(B_t(z))` is in `L²(B_t(z))`. -/
theorem memLp_euclideanNorm_of_memLp {z : Vec d} {t : ℝ} {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict (ball z t))) :
    MemLp (fun x => euclideanNorm (G x)) 2 (volume.restrict (ball z t)) := by
  refine hG.of_le_mul (c := (d : ℝ))
    (continuous_euclideanNorm'.comp_aestronglyMeasurable hG.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)]
  exact euclideanNorm_le_card_mul_pi_norm _

/-- `∫_{B_t(z)} |G| ≤ |B_t(z)|^{1/2} (∫_{B_t(z)} |G|²)^{1/2}`. -/
theorem setIntegral_euclideanNorm_le {z : Vec d} {t : ℝ} {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict (ball z t))) :
    ∫ x in ball z t, euclideanNorm (G x) ≤
      Real.sqrt (∫ x in ball z t, euclideanSq (G x)) * Real.sqrt (volume.real (ball z t)) := by
  have : IsFiniteMeasure (volume.restrict (ball z t)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' z t)
  have h := abs_integral_mul_le_sqrt_mul_sqrt (memLp_euclideanNorm_of_memLp hG)
    (memLp_const (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h
  have e : (fun x => euclideanNorm (G x) ^ 2) = fun x => euclideanSq (G x) := by
    funext x
    exact Real.sq_sqrt (euclideanSq_nonneg _)
  rw [e] at h
  exact (le_abs_self _).trans h

theorem dot_comm_approx (x y : Vec d) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A differentiable function with continuous gradient has its gradient as weak gradient in every
set. -/
theorem hasWeakGradient_gradient_of_differentiable {f : Vec d → ℝ} (hf : Differentiable ℝ f)
    (hfc : Continuous (gradient f)) (U : Set (Vec d)) : HasWeakGradient U f (gradient f) := by
  intro j
  have hgj : Continuous (fun x => gradient f x j) := (continuous_apply j).comp hfc
  refine ⟨hf.continuous.locallyIntegrable.locallyIntegrableOn _,
    hgj.locallyIntegrable.locallyIntegrableOn _, fun ψ hψ => ?_⟩
  have hψc : Continuous ψ := hψ.1.continuous
  have hdψ := isSpatialTest_coordinateDerivative hψ j
  have hdψc : Continuous (coordinateDerivative j ψ) := hdψ.1.continuous
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Vec d))) (f := f) (g := ψ) (v := unitVector j)
    ((hgj.mul hψc).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    ((hf.continuous.mul hdψc).integrable_of_hasCompactSupport hdψ.2.1.mul_left)
    ((hf.continuous.mul hψc).integrable_of_hasCompactSupport hψ.2.1.mul_left)
    (fun x _ => hf x) (fun x _ => hψ.1.differentiable (by simp) x)
  have hU1 : ∫ x in U, f x * coordinateDerivative j ψ x =
      ∫ x, f x * coordinateDerivative j ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hdψ.2.2 h)), mul_zero]
  have hU2 : ∫ x in U, gradient f x j * ψ x = ∫ x, gradient f x j * ψ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hψ.2.2 h)), mul_zero]
  rw [hU1, hU2]
  exact hibp

theorem continuous_gradient_of_isSpatialTest {U : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : IsSpatialTest U φ) : Continuous (gradient φ) :=
  continuous_pi fun i => (isSpatialTest_coordinateDerivative hφ i).1.continuous

theorem gradient_eq_zero_of_isSpatialTest {U : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : IsSpatialTest U φ) {x : Vec d} (hx : x ∉ U) : gradient φ x = 0 :=
  funext fun i => show coordinateDerivative i φ x = 0 from image_eq_zero_of_notMem_tsupport
    (fun h => hx ((isSpatialTest_coordinateDerivative hφ i).2.2 h))

theorem preimage_sub_neg_ball (z : Vec d) (t : ℝ) :
    {x : Vec d | x - -z ∈ ball z t} = ball 0 t := by
  ext x
  simp [ball]

end Lemma415Approx

open Lemma415Approx BaseExponent

/-- **(4.46) with a general matrix**, the proof of `lemma_4_14`: for every coefficient field, every
symmetric `A` with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²`, `r > 0`, `u ∈ A₁` and `ψ ∈ H¹_c(ℝ^d)` with weak
gradient `g`, `|∫ ∇ψ · A∇(u ∗ Φ_r)| ≤ ∫ |∇ψ(x)| ‖∇u‖_{L²(Φ_{x,r})} H_r(x) dx`, the right side
being integrable. -/
theorem HarmonicA1.abs_integral_dot_mulVec_gradient_heat_le (hΛ1 : 1 ≤ Λ)
    {a : CoefficientField d Λ} {A : Mat d} (hsym : A.transpose = A)
    (hbd : HomogenizedMatrixBounds A Λ) (u : HarmonicA1 a) {r : ℝ} (hr0 : 0 < r)
    {ψ : Vec d → ℝ} {g : Vec d → Vec d}
    (hψ : MemLp ψ 2 volume) (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (hψg : HasWeakGradient Set.univ ψ g) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => euclideanNorm (g x) *
      Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y)) * commutatorSup a A x r) ∧
    |∫ x, dot (g x) (A.mulVec
        (gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x))| ≤
      ∫ x, euclideanNorm (g x) * Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y)) *
        commutatorSup a A x r := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hE : ∀ (z : Vec d) (ρ : ℝ), 0 < ρ →
      Integrable (fun y => heatKernel z ρ y * euclideanSq (u.grad y)) := fun z ρ hρ =>
    u.integrable_heatKernel_mul_euclideanSq_grad hΛ1 z hρ
  obtain ⟨-, hgrad⟩ := u.gradient_heat_convolution hE hr0
  obtain ⟨hfluxI, hflux0⟩ := u.integral_dot_heat_average_flux_eq_zero hE hr0 hψ hg hψg hψc
  set H : Vec d → ℝ := fun x => commutatorSup a A x r with hH
  set N : Vec d → ℝ := fun x => Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y))
    with hN
  set V : Vec d → Vec d := fun x => ∫ y, heatKernel x r y • ((a y - A).mulVec (u.grad y))
    with hV
  set Fl : Vec d → Vec d := fun x => ∫ y, heatKernel x r y • (a y).mulVec (u.grad y) with hFl
  have hsplit : ∀ x, A.mulVec (∫ y, heatKernel x r y • u.grad y) = Fl x - V x := fun x => by
    have hΦ0 := heatKernel_nonneg x r
    have hΦ := integrable_heatKernel x hr0
    have hm := u.aemeasurable_grad
    have h1 : Integrable (fun y => heatKernel x r y • u.grad y) :=
      integrable_mask_smul hΦ0 hΦ hm (hE x r hr0)
    have h2 : Integrable (fun y => heatKernel x r y • (a y).mulVec (u.grad y)) :=
      integrable_mask_smul hΦ0 hΦ (aemeasurable_mulVec a hm)
        (integrable_mask_mul_euclideanSq_mulVec a hΦ0 hΦ hm (hE x r hr0))
    set L : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A) with hL
    have hLx : ∀ v, L v = A.mulVec v := fun v => rfl
    have h3 : Integrable (fun y => A.mulVec (heatKernel x r y • u.grad y)) := L.integrable_comp h1
    have heq : (fun y => heatKernel x r y • ((a y - A).mulVec (u.grad y))) =
        fun y => heatKernel x r y • (a y).mulVec (u.grad y) -
          A.mulVec (heatKernel x r y • u.grad y) := by
      funext y
      rw [Matrix.sub_mulVec, smul_sub, Matrix.mulVec_smul]
    have h4 : (∫ y, A.mulVec (heatKernel x r y • u.grad y)) =
        A.mulVec (∫ y, heatKernel x r y • u.grad y) := by
      simpa only [hLx] using L.integral_comp_comm h1
    show _ = Fl x - ∫ y, heatKernel x r y • ((a y - A).mulVec (u.grad y))
    rw [heq, integral_sub h2 h3, h4]
    abel
  have hKc : IsCompact (tsupport ψ) := hψc
  have hg0 : ∀ᵐ x, x ∉ tsupport ψ → g x = 0 := by
    have h := ae_all_iff.mpr hψg.ae_eq_zero_of_notMem_tsupport
    filter_upwards [h] with x hx hxK
    exact funext fun i => hx i hxK
  have hgi : ∀ j, Integrable (fun x => g x j) := fun j =>
    integrable_of_memLp_two_of_ae_eq_zero_off_compact hKc (hg j)
      (hψg.ae_eq_zero_of_notMem_tsupport j)
  have hgm : AEMeasurable g volume :=
    aemeasurable_pi_iff.mpr fun j => (hgi j).aestronglyMeasurable.aemeasurable
  have hgnorm : Integrable (fun x => euclideanNorm (g x)) := by
    refine (integrable_finsetSum Finset.univ fun j _ => (hgi j).abs).mono'
      (continuous_euclideanNorm'.measurable.comp_aemeasurable hgm).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)]
    exact euclideanNorm_le_sum_abs (g x)
  have hNc : Continuous N :=
    Real.continuous_sqrt.comp (u.continuous_integral_heatKernel_mul_euclideanSq_grad hΛ1 hr0)
  have hHm : Measurable H := measurable_commutatorSup hΛ1 a hsym hbd hr0
  obtain ⟨M₀, hM⟩ := hKc.exists_bound_of_continuousOn hNc.continuousOn
  set M := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hRm : AEStronglyMeasurable (fun x => euclideanNorm (g x) * N x * H x) volume :=
    (((continuous_euclideanNorm'.measurable.comp_aemeasurable hgm).mul
      hNc.measurable.aemeasurable).mul hHm.aemeasurable).aestronglyMeasurable
  have hRi : Integrable (fun x => euclideanNorm (g x) * N x * H x) := by
    refine (hgnorm.mul_const (M * (2 * Λ))).mono' hRm (hg0.mono fun x hx => ?_)
    have hH0 : 0 ≤ H x := commutatorSup_nonneg a A x r
    have hH2 : H x ≤ 2 * Λ := commutatorSup_le a hsym hbd hΛ0 x hr0
    have hN0 : 0 ≤ N x := Real.sqrt_nonneg _
    have hg0' : 0 ≤ euclideanNorm (g x) := euclideanNorm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hg0' hN0) hH0)]
    by_cases hxK : x ∈ tsupport ψ
    · have hNM : N x ≤ M := by
        have := hM x hxK
        rw [Real.norm_eq_abs, abs_of_nonneg hN0] at this
        exact this.trans (le_max_left _ _)
      calc euclideanNorm (g x) * N x * H x
          ≤ euclideanNorm (g x) * M * (2 * Λ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hNM hg0') hH2 hH0 (mul_nonneg hg0' hM0)
        _ = _ := by ring
    · rw [hx hxK, euclideanNorm_zero_approx, zero_mul, zero_mul, zero_mul]
  refine ⟨hRi, ?_⟩
  have hVc : Continuous V := u.continuous_integral_heatKernel_smul_sub_mulVec hΛ1 hsym hbd hr0
  have hdV : ∀ x, |dot (g x) (V x)| ≤ euclideanNorm (g x) * N x * H x := fun x => by
    refine (abs_dot_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (u.euclideanNorm_integral_sub_mulVec_le hΛ1 hsym hbd x hr0)
      (euclideanNorm_nonneg _)
  have hdVi : Integrable (fun x => dot (g x) (V x)) :=
    hRi.mono' (aemeasurable_dot hgm hVc.measurable.aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hdV x)
  have hint : (fun x => dot (g x) (A.mulVec
      (gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x))) =
      fun x => dot (g x) (Fl x) - dot (g x) (V x) := by
    funext x
    rw [hgrad x, hsplit x]
    simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hint, integral_sub hfluxI hdVi, hflux0, zero_sub, abs_neg]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono hdVi.abs hRi fun x => hdV x)

/-- **(4.46) for `ψ ∈ H¹₀(B_t(z))`**: for every coefficient field, every symmetric `A` with
`|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²`, `r > 0`, `u ∈ A₁` and `ψ ∈ H¹₀(B_t(z))` with weak gradient `g`,
`|∫_{B_t(z)} ∇ψ · A∇(u ∗ Φ_r)| ≤ ∫_{B_t(z)} |∇ψ(x)| ‖∇u‖_{L²(Φ_{x,r})} H_r(x) dx`, the right side
being integrable on `B_t(z)`. The inequality holds for the approximants `v_n ∈ C^∞_c(B_t(z))`
(`HarmonicA1.abs_integral_dot_mulVec_gradient_heat_le`) and passes to the limit, since `A∇(u ∗ Φ_r)`
and `x ↦ ‖∇u‖_{L²(Φ_{x,r})} H_r(x)` are bounded on `B_t(z)`. -/
theorem HarmonicA1.abs_setIntegral_dot_mulVec_gradient_heat_le_of_H01 (hΛ1 : 1 ≤ Λ)
    {a : CoefficientField d Λ} {A : Mat d} (hsym : A.transpose = A)
    (hbd : HomogenizedMatrixBounds A Λ) (u : HarmonicA1 a) {r : ℝ} (hr0 : 0 < r)
    (z : Vec d) (t : ℝ) {ψ : Vec d → ℝ} {g : Vec d → Vec d} (hψ : H01 (ball z t) ψ g) :
    IntegrableOn (fun x => euclideanNorm (g x) *
      Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y)) * commutatorSup a A x r)
      (ball z t) ∧
    |∫ x in ball z t, dot (g x) (A.mulVec
        (gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x))| ≤
      ∫ x in ball z t, euclideanNorm (g x) *
        Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y)) * commutatorSup a A x r := by
  have hΛ0 : 0 ≤ Λ := by linarith
  set B := ball z t with hB
  have hBm : MeasurableSet B := measurableSet_ball z t
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' z t)
  have hE : ∀ (z : Vec d) (ρ : ℝ), 0 < ρ →
      Integrable (fun y => heatKernel z ρ y * euclideanSq (u.grad y)) := fun z ρ hρ =>
    u.integrable_heatKernel_mul_euclideanSq_grad hΛ1 z hρ
  obtain ⟨-, hgrad⟩ := u.gradient_heat_convolution hE hr0
  set W : Vec d → ℝ := fun x' => ∫ y, heatKernel x' r y * u.potential y with hW
  set K : Vec d → Vec d := fun x => A.mulVec (gradient W x) with hK
  set N : Vec d → ℝ := fun x => Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y))
    with hN
  set H : Vec d → ℝ := fun x => commutatorSup a A x r with hH
  have hGc : Continuous (gradient W) := by
    have e : gradient W = fun x => ∫ y, heatKernel x r y • u.grad y := funext hgrad
    rw [e]
    have hr' : 0 < Real.sqrt 2 * r := by positivity
    exact continuous_heatKernel_average u.aemeasurable_grad.aestronglyMeasurable hr0 fun p =>
      u.integrable_heatKernel_mul_euclideanSq_grad hΛ1 p hr'
  have hKc : Continuous K := continuous_const.matrix_mulVec hGc
  have hNc : Continuous N :=
    Real.continuous_sqrt.comp (u.continuous_integral_heatKernel_mul_euclideanSq_grad hΛ1 hr0)
  have hHm : Measurable H := measurable_commutatorSup hΛ1 a hsym hbd hr0
  obtain ⟨MK, hMK0, hMK⟩ := exists_bound_ball_of_continuous
    (continuous_euclideanNorm'.comp hKc) z t
  obtain ⟨MN, hMN0, hMN⟩ := exists_bound_ball_of_continuous hNc z t
  have hKb : ∀ x ∈ B, euclideanNorm (K x) ≤ MK := fun x hx => (le_abs_self _).trans (hMK x hx)
  have hQ0 : ∀ x, 0 ≤ N x * H x := fun x =>
    mul_nonneg (Real.sqrt_nonneg _) (commutatorSup_nonneg a A x r)
  have hQb : ∀ x ∈ B, N x * H x ≤ MN * (2 * Λ) := fun x hx =>
    mul_le_mul ((le_abs_self _).trans (hMN x hx)) (commutatorSup_le a hsym hbd hΛ0 x hr0)
      (commutatorSup_nonneg a A x r) hMN0
  have haeB : ∀ᵐ x ∂(volume.restrict B), x ∈ B := ae_restrict_mem hBm
  -- integrability of both sides for a field in `L²(B)`
  have hInt : ∀ G : Vec d → Vec d, MemLp G 2 (volume.restrict B) →
      Integrable (fun x => dot (G x) (K x)) (volume.restrict B) ∧
      Integrable (fun x => euclideanNorm (G x) * N x * H x) (volume.restrict B) := by
    intro G hG
    have hGn := integrable_euclideanNorm_of_memLp hG
    have hGm : AEMeasurable G (volume.restrict B) := hG.aestronglyMeasurable.aemeasurable
    refine ⟨integrable_dot_of_memLp_two hG (memLp_restrict_ball_of_continuous hKc z t),
      (hGn.mul_const (MN * (2 * Λ))).mono'
      (((continuous_euclideanNorm'.measurable.comp_aemeasurable hGm).mul
        hNc.measurable.aemeasurable).mul hHm.aemeasurable).aestronglyMeasurable ?_⟩
    filter_upwards [haeB] with x hx
    rw [Real.norm_eq_abs, mul_assoc,
      abs_of_nonneg (mul_nonneg (euclideanNorm_nonneg _) (hQ0 x))]
    exact mul_le_mul_of_nonneg_left (hQb x hx) (euclideanNorm_nonneg _)
  obtain ⟨-, hg2, -, v, hv, -, hvg⟩ := hψ
  have hvG : ∀ n, MemLp (gradient (v n)) 2 (volume.restrict B) := fun n =>
    memLp_restrict_ball_of_continuous (continuous_gradient_of_isSpatialTest (hv n)) z t
  -- (4.46) for each approximant
  have hn : ∀ n, |∫ x in B, dot (gradient (v n) x) (K x)| ≤
      ∫ x in B, euclideanNorm (gradient (v n) x) * N x * H x := by
    intro n
    have hφ := hv n
    have h1 := u.abs_integral_dot_mulVec_gradient_heat_le hΛ1 hsym hbd hr0
      (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1)
      (fun i => (isSpatialTest_coordinateDerivative hφ i).1.continuous.memLp_of_hasCompactSupport
        (isSpatialTest_coordinateDerivative hφ i).2.1)
      (hasWeakGradient_gradient_of_differentiable (hφ.1.differentiable (by simp))
        (continuous_gradient_of_isSpatialTest hφ) Set.univ) hφ.2.1
    have e1 : ∫ x in B, dot (gradient (v n) x) (K x) =
        ∫ x, dot (gradient (v n) x) (K x) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [gradient_eq_zero_of_isSpatialTest hφ hx]
        simp [dot]
    have e2 : ∫ x in B, euclideanNorm (gradient (v n) x) * N x * H x =
        ∫ x, euclideanNorm (gradient (v n) x) * N x * H x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [gradient_eq_zero_of_isSpatialTest hφ hx, euclideanNorm_zero_approx, zero_mul, zero_mul]
    rw [e1, e2]
    exact h1.2
  -- the `L¹(B)` distance of the gradients tends to zero
  set e : ℕ → ℝ := fun n => ∫ x in B, euclideanNorm (gradient (v n) x - g x) with he
  have he0 : ∀ n, 0 ≤ e n := fun n => integral_nonneg fun x => euclideanNorm_nonneg _
  have hele : ∀ n, e n ≤ Real.sqrt (∫ x in B, euclideanSq (gradient (v n) x - g x)) *
      Real.sqrt (volume.real B) := fun n => setIntegral_euclideanNorm_le ((hvG n).sub hg2)
  have het : Tendsto e atTop (𝓝 0) := by
    have hU : Tendsto (fun n => Real.sqrt (∫ x in B, euclideanSq (gradient (v n) x - g x)) *
        Real.sqrt (volume.real B)) atTop (𝓝 0) := by
      have := (hvg.sqrt).mul_const (Real.sqrt (volume.real B))
      simpa only [Real.sqrt_zero, zero_mul] using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU he0 hele
  have heI : ∀ n, Integrable (fun x => euclideanNorm (gradient (v n) x - g x))
      (volume.restrict B) := fun n => integrable_euclideanNorm_of_memLp ((hvG n).sub hg2)
  -- convergence of the left side
  have hLt : Tendsto (fun n => ∫ x in B, dot (gradient (v n) x) (K x)) atTop
      (𝓝 (∫ x in B, dot (g x) (K x))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => ?_) (by simpa only [mul_zero] using het.const_mul MK))
    rw [← integral_sub (hInt _ (hvG n)).1 (hInt _ hg2).1, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((heI n).const_mul MK) ?_
    filter_upwards [haeB] with x hx
    have e : dot (gradient (v n) x) (K x) - dot (g x) (K x) =
        dot (gradient (v n) x - g x) (K x) := by
      simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [e, Real.norm_eq_abs, mul_comm]
    exact (abs_dot_le _ _).trans
      (mul_le_mul_of_nonneg_left (hKb x hx) (euclideanNorm_nonneg _))
  -- convergence of the right side
  have hRt : Tendsto (fun n => ∫ x in B, euclideanNorm (gradient (v n) x) * N x * H x) atTop
      (𝓝 (∫ x in B, euclideanNorm (g x) * N x * H x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => ?_) (by simpa only [mul_zero] using het.const_mul (MN * (2 * Λ))))
    rw [← integral_sub (hInt _ (hvG n)).2 (hInt _ hg2).2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((heI n).const_mul _) ?_
    filter_upwards [haeB] with x hx
    have e : euclideanNorm (gradient (v n) x) * N x * H x - euclideanNorm (g x) * N x * H x =
        (euclideanNorm (gradient (v n) x) - euclideanNorm (g x)) * (N x * H x) := by ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hQ0 x), mul_comm]
    exact mul_le_mul (hQb x hx) (abs_euclideanNorm_sub_euclideanNorm_le _ _) (abs_nonneg _)
      (by positivity)
  exact ⟨(hInt _ hg2).2, le_of_tendsto_of_tendsto' hLt.abs hRt hn⟩

/-- **The Dirichlet problem for a constant matrix on `B_t(z)`**: for `F ∈ L²(B_t(z))` there is
`φ ∈ H¹₀(B_t(z))` with `-∇·(A(∇φ + F)) = 0` in `B_t(z)`; the translate of `exists_ballDirichlet`. -/
theorem exists_ballDirichlet_center (hΛ : 1 ≤ Λ) (hd : 0 < d) {A : Mat d}
    (hsym : A.transpose = A) (hbd : HomogenizedMatrixBounds A Λ) (z : Vec d) {t : ℝ}
    (ht : 0 < t) {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict (ball z t))) :
    ∃ (φ : Vec d → ℝ) (gφ : Vec d → Vec d), H01 (ball z t) φ gφ ∧
      HasWeakDivergence (ball z t) (fun x => A.mulVec (gφ x + F x)) (fun _ => 0) := by
  have hF0 : MemLp (fun y => F (z + y)) 2 (volume.restrict (ball 0 t)) :=
    MemLp.ball_add (c := z) (z := z) (z' := 0) (add_zero z) hF
  obtain ⟨w₀, g₀, hH, hdiv⟩ := exists_ballDirichlet hΛ hd ht A hsym (fun ξ => (hbd ξ).1)
    (fun ξ => (hbd ξ).2) (fun i => hF0.eval i)
  refine ⟨fun x => w₀ (x + -z), fun x => g₀ (x + -z), ?_, ?_⟩
  · rw [← preimage_sub_neg_ball z t] at hH
    exact H01.comp_add_of_isOpen (isOpen_ball z t) (-z) hH
  · have hsub : ∀ x ∈ ball z t, x + -z ∈ ball (0 : Vec d) t := fun x hx => by
      rw [← preimage_sub_neg_ball z t]
      show x + -z - -z ∈ ball z t
      rwa [sub_neg_eq_add, neg_add_cancel_right]
    have h := hasWeakDivergence_comp_add_of_subset (isOpen_ball 0 t) (isOpen_ball z t) hsub hdiv
    have e : (fun x => A.mulVec (g₀ (x + -z) + F (z + (x + -z)))) =
        fun x => A.mulVec (g₀ (x + -z) + F x) := by
      funext x
      rw [show z + (x + -z) = x by abel]
    exact e ▸ h

/-- **The `ā`-harmonic approximation `h_t` of `w = u ∗ Φ_r` in `B_t(z)`**: there is
`φ ∈ H¹₀(B_t(z))` such that `h_t = w + φ` lies in `H¹(B_t(z))` with weak gradient
`∇h_t = ∇w + ∇φ` and `-∇·(A∇h_t) = 0` in `B_t(z)` (the hypotheses of the regularity estimate
(4.51)). -/
theorem HarmonicA1.exists_harmonicApproximation (hΛ1 : 1 ≤ Λ) (hd : 0 < d)
    {a : CoefficientField d Λ} {A : Mat d} (hsym : A.transpose = A)
    (hbd : HomogenizedMatrixBounds A Λ) (u : HarmonicA1 a) {r : ℝ} (hr0 : 0 < r)
    (z : Vec d) {t : ℝ} (ht : 0 < t) :
    ∃ (φ : Vec d → ℝ) (gφ : Vec d → Vec d), H01 (ball z t) φ gφ ∧
      H1 (ball z t) (fun x => (∫ y, heatKernel x r y * u.potential y) + φ x)
        (fun x => gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x + gφ x) ∧
      HasWeakDivergence (ball z t) (fun x => A.mulVec
        (gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x + gφ x)) (fun _ => 0) := by
  have hE : ∀ (z : Vec d) (ρ : ℝ), 0 < ρ →
      Integrable (fun y => heatKernel z ρ y * euclideanSq (u.grad y)) := fun z ρ hρ =>
    u.integrable_heatKernel_mul_euclideanSq_grad hΛ1 z hρ
  obtain ⟨hWd, hgrad⟩ := u.gradient_heat_convolution hE hr0
  set W : Vec d → ℝ := fun x' => ∫ y, heatKernel x' r y * u.potential y with hW
  have hGc : Continuous (gradient W) := by
    have e : gradient W = fun x => ∫ y, heatKernel x r y • u.grad y := funext hgrad
    rw [e]
    have hr' : 0 < Real.sqrt 2 * r := by positivity
    exact continuous_heatKernel_average u.aemeasurable_grad.aestronglyMeasurable hr0 fun p =>
      u.integrable_heatKernel_mul_euclideanSq_grad hΛ1 p hr'
  have hWH : H1 (ball z t) W (gradient W) :=
    ⟨memLp_restrict_ball_of_continuous hWd.continuous z t,
      memLp_restrict_ball_of_continuous hGc z t,
      hasWeakGradient_gradient_of_differentiable hWd hGc _⟩
  obtain ⟨φ, gφ, hφ, hdiv⟩ := exists_ballDirichlet_center hΛ1 hd hsym hbd z ht hWH.2.1
  refine ⟨φ, gφ, hφ, hWH.add hφ.h1, ?_⟩
  have e : (fun x => A.mulVec (gφ x + gradient W x)) =
      fun x => A.mulVec (gradient W x + gφ x) := funext fun x => by rw [add_comm]
  exact e ▸ hdiv

/-- **(4.50), unnormalized, with constant `1`**: if `φ ∈ H¹₀(B_t(z))` and
`-∇·(A(∇w + ∇φ)) = 0` in `B_t(z)`, with `w = u ∗ Φ_r`, then
`‖∇φ‖²_{L²(B_t(z))} ≤ ∫_{B_t(z)} ‖∇u‖²_{L²(Φ_{x,r})} H_r(x)² dx`. Here `∇φ = ∇h_t - ∇w`. -/
theorem HarmonicA1.harmonicApproximation_integral_le (hΛ1 : 1 ≤ Λ)
    {a : CoefficientField d Λ} {A : Mat d} (hsym : A.transpose = A)
    (hbd : HomogenizedMatrixBounds A Λ) (u : HarmonicA1 a) {r : ℝ} (hr0 : 0 < r)
    (z : Vec d) (t : ℝ) {φ : Vec d → ℝ} {gφ : Vec d → Vec d} (hφ : H01 (ball z t) φ gφ)
    (hdiv : HasWeakDivergence (ball z t) (fun x => A.mulVec
        (gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x + gφ x)) (fun _ => 0)) :
    ∫ x in ball z t, euclideanSq (gφ x) ≤
      ∫ x in ball z t, (∫ y, heatKernel x r y * euclideanSq (u.grad y)) *
        commutatorSup a A x r ^ 2 := by
  have hΛ0 : 0 ≤ Λ := by linarith
  set B := ball z t with hB
  have hBm : MeasurableSet B := measurableSet_ball z t
  have : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' z t)
  have hE : ∀ (z : Vec d) (ρ : ℝ), 0 < ρ →
      Integrable (fun y => heatKernel z ρ y * euclideanSq (u.grad y)) := fun z ρ hρ =>
    u.integrable_heatKernel_mul_euclideanSq_grad hΛ1 z hρ
  obtain ⟨-, hgrad⟩ := u.gradient_heat_convolution hE hr0
  set W : Vec d → ℝ := fun x' => ∫ y, heatKernel x' r y * u.potential y with hW
  set N : Vec d → ℝ := fun x => Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y))
    with hN
  set H : Vec d → ℝ := fun x => commutatorSup a A x r with hH
  have hGc : Continuous (gradient W) := by
    have e : gradient W = fun x => ∫ y, heatKernel x r y • u.grad y := funext hgrad
    rw [e]
    have hr' : 0 < Real.sqrt 2 * r := by positivity
    exact continuous_heatKernel_average u.aemeasurable_grad.aestronglyMeasurable hr0 fun p =>
      u.integrable_heatKernel_mul_euclideanSq_grad hΛ1 p hr'
  have hG2 : MemLp (gradient W) 2 (volume.restrict B) := memLp_restrict_ball_of_continuous hGc z t
  have hg2 : MemLp gφ 2 (volume.restrict B) := hφ.2.1
  set L : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A) with hL
  have hLx : ∀ v, L v = A.mulVec v := fun v => rfl
  have hAm : ∀ {G : Vec d → Vec d}, MemLp G 2 (volume.restrict B) →
      MemLp (fun x => A.mulVec (G x)) 2 (volume.restrict B) := fun hG => by
    simpa only [hLx] using hG.continuousLinearMap_comp L
  -- the equation tested with `φ`
  have h0 := HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 (hAm (hG2.add hg2)) hdiv hφ
  have hsplit : ∀ x, dot (A.mulVec (gradient W x + gφ x)) (gφ x) =
      dot (gφ x) (A.mulVec (gradient W x)) + dot (gφ x) (A.mulVec (gφ x)) := fun x => by
    rw [Matrix.mulVec_add, dot_comm_approx]
    simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  replace h0 : ∫ x in B, (dot (gφ x) (A.mulVec (gradient W x)) +
      dot (gφ x) (A.mulVec (gφ x))) = 0 := by
    rw [← h0]
    exact integral_congr_ae (Eventually.of_forall fun x => (hsplit x).symm)
  have hi1 : Integrable (fun x => dot (gφ x) (A.mulVec (gradient W x))) (volume.restrict B) :=
    integrable_dot_of_memLp_two hg2 (hAm hG2)
  have hi2 : Integrable (fun x => dot (gφ x) (A.mulVec (gφ x))) (volume.restrict B) :=
    integrable_dot_of_memLp_two hg2 (hAm hg2)
  rw [integral_add hi1 hi2] at h0
  -- ellipticity
  set X := ∫ x in B, euclideanSq (gφ x) with hX
  have hX0 : 0 ≤ X := integral_nonneg fun x => euclideanSq_nonneg _
  have hXle : X ≤ ∫ x in B, dot (gφ x) (A.mulVec (gφ x)) :=
    integral_mono (integrable_dot_of_memLp_two hg2 hg2) hi2 fun x => (hbd (gφ x)).1
  -- (4.46) with `ψ = φ`
  obtain ⟨hRi, h446⟩ := u.abs_setIntegral_dot_mulVec_gradient_heat_le_of_H01 hΛ1 hsym hbd hr0
    z t hφ
  -- Cauchy–Schwarz
  have hNc : Continuous N :=
    Real.continuous_sqrt.comp (u.continuous_integral_heatKernel_mul_euclideanSq_grad hΛ1 hr0)
  have hHm : Measurable H := measurable_commutatorSup hΛ1 a hsym hbd hr0
  obtain ⟨MN, hMN0, hMN⟩ := exists_bound_ball_of_continuous hNc z t
  have hQ2 : MemLp (fun x => N x * H x) 2 (volume.restrict B) := by
    refine MemLp.of_bound (hNc.measurable.mul hHm).aestronglyMeasurable (MN * (2 * Λ)) ?_
    filter_upwards [ae_restrict_mem hBm] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (commutatorSup_nonneg a A x r))]
    exact mul_le_mul ((le_abs_self _).trans (hMN x hx)) (commutatorSup_le a hsym hbd hΛ0 x hr0)
      (commutatorSup_nonneg a A x r) hMN0
  have hCS := abs_integral_mul_le_sqrt_mul_sqrt (memLp_euclideanNorm_of_memLp hg2) hQ2
  have e1 : (fun x => euclideanNorm (gφ x) ^ 2) = fun x => euclideanSq (gφ x) :=
    funext fun x => Real.sq_sqrt (euclideanSq_nonneg _)
  have e2 : (fun x => (N x * H x) ^ 2) =
      fun x => (∫ y, heatKernel x r y * euclideanSq (u.grad y)) * commutatorSup a A x r ^ 2 :=
    funext fun x => by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg fun y =>
        mul_nonneg (heatKernel_nonneg x r y) (euclideanSq_nonneg _))]
  rw [e1, e2] at hCS
  set Y := ∫ x in B, (∫ y, heatKernel x r y * euclideanSq (u.grad y)) *
    commutatorSup a A x r ^ 2 with hY
  have hY0 : 0 ≤ Y := integral_nonneg fun x => mul_nonneg (integral_nonneg fun y =>
    mul_nonneg (heatKernel_nonneg x r y) (euclideanSq_nonneg _)) (sq_nonneg _)
  have hR : ∫ x in B, euclideanNorm (gφ x) * N x * H x =
      ∫ x in B, euclideanNorm (gφ x) * (N x * H x) :=
    integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _)
  have hkey : X ≤ Real.sqrt X * Real.sqrt Y := by
    have hneg : ∫ x in B, dot (gφ x) (A.mulVec (gφ x)) =
        -∫ x in B, dot (gφ x) (A.mulVec (gradient W x)) := by linarith
    calc X ≤ ∫ x in B, dot (gφ x) (A.mulVec (gφ x)) := hXle
      _ ≤ |∫ x in B, dot (gφ x) (A.mulVec (gradient W x))| := by
          rw [hneg]; exact neg_le_abs _
      _ ≤ ∫ x in B, euclideanNorm (gφ x) * N x * H x := h446
      _ ≤ |∫ x in B, euclideanNorm (gφ x) * (N x * H x)| := by rw [hR]; exact le_abs_self _
      _ ≤ _ := hCS
  have hsX := Real.sq_sqrt hX0
  have hsY := Real.sq_sqrt hY0
  have h1 := Real.sqrt_nonneg X
  have h2 := Real.sqrt_nonneg Y
  nlinarith [sq_nonneg (Real.sqrt X - Real.sqrt Y)]

/-- **(4.50)**: under the hypotheses of `HarmonicA1.harmonicApproximation_integral_le`, for every
`θ ∈ (0, 1]`, `⨍_{B_{θt}(z)} |∇φ|² ≤ θ^{-d} ⨍_{B_t(z)} ‖∇u‖²_{L²(Φ_{x,r})} H_r(x)² dx`. -/
theorem HarmonicA1.harmonicApproximation_setAverage_le (hΛ1 : 1 ≤ Λ)
    {a : CoefficientField d Λ} {A : Mat d} (hsym : A.transpose = A)
    (hbd : HomogenizedMatrixBounds A Λ) (u : HarmonicA1 a) {r : ℝ} (hr0 : 0 < r)
    (z : Vec d) {t : ℝ} (ht : 0 < t) {φ : Vec d → ℝ} {gφ : Vec d → Vec d}
    (hφ : H01 (ball z t) φ gφ)
    (hdiv : HasWeakDivergence (ball z t) (fun x => A.mulVec
        (gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x + gφ x)) (fun _ => 0))
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ⨍ x in ball z (θ * t), euclideanSq (gφ x) ≤
      (θ ^ d)⁻¹ * ⨍ x in ball z t, (∫ y, heatKernel x r y * euclideanSq (u.grad y)) *
        commutatorSup a A x r ^ 2 := by
  have hI := u.harmonicApproximation_integral_le hΛ1 hsym hbd hr0 z t hφ hdiv
  have hsub : ball z (θ * t) ⊆ ball z t := fun x hx => by
    have hx' : euclideanNorm (x - z) < θ * t := hx
    show euclideanNorm (x - z) < t
    nlinarith
  have hmono : ∫ x in ball z (θ * t), euclideanSq (gφ x) ≤ ∫ x in ball z t, euclideanSq (gφ x) :=
    setIntegral_mono_set (integrable_dot_of_memLp_two hφ.2.1 hφ.2.1)
      (Eventually.of_forall fun x => euclideanSq_nonneg _) hsub.eventuallyLE
  have hV0 : ∀ s : ℝ, volume.real (ball z s) = volume.real (ball (0 : Vec d) s) := fun s => by
    rw [measureReal_def, measureReal_def, volume_ball_add (c := z) (z := z) (z' := 0) (add_zero z)]
  have hV : volume.real (ball z (θ * t)) = θ ^ d * volume.real (ball z t) := by
    rw [hV0, hV0, volume_real_ball_mul hθ t]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hV, mul_inv, mul_assoc]
  have hθd : 0 ≤ (θ ^ d)⁻¹ := inv_nonneg.2 (pow_nonneg hθ.le d)
  have hVt : 0 ≤ (volume.real (ball z t))⁻¹ := inv_nonneg.2 measureReal_nonneg
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmono.trans hI) hVt) hθd

/-- **Lemma 4.15, Step 2, up to (4.50)**: for every coefficient field, every symmetric `A` with
`|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²` (for instance `ā`), `u ∈ A₁`, `r > 0`, `z ∈ ℝ^d` and `t > 0`, with
`w = u ∗ Φ_r`, there is `h_t ∈ H¹(B_t(z))` with weak gradient `∇h_t` such that `-∇·(A∇h_t) = 0` in
`B_t(z)`, `h_t - w ∈ H¹₀(B_t(z))`,
`‖∇w - ∇h_t‖²_{L²(B_t(z))} ≤ ∫_{B_t(z)} ‖∇u‖²_{L²(Φ_{x,r})} H_r(x)² dx` and, for every
`θ ∈ (0, 1]`, (4.50):
`⨍_{B_{θt}(z)} |∇w - ∇h_t|² ≤ θ^{-d} ⨍_{B_t(z)} ‖∇u‖²_{L²(Φ_{x,r})} H_r(x)² dx`. -/
theorem HarmonicA1.lemma_4_15_harmonicApproximation (hΛ1 : 1 ≤ Λ) (hd : 0 < d)
    {a : CoefficientField d Λ} {A : Mat d} (hsym : A.transpose = A)
    (hbd : HomogenizedMatrixBounds A Λ) (u : HarmonicA1 a) {r : ℝ} (hr0 : 0 < r)
    (z : Vec d) {t : ℝ} (ht : 0 < t) :
    ∃ (h : Vec d → ℝ) (G : Vec d → Vec d), H1 (ball z t) h G ∧
      HasWeakDivergence (ball z t) (fun x => A.mulVec (G x)) (fun _ => 0) ∧
      H01 (ball z t) (fun x => h x - ∫ y, heatKernel x r y * u.potential y)
        (fun x => G x - gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x) ∧
      ∫ x in ball z t,
          euclideanSq (gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x - G x) ≤
        ∫ x in ball z t, (∫ y, heatKernel x r y * euclideanSq (u.grad y)) *
          commutatorSup a A x r ^ 2 ∧
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
        ⨍ x in ball z (θ * t),
            euclideanSq (gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x - G x) ≤
          (θ ^ d)⁻¹ * ⨍ x in ball z t, (∫ y, heatKernel x r y * euclideanSq (u.grad y)) *
            commutatorSup a A x r ^ 2 := by
  obtain ⟨φ, gφ, hφ, hH, hdiv⟩ := u.exists_harmonicApproximation hΛ1 hd hsym hbd hr0 z ht
  set W : Vec d → ℝ := fun x' => ∫ y, heatKernel x' r y * u.potential y with hW
  have e1 : (fun x => (W x + φ x) - W x) = φ := funext fun x => add_sub_cancel_left _ _
  have e2 : (fun x => (gradient W x + gφ x) - gradient W x) = gφ :=
    funext fun x => add_sub_cancel_left _ _
  have e3 : (fun x => euclideanSq (gradient W x - (gradient W x + gφ x))) =
      fun x => euclideanSq (gφ x) := funext fun x => by
    rw [sub_add_cancel_left]
    simp [euclideanSq, dot]
  refine ⟨fun x => W x + φ x, fun x => gradient W x + gφ x, hH, hdiv, ?_, ?_, fun θ hθ hθ1 => ?_⟩
  · rw [e1, e2]
    exact hφ
  · rw [e3]
    exact u.harmonicApproximation_integral_le hΛ1 hsym hbd hr0 z t hφ hdiv
  · rw [e3]
    exact u.harmonicApproximation_setAverage_le hΛ1 hsym hbd hr0 z ht hφ hdiv hθ hθ1

end QSH

end
