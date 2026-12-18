import QuantitativeStochasticHomogenization.Front.MultiIndexIterated
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevRescaled
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Kernels
import QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QuantitativeStochasticHomogenization.AppD.HeatEquation
import QuantitativeStochasticHomogenization.AppD.HeatTaylor
import QuantitativeStochasticHomogenization.AppD.HeatTaylorPairing
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSquareFunction
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41EnergyDensity
import QuantitativeStochasticHomogenization.Ch04.Sec06.MeyersGaussianInputs
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevPointwise
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationSteps
import QuantitativeStochasticHomogenization.Ch04.Sec05.FluctuationInduction
import QuantitativeStochasticHomogenization.Ch04.Opening.Theorem41
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Pieces
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedBoundsFromMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec03.ExpectedDensities
import QuantitativeStochasticHomogenization.Front.Assumptions.MeasurableVersion
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatScaleSummation
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBound
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536Pointwise
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.Ch04.Sec05.CubeDecomposition

/-!
# Proposition 4.27: the commutator form of the dyadic terms

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27 (pp. 181–188), Steps 4-5 (pp. 185–186), in the metric of `ā`
of the gap erratum E-4.27-S6, item 4.

The `k`-th term of (4.159) in the metric of `ā` is `Y = ∫ η^ā ā∇G^ā · ∇φ_e`. Its potential
`Ψ` (`p427Psi`) is a test function with `∇Ψ = η^ā ∇G^ā` (`gradient_p427Psi_eq`). The corrector
equation tested with `Ψ` and `∫ ∇Ψ · āe = 0` then give the commutator form
`Y = −∫ ∇Ψ · Ξ_e`, `Ξ_e = (a − ā)(e + ∇φ_e)` (`p427Xi`, `p427_term_eq_neg_integral_xi`).

The deterministic pieces are:
* `∫ ∂_i ψ = 0` for a test function (`integral_coordinateDerivative_eq_zero_l267`);
* the integrability of `F · ∇ψ` for locally integrable `F` (`integrable_dot_gradient_l267`,
  `integrable_dot_mulVec_gradient_l267`);
* the symmetry `(M v) · w = (M w) · v` (`dot_mulVec_comm_of_symm_l267`).

Item 5 of the erratum is Step 5 (pp. 185–186) for `Ξ_e` in `d = 2`, with (4.2) and (4.3) of
Theorem 4.1 in place of (4.144) (`p427_step5_l267`): for `T ≥ 1` and `χ ∈ C_c^∞` supported in
`B_ρ` with `|Δχ| ≤ M`, `|∫ Ξ_{e,j} χ − ∫ Ξ_{e,j} Φ(T) ∗ χ| ≤ O_σ(C M T^{1/2} |B_ρ|)`. Its pieces:
* (4.161) paired with a field at a time `T` (`integral_mul_eq_heatSmooth_sub_l267`), and the
  deterministic bound of the time integral (`abs_integral_time_le_l267`);
* the heat averages of `Ξ_e` are `O_σ(C s^{-1/2})` at every time `s > 0`
  (`p427_xi_heat_all_l267`): by (4.2), (4.3) for `s ≥ 1`, and for `s < 1` by (4.4) at `r = 1`
  (a fill, `p427_xi_heat_small_l267`: Theorem 4.1 holds for `r ≥ 1` only);
* the Gaussian integrability of `Ξ_e`, almost surely (`ae_integrable_p427XiVersion_mul_exp_l267`);
* Lemma A.4 on `(0, T] × B_ρ` with the weight `s^{-1/2}` (`p427StepWeight_l267`,
  `p427_step_X_l267`).

Step 5 at `χ = ∂_jΨ_ρ` (`p427_step5_psi`): `Ψ_ρ` is the unit potential composed with
`x ↦ ρ⁻¹Q⁻¹x` (`p427Psi_scale_eq`), so `|Δ∂_jΨ_ρ| ≤ C ρ⁻³` (`p427_abs_coordLaplacian_psi_le`) and
`∂_jΨ_ρ` is supported in `B_{κρ}`; the rate is `O_σ(C T^{1/2} ρ⁻¹)`. For `|e| ≤ 1` the correctors
are those of `S.doubleHalf` (`2φ_{e/2}`, `p427Xi_doubleHalf`), since Theorem 4.1 in the library
is for `|e| < 1`.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The integral of a derivative of a test function vanishes** (filled gap): `∫ ∂_i ψ = 0` for
`ψ ∈ C_c^∞`, by integration by parts against the constant `1`. -/
theorem integral_coordinateDerivative_eq_zero_l267 {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest Set.univ ψ) (i : Fin d) : ∫ x, coordinateDerivative i ψ x = 0 := by
  have hdiff : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hcd : Continuous fun x => fderiv ℝ ψ x (unitVector i) :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => fderiv ℝ ψ x (unitVector i) :=
    hψ.2.1.fderiv_apply (𝕜 := ℝ) (unitVector i)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Vec d => (1 : ℝ)) (g := ψ) (v := unitVector i) (by simp)
    (by simpa using hcd.integrable_of_hasCompactSupport hcs)
    (by simpa using hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1)
    (fun x _ => differentiableAt_const _) (fun x _ => hdiff x)
  simpa [coordinateDerivative] using h

/-- `F_i ∂_j ψ` is integrable for a locally integrable `F_i` and a test function `ψ`. -/
theorem integrable_mul_coordinateDerivative_l267 {f : Vec d → ℝ} (hf : LocallyIntegrable f)
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest Set.univ ψ) (j : Fin d) :
    Integrable fun x => f x * coordinateDerivative j ψ x := by
  have hcd : Continuous fun x => coordinateDerivative j ψ x :=
    (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport fun x => coordinateDerivative j ψ x :=
    hψ.2.1.fderiv_apply (𝕜 := ℝ) (unitVector j)
  simpa [smul_eq_mul] using hf.integrable_smul_right_of_hasCompactSupport hcd hcs

/-- `F · ∇ψ` is integrable for a field `F` with locally integrable components. -/
theorem integrable_dot_gradient_l267 {F : Vec d → Vec d}
    (hF : ∀ i, LocallyIntegrable fun x => F x i) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest Set.univ ψ) : Integrable fun x => dot (F x) (gradient ψ x) := by
  have h : (fun x => dot (F x) (gradient ψ x)) =
      fun x => ∑ i, F x i * coordinateDerivative i ψ x := by
    funext x
    simp only [dot]
    rfl
  rw [h]
  exact integrable_finsetSum _ fun i _ => integrable_mul_coordinateDerivative_l267 (hF i) hψ i

/-- `(M w) · ∇ψ` is integrable for a field `w` with locally integrable components. -/
theorem integrable_dot_mulVec_gradient_l267 (M : Mat d) {w : Vec d → Vec d}
    (hw : ∀ j, LocallyIntegrable fun x => w x j) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest Set.univ ψ) : Integrable fun x => dot (M *ᵥ w x) (gradient ψ x) := by
  have h : (fun x => dot (M *ᵥ w x) (gradient ψ x)) =
      fun x => ∑ i, ∑ j, M i j * (w x j * coordinateDerivative i ψ x) := by
    funext x
    simp only [dot, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
    rfl
  rw [h]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_mul_coordinateDerivative_l267 (hw j) hψ i).const_mul (M i j)

/-- `∫ c · ∇ψ = 0` for a constant vector `c` and a test function `ψ`. -/
theorem integral_dot_const_gradient_eq_zero_l267 {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest Set.univ ψ) (c : Vec d) : ∫ x, dot c (gradient ψ x) = 0 := by
  have h : (fun x => dot c (gradient ψ x)) = fun x => ∑ i, c i * coordinateDerivative i ψ x := by
    funext x
    simp only [dot]
    rfl
  rw [h, integral_finsetSum _ fun i _ =>
    (integrable_mul_coordinateDerivative_l267 (locallyIntegrable_const (c i)) hψ i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_coordinateDerivative_eq_zero_l267 hψ i, mul_zero]

/-- `(M v) · w = (M w) · v` for a symmetric matrix `M`. -/
theorem dot_mulVec_comm_of_symm_l267 {M : Mat d} (hM : M.transpose = M) (v w : Vec d) :
    dot (M *ᵥ v) w = dot (M *ᵥ w) v := by
  have h : ∀ i j, M j i = M i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hM i) j
  simp only [dot, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h]
  ring

variable {Λ : ℝ}

/-- Departure from the printed proof (erratum E-4.27-S6): the commutator field `Ξ_e = (a − ā)(e + ∇φ_e)`, which
Step 6 of the erratum localizes in place of the printed `∇φ_e`. New: the printed proof has no
`Ξ_e`. -/
def p427Xi {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (a : CoefficientField d Λ) (e x : Vec d) : Vec d :=
  a.field x *ᵥ (e + (S.corrector e).grad a x) - S.homogenized *ᵥ (e + (S.corrector e).grad a x)

/-- Departure from the printed proof (erratum E-4.27-S6), item 4: for a test function `ψ`, the corrector equation
tested with `ψ` (`∫ ∇ψ · a(e + ∇φ_e) = 0`) and `∫ ∇ψ · āe = 0` give
`∫ ā∇φ_e · ∇ψ = −∫ Ξ_e · ∇ψ` almost surely. New: the printed proof does not use the corrector
equation here. -/
theorem integral_homogenized_grad_dot_eq_neg_xi_l267 {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) {ψ : Vec d → ℝ} (hψ : IsSpatialTest Set.univ ψ) :
    ∀ᵐ a ∂P, ∫ x, dot (S.homogenized *ᵥ (S.corrector e).grad a x) (gradient ψ x) =
      -∫ x, dot (p427Xi S a e x) (gradient ψ x) := by
  filter_upwards [(S.corrector e).harmonic, (S.corrector e).weak_gradient] with a ha hw
  have hg : ∀ j, LocallyIntegrable fun x => (S.corrector e).grad a x j := fun j => by
    have := (hw j).2.1
    rwa [locallyIntegrableOn_univ] at this
  have hF : ∀ i, LocallyIntegrable fun x => (a.field x *ᵥ (e + (S.corrector e).grad a x)) i :=
    fun i => by
      have := ha.1 i
      rwa [locallyIntegrableOn_univ] at this
  have h0 : ∫ x, dot (a.field x *ᵥ (e + (S.corrector e).grad a x)) (gradient ψ x) = 0 := by
    have := ha.2.2 ψ hψ
    simpa using this
  have hA := integrable_dot_mulVec_gradient_l267 S.homogenized
    (w := fun x => e + (S.corrector e).grad a x)
    (fun j => (locallyIntegrable_const (e j)).add (hg j)) hψ
  have hB := integrable_dot_mulVec_gradient_l267 S.homogenized (w := fun _ => e)
    (fun j => locallyIntegrable_const (e j)) hψ
  have hFi := integrable_dot_gradient_l267 hF hψ
  have hc := integral_dot_const_gradient_eq_zero_l267 hψ (S.homogenized *ᵥ e)
  have e1 : (fun x => dot (S.homogenized *ᵥ (S.corrector e).grad a x) (gradient ψ x)) =
      fun x => dot (S.homogenized *ᵥ (e + (S.corrector e).grad a x)) (gradient ψ x) -
        dot (S.homogenized *ᵥ e) (gradient ψ x) := by
    funext x
    simp only [dot, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  have e2 : (fun x => dot (p427Xi S a e x) (gradient ψ x)) =
      fun x => dot (a.field x *ᵥ (e + (S.corrector e).grad a x)) (gradient ψ x) -
        dot (S.homogenized *ᵥ (e + (S.corrector e).grad a x)) (gradient ψ x) := by
    funext x
    simp only [p427Xi, dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [e1, e2, integral_sub hA hB, integral_sub hFi hA, h0, hc]
  ring

/-- Departure from the printed proof (erratum E-4.27-S6), item 4: `∇Ψ = η^ā ∇G^ā` as vectors. -/
theorem gradient_p427Psi_eq (Q : Mat d) {η : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0) (b : ℝ) (x : Vec d) :
    gradient (p427Psi Q η b) x = p427Cutoff Q η x • gradient (p427Green Q) x := by
  funext i
  show coordinateDerivative i (p427Psi Q η b) x =
    p427Cutoff Q η x * coordinateDerivative i (p427Green Q) x
  exact coordinateDerivative_p427Psi_eq Q ha hη h0 b i x

/-- Departure from the printed proof (erratum E-4.27-S6), item 4: the commutator form of the `k`-th term of
(4.159) in the metric of `ā`, `Y = ∫ η^ā ā∇G^ā · ∇φ_e = −∫ ∇Ψ · Ξ_e` almost surely, for the
potential `Ψ` of a smooth radial profile `η̂` vanishing on `(-∞, a₀)` and on `[b, ∞)`. -/
theorem p427_term_eq_neg_integral_xi {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) {Q : Mat d} (hQ : IsUnit Q.det) {η : ℝ → ℝ}
    {a₀ b : ℝ} (ha₀ : 0 < a₀) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a₀ → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) :
    ∀ᵐ a ∂P, ∫ x, p427Cutoff Q η x *
        dot (S.homogenized *ᵥ gradient (p427Green Q) x) ((S.corrector e).grad a x) =
      -∫ x, dot (p427Xi S a e x) (gradient (p427Psi Q η b) x) := by
  filter_upwards [integral_homogenized_grad_dot_eq_neg_xi_l267 S e
    (isSpatialTest_p427Psi hQ ha₀ hη h0 h1)] with a h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [gradient_p427Psi_eq Q ha₀ hη h0 b x, dot_mulVec_comm_of_symm_l267 S.symmetric]
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ## Step 5: the split (4.161) at a time `T`, paired with a field -/

/-- `Φ_t(−z) = Φ_t(z)`. -/
theorem euclideanHeatKernel_neg_l267 (t : ℝ) (z : Vec d) :
    euclideanHeatKernel t (-z) = euclideanHeatKernel t z := by
  simp [euclideanHeatKernel, euclideanSq, dot]

/-- The two forms of the heat semigroup agree at positive times. -/
theorem heatKernelConvolution_eq_heatSmooth_l267 {t : ℝ} (ht : 0 < t) (K : Vec d → ℝ)
    (y : Vec d) : heatKernelConvolution t K y = heatSmooth t K y := by
  simp only [heatKernelConvolution, ht.ne', ↓reduceIte]
  rw [heatSmooth_eq_integral]
  have h := integral_sub_left_eq_self (μ := (volume : Measure (Vec d)))
    (fun x => K x * euclideanHeatKernel t (x - y)) y
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [show y - z - y = -z by abel, euclideanHeatKernel_neg_l267]
  ring

/-- **(4.161) at a point, for a time `T`** (filled gap): `Φ(T) ∗ χ − χ = ∫_0^T Φ(t) ∗ Δχ dt` for
`χ ∈ C_c^∞`. -/
theorem heatSmooth_sub_eq_integral_l267 {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) {T : ℝ} (hT : 0 < T) (y : Vec d) :
    heatSmooth T χ y - χ y = ∫ t in (0 : ℝ)..T, heatSmooth t (coordLaplacian χ) y := by
  have h2 : ContDiff ℝ 2 χ := by simpa using contDiff_infty.mp hχ 2
  rw [← heatKernelConvolution_eq_heatSmooth_l267 hT, heatKernelConvolution_sub_initial
    h2 hcχ y hT.le]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le hT.le] at ht
  rw [heatKernelConvolution_eq_heatSmooth_l267 ht.1]
  rfl

/-- **Uniform Gaussian decay of heat-smoothed functions supported in a cube** (filled gap): for
`0 < s ≤ T`, `|f| ≤ M` and `f = 0` outside the cube `‖z‖ ≤ ρ` (sup norm),
`|Φ(s) ∗ f (x)| ≤ M 2^{d/2} exp(ρ²/(8T)) exp(−‖x‖²/(16T))`. -/
theorem abs_heatSmooth_le_l267 {s T ρ : ℝ} (hs : 0 < s) (hsT : s ≤ T) {f : Vec d → ℝ} {M : ℝ}
    (hM : ∀ z, |f z| ≤ M) (hsupp : ∀ z, f z ≠ 0 → ‖z‖ ≤ ρ) (x : Vec d) :
    |heatSmooth s f x| ≤ M * 2 ^ ((d : ℝ) / 2) * Real.exp (ρ ^ 2 / (8 * T)) *
      Real.exp (-(‖x‖ ^ 2) / (16 * T)) := by
  rw [heatSmooth_eq_integral]
  have hT : 0 < T := hs.trans_le hsT
  have hs2 : 0 < 2 * s := by positivity
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set E := Real.exp (ρ ^ 2 / (8 * T)) * Real.exp (-(‖x‖ ^ 2) / (16 * T)) with hE
  have hpt : ∀ y, ‖euclideanHeatKernel s y * f (x - y)‖ ≤
      M * 2 ^ ((d : ℝ) / 2) * E * euclideanHeatKernel (2 * s) y := fun y => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg hs.le y)]
    by_cases hz : f (x - y) = 0
    · rw [hz, abs_zero, mul_zero]
      have := euclideanHeatKernel_nonneg hs2.le y
      positivity
    have hxy := hsupp _ hz
    have hab : ‖x‖ ≤ ‖y‖ + ρ := by
      have h2 : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
      linarith
    have hbe : ‖y‖ ^ 2 ≤ euclideanSq y := norm_sq_le_euclideanSq y
    have he0 : 0 ≤ euclideanSq y := (sq_nonneg _).trans hbe
    have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hxy
    have hsq : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ρ ^ 2 := by
      have h1 : ‖x‖ ^ 2 ≤ (‖y‖ + ρ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hab 2
      nlinarith [sq_nonneg (‖y‖ - ρ)]
    have hexp : Real.exp (-(euclideanSq y) / (8 * s)) ≤ E := by
      rw [hE, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : euclideanSq y / (8 * T) ≤ euclideanSq y / (8 * s) :=
        div_le_div_of_nonneg_left he0 (by positivity) (by linarith)
      have h2 : ‖x‖ ^ 2 / (16 * T) - ρ ^ 2 / (8 * T) ≤ euclideanSq y / (8 * T) := by
        have key : ‖x‖ ^ 2 - 2 * ρ ^ 2 ≤ 2 * euclideanSq y := by linarith
        have e1 : ‖x‖ ^ 2 / (16 * T) - ρ ^ 2 / (8 * T) = (‖x‖ ^ 2 - 2 * ρ ^ 2) / (16 * T) := by
          rw [div_sub_div _ _ (by positivity) (by positivity),
            div_eq_div_iff (by positivity) (by positivity)]
          ring
        have e2 : euclideanSq y / (8 * T) = 2 * euclideanSq y / (16 * T) := by
          rw [div_eq_div_iff (by positivity) (by positivity)]
          ring
        rw [e1, e2]
        exact div_le_div_of_nonneg_right key (by positivity)
      have h3 : -(euclideanSq y) / (8 * s) = -(euclideanSq y / (8 * s)) := neg_div _ _
      have h4 : -(‖x‖ ^ 2) / (16 * T) = -(‖x‖ ^ 2 / (16 * T)) := neg_div _ _
      rw [h3, h4]
      linarith
    rw [euclideanHeatKernel_eq_mul hs y]
    have hK := euclideanHeatKernel_nonneg hs2.le y
    calc 2 ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * s) y *
          Real.exp (-(euclideanSq y) / (8 * s)) * |f (x - y)|
        ≤ 2 ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * s) y * E * M := by
          gcongr
          exact hM _
      _ = _ := by ring
  calc |∫ y, euclideanHeatKernel s y * f (x - y)|
      ≤ ∫ y, M * 2 ^ ((d : ℝ) / 2) * E * euclideanHeatKernel (2 * s) y :=
        norm_integral_le_of_norm_le ((integrable_euclideanHeatKernel hs2).const_mul _)
          (Eventually.of_forall hpt)
    _ = _ := by rw [integral_const_mul, integral_euclideanHeatKernel hs2, mul_one, hE]; ring

/-- `F Φ(s) ∗ f` is integrable for `0 < s ≤ T` when `F exp(−‖x‖²/(16T))` is integrable. -/
theorem integrable_mul_heatSmooth_l267 {F : Vec d → ℝ} (hFm : AEStronglyMeasurable F volume)
    {T ρ : ℝ} (hF : Integrable fun x => F x * Real.exp (-(‖x‖ ^ 2) / (16 * T))) {f : Vec d → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) (hsupp : ∀ z, f z ≠ 0 → ‖z‖ ≤ ρ) {s : ℝ}
    (hs : 0 < s) (hsT : s ≤ T) : Integrable fun x => F x * heatSmooth s f x := by
  have hmeas : StronglyMeasurable (fun x : Vec d => heatSmooth s f x) :=
    (stronglyMeasurable_heatSmooth_uncurry hf).comp_measurable
      (measurable_id.prodMk measurable_const)
  refine (hF.norm.const_mul (M * 2 ^ ((d : ℝ) / 2) * Real.exp (ρ ^ 2 / (8 * T)))).mono'
    (hFm.mul hmeas.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos (-(‖x‖ ^ 2) / (16 * T)))]
  have h := abs_heatSmooth_le_l267 hs hsT hM hsupp x
  calc |F x| * |heatSmooth s f x| ≤ |F x| * (M * 2 ^ ((d : ℝ) / 2) * Real.exp (ρ ^ 2 / (8 * T)) *
      Real.exp (-(‖x‖ ^ 2) / (16 * T))) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

/-- **(4.161) paired with a field, at a time `T`** (fill; the printed split of Step 5,
p. 185): for `χ ∈ C_c^∞` supported in `B_ρ` and `F` with `F exp(−‖x‖²/(16T))`
integrable, `∫ F χ = ∫ F Φ(T) ∗ χ − ∫_0^T ∫ F Φ(s) ∗ Δχ ds`. The pairing is exchanged with the
time integral by Fubini's theorem. -/
theorem integral_mul_eq_heatSmooth_sub_l267 {F : Vec d → ℝ} (hFm : AEStronglyMeasurable F volume)
    {T ρ : ℝ} (hT : 0 < T) (hF : Integrable fun x => F x * Real.exp (-(‖x‖ ^ 2) / (16 * T)))
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ)
    (hsupp : ∀ z ∈ tsupport χ, ‖z‖ ≤ ρ) :
    ∫ x, F x * χ x = (∫ x, F x * heatSmooth T χ x) -
      ∫ s in (0 : ℝ)..T, ∫ x, F x * heatSmooth s (coordLaplacian χ) x := by
  have hsm := iterLaplacian_smooth hχ hcχ
  set g := coordLaplacian χ with hg
  have hgsm : ContDiff ℝ ∞ g ∧ HasCompactSupport g := hsm 1
  obtain ⟨Mg, hMg⟩ := hgsm.1.continuous.bounded_above_of_compact_support hgsm.2
  obtain ⟨Mχ, hMχ⟩ := hχ.continuous.bounded_above_of_compact_support hcχ
  have hsg : ∀ z, g z ≠ 0 → ‖z‖ ≤ ρ := fun z hz =>
    hsupp z (tsupport_iterLaplacian_subset χ 1 (subset_tsupport _ hz))
  have hsχ : ∀ z, χ z ≠ 0 → ‖z‖ ≤ ρ := fun z hz => hsupp z (subset_tsupport _ hz)
  have hmg : Measurable g := hgsm.1.continuous.measurable
  have hMg0 : 0 ≤ Mg := (abs_nonneg _).trans (hMg 0)
  have hIT : Integrable fun x => F x * heatSmooth T χ x :=
    integrable_mul_heatSmooth_l267 hFm hF hχ.continuous.measurable hMχ hsχ hT le_rfl
  set H : Vec d → ℝ → ℝ := fun x s => F x * heatPath g x s with hH
  have hint : Integrable (Function.uncurry H) (volume.prod (volume.restrict (Ioc (0 : ℝ) T))) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry H)
        (volume.prod (volume.restrict (Ioc (0 : ℝ) T))) := by
      show AEStronglyMeasurable (fun p : Vec d × ℝ => F p.1 * heatPath g p.1 p.2) _
      exact (hFm.comp_fst (ν := volume.restrict (Ioc (0 : ℝ) T))).mul
        (stronglyMeasurable_heatPath_uncurry hmg).aestronglyMeasurable
    have hbound : Integrable (fun p : Vec d × ℝ =>
        (Mg * 2 ^ ((d : ℝ) / 2) * Real.exp (ρ ^ 2 / (8 * T))) *
          (‖F p.1 * Real.exp (-(‖p.1‖ ^ 2) / (16 * T))‖ * 1))
        (volume.prod (volume.restrict (Ioc (0 : ℝ) T))) :=
      (hF.norm.mul_prod (integrable_const (1 : ℝ))).const_mul _
    refine hbound.mono' hmeas ?_
    have hae : ∀ᵐ p : Vec d × ℝ ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) T))),
        p.2 ∈ Ioc (0 : ℝ) T :=
      Measure.QuasiMeasurePreserving.ae (μa := volume.prod (volume.restrict (Ioc (0 : ℝ) T)))
        (p := fun s : ℝ => s ∈ Ioc (0 : ℝ) T) Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    obtain ⟨x, s⟩ := p
    simp only [Function.uncurry_apply_pair, hH]
    rw [heatPath_of_pos hp.1]
    have h := abs_heatSmooth_le_l267 hp.1 hp.2 hMg hsg x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc |F x| * |heatSmooth s g x|
        ≤ |F x| * (Mg * 2 ^ ((d : ℝ) / 2) * Real.exp (ρ ^ 2 / (8 * T)) *
          Real.exp (-(‖x‖ ^ 2) / (16 * T))) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring
  have hpt : ∀ x, F x * χ x = F x * heatSmooth T χ x - ∫ s in Ioc (0 : ℝ) T, H x s := fun x => by
    have h := heatSmooth_sub_eq_integral_l267 hχ hcχ hT x
    rw [← hg] at h
    have e : ∫ s in Ioc (0 : ℝ) T, H x s = F x * ∫ t in (0 : ℝ)..T, heatSmooth t g x := by
      simp only [hH]
      rw [integral_const_mul, intervalIntegral.integral_of_le hT.le]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs => heatPath_of_pos hs.1
    rw [e, ← h]
    ring
  have hI2 : Integrable (fun x => ∫ s in Ioc (0 : ℝ) T, H x s) := hint.integral_prod_left
  have hB : ∫ x, ∫ s in Ioc (0 : ℝ) T, H x s =
      ∫ s in (0 : ℝ)..T, ∫ x, F x * heatSmooth s g x := by
    rw [integral_integral_swap hint, intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [hH]
    congr 1
    funext x
    rw [heatPath_of_pos hs.1]
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_sub hIT hI2, hB]

/-! ## Step 5: Fubini for the heat semigroup, and the deterministic bound -/

/-- `Φ_{x,r}(y) = Φ_{y,r}(x)`. -/
theorem heatKernel_comm_l267 (x y : Vec d) (r : ℝ) : heatKernel x r y = heatKernel y r x := by
  simp only [heatKernel]
  rw [show y - x = -(x - y) by abel, euclideanHeatKernel_neg_l267]

/-- **Fubini for the heat semigroup** (fill, the symmetry of `Φ` used in Step 5):
`∫ F (Φ(s) ∗ g) = ∫ g (Φ(s) ∗ F)` for `g` bounded and supported in `B_ρ`, `0 < s ≤ T`, and
`F exp(−‖x‖²/(16T))` integrable. -/
theorem integral_mul_heatSmooth_comm_l267 {F : Vec d → ℝ} (hFm : AEStronglyMeasurable F volume)
    {T ρ : ℝ} (hF : Integrable fun x => F x * Real.exp (-(‖x‖ ^ 2) / (16 * T)))
    {g : Vec d → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ z, |g z| ≤ M)
    (hsupp : ∀ z, g z ≠ 0 → ‖z‖ ≤ ρ) {s : ℝ} (hs : 0 < s) (hsT : s ≤ T) :
    ∫ x, F x * heatSmooth s g x = ∫ y, g y * heatSmooth s F y := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  set K : Vec d × Vec d → ℝ := fun p => F p.1 * (heatKernel p.1 (Real.sqrt s) p.2 * g p.2)
    with hK
  have hKm : AEStronglyMeasurable K (volume.prod volume) :=
    (hFm.comp_fst).mul (((measurable_heatKernel_prod (Real.sqrt s)).mul
      (hg.comp measurable_snd)).aestronglyMeasurable)
  have hI : Integrable fun x => F x * heatSmooth s (fun z => |g z|) x :=
    integrable_mul_heatSmooth_l267 hFm hF hg.abs (M := M) (fun z => by rw [abs_abs]; exact hM z)
      (fun z hz => hsupp z (fun h0 => hz (by simp [h0]))) hs hsT
  have hKi : Integrable K (volume.prod volume) := by
    refine (integrable_prod_iff hKm).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · refine ((integrable_heatKernel x hr).const_mul (|F x| * M)).mono'
        (show Measurable fun y => F x * (heatKernel x (Real.sqrt s) y * g y) from
          measurable_const.mul ((measurable_heatKernel x (Real.sqrt s)).mul
            hg)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      have hk := heatKernel_nonneg x (Real.sqrt s) y
      simp only [hK, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
      have h1 := mul_le_mul_of_nonneg_left (hM y) (mul_nonneg (abs_nonneg (F x)) hk)
      nlinarith [abs_nonneg (F x), abs_nonneg (g y)]
    · refine hI.norm.congr (Eventually.of_forall fun x => ?_)
      have h0 : 0 ≤ heatSmooth s (fun z => |g z|) x := by
        rw [heatSmooth_eq_integral_heatKernel hs]
        exact integral_nonneg fun y => mul_nonneg (heatKernel_nonneg _ _ _) (abs_nonneg _)
      simp only [hK, Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _)]
      rw [abs_of_nonneg h0, heatSmooth_eq_integral_heatKernel hs, ← integral_const_mul]
  have e1 : ∫ x, F x * heatSmooth s g x = ∫ x, ∫ y, K (x, y) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hK]
    rw [heatSmooth_eq_integral_heatKernel hs, ← integral_const_mul]
  have e2 : ∫ y, g y * heatSmooth s F y = ∫ y, ∫ x, K (x, y) := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hK]
    rw [heatSmooth_eq_integral_heatKernel hs, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [heatKernel_comm_l267 y x]
    ring
  rw [e1, e2, integral_integral_swap hKi]

/-- The time-space integrand `M |Φ(s) ∗ F (y)|` of Step 5 on `(0, T] × B_ρ`. -/
def p427StepIntegrand (F : Vec d → ℝ) (T M : ℝ) (p : ℝ × Vec d) : ℝ :=
  if p.1 ∈ Ioc (0 : ℝ) T then M * |heatSmooth p.1 F p.2| else 0

/-- **The deterministic bound of Step 5** (fill, p. 186 before Lemma A.4):
`|∫_0^T ∫ F (Φ(s) ∗ g)| ≤ ∫_{(0,T] × B_ρ} M |Φ(s) ∗ F (y)| dy ds`, for `|g| ≤ M` supported in
the Euclidean ball `B_ρ`, when the right side is integrable. -/
theorem abs_integral_time_le_l267 {F : Vec d → ℝ} (hFm : AEStronglyMeasurable F volume)
    {T ρ : ℝ} (hT : 0 < T) (hF : Integrable fun x => F x * Real.exp (-(‖x‖ ^ 2) / (16 * T)))
    {g : Vec d → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ z, |g z| ≤ M)
    (hsupp : ∀ z, g z ≠ 0 → z ∈ ball (0 : Vec d) ρ)
    (hX : Integrable (p427StepIntegrand F T M)
      ((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (ball (0 : Vec d) ρ)))) :
    |∫ s in (0 : ℝ)..T, ∫ x, F x * heatSmooth s g x| ≤
      ∫ p, p427StepIntegrand F T M p
        ∂((volume.restrict (Ioc (0 : ℝ) T)).prod (volume.restrict (ball (0 : Vec d) ρ))) := by
  set K := ball (0 : Vec d) ρ with hKdef
  have hsupp' : ∀ z, g z ≠ 0 → ‖z‖ ≤ ρ := fun z hz =>
    mem_closedBall_zero_iff.mp (ball_subset_closedBall 0 ρ (hsupp z hz))
  rw [integral_prod _ hX, intervalIntegral.integral_of_le hT.le]
  refine (abs_integral_le_integral_abs (μ := volume.restrict (Ioc (0 : ℝ) T))
    (f := fun s => ∫ x, F x * heatSmooth s g x)).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) hX.integral_prod_left ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hX.prod_right_ae] with s hs hsec
  simp only [p427StepIntegrand, hs, ↓reduceIte] at hsec ⊢
  rw [integral_mul_heatSmooth_comm_l267 hFm hF hg hM hsupp' hs.1 hs.2]
  have hzero : ∀ y ∉ K, g y * heatSmooth s F y = 0 := fun y hy => by
    by_cases h0 : g y = 0
    · rw [h0, zero_mul]
    · exact absurd (hsupp y h0) hy
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (f := fun y => g y * heatSmooth s F y) hsec
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM y) (abs_nonneg _)

/-! ## Step 5: heat averages of `Ξ_e` -/

section XiAverages

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)}

/-- Departure from the printed proof (erratum E-4.27-S6): `Ξ_e = (a(e + ∇φ_e) − āe) − ā∇φ_e`, the flux of (4.3)
minus `ā` times the gradient of (4.2). -/
theorem p427Xi_eq_flux_sub (S : HomogenizationData P) (a : CoefficientField d Λ) (e x : Vec d) :
    p427Xi S a e x = (a.field x *ᵥ (e + (S.corrector e).grad a x) - S.homogenized *ᵥ e) -
      S.homogenized *ᵥ (S.corrector e).grad a x := by
  simp only [p427Xi, Matrix.mulVec_add]
  abel

/-- Departure from the printed proof (erratum E-4.27-S6): the jointly measurable version of `Ξ_e`, with the
version `coefficientVersion` of the coefficient field (as `fluxVersion` for Theorem 4.24). -/
def p427XiVersion (S : HomogenizationData P) (a : CoefficientField d Λ) (e x : Vec d) : Vec d :=
  coefficientVersion a x *ᵥ (e + (S.corrector e).grad a x) -
    S.homogenized *ᵥ (e + (S.corrector e).grad a x)

/-- Departure from the printed proof (erratum E-4.27-S6): the version of `Ξ_e` is jointly measurable. -/
theorem measurable_p427XiVersion (S : HomogenizationData P) (e : Vec d) (j : Fin d) :
    Measurable (Function.uncurry fun a x => p427XiVersion S a e x j) := by
  have hG : Measurable fun p : CoefficientField d Λ × Vec d =>
      e + (S.corrector e).grad p.1 p.2 := measurable_const.add (S.corrector e).measurable_grad
  have h1 := measurable_mulVec_coefficientVersion hG
  have h2 : Measurable fun p : CoefficientField d Λ × Vec d =>
      S.homogenized *ᵥ (e + (S.corrector e).grad p.1 p.2) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin S.homogenized)).measurable.comp hG
  exact (measurable_pi_apply j).comp (h1.sub h2)

/-- Departure from the printed proof (erratum E-4.27-S6): the version of `Ξ_e` agrees with `Ξ_e` almost
everywhere in space, for every coefficient field. -/
theorem ae_p427XiVersion_eq (S : HomogenizationData P) (a : CoefficientField d Λ) (e : Vec d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), p427XiVersion S a e x = p427Xi S a e x := by
  filter_upwards [ae_coefficientVersion_eq a] with x hx
  simp only [p427XiVersion, p427Xi, hx]

/-- Departure from the printed proof (erratum E-4.27-S6): the heat averages of `Ξ_e` and of its version agree. -/
theorem integral_heatKernel_mul_p427XiVersion (S : HomogenizationData P) (a : CoefficientField d Λ)
    (e y : Vec d) (r : ℝ) (j : Fin d) :
    ∫ x, heatKernel y r x * p427XiVersion S a e x j = ∫ x, heatKernel y r x * p427Xi S a e x j := by
  refine integral_congr_ae ?_
  filter_upwards [ae_p427XiVersion_eq S a e] with x hx
  rw [hx]

/-- Departure from the printed proof (erratum E-4.27-S6): the heat average of `Ξ_e` is measurable in the
coefficient field. -/
theorem measurable_integral_heatKernel_mul_p427Xi (S : HomogenizationData P) (e y : Vec d)
    (r : ℝ) (j : Fin d) :
    Measurable fun a => ∫ x, heatKernel y r x * p427Xi S a e x j := by
  have h := measurable_integral_heatKernel_mul (measurable_p427XiVersion S e j)
    (measurable_const (a := y)) (measurable_const (a := r))
  have e1 : (fun a => ∫ x, heatKernel y r x * p427Xi S a e x j) =
      fun a => ∫ x, heatKernel y r x * p427XiVersion S a e x j :=
    funext fun a => (integral_heatKernel_mul_p427XiVersion S a e y r j).symm
  rw [e1]
  exact h

/-- Departure from the printed proof (erratum E-4.27-S6), item 5: a heat average of a component of `Ξ_e` is at
most the heat average of the flux plus `Λ` times the heat average of the gradient, when
`|ā v| ≤ Λ |v|`. -/
theorem abs_integral_heatKernel_mul_p427Xi_le (S : HomogenizationData P)
    (a : CoefficientField d Λ) (e y : Vec d) (r : ℝ) (j : Fin d)
    (hA : ∀ v, euclideanNorm (S.homogenized *ᵥ v) ≤ Λ * euclideanNorm v)
    (hf : Integrable fun x => heatKernel y r x •
      (a.field x *ᵥ (e + (S.corrector e).grad a x) - S.homogenized *ᵥ e))
    (hg : Integrable fun x => heatKernel y r x • (S.corrector e).grad a x) :
    |∫ x, heatKernel y r x * p427Xi S a e x j| ≤
      euclideanNorm (∫ x, heatKernel y r x •
        (a.field x *ᵥ (e + (S.corrector e).grad a x) - S.homogenized *ᵥ e)) +
      Λ * euclideanNorm (∫ x, heatKernel y r x • (S.corrector e).grad a x) := by
  set L : Vec d →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin S.homogenized)) with hL
  have hLapp : ∀ v : Vec d, L v = (S.homogenized *ᵥ v) j := fun v => rfl
  have hf1 : Integrable fun x => heatKernel y r x *
      (a.field x *ᵥ (e + (S.corrector e).grad a x) - S.homogenized *ᵥ e) j := by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).integrable_comp hf
    simpa using this
  have hg1 := L.integrable_comp hg
  have hpt : (fun x => heatKernel y r x * p427Xi S a e x j) = fun x =>
      heatKernel y r x * (a.field x *ᵥ (e + (S.corrector e).grad a x) - S.homogenized *ᵥ e) j -
        L (heatKernel y r x • (S.corrector e).grad a x) := by
    funext x
    rw [hLapp, Matrix.mulVec_smul, p427Xi_eq_flux_sub]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hpt, integral_sub hf1 hg1, L.integral_comp_comm hg, hLapp]
  have h1 := abs_integral_heatKernel_mul_apply_le hf j
  have h2 := abs_apply_le_euclideanNorm (S.homogenized *ᵥ ∫ x, heatKernel y r x •
    (S.corrector e).grad a x) j
  have h3 := hA (∫ x, heatKernel y r x • (S.corrector e).grad a x)
  calc _ ≤ |∫ x, heatKernel y r x *
          (a.field x *ᵥ (e + (S.corrector e).grad a x) - S.homogenized *ᵥ e) j| +
        |(S.homogenized *ᵥ ∫ x, heatKernel y r x • (S.corrector e).grad a x) j| := abs_sub _ _
    _ ≤ _ := by linarith

end XiAverages

/-- Departure from the printed proof (erratum E-4.27-S6), item 5: **the heat averages of `Ξ_e` at large times**,
by (4.3) for the flux and (4.2) for the gradient (p. 124, `r ≥ 1`):
`|∫ Φ_{y,r} Ξ_{e,j}| ≤ O_σ(C r^{-d/2})`. -/
theorem p427_xi_heat_large_l267 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ2 : σ < 2) :
    ∃ C, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec d), euclideanNorm e < 1 →
      ∀ (j : Fin d) (y : Vec d) (r : ℝ), 1 ≤ r →
        AEOsBound P (fun a => |∫ x, heatKernel y r x * p427Xi S a e x j|) σ
          (C * r ^ (-(d : ℝ) / 2)) := by
  obtain ⟨Cg, hCg0, hCg⟩ := theorem_4_1_gradient hd hΛ hσ0 hσ2
  obtain ⟨Cf, hCf0, hCf⟩ := theorem_4_1_flux hd hΛ hσ0 hσ2
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨2 * 2 ^ σ⁻¹ * (Cf + Λ * Cg), by positivity, ?_⟩
  intro P hP S e he j y r hr
  have := hP.1
  have hB := S.homogenizedMatrixBounds hΛ0.le
  have hA : ∀ v, euclideanNorm (S.homogenized *ᵥ v) ≤ Λ * euclideanNorm v :=
    euclideanNorm_homogenized_mulVec_le S.symmetric hB hΛ0.le
  obtain ⟨hgi, hgo⟩ := hCg P hP S e he y r hr
  obtain ⟨hfi, hfo⟩ := hCf P hP S e he y r hr
  have hsum := hfo.add_le_sum (hgo.const_mul hΛ0)
  have hm := (measurable_integral_heatKernel_mul_p427Xi S e y r j).abs
  refine (hsum.of_le_ae hm.aemeasurable ?_).mono_scale (le_of_eq (by ring))
  filter_upwards [hgi, hfi] with a hga hfa
  exact abs_integral_heatKernel_mul_p427Xi_le S a e y r j hA hfa hga

/-- Departure from the printed proof (erratum E-4.27-S6): `|Ξ_{e,j}| ≤ 2Λ |e + ∇φ_e|`, by the bounds on `a` and
on `ā`. -/
theorem abs_p427Xi_le_l267 {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (a : CoefficientField d Λ) (e x : Vec d) (j : Fin d)
    (hΛ0 : 0 ≤ Λ) (hB : HomogenizedMatrixBounds S.homogenized Λ) :
    |p427Xi S a e x j| ≤ 2 * Λ * euclideanNorm (e + (S.corrector e).grad a x) := by
  set G := e + (S.corrector e).grad a x with hG
  have h1 := abs_apply_le_euclideanNorm (p427Xi S a e x) j
  have h2 := BaseExponent.euclideanNorm_sub_le (a.field x *ᵥ G) (S.homogenized *ᵥ G)
  have h3 := euclideanNorm_homogenized_mulVec_le (a.symmetric x) (a.elliptic x) hΛ0 G
  have h4 := euclideanNorm_homogenized_mulVec_le S.symmetric hB hΛ0 G
  have e1 : p427Xi S a e x = a.field x *ᵥ G - S.homogenized *ᵥ G := rfl
  rw [e1] at h1 ⊢
  linarith

/-- `0 ≤ |v|²`. -/
theorem euclideanSq_nonneg_l267 (v : Vec d) : 0 ≤ euclideanSq v := by
  rw [← BaseExponent.euclideanNorm_sq]
  exact sq_nonneg _

/-- `x ↦ |G(x)|²` is measurable for a measurable field. -/
theorem measurable_euclideanSq_comp_l267 {G : Vec d → Vec d} (hG : Measurable G) :
    Measurable fun x => euclideanSq (G x) := by
  have e : (fun x => euclideanSq (G x)) = fun x => ∑ i, G x i ^ 2 :=
    funext fun x => by rw [euclideanSq_eq_sum_sq]
  rw [e]
  exact Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp hG).pow_const 2

/-- `√(u + v) ≤ √u + √v`. -/
theorem sqrt_add_le_l267 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  have h : u + v ≤ (Real.sqrt u + Real.sqrt v) ^ 2 := by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v]
  calc Real.sqrt (u + v) ≤ Real.sqrt ((Real.sqrt u + Real.sqrt v) ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt u + Real.sqrt v := Real.sqrt_sq (by positivity)

/-- **Small heat times in `d = 2`** (fill for Step 5, where (4.2)-(4.3) need `r ≥ 1`): for
`0 < s ≤ 1`, `Φ_s ≤ s^{-1} Φ_1` and `|G| ≤ (λ² + |G|²)/(2λ)` with `λ = s^{-1/2}(1 + E)^{1/2}` give
`∫ Φ_{y,√s} |G| ≤ s^{-1/2} (1 + E)^{1/2}`, `E = ∫ Φ_{y,1} |G|²`. -/
theorem integral_heatKernel_mul_norm_le_small_l267 {G : Vec 2 → Vec 2} (hG : Measurable G)
    (y : Vec 2) (hG2 : Integrable fun x => heatKernel y 1 x * euclideanSq (G x)) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) :
    Integrable (fun x => heatKernel y (Real.sqrt s) x * euclideanNorm (G x)) ∧
      ∫ x, heatKernel y (Real.sqrt s) x * euclideanNorm (G x) ≤
        s ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + ∫ x, heatKernel y 1 x * euclideanSq (G x)) := by
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  set E := ∫ x, heatKernel y 1 x * euclideanSq (G x) with hE
  have hE0 : 0 ≤ E :=
    integral_nonneg fun x => mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg_l267 _)
  set q := s ^ (-(1 / 2 : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hs _
  have hq2 : q ^ 2 = s⁻¹ := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    norm_num [Real.rpow_neg_one]
  set w := Real.sqrt (1 + E) with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hw2 : w ^ 2 = 1 + E := Real.sq_sqrt (by linarith)
  set l := q * w with hl
  have hl0 : 0 < l := mul_pos hq0 hw0
  have hk : ∀ x, heatKernel y (Real.sqrt s) x ≤ s⁻¹ * heatKernel y 1 x := fun x => by
    have h := euclideanHeatKernel_le_mul (d := 2) hs hs1 (x - y)
    simp only [heatKernel, Real.sq_sqrt hs.le, one_pow]
    convert h using 2
    norm_num
  have hnm : Measurable fun x => euclideanNorm (G x) := by
    have e : (fun x => euclideanNorm (G x)) = fun x => Real.sqrt (euclideanSq (G x)) :=
      funext fun x => by rw [euclideanNorm]
    rw [e]
    exact (measurable_euclideanSq_comp_l267 hG).sqrt
  have hpt : ∀ x, heatKernel y (Real.sqrt s) x * euclideanNorm (G x) ≤
      (l ^ 2 * heatKernel y (Real.sqrt s) x +
        s⁻¹ * (heatKernel y 1 x * euclideanSq (G x))) / (2 * l) := fun x => by
    have hk0 := heatKernel_nonneg y (Real.sqrt s) x
    have hn0 := BaseExponent.euclideanNorm_nonneg (G x)
    rw [le_div_iff₀ (by positivity), ← BaseExponent.euclideanNorm_sq]
    have h1 : 2 * l * euclideanNorm (G x) ≤ l ^ 2 + euclideanNorm (G x) ^ 2 := by
      nlinarith [sq_nonneg (l - euclideanNorm (G x))]
    have h2 := mul_le_mul_of_nonneg_right (hk x) (sq_nonneg (euclideanNorm (G x)))
    nlinarith [mul_le_mul_of_nonneg_left h1 hk0, h2]
  have hB : Integrable fun x => (l ^ 2 * heatKernel y (Real.sqrt s) x +
      s⁻¹ * (heatKernel y 1 x * euclideanSq (G x))) / (2 * l) :=
    (((integrable_heatKernel y hr).const_mul (l ^ 2)).add (hG2.const_mul s⁻¹)).div_const _
  have hI : Integrable fun x => heatKernel y (Real.sqrt s) x * euclideanNorm (G x) :=
    hB.mono' ((measurable_heatKernel y _).mul hnm).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _ _)
          (BaseExponent.euclideanNorm_nonneg _))]
        exact hpt x)
  have hIB : ∫ x, (l ^ 2 * heatKernel y (Real.sqrt s) x +
      s⁻¹ * (heatKernel y 1 x * euclideanSq (G x))) / (2 * l) = (l ^ 2 + s⁻¹ * E) / (2 * l) := by
    rw [integral_div, integral_add ((integrable_heatKernel y hr).const_mul _) (hG2.const_mul _),
      integral_const_mul, integral_const_mul, integral_heatKernel y hr, mul_one]
  refine ⟨hI, (integral_mono hI hB hpt).trans ?_⟩
  rw [hIB, div_le_iff₀ (by positivity), ← hq2, hl]
  have h3 : q ^ 2 * w ^ 2 = q ^ 2 * (1 + E) := by rw [hw2]
  nlinarith [h3, sq_nonneg q]

/-- Departure from the printed proof (erratum E-4.27-S6), item 5: **the heat averages of `Ξ_e` at small times**
in `d = 2` (fill; the printed (4.162) integrates (4.2) down to `t = 0`, while Theorem 4.1 holds
for `r ≥ 1` only): for `0 < s ≤ 1`, `|∫ Φ_{y,√s} Ξ_{e,j}| ≤ O_σ(C s^{-1/2})`, from
`|Ξ_e| ≤ 2Λ |e + ∇φ_e|`, `integral_heatKernel_mul_norm_le_small_l267` and (4.4) at `r = 1`
(`theorem_4_1_energy` at the exponent `σ/2 < 1`, whose square root is `O_σ`). -/
theorem p427_xi_heat_small_l267 {Λ : ℝ} (hΛ : 1 < Λ) {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    ∃ C, 0 < C ∧ ∀ (P : Measure (CoefficientField 2 Λ)), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e < 1 →
      ∀ (j : Fin 2) (y : Vec 2) (s : ℝ), 0 < s → s ≤ 1 →
        AEOsBound P (fun a => |∫ x, heatKernel y (Real.sqrt s) x * p427Xi S a e x j|) σ
          (C * s ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨Ce, hCe0, hCe⟩ := theorem_4_1_energy (d := 2) le_rfl hΛ (s := σ / 2) (by positivity)
    (by linarith)
  have hΛ0 : 0 < Λ := by linarith
  set c₁ := Real.sqrt (1 + Λ) with hc₁
  have hc₁0 : 0 < c₁ := Real.sqrt_pos.mpr (by linarith)
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K := 2 * 2 ^ σ⁻¹ * (c₁ / Real.log 2 ^ σ⁻¹ + Real.sqrt 2 * Ce ^ (1 / 2 : ℝ)) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨2 * Λ * K, by positivity, ?_⟩
  intro P hP S e he j y s hs hs1
  have := hP.1
  obtain ⟨hint, hos⟩ := hCe P hP S e he y 1 le_rfl
  have h1 : Ce * (1 : ℝ) ^ (-((2 : ℕ) : ℝ) / 2) = Ce := by rw [Real.one_rpow, mul_one]
  rw [h1] at hos
  obtain ⟨Y, hXY, hY0, hYos⟩ := hos.exists_nonneg (Eventually.of_forall fun a => abs_nonneg _)
  have hYh := hYos.rpow hY0 (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show σ / 2 / (1 / 2) = σ by ring] at hYh
  have hc := osBound_of_le_const (P := P) (X := fun _ => c₁) measurable_const hσ0 hc₁0
    (Eventually.of_forall fun _ => le_rfl)
  have hsum := osBound_add_le_sum hc (hYh.const_mul (Real.sqrt_pos.mpr two_pos))
  set q := s ^ (-(1 / 2 : ℝ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hs _
  have hZ := hsum.const_mul (mul_pos (mul_pos two_pos hΛ0) hq0)
  have hm := (measurable_integral_heatKernel_mul_p427Xi S e y (Real.sqrt s) j).abs
  refine (AEOsBound.of_le_ae ⟨hZ.1.aemeasurable, hZ.2⟩ hm.aemeasurable ?_).mono_scale
    (le_of_eq (by ring))
  have hB := S.homogenizedMatrixBounds hΛ0.le
  filter_upwards [hint, hXY] with a hia hXa
  set G : Vec 2 → Vec 2 := fun x => e + (S.corrector e).grad a x with hG
  have hGm : Measurable G := measurable_const.add
    ((S.corrector e).measurable_grad.comp (measurable_const.prodMk measurable_id))
  have hG2 : Integrable fun x => heatKernel y 1 x * euclideanSq (G x) :=
    hia.mono' ((measurable_heatKernel y 1).mul
      (measurable_euclideanSq_comp_l267 hGm)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _ _)
          (euclideanSq_nonneg_l267 _))]
        exact mul_le_mul_of_nonneg_left (a.elliptic x (G x)).1 (heatKernel_nonneg _ _ _))
  obtain ⟨hI, hIle⟩ := integral_heatKernel_mul_norm_le_small_l267 hGm y hG2 hs hs1
  have hXi : ∀ x, |p427Xi S a e x j| ≤ 2 * Λ * euclideanNorm (G x) := fun x =>
    abs_p427Xi_le_l267 S a e x j hΛ0.le hB
  have hiii : |∫ x, heatKernel y (Real.sqrt s) x * p427Xi S a e x j| ≤
      2 * Λ * ∫ x, heatKernel y (Real.sqrt s) x * euclideanNorm (G x) := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hI.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _)]
    have := mul_le_mul_of_nonneg_left (hXi x) (heatKernel_nonneg y (Real.sqrt s) x)
    linarith
  set X := ∫ x, heatKernel y 1 x *
    (1 / 2 * dot (G x) (a.field x *ᵥ G x) - 1 / 2 * dot e (S.homogenized *ᵥ e)) with hX
  have hXY' : |X| = Y a := hXa
  have hE1 : ∫ x, heatKernel y 1 x * euclideanSq (G x) ≤
      ∫ x, heatKernel y 1 x * dot (G x) (a.field x *ᵥ G x) :=
    integral_mono hG2 hia fun x =>
      mul_le_mul_of_nonneg_left (a.elliptic x (G x)).1 (heatKernel_nonneg _ _ _)
  have hX2 : ∫ x, heatKernel y 1 x * dot (G x) (a.field x *ᵥ G x) =
      2 * X + dot e (S.homogenized *ᵥ e) := by
    have e2 : (fun x => heatKernel y 1 x *
        (1 / 2 * dot (G x) (a.field x *ᵥ G x) - 1 / 2 * dot e (S.homogenized *ᵥ e))) =
        fun x => 1 / 2 * (heatKernel y 1 x * dot (G x) (a.field x *ᵥ G x)) -
          1 / 2 * dot e (S.homogenized *ᵥ e) * heatKernel y 1 x := by
      funext x
      ring
    rw [hX, e2, integral_sub (hia.const_mul _) ((integrable_heatKernel y one_pos).const_mul _),
      integral_const_mul, integral_const_mul, integral_heatKernel y one_pos]
    ring
  have hee : dot e (S.homogenized *ᵥ e) ≤ Λ := by
    have h1 := (hB e).2
    have h2 := BaseExponent.euclideanNorm_sq e
    have h3 := BaseExponent.euclideanNorm_nonneg e
    have h4 : euclideanSq e ≤ 1 := by nlinarith
    nlinarith
  have hE2 : ∫ x, heatKernel y 1 x * euclideanSq (G x) ≤ 2 * Y a + Λ := by
    have := le_abs_self X
    linarith
  have hv : Real.sqrt (1 + ∫ x, heatKernel y 1 x * euclideanSq (G x)) ≤
      c₁ + Real.sqrt 2 * Y a ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (Y a)]
    calc Real.sqrt (1 + ∫ x, heatKernel y 1 x * euclideanSq (G x))
        ≤ Real.sqrt ((1 + Λ) + 2 * Y a) := Real.sqrt_le_sqrt (by linarith)
      _ ≤ _ := sqrt_add_le_l267 (by linarith) (by linarith [hY0 a])
  have hfin : |∫ x, heatKernel y (Real.sqrt s) x * p427Xi S a e x j| ≤
      2 * Λ * q * (c₁ + Real.sqrt 2 * Y a ^ (1 / 2 : ℝ)) := by
    calc _ ≤ 2 * Λ * ∫ x, heatKernel y (Real.sqrt s) x * euclideanNorm (G x) := hiii
      _ ≤ 2 * Λ * (q * Real.sqrt (1 + ∫ x, heatKernel y 1 x * euclideanSq (G x))) :=
          mul_le_mul_of_nonneg_left hIle (by positivity)
      _ ≤ 2 * Λ * (q * (c₁ + Real.sqrt 2 * Y a ^ (1 / 2 : ℝ))) := by gcongr
      _ = _ := by ring
  exact hfin

/-- Departure from the printed proof (erratum E-4.27-S6), item 5: **the heat averages of `Ξ_e` at all times** in
`d = 2`: `|∫ Φ_{y,√s} Ξ_{e,j}| ≤ O_σ(C s^{-1/2})` for every `s > 0`, joining
`p427_xi_heat_small_l267` (`s ≤ 1`) and `p427_xi_heat_large_l267` at `r = √s` (`s ≥ 1`). -/
theorem p427_xi_heat_all_l267 {Λ : ℝ} (hΛ : 1 < Λ) {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    ∃ C, 0 < C ∧ ∀ (P : Measure (CoefficientField 2 Λ)), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e < 1 →
      ∀ (j : Fin 2) (y : Vec 2) (s : ℝ), 0 < s →
        AEOsBound P (fun a => |∫ x, heatKernel y (Real.sqrt s) x * p427Xi S a e x j|) σ
          (C * s ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨Cl, hCl0, hCl⟩ := p427_xi_heat_large_l267 (d := 2) le_rfl hΛ hσ0 hσ2
  obtain ⟨Cs, hCs0, hCs⟩ := p427_xi_heat_small_l267 hΛ hσ0 hσ2
  refine ⟨Cl + Cs, by positivity, ?_⟩
  intro P hP S e he j y s hs
  have hq0 : 0 < s ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hs _
  rcases le_total s 1 with h1 | h1
  · exact (hCs P hP S e he j y s hs h1).mono_scale (by nlinarith [mul_pos hCl0 hq0])
  · have hr : 1 ≤ Real.sqrt s := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt s := Real.sqrt_le_sqrt h1
    have h := hCl P hP S e he j y (Real.sqrt s) hr
    have e1 : Real.sqrt s ^ (-((2 : ℕ) : ℝ) / 2) = s ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
      congr 1
      norm_num
    rw [e1] at h
    exact h.mono_scale (by nlinarith [mul_pos hCs0 hq0])

/-- `|x|² ≤ d ‖x‖²` for the sup norm `‖·‖`. -/
theorem euclideanSq_le_card_mul_norm_sq_l267 (x : Vec d) : euclideanSq x ≤ d * ‖x‖ ^ 2 := by
  rw [euclideanSq_eq_sum_sq]
  calc ∑ i, x i ^ 2 ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm x i
    _ = d * ‖x‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Gaussian integrability of `Ξ_e`** in `d = 2` (fill for the hypothesis of (4.161) in Step 5):
if `|F| ≤ c |G|` and `Φ_{0,r} |G|²` is integrable with `r = (8T)^{1/2}`, then
`F exp(−‖x‖²/(16T))` is integrable, from `exp(−‖x‖²/(16T)) ≤ C Φ_{0,r}` and
`|G| ≤ (1 + |G|²)/2`. -/
theorem integrable_mul_exp_l267 {F : Vec 2 → ℝ} (hFm : AEStronglyMeasurable F volume)
    {G : Vec 2 → Vec 2} {c T : ℝ} (hT : 0 < T) (hc : 0 ≤ c)
    (hFG : ∀ x, |F x| ≤ c * euclideanNorm (G x))
    (hG2 : Integrable fun x => heatKernel 0 (Real.sqrt (8 * T)) x * euclideanSq (G x)) :
    Integrable fun x => F x * Real.exp (-(‖x‖ ^ 2) / (16 * T)) := by
  set r := Real.sqrt (8 * T) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = 8 * T := Real.sq_sqrt (by linarith)
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (4 * Real.pi * r ^ 2) ^ (-((2 : ℕ) : ℝ) / 2) := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact Real.rpow_pos_of_pos (by positivity) _
  have hexp : ∀ x : Vec 2, Real.exp (-(‖x‖ ^ 2) / (16 * T)) ≤ k⁻¹ * heatKernel 0 r x :=
    fun x => by
    have h1 : heatKernel 0 r x = k * Real.exp (-euclideanSq x / (4 * r ^ 2)) := by
      rw [hk]
      simp only [heatKernel, euclideanHeatKernel, sub_zero]
    have hsq : euclideanSq x ≤ 2 * ‖x‖ ^ 2 := by
      have h := euclideanSq_le_card_mul_norm_sq_l267 x
      norm_num at h
      exact h
    have h2 : euclideanSq x / (4 * r ^ 2) ≤ ‖x‖ ^ 2 / (16 * T) := by
      rw [hr2]
      have e2 : ‖x‖ ^ 2 / (16 * T) = 2 * ‖x‖ ^ 2 / (4 * (8 * T)) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        ring
      rw [e2]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    rw [h1, inv_mul_cancel_left₀ hk0.ne']
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_div]
    linarith
  have hbd : Integrable fun x => c * k⁻¹ / 2 *
      (heatKernel 0 r x + heatKernel 0 r x * euclideanSq (G x)) :=
    ((integrable_heatKernel 0 hr).add hG2).const_mul _
  have hcont : Continuous fun x : Vec 2 => Real.exp (-(‖x‖ ^ 2) / (16 * T)) := by fun_prop
  refine hbd.mono' (hFm.mul hcont.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  have hE0 := Real.exp_pos (-(‖x‖ ^ 2) / (16 * T))
  have hs0 := euclideanSq_nonneg_l267 (G x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hE0]
  have hA := mul_le_mul_of_nonneg_right (hFG x) hE0.le
  have hB1 : euclideanNorm (G x) ≤ (1 + euclideanSq (G x)) / 2 := by
    rw [← BaseExponent.euclideanNorm_sq]
    nlinarith [sq_nonneg (euclideanNorm (G x) - 1)]
  have hC := mul_le_mul (mul_le_mul_of_nonneg_left hB1 hc) (hexp x) hE0.le
    (mul_nonneg hc (by linarith))
  nlinarith [hA.trans hC]

/-- The time weight `K s^{-1/2}` of Step 5 on `(0, T]` (and `1` elsewhere, a null set). -/
def p427StepWeight (T K : ℝ) (p : ℝ × Vec d) : ℝ :=
  if p.1 ∈ Ioc (0 : ℝ) T then K * p.1 ^ (-(1 / 2 : ℝ)) else 1

/-- The time weight is measurable and integrable on `(0, T] × B_ρ` (Euclidean ball), with
integral
`K · 2T^{1/2} · |B_ρ|`. -/
theorem p427StepWeight_l267 {T : ℝ} (hT : 0 < T) (K ρ : ℝ) :
    Measurable (p427StepWeight (d := d) T K) ∧
    Integrable (p427StepWeight (d := d) T K) ((volume.restrict (Ioc (0 : ℝ) T)).prod
      (volume.restrict (ball (0 : Vec d) ρ))) ∧
    ∫ p, p427StepWeight T K p ∂((volume.restrict (Ioc (0 : ℝ) T)).prod
      (volume.restrict (ball (0 : Vec d) ρ))) =
      K * (2 * T ^ (1 / 2 : ℝ)) * volume.real (ball (0 : Vec d) ρ) := by
  have hae : ∀ᵐ p ∂((volume.restrict (Ioc (0 : ℝ) T)).prod
      (volume.restrict (ball (0 : Vec d) ρ))), p.1 ∈ Ioc (0 : ℝ) T :=
    Measure.QuasiMeasurePreserving.ae (p := fun s : ℝ => s ∈ Ioc (0 : ℝ) T)
      Measure.quasiMeasurePreserving_fst (ae_restrict_mem measurableSet_Ioc)
  have hθθ' : p427StepWeight (d := d) T K =ᵐ[(volume.restrict (Ioc (0 : ℝ) T)).prod
      (volume.restrict (ball (0 : Vec d) ρ))]
      fun p => K * p.1 ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [hae] with p hp
    simp only [p427StepWeight, hp, ↓reduceIte]
  have hf1 : Integrable (fun s : ℝ => K * s ^ (-(1 / 2 : ℝ)))
      (volume.restrict (Ioc (0 : ℝ) T)) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) (r := -(1 / 2 : ℝ))
      (by norm_num)
    exact Integrable.const_mul ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp h) _
  have hg1 : Integrable (fun _ : Vec d => (1 : ℝ))
      (volume.restrict (ball (0 : Vec d) ρ)) := by
    exact integrable_const _
  have hθ'i : Integrable (fun p : ℝ × Vec d => K * p.1 ^ (-(1 / 2 : ℝ)))
      ((volume.restrict (Ioc (0 : ℝ) T)).prod
        (volume.restrict (ball (0 : Vec d) ρ))) := by
    simpa only [mul_one] using hf1.mul_prod hg1
  refine ⟨?_, hθ'i.congr hθθ'.symm, ?_⟩
  · show Measurable fun p : ℝ × Vec d =>
      if p.1 ∈ Ioc (0 : ℝ) T then K * p.1 ^ (-(1 / 2 : ℝ)) else 1
    exact Measurable.ite (measurable_fst measurableSet_Ioc)
      (measurable_const.mul (measurable_fst.pow_const _)) measurable_const
  · have h := integral_prod_mul (μ := volume.restrict (Ioc (0 : ℝ) T))
      (ν := volume.restrict (ball (0 : Vec d) ρ))
      (fun s : ℝ => K * s ^ (-(1 / 2 : ℝ))) (fun _ : Vec d => (1 : ℝ))
    simp only [mul_one] at h
    rw [integral_congr_ae hθθ', h, integral_const_mul, ← intervalIntegral.integral_of_le hT.le,
      integral_rpow (Or.inl (by norm_num)), setIntegral_const,
      show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
      smul_eq_mul, mul_one]
    ring

/-- Departure from the printed proof (erratum E-4.27-S6): `∫ Ξ_{e,j} f = ∫ (version of Ξ_e)_j f`. -/
theorem integral_p427Xi_mul_eq_l267 {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (a : CoefficientField d Λ) (e : Vec d) (j : Fin d)
    (f : Vec d → ℝ) : ∫ x, p427Xi S a e x j * f x = ∫ x, p427XiVersion S a e x j * f x := by
  refine integral_congr_ae ?_
  filter_upwards [ae_p427XiVersion_eq S a e] with x hx
  rw [hx]

/-- Departure from the printed proof (erratum E-4.27-S6): the version of `Ξ_{e,j}` as a function on pairs. -/
theorem measurable_p427XiVersion_prod_l267 {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (j : Fin d) :
    Measurable fun q : CoefficientField d Λ × Vec d => p427XiVersion S q.1 e q.2 j :=
  measurable_p427XiVersion S e j

/-- Departure from the printed proof (erratum E-4.27-S6): the quantity of Step 5 is measurable in the
coefficient field. -/
theorem measurable_abs_integral_p427Xi_sub_l267 {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (j : Fin d) {χ : Vec d → ℝ} (hχm : Measurable χ)
    (T : ℝ) : Measurable fun a => |(∫ x, p427Xi S a e x j * χ x) -
      ∫ x, p427Xi S a e x j * heatSmooth T χ x| := by
  have hv := measurable_p427XiVersion_prod_l267 S e j
  have hhs : Measurable fun x => heatSmooth T χ x :=
    ((stronglyMeasurable_heatSmooth_uncurry hχm).comp_measurable
      (measurable_id.prodMk measurable_const)).measurable
  have h1 : Measurable fun a => ∫ x, p427XiVersion S a e x j * χ x := by
    have hm : Measurable fun q : CoefficientField d Λ × Vec d =>
        p427XiVersion S q.1 e q.2 j * χ q.2 := hv.mul (hχm.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have h2 : Measurable fun a => ∫ x, p427XiVersion S a e x j * heatSmooth T χ x := by
    have hm : Measurable fun q : CoefficientField d Λ × Vec d =>
        p427XiVersion S q.1 e q.2 j * heatSmooth T χ q.2 := hv.mul (hhs.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have e1 : (fun a => |(∫ x, p427Xi S a e x j * χ x) -
      ∫ x, p427Xi S a e x j * heatSmooth T χ x|) =
      fun a => |(∫ x, p427XiVersion S a e x j * χ x) -
        ∫ x, p427XiVersion S a e x j * heatSmooth T χ x| :=
    funext fun a => by
      rw [integral_p427Xi_mul_eq_l267 S a e j χ, integral_p427Xi_mul_eq_l267 S a e j]
  rw [e1]
  exact (h1.sub h2).abs

/-- Departure from the printed proof (erratum E-4.27-S6), item 5: the time-space integrand of Step 5 for `Ξ_e`
is jointly measurable, nonnegative, and `O_σ(M C₀ s^{-1/2})` at each point `(s, y)`, when the
heat averages of `Ξ_e` are `O_σ(C₀ s^{-1/2})`. -/
theorem p427_step_X_l267 {Λ : ℝ} {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
    (S : HomogenizationData P) (e : Vec d) (j : Fin d) {σ C₀ T M : ℝ} (hσ0 : 0 < σ)
    (hM0 : 0 < M) (hC₀ : ∀ (y : Vec d) (s : ℝ), 0 < s →
      AEOsBound P (fun a => |∫ x, heatKernel y (Real.sqrt s) x * p427Xi S a e x j|) σ
        (C₀ * s ^ (-(1 / 2 : ℝ)))) :
    Measurable (Function.uncurry fun (p : ℝ × Vec d) (a : CoefficientField d Λ) =>
      p427StepIntegrand (fun x => p427XiVersion S a e x j) T M p) ∧
    (∀ p a, 0 ≤ p427StepIntegrand (fun x => p427XiVersion S a e x j) T M p) ∧
    ∀ p, OsBound P (fun a => p427StepIntegrand (fun x => p427XiVersion S a e x j) T M p) σ
      (p427StepWeight T (M * C₀) p) := by
  have h0 := measurable_heatSmooth_uncurry (measurable_p427XiVersion S e j)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Measurable fun q : (ℝ × Vec d) × CoefficientField d Λ =>
        heatSmooth q.1.1 (fun x => p427XiVersion S q.2 e x j) q.1.2 := by
      have e1 : (fun q : (ℝ × Vec d) × CoefficientField d Λ =>
          heatSmooth q.1.1 (fun x => p427XiVersion S q.2 e x j) q.1.2) =
          (fun p : CoefficientField d Λ × (ℝ × Vec d) =>
            heatSmooth p.2.1 (fun x => p427XiVersion S p.1 e x j) p.2.2) ∘ Prod.swap := by
        funext q
        simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
      rw [e1]
      exact h0.comp measurable_swap
    show Measurable fun q : (ℝ × Vec d) × CoefficientField d Λ =>
      if q.1.1 ∈ Ioc (0 : ℝ) T then
        M * |heatSmooth q.1.1 (fun x => p427XiVersion S q.2 e x j) q.1.2| else 0
    exact Measurable.ite ((measurable_fst.comp measurable_fst) measurableSet_Ioc)
      (measurable_const.mul h1.abs) measurable_const
  · intro p a
    rw [p427StepIntegrand]
    split_ifs
    · exact mul_nonneg hM0.le (abs_nonneg _)
    · exact le_rfl
  · intro p
    by_cases hp : p.1 ∈ Ioc (0 : ℝ) T
    · have hXp : (fun a => p427StepIntegrand (fun x => p427XiVersion S a e x j) T M p) =
          fun a => M * |∫ x, heatKernel p.2 (Real.sqrt p.1) x * p427Xi S a e x j| :=
        funext fun a => by
          simp only [p427StepIntegrand, hp, ↓reduceIte]
          rw [heatSmooth_eq_integral_heatKernel hp.1, integral_heatKernel_mul_p427XiVersion]
      have hθp : p427StepWeight T (M * C₀) p = M * (C₀ * p.1 ^ (-(1 / 2 : ℝ))) := by
        simp only [p427StepWeight, hp, ↓reduceIte]
        rw [mul_assoc]
      rw [hXp, hθp]
      exact ⟨measurable_const.mul (measurable_integral_heatKernel_mul_p427Xi S e p.2 _ j).abs,
        ((hC₀ p.2 p.1 hp.1).const_mul hM0).2⟩
    · have hX0p : (fun a => p427StepIntegrand (fun x => p427XiVersion S a e x j) T M p) =
          fun _ => 0 := funext fun a => by simp only [p427StepIntegrand, hp, ↓reduceIte]
      have hθ1 : p427StepWeight T (M * C₀) p = 1 := by
        simp only [p427StepWeight, hp, ↓reduceIte]
      rw [hX0p, hθ1]
      exact osBound_zero hσ0 one_pos

/-- Departure from the printed proof (erratum E-4.27-S6), item 5 (5b): almost surely, the version of `Ξ_{e,j}`
times `exp(−‖x‖²/(16T))` is integrable (`T ≥ 1`), from the integrability part of (4.4) at
`x = 0`, `r = (8T)^{1/2}` and `integrable_mul_exp_l267`. -/
theorem ae_integrable_p427XiVersion_mul_exp_l267 {Λ : ℝ} (hΛ : 1 < Λ)
    (P : Measure (CoefficientField 2 Λ)) (hP : LawHypotheses P) (S : HomogenizationData P)
    (e : Vec 2) (he : euclideanNorm e < 1) (j : Fin 2) {T : ℝ} (hT : 1 ≤ T) :
    ∀ᵐ a ∂P, Integrable fun x => p427XiVersion S a e x j * Real.exp (-(‖x‖ ^ 2) / (16 * T)) := by
  obtain ⟨Ce, -, hCe⟩ := theorem_4_1_energy (d := 2) le_rfl hΛ (s := 1 / 2) (by norm_num)
    (by norm_num)
  have hPr := hP.1
  have hΛ0 : 0 < Λ := by linarith
  have hT0 : 0 < T := by linarith
  have hB := S.homogenizedMatrixBounds hΛ0.le
  have hr1 : 1 ≤ Real.sqrt (8 * T) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (8 * T) := Real.sqrt_le_sqrt (by linarith)
  obtain ⟨hint, -⟩ := hCe P hP S e he 0 (Real.sqrt (8 * T)) hr1
  filter_upwards [hint] with a hia
  set G : Vec 2 → Vec 2 := fun x => e + (S.corrector e).grad a x with hG
  have hGm : Measurable G := measurable_const.add
    ((S.corrector e).measurable_grad.comp (measurable_const.prodMk measurable_id))
  have hG2 : Integrable fun x => heatKernel 0 (Real.sqrt (8 * T)) x * euclideanSq (G x) :=
    hia.mono' ((measurable_heatKernel 0 _).mul
      (measurable_euclideanSq_comp_l267 hGm)).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _ _)
          (euclideanSq_nonneg_l267 _))]
        exact mul_le_mul_of_nonneg_left (a.elliptic x (G x)).1 (heatKernel_nonneg _ _ _))
  have hFva : Measurable fun x => p427XiVersion S a e x j :=
    (measurable_p427XiVersion S e j).of_uncurry_left
  have hFm : AEStronglyMeasurable (fun x => p427Xi S a e x j) volume :=
    hFva.aestronglyMeasurable.congr (by
      filter_upwards [ae_p427XiVersion_eq S a e] with x hx
      rw [hx])
  have hΞ := integrable_mul_exp_l267 hFm hT0 (by positivity : (0 : ℝ) ≤ 2 * Λ)
    (fun x => abs_p427Xi_le_l267 S a e x j hΛ0.le hB) hG2
  refine hΞ.congr ?_
  filter_upwards [ae_p427XiVersion_eq S a e] with x hx
  rw [hx]

/-- Departure from the printed proof (erratum E-4.27-S6), item 5: **Step 5 for `Ξ_e`** in `d = 2` (AKM
pp. 185–186, with (4.2) and (4.3) in place of (4.144)): for `T ≥ 1` and `χ ∈ C_c^∞` supported in
the Euclidean ball `B_ρ` with `|Δχ| ≤ M`,
`|∫ Ξ_{e,j} χ − ∫ Ξ_{e,j} Φ(T) ∗ χ| ≤ O_σ(C M T^{1/2} |B_ρ|)`. The proof
is (4.161) (`integral_mul_eq_heatSmooth_sub_l267`), the deterministic bound
(`abs_integral_time_le_l267`), the bound `O_σ(C s^{-1/2})` of the heat averages at each time
(`p427_xi_heat_all_l267`) and Lemma A.4 on `(0, T] × B_ρ`, with `∫_0^T s^{-1/2} ds = 2T^{1/2}`.
Here `Φ(T)` is on `χ` (the printed second integral); the form `∫ χ (Φ(T) ∗ Ξ_{e,j})` of the gap
replacement (item 5) follows by the symmetry of the heat semigroup,
`integral_mul_heatSmooth_comm_l267`. -/
theorem p427_step5_l267 {Λ : ℝ} (hΛ : 1 < Λ) {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) :
    ∃ C, 0 < C ∧ ∀ (P : Measure (CoefficientField 2 Λ)), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e < 1 → ∀ (j : Fin 2) (T : ℝ),
      1 ≤ T → ∀ (ρ : ℝ), 0 < ρ → ∀ (χ : Vec 2 → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
      (∀ z ∈ tsupport χ, z ∈ ball (0 : Vec 2) ρ) → ∀ (M : ℝ), 0 < M →
      (∀ z, |coordLaplacian χ z| ≤ M) →
        AEOsBound P (fun a => |(∫ x, p427Xi S a e x j * χ x) -
          ∫ x, p427Xi S a e x j * heatSmooth T χ x|) σ
          (C * M * T ^ (1 / 2 : ℝ) * volume.real (ball (0 : Vec 2) ρ)) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := p427_xi_heat_all_l267 hΛ hσ0 hσ2
  refine ⟨|lemmaA4Const σ| * C₀ * 2 + 1, by positivity, ?_⟩
  intro P hP S e he j T hT ρ hρ χ hχ hcχ hsupp M hM0 hM
  have hPr := hP.1
  have hT0 : 0 < T := by linarith
  have hsm := iterLaplacian_smooth hχ hcχ
  have hgsm : ContDiff ℝ ∞ (coordLaplacian χ) ∧ HasCompactSupport (coordLaplacian χ) := hsm 1
  have hmg : Measurable (coordLaplacian χ) := hgsm.1.continuous.measurable
  have hsg : ∀ z, coordLaplacian χ z ≠ 0 → z ∈ ball (0 : Vec 2) ρ := fun z hz =>
    hsupp z (tsupport_iterLaplacian_subset χ 1 (subset_tsupport _ hz))
  have hsupp' : ∀ z ∈ tsupport χ, ‖z‖ ≤ ρ := fun z hz =>
    mem_closedBall_zero_iff.mp (ball_subset_closedBall 0 ρ (hsupp z hz))
  have hV : 0 < volume.real (ball (0 : Vec 2) ρ) := volume_real_ball_pos 0 hρ
  obtain ⟨hθm, hθi, hθint⟩ := p427StepWeight_l267 (d := 2) hT0 (M * C₀) ρ
  obtain ⟨hXm, hX0, hXos⟩ := p427_step_X_l267 S e j (T := T) hσ0 hM0
    (fun y s hs => hC₀ P hP S e he j y s hs)
  have hθpos : 0 < ∫ p, p427StepWeight T (M * C₀) p ∂((volume.restrict (Ioc (0 : ℝ) T)).prod
      (volume.restrict (ball (0 : Vec 2) ρ))) := by
    rw [hθint]
    exact mul_pos (mul_pos (mul_pos hM0 hC₀0) (by positivity)) hV
  obtain ⟨hXi, hXos'⟩ := osBound_integral_lemmaA4 hXm hX0 hθm hθi hθpos hXos
  refine (AEOsBound.of_le_ae ⟨hXos'.1.aemeasurable, hXos'.2⟩
    (measurable_abs_integral_p427Xi_sub_l267 S e j hχ.continuous.measurable T).aemeasurable
    ?_).mono_scale ?_
  · filter_upwards [hXi, ae_integrable_p427XiVersion_mul_exp_l267 hΛ P hP S e he j hT]
      with a hXa hEa
    have hFva : Measurable fun x => p427XiVersion S a e x j :=
      (measurable_p427XiVersion S e j).of_uncurry_left
    have h5a := integral_mul_eq_heatSmooth_sub_l267 hFva.aestronglyMeasurable hT0 hEa hχ hcχ
      hsupp'
    have hstep := abs_integral_time_le_l267 hFva.aestronglyMeasurable hT0 hEa hmg hM hsg hXa
    rw [integral_p427Xi_mul_eq_l267 S a e j χ, integral_p427Xi_mul_eq_l267 S a e j,
      h5a, sub_sub_cancel_left, abs_neg]
    exact hstep
  · rw [hθint]
    have hk : 0 ≤ M * T ^ (1 / 2 : ℝ) * volume.real (ball (0 : Vec 2) ρ) := by
      positivity
    have h1 : 0 ≤ (|lemmaA4Const σ| - lemmaA4Const σ) * (C₀ * (2 * (M * T ^ (1 / 2 : ℝ) *
        volume.real (ball (0 : Vec 2) ρ)))) :=
      mul_nonneg (sub_nonneg.mpr (le_abs_self _)) (by positivity)
    nlinarith [h1, hk]

/-! ## Step 5 at `χ = ∂_jΨ` and `|e| ≤ 1` -/

section Step5Kernel

/-- `|Δ ∂_j ψ| ≤ d ‖∇³ψ‖` for a smooth `ψ`. -/
private theorem abs_coordLaplacian_coordinateDerivative_le_l369 {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (j : Fin d) (x : Vec d) :
    |coordLaplacian (coordinateDerivative j ψ) x| ≤ d * ‖iteratedFDeriv ℝ 3 ψ x‖ := by
  have h : ∀ i : Fin d, |coordinateDerivative i (coordinateDerivative i
      (coordinateDerivative j ψ)) x| ≤ ‖iteratedFDeriv ℝ 3 ψ x‖ := fun i => by
    have e := foldr_coordinateDerivative_eq_iteratedFDeriv [i, i, j] (ψ := ψ)
      (contDiff_infty.mp hψ _) x
    simp only [List.foldr_cons, List.foldr_nil, List.length_cons, List.length_nil] at e
    rw [e, ← Real.norm_eq_abs]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans (le_of_eq ?_)
    simp [norm_unitVector]
  unfold coordLaplacian
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |coordinateDerivative i (coordinateDerivative i (coordinateDerivative j ψ)) x|
      ≤ ∑ _i : Fin d, ‖iteratedFDeriv ℝ 3 ψ x‖ := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- The primitive of `η̂(v/c)/v` is that of `η̂(v)/v` at `u/c` (`v = c w`). -/
private theorem p427RadialPrimitive_scale_l369 (η : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (u : ℝ) :
    p427RadialPrimitive (fun v => η (v / c)) u = p427RadialPrimitive η (u / c) := by
  unfold p427RadialPrimitive p427RadialDensity
  have h : ∀ v, η (v / c) / v = c⁻¹ * (η (v / c) / (v / c)) := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · field_simp
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun w => η w / w) hc.ne', zero_div, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

private theorem euclideanSq_smul_l369 (c : ℝ) (v : Vec d) :
    euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem euclideanNorm_smul_l369 (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  unfold euclideanNorm
  rw [euclideanSq_smul_l369, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Departure from the printed proof (erratum E-4.27-S6), item 5: the potential `Ψ` at scale `ρ` is the unit
potential (`Q = 1`) composed with `x ↦ ρ⁻¹ Q⁻¹ x`: for the profile `η̂(v/ρ²)`,
`Ψ_ρ(x) = |det Q|⁻¹ Ψ₁(ρ⁻¹Q⁻¹x)`. -/
theorem p427Psi_scale_eq (Q : Mat d) (η : ℝ → ℝ) (b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x : Vec d) :
    p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b) x =
      |Q.det|⁻¹ * p427Psi 1 η b ((ρ⁻¹ • Q⁻¹) *ᵥ x) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hq : p427Quad Q x / ρ ^ 2 = p427Quad 1 ((ρ⁻¹ • Q⁻¹) *ᵥ x) := by
    simp only [p427Quad, inv_one, Matrix.one_mulVec, Matrix.smul_mulVec,
      euclideanSq_smul_l369]
    field_simp
  unfold p427Psi
  rw [p427RadialPrimitive_scale_l369 η hρ2, p427RadialPrimitive_scale_l369 η hρ2, hq,
    mul_div_cancel_left₀ b hρ2.ne', Matrix.det_one, abs_one, mul_one]
  have hπ : (4 * Real.pi) ≠ 0 := by positivity
  rw [mul_inv, mul_inv]
  ring

private theorem p427MulVecCLM_smul_l369 (c : ℝ) (A : Mat d) :
    p427MulVecCLM (c • A) = c • p427MulVecCLM A := by
  ext x
  simp [p427MulVecCLM_apply, Matrix.smul_mulVec]

/-- Departure from the printed proof (erratum E-4.27-S6), item 5, the kernel bound of Step 5 for
`χ = ∂_jΨ_ρ` (the printed `h_{k,j}` with (4.155), p. 186, in the metric of `ā`):
for a smooth profile `η̂` vanishing on `(-∞, a)` and on `[b, ∞)`, there is `C` with
`|Δ ∂_jΨ_ρ| ≤ C ‖Q⁻¹‖³ ρ⁻³ / |det Q|` for every invertible `Q` and `ρ > 0`, where
`Ψ_ρ = Ψ` of the profile `η̂(v/ρ²)` (fill: `Ψ_ρ` is a fixed test function composed with
`x ↦ ρ⁻¹Q⁻¹x`). -/
theorem p427_abs_coordLaplacian_psi_le {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0) (h1 : ∀ v, b ≤ v → η v = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Mat d) (ρ : ℝ), 0 < ρ → ∀ (j : Fin d) (x : Vec d),
      |coordLaplacian (coordinateDerivative j
          (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b))) x| ≤
        |Q.det|⁻¹ * (C * (ρ⁻¹ * ‖p427MulVecCLM Q⁻¹‖) ^ 3) := by
  have hT := isSpatialTest_p427Psi (Q := (1 : Mat d)) (by simp) ha hη h0 h1
  obtain ⟨B, hB⟩ := ((contDiff_infty.mp hT.1 3).continuous_iteratedFDeriv le_rfl
    ).bounded_above_of_compact_support (hT.2.1.iteratedFDeriv 3)
  refine ⟨d * max B 0, by positivity, fun Q ρ hρ j x => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : Mat d, A = ρ⁻¹ • Q⁻¹ := ⟨_, rfl⟩
  have he : p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b) =
      fun y => |Q.det|⁻¹ • p427Psi 1 η b (A *ᵥ y) :=
    funext fun y => by rw [p427Psi_scale_eq Q η b hρ y, smul_eq_mul, hA]
  have hg : ContDiff ℝ ∞ fun y => p427Psi 1 η b (A *ᵥ y) :=
    hT.1.comp (p427MulVecCLM A).contDiff
  have hψ : ContDiff ℝ ∞ fun y => |Q.det|⁻¹ • p427Psi 1 η b (A *ᵥ y) := hg.const_smul _
  have hL := abs_coordLaplacian_coordinateDerivative_le_l369 hψ j x
  refine (le_of_eq (congrArg (fun f => |coordLaplacian (coordinateDerivative j f) x|) he)).trans
    (hL.trans ?_)
  rw [iteratedFDeriv_const_smul_apply' (contDiff_infty.mp hg 3).contDiffAt, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_abs]
  have h3 := norm_iteratedFDeriv_comp_mulVec_le A hT.1 3 x
  have hAn : ‖p427MulVecCLM A‖ = ρ⁻¹ * ‖p427MulVecCLM Q⁻¹‖ := by
    rw [hA, p427MulVecCLM_smul_l369, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
  rw [hAn] at h3
  have hBx : ‖iteratedFDeriv ℝ 3 (p427Psi 1 η b) (A *ᵥ x)‖ ≤ max B 0 :=
    (hB _).trans (le_max_left _ _)
  have hD : 0 ≤ |Q.det|⁻¹ := by positivity
  have hP : 0 ≤ (ρ⁻¹ * ‖p427MulVecCLM Q⁻¹‖) ^ 3 := by positivity
  calc (d : ℝ) * (|Q.det|⁻¹ * ‖iteratedFDeriv ℝ 3 (fun y => p427Psi 1 η b (A *ᵥ y)) x‖)
      ≤ d * (|Q.det|⁻¹ * (max B 0 * (ρ⁻¹ * ‖p427MulVecCLM Q⁻¹‖) ^ 3)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (h3.trans (mul_le_mul_of_nonneg_right hBx hP)) hD) (Nat.cast_nonneg d)
    _ = _ := by ring

/-- Departure from the printed proof (erratum E-4.27-S6), item 5: `Ξ_e` of `S.doubleHalf` (the correctors
`2φ_{e/2}`) is `2 Ξ_{e/2}` of `S` (linearity of `Ξ_e` in `e`). -/
theorem p427Xi_doubleHalf {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (a : CoefficientField d Λ) (e x : Vec d) :
    p427Xi S.doubleHalf a e x = (2 : ℝ) • p427Xi S a ((1 / 2 : ℝ) • e) x := by
  have hg : (S.doubleHalf.corrector e).grad a x =
      (2 : ℝ) • (S.corrector ((1 / 2 : ℝ) • e)).grad a x :=
    funext fun j => by rw [HomogenizationData.doubleHalf_grad]; rfl
  have h2 : e + (2 : ℝ) • (S.corrector ((1 / 2 : ℝ) • e)).grad a x =
      (2 : ℝ) • ((1 / 2 : ℝ) • e + (S.corrector ((1 / 2 : ℝ) • e)).grad a x) := by
    rw [smul_add, smul_smul]
    norm_num
  unfold p427Xi
  rw [hg, h2, Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_sub]
  rfl

end Step5Kernel

/-- Departure from the printed proof (erratum E-4.27-S6), item 5: **Step 5 for `Ξ_e` at `χ = ∂_jΨ_ρ` and
`|e| ≤ 1`** in `d = 2` (pp. 185–186 with `h_{k,j} = ∂_jΨ_k`, gap §3 item 5): for `T ≥ 1`,
`|∫ Ξ_{e,i} ∂_jΨ_ρ − ∫ Ξ_{e,i} Φ(T) ∗ ∂_jΨ_ρ| ≤ O_σ(C T^{1/2} ρ⁻¹)`, the printed rate
`T^{1/2}(r2^k)^{-1}` at `ρ = r2^k`. Here `Ψ_ρ` is `Ψ` of the profile `η̂(v/ρ²)`, `Q` is invertible
with `|det Q| ≥ 1` and `|Q v| ≤ K|v|`, `‖Q⁻¹‖ ≤ K`, and the correctors are those of
`S.doubleHalf` (`2φ_{e/2}`; the library Theorem 4.1 is for `|e| < 1`, fill). The proof is
`p427_step5_l267` at `e/2` (`p427Xi_doubleHalf`), with `|Δ∂_jΨ_ρ| ≤ C ρ⁻³`
(`p427_abs_coordLaplacian_psi_le`) and `∂_jΨ_ρ` supported in `B_{κρ}`, `κ = K b^{1/2} + 1`. -/
theorem p427_step5_psi {Λ : ℝ} (hΛ : 1 < Λ) {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) {η : ℝ → ℝ}
    {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) :
    ∃ C, 0 < C ∧ ∀ (P : Measure (CoefficientField 2 Λ)), LawHypotheses P →
      ∀ (S : HomogenizationData P) (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (i j : Fin 2) (T : ℝ),
      1 ≤ T → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
      (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ (ρ : ℝ), 0 < ρ →
        AEOsBound P (fun a' =>
          |(∫ x, p427Xi S.doubleHalf a' e x i *
              coordinateDerivative j (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x) -
            ∫ x, p427Xi S.doubleHalf a' e x i * heatSmooth T
              (coordinateDerivative j (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b))) x|)
          σ (C * T ^ (1 / 2 : ℝ) * ρ⁻¹) := by
  obtain ⟨C₅, hC₅, h5⟩ := p427_step5_l267 hΛ hσ0 hσ2
  obtain ⟨Cl, hCl0, hCl⟩ := p427_abs_coordLaplacian_psi_le (d := 2) ha hη h0 h1
  set κ : ℝ := |K| * Real.sqrt b + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  set L : ℝ := (Cl + 1) * (|K| + 1) ^ 3 with hL
  have hL0 : 0 < L := by positivity
  refine ⟨2 * (C₅ * L * (4 * κ ^ 2)), by positivity, ?_⟩
  intro P hP S e he i j T hT Q hQ hQ1 hQK hQiK ρ hρ
  have hρ2 : 0 < ρ ^ 2 := by positivity
  set ηρ : ℝ → ℝ := fun v => η (v / ρ ^ 2) with hηρ
  have hηρs : ContDiff ℝ ∞ ηρ := hη.comp (contDiff_id.div_const _)
  have h0ρ : ∀ v, v < ρ ^ 2 * a → ηρ v = 0 := fun v hv =>
    h0 _ (by rw [div_lt_iff₀ hρ2]; linarith)
  have h1ρ : ∀ v, ρ ^ 2 * b ≤ v → ηρ v = 0 := fun v hv =>
    h1 _ (by rw [le_div_iff₀ hρ2]; linarith)
  have hΨ := isSpatialTest_p427Psi hQ (by positivity : 0 < ρ ^ 2 * a) hηρs h0ρ h1ρ
  set Ψ := p427Psi Q ηρ (ρ ^ 2 * b) with hΨdef
  set χ := coordinateDerivative j Ψ with hχdef
  have hχs : ContDiff ℝ ∞ χ := (hΨ.1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hχc : HasCompactSupport χ := hΨ.2.1.fderiv_apply (𝕜 := ℝ) (unitVector j)
  -- the support of `χ` lies in `B_{κρ}`
  have hdc : Continuous (p427RadialDensity ηρ) :=
    (contDiff_p427RadialDensity (by positivity : 0 < ρ ^ 2 * a) hηρs h0ρ).continuous
  have hsuppΨ : tsupport Ψ ⊆ {x | p427Quad Q x ≤ ρ ^ 2 * b} := by
    refine closure_minimal (fun x hx => ?_)
      (isClosed_le ((contDiff_p427Quad Q).continuous) continuous_const)
    by_contra hlt
    exact hx (p427Psi_eq_zero Q hdc h1ρ (le_of_lt (not_le.mp hlt)))
  have hsupp : ∀ z ∈ tsupport χ, z ∈ ball (0 : Vec 2) (κ * ρ) := fun z hz => by
    have hzq : p427Quad Q z ≤ ρ ^ 2 * b := hsuppΨ (tsupport_fderiv_apply_subset ℝ _ hz)
    have hzQ : z = Q *ᵥ (Q⁻¹ *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hQ, Matrix.one_mulVec]
    have hn : euclideanNorm (Q⁻¹ *ᵥ z) ≤ ρ * Real.sqrt b := by
      unfold euclideanNorm
      calc Real.sqrt (euclideanSq (Q⁻¹ *ᵥ z)) ≤ Real.sqrt (ρ ^ 2 * b) := Real.sqrt_le_sqrt hzq
        _ = ρ * Real.sqrt b := by rw [Real.sqrt_mul hρ2.le, Real.sqrt_sq hρ.le]
    have hn0 := BaseExponent.euclideanNorm_nonneg (Q⁻¹ *ᵥ z)
    show euclideanNorm (z - 0) < κ * ρ
    rw [sub_zero, hzQ]
    calc euclideanNorm (Q *ᵥ (Q⁻¹ *ᵥ z)) ≤ K * euclideanNorm (Q⁻¹ *ᵥ z) := hQK _
      _ ≤ |K| * (ρ * Real.sqrt b) :=
          (mul_le_mul_of_nonneg_right (le_abs_self K) hn0).trans
            (mul_le_mul_of_nonneg_left hn (abs_nonneg K))
      _ < κ * ρ := by rw [hκ]; nlinarith [Real.sqrt_nonneg b, abs_nonneg K]
  -- the Laplacian bound
  set M : ℝ := L * ρ⁻¹ ^ 3 with hM
  have hM0 : 0 < M := by positivity
  have hlap : ∀ z, |coordLaplacian χ z| ≤ M := fun z => by
    refine (hCl Q ρ hρ j z).trans ?_
    have hD : |Q.det|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ1
    have hQi : ρ⁻¹ * ‖p427MulVecCLM Q⁻¹‖ ≤ ρ⁻¹ * (|K| + 1) :=
      mul_le_mul_of_nonneg_left (hQiK.trans ((le_abs_self K).trans (by linarith)))
        (by positivity)
    have h3 : (ρ⁻¹ * ‖p427MulVecCLM Q⁻¹‖) ^ 3 ≤ (ρ⁻¹ * (|K| + 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hQi 3
    calc |Q.det|⁻¹ * (Cl * (ρ⁻¹ * ‖p427MulVecCLM Q⁻¹‖) ^ 3)
        ≤ 1 * ((Cl + 1) * (ρ⁻¹ * (|K| + 1)) ^ 3) := by
          gcongr
          linarith
      _ = M := by rw [hM, hL]; ring
  -- the volume of `B_{κρ}`
  have hvol : volume.real (ball (0 : Vec 2) (κ * ρ)) ≤ 4 * κ ^ 2 * ρ ^ 2 := by
    have hle := measureReal_mono (μ := volume) (ball_subset_closedBall (0 : Vec 2) (κ * ρ))
      measure_closedBall_lt_top.ne
    refine hle.trans (le_of_eq ?_)
    rw [measureReal_def, Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  -- Step 5 at `e/2`
  have he2 : euclideanNorm ((1 / 2 : ℝ) • e) < 1 := by
    rw [euclideanNorm_smul_l369]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hstep := h5 P hP S _ he2 i T hT (κ * ρ) (by positivity) χ hχs hχc hsupp M hM0 hlap
  have hfun : (fun a' => |(∫ x, p427Xi S.doubleHalf a' e x i * χ x) -
      ∫ x, p427Xi S.doubleHalf a' e x i * heatSmooth T χ x|) =
      fun a' => 2 * |(∫ x, p427Xi S a' ((1 / 2 : ℝ) • e) x i * χ x) -
        ∫ x, p427Xi S a' ((1 / 2 : ℝ) • e) x i * heatSmooth T χ x| := by
    funext a'
    simp only [p427Xi_doubleHalf, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    rw [← mul_sub, abs_mul, abs_two]
  rw [hfun]
  refine (hstep.const_mul two_pos).mono_scale ?_
  have hT0 : 0 ≤ T ^ (1 / 2 : ℝ) := by positivity
  have hρρ : ρ⁻¹ ^ 3 * ρ ^ 2 = ρ⁻¹ := by field_simp
  calc 2 * (C₅ * M * T ^ (1 / 2 : ℝ) * volume.real (ball (0 : Vec 2) (κ * ρ)))
      ≤ 2 * (C₅ * M * T ^ (1 / 2 : ℝ) * (4 * κ ^ 2 * ρ ^ 2)) := by gcongr
    _ = 2 * (C₅ * L * (4 * κ ^ 2)) * T ^ (1 / 2 : ℝ) * (ρ⁻¹ ^ 3 * ρ ^ 2) := by rw [hM]; ring
    _ = _ := by rw [hρρ]

end QSH
