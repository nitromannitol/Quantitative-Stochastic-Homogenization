import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Bounds
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityDeterministic
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityGaussianTests
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma416Steps
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianTestPairing
import QuantitativeStochasticHomogenization.Front.MultiIndexIterated

/-!
# Proposition 4.27, Step 0 of the gap erratum: the change of Gaussian at one scale

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27 (AKM 11642-12068), `d = 2`, gap erratum E-4.27-S6, item 1 as amended
on 2026-12-10T02:41Z: Step 0 passes from the isotropic Gaussian `Φ_r` to the Gaussian `Φ^ā_r` of
the metric of `ā` at one scale `r`,
`|(φ_e ∗ Φ_r)(0) − (φ_e ∗ Φ^ā_r)(0)| ≤ O_s(C)`. The printed proof has no Step 0; the device it
imitates is (4.150) (AKM 11709-11716).

The covariance field. In an orthonormal frame `U` of `ā` (`U ā v = λ ⊙ U v`, `1 ≤ λ_k ≤ Λ`), let
`G_u` be the centred Gaussian of covariance `2r²Σ(u)`, `Σ(u) = (1 − u)I + uā`, `u ∈ [0, 1]`:
`G_u(y) = ∏_k Φ₁(t_k(u), (U(0 − y))_k)` with the times `t_k(u) = r² + r²(λ_k − 1)u` along the
frame (`rotKernel U (p427CovTimes lam r u) 0 0`). Then `G_0 = Φ_r`, `G_1 = Φ^ā_r`, and
`∂_u G_u = ∇·(r²(ā − I)∇G_u)`. The covariance field is `W := r² ∫₀¹ (ā − I)∇G_u du`, written in
the frame (`p427CovField`). Proved here:

* the Gaussian of a diagonal covariance is an adapted heat kernel (`p427_anisoKernel_zero_mul_eq`),
  and the bridge to `p427AdaptedHeatKernel` of `Proposition427Kernels.lean`:
  `Φ^ā(t, z − y) = rotKernel U (λ t) 0 z y` for `Q = Uᵀ diag(√λ)`
  (`p427AdaptedHeatKernel_frameRoot`), so that there is one Gaussian object;
* the identity `∫ G_1 φ − ∫ G_0 φ = ∫ W · ∇φ` for `φ` with a weak gradient, both Gaussian
  integrable (`p427_integral_covGaussian_sub_eq`): the fundamental theorem of calculus in the
  covariance (`integral_rotKernel_sub_eq_integral`), one integration by parts per frame direction
  (`p427_integral_rotKernel_two_eq`) and Fubini (`p427_integral_dot_covField_eq`);
* the scaling `W(ry) = r^{1−d} w(y)` in the form of the derivative bounds
  `‖∇^n ∂_{q_m} G_u(y)‖ ≤ C r^{−(d+1+n)} e^{−|y|²/(8Λr²)}`, uniform in `u ∈ [0, 1]`
  (`p427_norm_iteratedFDeriv_covGrad_le`);
* the bound `|∫ W · ∇φ_e| ≤ O_s(C)` through (4.149) on dyadic pieces
  (`p427_step0`).
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The Gaussian of a diagonal covariance -/

/-- `Φ₁(cs, w) = c^{-1/2} Φ₁(s, c^{-1/2} w)`. -/
theorem p427_heatKernel1_mul_eq {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (w : ℝ) :
    heatKernel1 (c * s) w = (Real.sqrt c)⁻¹ * heatKernel1 s ((Real.sqrt c)⁻¹ * w) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hcs : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
  unfold heatKernel1
  have h1 : (4 * Real.pi * (c * s)) ^ (-(1 : ℝ) / 2) =
      (Real.sqrt c)⁻¹ * (4 * Real.pi * s) ^ (-(1 : ℝ) / 2) := by
    rw [show 4 * Real.pi * (c * s) = c * (4 * Real.pi * s) by ring,
      Real.mul_rpow hc.le (by positivity), Real.sqrt_eq_rpow,
      show (-(1 : ℝ) / 2) = -(1 / 2) by ring, Real.rpow_neg hc.le]
  have hinv : (Real.sqrt c)⁻¹ * w * ((Real.sqrt c)⁻¹ * w) = w * w / c := by
    calc (Real.sqrt c)⁻¹ * w * ((Real.sqrt c)⁻¹ * w)
        = w * w * (Real.sqrt c * Real.sqrt c)⁻¹ := by rw [mul_inv]; ring
      _ = w * w / c := by rw [hcs, div_eq_mul_inv]
  have h2 : -(w * w) / (4 * (c * s)) =
      -((Real.sqrt c)⁻¹ * w * ((Real.sqrt c)⁻¹ * w)) / (4 * s) := by
    rw [hinv]
    field_simp
  rw [h1, h2]
  ring

/-- **The Gaussian of a diagonal covariance as an isotropic heat kernel** (fill):
`∏_k Φ₁(c_k s, w_k) = (∏_k c_k^{-1/2}) Φ(s, (c_k^{-1/2} w_k)_k)`. -/
theorem p427_anisoKernel_zero_mul_eq {c : Fin d → ℝ} (hc : ∀ k, 0 < c k) {s : ℝ} (hs : 0 < s)
    (w : Vec d) :
    anisoKernel (fun k => c k * s) 0 w =
      (∏ k, (Real.sqrt (c k))⁻¹) *
        euclideanHeatKernel s (fun k => (Real.sqrt (c k))⁻¹ * w k) := by
  rw [euclideanHeatKernel_eq_prodFun hs]
  simp only [anisoKernel, prodFun, Pi.zero_apply, heatKernel1D_zero]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => p427_heatKernel1_mul_eq (hc k) hs (w k)

/-- The square root `Q = Uᵀ diag(√λ)` of `ā = Uᵀ diag(λ) U` in an orthonormal frame `U`. -/
def p427FrameRoot (U : Mat d) (lam : Fin d → ℝ) : Mat d :=
  U.transpose * Matrix.diagonal fun k => Real.sqrt (lam k)

theorem p427FrameRoot_inv {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ}
    (hlam : ∀ k, 0 < lam k) :
    (p427FrameRoot U lam)⁻¹ = Matrix.diagonal (fun k => (Real.sqrt (lam k))⁻¹) * U := by
  have hUU : U * U.transpose = 1 := mul_eq_one_comm.mp hU
  refine Matrix.inv_eq_left_inv ?_
  rw [p427FrameRoot, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam k)).ne'

theorem p427_abs_det_of_orthogonal {U : Mat d} (hU : U.transpose * U = 1) : |U.det| = 1 := by
  have h : U.det * U.det = 1 := by
    have := congrArg Matrix.det hU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have h2 : |U.det| ^ 2 = 1 := by rw [sq_abs, sq, h]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp h2

theorem p427_abs_det_frameRoot {U : Mat d} (hU : U.transpose * U = 1) (lam : Fin d → ℝ) :
    |(p427FrameRoot U lam).det| = ∏ k, Real.sqrt (lam k) := by
  rw [p427FrameRoot, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, abs_mul,
    p427_abs_det_of_orthogonal hU, one_mul, Finset.abs_prod]
  exact Finset.prod_congr rfl fun k _ => abs_of_nonneg (Real.sqrt_nonneg _)

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **The bridge** (fill): the adapted heat kernel `Φ^ā(t, x) = D⁻¹Φ(t, Q⁻¹x)` of
`Proposition427Kernels.lean` with `Q = Uᵀ diag(√λ)` (`QQᵀ = ā`) is the frame Gaussian of the
heat identity of Proposition 4.10, `Φ^ā(t, z − y) = rotKernel U (λ t) 0 z y`. So `G_1 = Φ^ā_r` is
one Gaussian object. -/
theorem p427AdaptedHeatKernel_frameRoot {U : Mat d} (hU : U.transpose * U = 1)
    {lam : Fin d → ℝ} (hlam : ∀ k, 0 < lam k) {t : ℝ} (ht : 0 < t) (z y : Vec d) :
    p427AdaptedHeatKernel (p427FrameRoot U lam) t (z - y) =
      rotKernel U (fun k => lam k * t) 0 z y := by
  unfold p427AdaptedHeatKernel rotKernel
  rw [p427_anisoKernel_zero_mul_eq hlam ht, p427FrameRoot_inv hU hlam,
    p427_abs_det_frameRoot hU lam, Finset.prod_inv_distrib, ← Matrix.mulVec_mulVec]
  congr 2
  funext k
  exact Matrix.mulVec_diagonal _ _ k

/-! ## The covariance Gaussians `G_u` -/

/-- The initial times `α_k = r²` of the covariance path. -/
def p427CovAlpha (r : ℝ) : Fin d → ℝ := fun _ => r ^ 2

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. The rates `β_k = r²(λ_k − 1)` of the covariance path `2r²Σ(u)`,
`Σ(u) = (1 − u)I + uā`, in the frame of `ā`. -/
def p427CovBeta (lam : Fin d → ℝ) (r : ℝ) : Fin d → ℝ := fun k => r ^ 2 * (lam k - 1)

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. The times `t_k(u) = r² + r²(λ_k − 1)u` of `G_u` along the frame: `G_u` has
covariance `2r²Σ(u)`. -/
def p427CovTimes (lam : Fin d → ℝ) (r u : ℝ) : Fin d → ℝ :=
  fun k => p427CovAlpha r k + p427CovBeta lam r k * u

theorem p427CovTimes_eq (lam : Fin d → ℝ) (r u : ℝ) :
    p427CovTimes lam r u = fun k => (1 + (lam k - 1) * u) * r ^ 2 := by
  funext k
  simp only [p427CovTimes, p427CovAlpha, p427CovBeta]
  ring

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. The times of `G_u` lie in `[r², Λr²]` for `u ∈ [0, 1]` (checker note W1 in the
library normalization `I ≤ ā ≤ ΛI`). -/
theorem p427CovTimes_mem {lam : Fin d → ℝ} {Λ : ℝ} (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) (r : ℝ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (k : Fin d) :
    r ^ 2 ≤ p427CovTimes lam r u k ∧ p427CovTimes lam r u k ≤ Λ * r ^ 2 := by
  rw [p427CovTimes_eq]
  have h1 := hlam k
  have hr := sq_nonneg r
  constructor <;> nlinarith [hu.1, hu.2, mul_nonneg (sub_nonneg.mpr h1.1) hu.1,
    mul_nonneg (sub_nonneg.mpr h1.1) (sub_nonneg.mpr hu.2)]

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. `G_0 = Φ_r`: `rotKernel U (t(0)) 0 0 y = Φ_{0,r}(y)`. -/
theorem p427_covGaussian_zero {U : Mat d} (hU : U.transpose * U = 1) (lam : Fin d → ℝ) {r : ℝ}
    (hr : 0 < r) (y : Vec d) :
    rotKernel U (p427CovTimes lam r 0) 0 0 y = heatKernel 0 r y := by
  have ht : p427CovTimes lam r 0 = fun _ => r ^ 2 := by
    funext k
    simp [p427CovTimes, p427CovAlpha]
  rw [ht, rotKernel, anisoKernel_const_eq (pow_pos hr 2),
    euclideanHeatKernel_mulVec_of_orthogonal hU, heatKernel, zero_sub, sub_zero,
    euclideanHeatKernel_neg]

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. `G_1 = Φ^ā_r`: `rotKernel U (t(1)) 0 0 y = Φ^ā(r², 0 − y)` with
`Q = Uᵀ diag(√λ)` (through the bridge `p427AdaptedHeatKernel_frameRoot`). -/
theorem p427_covGaussian_one {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ}
    (hlam : ∀ k, 0 < lam k) {r : ℝ} (hr : 0 < r) (y : Vec d) :
    rotKernel U (p427CovTimes lam r 1) 0 0 y =
      p427AdaptedHeatKernel (p427FrameRoot U lam) (r ^ 2) (0 - y) := by
  rw [p427AdaptedHeatKernel_frameRoot hU hlam (pow_pos hr 2)]
  congr 1
  rw [p427CovTimes_eq]
  funext k
  ring

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. The frame derivative `∂_{q_m}`-kernel of `G_u`,
`y ↦ ∏_k Φ₁^{(δ_{km})}(t_k(u), (U(0 − y))_k)`, `q_m = Uᵀe_m`. -/
def p427CovGrad (U : Mat d) (lam : Fin d → ℝ) (r u : ℝ) (m : Fin d) (y : Vec d) : ℝ :=
  rotKernel U (p427CovTimes lam r u) (Pi.single m 1) 0 y

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **The covariance field** `W = r² ∫₀¹ (ā − I)∇G_u du`, written in the frame:
`W_j(y) = ∑_m β_m U_{mj} ∫₀¹ ∂^{(m)}G_u(y) du`, `β_m = r²(λ_m − 1)`. -/
def p427CovField (U : Mat d) (lam : Fin d → ℝ) (r : ℝ) (y : Vec d) : Vec d :=
  fun j => ∑ m, p427CovBeta lam r m * U m j * ∫ u in Ioc (0 : ℝ) 1, p427CovGrad U lam r u m y

/-! ## The identity `∫ G_1 φ − ∫ G_0 φ = ∫ W · ∇φ` -/

theorem p427_transpose_mulVec_single_apply (U : Mat d) (m j : Fin d) :
    (U.transpose *ᵥ Pi.single m 1) j = U m j := by
  classical
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply]

/-- **One integration by parts in the frame direction** `q_m = Uᵀe_m`:
`∫ ∂²_m G_b(U(z − y)) φ(y) dy = ∫ ∂_m G_b(U(z − y)) (q_m · g(y)) dy` for `φ` with weak
gradient `g`, both Gaussian integrable. -/
theorem p427_integral_rotKernel_two_eq {U : Mat d} (hU : U.transpose * U = 1)
    {φ : Vec d → ℝ} {g : Vec d → Vec d} (hgrad : HasWeakGradient Set.univ φ g)
    (hφ : GaussianIntegrable φ) (hg : ∀ k, GaussianIntegrable (fun y => g y k))
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) {b : Fin d → ℝ}
    (hb : ∀ k, τ₁ ≤ b k ∧ b k ≤ τ₂) (z : Vec d) (m : Fin d) :
    ∫ y, rotKernel U b (Pi.single m 2) z y * φ y =
      ∫ y, rotKernel U b (Pi.single m 1) z y * ∑ j, U m j * g y j := by
  have hb0 : ∀ k, 0 < b k := fun k => hτ₁.trans_le (hb k).1
  have hs : (0 : ℝ) < 2 * τ₂ := by linarith
  obtain ⟨B, B', hψb, hψg⟩ := exists_rotKernel_bounds hU hτ₁ hτ hb (single_le_one m) z
  set ψ := rotKernel U b (Pi.single m 1) z with hψ
  have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_rotKernel U b _ z
  have hK2 : ∀ y, rotKernel U b (Pi.single m 2) z y =
      -∑ j, U m j * coordinateDerivative j ψ y := by
    intro y
    have h1 : fderiv ℝ ψ y (U.transpose *ᵥ Pi.single m 1) =
        -rotKernel U b (Pi.single m 2) z y := by
      rw [hψ, fderiv_rotKernel_apply U hb0 (single_le_one m), mulVec_transpose_mulVec_single hU,
        sum_single_mul, single_add_single_self]
    rw [fderiv_apply_eq_sum_coordinateDerivative (χ := ψ) y] at h1
    simp only [p427_transpose_mulVec_single_apply] at h1
    linarith
  have hdj : ∀ j y, |coordinateDerivative j ψ y| ≤
      B' * euclideanHeatKernel (2 * τ₂) (z - y) := fun j y =>
    (abs_component_le_euclideanNorm (gradient ψ y) j).trans (hψg y)
  have hint1 : ∀ j, Integrable (fun y => φ y * coordinateDerivative j ψ y) := fun j =>
    hφ.integrable_mul (contDiff_coordinateDerivative_top hψs j).continuous.aestronglyMeasurable
      hs (hdj j)
  have hint2 : ∀ j, Integrable (fun y => g y j * ψ y) := fun j =>
    (hg j).integrable_mul (contDiff_rotKernel U b _ z).continuous.aestronglyMeasurable hs hψb
  have hibp : ∀ j, ∫ y, φ y * coordinateDerivative j ψ y = -∫ y, g y j * ψ y := fun j =>
    (hgrad j).integral_mul_coordinateDerivative_eq hψs hs hψb hψg (hφ.2 _ hs z)
      ((hg j).2 _ hs z)
  calc ∫ y, rotKernel U b (Pi.single m 2) z y * φ y
      = ∫ y, ∑ j, -U m j * (φ y * coordinateDerivative j ψ y) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hK2 y, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j, -U m j * ∫ y, φ y * coordinateDerivative j ψ y := by
        rw [integral_finsetSum _ fun j _ => (hint1 j).const_mul _]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ = ∑ j, U m j * ∫ y, g y j * ψ y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hibp j]
        ring
    _ = ∫ y, ψ y * ∑ j, U m j * g y j := by
        symm
        rw [show (∫ y, ψ y * ∑ j, U m j * g y j) = ∫ y, ∑ j, U m j * (g y j * ψ y) from
          integral_congr_ae (Eventually.of_forall fun y => by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring),
          integral_finsetSum _ fun j _ => (hint2 j).const_mul _]
        exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

theorem p427_measurable_covTimes (lam : Fin d → ℝ) (r : ℝ) :
    Measurable fun p : Vec d × ℝ => p427CovTimes lam r p.2 := by
  show Measurable fun p : Vec d × ℝ => fun k => p427CovAlpha r k + p427CovBeta lam r k * p.2
  fun_prop

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. `(y, u) ↦ ∂^{(m)}G_u(y)` is measurable. -/
theorem p427_measurable_covGrad (U : Mat d) (lam : Fin d → ℝ) (r : ℝ) (m : Fin d) :
    Measurable fun p : Vec d × ℝ => p427CovGrad U lam r p.2 m p.1 := by
  have hw : Measurable fun p : Vec d × ℝ => U *ᵥ (0 - p.1) :=
    ((continuous_mulVec U).comp (continuous_const.sub continuous_fst)).measurable
  exact (measurable_anisoKernel_uncurry _).comp ((p427_measurable_covTimes lam r).prodMk hw)

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. A Gaussian majorant of `∂^{(m)}G_u`, uniform in `u ∈ [0, 1]`. -/
theorem p427_exists_abs_covGrad_le {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ}
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {r : ℝ} (hr : 0 < r) (m : Fin d) :
    ∃ B : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ y,
      |p427CovGrad U lam r u m y| ≤ B * euclideanHeatKernel (2 * (Λ * r ^ 2)) (0 - y) := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  obtain ⟨B, -, hB⟩ := exists_abs_anisoKernel_le (Pi.single m 1 : Fin d → ℕ) hr2
    (le_mul_of_one_le_left hr2.le hΛ)
  refine ⟨B, fun u hu y => ?_⟩
  have h := hB _ (p427CovTimes_mem hlam r hu) (U *ᵥ (0 - y))
  rwa [euclideanHeatKernel_mulVec_of_orthogonal hU] at h

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **The fundamental theorem of calculus in the covariance and one integration
by parts per frame direction**: `∂_u G_u = ∑_m β_m ∂²_m G_u` (`hasDerivAt_anisoKernel_time`,
the check's `∂_uG_u = r²(ā − I):∇²G_u`), so
`∫ G_1 φ − ∫ G_0 φ = ∫₀¹ ∑_m β_m ∫ ∂^{(m)}G_u (q_m · g) du`. -/
theorem p427_integral_covGaussian_sub_eq_iterated {U : Mat d} (hU : U.transpose * U = 1)
    {lam : Fin d → ℝ} {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {r : ℝ}
    (hr : 0 < r) {φ : Vec d → ℝ} {g : Vec d → Vec d} (hgrad : HasWeakGradient Set.univ φ g)
    (hφ : GaussianIntegrable φ) (hg : ∀ k, GaussianIntegrable (fun y => g y k)) :
    (∫ y, rotKernel U (p427CovTimes lam r 1) 0 0 y * φ y) -
        ∫ y, rotKernel U (p427CovTimes lam r 0) 0 0 y * φ y =
      ∫ u in Ioc (0 : ℝ) 1, ∑ m, p427CovBeta lam r m *
        ∫ y, p427CovGrad U lam r u m y * ∑ j, U m j * g y j := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hτ : r ^ 2 ≤ Λ * r ^ 2 := le_mul_of_one_le_left hr2.le hΛ
  have h := integral_rotKernel_sub_eq_integral (α := p427CovAlpha r) (β := p427CovBeta lam r)
    hU zero_le_one hr2 hτ (fun u hu k => p427CovTimes_mem hlam r hu k) hφ 0
  refine h.trans (setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_)
  have hu' : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hu
  have hb := p427CovTimes_mem hlam r hu'
  have hint : ∀ m, Integrable (fun y =>
      p427CovBeta lam r m * (rotKernel U (p427CovTimes lam r u) (Pi.single m 2) 0 y * φ y)) := by
    intro m
    obtain ⟨B, hB⟩ := exists_abs_rotKernel_le hU hr2 hτ hb (Pi.single m 2) 0
    refine ((hφ.integrable_mul (measurable_rotKernel U _ _ 0).aestronglyMeasurable
      (by positivity : (0 : ℝ) < 2 * (Λ * r ^ 2)) hB).const_mul (p427CovBeta lam r m)).congr
      (Eventually.of_forall fun y => by ring)
  calc ∫ y, (∑ m, p427CovBeta lam r m *
          rotKernel U (fun k => p427CovAlpha r k + p427CovBeta lam r k * u) (Pi.single m 2) 0 y) *
          φ y
      = ∫ y, ∑ m, p427CovBeta lam r m *
          (rotKernel U (p427CovTimes lam r u) (Pi.single m 2) 0 y * φ y) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => by unfold p427CovTimes; ring
    _ = ∑ m, p427CovBeta lam r m *
          ∫ y, rotKernel U (p427CovTimes lam r u) (Pi.single m 2) 0 y * φ y := by
        rw [integral_finsetSum _ fun m _ => hint m]
        exact Finset.sum_congr rfl fun m _ => integral_const_mul _ _
    _ = _ := Finset.sum_congr rfl fun m _ => by
        rw [p427_integral_rotKernel_two_eq hU hgrad hφ hg hr2 hτ hb 0 m]
        rfl

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **Fubini** for one frame direction: for `h` Gaussian integrable,
`∫ (∫₀¹ ∂^{(m)}G_u(y) du) h(y) dy = ∫₀¹ ∫ ∂^{(m)}G_u(y) h(y) dy du`, both sides integrable. -/
theorem p427_integral_covGrad_swap {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ}
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {r : ℝ} (hr : 0 < r) (m : Fin d)
    {h : Vec d → ℝ} (hh : GaussianIntegrable h) :
    Integrable (fun y => (∫ u in Ioc (0 : ℝ) 1, p427CovGrad U lam r u m y) * h y) ∧
      Integrable (fun u => ∫ y, p427CovGrad U lam r u m y * h y)
        (volume.restrict (Ioc (0 : ℝ) 1)) ∧
      ∫ y, (∫ u in Ioc (0 : ℝ) 1, p427CovGrad U lam r u m y) * h y =
        ∫ u in Ioc (0 : ℝ) 1, ∫ y, p427CovGrad U lam r u m y * h y := by
  obtain ⟨B, hB⟩ := p427_exists_abs_covGrad_le hU hΛ hlam hr m
  set s : ℝ := 2 * (Λ * r ^ 2) with hs
  have hs0 : 0 < s := by positivity
  have hF : Integrable (fun p : Vec d × ℝ => p427CovGrad U lam r p.2 m p.1 * h p.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hG : Integrable (fun p : Vec d × ℝ => (B * (euclideanHeatKernel s (0 - p.1) * |h p.1|)) * 1)
        ((volume : Measure (Vec d)).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
      ((hh.2 s hs0 0).const_mul B).mul_prod (integrable_const (1 : ℝ))
    refine hG.mono' ((p427_measurable_covGrad U lam r m).aestronglyMeasurable.mul
      hh.1.comp_fst) ?_
    have hae := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Vec d)))
      (ν := volume.restrict (Ioc (0 : ℝ) 1))).ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs, abs_mul, mul_one]
    calc |p427CovGrad U lam r p.2 m p.1| * |h p.1|
        ≤ (B * euclideanHeatKernel s (0 - p.1)) * |h p.1| :=
          mul_le_mul_of_nonneg_right (hB p.2 (Ioc_subset_Icc_self hp) p.1) (abs_nonneg _)
      _ = _ := by ring
  have hL : (fun y => (∫ u in Ioc (0 : ℝ) 1, p427CovGrad U lam r u m y) * h y) =
      fun y => ∫ u in Ioc (0 : ℝ) 1, p427CovGrad U lam r u m y * h y :=
    funext fun y => (integral_mul_const _ _).symm
  refine ⟨?_, hF.integral_prod_right, ?_⟩
  · rw [hL]
    exact hF.integral_prod_left
  · rw [hL]
    exact integral_integral_swap hF

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **Fubini**: `∫ W · g = ∫₀¹ ∑_m β_m ∫ ∂^{(m)}G_u (q_m · g) du`. -/
theorem p427_integral_dot_covField_eq {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ}
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {r : ℝ} (hr : 0 < r)
    {g : Vec d → Vec d} (hg : ∀ k, GaussianIntegrable (fun y => g y k)) :
    ∫ y, dot (p427CovField U lam r y) (g y) =
      ∫ u in Ioc (0 : ℝ) 1, ∑ m, p427CovBeta lam r m *
        ∫ y, p427CovGrad U lam r u m y * ∑ j, U m j * g y j := by
  have hh : ∀ m : Fin d, GaussianIntegrable (fun y => ∑ j, U m j * g y j) := fun m =>
    GaussianIntegrable.sum _ fun j _ => (hg j).const_mul _
  have hsw := fun m => p427_integral_covGrad_swap hU hΛ hlam hr m (hh m)
  have hdot : ∀ y, dot (p427CovField U lam r y) (g y) = ∑ m, p427CovBeta lam r m *
      ((∫ u in Ioc (0 : ℝ) 1, p427CovGrad U lam r u m y) * ∑ j, U m j * g y j) := by
    intro y
    simp only [dot, p427CovField, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  rw [integral_congr_ae (Eventually.of_forall hdot),
    integral_finsetSum _ fun m _ => ((hsw m).1.const_mul _),
    integral_finsetSum _ fun m _ => ((hsw m).2.1.const_mul _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_const_mul, (hsw m).2.2]

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **The identity of Step 0** (deterministic): for `φ` with weak gradient `g`,
both Gaussian integrable, `∫ Φ^ā_r(0 − y) φ(y) dy − ∫ Φ_{0,r} φ = ∫ W · g`, with
`Φ^ā = p427AdaptedHeatKernel (Uᵀ diag(√λ))` and `W = p427CovField U lam r`. -/
theorem p427_integral_covGaussian_sub_eq {U : Mat d} (hU : U.transpose * U = 1)
    {lam : Fin d → ℝ} {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {r : ℝ}
    (hr : 0 < r) {φ : Vec d → ℝ} {g : Vec d → Vec d} (hgrad : HasWeakGradient Set.univ φ g)
    (hφ : GaussianIntegrable φ) (hg : ∀ k, GaussianIntegrable (fun y => g y k)) :
    (∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) (r ^ 2) (0 - y) * φ y) -
        ∫ y, heatKernel 0 r y * φ y =
      ∫ y, dot (p427CovField U lam r y) (g y) := by
  have hlam0 : ∀ k, 0 < lam k := fun k => one_pos.trans_le (hlam k).1
  have h1 : (fun y => p427AdaptedHeatKernel (p427FrameRoot U lam) (r ^ 2) (0 - y) * φ y) =
      fun y => rotKernel U (p427CovTimes lam r 1) 0 0 y * φ y :=
    funext fun y => by rw [p427_covGaussian_one hU hlam0 hr]
  have h0 : (fun y => heatKernel 0 r y * φ y) =
      fun y => rotKernel U (p427CovTimes lam r 0) 0 0 y * φ y :=
    funext fun y => by rw [p427_covGaussian_zero hU lam hr]
  rw [h1, h0, p427_integral_covGaussian_sub_eq_iterated hU hΛ hlam hr hgrad hφ hg,
    p427_integral_dot_covField_eq hU hΛ hlam hr hg]

end QSH
