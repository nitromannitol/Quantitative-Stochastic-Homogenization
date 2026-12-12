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
the frame (`p427CovField`); the frame kernel is `D G_u(−q_m)`, so `p427CovField` is `−W(y) = W(−y)`
and the identity below carries `+∫ p427CovField · ∇φ` for `∫ Φ^ā_r φ − ∫ Φ_r φ`. Proved here:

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
  (`p427_exists_norm_iteratedFDeriv_covGrad_le`);
* the bound `|∫ W · ∇φ_e| ≤ O_s(C)` through (4.149) (`negativeSobolevCorrectorRescaled_holds`,
  used as a theorem) on the dyadic pieces at `L_k = 4(k+1)r`, with the `W^{m,∞} → H^m` step of
  `Front/MultiIndexIterated.lean` (`p427_integerSobolevTestNorm_le`,
  `p427_exists_covGrad_piece_bounds`, `p427_abs_integral_covGrad_le`), and Step 0 itself
  (`p427_step0`); `QQᵀ = ā` for the frame root (`p427FrameRoot_mul_transpose`).
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The Gaussian of a diagonal covariance -/

/-- `Φ₁(cs, w) = c^{-1/2} Φ₁(s, c^{-1/2} w)`. -/
private theorem p427_heatKernel1_mul_eq {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (w : ℝ) :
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

/-- **The Gaussian of a diagonal covariance as an isotropic heat kernel**
(Filled gap: the bridge):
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

private theorem p427_abs_det_of_orthogonal {U : Mat d} (hU : U.transpose * U = 1) :
    |U.det| = 1 := by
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
W in place of V₁. **The bridge** (Filled gap: the bridge): the adapted heat kernel
`Φ^ā(t, x) = D⁻¹Φ(t, Q⁻¹x)` of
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

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. The initial times `α_k = r²` of the covariance path. -/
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

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. The times of the covariance path: `t_k(u) = (1 + (λ_k − 1)u) r²`,
i.e. `2r²Σ(u)` in the frame. -/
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
`W_j(y) = ∑_m β_m U_{mj} ∫₀¹ ∂^{(m)}G_u(y) du`, `β_m = r²(λ_m − 1)`. Sign: the frame kernel is
`∂^{(m)}G_u(y) = D G_u(y)(−q_m)` (`p427_covGrad_eq_fderiv`), so this field is
`−r² ∫₀¹ (ā − I)∇G_u(y) du = W(−y)`, and the identity proved reads
`∫ Φ^ā_r φ − ∫ Φ_r φ = +∫ p427CovField · ∇φ`, i.e. the check's `∫ Φ_r φ − ∫ Φ^ā_r φ = ∫ W · ∇φ`. -/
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

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. The times of the covariance path are measurable in `u`. -/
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
    have hG : Integrable
        (fun p : Vec d × ℝ => (B * (euclideanHeatKernel s (0 - p.1) * |h p.1|)) * 1)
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

/-! ## The scaling: derivative bounds of `∂^{(m)}G_u` -/

private theorem p427_abs_entry_le_one {U : Mat d} (hU : U.transpose * U = 1) (i j : Fin d) :
    |U i j| ≤ 1 := by
  have h := congrFun (congrFun hU j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  have hle : U i j * U i j ≤ 1 := h ▸ Finset.single_le_sum
    (f := fun k => U k j * U k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  nlinarith [abs_nonneg (U i j), abs_mul_abs_self (U i j)]

/-- `‖x ↦ Ax‖ ≤ ∑_{i,j} |A_{ij}|` for the sup norm of `Vec d`. -/
private theorem p427_norm_mulVecCLM_le (A : Mat d) : ‖p427MulVecCLM A‖ ≤ ∑ i, ∑ j, |A i j| := by
  have h0 : 0 ≤ ∑ i, ∑ j, |A i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun v => ?_
  rw [p427MulVecCLM_apply]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg h0 (norm_nonneg v))).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  calc |(A *ᵥ v) i| = |∑ j, A i j * v j| := rfl
    _ ≤ ∑ j, |A i j| * ‖v‖ := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
    _ = (∑ j, |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i, ∑ j, |A i j|) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, |A i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
          (norm_nonneg _)

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. The linear map `y ↦ −diag(σ(u)^{-1/2}) U y`, `σ_k(u) = 1 + (λ_k − 1)u`. -/
def p427CovMat (U : Mat d) (lam : Fin d → ℝ) (u : ℝ) : Mat d :=
  -(Matrix.diagonal (fun k => (Real.sqrt (1 + (lam k - 1) * u))⁻¹) * U)

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. The coordinates of `p427CovMat U lam u y`. -/
theorem p427CovMat_mulVec_apply (U : Mat d) (lam : Fin d → ℝ) (u : ℝ) (y : Vec d) (k : Fin d) :
    (p427CovMat U lam u *ᵥ y) k = -((Real.sqrt (1 + (lam k - 1) * u))⁻¹ * (U *ᵥ y) k) := by
  rw [p427CovMat, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, Pi.neg_apply,
    Matrix.mulVec_diagonal]

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. `G_u(y) = (∏_k σ_k^{-1/2}) Φ(r², M_u y)` with `M_u = −diag(σ^{-1/2})U` (fill:
the scaling of `G_u` to the isotropic heat kernel at time `r²`). -/
theorem p427_covGaussian_eq (U : Mat d) {lam : Fin d → ℝ} {u : ℝ}
    (hσ : ∀ k, 0 < 1 + (lam k - 1) * u) {r : ℝ} (hr : 0 < r) :
    rotKernel U (p427CovTimes lam r u) 0 0 = fun y =>
      (∏ k, (Real.sqrt (1 + (lam k - 1) * u))⁻¹) *
        euclideanHeatKernel (r ^ 2) (p427CovMat U lam u *ᵥ y) := by
  funext y
  rw [rotKernel, p427CovTimes_eq,
    p427_anisoKernel_zero_mul_eq (c := fun k => 1 + (lam k - 1) * u) hσ (pow_pos hr 2)]
  congr 2
  funext k
  rw [p427CovMat_mulVec_apply, zero_sub, Matrix.mulVec_neg, Pi.neg_apply, mul_neg]

private theorem p427_rpow_sq_eq_inv_pow {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (r ^ 2) ^ (-((d : ℝ) + n) / 2) = r⁻¹ ^ (d + n) := by
  rw [show r ^ 2 = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hr.le,
    show (2 : ℝ) * (-((d : ℝ) + n) / 2) = -((d + n : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **The derivative bounds of `G_u`**
(Filled gap: the scaling `G_u(ry) = r^{-d}g_u(y)`
with `g_u` a Gaussian of covariance between `2I` and `2ΛI`): `‖∇^n G_u(y)‖ ≤
C r^{-(d+n)} e^{-|y|²/(8Λr²)}`, uniformly in the frame and in `u ∈ [0, 1]`. -/
theorem p427_exists_norm_iteratedFDeriv_covGaussian_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {U : Mat d}, U.transpose * U = 1 → ∀ {lam : Fin d → ℝ} {Λ : ℝ}, 1 ≤ Λ →
      (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) → ∀ {r : ℝ}, 0 < r → ∀ u ∈ Icc (0 : ℝ) 1, ∀ y : Vec d,
        ‖iteratedFDeriv ℝ n (rotKernel U (p427CovTimes lam r u) 0 0) y‖ ≤
          C * r⁻¹ ^ (d + n) * Real.exp (-euclideanSq y / (8 * (Λ * r ^ 2))) := by
  obtain ⟨C₀, hC₀, hb⟩ := p427_exists_norm_iteratedFDeriv_heat_le_exp (d := d) n
  refine ⟨C₀ * ((d : ℝ) ^ 2) ^ n, by positivity, ?_⟩
  intro U hU lam Λ hΛ hlam r hr u hu y
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hσ1 : ∀ k, 1 ≤ 1 + (lam k - 1) * u := fun k => by
    nlinarith [(hlam k).1, hu.1]
  have hσΛ : ∀ k, 1 + (lam k - 1) * u ≤ Λ := fun k => by
    nlinarith [(hlam k).1, (hlam k).2, hu.1, hu.2]
  have hσ : ∀ k, 0 < 1 + (lam k - 1) * u := fun k => one_pos.trans_le (hσ1 k)
  set M := p427CovMat U lam u with hM
  set c : ℝ := ∏ k, (Real.sqrt (1 + (lam k - 1) * u))⁻¹ with hc
  have hc0 : 0 ≤ c := Finset.prod_nonneg fun k _ => inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hc1 : c ≤ 1 := Finset.prod_le_one₀ (fun k _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
    fun k _ => inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (hσ1 k))
  have hfun : rotKernel U (p427CovTimes lam r u) 0 0 =
      c • fun y => euclideanHeatKernel (r ^ 2) (M *ᵥ y) := by
    rw [p427_covGaussian_eq U hσ hr]
    rfl
  have hsmooth : ContDiff ℝ ∞ fun y => euclideanHeatKernel (d := d) (r ^ 2) (M *ᵥ y) :=
    (p427_contDiff_heat (r ^ 2)).comp (contDiff_mulVec M)
  rw [hfun, iteratedFDeriv_const_smul_apply (hsmooth.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
  have h1 := norm_iteratedFDeriv_comp_mulVec_le M (p427_contDiff_heat (d := d) (r ^ 2)) n y
  have h2 := hb (r ^ 2) hr2 (M *ᵥ y)
  have h3 : ‖p427MulVecCLM M‖ ≤ (d : ℝ) ^ 2 := by
    refine (p427_norm_mulVecCLM_le M).trans ?_
    have hent : ∀ i j, |M i j| ≤ 1 := fun i j => by
      rw [hM, p427CovMat, Matrix.neg_apply, abs_neg, Matrix.diagonal_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      calc (Real.sqrt (1 + (lam i - 1) * u))⁻¹ * |U i j| ≤ 1 * 1 :=
            mul_le_mul (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (hσ1 i)))
              (p427_abs_entry_le_one hU i j) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ∑ i, ∑ j, |M i j| ≤ ∑ _i : Fin d, ∑ _j : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hent i j
      _ = (d : ℝ) ^ 2 := by simp [sq]
  have hE : euclideanSq y / Λ ≤ euclideanSq (M *ᵥ y) := by
    rw [← euclideanSq_mulVec_of_orthogonal hU y]
    unfold euclideanSq dot
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [p427CovMat_mulVec_apply, neg_mul_neg]
    have hs := Real.mul_self_sqrt (hσ k).le
    have hinv : (Real.sqrt (1 + (lam k - 1) * u))⁻¹ * (U *ᵥ y) k *
        ((Real.sqrt (1 + (lam k - 1) * u))⁻¹ * (U *ᵥ y) k) =
        (U *ᵥ y) k * (U *ᵥ y) k / (1 + (lam k - 1) * u) := by
      calc (Real.sqrt (1 + (lam k - 1) * u))⁻¹ * (U *ᵥ y) k *
            ((Real.sqrt (1 + (lam k - 1) * u))⁻¹ * (U *ᵥ y) k)
          = (U *ᵥ y) k * (U *ᵥ y) k *
              (Real.sqrt (1 + (lam k - 1) * u) * Real.sqrt (1 + (lam k - 1) * u))⁻¹ := by
            rw [mul_inv]
            ring
        _ = _ := by rw [hs, div_eq_mul_inv]
    rw [hinv]
    exact div_le_div_of_nonneg_left (mul_self_nonneg _) (hσ k) (hσΛ k)
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  have h4 : Real.exp (-euclideanSq (M *ᵥ y) / (8 * r ^ 2)) ≤
      Real.exp (-euclideanSq y / (8 * (Λ * r ^ 2))) := by
    refine Real.exp_le_exp.mpr ?_
    have h5 : euclideanSq y / (8 * (Λ * r ^ 2)) ≤ euclideanSq (M *ᵥ y) / (8 * r ^ 2) := by
      rw [show euclideanSq y / (8 * (Λ * r ^ 2)) = (euclideanSq y / Λ) / (8 * r ^ 2) by
        field_simp]
      exact div_le_div_of_nonneg_right hE (by positivity)
    rw [neg_div, neg_div]
    linarith
  rw [p427_rpow_sq_eq_inv_pow hr n] at h2
  have hK : 0 ≤ ‖iteratedFDeriv ℝ n (euclideanHeatKernel (d := d) (r ^ 2)) (M *ᵥ y)‖ :=
    norm_nonneg _
  calc c * ‖iteratedFDeriv ℝ n (fun y => euclideanHeatKernel (r ^ 2) (M *ᵥ y)) y‖
      ≤ 1 * (‖iteratedFDeriv ℝ n (euclideanHeatKernel (d := d) (r ^ 2)) (M *ᵥ y)‖ *
          ‖p427MulVecCLM M‖ ^ n) :=
        mul_le_mul hc1 h1 (norm_nonneg _) zero_le_one
    _ ≤ 1 * ((C₀ * r⁻¹ ^ (d + n) * Real.exp (-euclideanSq y / (8 * (Λ * r ^ 2)))) *
          ((d : ℝ) ^ 2) ^ n) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (h2.trans ?_)
          (pow_le_pow_left₀ (norm_nonneg _) h3 n) (pow_nonneg (norm_nonneg _) _)
          (by positivity)) zero_le_one
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = C₀ * ((d : ℝ) ^ 2) ^ n * r⁻¹ ^ (d + n) *
          Real.exp (-euclideanSq y / (8 * (Λ * r ^ 2))) := by ring

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. `∂^{(m)}G_u = D G_u(−q_m)`, `q_m = Uᵀe_m`. -/
theorem p427_covGrad_eq_fderiv {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ}
    {r u : ℝ} (ht : ∀ k, 0 < p427CovTimes lam r u k) (m : Fin d) (y : Vec d) :
    p427CovGrad U lam r u m y =
      fderiv ℝ (rotKernel U (p427CovTimes lam r u) 0 0) y (-(U.transpose *ᵥ Pi.single m 1)) := by
  rw [fderiv_rotKernel_apply U ht (n := (0 : Fin d → ℕ)) (fun _ => Nat.zero_le 1) 0 y,
    Matrix.mulVec_neg,
    mulVec_transpose_mulVec_single hU]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg, zero_add]
  rw [sum_single_mul m (fun j => rotKernel U (p427CovTimes lam r u) (Pi.single j 1) 0 y)]
  rfl

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **The scaling of the covariance field**
(Filled gap: the scaling): `W(ry) = r^{1−d}w(y)` in the
form of the derivative bounds of its kernels, `‖∇^n ∂^{(m)}G_u(y)‖ ≤
C r^{-(d+n+1)} e^{-|y|²/(8Λr²)}`, uniformly in the frame and in `u ∈ [0, 1]`; with the factor
`β_m = r²(λ_m − 1)` this is `r^{1−d} r^{-n}` times a Gaussian of `y/r`. -/
theorem p427_exists_norm_iteratedFDeriv_covGrad_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {U : Mat d}, U.transpose * U = 1 → ∀ {lam : Fin d → ℝ} {Λ : ℝ}, 1 ≤ Λ →
      (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) → ∀ {r : ℝ}, 0 < r → ∀ u ∈ Icc (0 : ℝ) 1, ∀ (m : Fin d)
        (y : Vec d), ‖iteratedFDeriv ℝ n (p427CovGrad U lam r u m) y‖ ≤
          C * r⁻¹ ^ (d + n + 1) * Real.exp (-euclideanSq y / (8 * (Λ * r ^ 2))) := by
  obtain ⟨C, hC, hb⟩ := p427_exists_norm_iteratedFDeriv_covGaussian_le (d := d) (n + 1)
  refine ⟨C, hC, ?_⟩
  intro U hU lam Λ hΛ hlam r hr u hu m y
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have ht : ∀ k, 0 < p427CovTimes lam r u k := fun k =>
    hr2.trans_le (p427CovTimes_mem hlam r hu k).1
  set G := rotKernel U (p427CovTimes lam r u) 0 0 with hG
  set v : Vec d := -(U.transpose *ᵥ Pi.single m 1) with hv
  have hfun : p427CovGrad U lam r u m = (ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ G :=
    funext fun y => p427_covGrad_eq_fderiv hU ht m y
  have hGs : ContDiff ℝ ∞ G := contDiff_rotKernel U _ 0 0
  have hfs : ContDiff ℝ ∞ (fderiv ℝ G) := hGs.fderiv_right (by exact_mod_cast le_rfl)
  have hv1 : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by
    rw [hv, Pi.neg_apply, norm_neg, p427_transpose_mulVec_single_apply, Real.norm_eq_abs]
    exact p427_abs_entry_le_one hU m j
  have hL : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => by
      rw [ContinuousLinearMap.apply_apply, one_mul]
      calc ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
        _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left hv1 (norm_nonneg L)
        _ = ‖L‖ := mul_one _
  rw [hfun]
  refine ((ContinuousLinearMap.apply ℝ ℝ v).norm_iteratedFDeriv_comp_left
    (hfs.contDiffAt.of_le (by exact_mod_cast le_top)) le_rfl).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  have h := hb hU hΛ hlam hr u hu y
  rw [show d + (n + 1) = d + n + 1 by ring] at h
  calc ‖ContinuousLinearMap.apply ℝ ℝ v‖ * ‖iteratedFDeriv ℝ (n + 1) G y‖
      ≤ 1 * ‖iteratedFDeriv ℝ (n + 1) G y‖ :=
        mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h

/-! ## The normalized `H^m` norm of a smooth function with scaled derivative bounds -/

private theorem p427_scalarRms_le {U : Set (Vec d)} (hU : volume U < ⊤) {f : Vec d → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) : scalarRms volume U f ≤ M := by
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul]
  have hI : ∫ x in U, f x ^ 2 ≤ M ^ 2 * volume.real U := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun x => f x ^ 2)
      (C := M ^ 2) hU fun x _ => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at h)
  have hA : (volume.real U)⁻¹ * ∫ x in U, f x ^ 2 ≤ M ^ 2 := by
    rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ volume.real U) with h0 | hpos
    · rw [← h0, inv_zero, zero_mul]
      positivity
    · calc (volume.real U)⁻¹ * ∫ x in U, f x ^ 2
          ≤ (volume.real U)⁻¹ * (M ^ 2 * volume.real U) :=
            mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr hpos.le)
        _ = M ^ 2 := by field_simp
  calc Real.sqrt ((volume.real U)⁻¹ * ∫ x in U, f x ^ 2) ≤ Real.sqrt (M ^ 2) :=
        Real.sqrt_le_sqrt hA
    _ = M := Real.sqrt_sq hM

/-- The constant of `p427_integerSobolevTestNorm_le`: `∑_β |B₁|^{(|β| − m)/d}`. -/
def p427TestConst (d m : ℕ) : ℝ :=
  ∑ β : Fin d → Fin (m + 1),
    volume.real (originBall d 1) ^ ((((∑ j : Fin d, (β j).val : ℕ) : ℝ) - m) / d)

theorem p427TestConst_nonneg (d m : ℕ) : 0 ≤ p427TestConst d m :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg measureReal_nonneg _

/-- **The normalized `H^m(B_L)` norm (0.26) of a function with scaled derivative bounds**
(Filled gap: the `W^{m,∞} → H^m` step through `abs_multiIndexDerivative_le` of
`Front/MultiIndexIterated.lean`): if `‖∇^n ψ‖ ≤ K ρ^{-n}` for `n ≤ m` and `ρ ≤ L`, then
`‖ψ‖_{H^m(B_L)} ≤ c(d, m) K ρ^{-m}`. -/
theorem p427_integerSobolevTestNorm_le [NeZero d] (m : ℕ) {L ρ K : ℝ} (hρ : 0 < ρ)
    (hρL : ρ ≤ L) (hK : 0 ≤ K) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hb : ∀ n ≤ m, ∀ y, ‖iteratedFDeriv ℝ n ψ y‖ ≤ K * ρ⁻¹ ^ n) :
    integerSobolevTestNorm m (originBall d L) ψ ≤ p427TestConst d m * K * ρ⁻¹ ^ m := by
  have hL0 : 0 < L := hρ.trans_le hρL
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_neZero d
  have hV := volumeReal_originBall_one_pos (d := d)
  have hfin : volume (originBall d L) < ⊤ := by
    have hbd : Bornology.IsBounded (originBall d L) :=
      isBounded_iff_forall_norm_le.mpr ⟨L, fun x hx =>
        (p427_norm_le_euclideanNorm x).trans (le_of_lt hx)⟩
    exact hbd.measure_lt_top
  unfold integerSobolevTestNorm p427TestConst
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  set V := volume.real (originBall d 1)
  split_ifs with hβ
  · set b := ∑ j : Fin d, (β j).val with hbdef
    have hrms : scalarRms volume (originBall d L) (multiIndexDerivative β ψ) ≤ K * ρ⁻¹ ^ b :=
      p427_scalarRms_le hfin (by positivity) fun x => by
        have h1 := abs_multiIndexDerivative_le β (contDiff_infty.mp hψ _) x
        rw [multiIndexList_length] at h1
        exact h1.trans (hb b hβ x)
    rw [← measureReal_def, volumeReal_originBall_rescaled hL0]
    set e : ℝ := ((b : ℝ) - m) / d with he
    have hde : (d : ℝ) * e = (b : ℝ) - m := by
      rw [he]
      field_simp
    have hLe : (L ^ d * V) ^ e = L ^ ((b : ℝ) - m) * V ^ e := by
      rw [Real.mul_rpow (pow_pos hL0 d).le hV.le, ← Real.rpow_natCast L d,
        ← Real.rpow_mul hL0.le, hde]
    have hbm : (b : ℝ) ≤ m := by exact_mod_cast hβ
    have hLρ : L ^ ((b : ℝ) - m) ≤ ρ ^ ((b : ℝ) - m) :=
      Real.rpow_le_rpow_of_nonpos hρ hρL (by linarith)
    have hρe : ρ ^ ((b : ℝ) - m) * ρ⁻¹ ^ b = ρ⁻¹ ^ m := by
      rw [Real.rpow_sub hρ, Real.rpow_natCast, Real.rpow_natCast, inv_pow, inv_pow]
      field_simp
    have hVe : 0 ≤ V ^ e := Real.rpow_nonneg hV.le _
    calc (L ^ d * V) ^ e * scalarRms volume (originBall d L) (multiIndexDerivative β ψ)
        ≤ (L ^ ((b : ℝ) - m) * V ^ e) * (K * ρ⁻¹ ^ b) := by
          rw [hLe]
          exact mul_le_mul_of_nonneg_left hrms
            (mul_nonneg (Real.rpow_nonneg hL0.le _) hVe)
      _ ≤ (ρ ^ ((b : ℝ) - m) * V ^ e) * (K * ρ⁻¹ ^ b) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLρ hVe) ?_
          positivity
      _ = V ^ e * K * ρ⁻¹ ^ m := by
          rw [← hρe]
          ring
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hV.le _) hK) (by positivity)

/-! ## The dyadic pieces -/

private theorem p427_smul_one_mulVec (c : ℝ) (y : Vec d) : (c • (1 : Mat d)) *ᵥ y = c • y := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

private theorem p427_norm_mulVecCLM_smul_one_le (c : ℝ) : ‖p427MulVecCLM (c • (1 : Mat d))‖ ≤ |c| :=
  ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun v => by
    rw [p427MulVecCLM_apply, p427_smul_one_mulVec, norm_smul, Real.norm_eq_abs]

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **The dyadic pieces** of Step 0
(Filled gap: the dyadic sum; checker note W3): the partition
`ringPiece χ r k` of `Ch06/Sec01/GaussianTestPairing.lean` (rescaled reference cutoffs) at the
scale `r`. The `k`-th piece is a test function in `B_{4(k+1)r}`, bounded by one, zero on
`B_{2kr}`, with `‖∇^n‖ ≤ B r^{-n}` for `n ≤ m`; the partial sums are the cutoffs, bounded by one
and tending to one. -/
theorem p427_exists_ringPiece_bounds (d m : ℕ) : ∃ (χ : Vec d → ℝ) (B : ℝ), 0 ≤ B ∧
    ∀ {r : ℝ}, 0 < r → (∀ k : ℕ,
      IsSpatialTest (originBall d (4 * (((k : ℝ) + 1) * r))) (ringPiece χ r k) ∧
      (∀ y, |ringPiece χ r k y| ≤ 1) ∧
      (∀ y, euclideanNorm y < 2 * ((k : ℝ) * r) → ringPiece χ r k y = 0) ∧
      ∀ n ≤ m, ∀ y, ‖iteratedFDeriv ℝ n (ringPiece χ r k) y‖ ≤ B * r⁻¹ ^ n) ∧
    ∀ y, (∀ N, |ringCutoff χ r N y| ≤ 1) ∧
      Tendsto (fun N => ringCutoff χ r N y) atTop (𝓝 1) := by
  obtain ⟨χ, D, -, hχtest, hχb, hχ1, hχD⟩ := exists_nonnegative_reference_spatial_cutoff d
  have hbd : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n χ x‖ ≤ C := fun n =>
    (hχtest.1.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hχtest.2.1.iteratedFDeriv n)
  choose C hC using hbd
  set B₀ : ℝ := ∑ n ∈ Finset.range (m + 1), |C n| with hB₀
  have hB₀0 : 0 ≤ B₀ := Finset.sum_nonneg fun n _ => abs_nonneg _
  have hCn : ∀ n ≤ m, ∀ x, ‖iteratedFDeriv ℝ n χ x‖ ≤ B₀ := fun n hn x =>
    ((hC n x).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun n => |C n|)
      (fun n _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  refine ⟨χ, 2 * B₀, by positivity, fun {r} hr => ?_⟩
  have hcut : ∀ k : ℕ, IsSpatialTest (originBall d (4 * (((k : ℝ) + 1) * r)))
        (ringCutoff χ r k) ∧ (∀ y, 0 ≤ ringCutoff χ r k y ∧ ringCutoff χ r k y ≤ 1) ∧
      (∀ y ∈ originBall d (2 * (((k : ℝ) + 1) * r)), ringCutoff χ r k y = 1) := by
    intro k
    have hkr : 0 < ((k : ℝ) + 1) * r := by positivity
    obtain ⟨h1, h2, h3, -⟩ := rescale_reference_spatial_cutoff hkr hχtest hχb hχ1 hχD
    exact ⟨h1, h2, h3⟩
  have hder : ∀ k : ℕ, ∀ n ≤ m, ∀ y,
      ‖iteratedFDeriv ℝ n (ringCutoff χ r k) y‖ ≤ B₀ * r⁻¹ ^ n := by
    intro k n hn y
    set c : ℝ := (2 * (((k : ℝ) + 1) * r))⁻¹ with hc
    have hc0 : 0 < c := by positivity
    have hcr : c ≤ r⁻¹ := by
      rw [hc]
      refine inv_anti₀ hr ?_
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hfun : ringCutoff χ r k = fun y => χ ((c • (1 : Mat d)) *ᵥ y) :=
      funext fun y => by rw [p427_smul_one_mulVec]; rfl
    rw [hfun]
    refine (norm_iteratedFDeriv_comp_mulVec_le _ hχtest.1 n y).trans ?_
    refine mul_le_mul (hCn n hn _) ((pow_le_pow_left₀ (norm_nonneg _)
      ((p427_norm_mulVecCLM_smul_one_le c).trans (by rw [abs_of_pos hc0]; exact hcr)) n))
      (pow_nonneg (norm_nonneg _) _) hB₀0
  refine ⟨fun k => ?_, fun y => ⟨fun N => ?_, ?_⟩⟩
  · cases k with
    | zero =>
      obtain ⟨h1, h2, -⟩ := hcut 0
      refine ⟨h1, fun y => ?_, fun y hy => ?_, fun n hn y => ?_⟩
      · change |ringCutoff χ r 0 y| ≤ 1
        rw [abs_le]
        exact ⟨by linarith [(h2 y).1], (h2 y).2⟩
      · simp only [Nat.cast_zero, zero_mul, mul_zero] at hy
        exact absurd hy (not_lt.mpr (BaseExponent.euclideanNorm_nonneg y))
      · change ‖iteratedFDeriv ℝ n (ringCutoff χ r 0) y‖ ≤ 2 * B₀ * r⁻¹ ^ n
        refine (hder 0 n hn y).trans ?_
        have : 0 ≤ B₀ * r⁻¹ ^ n := by positivity
        linarith
    | succ k =>
      obtain ⟨⟨h1s, h1c, h1t⟩, h1b, h1one⟩ := hcut (k + 1)
      obtain ⟨⟨h0s, h0c, h0t⟩, h0b, h0one⟩ := hcut k
      have hfun : ringPiece χ r (k + 1) = ringCutoff χ r (k + 1) - ringCutoff χ r k := rfl
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine ⟨⟨?_, ?_, ?_⟩, fun y => ?_, fun y hy => ?_, fun n hn y => ?_⟩
      · rw [hfun]
        exact h1s.sub h0s
      · rw [hfun]
        exact h1c.sub h0c
      · rw [hfun]
        refine (tsupport_sub _ _).trans (Set.union_subset ?_ ?_)
        · exact h1t
        · refine h0t.trans (originBall_subset_originBall ?_)
          push_cast
          nlinarith
      · rw [hfun, Pi.sub_apply, abs_le]
        constructor <;> linarith [(h1b y).1, (h1b y).2, (h0b y).1, (h0b y).2]
      · rw [hfun, Pi.sub_apply, h1one y ?_, h0one y ?_, sub_self]
        · show euclideanNorm y < 2 * (((k : ℝ) + 1) * r)
          push_cast at hy
          exact hy
        · show euclideanNorm y < 2 * ((((k + 1 : ℕ) : ℝ) + 1) * r)
          push_cast at hy ⊢
          nlinarith
      · rw [hfun, iteratedFDeriv_sub_apply (h1s.contDiffAt.of_le (by exact_mod_cast le_top))
          (h0s.contDiffAt.of_le (by exact_mod_cast le_top))]
        refine (norm_sub_le _ _).trans ?_
        have := hder (k + 1) n hn y
        have := hder k n hn y
        linarith
  · obtain ⟨-, h2, -⟩ := hcut N
    rw [abs_le]
    exact ⟨by linarith [(h2 y).1], (h2 y).2⟩
  · refine tendsto_const_nhds.congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨⌈euclideanNorm y / r⌉₊, fun N hN => ((hcut N).2.2 y ?_).symm⟩
    show euclideanNorm y < 2 * (((N : ℝ) + 1) * r)
    have h1 : euclideanNorm y / r ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h2 : euclideanNorm y ≤ N * r := by rwa [div_le_iff₀ hr] at h1
    have h0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith

/-- **Leibniz' rule for a cutoff times a kernel**: if `‖∇^n p‖ ≤ B_p ρ^{-n}` and
`‖∇^n K‖ ≤ B_K ρ^{-n}` on `tsupport p` for `n ≤ M`, then `‖∇^n(pK)‖ ≤ 2^n B_p B_K ρ^{-n}`
everywhere. -/
theorem p427_norm_iteratedFDeriv_mul_le {p K : Vec d → ℝ} (hp : ContDiff ℝ ∞ p)
    (hK : ContDiff ℝ ∞ K) {M : ℕ} {Bp BK ρ : ℝ} (hBp : 0 ≤ Bp) (hBK : 0 ≤ BK) (hρ : 0 < ρ)
    (hpb : ∀ n ≤ M, ∀ y, ‖iteratedFDeriv ℝ n p y‖ ≤ Bp * ρ⁻¹ ^ n)
    (hKb : ∀ n ≤ M, ∀ y ∈ tsupport p, ‖iteratedFDeriv ℝ n K y‖ ≤ BK * ρ⁻¹ ^ n) :
    ∀ n ≤ M, ∀ y, ‖iteratedFDeriv ℝ n (fun y => p y * K y) y‖ ≤ 2 ^ n * Bp * BK * ρ⁻¹ ^ n := by
  intro n hn y
  by_cases hy : y ∈ tsupport p
  · refine (norm_iteratedFDeriv_mul_le hp hK y (by exact_mod_cast le_top)).trans ?_
    calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i p y‖ *
          ‖iteratedFDeriv ℝ (n - i) K y‖
        ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (Bp * BK * ρ⁻¹ ^ n) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 := hpb i (hin.trans hn) y
          have h2 := hKb (n - i) ((Nat.sub_le n i).trans hn) y hy
          have hpow : ρ⁻¹ ^ i * ρ⁻¹ ^ (n - i) = ρ⁻¹ ^ n := by
            rw [← pow_add, Nat.add_sub_cancel' hin]
          calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i p y‖ * ‖iteratedFDeriv ℝ (n - i) K y‖
              ≤ (n.choose i : ℝ) * (Bp * ρ⁻¹ ^ i) * (BK * ρ⁻¹ ^ (n - i)) := by
                gcongr
            _ = (n.choose i : ℝ) * (Bp * BK * (ρ⁻¹ ^ i * ρ⁻¹ ^ (n - i))) := by ring
            _ = _ := by rw [hpow]
      _ = 2 ^ n * Bp * BK * ρ⁻¹ ^ n := by
          rw [← Finset.sum_mul]
          have h := Nat.sum_range_choose n
          have h' : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
            exact_mod_cast h
          rw [h']
          ring
  · have h0 : iteratedFDeriv ℝ n (fun y => p y * K y) y = 0 := by
      by_contra hne
      exact hy (tsupport_mul_subset_left (support_iteratedFDeriv_subset n hne))
    rw [h0, norm_zero]
    positivity

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **The pieces of the covariance kernels**
(Filled gap: the dyadic sum): `η_k ∂^{(m)}G_u` is a test
function in `B_{4(k+1)r}` with `‖η_k ∂^{(m)}G_u‖_{H^M(B_{4(k+1)r})} ≤ A r^{-(d+1+M)} e^{-k/(2Λ)}`,
uniformly in the frame and in `u ∈ [0, 1]` (Leibniz' rule, the scaling bounds and
`p427_integerSobolevTestNorm_le`). -/
theorem p427_exists_covGrad_piece_bounds (d M : ℕ) [NeZero d] :
    ∃ (χ : Vec d → ℝ) (A : ℝ), 0 < A ∧
      (∀ {r : ℝ}, 0 < r → ∀ y, (∀ N, |ringCutoff χ r N y| ≤ 1) ∧
        Tendsto (fun N => ringCutoff χ r N y) atTop (𝓝 1)) ∧
      ∀ {U : Mat d}, U.transpose * U = 1 → ∀ {lam : Fin d → ℝ} {Λ : ℝ}, 1 ≤ Λ →
        (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) → ∀ {r : ℝ}, 0 < r → ∀ u ∈ Icc (0 : ℝ) 1,
          ∀ (m : Fin d) (k : ℕ), Continuous (ringPiece χ r k) ∧ (∀ y, |ringPiece χ r k y| ≤ 1) ∧
            IsSpatialTest (originBall d (4 * (((k : ℝ) + 1) * r)))
              (fun y => ringPiece χ r k y * p427CovGrad U lam r u m y) ∧
            integerSobolevTestNorm M (originBall d (4 * (((k : ℝ) + 1) * r)))
                (fun y => ringPiece χ r k y * p427CovGrad U lam r u m y) ≤
              A * r⁻¹ ^ (d + 1 + M) * Real.exp (-(k : ℝ) / (2 * Λ)) := by
  obtain ⟨χ, B, hB, hχ⟩ := p427_exists_ringPiece_bounds d M
  choose C hC0 hC using fun n => p427_exists_norm_iteratedFDeriv_covGrad_le (d := d) n
  set CK : ℝ := ∑ n ∈ Finset.range (M + 1), C n with hCK
  have hCK0 : 0 ≤ CK := Finset.sum_nonneg fun n _ => hC0 n
  have hCn : ∀ n ≤ M, C n ≤ CK := fun n hn => Finset.single_le_sum (f := C)
    (fun n _ => hC0 n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  set A₀ : ℝ := p427TestConst d M * (2 ^ M * B * CK) with hA₀
  have hA₀0 : 0 ≤ A₀ := mul_nonneg (p427TestConst_nonneg d M) (by positivity)
  refine ⟨χ, A₀ + 1, by linarith, fun hr y => (hχ hr).2 y, ?_⟩
  intro U hU lam Λ hΛ hlam r hr u hu m k
  obtain ⟨hpt, hp1, hp0, hpd⟩ := (hχ hr).1 k
  have hΛ0 : 0 < Λ := one_pos.trans_le hΛ
  set E : ℝ := Real.exp (-(k : ℝ) / (2 * Λ)) with hE
  have hsupp : ∀ y ∈ tsupport (ringPiece χ r k), 2 * ((k : ℝ) * r) ≤ euclideanNorm y := by
    have hcl : IsClosed {y : Vec d | 2 * ((k : ℝ) * r) ≤ euclideanNorm y} :=
      isClosed_le continuous_const euclideanNorm_continuous
    refine fun y hy => (closure_minimal (fun x hx => ?_) hcl) hy
    by_contra hlt
    exact hx (hp0 x (not_le.mp hlt))
  have hKs : ContDiff ℝ ∞ (p427CovGrad U lam r u m) := contDiff_rotKernel U _ _ 0
  have hKb : ∀ n ≤ M, ∀ y ∈ tsupport (ringPiece χ r k),
      ‖iteratedFDeriv ℝ n (p427CovGrad U lam r u m) y‖ ≤ (CK * r⁻¹ ^ (d + 1) * E) * r⁻¹ ^ n := by
    intro n hn y hy
    have h1 := hC n hU hΛ hlam hr u hu m y
    have hexp : Real.exp (-euclideanSq y / (8 * (Λ * r ^ 2))) ≤ E := by
      refine Real.exp_le_exp.mpr ?_
      have hN := hsupp y hy
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos k with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ k := by exact_mod_cast h
          nlinarith
      have h2kr : 0 ≤ 2 * ((k : ℝ) * r) := by positivity
      have hsq : 4 * (k : ℝ) * r ^ 2 ≤ euclideanSq y := by
        rw [← euclideanNorm_sq_eq]
        have := mul_le_mul hN hN h2kr (h2kr.trans hN)
        nlinarith [sq_nonneg r]
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ‖iteratedFDeriv ℝ n (p427CovGrad U lam r u m) y‖
        ≤ C n * r⁻¹ ^ (d + n + 1) * Real.exp (-euclideanSq y / (8 * (Λ * r ^ 2))) := h1
      _ ≤ CK * r⁻¹ ^ (d + n + 1) * E :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hCn n hn) (by positivity)) hexp
            (Real.exp_pos _).le (by positivity)
      _ = (CK * r⁻¹ ^ (d + 1) * E) * r⁻¹ ^ n := by ring
  have hBK : 0 ≤ CK * r⁻¹ ^ (d + 1) * E := by positivity
  have hpK := p427_norm_iteratedFDeriv_mul_le (M := M) hpt.1 hKs hB hBK hr hpd hKb
  refine ⟨hpt.1.continuous, hp1, ⟨hpt.1.mul hKs, hpt.2.1.mul_right,
    tsupport_mul_subset_left.trans hpt.2.2⟩, ?_⟩
  have hρL : r ≤ 4 * (((k : ℝ) + 1) * r) := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  refine (p427_integerSobolevTestNorm_le M hr hρL (K := 2 ^ M * B * (CK * r⁻¹ ^ (d + 1) * E))
    (by positivity) (hpt.1.mul hKs) fun n hn y => (hpK n hn y).trans ?_).trans ?_
  · have h2 : (2 : ℝ) ^ n ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hn
    have h3 : 0 ≤ B * (CK * r⁻¹ ^ (d + 1) * E) * r⁻¹ ^ n := by positivity
    calc 2 ^ n * B * (CK * r⁻¹ ^ (d + 1) * E) * r⁻¹ ^ n
        = 2 ^ n * (B * (CK * r⁻¹ ^ (d + 1) * E) * r⁻¹ ^ n) := by ring
      _ ≤ 2 ^ M * (B * (CK * r⁻¹ ^ (d + 1) * E) * r⁻¹ ^ n) :=
          mul_le_mul_of_nonneg_right h2 h3
      _ = 2 ^ M * B * (CK * r⁻¹ ^ (d + 1) * E) * r⁻¹ ^ n := by ring
  · have h4 : 0 ≤ r⁻¹ ^ (d + 1 + M) * E := by positivity
    calc p427TestConst d M * (2 ^ M * B * (CK * r⁻¹ ^ (d + 1) * E)) * r⁻¹ ^ M
        = A₀ * (r⁻¹ ^ (d + 1 + M) * E) := by rw [hA₀]; ring
      _ ≤ (A₀ + 1) * (r⁻¹ ^ (d + 1 + M) * E) :=
          mul_le_mul_of_nonneg_right (by linarith) h4
      _ = (A₀ + 1) * r⁻¹ ^ (d + 1 + M) * E := by ring

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **One kernel of W against one component, through (4.149) on dyadic pieces**
(Filled gap: the dyadic sum; checker note W3; model `exists_gaussianPairing_const`): if
`|∫ f g_j| ≤ Z_k ‖f‖_{H^M(B_{L_k})}`
for every test function `f` in `B_{L_k}`, `L_k = 4(k+1)r`, then
`|∫ ∂^{(m)}G_u g_j| ≤ ∑_k Z_k⁺ A r^{-(d+1+M)} e^{-k/(2Λ)}`. -/
theorem p427_abs_integral_covGrad_le [NeZero d] {M : ℕ} {χ : Vec d → ℝ} {A : ℝ}
    (hcut : ∀ {r : ℝ}, 0 < r → ∀ y, (∀ N, |ringCutoff χ r N y| ≤ 1) ∧
      Tendsto (fun N => ringCutoff χ r N y) atTop (𝓝 1))
    (hpiece : ∀ {U : Mat d}, U.transpose * U = 1 → ∀ {lam : Fin d → ℝ} {Λ : ℝ}, 1 ≤ Λ →
      (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) → ∀ {r : ℝ}, 0 < r → ∀ u ∈ Icc (0 : ℝ) 1,
        ∀ (m : Fin d) (k : ℕ), Continuous (ringPiece χ r k) ∧ (∀ y, |ringPiece χ r k y| ≤ 1) ∧
          IsSpatialTest (originBall d (4 * (((k : ℝ) + 1) * r)))
            (fun y => ringPiece χ r k y * p427CovGrad U lam r u m y) ∧
          integerSobolevTestNorm M (originBall d (4 * (((k : ℝ) + 1) * r)))
              (fun y => ringPiece χ r k y * p427CovGrad U lam r u m y) ≤
            A * r⁻¹ ^ (d + 1 + M) * Real.exp (-(k : ℝ) / (2 * Λ)))
    {U : Mat d} (hU : U.transpose * U = 1) {lam : Fin d → ℝ} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) {r : ℝ} (hr : 0 < r) {G : Vec d → ℝ}
    (hG : GaussianIntegrable G) (hA : 0 ≤ A) (Z : ℕ → ℝ)
    (hZ : ∀ (k : ℕ) (f : Vec d → ℝ), IsSpatialTest (originBall d (4 * (((k : ℝ) + 1) * r))) f →
      |∫ x, f x * G x| ≤ Z k * integerSobolevTestNorm M (originBall d (4 * (((k : ℝ) + 1) * r))) f)
    (hsum : Summable fun k : ℕ =>
      max (Z k) 0 * (A * r⁻¹ ^ (d + 1 + M) * Real.exp (-(k : ℝ) / (2 * Λ))))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (m : Fin d) :
    |∫ y, p427CovGrad U lam r u m y * G y| ≤
      ∑' k : ℕ, max (Z k) 0 * (A * r⁻¹ ^ (d + 1 + M) * Real.exp (-(k : ℝ) / (2 * Λ))) := by
  set T : ℕ → ℝ := fun k => A * r⁻¹ ^ (d + 1 + M) * Real.exp (-(k : ℝ) / (2 * Λ)) with hT
  set K := p427CovGrad U lam r u m with hK
  obtain ⟨BK, hBK⟩ := p427_exists_abs_covGrad_le hU hΛ hlam hr m
  have hKc : Continuous K := (contDiff_rotKernel U _ _ 0).continuous
  have hKG : Integrable (fun y => K y * G y) :=
    (hG.integrable_mul hKc.aestronglyMeasurable (by positivity : (0 : ℝ) < 2 * (Λ * r ^ 2))
      (hBK u hu)).congr (Eventually.of_forall fun y => mul_comm _ _)
  have hint : ∀ {ψ : Vec d → ℝ}, Continuous ψ → (∀ y, |ψ y| ≤ 1) →
      Integrable (fun y => ψ y * K y * G y) := by
    intro ψ hψ hψ1
    refine hKG.mono ((hψ.aestronglyMeasurable.mul hKc.aestronglyMeasurable).mul hG.1)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
    calc |ψ y| * |K y * G y| ≤ 1 * |K y * G y| :=
          mul_le_mul_of_nonneg_right (hψ1 y) (abs_nonneg _)
      _ = |K y * G y| := one_mul _
  have hpc : ∀ k, Continuous (ringPiece χ r k) := fun k => (hpiece hU hΛ hlam hr u hu m k).1
  have hp1 : ∀ k y, |ringPiece χ r k y| ≤ 1 := fun k => (hpiece hU hΛ hlam hr u hu m k).2.1
  have hcutc : ∀ N, Continuous (ringCutoff χ r N) := fun N => by
    have h : ringCutoff χ r N = fun y => ∑ k ∈ Finset.range (N + 1), ringPiece χ r k y :=
      funext fun y => (sum_ringPiece χ r N y).symm
    rw [h]
    exact continuous_finsetSum _ fun k _ => hpc k
  have hpk : ∀ k, |∫ y, ringPiece χ r k y * K y * G y| ≤ max (Z k) 0 * T k := by
    intro k
    obtain ⟨-, -, htest, hnorm⟩ := hpiece hU hΛ hlam hr u hu m k
    have h := hZ k _ htest
    have hn0 := integerSobolevTestNorm_nonneg' (m := M)
      (originBall d (4 * (((k : ℝ) + 1) * r))) (fun y => ringPiece χ r k y * K y)
    calc |∫ y, ringPiece χ r k y * K y * G y|
        ≤ Z k * integerSobolevTestNorm M (originBall d (4 * (((k : ℝ) + 1) * r)))
            (fun y => ringPiece χ r k y * K y) := h
      _ ≤ max (Z k) 0 * integerSobolevTestNorm M (originBall d (4 * (((k : ℝ) + 1) * r)))
            (fun y => ringPiece χ r k y * K y) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hn0
      _ ≤ max (Z k) 0 * T k := mul_le_mul_of_nonneg_left hnorm (le_max_right _ _)
  have hpart : ∀ N, ∑ k ∈ Finset.range (N + 1), ∫ y, ringPiece χ r k y * K y * G y =
      ∫ y, ringCutoff χ r N y * K y * G y := by
    intro N
    rw [← integral_finsetSum _ fun k _ => hint (hpc k) (hp1 k)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [← sum_ringPiece χ r N y, Finset.sum_mul, Finset.sum_mul]
  have htend : Tendsto (fun N => ∑ k ∈ Finset.range (N + 1),
      ∫ y, ringPiece χ r k y * K y * G y) atTop (𝓝 (∫ y, K y * G y)) := by
    refine (tendsto_congr hpart).mpr ?_
    refine tendsto_integral_of_dominated_convergence (fun y => ‖K y * G y‖)
      (fun N => (hint (hcutc N) fun y => (hcut hr y).1 N).aestronglyMeasurable) hKG.norm
      (fun N => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul]
      calc |ringCutoff χ r N y| * |K y * G y| ≤ 1 * |K y * G y| :=
            mul_le_mul_of_nonneg_right ((hcut hr y).1 N) (abs_nonneg _)
        _ = |K y * G y| := one_mul _
    · have h := ((hcut hr y).2.mul_const (K y)).mul_const (G y)
      rwa [one_mul] at h
  refine le_of_tendsto' htend.abs fun N => ?_
  calc |∑ k ∈ Finset.range (N + 1), ∫ y, ringPiece χ r k y * K y * G y|
      ≤ ∑ k ∈ Finset.range (N + 1), |∫ y, ringPiece χ r k y * K y * G y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (N + 1), max (Z k) 0 * T k := Finset.sum_le_sum fun k _ => hpk k
    _ ≤ ∑' k, max (Z k) 0 * T k :=
        Summable.sum_le_tsum _ (fun k _ => mul_nonneg (le_max_right _ _) (by positivity)) hsum

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. `Q Qᵀ = ā` for `Q = Uᵀ diag(√λ)` in a frame `U ā v = λ ⊙ U v` (W2: the adapted
heat kernel of Step 0 is the Gaussian of covariance `2tā`). -/
theorem p427FrameRoot_mul_transpose {U : Mat d} (hU : U.transpose * U = 1) {A : Mat d}
    {lam : Fin d → ℝ} (hA : ∀ v, U *ᵥ (A *ᵥ v) = fun k => lam k * (U *ᵥ v) k)
    (hlam : ∀ k, 0 ≤ lam k) :
    p427FrameRoot U lam * (p427FrameRoot U lam).transpose = A := by
  have hUA : U * A = Matrix.diagonal lam * U := by
    ext i j
    have h := congrFun (hA (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    rw [Matrix.diagonal_mul]
    exact h
  have hA' : A = U.transpose * (Matrix.diagonal lam * U) := by
    rw [← hUA, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [hA', p427FrameRoot, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal]
  congr 3
  funext k
  exact Real.mul_self_sqrt (hlam k)

private theorem p427_osBound_max_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s θ : ℝ} (h : OsBound P X s θ) : OsBound P (fun x => max (X x) 0) s θ := by
  obtain ⟨hm, hs, hθ, hint⟩ := h
  have e : ∀ x, max (max (X x) 0) 0 = max (X x) 0 := fun x => max_eq_left (le_max_right _ _)
  exact ⟨hm.max measurable_const, hs, hθ, by simpa only [e] using hint⟩

private theorem p427_summable_succ_pow_mul_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ n * Real.exp (-(k : ℝ) / c)) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul n (inv_pos.mpr hc)
  have h1 := (summable_nat_add_iff 1).mpr h
  refine (h1.mul_left (Real.exp c⁻¹)).congr fun k => ?_
  push_cast
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- ROUTE DEVIATION (erratum E-4.27-S6, amended 2026-12-10T02:41Z): Step 0, the covariance field
W in place of V₁. **Step 0 of the gap erratum E-4.27-S6** (`d = 2`): for `s ∈ (0, 2)` there is
`C(s, Λ)` such that for every law there is a homogenization datum (the one of (4.149)) with, for
`|e| ≤ 1`, every orthonormal frame `U ā v = λ ⊙ Uv` of `ā` (`1 ≤ λ_k ≤ Λ`; `Q = Uᵀ diag(√λ)`
satisfies `QQᵀ = ā`, `p427FrameRoot_mul_transpose`) and every `r ≥ 1`, almost surely
`(φ_e ∗ Φ^ā_r)(0) − (φ_e ∗ Φ_r)(0) = ∫ W · ∇φ_e` and `|∫ W · ∇φ_e| ≤ X`, `X ≤ O_s(C)`.
Proof: the identity `p427_integral_covGaussian_sub_eq`; Fubini back to the covariance parameter
(`p427_integral_dot_covField_eq`); for each `u` the dyadic pieces and (4.149)
(`negativeSobolevCorrectorRescaled_holds`, `m = 2`) at `L_k = 4(k+1)r`
(`p427_abs_integral_covGrad_le`); the scales `r² · L_k³ · r^{-5} e^{-k/(2Λ)}` do not depend on
`r`, and Lemma A.4 on `ℕ` (`osBound_tsum_nat`) sums them. -/
theorem p427_step0 (Λ s : ℝ) (hΛ : 1 < Λ) (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e ≤ 1 →
        ∀ (U : Mat 2) (lam : Fin 2 → ℝ), U.transpose * U = 1 →
          (∀ v, U *ᵥ (S.homogenized *ᵥ v) = fun k => lam k * (U *ᵥ v) k) →
          (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) → ∀ r : ℝ, 1 ≤ r →
            ∃ X : CoefficientField 2 Λ → ℝ, OsBound P X s C ∧ ∀ᵐ a ∂P,
              (∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) (r ^ 2) (0 - y) *
                  (S.corrector e).potential a y) -
                  ∫ y, heatKernel 0 r y * (S.corrector e).potential a y =
                ∫ y, dot (p427CovField U lam r y) ((S.corrector e).grad a y) ∧
              |∫ y, dot (p427CovField U lam r y) ((S.corrector e).grad a y)| ≤ X a := by
  have hΛ1 : 1 ≤ Λ := hΛ.le
  have hΛ0 : 0 < Λ := one_pos.trans hΛ
  have hΛm : 0 < Λ - 1 := by linarith
  obtain ⟨C₀, hC₀, h149⟩ :=
    negativeSobolevCorrectorRescaled_holds 2 le_rfl Λ s hΛ hs0 hs2 2 (by norm_num)
  obtain ⟨χ, A, hA, hcut, hpiece⟩ := p427_exists_covGrad_piece_bounds 2 2
  set c₂ : ℝ := (2 * (2 : ℝ) ^ s⁻¹) ^ 2 with hc₂
  set θ : ℕ → ℝ := fun k => c₂ * (128 * (Λ - 1) * A * C₀) *
    (((k : ℝ) + 1) ^ 3 * Real.exp (-(k : ℝ) / (2 * Λ))) with hθ
  have hθ0 : ∀ k, 0 < θ k := fun k => by positivity
  have hθs : Summable θ :=
    (p427_summable_succ_pow_mul_exp 3 (by positivity : (0 : ℝ) < 2 * Λ)).mul_left _
  refine ⟨averageConstant s * ∑' k, θ k, mul_pos (one_pos.trans_le (one_le_averageConstant s))
    (hθs.tsum_pos (fun k => (hθ0 k).le) 0 (hθ0 0)), fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨S, hS⟩ := h149 P hP
  refine ⟨S, fun e he U lam hU _hA hlam r hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hL1 : ∀ k : ℕ, 1 ≤ 4 * (((k : ℝ) + 1) * r) := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  choose Z hZm hZos hZae using fun (k : ℕ) (j : Fin 2) => hS e he _ (hL1 k) j
  set T : ℕ → ℝ := fun k => A * r⁻¹ ^ (2 + 1 + 2) * Real.exp (-(k : ℝ) / (2 * Λ)) with hT
  have hT0 : ∀ k, 0 < T k := fun k => by positivity
  set c : ℝ := 2 * (r ^ 2 * (Λ - 1)) with hc
  have hc0 : 0 < c := by positivity
  set Y : ℕ → CoefficientField 2 Λ → ℝ := fun k a => ∑ j, (c * T k) * max (Z k j a) 0 with hY
  have hY0 : ∀ k a, 0 ≤ Y k a := fun k a =>
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (le_max_right _ _)
  have hYos : ∀ k, OsBound P (Y k) s (θ k) := by
    intro k
    have hpow : (4 * (((k : ℝ) + 1) * r)) ^ (((2 : ℕ) : ℝ) / 2 + ((2 : ℕ) : ℝ)) =
        (4 * (((k : ℝ) + 1) * r)) ^ 3 := by
      rw [show ((2 : ℕ) : ℝ) / 2 + ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin 2)), OsBound P
        (fun a => (c * T k) * max (Z k j a) 0) s
        ((c * T k) * (C₀ * (4 * (((k : ℝ) + 1) * r)) ^ 3)) := fun j _ => by
      have h := (p427_osBound_max_zero (hZos k j)).const_mul (by positivity : 0 < c * T k)
      rwa [hpow] at h
    refine (osBound_finset_sum_of_pos Finset.univ hs0 (by positivity) hj).mono_scale
      (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    simp only [hθ, hT, hc, hc₂]
    rw [inv_pow]
    field_simp
    ring
  obtain ⟨hsumae, hXos⟩ := osBound_tsum_nat hY0 hθs hYos
  refine ⟨fun a => ∑' k, Y k a, hXos, ?_⟩
  have hZall : ∀ᵐ a ∂P, ∀ (k : ℕ) (j : Fin 2) (f : Vec 2 → ℝ),
      IsSpatialTest (originBall 2 (4 * (((k : ℝ) + 1) * r))) f →
      |∫ x, f x * (S.corrector e).grad a x j| ≤
        Z k j a * integerSobolevTestNorm 2 (originBall 2 (4 * (((k : ℝ) + 1) * r))) f := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    exact hZae k
  filter_upwards [hZall, Corrector.ae_heatCalculusData hΛ1 (S.corrector e), hsumae]
    with a hZa hH hsum
  have hφ : GaussianIntegrable ((S.corrector e).potential a) :=
    ⟨hH.aestronglyMeasurable, fun t ht x => hH.integrable_abs ht x⟩
  have hg : ∀ k, GaussianIntegrable (fun y => (S.corrector e).grad a y k) := fun k =>
    ⟨hH.aestronglyMeasurable_grad k, fun t ht x => hH.integrable_grad t ht x k⟩
  refine ⟨p427_integral_covGaussian_sub_eq hU hΛ1 hlam hr0 hH.weak_gradient hφ hg, ?_⟩
  rw [p427_integral_dot_covField_eq hU hΛ1 hlam hr0 hg]
  set Sj : Fin 2 → ℝ := fun j => ∑' k, max (Z k j a) 0 * T k with hSj
  have hsj : ∀ j, Summable (fun k => max (Z k j a) 0 * T k) := fun j =>
    (hsum.div_const c).of_nonneg_of_le (fun k => mul_nonneg (le_max_right _ _) (hT0 k).le)
      fun k => by
        rw [le_div_iff₀ hc0]
        calc max (Z k j a) 0 * T k * c = (c * T k) * max (Z k j a) 0 := by ring
          _ ≤ Y k a := Finset.single_le_sum (f := fun j' => (c * T k) * max (Z k j' a) 0)
              (fun j' _ => mul_nonneg (by positivity) (le_max_right _ _)) (Finset.mem_univ j)
  have hkey : ∀ u ∈ Icc (0 : ℝ) 1, ∀ m j,
      |∫ y, p427CovGrad U lam r u m y * (S.corrector e).grad a y j| ≤ Sj j :=
    fun u hu m j => p427_abs_integral_covGrad_le hcut hpiece hU hΛ1 hlam hr0 (hg j) hA.le
      (fun k => Z k j a) (fun k f hf => hZa k j f hf) (hsj j) hu m
  have hYeq : ∑' k, Y k a = c * ∑ j, Sj j := by
    have hYk : ∀ k, Y k a = ∑ j, c * (max (Z k j a) 0 * T k) := fun k =>
      Finset.sum_congr rfl fun j _ => by ring
    rw [tsum_congr hYk, Summable.tsum_finsetSum fun j _ => (hsj j).mul_left c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => tsum_mul_left
  have hF : ∀ u ∈ Ioc (0 : ℝ) 1, ‖∑ m, p427CovBeta lam r m *
      ∫ y, p427CovGrad U lam r u m y * ∑ j, U m j * (S.corrector e).grad a y j‖ ≤
      c * ∑ j, Sj j := by
    intro u hu
    have hu' := Ioc_subset_Icc_self hu
    have hint : ∀ m j, Integrable
        (fun y => p427CovGrad U lam r u m y * (S.corrector e).grad a y j) := fun m j => by
      obtain ⟨BK, hBK⟩ := p427_exists_abs_covGrad_le hU hΛ1 hlam hr0 m
      exact ((hg j).integrable_mul (contDiff_rotKernel U _ _ 0).continuous.aestronglyMeasurable
        (by positivity : (0 : ℝ) < 2 * (Λ * r ^ 2)) (hBK u hu')).congr
        (Eventually.of_forall fun y => mul_comm _ _)
    have hsplit : ∀ m, ∫ y, p427CovGrad U lam r u m y * ∑ j, U m j * (S.corrector e).grad a y j =
        ∑ j, U m j * ∫ y, p427CovGrad U lam r u m y * (S.corrector e).grad a y j := by
      intro m
      rw [show (∫ y, p427CovGrad U lam r u m y * ∑ j, U m j * (S.corrector e).grad a y j) =
          ∫ y, ∑ j, U m j * (p427CovGrad U lam r u m y * (S.corrector e).grad a y j) from
        integral_congr_ae (Eventually.of_forall fun y => by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring),
        integral_finsetSum _ fun j _ => (hint m j).const_mul _]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    have hbeta : ∀ m, |p427CovBeta lam r m| ≤ r ^ 2 * (Λ - 1) := fun m => by
      rw [p427CovBeta, abs_of_nonneg (mul_nonneg (sq_nonneg r)
        (sub_nonneg.mpr (hlam m).1))]
      exact mul_le_mul_of_nonneg_left (by linarith [(hlam m).2]) (sq_nonneg r)
    have hSj0 : ∀ j, 0 ≤ Sj j := fun j =>
      tsum_nonneg fun k => mul_nonneg (le_max_right _ _) (hT0 k).le
    rw [Real.norm_eq_abs]
    calc |∑ m, p427CovBeta lam r m *
          ∫ y, p427CovGrad U lam r u m y * ∑ j, U m j * (S.corrector e).grad a y j|
        ≤ ∑ m : Fin 2, |p427CovBeta lam r m| * ∑ j, Sj j := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          rw [abs_mul, hsplit m]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)) (abs_nonneg _)
          rw [abs_mul]
          calc |U m j| * |∫ y, p427CovGrad U lam r u m y * (S.corrector e).grad a y j|
              ≤ 1 * Sj j := mul_le_mul (p427_abs_entry_le_one hU m j) (hkey u hu' m j)
                (abs_nonneg _) zero_le_one
            _ = Sj j := one_mul _
      _ ≤ ∑ m : Fin 2, r ^ 2 * (Λ - 1) * ∑ j, Sj j := Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_right (hbeta m) (Finset.sum_nonneg fun j _ => hSj0 j)
      _ = c * ∑ j, Sj j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hc]
          simp only [nsmul_eq_mul]
          push_cast
          ring
  have hvol : volume.real (Ioc (0 : ℝ) 1) = 1 := by
    rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  have hmain := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hF
  rw [hvol, mul_one, Real.norm_eq_abs] at hmain
  rw [hYeq]
  exact hmain

end QSH
