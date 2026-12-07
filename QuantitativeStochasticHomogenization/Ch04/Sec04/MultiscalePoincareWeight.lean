import QuantitativeStochasticHomogenization.AppD.HeatSmoothing
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatTransferIdentity

/-!
# Lemma 4.19, preliminaries: the exponential weight and the heat flow in `L²(Ψ_R)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4 (localization estimates), Lemma 4.19 (multiscale Poincaré inequality, heat kernel
version). The weight of the lemma is `Ψ_R(x) = R^{-d} exp(-|x|/R)`, (4.71), and `w(t) = Φ(t) ∗ f` is
the heat extension of `f ∈ L²(Ψ_R)`.

Defined here: the weight `expMask d R = Ψ_R` of (4.71), and the smooth comparable weight
`smoothExpMask d R x = R^{-d} exp(-√(R² + |x|²)/R)`, used in place of `Ψ_R` for the integration by
parts in the proof of Lemma 4.19 (`Ψ_R` is only Lipschitz at the origin).

Proved here:
* `e⁻¹ Ψ_R ≤ Ψ̃_R ≤ Ψ_R`, `Ψ̃_R` is smooth, `∂_j Ψ̃_R(x) = -x_j/(R √(R² + |x|²)) Ψ̃_R(x)` and
  `|∇Ψ̃_R| ≤ Ψ̃_R / R` (the bound `|∇Ψ_R| ≤ Ψ_R/R` used in the book's proof);
* the Gaussian moment `Φ(t, z) e^{|z|/R} ≤ 2^{d/2} e^{2t/R²} Φ(2t, z)`, hence
  `∫ Φ(t, z) e^{|z|/R} dz ≤ 2^{d/2} e^{2t/R²}`;
* the weight under the heat flow: `∫ Φ(t, x - y) Ψ_R(y) dy ≤ 2^{d/2} e² Ψ_R(x)` for `0 < t ≤ R²`,
  and the same for `Ψ̃_R` with the constant `2^{d/2} e³`;
* the heat extension is genuine on `L²(Ψ_R)`: for `t > 0` and every `x`, `y ↦ Φ(t, x - y) f(y)` and
  `y ↦ ∂_jΦ(t, x - y) f(y)` are integrable, and `heatSmooth t f x = ∫ Φ(t, x - y) f(y) dy`;
* Jensen's inequality in `L²(Ψ_R)`: `∫ Ψ_R (Φ(t) ∗ f)² ≤ 2^{d/2} e² ∫ Ψ_R f²` for `0 < t ≤ R²`.
-/

open MeasureTheory
open scoped ContDiff Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The weights -/

/-- The exponential weight `Ψ_R(x) = R^{-d} exp(-|x|/R)` of (4.71). -/
def expMask (d : ℕ) (R : ℝ) (x : Vec d) : ℝ := R ^ (-(d : ℝ)) * Real.exp (-(euclideanNorm x) / R)

/-- The smooth exponential weight `Ψ̃_R(x) = R^{-d} exp(-√(R² + |x|²)/R)`, comparable to the weight
`Ψ_R` of (4.71) (`exp_neg_one_mul_expMask_le_smoothExpMask`, `smoothExpMask_le_expMask`). -/
def smoothExpMask (d : ℕ) (R : ℝ) (x : Vec d) : ℝ :=
  R ^ (-(d : ℝ)) * Real.exp (-Real.sqrt (R ^ 2 + euclideanSq x) / R)

/-- The Euclidean norm is continuous. -/
theorem continuous_euclideanNorm_weight : Continuous (euclideanNorm (d := d)) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- Triangle inequality in the form `|x| ≤ |y| + |x - y|`. -/
theorem euclideanNorm_le_add_euclideanNorm_sub (x y : Vec d) :
    euclideanNorm x ≤ euclideanNorm y + euclideanNorm (x - y) := by
  rw [euclideanNorm_eq_norm, euclideanNorm_eq_norm, euclideanNorm_eq_norm, WithLp.toLp_sub]
  exact norm_le_norm_add_norm_sub' _ _

/-- The Euclidean norm of `x - y` equals that of `y - x`. -/
theorem euclideanNorm_sub_comm_weight (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  rw [euclideanNorm_eq_norm, euclideanNorm_eq_norm, WithLp.toLp_sub, WithLp.toLp_sub]
  exact norm_sub_rev _ _

/-- The weight `Ψ_R` is positive. -/
theorem expMask_pos {R : ℝ} (hR : 0 < R) (x : Vec d) : 0 < expMask d R x :=
  mul_pos (Real.rpow_pos_of_pos hR _) (Real.exp_pos _)

/-- The smooth weight `Ψ̃_R` is positive. -/
theorem smoothExpMask_pos {R : ℝ} (hR : 0 < R) (x : Vec d) : 0 < smoothExpMask d R x :=
  mul_pos (Real.rpow_pos_of_pos hR _) (Real.exp_pos _)

/-- The weight `Ψ_R` is continuous. -/
theorem continuous_expMask (R : ℝ) : Continuous (expMask d R) := by
  have h := continuous_euclideanNorm_weight (d := d)
  unfold expMask
  fun_prop

/-- `Ψ_R(y) ≤ Ψ_R(x) e^{|x - y|/R}`: the triangle inequality in the exponent of (4.71). -/
theorem expMask_le_mul_exp {R : ℝ} (hR : 0 < R) (x y : Vec d) :
    expMask d R y ≤ expMask d R x * Real.exp (euclideanNorm (x - y) / R) := by
  unfold expMask
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_pos_of_pos hR _).le
  rw [← add_div, div_le_div_iff_of_pos_right hR]
  linarith [euclideanNorm_le_add_euclideanNorm_sub x y]

/-- `1 ≤ Ψ_R(y) R^d e^{|x|/R} e^{|x - y|/R}`: the reciprocal of the weight (4.71) grows at most
exponentially. -/
theorem one_le_expMask_mul {R : ℝ} (hR : 0 < R) (x y : Vec d) :
    1 ≤ expMask d R y * (R ^ (d : ℝ) * Real.exp (euclideanNorm x / R) *
      Real.exp (euclideanNorm (x - y) / R)) := by
  unfold expMask
  have hRd : R ^ (-(d : ℝ)) * R ^ (d : ℝ) = 1 := by
    rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
  have hexp : 1 ≤ Real.exp (-euclideanNorm y / R) * Real.exp (euclideanNorm x / R) *
      Real.exp (euclideanNorm (x - y) / R) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.one_le_exp ?_
    rw [← add_div, ← add_div]
    refine div_nonneg ?_ hR.le
    have := euclideanNorm_le_add_euclideanNorm_sub y x
    rw [euclideanNorm_sub_comm_weight y x] at this
    linarith
  calc (1 : ℝ) ≤ Real.exp (-euclideanNorm y / R) * Real.exp (euclideanNorm x / R) *
      Real.exp (euclideanNorm (x - y) / R) := hexp
    _ = R ^ (-(d : ℝ)) * R ^ (d : ℝ) * (Real.exp (-euclideanNorm y / R) *
        Real.exp (euclideanNorm x / R) * Real.exp (euclideanNorm (x - y) / R)) := by
      rw [hRd, one_mul]
    _ = _ := by ring

/-- `|x| ≤ √(R² + |x|²)`. -/
theorem euclideanNorm_le_sqrt_weight (R : ℝ) (x : Vec d) :
    euclideanNorm x ≤ Real.sqrt (R ^ 2 + euclideanSq x) :=
  Real.sqrt_le_sqrt (by nlinarith [sq_nonneg R])

/-- `√(R² + |x|²) ≤ R + |x|`. -/
theorem sqrt_weight_le {R : ℝ} (hR : 0 ≤ R) (x : Vec d) :
    Real.sqrt (R ^ 2 + euclideanSq x) ≤ R + euclideanNorm x := by
  rw [Real.sqrt_le_left (by positivity [euclideanNorm_nonneg' x])]
  have hn : euclideanNorm x ^ 2 = euclideanSq x := Real.sq_sqrt (euclideanSq_nonneg x)
  nlinarith [euclideanNorm_nonneg' x]

/-- `Ψ̃_R ≤ Ψ_R`. -/
theorem smoothExpMask_le_expMask {R : ℝ} (hR : 0 < R) (x : Vec d) :
    smoothExpMask d R x ≤ expMask d R x := by
  unfold smoothExpMask expMask
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_pos_of_pos hR _).le
  rw [div_le_div_iff_of_pos_right hR]
  linarith [euclideanNorm_le_sqrt_weight R x]

/-- `e⁻¹ Ψ_R ≤ Ψ̃_R`. -/
theorem exp_neg_one_mul_expMask_le_smoothExpMask {R : ℝ} (hR : 0 < R) (x : Vec d) :
    Real.exp (-1) * expMask d R x ≤ smoothExpMask d R x := by
  unfold smoothExpMask expMask
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_pos_of_pos hR _).le
  have h := sqrt_weight_le hR.le x
  have e : -1 + -euclideanNorm x / R = -(R + euclideanNorm x) / R := by field_simp; ring
  rw [e, div_le_div_iff_of_pos_right hR]
  linarith

/-- The smooth weight `Ψ̃_R` is continuous. -/
theorem continuous_smoothExpMask (R : ℝ) : Continuous (smoothExpMask d R) := by
  unfold smoothExpMask euclideanSq dot
  fun_prop

/-- The smooth weight `Ψ̃_R` is `C^∞`. -/
theorem contDiff_smoothExpMask {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (smoothExpMask d R) := by
  have hsq : ContDiff ℝ ∞ (fun x : Vec d => R ^ 2 + euclideanSq x) := by
    unfold euclideanSq dot
    fun_prop
  have hne : ∀ x : Vec d, R ^ 2 + euclideanSq x ≠ 0 := fun x =>
    (by positivity [euclideanSq_nonneg x] : 0 < R ^ 2 + euclideanSq x).ne'
  exact contDiff_const.mul (((hsq.sqrt hne).neg.div_const R).exp)

/-- The Fréchet derivative of `x ↦ |x|²`. -/
theorem hasFDerivAt_euclideanSq_weight (x : Vec d) :
    HasFDerivAt (fun y : Vec d => euclideanSq y)
      (∑ j, (x j • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ) +
        x j • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ))) x := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      HasFDerivAt (fun y : Vec d => y j * y j)
        (x j • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ) +
          x j • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ)) x :=
    fun j _ => (hasFDerivAt_apply (𝕜 := ℝ) j x).fun_mul (hasFDerivAt_apply (𝕜 := ℝ) j x)
  exact HasFDerivAt.fun_sum hterm

/-- The coordinate derivatives of the smooth weight:
`∂_j Ψ̃_R(x) = -x_j / (R √(R² + |x|²)) Ψ̃_R(x)`. -/
theorem coordinateDerivative_smoothExpMask {R : ℝ} (hR : 0 < R) (j : Fin d) (x : Vec d) :
    coordinateDerivative j (smoothExpMask d R) x =
      -(x j / (R * Real.sqrt (R ^ 2 + euclideanSq x))) * smoothExpMask d R x := by
  have hpos : 0 < R ^ 2 + euclideanSq x := by positivity [euclideanSq_nonneg x]
  have hsq : HasFDerivAt (fun y : Vec d => R ^ 2 + euclideanSq y)
      (∑ j, (x j • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ) +
        x j • (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ))) x :=
    (hasFDerivAt_euclideanSq_weight x).const_add _
  have h := (((hsq.sqrt hpos.ne').const_mul (-1 / R)).exp).const_mul (R ^ (-(d : ℝ)))
  unfold coordinateDerivative
  have hfun : smoothExpMask d R = fun y : Vec d =>
      R ^ (-(d : ℝ)) * Real.exp (-1 / R * Real.sqrt (R ^ 2 + euclideanSq y)) := by
    funext y
    unfold smoothExpMask
    congr 2
    ring
  rw [hfun, h.fderiv]
  have hsum : ∑ i, (x i * unitVector j i + x i * unitVector j i) = 2 * x j := by
    simp [unitVector, Pi.single_apply, Finset.sum_add_distrib]
    ring
  simp only [_root_.smul_apply, _root_.sum_apply, _root_.add_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, hsum]
  have hs : 0 < Real.sqrt (R ^ 2 + euclideanSq x) := Real.sqrt_pos.mpr hpos
  field_simp

/-- `|∇Ψ̃_R| ≤ Ψ̃_R / R`: the gradient bound of the weight used in the proof of Lemma 4.19. -/
theorem sum_sq_coordinateDerivative_smoothExpMask_le {R : ℝ} (hR : 0 < R) (x : Vec d) :
    ∑ j, coordinateDerivative j (smoothExpMask d R) x ^ 2 ≤ (smoothExpMask d R x / R) ^ 2 := by
  have hpos : 0 < R ^ 2 + euclideanSq x := by positivity [euclideanSq_nonneg x]
  have hs : 0 < Real.sqrt (R ^ 2 + euclideanSq x) := Real.sqrt_pos.mpr hpos
  have hss : Real.sqrt (R ^ 2 + euclideanSq x) ^ 2 = R ^ 2 + euclideanSq x := Real.sq_sqrt hpos.le
  simp only [coordinateDerivative_smoothExpMask hR]
  set s := Real.sqrt (R ^ 2 + euclideanSq x)
  set S := smoothExpMask d R x
  have hterm : ∀ j, (-(x j / (R * s)) * S) ^ 2 = x j * x j * ((S / R) ^ 2 / s ^ 2) := by
    intro j
    field_simp
  have hQ : ∑ j, x j * x j = euclideanSq x := rfl
  have hsum : ∑ j, (-(x j / (R * s)) * S) ^ 2 =
      euclideanSq x / (R ^ 2 + euclideanSq x) * (S / R) ^ 2 := by
    simp only [hterm]
    rw [← Finset.sum_mul, hQ, hss]
    ring
  rw [hsum]
  have hle : euclideanSq x / (R ^ 2 + euclideanSq x) ≤ 1 :=
    (div_le_one hpos).mpr (by nlinarith [sq_nonneg R])
  calc euclideanSq x / (R ^ 2 + euclideanSq x) * (smoothExpMask d R x / R) ^ 2
      ≤ 1 * (smoothExpMask d R x / R) ^ 2 :=
        mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    _ = (S / R) ^ 2 := one_mul _

/-! ## The Gaussian moment and the weight under the heat flow -/

/-- `Φ(t, z) e^{|z|/R} ≤ 2^{d/2} e^{2t/R²} Φ(2t, z)`, from `|z|/R ≤ |z|²/(8t) + 2t/R²`. -/
theorem euclideanHeatKernel_mul_exp_le {t R : ℝ} (ht : 0 < t) (hR : 0 < R) (z : Vec d) :
    euclideanHeatKernel t z * Real.exp (euclideanNorm z / R) ≤
      2 ^ ((d : ℝ) / 2) * Real.exp (2 * t / R ^ 2) * euclideanHeatKernel (2 * t) z := by
  have hpos : 0 < 4 * Real.pi * t := by positivity
  have htwo : (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
    rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring,
      Real.mul_rpow (by norm_num) hpos.le, ← mul_assoc, ← Real.rpow_add (by norm_num),
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hsq : euclideanNorm z ^ 2 = euclideanSq z := Real.sq_sqrt (euclideanSq_nonneg z)
  have hexp : -euclideanSq z / (4 * t) + euclideanNorm z / R ≤
      2 * t / R ^ 2 + -euclideanSq z / (4 * (2 * t)) := by
    rw [← hsq]
    set n := euclideanNorm z
    have key : 0 ≤ (n * R - 4 * t) ^ 2 / (8 * t * R ^ 2) := by positivity
    have e : (n * R - 4 * t) ^ 2 / (8 * t * R ^ 2) = n ^ 2 / (8 * t) - n / R + 2 * t / R ^ 2 := by
      field_simp
      ring
    have e1 : -n ^ 2 / (4 * t) = -(n ^ 2 / (8 * t)) - n ^ 2 / (8 * t) := by field_simp; ring
    have e2 : -n ^ 2 / (4 * (2 * t)) = -(n ^ 2 / (8 * t)) := by field_simp; ring
    rw [e1, e2]
    linarith
  unfold euclideanHeatKernel
  rw [← htwo]
  have hc : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) := by
    positivity
  calc 2 ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
        Real.exp (-euclideanSq z / (4 * t)) * Real.exp (euclideanNorm z / R)
      = 2 ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
        Real.exp (-euclideanSq z / (4 * t) + euclideanNorm z / R) := by
        rw [Real.exp_add]; ring
    _ ≤ 2 ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
        Real.exp (2 * t / R ^ 2 + -euclideanSq z / (4 * (2 * t))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hc
    _ = _ := by rw [Real.exp_add]; ring

/-- The heat kernel `Φ(t)` is continuous. -/
theorem continuous_euclideanHeatKernel_weight (t : ℝ) :
    Continuous (euclideanHeatKernel (d := d) t) :=
  (contDiff_euclideanHeatKernel t).continuous

/-- The integrand `Φ(t, z) e^{|z|/R}` of the Gaussian moment is nonnegative. -/
theorem euclideanHeatKernel_mul_exp_nonneg {t : ℝ} (ht : 0 < t) (R : ℝ) (z : Vec d) :
    0 ≤ euclideanHeatKernel t z * Real.exp (euclideanNorm z / R) :=
  mul_nonneg (euclideanHeatKernel_nonneg ht.le z) (Real.exp_pos _).le

/-- The Gaussian moment `z ↦ Φ(t, z) e^{|z|/R}` is integrable for every `t > 0`. -/
theorem integrable_euclideanHeatKernel_mul_exp {t R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    Integrable (fun z : Vec d => euclideanHeatKernel t z * Real.exp (euclideanNorm z / R)) := by
  refine ((integrable_euclideanHeatKernel (d := d) (by positivity : 0 < 2 * t)).const_mul
    (2 ^ ((d : ℝ) / 2) * Real.exp (2 * t / R ^ 2))).mono' ?_ ?_
  · exact ((continuous_euclideanHeatKernel_weight t).mul
      (continuous_euclideanNorm_weight.div_const R).rexp).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanHeatKernel_mul_exp_nonneg ht R z)]
    exact euclideanHeatKernel_mul_exp_le ht hR z

/-- The Gaussian moment `∫ Φ(t, z) e^{|z|/R} dz ≤ 2^{d/2} e^{2t/R²}`. -/
theorem integral_euclideanHeatKernel_mul_exp_le {t R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    ∫ z : Vec d, euclideanHeatKernel t z * Real.exp (euclideanNorm z / R) ≤
      2 ^ ((d : ℝ) / 2) * Real.exp (2 * t / R ^ 2) := by
  calc ∫ z : Vec d, euclideanHeatKernel t z * Real.exp (euclideanNorm z / R)
      ≤ ∫ z : Vec d, 2 ^ ((d : ℝ) / 2) * Real.exp (2 * t / R ^ 2) *
          euclideanHeatKernel (2 * t) z :=
        integral_mono (integrable_euclideanHeatKernel_mul_exp ht hR)
          ((integrable_euclideanHeatKernel (by positivity : 0 < 2 * t)).const_mul _)
          fun z => euclideanHeatKernel_mul_exp_le ht hR z
    _ = _ := by
      rw [integral_const_mul, integral_euclideanHeatKernel (by positivity : 0 < 2 * t), mul_one]

/-- The weight (4.71) under the heat flow: `y ↦ Φ(t, x - y) Ψ_R(y)` is integrable for `t > 0`. -/
theorem integrable_euclideanHeatKernel_sub_mul_expMask {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (x : Vec d) :
    Integrable (fun y => euclideanHeatKernel t (x - y) * expMask d R y) := by
  refine (((integrable_euclideanHeatKernel_mul_exp (d := d) ht hR).comp_sub_left x).const_mul
    (expMask d R x)).mono' ?_ ?_
  · exact (((continuous_euclideanHeatKernel_weight t).comp (continuous_const.sub continuous_id)).mul
      (continuous_expMask R)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (euclideanHeatKernel_nonneg ht.le _)
      (expMask_pos hR y).le)]
    calc euclideanHeatKernel t (x - y) * expMask d R y
        ≤ euclideanHeatKernel t (x - y) * (expMask d R x * Real.exp (euclideanNorm (x - y) / R)) :=
          mul_le_mul_of_nonneg_left (expMask_le_mul_exp hR x y)
            (euclideanHeatKernel_nonneg ht.le _)
      _ = _ := by ring

/-- The weight (4.71) under the heat flow, every `t > 0`:
`∫ Φ(t, x - y) Ψ_R(y) dy ≤ 2^{d/2} e^{2t/R²} Ψ_R(x)`. -/
theorem integral_euclideanHeatKernel_sub_mul_expMask_le' {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (x : Vec d) :
    ∫ y, euclideanHeatKernel t (x - y) * expMask d R y ≤
      2 ^ ((d : ℝ) / 2) * Real.exp (2 * t / R ^ 2) * expMask d R x := by
  have hshift := integral_sub_left_eq_self
    (fun z : Vec d => euclideanHeatKernel t z * Real.exp (euclideanNorm z / R)) volume x
  calc ∫ y, euclideanHeatKernel t (x - y) * expMask d R y
      ≤ ∫ y, expMask d R x *
          (euclideanHeatKernel t (x - y) * Real.exp (euclideanNorm (x - y) / R)) :=
        integral_mono (integrable_euclideanHeatKernel_sub_mul_expMask ht hR x)
          (((integrable_euclideanHeatKernel_mul_exp (d := d) ht hR).comp_sub_left x).const_mul _)
          fun y => by
            calc euclideanHeatKernel t (x - y) * expMask d R y
                ≤ euclideanHeatKernel t (x - y) *
                    (expMask d R x * Real.exp (euclideanNorm (x - y) / R)) :=
                  mul_le_mul_of_nonneg_left (expMask_le_mul_exp hR x y)
                    (euclideanHeatKernel_nonneg ht.le _)
              _ = _ := by ring
    _ = expMask d R x * ∫ z, euclideanHeatKernel t z * Real.exp (euclideanNorm z / R) := by
      rw [integral_const_mul, hshift]
    _ ≤ expMask d R x * (2 ^ ((d : ℝ) / 2) * Real.exp (2 * t / R ^ 2)) :=
      mul_le_mul_of_nonneg_left (integral_euclideanHeatKernel_mul_exp_le ht hR)
        (expMask_pos hR x).le
    _ = _ := by ring

/-- **The weight (4.71) under the heat flow**: for `0 < t ≤ R²`,
`∫ Φ(t, x - y) Ψ_R(y) dy ≤ 2^{d/2} e² Ψ_R(x)`. -/
theorem integral_euclideanHeatKernel_sub_mul_expMask_le {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (htR : t ≤ R ^ 2) (x : Vec d) :
    ∫ y, euclideanHeatKernel t (x - y) * expMask d R y ≤
      2 ^ ((d : ℝ) / 2) * Real.exp 2 * expMask d R x := by
  refine (integral_euclideanHeatKernel_sub_mul_expMask_le' ht hR x).trans ?_
  have h2 : 2 * t / R ^ 2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have := (expMask_pos hR x).le
  gcongr

/-- The smooth weight under the heat flow: `y ↦ Φ(t, x - y) Ψ̃_R(y)` is integrable for `t > 0`. -/
theorem integrable_euclideanHeatKernel_sub_mul_smoothExpMask {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (x : Vec d) :
    Integrable (fun y => euclideanHeatKernel t (x - y) * smoothExpMask d R y) := by
  refine (integrable_euclideanHeatKernel_sub_mul_expMask (d := d) ht hR x).mono' ?_ ?_
  · exact (((continuous_euclideanHeatKernel_weight t).comp (continuous_const.sub continuous_id)).mul
      (continuous_smoothExpMask R)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (euclideanHeatKernel_nonneg ht.le _)
      (smoothExpMask_pos hR y).le)]
    exact mul_le_mul_of_nonneg_left (smoothExpMask_le_expMask hR y)
      (euclideanHeatKernel_nonneg ht.le _)

/-- **The smooth weight under the heat flow**: for `0 < t ≤ R²`,
`∫ Φ(t, x - y) Ψ̃_R(y) dy ≤ 2^{d/2} e³ Ψ̃_R(x)`. -/
theorem integral_euclideanHeatKernel_sub_mul_smoothExpMask_le {t R : ℝ} (ht : 0 < t)
    (hR : 0 < R) (htR : t ≤ R ^ 2) (x : Vec d) :
    ∫ y, euclideanHeatKernel t (x - y) * smoothExpMask d R y ≤
      2 ^ ((d : ℝ) / 2) * Real.exp 3 * smoothExpMask d R x := by
  have hcmp : expMask d R x ≤ Real.exp 1 * smoothExpMask d R x := by
    have h := exp_neg_one_mul_expMask_le_smoothExpMask hR x
    have e : expMask d R x = Real.exp 1 * (Real.exp (-1) * expMask d R x) := by
      rw [← mul_assoc, ← Real.exp_add]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_left h (Real.exp_pos 1).le
  calc ∫ y, euclideanHeatKernel t (x - y) * smoothExpMask d R y
      ≤ ∫ y, euclideanHeatKernel t (x - y) * expMask d R y :=
        integral_mono (integrable_euclideanHeatKernel_sub_mul_smoothExpMask ht hR x)
          (integrable_euclideanHeatKernel_sub_mul_expMask ht hR x) fun y =>
            mul_le_mul_of_nonneg_left (smoothExpMask_le_expMask hR y)
              (euclideanHeatKernel_nonneg ht.le _)
    _ ≤ 2 ^ ((d : ℝ) / 2) * Real.exp 2 * expMask d R x :=
      integral_euclideanHeatKernel_sub_mul_expMask_le ht hR htR x
    _ ≤ 2 ^ ((d : ℝ) / 2) * Real.exp 2 * (Real.exp 1 * smoothExpMask d R x) :=
      mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ = _ := by
      rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.exp_add]
      ring

/-! ## The heat extension on `L²(Ψ_R)` -/

/-- A measurable `f` with `∫ Ψ_R f² < ∞` gives an integrable `Ψ_R f²`. -/
theorem integrable_expMask_mul_sq {R : ℝ} {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤) (hR : 0 < R) :
    Integrable (fun y => expMask d R y * f y ^ 2) := by
  refine ⟨(continuous_expMask R).aestronglyMeasurable.mul (hf.pow 2), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun y =>
    mul_nonneg (expMask_pos hR y).le (sq_nonneg _))]
  exact hfin

/-- Cauchy–Schwarz against the weight (4.71): if `k` is continuous and `k(z)² e^{|z|/R}` is
integrable, then `y ↦ k(x - y) f(y)` is integrable for every `f ∈ L²(Ψ_R)` and every `x`. -/
theorem integrable_sub_mul_of_integrable_sq_mul_exp {R : ℝ} (hR : 0 < R) {k : Vec d → ℝ}
    (hk : Continuous k) (hki : Integrable (fun z => k z ^ 2 * Real.exp (euclideanNorm z / R)))
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤) (x : Vec d) :
    Integrable (fun y => k (x - y) * f y) := by
  set B : Vec d → ℝ := fun y => R ^ (d : ℝ) * Real.exp (euclideanNorm x / R) *
    Real.exp (euclideanNorm (x - y) / R) with hBdef
  have hK : Integrable (fun y => R ^ (d : ℝ) * Real.exp (euclideanNorm x / R) *
      (k (x - y) ^ 2 * Real.exp (euclideanNorm (x - y) / R))) :=
    (hki.comp_sub_left x).const_mul _
  have hΨ := integrable_expMask_mul_sq hf hfin hR
  refine ((hK.add hΨ).div_const 2).mono'
    (((hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf) ?_
  refine Filter.Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs]
  set a := k (x - y)
  set b := f y
  set P := expMask d R y
  have hP : 0 < P := expMask_pos hR y
  have hPB : 1 ≤ P * B y := one_le_expMask_mul hR x y
  have hab : 2 * |a * b| ≤ a ^ 2 * B y + P * b ^ 2 := by
    have h1 : 0 ≤ (|a| - P * |b|) ^ 2 := sq_nonneg _
    have h2 : a ^ 2 ≤ a ^ 2 * (P * B y) := le_mul_of_one_le_right (sq_nonneg a) hPB
    have e1 : (|a| - P * |b|) ^ 2 = a ^ 2 - 2 * P * (|a| * |b|) + P ^ 2 * b ^ 2 := by
      rw [sub_sq, mul_pow, sq_abs, sq_abs]
      ring
    rw [e1] at h1
    have e2 : P * (a ^ 2 * B y + P * b ^ 2) = a ^ 2 * (P * B y) + P ^ 2 * b ^ 2 := by ring
    have h3 : P * (2 * |a * b|) ≤ P * (a ^ 2 * B y + P * b ^ 2) := by
      rw [abs_mul, e2]
      linarith
    exact le_of_mul_le_mul_left h3 hP
  have e : (R ^ (d : ℝ) * Real.exp (euclideanNorm x / R) *
      (a ^ 2 * Real.exp (euclideanNorm (x - y) / R)) + P * b ^ 2) / 2 =
      (a ^ 2 * B y + P * b ^ 2) / 2 := by
    rw [hBdef]; ring
  show |a * b| ≤ (R ^ (d : ℝ) * Real.exp (euclideanNorm x / R) *
      (a ^ 2 * Real.exp (euclideanNorm (x - y) / R)) + P * b ^ 2) / 2
  rw [e]
  linarith

/-- The heat kernel is bounded by its prefactor: `Φ(t, z) ≤ (4πt)^{-d/2}`. -/
theorem euclideanHeatKernel_le_prefactor {t : ℝ} (ht : 0 < t) (z : Vec d) :
    euclideanHeatKernel t z ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
  unfold euclideanHeatKernel
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (euclideanSq_nonneg z))
    (by positivity)

/-- `Φ(t)² e^{|z|/R}` is integrable for `t > 0`. -/
theorem integrable_euclideanHeatKernel_sq_mul_exp {t R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    Integrable (fun z : Vec d => euclideanHeatKernel t z ^ 2 * Real.exp (euclideanNorm z / R)) := by
  refine ((integrable_euclideanHeatKernel_mul_exp (d := d) ht hR).const_mul
    ((4 * Real.pi * t) ^ (-(d : ℝ) / 2))).mono' ?_ ?_
  · exact (((continuous_euclideanHeatKernel_weight t).pow 2).mul
      (continuous_euclideanNorm_weight.div_const R).rexp).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    have h0 := euclideanHeatKernel_nonneg ht.le z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right (euclideanHeatKernel_le_prefactor ht z) (by positivity)

/-- The coordinate derivatives of the heat kernel: `∂_jΦ(t, z) = -z_j/(2t) Φ(t, z)`. -/
theorem coordinateDerivative_euclideanHeatKernel_weight (t : ℝ) (j : Fin d) (z : Vec d) :
    coordinateDerivative j (euclideanHeatKernel t) z =
      euclideanHeatKernel t z * (-(1 / (2 * t)) * z j) := by
  unfold coordinateDerivative
  rw [fderiv_euclideanHeatKernel]
  congr 2
  simp [unitVector, Pi.single_apply]

/-- `(∂_jΦ(t))² e^{|z|/R}` is integrable for `t > 0`. -/
theorem integrable_coordinateDerivative_euclideanHeatKernel_sq_mul_exp {t R : ℝ} (ht : 0 < t)
    (hR : 0 < R) (j : Fin d) :
    Integrable (fun z : Vec d =>
      coordinateDerivative j (euclideanHeatKernel t) z ^ 2 * Real.exp (euclideanNorm z / R)) := by
  have hR2 : 0 < R / 2 := by positivity
  refine ((integrable_euclideanHeatKernel_mul_exp (d := d) ht hR2).const_mul
    ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * (1 / (2 * t)) ^ 2 * (2 * R ^ 2))).mono' ?_ ?_
  · simp only [coordinateDerivative_euclideanHeatKernel_weight]
    exact ((((continuous_euclideanHeatKernel_weight t).mul
      (continuous_const.mul (continuous_apply j))).pow 2).mul
      (continuous_euclideanNorm_weight.div_const R).rexp).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [coordinateDerivative_euclideanHeatKernel_weight]
    have h0 := euclideanHeatKernel_nonneg ht.le z
    have hn := euclideanNorm_nonneg' z
    set n := euclideanNorm z
    set E := Real.exp (n / R)
    have hE : 0 < E := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    -- `z_j² ≤ |z|² ≤ 2 R² e^{|z|/R}`
    have hzj : z j ^ 2 ≤ n ^ 2 := by
      rw [show n ^ 2 = euclideanSq z from Real.sq_sqrt (euclideanSq_nonneg z),
        euclideanSq, dot]
      rw [sq]
      exact Finset.single_le_sum (f := fun i => z i * z i) (fun i _ => mul_self_nonneg (z i))
        (Finset.mem_univ j)
    have hq := Real.quadratic_le_exp_of_nonneg (div_nonneg hn hR.le)
    have hnE : n ^ 2 ≤ 2 * R ^ 2 * E := by
      have : (n / R) ^ 2 ≤ 2 * E := by
        have := (div_nonneg hn hR.le); nlinarith
      rw [div_pow, div_le_iff₀ (by positivity)] at this
      linarith
    have hEE : E * E = Real.exp (n / (R / 2)) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have hΦ := euclideanHeatKernel_le_prefactor ht z
    calc (euclideanHeatKernel t z * (-(1 / (2 * t)) * z j)) ^ 2 * E
        = euclideanHeatKernel t z * euclideanHeatKernel t z * (1 / (2 * t)) ^ 2 *
            (z j ^ 2 * E) := by ring
      _ ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * euclideanHeatKernel t z * (1 / (2 * t)) ^ 2 *
            (2 * R ^ 2 * E * E) := by
          gcongr
          exact hzj.trans hnE
      _ = _ := by rw [mul_assoc (2 * R ^ 2) E E, hEE]; ring

/-- `heatSmooth t f x = ∫ Φ(t, x - y) f(y) dy`: the heat extension is the convolution integral. -/
theorem heatSmooth_eq_integral_sub (t : ℝ) (f : Vec d → ℝ) (x : Vec d) :
    heatSmooth t f x = ∫ y, euclideanHeatKernel t (x - y) * f y := by
  have h := integral_sub_left_eq_self
    (fun y : Vec d => euclideanHeatKernel t (x - y) * f y) volume x
  simp only [sub_sub_cancel] at h
  rw [← h]
  simp [heatSmooth, convolution_def]

/-- **The heat extension is genuine on `L²(Ψ_R)`**: for `t > 0`, `f ∈ L²(Ψ_R)` and every `x`,
`y ↦ Φ(t, x - y) f(y)` is integrable. -/
theorem integrable_euclideanHeatKernel_sub_mul {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤) (x : Vec d) :
    Integrable (fun y => euclideanHeatKernel t (x - y) * f y) :=
  integrable_sub_mul_of_integrable_sq_mul_exp hR (continuous_euclideanHeatKernel_weight t)
    (integrable_euclideanHeatKernel_sq_mul_exp ht hR) hf hfin x

/-- The convolution `Φ(t) ∗ f` defining `heatSmooth t f` exists at every point, for `t > 0` and
`f ∈ L²(Ψ_R)`. -/
theorem convolutionExistsAt_heatSmooth {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤) (x : Vec d) :
    ConvolutionExistsAt (euclideanHeatKernel t) f x (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  have h := (integrable_euclideanHeatKernel_sub_mul ht hR hf hfin x).comp_sub_left x
  simp only [sub_sub_cancel] at h
  simpa [ConvolutionExistsAt] using h

/-- For `t > 0`, `f ∈ L²(Ψ_R)` and every `x`, `y ↦ ∂_jΦ(t, x - y) f(y)` is integrable (the kernel
of `∂_j(Φ(t) ∗ f)`). -/
theorem integrable_coordinateDerivative_euclideanHeatKernel_sub_mul {t R : ℝ} (ht : 0 < t)
    (hR : 0 < R) {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤) (j : Fin d) (x : Vec d) :
    Integrable (fun y => coordinateDerivative j (euclideanHeatKernel t) (x - y) * f y) := by
  have hk : Continuous (coordinateDerivative j (euclideanHeatKernel (d := d) t)) := by
    rw [show coordinateDerivative j (euclideanHeatKernel (d := d) t) =
      fun z => euclideanHeatKernel t z * (-(1 / (2 * t)) * z j) from
        funext (coordinateDerivative_euclideanHeatKernel_weight t j)]
    exact (continuous_euclideanHeatKernel_weight t).mul (continuous_const.mul (continuous_apply j))
  exact integrable_sub_mul_of_integrable_sq_mul_exp hR hk
    (integrable_coordinateDerivative_euclideanHeatKernel_sq_mul_exp ht hR j) hf hfin x

/-! ## Jensen's inequality in `L²(Ψ_R)` -/

/-- Jensen's inequality for the heat kernel, pointwise: `(Φ(t) ∗ f)(x)² ≤ (Φ(t) ∗ f²)(x)`. -/
theorem ofReal_heatSmooth_sq_le {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤) (x : Vec d) :
    ENNReal.ofReal (heatSmooth t f x ^ 2) ≤
      ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) * f y ^ 2) := by
  set h : Vec d → ℝ := fun y => euclideanHeatKernel t (x - y) * f y ^ 2 with hhdef
  by_cases hh : ∫⁻ y, ENNReal.ofReal (h y) < ⊤
  swap
  · rw [not_lt, top_le_iff] at hh
    simp only [hhdef] at hh
    rw [hh]
    exact le_top
  have hh0 : ∀ y, 0 ≤ h y := fun y =>
    mul_nonneg (euclideanHeatKernel_nonneg ht.le _) (sq_nonneg _)
  have hhi : Integrable h := by
    refine ⟨(((continuous_euclideanHeatKernel_weight t).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).mul (hf.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hh0)]
    exact hh
  set w := heatSmooth t f x with hwdef
  have hΦ : Integrable (fun y => euclideanHeatKernel t (x - y)) :=
    (integrable_euclideanHeatKernel (d := d) ht).comp_sub_left x
  have hΦ1 : ∫ y, euclideanHeatKernel t (x - y) = 1 := by
    rw [integral_sub_left_eq_self (fun y : Vec d => euclideanHeatKernel t y) volume x]
    exact integral_euclideanHeatKernel ht
  have hΦf := integrable_euclideanHeatKernel_sub_mul ht hR hf hfin x
  set g : Vec d → ℝ := fun y =>
    2 * w * (euclideanHeatKernel t (x - y) * f y) - w ^ 2 * euclideanHeatKernel t (x - y)
    with hgdef
  have hgi : Integrable g := (hΦf.const_mul _).sub (hΦ.const_mul _)
  have hg : ∫ y, g y = w ^ 2 := by
    rw [hgdef, integral_sub (hΦf.const_mul _) (hΦ.const_mul _), integral_const_mul,
      integral_const_mul, hΦ1, ← heatSmooth_eq_integral_sub, ← hwdef]
    ring
  have hgh : ∀ y, g y ≤ h y := fun y => by
    have h0 := euclideanHeatKernel_nonneg ht.le (x - y)
    have : g y = euclideanHeatKernel t (x - y) * (2 * w * f y - w ^ 2) := by
      rw [hgdef]; ring
    rw [this, hhdef]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f y - w)]) h0
  rw [← ofReal_integral_eq_lintegral_ofReal hhi (Filter.Eventually.of_forall hh0), ← hg]
  exact ENNReal.ofReal_le_ofReal (integral_mono hgi hhi hgh)

/-- **Jensen's inequality in `L²(Ψ_R)`**: for `0 < t ≤ R²` and `f ∈ L²(Ψ_R)`,
`∫ Ψ_R (Φ(t) ∗ f)² ≤ 2^{d/2} e² ∫ Ψ_R f²`, with `Ψ_R` the weight (4.71). -/
theorem lintegral_expMask_mul_heatSmooth_sq_le {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (htR : t ≤ R ^ 2) {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤) :
    ∫⁻ x, ENNReal.ofReal (expMask d R x * heatSmooth t f x ^ 2) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
        ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) := by
  set C : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 2 with hCdef
  have hC : 0 ≤ C := by positivity
  -- the inner integral in `x`, by the weight under the heat flow
  have hinner : ∀ y : Vec d, ∫⁻ x, ENNReal.ofReal (expMask d R x * euclideanHeatKernel t (x - y)) ≤
      ENNReal.ofReal (C * expMask d R y) := by
    intro y
    have hint : Integrable (fun x => euclideanHeatKernel t (y - x) * expMask d R x) :=
      integrable_euclideanHeatKernel_sub_mul_expMask ht hR y
    have e : (fun x => ENNReal.ofReal (expMask d R x * euclideanHeatKernel t (x - y))) =
        fun x => ENNReal.ofReal (euclideanHeatKernel t (y - x) * expMask d R x) := by
      funext x
      rw [← neg_sub x y, euclideanHeatKernel_neg, mul_comm]
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x =>
      mul_nonneg (euclideanHeatKernel_nonneg ht.le _) (expMask_pos hR x).le)]
    exact ENNReal.ofReal_le_ofReal (integral_euclideanHeatKernel_sub_mul_expMask_le ht hR htR y)
  have hmeas : AEMeasurable (Function.uncurry fun (x y : Vec d) =>
      ENNReal.ofReal (expMask d R x * euclideanHeatKernel t (x - y) * f y ^ 2))
      (volume.prod volume) := by
    have hcont : Continuous (fun p : Vec d × Vec d =>
        expMask d R p.1 * euclideanHeatKernel t (p.1 - p.2)) :=
      ((continuous_expMask R).comp continuous_fst).mul
        ((continuous_euclideanHeatKernel_weight t).comp (continuous_fst.sub continuous_snd))
    have hf2 : AEStronglyMeasurable (fun p : Vec d × Vec d => f p.2 ^ 2) (volume.prod volume) :=
      (hf.pow 2).comp_snd
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (hcont.aestronglyMeasurable.mul hf2).aemeasurable
  calc ∫⁻ x, ENNReal.ofReal (expMask d R x * heatSmooth t f x ^ 2)
      = ∫⁻ x, ENNReal.ofReal (expMask d R x) * ENNReal.ofReal (heatSmooth t f x ^ 2) := by
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_mul (expMask_pos hR x).le]
    _ ≤ ∫⁻ x, ENNReal.ofReal (expMask d R x) *
          ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) * f y ^ 2) :=
        lintegral_mono fun x => by
          gcongr
          exact ofReal_heatSmooth_sq_le ht hR hf hfin x
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (expMask d R x * euclideanHeatKernel t (x - y) * f y ^ 2) := by
        refine lintegral_congr fun x => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.ofReal_mul (expMask_pos hR x).le, mul_assoc]
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (expMask d R x * euclideanHeatKernel t (x - y) * f y ^ 2) :=
        lintegral_lintegral_swap hmeas
    _ = ∫⁻ y, (∫⁻ x, ENNReal.ofReal (expMask d R x * euclideanHeatKernel t (x - y))) *
          ENNReal.ofReal (f y ^ 2) := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (expMask_pos hR x).le
          (euclideanHeatKernel_nonneg ht.le _))]
    _ ≤ ∫⁻ y, ENNReal.ofReal (C * expMask d R y) * ENNReal.ofReal (f y ^ 2) :=
        lintegral_mono fun y => by
          gcongr
          exact hinner y
    _ = ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg hC (expMask_pos hR y).le),
          ← ENNReal.ofReal_mul hC, mul_assoc]

end QSH
