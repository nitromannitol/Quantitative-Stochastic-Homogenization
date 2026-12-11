import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41LargeScale
import QuantitativeStochasticHomogenization.AppD.LemmaD3
import QuantitativeStochasticHomogenization.Ch01.Sec05.LinearImage
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Dimension
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianCorrectorBounds
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimates
import QuantitativeStochasticHomogenization.Ch04.Sec04.SmoothedObservationDifference
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestDerivatives
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma92Of

/-!
# Remark 4.28, (4.169): the deterministic kernel side

Armstrong–Kuusi–Mourrat, Section 4.6, Remark 4.28 (AKM.txt 12097–12180), in `d = 2`. The proof
of (4.169) works with the difference of kernels `f_r − Φ_r` (AKM.txt 12106–12116), centred at the
point `x` of (4.169):

  `g(z) := f_r(x − z) − Φ_{x,r}(z)`,  `f_r(y) = r^{-2} f(y/r)`  (`Remark428.kernelDiff`).

This file collects the facts about `g` that do not involve the corrector. Under erratum E-4.28-f
(`∇f ∈ L¹`, `∫ |z||f| < ∞`) and ruling b23b-u, `f` enters only through `‖f‖_{L¹}`,
`‖∇f‖_{L¹}` and `∫ |z||f|`, and `‖f‖_{L¹} ≤ |B₁|^{1/2}‖f‖₂ + ∫ |z||f|`.

* The scalings (`z ↦ x − r z`): `∫ f_r(x − ·) = ∫ f`, `‖f_r(x − ·)‖_{L¹} = ‖f‖_{L¹}`,
  `∫ |z − x||f_r(x − z)| dz = r ∫ |z||f|`, and the weak gradient of `f_r(x − ·)` is
  `−r^{-3} (∇f)(r^{-1}(x − ·))`, with `L¹` norm `r^{-1}‖∇f‖_{L¹}`.
* Mass zero (`∫ f = 1 = ∫ Φ_r`, AKM.txt 12106): `∫ g = 0`.
* `‖g‖_{L¹} ≤ ‖f‖_{L¹} + 1`, `‖∂ᵢg‖_{L¹} ≤ r^{-1}(‖∂ᵢf‖_{L¹} + 4)` and
  `∫ |z − x||g| ≤ r (∫ |z||f| + 4)`: the `C` of the printed `O_s(C(1 + ‖∇f‖_{L¹}))`
  (AKM.txt 12130) and of the `L¹` form of the exercise estimate (AKM.txt 12145).
* `g ∈ L²` and the heat calculus of `g` (`HeatCalculusData`).
* Filled gap (E-4.28-f, lc-chk2 aside, small times): the unit-ball Sobolev sum in `d = 2`,
  `∫ ‖u‖_{L²(B_1(w))} dw ≤ C (‖u‖_{L¹} + ‖∇u‖_{L¹})` (`W^{1,1} ⊂ L²` on the balls `B_1(w)`,
  summed over the centres). Route: the Gagliardo–Nirenberg–Sobolev inequality of Mathlib for
  `χ_w (Φ(ε) ∗ u)` (`χ_w` a cutoff of `B_2(w)`, equal to one on `B_1(w)`), the average over
  `w` of `∫_{B_2(w)}`, the `L¹` contraction of `Φ(ε) ∗`, and Fatou's lemma as `ε → 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

noncomputable section

namespace QSH

namespace Remark428

/-! ## The kernels -/

/-- `f_r(x − z) = r^{-2} f(r^{-1}(x − z))`, the kernel of `(φ_e ∗ f_r)(x)` in (4.169). -/
def rescaledKernel (f : Vec 2 → ℝ) (r : ℝ) (x z : Vec 2) : ℝ :=
  r ^ (-2 : ℝ) * f (r⁻¹ • (x - z))

/-- The weak gradient of `z ↦ f_r(x − z)`: `−r^{-3} (∇f)(r^{-1}(x − z))`, with `∂ᵢf = g [i]`. -/
def rescaledGrad (g : List (Fin 2) → Vec 2 → ℝ) (r : ℝ) (x z : Vec 2) : Vec 2 :=
  fun i => -(r ^ (-2 : ℝ) * r⁻¹) * g [i] (r⁻¹ • (x - z))

/-- `g(z) = f_r(x − z) − Φ_{x,r}(z)`, the difference of kernels of AKM.txt 12106. -/
def kernelDiff (f : Vec 2 → ℝ) (r : ℝ) (x z : Vec 2) : ℝ :=
  rescaledKernel f r x z - heatKernel x r z

/-- The weak gradient of `kernelDiff`. -/
def kernelDiffGrad (g : List (Fin 2) → Vec 2 → ℝ) (r : ℝ) (x z : Vec 2) : Vec 2 :=
  rescaledGrad g r x z - gradient (heatKernel x r) z

/-! ## The change of variables `z ↦ x − r z` -/

theorem rpow_neg_two_mul_sq {r : ℝ} (hr : 0 < r) : r ^ (-2 : ℝ) * r ^ 2 = 1 := by
  rw [Real.rpow_neg hr.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    inv_mul_cancel₀ (by positivity)]

theorem integrable_comp_inv_smul_sub {F : Vec 2 → ℝ} (hF : Integrable F) {r : ℝ} (hr : 0 < r)
    (x : Vec 2) : Integrable (fun z => F (r⁻¹ • (x - z))) :=
  (hF.comp_smul (inv_ne_zero hr.ne')).comp_sub_left x

theorem integral_comp_inv_smul_sub (F : Vec 2 → ℝ) {r : ℝ} (hr : 0 < r) (x : Vec 2) :
    ∫ z, F (r⁻¹ • (x - z)) = r ^ 2 * ∫ y, F y := by
  rw [integral_sub_left_eq_self (fun y => F (r⁻¹ • y)) volume x,
    Measure.integral_comp_inv_smul_of_nonneg volume F hr.le, Module.finrank_fin_fun, smul_eq_mul]

/-- `∫ c F(r^{-1}(x − z)) dz = c r² ∫ F`, with integrability. -/
theorem integral_const_mul_comp {F : Vec 2 → ℝ} (hF : Integrable F) {r : ℝ} (hr : 0 < r)
    (x : Vec 2) (c : ℝ) : Integrable (fun z => c * F (r⁻¹ • (x - z))) ∧
      ∫ z, c * F (r⁻¹ • (x - z)) = c * r ^ 2 * ∫ y, F y := by
  refine ⟨(integrable_comp_inv_smul_sub hF hr x).const_mul c, ?_⟩
  rw [integral_const_mul, integral_comp_inv_smul_sub F hr x, mul_assoc]

theorem euclideanNorm_sub_eq {r : ℝ} (hr : 0 < r) (x z : Vec 2) :
    euclideanNorm (z - x) = r * euclideanNorm (r⁻¹ • (x - z)) := by
  rw [euclideanNorm_smul_eq_abs_mul, abs_of_pos (inv_pos.mpr hr), ← mul_assoc,
    mul_inv_cancel₀ hr.ne', one_mul, euclideanNorm_sub_comm]

/-! ## The `f` side: mass, `L¹` norm, first moment -/

variable {f : Vec 2 → ℝ} {r : ℝ}

theorem integrable_rescaledKernel (hf : Integrable f) (hr : 0 < r) (x : Vec 2) :
    Integrable (rescaledKernel f r x) :=
  (integral_const_mul_comp hf hr x _).1

theorem integral_rescaledKernel (hf : Integrable f) (hr : 0 < r) (x : Vec 2) :
    ∫ z, rescaledKernel f r x z = ∫ y, f y := by
  rw [show rescaledKernel f r x = fun z => r ^ (-2 : ℝ) * f (r⁻¹ • (x - z)) from rfl,
    (integral_const_mul_comp hf hr x _).2, rpow_neg_two_mul_sq hr, one_mul]

theorem integral_abs_rescaledKernel (hf : Integrable f) (hr : 0 < r) (x : Vec 2) :
    ∫ z, |rescaledKernel f r x z| = ∫ y, |f y| := by
  have e : (fun z => |rescaledKernel f r x z|) =
      fun z => r ^ (-2 : ℝ) * |f (r⁻¹ • (x - z))| := funext fun z => by
    rw [rescaledKernel, abs_mul, abs_of_pos (by positivity)]
  rw [e, (integral_const_mul_comp hf.abs hr x _).2, rpow_neg_two_mul_sq hr, one_mul]

/-- `∫ |z − x||f_r(x − z)| dz = r ∫ |y||f(y)| dy`. -/
theorem integral_moment_rescaledKernel
    (hm : Integrable (fun y => euclideanNorm y * |f y|)) (hr : 0 < r) (x : Vec 2) :
    Integrable (fun z => euclideanNorm (z - x) * |rescaledKernel f r x z|) ∧
      ∫ z, euclideanNorm (z - x) * |rescaledKernel f r x z| =
        r * ∫ y, euclideanNorm y * |f y| := by
  have e : (fun z => euclideanNorm (z - x) * |rescaledKernel f r x z|) =
      fun z => (r * r ^ (-2 : ℝ)) * (euclideanNorm (r⁻¹ • (x - z)) * |f (r⁻¹ • (x - z))|) :=
    funext fun z => by
      rw [euclideanNorm_sub_eq hr, rescaledKernel, abs_mul, abs_of_pos (by positivity)]
      ring
  obtain ⟨h1, h2⟩ := integral_const_mul_comp hm hr x (r * r ^ (-2 : ℝ))
  rw [e]
  refine ⟨h1, ?_⟩
  rw [h2, mul_assoc r, rpow_neg_two_mul_sq hr, mul_one]

/-! ## The weak gradient of `f_r(x − ·)` -/

/-- `z ↦ f_r(x − z)` has the weak gradient `rescaledGrad`: the chain rule for `y ↦ M y` with
`M = −r^{-1} I` (`HasWeakGradient.comp_linearImage`), then the translation by `x`. -/
theorem hasWeakGradient_rescaledKernel {g : List (Fin 2) → Vec 2 → ℝ}
    (hw : HasWeakGradient univ f (fun y i => g [i] y)) (hr : 0 < r) (x : Vec 2) :
    HasWeakGradient univ (rescaledKernel f r x) (rescaledGrad g r x) := by
  set M : Mat 2 := (-r⁻¹) • (1 : Mat 2) with hM
  have hMv : ∀ v : Vec 2, M.mulVec v = (-r⁻¹) • v := fun v => by
    rw [hM, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hdet : M.det ≠ 0 := by
    rw [hM, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hr.ne'))
  have himg : Matrix.toLin' M '' univ = univ := by
    refine eq_univ_of_forall fun y => ⟨(-r) • y, trivial, ?_⟩
    rw [Matrix.toLin'_apply, hMv, smul_smul, neg_mul_neg, inv_mul_cancel₀ hr.ne', one_smul]
  have h1 := TwoScale.HasWeakGradient.comp_linearImage hdet isOpen_univ (himg ▸ hw)
  have h2 := (h1.comp_sub x).const_mul (r ^ (-2 : ℝ))
  have hpt : ∀ z, M.mulVec (z - x) = r⁻¹ • (x - z) := fun z => by
    rw [hMv, neg_smul, ← smul_neg, neg_sub]
  have hT : M.transpose = M := by rw [hM, Matrix.transpose_smul, Matrix.transpose_one]
  have e1 : (fun z => r ^ (-2 : ℝ) * f (M.mulVec (z - x))) = rescaledKernel f r x :=
    funext fun z => by rw [hpt]; rfl
  have e2 : (fun z => r ^ (-2 : ℝ) •
      M.transpose.mulVec ((fun y (i : Fin 2) => g [i] y) (M.mulVec (z - x)))) =
      rescaledGrad g r x := by
    funext z i
    rw [hT, hMv, hpt]
    simp only [rescaledGrad, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e1, e2] at h2
  exact h2

theorem integral_abs_rescaledGrad {g : List (Fin 2) → Vec 2 → ℝ} (hg : ∀ i : Fin 2,
    Integrable (g [i])) (hr : 0 < r) (x : Vec 2) (i : Fin 2) :
    Integrable (fun z => rescaledGrad g r x z i) ∧
      ∫ z, |rescaledGrad g r x z i| = r⁻¹ * ∫ y, |g [i] y| := by
  have e : (fun z => |rescaledGrad g r x z i|) =
      fun z => (r ^ (-2 : ℝ) * r⁻¹) * |g [i] (r⁻¹ • (x - z))| := funext fun z => by
    rw [rescaledGrad, abs_mul, abs_neg, abs_of_pos (by positivity)]
  refine ⟨(integral_const_mul_comp (hg i) hr x _).1, ?_⟩
  rw [e, (integral_const_mul_comp (hg i).abs hr x _).2,
    show r ^ (-2 : ℝ) * r⁻¹ * r ^ 2 = (r ^ (-2 : ℝ) * r ^ 2) * r⁻¹ by ring,
    rpow_neg_two_mul_sq hr, one_mul]

/-! ## The heat kernel side -/

/-- `‖∂ₖΦ_{x,r}‖_{L¹} ≤ 4/r` in `d = 2`. -/
theorem integral_abs_coordinateDerivative_heatKernel_le (hr : 0 < r) (x : Vec 2) (k : Fin 2) :
    Integrable (fun z => coordinateDerivative k (heatKernel x r) z) ∧
      ∫ z, |coordinateDerivative k (heatKernel x r) z| ≤ 4 / r := by
  have hK : Integrable (fun z => euclideanHeatKernel (2 * r ^ 2) (z - x)) :=
    (integrable_euclideanHeatKernel (by positivity)).comp_sub_right x
  have hK1 : ∫ z, euclideanHeatKernel (2 * r ^ 2) (z - x) = 1 := by
    rw [integral_sub_right_eq_self (fun z => euclideanHeatKernel (2 * r ^ 2) z) x,
      integral_euclideanHeatKernel (by positivity)]
  have hdom := hK.const_mul ((2 : ℝ) ^ (((2 : ℕ) : ℝ) / 2) * (2 / r))
  have hb := abs_coordinateDerivative_heatKernel_le hr x k
  have hc : ((2 : ℝ) ^ (((2 : ℕ) : ℝ) / 2) * (2 / r)) = 4 / r := by
    rw [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one]; ring
  have hint : Integrable (fun z => coordinateDerivative k (heatKernel x r) z) :=
    hdom.mono' ((contDiff_coordinateDerivative' (contDiff_heatKernel x r) k).continuous
      |>.aestronglyMeasurable) (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hb z)
  refine ⟨hint, (integral_mono hint.abs hdom fun z => hb z).trans ?_⟩
  rw [integral_const_mul, hK1, mul_one, hc]

/-! ## The difference `g = f_r(x − ·) − Φ_{x,r}` -/

variable {g : List (Fin 2) → Vec 2 → ℝ}

theorem integrable_kernelDiff (hf : Integrable f) (hr : 0 < r) (x : Vec 2) :
    Integrable (kernelDiff f r x) :=
  (integrable_rescaledKernel hf hr x).sub (integrable_heatKernel x hr)

/-- **Mass zero** (AKM.txt 12106): `∫ g = ∫ f − ∫ Φ_r = 0`. -/
theorem integral_kernelDiff (hf : Integrable f) (hf1 : ∫ y, f y = 1) (hr : 0 < r) (x : Vec 2) :
    ∫ z, kernelDiff f r x z = 0 := by
  rw [show kernelDiff f r x = fun z => rescaledKernel f r x z - heatKernel x r z from rfl,
    integral_sub (integrable_rescaledKernel hf hr x) (integrable_heatKernel x hr),
    integral_rescaledKernel hf hr x, hf1, integral_heatKernel x hr, sub_self]

/-- `‖g‖_{L¹} ≤ ‖f‖_{L¹} + 1`. -/
theorem integral_abs_kernelDiff_le (hf : Integrable f) (hr : 0 < r) (x : Vec 2) :
    ∫ z, |kernelDiff f r x z| ≤ (∫ y, |f y|) + 1 := by
  have h1 := integrable_rescaledKernel hf hr x
  have h2 := integrable_heatKernel x hr
  calc ∫ z, |kernelDiff f r x z|
      ≤ ∫ z, (|rescaledKernel f r x z| + heatKernel x r z) :=
        integral_mono (integrable_kernelDiff hf hr x).abs (h1.abs.add h2) fun z => by
          have := heatKernel_nonneg x r z
          exact (abs_sub _ _).trans (by rw [abs_of_nonneg this])
    _ = _ := by rw [integral_add h1.abs h2, integral_abs_rescaledKernel hf hr x,
          integral_heatKernel x hr]

/-- `∫ |z − x||g(z)| dz ≤ r (∫ |y||f| + 4)`: the moment behind the `L¹` form of the exercise
estimate (AKM.txt 12145). -/
theorem integral_moment_kernelDiff_le (hf : Integrable f)
    (hm : Integrable (fun y => euclideanNorm y * |f y|)) (hr : 0 < r) (x : Vec 2) :
    Integrable (fun z => euclideanNorm (z - x) * |kernelDiff f r x z|) ∧
      ∫ z, euclideanNorm (z - x) * |kernelDiff f r x z| ≤
        r * ((∫ y, euclideanNorm y * |f y|) + 4) := by
  obtain ⟨h1, h1e⟩ := integral_moment_rescaledKernel hm hr x
  obtain ⟨h2, h2e⟩ := integrable_heatKernel_mul_euclideanNorm_sub (d := 2) x hr
  have h2' : Integrable (fun z => euclideanNorm (z - x) * heatKernel x r z) :=
    h2.congr (Eventually.of_forall fun z => mul_comm _ _)
  have hpt : ∀ z, euclideanNorm (z - x) * |kernelDiff f r x z| ≤
      euclideanNorm (z - x) * |rescaledKernel f r x z| +
        euclideanNorm (z - x) * heatKernel x r z := fun z => by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (euclideanNorm_nonneg _)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (heatKernel_nonneg x r z)])
  have hm' : AEStronglyMeasurable (fun z => euclideanNorm (z - x) * |kernelDiff f r x z|)
      volume :=
    ((continuous_euclideanNorm_vec.comp (continuous_id.sub continuous_const))
      |>.aestronglyMeasurable).mul (integrable_kernelDiff hf hr x).abs.aestronglyMeasurable
  have hint := (h1.add h2').mono' hm' (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (euclideanNorm_nonneg _) (abs_nonneg _))]
    exact hpt z)
  refine ⟨hint, ?_⟩
  calc ∫ z, euclideanNorm (z - x) * |kernelDiff f r x z|
      ≤ ∫ z, (euclideanNorm (z - x) * |rescaledKernel f r x z| +
          euclideanNorm (z - x) * heatKernel x r z) := integral_mono hint (h1.add h2') hpt
    _ = r * (∫ y, euclideanNorm y * |f y|) +
          ∫ z, heatKernel x r z * euclideanNorm (z - x) := by
        rw [integral_add h1 h2', h1e]
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
    _ ≤ r * (∫ y, euclideanNorm y * |f y|) + 4 * r := by
        gcongr
        refine h2e.trans (le_of_eq ?_)
        rw [show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num, Real.rpow_one]; ring
    _ = _ := by ring

/-- The weak gradient of `g`. -/
theorem hasWeakGradient_kernelDiff (hw : HasWeakGradient univ f (fun y i => g [i] y))
    (hr : 0 < r) (x : Vec 2) :
    HasWeakGradient univ (kernelDiff f r x) (kernelDiffGrad g r x) :=
  hasWeakGradient_sub (hasWeakGradient_rescaledKernel hw hr x)
    (hasWeakGradient_of_contDiff (contDiff_heatKernel x r))

/-- `‖∂ᵢg‖_{L¹} ≤ r^{-1}(‖∂ᵢf‖_{L¹} + 4)`: the `‖∇f_r‖_{L¹} + ‖∇Φ_r‖_{L¹}` of AKM.txt 12130. -/
theorem integral_abs_kernelDiffGrad_le (hg : ∀ i : Fin 2, Integrable (g [i])) (hr : 0 < r)
    (x : Vec 2) (i : Fin 2) :
    Integrable (fun z => kernelDiffGrad g r x z i) ∧
      ∫ z, |kernelDiffGrad g r x z i| ≤ r⁻¹ * ((∫ y, |g [i] y|) + 4) := by
  obtain ⟨h1, h1e⟩ := integral_abs_rescaledGrad hg hr x i
  obtain ⟨h2, h2e⟩ := integral_abs_coordinateDerivative_heatKernel_le hr x i
  have hint : Integrable (fun z => kernelDiffGrad g r x z i) := h1.sub h2
  refine ⟨hint, ?_⟩
  calc ∫ z, |kernelDiffGrad g r x z i|
      ≤ ∫ z, (|rescaledGrad g r x z i| + |coordinateDerivative i (heatKernel x r) z|) :=
        integral_mono hint.abs (h1.abs.add h2.abs) fun z => abs_sub _ _
    _ ≤ r⁻¹ * (∫ y, |g [i] y|) + 4 / r := by
        rw [integral_add h1.abs h2.abs, h1e]; gcongr
    _ = _ := by rw [div_eq_inv_mul]; ring

/-! ## `g ∈ L²` and its heat calculus -/

theorem memLp_kernelDiff (hf : Integrable f) (hf2 : MemLp f 2 volume) (hr : 0 < r) (x : Vec 2) :
    MemLp (kernelDiff f r x) 2 volume := by
  have h1 : MemLp (rescaledKernel f r x) 2 volume := by
    refine (memLp_two_iff_integrable_sq (integrable_rescaledKernel hf hr x).1).mpr ?_
    refine (integral_const_mul_comp hf2.integrable_sq hr x ((r ^ (-2 : ℝ)) ^ 2)).1.congr
      (Eventually.of_forall fun z => ?_)
    simp only [rescaledKernel]
    ring
  have h2 : MemLp (heatKernel x r) 2 volume :=
    (memLp_two_iff_integrable_sq (integrable_heatKernel x hr).1).mpr
      (((memLp_euclideanHeatKernel (d := 2) (t := r ^ 2) (by positivity)).integrable_sq)
        |>.comp_sub_right x)
  exact h1.sub h2

/-- A function in `L²` with a weak gradient in `L¹` satisfies the hypotheses of the heat
calculus (`L²(Ψ_R)` because `Ψ_R ≤ R^{-d}`; `Φ(s, x − ·) ≤ (4πs)^{-d/2}`). -/
theorem heatCalculusData_of_memLp {d : ℕ} {u : Vec d → ℝ} {G : Vec d → Vec d}
    (hw : HasWeakGradient univ u G) (hu : MemLp u 2 volume)
    (hG : ∀ i, Integrable (fun z => G z i)) : HeatCalculusData u G where
  weak_gradient := hw
  memLp_ball _ _ := hu.restrict _
  lintegral_expMask_lt_top R hR := by
    refine lt_of_le_of_lt (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (?_ : expMask d R y ≤ R ^ (-(d : ℝ))) (sq_nonneg (u y))))
      (hu.integrable_sq.const_mul _).lintegral_lt_top
    unfold expMask
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (euclideanNorm_nonneg _)) hR.le
  integrable_grad s hs x j := by
    refine ((hG j).abs.const_mul ((4 * Real.pi * s) ^ (-(d : ℝ) / 2))).mono'
      ((((continuous_euclideanHeatKernel s).comp (continuous_const.sub continuous_id))
        |>.aestronglyMeasurable).mul (hG j).abs.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]
    exact mul_le_mul_of_nonneg_right (euclideanHeatKernel_le_const hs _) (abs_nonneg _)

theorem heatCalculusData_kernelDiff (hw : HasWeakGradient univ f (fun y i => g [i] y))
    (hf : Integrable f) (hf2 : MemLp f 2 volume) (hg : ∀ i : Fin 2, Integrable (g [i]))
    (hr : 0 < r) (x : Vec 2) : HeatCalculusData (kernelDiff f r x) (kernelDiffGrad g r x) :=
  heatCalculusData_of_memLp (hasWeakGradient_kernelDiff hw hr x) (memLp_kernelDiff hf hf2 hr x)
    fun i => (integral_abs_kernelDiffGrad_le hg hr x i).1

/-- `‖f‖_{L¹} ≤ |B₁|^{1/2}‖f‖_{L²} + ∫ |y||f(y)|`: the way `‖f‖₂` enters the constant. -/
theorem integral_abs_le_of_memLp (hf2 : MemLp f 2 volume)
    (hm : Integrable (fun y => euclideanNorm y * |f y|)) :
    ∫ y, |f y| ≤ Real.sqrt (volume (ball (0 : Vec 2) 1)).toReal * (eLpNorm f 2 volume).toReal +
      ∫ y, euclideanNorm y * |f y| := by
  set B := ball (0 : Vec 2) 1 with hB
  have hBm : MeasurableSet B := measurableSet_ball_zero 1
  have hBt : volume B ≠ ⊤ := volume_ball_ne_top one_pos
  have hfB : IntegrableOn f B := by
    have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBt
    exact (hf2.restrict B).integrable (by norm_num)
  have hpt : ∀ y, |f y| ≤ B.indicator (fun y => |f y|) y + euclideanNorm y * |f y| := by
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact le_add_of_nonneg_right (mul_nonneg (euclideanNorm_nonneg _) (abs_nonneg _))
    · rw [indicator_of_notMem hy, zero_add]
      have : 1 ≤ euclideanNorm y := by
        by_contra h
        exact hy (show euclideanNorm (y - 0) < 1 by rw [sub_zero]; exact not_le.mp h)
      exact le_mul_of_one_le_left (abs_nonneg _) this
  have hfBi : Integrable (B.indicator fun y => |f y|) :=
    (show IntegrableOn (fun y => |f y|) B volume from hfB.abs).integrable_indicator hBm
  have hL1 : ∫ y in B, |f y| ≤
      Real.sqrt (volume B).toReal * (eLpNorm f 2 volume).toReal := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B)
      (p := 1) (q := 2) (by norm_num) hf2.aestronglyMeasurable.restrict
    rw [Measure.restrict_apply_univ] at h
    have h' := h.trans (mul_le_mul_of_nonneg_right (eLpNorm_restrict_le f 2 volume B)
      (by positivity))
    have hfin : eLpNorm f 2 volume * volume B ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
        ≠ ⊤ :=
      ENNReal.mul_ne_top hf2.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBt)
    have h2 := ENNReal.toReal_mono hfin h'
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      eLpNorm_one_eq_lintegral_enorm hf2.aestronglyMeasurable.restrict,
      ← integral_norm_eq_lintegral_enorm hf2.aestronglyMeasurable.restrict] at h2
    simp only [Real.norm_eq_abs, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h2
    rw [Real.sqrt_eq_rpow, mul_comm]
    convert h2 using 3
    norm_num
  calc ∫ y, |f y|
      ≤ ∫ y, (B.indicator (fun y => |f y|) y + euclideanNorm y * |f y|) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
          (hfBi.add hm) (Eventually.of_forall hpt)
    _ = (∫ y in B, |f y|) + ∫ y, euclideanNorm y * |f y| := by
        rw [integral_add hfBi hm, integral_indicator hBm]
    _ ≤ _ := by gcongr

/-! ## Calculus facts for the Sobolev inequality -/

section Calculus

variable {d : ℕ}

/-- A differentiable `F` with continuous coordinate derivatives is `C¹`. -/
theorem contDiff_one_of_continuous_coordinateDerivative {F : Vec d → ℝ}
    (hF : Differentiable ℝ F) (hG : ∀ i, Continuous (coordinateDerivative i F)) :
    ContDiff ℝ 1 F := by
  refine contDiff_one_iff_fderiv.mpr ⟨hF, ?_⟩
  have e : fderiv ℝ F = fun p => ∑ i, coordinateDerivative i F p • ContinuousLinearMap.proj i := by
    funext p
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_apply_eq_dot_gradient, _root_.sum_apply]
    simp only [dot, gradient, _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
  rw [e]
  exact continuous_finsetSum _ fun i _ => (hG i).smul continuous_const

/-- The `L¹` contraction of the heat semigroup: `‖Φ(t) ∗ h‖_{L¹} ≤ ‖h‖_{L¹}`. -/
theorem lintegral_enorm_heatSmooth_le {t : ℝ} (ht : 0 < t) {h : Vec d → ℝ}
    (hh : AEMeasurable h volume) : ∫⁻ x, ‖heatSmooth t h x‖ₑ ≤ ∫⁻ y, ‖h y‖ₑ := by
  have hK : ∀ y : Vec d, ∫⁻ x, ENNReal.ofReal (euclideanHeatKernel t (x - y)) = 1 := fun y => by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_euclideanHeatKernel ht).comp_sub_right y)
      (Eventually.of_forall fun x => euclideanHeatKernel_nonneg ht.le _),
      integral_sub_right_eq_self (fun x => euclideanHeatKernel t x) y,
      integral_euclideanHeatKernel ht, ENNReal.ofReal_one]
  have hm : AEMeasurable (Function.uncurry fun (x y : Vec d) =>
      ENNReal.ofReal (euclideanHeatKernel t (x - y)) * ‖h y‖ₑ) (volume.prod volume) :=
    (((continuous_euclideanHeatKernel t).comp (continuous_fst.sub continuous_snd)).measurable
      |>.ennreal_ofReal.aemeasurable).mul hh.enorm.comp_snd
  calc ∫⁻ x, ‖heatSmooth t h x‖ₑ
      ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y)) * ‖h y‖ₑ := by
        refine lintegral_mono fun x => ?_
        rw [heatSmooth_eq_integral_sub]
        refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
        rw [enorm_mul, Real.enorm_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (euclideanHeatKernel t (x - y)) * ‖h y‖ₑ :=
        lintegral_lintegral_swap hm
    _ = ∫⁻ y, ‖h y‖ₑ := lintegral_congr fun y => by
        rw [lintegral_mul_const' _ _ enorm_ne_top, hK, one_mul]

private theorem measurableSet_pairBall (ρ : ℝ) :
    MeasurableSet {p : Vec d × Vec d | euclideanNorm (p.2 - p.1) < ρ} :=
  (isOpen_lt (continuous_euclideanNorm_vec.comp (continuous_snd.sub continuous_fst))
    continuous_const).measurableSet

private theorem lintegral_ball_eq_indicator (F : Vec d → ℝ≥0∞) (w : Vec d) (ρ : ℝ) :
    ∫⁻ z in ball w ρ, F z = ∫⁻ z, {p : Vec d × Vec d | euclideanNorm (p.2 - p.1) < ρ}.indicator
      (fun p => F p.2) (w, z) := by
  rw [← lintegral_indicator (QSH.measurableSet_ball w ρ)]
  rfl

/-- `w ↦ ∫_{B_ρ(w)} F` is measurable. -/
theorem measurable_lintegral_ball {F : Vec d → ℝ≥0∞} (hF : Measurable F) (ρ : ℝ) :
    Measurable (fun w => ∫⁻ z in ball w ρ, F z) := by
  simp_rw [lintegral_ball_eq_indicator]
  exact ((hF.comp measurable_snd).indicator (measurableSet_pairBall ρ)).lintegral_prod_right'

end Calculus

/-! ## The unit-ball Sobolev sum (`d = 2`) -/

/-- **One ball, one smoothing time**: for `χ` a cutoff of `B_2(w)` equal to one on `B_1(w)`,
`‖Φ(ε) ∗ u‖_{L²(B_1(w))} ≤ ‖χ (Φ(ε) ∗ u)‖_{L²} ≤ K ‖D(χ (Φ(ε) ∗ u))‖_{L¹}`
(Gagliardo–Nirenberg–Sobolev, `d = 2`), and `|D(χ v)| ≤ 1_{B_3(w)} (D |v| + Σᵢ |∂ᵢv|)`. -/
theorem eLpNorm_heatSmooth_ball_le {D : ℝ} (hD : 0 < D) (hcut : ∀ (z : Vec 2) (T : ℝ), 0 < T →
    ∃ χ : Vec 2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ ball z (T / 2), χ x = 1) ∧ (∀ x, x ∉ ball z T → χ x = 0) ∧
      ∀ x, euclideanSq (gradient χ x) ≤ (D / T) ^ 2)
    {u : Vec 2 → ℝ} {G : Vec 2 → Vec 2} (H : HeatCalculusData u G) {ε : ℝ} (hε : 0 < ε)
    (w : Vec 2) :
    eLpNorm (heatSmooth ε u) 2 (volume.restrict (ball w 1)) ≤
      eLpNormLESNormFDerivOneConst (volume : Measure (Vec 2)) (2 : ℝ≥0) *
        ∫⁻ z in ball w 3, (ENNReal.ofReal D * ‖heatSmooth ε u z‖ₑ +
          ∑ i, ‖heatSmooth ε (fun y => G y i) z‖ₑ) := by
  obtain ⟨χ, hχs, hχc, hχ01, hχ1, hχ0, hχg⟩ := hcut w 2 two_pos
  set v := heatSmooth ε u with hv
  have hvd : Differentiable ℝ v := H.differentiable_heatSmooth hε
  have hdv : ∀ i, coordinateDerivative i v = heatSmooth ε (fun y => G y i) := fun i =>
    funext (H.coordinateDerivative_heatSmooth hε i)
  have hv1 : ContDiff ℝ 1 v := contDiff_one_of_continuous_coordinateDerivative hvd fun i => by
    rw [hdv]; exact H.continuous_heatSmooth_grad hε i
  set φ : Vec 2 → ℝ := fun z => χ z * v z with hφ
  have hχd : Differentiable ℝ χ := hχs.differentiable (by simp)
  have hφ1 : ContDiff ℝ 1 φ := (hχs.of_le (by exact_mod_cast le_top)).mul hv1
  have hφc : HasCompactSupport φ := hχc.mul_right
  have hfin : Module.finrank ℝ (Vec 2) = 2 := Module.finrank_fin_fun ℝ
  have hGNS := eLpNorm_le_eLpNorm_fderiv_one (μ := volume) hφ1 hφc (p := 2)
    (by rw [hfin]; exact_mod_cast NNReal.HolderConjugate.two_two)
  -- the left side
  have hL : eLpNorm v 2 (volume.restrict (ball w 1)) ≤ eLpNorm φ ((2 : ℝ≥0) : ℝ≥0∞) volume := by
    have e : eLpNorm v 2 (volume.restrict (ball w 1)) =
        eLpNorm φ 2 (volume.restrict (ball w 1)) := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem (QSH.measurableSet_ball w 1)] with z hz
      rw [hφ]
      dsimp only
      rw [hχ1 z (by norm_num; exact hz), one_mul]
    rw [e]
    exact eLpNorm_restrict_le _ _ _ _
  refine hL.trans (hGNS.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [eLpNorm_one_eq_lintegral_enorm (hφ1.continuous_fderiv one_ne_zero).aestronglyMeasurable,
    ← lintegral_indicator (QSH.measurableSet_ball w 3)]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ ball w 3
  · rw [indicator_of_mem hz, ← ofReal_norm]
    have hprod : ∀ i, coordinateDerivative i φ z =
        coordinateDerivative i χ z * v z + χ z * coordinateDerivative i v z := fun i => by
      unfold coordinateDerivative
      rw [hφ, fderiv_fun_mul (hχd z) (hvd z)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
    have hdχ : ∀ i, |coordinateDerivative i χ z| ≤ D / 2 := fun i => by
      have h1 : coordinateDerivative i χ z ^ 2 ≤ euclideanSq (gradient χ z) := by
        unfold euclideanSq dot
        exact (Finset.single_le_sum (f := fun j => gradient χ z j * gradient χ z j)
          (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)).trans' (by
            simp only [gradient]; nlinarith)
      have h2 := Real.abs_le_sqrt (h1.trans (hχg z))
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hpt : ∑ i, |coordinateDerivative i φ z| ≤
        D * |v z| + ∑ i, |coordinateDerivative i v z| := by
      calc ∑ i, |coordinateDerivative i φ z|
          ≤ ∑ i : Fin 2, (D / 2 * |v z| + |coordinateDerivative i v z|) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [hprod]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hdχ i) (abs_nonneg _)
            · rw [abs_mul, abs_of_nonneg (hχ01 z).1]
              exact mul_le_of_le_one_left (abs_nonneg _) (hχ01 z).2
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
    refine (ENNReal.ofReal_le_ofReal ((norm_fderiv_le_sum_abs (fderiv ℝ φ z)).trans hpt)).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _),
      ENNReal.ofReal_mul hD.le, ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _]
    simp only [← Real.enorm_eq_ofReal_abs, hdv]
    exact le_rfl
  · rw [indicator_of_notMem hz]
    have hts : z ∉ tsupport φ := by
      intro hzs
      have hsub : tsupport φ ⊆ {y | euclideanNorm (y - w) ≤ 2} :=
        (tsupport_mul_subset_left).trans (closure_minimal (fun y hy => by
          by_contra h
          exact hy (hχ0 y fun hb => h (show euclideanNorm (y - w) ≤ 2 from le_of_lt hb)))
          (isClosed_le (continuous_euclideanNorm_vec.comp (continuous_id.sub continuous_const))
            continuous_const))
      exact hz (show euclideanNorm (z - w) < 3 from
        lt_of_le_of_lt (hsub hzs : euclideanNorm (z - w) ≤ 2) (by norm_num))
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hts, ← ofReal_norm, norm_zero,
      ENNReal.ofReal_zero]

/-- **The unit-ball Sobolev sum** (`d = 2`), filled gap (E-4.28-f, lc-chk2 aside): for `u ∈ L²`
with `u ∈ L¹` and weak gradient `∇u ∈ L¹`,
`∫ ‖u‖_{L²(B_1(w))} dw ≤ C (‖u‖_{L¹} + Σᵢ ‖∂ᵢu‖_{L¹})`. Fatou's lemma in `w` as `ε → 0`
(`Φ(ε) ∗ u → u` in `L²` of every ball, `tendsto_eLpNorm_heatSmooth_sub`). -/
theorem exists_lintegral_eLpNorm_ball_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (u : Vec 2 → ℝ) (G : Vec 2 → Vec 2), HasWeakGradient univ u G → MemLp u 2 volume →
      Integrable u → (∀ i, Integrable (fun z => G z i)) →
      ∫⁻ w, eLpNorm u 2 (volume.restrict (ball w 1)) ≤
        C * ((∫⁻ z, ‖u z‖ₑ) + ∑ i, ∫⁻ z, ‖G z i‖ₑ) := by
  obtain ⟨D, hD, hcut⟩ := exists_ball_cutoff 2
  set K := eLpNormLESNormFDerivOneConst (volume : Measure (Vec 2)) (2 : ℝ≥0)
  refine ⟨K * volume (ball (0 : Vec 2) 3) * (ENNReal.ofReal D + 1),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (volume_ball_ne_top' 0 3))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩),
    fun u G hw hu hu1 hG => ?_⟩
  have H := heatCalculusData_of_memLp hw hu hG
  set R := (∫⁻ z, ‖u z‖ₑ) + ∑ i, ∫⁻ z, ‖G z i‖ₑ with hR
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hεdef
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set F : ℕ → Vec 2 → ℝ≥0∞ := fun n w =>
    eLpNorm (heatSmooth (ε n) u) 2 (volume.restrict (ball w 1)) with hF
  -- each smoothing time
  have hstep : ∀ n, ∫⁻ w, F n w ≤ K * volume (ball (0 : Vec 2) 3) * (ENNReal.ofReal D + 1) * R := by
    intro n
    have hvc : Continuous (heatSmooth (ε n) u) := (H.differentiable_heatSmooth (hε0 n)).continuous
    have hgc : ∀ i, Continuous (heatSmooth (ε n) (fun y => G y i)) := fun i =>
      H.continuous_heatSmooth_grad (hε0 n) i
    have hmeas : Measurable fun z => ENNReal.ofReal D * ‖heatSmooth (ε n) u z‖ₑ +
        ∑ i, ‖heatSmooth (ε n) (fun y => G y i) z‖ₑ :=
      (hvc.measurable.enorm.const_mul _).add
        (Finset.measurable_sum _ fun i _ => (hgc i).measurable.enorm)
    calc ∫⁻ w, F n w
        ≤ ∫⁻ w, K * ∫⁻ z in ball w 3, (ENNReal.ofReal D * ‖heatSmooth (ε n) u z‖ₑ +
            ∑ i, ‖heatSmooth (ε n) (fun y => G y i) z‖ₑ) :=
          lintegral_mono fun w => eLpNorm_heatSmooth_ball_le hD hcut H (hε0 n) w
      _ = K * (volume (ball (0 : Vec 2) 3) * ∫⁻ z, (ENNReal.ofReal D *
            ‖heatSmooth (ε n) u z‖ₑ + ∑ i, ‖heatSmooth (ε n) (fun y => G y i) z‖ₑ)) := by
          rw [lintegral_const_mul _ (measurable_lintegral_ball hmeas 3),
            lintegral_lintegral_ball _ hmeas (by norm_num : (0 : ℝ) < 3)]
      _ ≤ K * (volume (ball (0 : Vec 2) 3) * ((ENNReal.ofReal D + 1) * R)) := by
          gcongr
          rw [lintegral_add_left (hvc.measurable.enorm.const_mul _),
            lintegral_const_mul _ hvc.measurable.enorm,
            lintegral_finsetSum _ fun i _ => (hgc i).measurable.enorm, hR, add_mul, one_mul,
            mul_add]
          have h1 : ENNReal.ofReal D * ∫⁻ z, ‖heatSmooth (ε n) u z‖ₑ ≤
              ENNReal.ofReal D * ∫⁻ z, ‖u z‖ₑ := by
            exact mul_le_mul_of_nonneg_left (lintegral_enorm_heatSmooth_le (hε0 n)
              hu1.1.aemeasurable) (by positivity)
          have h2 : ∑ i, ∫⁻ z, ‖heatSmooth (ε n) (fun y => G y i) z‖ₑ ≤
              ∑ i, ∫⁻ z, ‖G z i‖ₑ := Finset.sum_le_sum fun i _ =>
            lintegral_enorm_heatSmooth_le (hε0 n) (hG i).1.aemeasurable
          exact (add_le_add h1 h2).trans (add_le_add le_self_add le_add_self)
      _ = _ := by ring
  -- the limit `ε → 0` in each ball
  have hlim : ∀ w, eLpNorm u 2 (volume.restrict (ball w 1)) ≤ liminf (fun n => F n w) atTop := by
    intro w
    set ρ := euclideanNorm w + 1 with hρ
    have hsub : ball w 1 ⊆ ball (0 : Vec 2) ρ := fun z hz => by
      show euclideanNorm (z - 0) < ρ
      rw [sub_zero]
      have hz' : euclideanNorm (z - w) < 1 := hz
      have := euclideanNorm_add_le_add (z - w) w
      rw [sub_add_cancel] at this
      linarith
    have hρ0 : 0 < ρ := by have := euclideanNorm_nonneg w; linarith
    have hT := H.tendsto_eLpNorm_heatSmooth_sub hρ0 hε0 hεt
    set E : ℕ → ℝ≥0∞ := fun n => eLpNorm (fun x => heatSmooth (ε n) u x - u x) 2
      (volume.restrict (ball (0 : Vec 2) ρ)) with hE
    have hle : ∀ n, eLpNorm u 2 (volume.restrict (ball w 1)) ≤
        ((fun n => F n w) + E) n := by
      intro n
      have e : u = fun x => heatSmooth (ε n) u x - (heatSmooth (ε n) u x - u x) := by
        funext x; ring
      calc eLpNorm u 2 (volume.restrict (ball w 1))
          ≤ F n w + eLpNorm (fun x => heatSmooth (ε n) u x - u x) 2
              (volume.restrict (ball w 1)) := by
            conv_lhs => rw [e]
            exact eLpNorm_sub_le (f := heatSmooth (ε n) u)
              (g := fun x => heatSmooth (ε n) u x - u x) (by norm_num)
        _ ≤ F n w + E n := by
            gcongr
            exact eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
    calc eLpNorm u 2 (volume.restrict (ball w 1))
        ≤ liminf ((fun n => F n w) + E) atTop := le_liminf_of_le (by isBoundedDefault)
          (Eventually.of_forall hle)
      _ = liminf (fun n => F n w) atTop := ENNReal.liminf_add_of_right_tendsto_zero hT _
  -- Fatou in `w`
  have hFm : ∀ n, AEMeasurable (F n) volume := fun n => by
    have hvc : Continuous (heatSmooth (ε n) u) :=
      (H.differentiable_heatSmooth (hε0 n)).continuous
    have e : F n = fun w =>
        (∫⁻ z in ball w 1, ‖heatSmooth (ε n) u z‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      funext w
      rw [hF]
      dsimp only
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hvc.aestronglyMeasurable.restrict]
      simp
    rw [e]
    exact ((measurable_lintegral_ball (hvc.measurable.enorm.pow_const _) 1).pow_const _)
      |>.aemeasurable
  calc ∫⁻ w, eLpNorm u 2 (volume.restrict (ball w 1))
      ≤ ∫⁻ w, liminf (fun n => F n w) atTop := lintegral_mono hlim
    _ ≤ liminf (fun n => ∫⁻ w, F n w) atTop := lintegral_liminf_le' hFm
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hstep)

end Remark428

end QSH
