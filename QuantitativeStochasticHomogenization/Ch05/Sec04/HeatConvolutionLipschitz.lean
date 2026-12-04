import QuantitativeStochasticHomogenization.AppD.HeatSemigroupDerivatives
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatGradientWindow

/-!
# Spatial Lipschitz bound for heat convolution

An essentially bounded integrable function has a heat convolution whose spatial Lipschitz
constant is bounded by a dimensional constant times its bound divided by the square root of time.
-/

open MeasureTheory Filter
open scoped ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The heat convolution of an integrable function is differentiable in space. -/
theorem differentiable_heat_convolution {t : ℝ} (ht : 0 < t) {f : Vec d → ℝ}
    (hf : Integrable f) :
    Differentiable ℝ (fun x => ∫ y, euclideanHeatKernel t (x - y) * f y) := by
  let K := euclideanHeatKernel (d := d) t
  have hK : ContDiff ℝ ∞ K := contDiff_euclideanHeatKernel t
  obtain ⟨C0, -, hC0⟩ := abs_foldr_euclideanHeatKernel_le (d := d) ht []
  have hK0 : ∀ v, |K v| ≤ C0 := hC0
  have hK1 : ∀ j, ∃ C, ∀ v, |coordinateDerivative j K v| ≤ C := fun j => by
    obtain ⟨C, -, hC⟩ := abs_foldr_euclideanHeatKernel_le (d := d) ht [j]
    exact ⟨C, hC⟩
  choose C1 hC1 using hK1
  have hcontd : Continuous (fderiv ℝ K) := hK.continuous_fderiv (by simp)
  intro x
  have hF : ∀ x y, HasFDerivAt (fun x => K (x - y) * f y)
      (f y • fderiv ℝ K (x - y)) x := fun x y => by
    have h1 : HasFDerivAt (fun x => K (x - y)) (fderiv ℝ K (x - y)) x :=
      (hasFDerivAt_comp_sub y).mpr (((hK.differentiable (by simp)) (x - y)).hasFDerivAt)
    simpa [mul_comm] using h1.mul_const (f y)
  have hbound : ∀ x y, ‖f y • fderiv ℝ K (x - y)‖ ≤ (∑ j, C1 j) * |f y| := fun x y => by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_clm_le_sum_coordinate _).trans
      (Finset.sum_le_sum fun j _ => hC1 j (x - y))) (abs_nonneg _)
  have hFint : Integrable (fun y => K (x - y) * f y) := by
    refine (hf.abs.const_mul C0).mono' ((hK.continuous.comp (continuous_const.sub
      continuous_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK0 _) (abs_nonneg _)
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (x₀ := x)
    (F := fun x y => K (x - y) * f y) (F' := fun x y => f y • fderiv ℝ K (x - y))
    (bound := fun y => (∑ j, C1 j) * |f y|) Filter.univ_mem
    (Eventually.of_forall fun x =>
      ((hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hf.aestronglyMeasurable)) hFint
    (hf.aestronglyMeasurable.smul
      (hcontd.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y x _ => hbound x y) (hf.abs.const_mul _)
    (Eventually.of_forall fun y x _ => hF x y)).differentiableAt

/-- Each coordinate derivative is bounded uniformly by the Gaussian gradient estimate. -/
theorem abs_coordinateDerivative_heat_convolution_le {t M : ℝ} (ht : 0 < t)
    {f : Vec d → ℝ} (hf : Integrable f) (hfM : ∀ᵐ y, |f y| ≤ M)
    (j : Fin d) (x : Vec d) :
    |coordinateDerivative j (fun x => ∫ y, euclideanHeatKernel t (x - y) * f y) x| ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t) * M := by
  let A : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hmass : Integrable (fun y : Vec d => (A * M) * euclideanHeatKernel (2 * t) (x - y)) :=
    ((integrable_euclideanHeatKernel (d := d) (t := 2 * t) (by positivity)).comp_sub_left x).const_mul _
  have hle : ∀ᵐ y, |coordinateDerivative j (euclideanHeatKernel t) (x - y) * f y| ≤
      (A * M) * euclideanHeatKernel (2 * t) (x - y) := by
    filter_upwards [hfM] with y hy
    rw [abs_mul]
    have hK := euclideanHeatKernel_nonneg (d := d) (t := 2 * t) (by positivity) (x - y)
    calc
      _ ≤ (A * euclideanHeatKernel (2 * t) (x - y)) * M :=
        mul_le_mul (abs_heatGrad_le ht j (x - y)) hy (abs_nonneg _) (mul_nonneg hA hK)
      _ = _ := by ring
  have hint : Integrable (fun y => coordinateDerivative j (euclideanHeatKernel t) (x - y) * f y) := by
    refine hmass.mono' (((contDiff_euclideanHeatKernel (d := d) t).continuous_fderiv (by simp))
      |>.clm_apply continuous_const |>.comp (continuous_const.sub continuous_id) |>.aestronglyMeasurable
      |>.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hle] with y hy
    simpa only [Real.norm_eq_abs] using hy
  have hid := congrFun (foldr_integral_comp_sub_heatKernel ht hf [j]) x
  change coordinateDerivative j (fun x => ∫ y, euclideanHeatKernel t (x - y) * f y) x =
    ∫ y, coordinateDerivative j (euclideanHeatKernel t) (x - y) * f y at hid
  rw [hid]
  calc
    |∫ y, coordinateDerivative j (euclideanHeatKernel t) (x - y) * f y| ≤
        ∫ y, |coordinateDerivative j (euclideanHeatKernel t) (x - y) * f y| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ y, (A * M) * euclideanHeatKernel (2 * t) (x - y) :=
      integral_mono_ae hint.abs hmass hle
    _ = A * M := by
      rw [integral_const_mul, integral_sub_left_eq_self (euclideanHeatKernel (d := d) (2 * t))
        (μ := volume) x, integral_euclideanHeatKernel (by positivity), mul_one]

/-- Global spatial Lipschitz estimate for scalar heat convolution in the native norm on `Vec`. -/
theorem norm_sub_heat_convolution_le {t M : ℝ} (ht : 0 < t)
    {f : Vec d → ℝ} (hf : Integrable f) (hfM : ∀ᵐ y, |f y| ≤ M) (x y : Vec d) :
    ‖(∫ z, euclideanHeatKernel t (x - z) * f z) -
      (∫ z, euclideanHeatKernel t (y - z) * f z)‖ ≤
        ((d : ℝ) * ((2 : ℝ) ^ ((d : ℝ) / 2) * 2) * M / Real.sqrt t) * ‖x - y‖ := by
  let F : Vec d → ℝ := fun x => ∫ z, euclideanHeatKernel t (x - z) * f z
  let B : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t) * M
  have hb : ∀ z, ‖fderiv ℝ F z‖ ≤ (d : ℝ) * B := fun z => by
    calc
      _ ≤ ∑ j, |fderiv ℝ F z (unitVector j)| := norm_clm_le_sum_coordinate _
      _ ≤ ∑ _j : Fin d, B := Finset.sum_le_sum fun j _ =>
        abs_coordinateDerivative_heat_convolution_le ht hf hfM j z
      _ = (d : ℝ) * B := by simp
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (s := Set.univ) (fun z _ => differentiable_heat_convolution ht hf z)
    (fun z _ => hb z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
  have heq : (d : ℝ) * B = (d : ℝ) * ((2 : ℝ) ^ ((d : ℝ) / 2) * 2) * M / Real.sqrt t := by
    dsimp [B]; ring
  rw [heq] at h
  exact h

end QSH
