import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma98Kernel
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma95Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Theorem91Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularity
import QuantitativeStochasticHomogenization.AppE.GreenTranslation
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch03.Sec04.HomogenizationDataExistence
import QuantitativeStochasticHomogenization.Ch04.Sec03.ExpectedPeriodicAverages
import QuantitativeStochasticHomogenization.Ch04.Sec03.CellMeanTools
import QuantitativeStochasticHomogenization.Ch06.Sec01.LatticeCellNorms

/-!
# Lemma 9.7 from Lemmas 9.2, 9.3 and the regularity of the solution (9.2): library pieces

Armstrong–Kuusi–Mourrat, Section 9.1, proof of Lemma 9.7 (AKM.txt 22172-22366).

* **Stationarity of `u`** (AKM.txt 22207, 22214: "the function y ↦ u(t, y) is ℤ^d-stationary"),
  `semigroupSolution_translate`: for `z ∈ ℤ^d` and `P`-almost every `a`,
  `u(T_z a, t, x) = u(a, t, x + z)`. It comes from the translation covariance of the Green
  function (`parabolicGreenFunction_translate`), the stationarity of `g`, uniqueness of weak
  gradients and the translation invariance of the Lebesgue measure in (9.2).
* **`y ↦ E[u(t, y)]` is `ℤ^d`-periodic** (AKM.txt 22207),
  `integral_semigroupSolution_add_latticeShift`,
  from the stationarity of `u` and of the law.
-/

open MeasureTheory Set Filter
open scoped Topology Interval Matrix

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Stationarity

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- **The `y`-gradient of the Green function of a translated field**: for `t > 0`,
`∇_y P(T_w a)(t, x, y) = ∇_y P(a)(t, w + x, y + w)` for almost every `y`. -/
theorem ae_gradY_translate (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ)
    (w : Vec d) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ∀ᵐ y ∂(volume : Measure (Vec d)),
      DyG (translate w a) t x y = DyG a t (w + x) (y + w) := by
  have hG : G (translate w a) t x = fun y => G a t (w + x) (y + w) := by
    funext y
    rw [parabolicGreenFunction_translate a w (hD.green a) (hD.green (translate w a)) ht x y,
      add_comm w y]
  have h1 := hD.sliceGradY (translate w a) t ht x
  rw [hG] at h1
  have h2 := hasWeakGradient_comp_add (hD.sliceGradY a t ht (w + x)) w
  filter_upwards [HasWeakGradient.ae_eq isOpen_univ h1 h2] with y hy
  exact hy (mem_univ y)

/-- **`u` is `ℤ^d`-stationary** (AKM.txt 22207, 22214): for `z ∈ ℤ^d` and `P`-almost every `a`,
`u(T_z a, t, x) = u(a, t, x + z)` for every `t > 0` and `x`. -/
theorem semigroupSolution_translate (hD : IsSemigroupDecayData P g G DxG DyG)
    (z : LatticeIndex d) :
    ∀ᵐ a ∂P, ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      semigroupSolution g DyG (translate (latticeShift z) a) t x =
        semigroupSolution g DyG a t (x + latticeShift z) := by
  filter_upwards [hD.stationary.2 z] with a ha t ht x
  set w := latticeShift z
  unfold semigroupSolution
  congr 1
  calc ∫ y, dot (g (translate w a) y) (DyG (translate w a) t x y)
      = ∫ y, dot (g a (y + w)) (DyG a t (w + x) (y + w)) := by
        refine integral_congr_ae ?_
        filter_upwards [ha, ae_gradY_translate hD a w ht x] with y hy1 hy2
        rw [hy1, hy2]
    _ = ∫ y, dot (g a y) (DyG a t (w + x) y) :=
        integral_add_right_eq_self (fun y => dot (g a y) (DyG a t (w + x) y)) w
    _ = ∫ y, dot (g a y) (DyG a t (x + w) y) := by rw [add_comm w x]

/-- **`y ↦ E[u(t, y)]` is `ℤ^d`-periodic** (AKM.txt 22207). -/
theorem integral_semigroupSolution_add_latticeShift (hD : IsSemigroupDecayData P g G DxG DyG)
    (z : LatticeIndex d) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    ∫ a, semigroupSolution g DyG a t (y + latticeShift z) ∂P =
      ∫ a, semigroupSolution g DyG a t y ∂P := by
  have hmap : Measure.map (translate (latticeShift z)) P = P := hD.law.2.1 z
  calc ∫ a, semigroupSolution g DyG a t (y + latticeShift z) ∂P
      = ∫ a, semigroupSolution g DyG (translate (latticeShift z) a) t y ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [semigroupSolution_translate hD z] with a ha
        exact (ha t ht y).symm
    _ = ∫ a, semigroupSolution g DyG a t y ∂(Measure.map (translate (latticeShift z)) P) :=
        (integral_map (measurable_translateCoefficient _).aemeasurable
          (measurable_semigroupSolution_coefficient hD t y).aestronglyMeasurable).symm
    _ = ∫ a, semigroupSolution g DyG a t y ∂P := by rw [hmap]

end Stationarity

section IdentityKernel

/-- `P̄` for the identity matrix is the heat kernel. -/
theorem homogenizedHeatKernel_one (t : ℝ) (x : Vec d) :
    homogenizedHeatKernel (1 : Mat d) t x = euclideanHeatKernel t x := by
  unfold homogenizedHeatKernel euclideanHeatKernel
  rw [Matrix.det_one, Real.one_rpow, mul_one, inv_one, Matrix.one_mulVec]
  rfl

theorem homogenizedMatrixBounds_one (hΛ : 1 ≤ Λ) : HomogenizedMatrixBounds (1 : Mat d) Λ :=
  fun ξ => by
    rw [Matrix.one_mulVec]
    have h0 : 0 ≤ euclideanSq ξ := by
      unfold euclideanSq dot
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact ⟨le_refl _, by
      have : euclideanSq ξ = dot ξ ξ := rfl
      rw [← this]
      nlinarith⟩

/-- `P̄₁(s, 0 - y)` is the Gaussian mask `Φ_{0, √s}(y)`. -/
theorem homogenizedHeatKernel_one_zero_sub {s : ℝ} (hs : 0 ≤ s) (y : Vec d) :
    homogenizedHeatKernel (1 : Mat d) s (0 - y) = heatKernel 0 (Real.sqrt s) y := by
  have hneg : euclideanSq (-y) = euclideanSq y := by
    unfold euclideanSq dot
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
  rw [homogenizedHeatKernel_one, zero_sub]
  unfold heatKernel euclideanHeatKernel
  rw [Real.sq_sqrt hs, sub_zero, hneg]

end IdentityKernel

section FluxDecay

/-- **The Gaussian-weighted `L¹` bound with its growth in the width**: from local `L²` bounds on
balls of radius `1/6`, `∫ |D(y)| exp(-β|x - y|²/(4T)) dy ≤ K T^{d/2}` for `T ≥ 1`, with `K`
depending only on `Mb, β, d`. -/
theorem exists_integral_norm_mul_gaussian_le_rpow {Mb β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Vec d → Vec d, Measurable D →
      (∀ y, ∫⁻ y' in ball y (1 / 6), ENNReal.ofReal (euclideanSq (D y')) ≤ ENNReal.ofReal Mb) →
      ∀ (x : Vec d) (T : ℝ), 1 ≤ T →
        Integrable (fun y => euclideanNorm (D y) * Real.exp (-β * euclideanSq (x - y) / (4 * T))) ∧
          ∫ y, euclideanNorm (D y) * Real.exp (-β * euclideanSq (x - y) / (4 * T)) ≤
            K * T ^ ((d : ℝ) / 2) := by
  set c : ENNReal := volume (ball (0 : Vec d) (1 / 6)) ^ (1 / 2 : ℝ) *
    ENNReal.ofReal Mb ^ (1 / 2 : ℝ) / volume (ball (0 : Vec d) (1 / 6)) with hc
  refine ⟨c.toReal * (Real.exp (β * (1 / 6) ^ 2 / 4) * (8 * Real.pi / β) ^ ((d : ℝ) / 2)),
    by positivity, fun D hD hloc x T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨hint, hle⟩ :=
    integrable_norm_mul_gaussian hD (by norm_num : (0 : ℝ) < 1 / 6) hloc x hβ hT0
  refine ⟨hint, hle.trans (le_of_eq_of_le
    (b := c.toReal * (Real.exp (β * (1 / 6) ^ 2 / (4 * T)) *
      (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2))) ?_ ?_)⟩
  · have hX : 0 ≤ Real.exp (β * (1 / 6) ^ 2 / (4 * T)) *
        (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2) := by positivity
    rw [show volume (ball (0 : Vec d) (1 / 6)) ^ (1 / 2 : ℝ) * (ENNReal.ofReal Mb ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (Real.exp (β * (1 / 6) ^ 2 / (4 * T)) *
          (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2))) / volume (ball (0 : Vec d) (1 / 6)) =
        c * ENNReal.ofReal (Real.exp (β * (1 / 6) ^ 2 / (4 * T)) *
          (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2)) by
      rw [hc]
      simp only [div_eq_mul_inv]
      ring, ENNReal.toReal_mul, ENNReal.toReal_ofReal hX]
  · rw [show c.toReal * (Real.exp (β * (1 / 6) ^ 2 / 4) * (8 * Real.pi / β) ^ ((d : ℝ) / 2)) *
        T ^ ((d : ℝ) / 2) = c.toReal * (Real.exp (β * (1 / 6) ^ 2 / 4) *
          ((8 * Real.pi / β) ^ ((d : ℝ) / 2) * T ^ ((d : ℝ) / 2))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have h1 : Real.exp (β * (1 / 6) ^ 2 / (4 * T)) ≤ Real.exp (β * (1 / 6) ^ 2 / 4) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
    have h2 : (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2) =
        (8 * Real.pi / β) ^ ((d : ℝ) / 2) * T ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) hT0.le]
      congr 1
      field_simp
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

private theorem euclideanNorm_neg_q (v : Vec d) : euclideanNorm (-v) = euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

/-- **The flux term of Lemma 9.8's identity for the identity matrix decays like `σ^{-1/2}`**:
with `σ = s + T - τ ≥ 1`, `|∫ (I - a)∇u(τ) · ∇_y Φ(σ, x - y) dy| ≤ K σ^{-1/2}`, with `K` depending
only on `d, Λ, Mb`. -/
theorem exists_abs_integral_fluxF_one_le (hΛ : 1 ≤ Λ) (Mb : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : CoefficientField d Λ) (DU : Vec d × ℝ → Vec d), Measurable DU →
      ∀ τ : ℝ, (∀ y, ∫⁻ y' in ball y (1 / 6), ENNReal.ofReal (euclideanSq (DU (y', τ))) ≤
        ENNReal.ofReal Mb) →
      ∀ (s T : ℝ) (x : Vec d), 1 ≤ s + T - τ →
        |∫ y, fluxF a DU (1 : Mat d) s T x τ y| ≤ K / Real.sqrt (s + T - τ) := by
  have hΛ0 : 0 < Λ := by linarith
  have hsymm : (1 : Mat d).transpose = 1 := Matrix.transpose_one
  have hA := homogenizedMatrixBounds_one (d := d) hΛ
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ :=
    ⟨by positivity, by rw [inv_lt_inv₀ (by positivity) hΛ0]; linarith⟩
  obtain ⟨C, hC, hgr⟩ := exists_gradient_homogenizedHeatKernel_le hsymm hA hα
  obtain ⟨K₁, hK₁, hK₁b⟩ := exists_integral_norm_mul_gaussian_le_rpow (d := d) (Mb := Mb) hα.1
  refine ⟨2 * Λ * C * K₁, by positivity, fun a DU hDUm τ hloc s T x hσ => ?_⟩
  set σ := s + T - τ with hσdef
  have hσ0 : 0 < σ := by linarith
  have hsq : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ0
  have hDm : Measurable fun y => DU (y, τ) := hDUm.comp (measurable_id.prodMk measurable_const)
  obtain ⟨hint, hle⟩ := hK₁b (fun y => DU (y, τ)) hDm hloc x σ hσ
  set W : Vec d → ℝ := fun y => Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - y) / (4 * σ))
  have hpt : ∀ y, |fluxF a DU (1 : Mat d) s T x τ y| ≤
      (2 * Λ * (C * σ ^ (-(d : ℝ) / 2) / Real.sqrt σ)) *
        (euclideanNorm (DU (y, τ)) * W y) := fun y => by
    unfold fluxF
    have hg : euclideanNorm (gradient (fun y' => homogenizedHeatKernel 1 σ (x - y')) y) ≤
        C * σ ^ (-(d : ℝ) / 2) / Real.sqrt σ * W y := by
      rw [gradient_kernelSlice, euclideanNorm_neg_q, div_mul_eq_mul_div, le_div_iff₀ hsq,
        mul_comm]
      exact hgr σ hσ0 (x - y)
    calc |dot ((1 - a y).mulVec (DU (y, τ)))
          (gradient (fun y' => homogenizedHeatKernel 1 σ (x - y')) y)|
        ≤ euclideanNorm ((1 - a y).mulVec (DU (y, τ))) *
            euclideanNorm (gradient (fun y' => homogenizedHeatKernel 1 σ (x - y')) y) :=
          abs_dot_le_euclideanNorm_mul _ _
      _ ≤ (2 * Λ * euclideanNorm (DU (y, τ))) *
            (C * σ ^ (-(d : ℝ) / 2) / Real.sqrt σ * W y) :=
          mul_le_mul (euclideanNorm_sub_coeff_mulVec_le hsymm hA hΛ0.le a y _) hg
            (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      _ = (2 * Λ * (C * σ ^ (-(d : ℝ) / 2) / Real.sqrt σ)) *
            (euclideanNorm (DU (y, τ)) * W y) := by ring
  have hfi := hint.const_mul (2 * Λ * (C * σ ^ (-(d : ℝ) / 2) / Real.sqrt σ))
  have hσd : σ ^ (-(d : ℝ) / 2) * σ ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hσ0, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  calc |∫ y, fluxF a DU (1 : Mat d) s T x τ y|
      ≤ ∫ y, |fluxF a DU (1 : Mat d) s T x τ y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, (2 * Λ * (C * σ ^ (-(d : ℝ) / 2) / Real.sqrt σ)) *
          (euclideanNorm (DU (y, τ)) * W y) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _) hfi
          (Eventually.of_forall hpt)
    _ = (2 * Λ * (C * σ ^ (-(d : ℝ) / 2) / Real.sqrt σ)) *
          ∫ y, euclideanNorm (DU (y, τ)) * W y := integral_const_mul _ _
    _ ≤ (2 * Λ * (C * σ ^ (-(d : ℝ) / 2) / Real.sqrt σ)) * (K₁ * σ ^ ((d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 2 * Λ * C * K₁ / Real.sqrt σ * (σ ^ (-(d : ℝ) / 2) * σ ^ ((d : ℝ) / 2)) := by ring
    _ = 2 * Λ * C * K₁ / Real.sqrt σ := by rw [hσd, mul_one]

end FluxDecay

section CellMean

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- `(a, y) ↦ u(a, t, y)` is measurable. -/
theorem measurable_semigroupSolution_prod (hD : IsSemigroupDecayData P g G DxG DyG) (t : ℝ) :
    Measurable (fun p : CoefficientField d Λ × Vec d => semigroupSolution g DyG p.1 t p.2) := by
  have hg : Measurable (fun q : (CoefficientField d Λ × Vec d) × Vec d => g q.1.1 q.2) :=
    hD.stationary.1.comp (measurable_fst.fst.prodMk measurable_snd)
  have hDy : Measurable (fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      DyG q.1.1 t q.1.2 q.2) :=
    hD.measurable_gradY.comp (measurable_fst.fst.prodMk
      (measurable_const.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hdot : Measurable (fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      dot (g q.1.1 q.2) (DyG q.1.1 t q.1.2 q.2)) := by
    simp only [dot]
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hg).mul ((measurable_pi_apply i).comp hDy)
  exact (hdot.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

/-- **The expectation commutes with the Gaussian average** for a bounded solution. -/
theorem integral_heatKernel_mul_expectation (hD : IsSemigroupDecayData P g G DxG DyG) {t B : ℝ}
    (hB : ∀ a y, |semigroupSolution g DyG a t y| ≤ B) {r : ℝ} (hr : 0 < r) :
    Integrable (fun a => ∫ y, heatKernel 0 r y * semigroupSolution g DyG a t y) P ∧
      ∫ a, (∫ y, heatKernel 0 r y * semigroupSolution g DyG a t y) ∂P =
        ∫ y, heatKernel 0 r y * ∫ a, semigroupSolution g DyG a t y ∂P := by
  have : IsProbabilityMeasure P := hD.law.1
  have hH := (measurable_semigroupSolution_prod hD t).stronglyMeasurable
  have henv : ∀ᵐ a ∂P, Integrable (fun x => heatKernel 0 r x *
      ‖semigroupSolution g DyG a t x‖) ∧
      ∫ x, heatKernel 0 r x * ‖semigroupSolution g DyG a t x‖ ≤ (fun _ => B) a := by
    refine Eventually.of_forall fun a => ?_
    have hi : Integrable (fun x => heatKernel 0 r x * ‖semigroupSolution g DyG a t x‖) :=
      ((integrable_heatKernel 0 hr).mul_const B).mono'
        (((measurable_heatKernel_fixed 0 r).mul ((measurable_semigroupSolution_prod hD t).comp
          (measurable_const.prodMk measurable_id)).norm).aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (mul_nonneg (heatKernel_nonneg _ _ _) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hB a x) (heatKernel_nonneg _ _ _))
    refine ⟨hi, ?_⟩
    calc ∫ x, heatKernel 0 r x * ‖semigroupSolution g DyG a t x‖
        ≤ ∫ x, heatKernel 0 r x * B :=
          integral_mono hi ((integrable_heatKernel 0 hr).mul_const B) fun x =>
            mul_le_mul_of_nonneg_left (hB a x) (heatKernel_nonneg _ _ _)
      _ = B := by rw [integral_mul_const, integral_heatKernel 0 hr, one_mul]
  have hint := integrable_prod_heatKernel_smul hH (integrable_const B) henv
  refine ⟨?_, ?_⟩
  · exact hint.integral_prod_left
  · exact integral_heatKernel_smul_expectation hint

/-- **The Gaussian average of `E[u(t, ·)]` is within the periodization error of its cell mean.** -/
theorem abs_integral_heatKernel_mul_expectation_sub_le (hD : IsSemigroupDecayData P g G DxG DyG)
    {t B : ℝ} (ht : 0 < t) (hB : ∀ a y, |semigroupSolution g DyG a t y| ≤ B) {r : ℝ}
    (hr : 0 < r) :
    |(∫ y, heatKernel 0 r y * ∫ a, semigroupSolution g DyG a t y ∂P) -
        ∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t y ∂P| ≤
      ((1 + thetaError (r ^ 2)) ^ d - 1) * B := by
  have : IsProbabilityMeasure P := hD.law.1
  have hm : AEStronglyMeasurable (fun y => ∫ a, semigroupSolution g DyG a t y ∂P) volume :=
    ((measurable_semigroupSolution_prod hD t).stronglyMeasurable.integral_prod_left'
      (μ := P)).aestronglyMeasurable
  have hFB : ∀ y, ‖∫ a, semigroupSolution g DyG a t y ∂P‖ ≤ B := fun y => by
    have h := norm_integral_le_of_norm_le_const (μ := P) (C := B)
      (f := fun a => semigroupSolution g DyG a t y)
      (Eventually.of_forall fun a => (Real.norm_eq_abs _).le.trans (hB a y))
    simpa using h
  have hcellfin : volume (latticeCell 1 (0 : LatticeIndex d)) < ⊤ := by
    rw [volume_latticeCell_one]
    exact ENNReal.one_lt_top
  have hcell : IntegrableOn (fun y => ∫ a, semigroupSolution g DyG a t y ∂P)
      (latticeCell 1 (0 : LatticeIndex d)) :=
    Measure.integrableOn_of_bounded hcellfin.ne hm (Eventually.of_forall hFB)
  have hper : ∀ n : LatticeIndex d, ∀ᵐ x,
      (∫ a, semigroupSolution g DyG a t (x + latticeShift n) ∂P) =
        ∫ a, semigroupSolution g DyG a t x ∂P := fun n =>
    Eventually.of_forall fun x => integral_semigroupSolution_add_latticeShift hD n ht x
  have h := norm_integral_heatKernel_smul_sub_cell_le hm hcell hper 0 hr
  simp only [smul_eq_mul, Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (periodizationError_nonneg hr))
  calc ∫ x in latticeCell 1 (0 : LatticeIndex d), |∫ a, semigroupSolution g DyG a t x ∂P|
      ≤ ∫ x in latticeCell 1 (0 : LatticeIndex d), B :=
        setIntegral_mono_on hcell.abs (integrableOn_const hcellfin.ne)
          (measurableSet_latticeCell 1 0) fun x _ => (Real.norm_eq_abs _ ▸ hFB x)
    _ = B := by
        rw [setIntegral_const, Measure.real, volume_latticeCell_one, ENNReal.toReal_one,
          one_smul]

end CellMean

section CellMeanConstant

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- If `|x| ≤ D / √s` for every `s ≥ 1`, then `x = 0`. -/
theorem eq_zero_of_abs_le_div_sqrt {x D : ℝ} (h : ∀ s : ℝ, 1 ≤ s → |x| ≤ D / Real.sqrt s) :
    x = 0 := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => D / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp h1).const_mul D
    simpa [div_eq_mul_inv] using this
  have h3 : |x| ≤ 0 := ge_of_tendsto' h2 fun n : ℕ => h _ (by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith)
  exact abs_nonpos_iff.1 h3

/-- **The cell mean of `E[u(t, ·)]` does not depend on `t ≥ 1`** (AKM.txt 22213-22228): the
expectation of Lemma 9.8's identity for the identity matrix (the equation of `u` tested with the
Gaussian `Φ(s + t₂ - t, -·)`), the Gaussian averages of the periodic `E[u(t, ·)]` against their cell
means (periodization error `≤ C s^{-1/2}`) and the decay `C s^{-1/2}` of the flux term. -/
theorem setIntegral_cell_expectation_eq (hd : 0 < d) (hΛ : 1 ≤ Λ)
    (hD : IsSemigroupDecayData P g G DxG DyG)
    {Du₀ : CoefficientField d Λ → ℝ → Vec d → Vec d}
    (hSG : IsSolutionGradient (semigroupSolution g DyG) Du₀)
    (hhalf : ∀ a, IsHalfSpaceParabolicSolution a (fun z => semigroupSolution g DyG a z.2 z.1)
      (fun z => Du₀ a z.2 z.1))
    (hcont : ∀ a (t : ℝ), 0 < t → Continuous (semigroupSolution g DyG a t))
    {Cu : ℝ} (hCu : 0 ≤ Cu)
    (hUb : ∀ a (t : ℝ), 0 < t → ∀ y, |semigroupSolution g DyG a t y| ≤ Cu / Real.sqrt t)
    {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hloc : ∀ a (τ : ℝ), 0 < τ → ∀ y : Vec d, ∫⁻ y' in ball y (Real.sqrt τ / 6),
      ENNReal.ofReal (euclideanSq (Du₀ a τ y')) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ / 6)) * (Kg / τ) ^ 2))
    {t₁ t₂ : ℝ} (ht₁ : 1 ≤ t₁) (h12 : t₁ < t₂) :
    ∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t₂ y ∂P =
      ∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t₁ y ∂P := by
  have : IsProbabilityMeasure P := hD.law.1
  have hB : ∀ t : ℝ, 1 ≤ t → ∀ a y, |semigroupSolution g DyG a t y| ≤ Cu := fun t ht a y =>
    (hUb a t (by linarith) y).trans (div_le_self hCu (Real.one_le_sqrt.2 ht))
  obtain ⟨Ce, hCe, hCeb⟩ := periodizationError_le_rpow (d := d) one_pos
  obtain ⟨K, hK, hKb⟩ := exists_abs_integral_fluxF_one_le (d := d) hΛ
    (volume.real (ball (0 : Vec d) (Real.sqrt t₂ / 6)) * Kg ^ 2)
  set m₂ := ∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t₂ y ∂P
  set m₁ := ∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t₁ y ∂P
  rw [← sub_eq_zero]
  refine eq_zero_of_abs_le_div_sqrt (D := 2 * Ce * Cu + (t₂ - t₁) * K) fun s hs => ?_
  have hs0 : 0 < s := by linarith
  have hsc : 0 < s + t₂ - t₁ := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  set r₂ := Real.sqrt s
  set r₁ := Real.sqrt (s + t₂ - t₁)
  have hr₂ : 1 ≤ r₂ := Real.one_le_sqrt.2 hs
  have hr₁ : 1 ≤ r₁ := Real.one_le_sqrt.2 (by linarith)
  have hr₁₂ : r₂ ≤ r₁ := Real.sqrt_le_sqrt (by linarith)
  -- the identity for every `a`
  have hid : ∀ a, (∫ y, heatKernel 0 r₂ y * semigroupSolution g DyG a t₂ y) -
      ∫ y, heatKernel 0 r₁ y * semigroupSolution g DyG a t₁ y =
        ∫ τ in t₁..t₂, ∫ y, fluxF a (fun z => Du₀ a z.2 z.1) (1 : Mat d) s t₂ 0 τ y := by
    intro a
    have h := kernel_identity_core hd hΛ Matrix.transpose_one (homogenizedMatrixBounds_one hΛ) a
      (hhalf a) (hSG.1 a).1 (fun τ hτ => (hSG.1 a).2 τ hτ) (fun τ hτ => hcont a τ hτ) hCu
      (fun τ hτ y => hUb a τ hτ y) hKg (fun τ hτ y => hloc a τ hτ y) ht₁ hs h12 0
    rw [← h]
    congr 1
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [homogenizedHeatKernel_one_zero_sub hs0.le, mul_comm]
    · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [homogenizedHeatKernel_one_zero_sub hsc.le, mul_comm]
  -- the flux bound for every `a`
  have hfl : ∀ a, |∫ τ in t₁..t₂, ∫ y, fluxF a (fun z => Du₀ a z.2 z.1) (1 : Mat d) s t₂ 0 τ y| ≤
      (t₂ - t₁) * (K / r₂) := by
    intro a
    have hb : ∀ τ ∈ Ι t₁ t₂,
        ‖∫ y, fluxF a (fun z => Du₀ a z.2 z.1) (1 : Mat d) s t₂ 0 τ y‖ ≤ K / r₂ := by
      intro τ hτ
      rw [uIoc_of_le h12.le] at hτ
      have hτ1 : 1 ≤ τ := by linarith [hτ.1]
      have hσ : 1 ≤ s + t₂ - τ := by linarith [hτ.2]
      rw [Real.norm_eq_abs]
      refine (hKb a (fun z => Du₀ a z.2 z.1) (hSG.1 a).1 τ
        (lintegral_ball_sixth_le (DU := fun z => Du₀ a z.2 z.1) hKg
          (fun τ' hτ' y => hloc a τ' hτ' y) hτ1 hτ.2) s t₂ 0 hσ).trans ?_
      exact div_le_div_of_nonneg_left hK hsq (Real.sqrt_le_sqrt (by linarith [hτ.2]))
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 h12)] at h
    linarith
  -- expectations
  obtain ⟨hI₂, hE₂⟩ := integral_heatKernel_mul_expectation hD (hB t₂ (by linarith))
    (zero_lt_one.trans_le hr₂)
  obtain ⟨hI₁, hE₁⟩ := integral_heatKernel_mul_expectation hD (hB t₁ ht₁)
    (zero_lt_one.trans_le hr₁)
  have hP₂ := abs_integral_heatKernel_mul_expectation_sub_le hD (P := P) (t := t₂) (by linarith)
    (hB t₂ (by linarith)) (zero_lt_one.trans_le hr₂)
  have hP₁ := abs_integral_heatKernel_mul_expectation_sub_le hD (P := P) (t := t₁) (by linarith)
    (hB t₁ ht₁) (zero_lt_one.trans_le hr₁)
  have he₂ : (1 + thetaError (r₂ ^ 2)) ^ d - 1 ≤ Ce / r₂ := by
    have := hCeb r₂ hr₂
    rwa [Real.rpow_neg_one, ← div_eq_mul_inv] at this
  have he₁ : (1 + thetaError (r₁ ^ 2)) ^ d - 1 ≤ Ce / r₂ := by
    have := hCeb r₁ hr₁
    rw [Real.rpow_neg_one, ← div_eq_mul_inv] at this
    exact this.trans (div_le_div_of_nonneg_left hCe.le hsq hr₁₂)
  have hdiff : |(∫ a, (∫ y, heatKernel 0 r₂ y * semigroupSolution g DyG a t₂ y) ∂P) -
      ∫ a, (∫ y, heatKernel 0 r₁ y * semigroupSolution g DyG a t₁ y) ∂P| ≤
        (t₂ - t₁) * (K / r₂) := by
    rw [← integral_sub hI₂ hI₁]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ a, |(∫ y, heatKernel 0 r₂ y * semigroupSolution g DyG a t₂ y) -
          ∫ y, heatKernel 0 r₁ y * semigroupSolution g DyG a t₁ y| ∂P
        ≤ ∫ _a, (t₂ - t₁) * (K / r₂) ∂P :=
          integral_mono (hI₂.sub hI₁).abs (integrable_const _) fun a => by
            rw [hid a]
            exact hfl a
      _ = (t₂ - t₁) * (K / r₂) := by simp
  rw [hE₂, hE₁] at hdiff
  have hP₂' : |(∫ y, heatKernel 0 r₂ y * ∫ a, semigroupSolution g DyG a t₂ y ∂P) - m₂| ≤
      Ce / r₂ * Cu := hP₂.trans (mul_le_mul_of_nonneg_right he₂ hCu)
  have hP₁' : |(∫ y, heatKernel 0 r₁ y * ∫ a, semigroupSolution g DyG a t₁ y ∂P) - m₁| ≤
      Ce / r₂ * Cu := hP₁.trans (mul_le_mul_of_nonneg_right he₁ hCu)
  have hfin : (2 * Ce * Cu + (t₂ - t₁) * K) / r₂ = Ce / r₂ * Cu + Ce / r₂ * Cu +
      (t₂ - t₁) * (K / r₂) := by
    field_simp
    ring
  rw [hfin]
  have := abs_sub_le m₂ (∫ y, heatKernel 0 r₂ y * ∫ a, semigroupSolution g DyG a t₂ y ∂P) m₁
  have := abs_sub_le (∫ y, heatKernel 0 r₂ y * ∫ a, semigroupSolution g DyG a t₂ y ∂P)
    (∫ y, heatKernel 0 r₁ y * ∫ a, semigroupSolution g DyG a t₁ y ∂P) m₁
  rw [abs_sub_comm] at hP₂'
  linarith

/-- **(9.33)**: the cell mean of `E[u(t, ·)]` vanishes for `t ≥ 1` (AKM.txt 22213-22233): it does
not depend on `t` (`setIntegral_cell_expectation_eq`) and is at most `C t^{-1/2}` (Lemma 9.2). -/
theorem setIntegral_cell_expectation_eq_zero (hd : 0 < d) (hΛ : 1 ≤ Λ)
    (hD : IsSemigroupDecayData P g G DxG DyG)
    {Du₀ : CoefficientField d Λ → ℝ → Vec d → Vec d}
    (hSG : IsSolutionGradient (semigroupSolution g DyG) Du₀)
    (hhalf : ∀ a, IsHalfSpaceParabolicSolution a (fun z => semigroupSolution g DyG a z.2 z.1)
      (fun z => Du₀ a z.2 z.1))
    (hcont : ∀ a (t : ℝ), 0 < t → Continuous (semigroupSolution g DyG a t))
    {Cu : ℝ} (hCu : 0 ≤ Cu)
    (hUb : ∀ a (t : ℝ), 0 < t → ∀ y, |semigroupSolution g DyG a t y| ≤ Cu / Real.sqrt t)
    {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hloc : ∀ a (τ : ℝ), 0 < τ → ∀ y : Vec d, ∫⁻ y' in ball y (Real.sqrt τ / 6),
      ENNReal.ofReal (euclideanSq (Du₀ a τ y')) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ / 6)) * (Kg / τ) ^ 2))
    {t : ℝ} (ht : 1 ≤ t) :
    ∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t y ∂P = 0 := by
  have : IsProbabilityMeasure P := hD.law.1
  refine eq_zero_of_abs_le_div_sqrt (D := Cu) fun s hs => ?_
  set t' := max t s + 1
  have htt' : t < t' := by have := le_max_left t s; linarith
  have hst' : s ≤ t' := by have := le_max_right t s; linarith
  have ht'0 : 0 < t' := by linarith
  rw [← setIntegral_cell_expectation_eq hd hΛ hD hSG hhalf hcont hCu hUb hKg hloc ht htt']
  have hb : ∀ y, |∫ a, semigroupSolution g DyG a t' y ∂P| ≤ Cu / Real.sqrt t' := fun y => by
    have h := norm_integral_le_of_norm_le_const (μ := P) (C := Cu / Real.sqrt t')
      (f := fun a => semigroupSolution g DyG a t' y)
      (Eventually.of_forall fun a => (Real.norm_eq_abs _).le.trans (hUb a t' ht'0 y))
    simpa using h
  have hcellfin : volume (latticeCell 1 (0 : LatticeIndex d)) < ⊤ := by
    rw [volume_latticeCell_one]
    exact ENNReal.one_lt_top
  calc |∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t' y ∂P|
      ≤ ∫ y in latticeCell 1 (0 : LatticeIndex d), |∫ a, semigroupSolution g DyG a t' y ∂P| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _y in latticeCell 1 (0 : LatticeIndex d), Cu / Real.sqrt t' :=
        setIntegral_mono_on (Measure.integrableOn_of_bounded hcellfin.ne
          (((measurable_semigroupSolution_prod hD t').stronglyMeasurable.integral_prod_left'
            (μ := P)).aestronglyMeasurable.norm) (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_abs]; exact hb y))
          (integrableOn_const hcellfin.ne) (measurableSet_latticeCell 1 0) fun y _ => hb y
    _ = Cu / Real.sqrt t' := by
        rw [setIntegral_const, Measure.real, volume_latticeCell_one, ENNReal.toReal_one, one_smul]
    _ ≤ Cu / Real.sqrt s :=
        div_le_div_of_nonneg_left hCu (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt hst')

end CellMeanConstant

section Convolution

/-- **`P̄_A(s)` is the convolution of a probability density with `Φ(s/2)`**: in the eigenframe `Q`
of `A` (eigenvalues `λ_k ≥ 1`), `P̄_A(s, x) = ∫ K(x - z) Φ(s/2, z) dz` with
`K(w) = ∏_k Φ₁(sλ_k - s/2, (Q w)_k)`. -/
theorem exists_homogenizedHeatKernel_eq_integral_mul {A : Mat d} (hsymm : A.transpose = A)
    {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {s : ℝ} (hs : 0 < s) :
    ∃ K : Vec d → ℝ, (∀ w, 0 ≤ K w) ∧ Integrable K ∧ ∫ w, K w = 1 ∧ Continuous K ∧
      ∀ x, homogenizedHeatKernel A s x = ∫ z, K (x - z) * euclideanHeatKernel (s / 2) z := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hpos : ∀ k, 0 < lam k := fun k => by linarith [(hlam k).1]
  have he : ∀ k, 0 < s * lam k - s / 2 := fun k => by nlinarith [(hlam k).1]
  have he' : ∀ _k : Fin d, 0 < s / 2 := fun _ => by linarith
  set e : Fin d → ℝ := fun k => s * lam k - s / 2
  have hΦ : ∀ z, euclideanHeatKernel (s / 2) z = anisoKernel (fun _ => s / 2) 0 (Q *ᵥ z) := by
    intro z
    rw [← homogenizedHeatKernel_one]
    exact homogenizedHeatKernel_eq_anisoKernel (A := (1 : Mat d)) (lam := fun _ => 1) hQ
      (fun _ => one_pos) (by simp) (fun v => by funext k; simp) (by linarith) z |>.trans
      (by congr 1; funext k; ring)
  refine ⟨fun w => anisoKernel e 0 (Q *ᵥ w), fun w => ?_, ?_, ?_, ?_, fun x => ?_⟩
  · simp only [anisoKernel, prodFun]
    exact Finset.prod_nonneg fun k _ => by
      simp only [Pi.zero_apply, heatKernel1D_zero, heatKernel1]
      have := he k
      positivity
  · exact ((measurePreserving_mulVec_of_orthogonal hQ).integrable_comp_emb
      (orthogonalHomeomorph hQ).measurableEmbedding).2 (integrable_anisoKernel_zero he)
  · rw [integral_comp_mulVec_of_orthogonal hQ (anisoKernel e 0), integral_anisoKernel_zero he]
  · simp only [anisoKernel, prodFun]
    refine continuous_finsetProd _ fun k _ => ?_
    simp only [Pi.zero_apply, heatKernel1D_zero, heatKernel1]
    fun_prop
  · obtain ⟨g, hg⟩ : ∃ g : Vec d → ℝ, g = fun v => anisoKernel e 0 (Q *ᵥ x - v) *
        anisoKernel (fun _ => s / 2) 0 v := ⟨_, rfl⟩
    have hfun : ∀ z, anisoKernel e 0 (Q *ᵥ (x - z)) * euclideanHeatKernel (s / 2) z =
        g (Q *ᵥ z) := fun z => by
      rw [hΦ, hg, Matrix.mulVec_sub]
    calc homogenizedHeatKernel A s x
        = anisoKernel (fun k => e k + s / 2) 0 (Q *ᵥ x) := by
          rw [homogenizedHeatKernel_eq_anisoKernel hQ hpos hdet hinv hs]
          congr 1
          funext k
          simp only [e]
          ring
      _ = ∫ u, anisoKernel e 0 (Q *ᵥ x - u) * anisoKernel (fun _ => s / 2) 0 u :=
          (integral_anisoKernel_sub_mul_anisoKernel he he' _).symm
      _ = ∫ v, g v := by rw [hg]
      _ = ∫ z, g (Q *ᵥ z) := (integral_comp_mulVec_of_orthogonal hQ g).symm
      _ = ∫ z, anisoKernel e 0 (Q *ᵥ (x - z)) * euclideanHeatKernel (s / 2) z :=
          integral_congr_ae (Eventually.of_forall fun z => (hfun z).symm)

end Convolution

section PeriodicMeanZero

private theorem euclideanHeatKernel_sub_comm (t : ℝ) (x y : Vec d) :
    euclideanHeatKernel t (x - y) = euclideanHeatKernel t (y - x) := by
  have h : euclideanSq (x - y) = euclideanSq (y - x) := by
    unfold euclideanSq dot
    exact Finset.sum_congr rfl fun i _ => by
      rw [show (x - y) i = x i - y i from rfl, show (y - x) i = y i - x i from rfl]
      ring
  unfold euclideanHeatKernel
  rw [h]

/-- **(3.109) for `P̄_A`** (the bound of Exercise 3.24 used in Step 1 of Lemma 9.7): for a bounded,
`ℤ^d`-periodic `F` with cell mean zero, `|∫ F(y) P̄_A(s, x - y) dy|` is at most the periodization
error at the scale `√(s/2)` times the bound of `F`. -/
theorem abs_integral_mul_homogenizedHeatKernel_of_periodic_le {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {F : Vec d → ℝ}
    (hFm : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (hper : ∀ (n : LatticeIndex d) (y : Vec d), F (y + latticeShift n) = F y)
    (hmean : ∫ y in latticeCell 1 (0 : LatticeIndex d), F y = 0) {s : ℝ} (hs : 0 < s)
    (x : Vec d) :
    |∫ y, F y * homogenizedHeatKernel A s (x - y)| ≤
      ((1 + thetaError (Real.sqrt (s / 2) ^ 2)) ^ d - 1) * B := by
  obtain ⟨K, hK0, hKi, hK1, hKc, hKeq⟩ := exists_homogenizedHeatKernel_eq_integral_mul hsymm hA hs
  set r := Real.sqrt (s / 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = s / 2 := Real.sq_sqrt (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have herr := periodizationError_nonneg (d := d) hr0
  set E := (1 + thetaError (r ^ 2)) ^ d - 1
  -- the heat kernel in the form of `heatKernel`
  have hhk : ∀ w y, euclideanHeatKernel (s / 2) (x - y - w) = heatKernel (x - w) r y := by
    intro w y
    unfold heatKernel
    rw [hr2, euclideanHeatKernel_sub_comm]
    congr 1
    abel
  -- `P̄_A(s, x - y) = ∫ K(w) Φ_{x - w, r}(y) dw`
  have hconv : ∀ y, homogenizedHeatKernel A s (x - y) = ∫ w, K w * heatKernel (x - w) r y := by
    intro y
    rw [hKeq]
    rw [← integral_sub_left_eq_self (fun z => K (x - y - z) * euclideanHeatKernel (s / 2) z)
      volume (x - y)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [sub_sub_cancel]
    rw [← hhk]
  -- measurability and integrability on the product
  have hhkc : Continuous fun p : Vec d × Vec d => heatKernel (x - p.1) r p.2 := by
    unfold heatKernel euclideanHeatKernel euclideanSq dot
    fun_prop
  set f : Vec d × Vec d → ℝ := fun p => K p.1 * (heatKernel (x - p.1) r p.2 * F p.2) with hf
  have hfm : Measurable f :=
    (hKc.measurable.comp measurable_fst).mul (hhkc.measurable.mul (hFm.comp measurable_snd))
  have hfb : ∀ p, ‖f p‖ ≤ B * (K p.1 * heatKernel (x - p.1) r p.2) := fun p => by
    rw [Real.norm_eq_abs, hf]
    simp only
    rw [abs_mul, abs_mul, abs_of_nonneg (hK0 _), abs_of_nonneg (heatKernel_nonneg _ _ _)]
    have := hB p.2
    have h1 := hK0 p.1
    have h2 := heatKernel_nonneg (x - p.1) r p.2
    nlinarith [mul_nonneg h1 h2]
  have hfi : Integrable f (volume.prod volume) := by
    rw [integrable_prod_iff hfm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · refine (((integrable_heatKernel (x - w) hr0).const_mul (K w)).const_mul B).mono'
        (hfm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun y => (hfb (w, y)).trans_eq (by ring))
    · refine (hKi.const_mul B).mono'
        hfm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      calc ∫ y, ‖f (w, y)‖ ≤ ∫ y, B * (K w * heatKernel (x - w) r y) :=
            integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
              (((integrable_heatKernel (x - w) hr0).const_mul (K w)).const_mul B)
              (Eventually.of_forall fun y => hfb (w, y))
        _ = B * K w := by
            rw [integral_const_mul, integral_const_mul, integral_heatKernel _ hr0, mul_one]
  -- Fubini
  have hswap : ∫ y, F y * homogenizedHeatKernel A s (x - y) =
      ∫ w, K w * ∫ y, heatKernel (x - w) r y * F y := by
    calc ∫ y, F y * homogenizedHeatKernel A s (x - y)
        = ∫ y, ∫ w, f (w, y) := integral_congr_ae (Eventually.of_forall fun y => by
          beta_reduce
          rw [hconv, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          simp only [hf]
          ring)
      _ = ∫ w, ∫ y, f (w, y) := (integral_integral_swap (f := fun y w => f (w, y))
          (hfi.swap)).trans rfl
      _ = ∫ w, K w * ∫ y, heatKernel (x - w) r y * F y :=
          integral_congr_ae (Eventually.of_forall fun w => by
            beta_reduce
            exact integral_const_mul (K w) (fun y => heatKernel (x - w) r y * F y))
  -- the inner averages
  have hcellfin : volume (latticeCell 1 (0 : LatticeIndex d)) < ⊤ := by
    rw [volume_latticeCell_one]
    exact ENNReal.one_lt_top
  have hcell : IntegrableOn F (latticeCell 1 (0 : LatticeIndex d)) :=
    Measure.integrableOn_of_bounded hcellfin.ne hFm.aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hB y))
  have hinner : ∀ w, |∫ y, heatKernel (x - w) r y * F y| ≤ E * B := fun w => by
    have h := norm_integral_heatKernel_smul_sub_cell_le hFm.aestronglyMeasurable hcell
      (fun n => Eventually.of_forall fun y => hper n y) (x - w) hr0
    simp only [smul_eq_mul, Real.norm_eq_abs, hmean, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ herr)
    calc ∫ y in latticeCell 1 (0 : LatticeIndex d), |F y|
        ≤ ∫ _y in latticeCell 1 (0 : LatticeIndex d), B :=
          setIntegral_mono_on hcell.abs (integrableOn_const hcellfin.ne)
            (measurableSet_latticeCell 1 0) fun y _ => hB y
      _ = B := by
          rw [setIntegral_const, Measure.real, volume_latticeCell_one, ENNReal.toReal_one,
            one_smul]
  rw [hswap]
  calc |∫ w, K w * ∫ y, heatKernel (x - w) r y * F y|
      ≤ ∫ w, |K w * ∫ y, heatKernel (x - w) r y * F y| := abs_integral_le_integral_abs
    _ ≤ ∫ w, K w * (E * B) :=
        integral_mono_of_nonneg (Eventually.of_forall fun w => abs_nonneg _)
          (hKi.mul_const _) (Eventually.of_forall fun w => by
            beta_reduce
            rw [abs_mul, abs_of_nonneg (hK0 w)]
            exact mul_le_mul_of_nonneg_left (hinner w) (hK0 w))
    _ = E * B := by rw [integral_mul_const, hK1, one_mul]

end PeriodicMeanZero

section Step1

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- **(9.32)** (AKM.txt 22202-22212): `|∫ E[u(t, y)] P̄(s, x - y) dy| ≤ C t^{-1/2} err(√(s/2))`,
where `err` is the periodization error (`≤ C r^{-β}` for every `β`). -/
theorem abs_integral_expectation_mul_homogenizedHeatKernel_le (hd : 0 < d) (hΛ : 1 ≤ Λ)
    (hD : IsSemigroupDecayData P g G DxG DyG)
    {Du₀ : CoefficientField d Λ → ℝ → Vec d → Vec d}
    (hSG : IsSolutionGradient (semigroupSolution g DyG) Du₀)
    (hhalf : ∀ a, IsHalfSpaceParabolicSolution a (fun z => semigroupSolution g DyG a z.2 z.1)
      (fun z => Du₀ a z.2 z.1))
    (hcont : ∀ a (t : ℝ), 0 < t → Continuous (semigroupSolution g DyG a t))
    {Cu : ℝ} (hCu : 0 ≤ Cu)
    (hUb : ∀ a (t : ℝ), 0 < t → ∀ y, |semigroupSolution g DyG a t y| ≤ Cu / Real.sqrt t)
    {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hloc : ∀ a (τ : ℝ), 0 < τ → ∀ y : Vec d, ∫⁻ y' in ball y (Real.sqrt τ / 6),
      ENNReal.ofReal (euclideanSq (Du₀ a τ y')) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ / 6)) * (Kg / τ) ^ 2))
    {A : Mat d} (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ')
    {t s : ℝ} (ht : 1 ≤ t) (hs : 0 < s) (x : Vec d) :
    |∫ y, (∫ a, semigroupSolution g DyG a t y ∂P) * homogenizedHeatKernel A s (x - y)| ≤
      ((1 + thetaError (Real.sqrt (s / 2) ^ 2)) ^ d - 1) * (Cu / Real.sqrt t) := by
  have : IsProbabilityMeasure P := hD.law.1
  have ht0 : 0 < t := by linarith
  refine abs_integral_mul_homogenizedHeatKernel_of_periodic_le hsymm hA
    ((measurable_semigroupSolution_prod hD t).stronglyMeasurable.integral_prod_left'
      (μ := P)).measurable (fun y => ?_)
    (fun n y => integral_semigroupSolution_add_latticeShift hD n ht0 y)
    (setIntegral_cell_expectation_eq_zero hd hΛ hD hSG hhalf hcont hCu hUb hKg hloc ht) hs x
  have h := norm_integral_le_of_norm_le_const (μ := P) (C := Cu / Real.sqrt t)
    (f := fun a => semigroupSolution g DyG a t y)
    (Eventually.of_forall fun a => (Real.norm_eq_abs _).le.trans (hUb a t ht0 y))
  simpa using h

end Step1

end QSH
