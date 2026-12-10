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
* **`y ↦ E[u(t, y)]` is `ℤ^d`-periodic** (AKM.txt 22207), `integral_semigroupSolution_add_latticeShift`,
  from the stationarity of `u` and of the law.
-/

open MeasureTheory Set Filter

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
  obtain ⟨hint, hle⟩ := integrable_norm_mul_gaussian hD (by norm_num : (0 : ℝ) < 1 / 6) hloc x hβ hT0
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

end QSH
