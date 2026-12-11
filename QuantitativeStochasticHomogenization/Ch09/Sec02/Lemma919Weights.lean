import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919QBounds
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Gradient
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGrowth

/-!
# Lemma 9.19, Step 1: the correctors and flux correctors against the Gaussian weight

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23766-23790. The weighted form
`abs_integral_le_9_87_of_weight` asks that `φ_{e_k}`, `∇φ_{e_k}` and the entries of the flux
correctors `S_{e_k}` be square integrable against `ω(z) = exp(-β|z − y|²)` (`WeightedL2`).

Filled gap (c95i):
* a potential with the hypotheses of the heat calculus of Section 4.4 (`HeatCalculusData`, almost
  surely true for `φ_{e_k}` by `Corrector.ae_heatCalculusData` and for the entries of `S_{e_k}` by
  `FluxCorrector.ae_heatCalculusData`) is in `L²(Ψ_1)`, and `ω ≤ e^{|y| + 1/(4β)} Ψ_1`
  (`gaussWeight_le_expMask`);
* the gradient of a corrector has `∫ Φ_{y,r} |e + ∇φ_e|² < ∞` (the Caccioppoli inequality for the
  element `e·x + φ_e` of `A₁`, `HarmonicA1.integrable_heatKernel_mul_euclideanSq_grad`), and `ω` is
  a multiple of `Φ_{y,r}` for `r = 1/(2√β)`.
-/

open MeasureTheory Set Filter

open scoped Topology

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- `exp(-β|z − y|²) ≤ exp(|y| + 1/(4β)) exp(-|z|)`. -/
theorem gaussWeight_le_expMask (y : Vec d) {β : ℝ} (hβ : 0 < β) (z : Vec d) :
    gaussWeight y β z ≤ Real.exp (euclideanNorm y + 1 / (4 * β)) * expMask d 1 z := by
  have h1 : euclideanNorm z ≤ euclideanNorm (z - y) + euclideanNorm y := by
    have := euclideanNorm_add_le (z - y) y
    rwa [sub_add_cancel] at this
  have h2 : euclideanSq (z - y) = euclideanNorm (z - y) ^ 2 := (euclideanNorm_sq_hk _).symm
  have h3 : euclideanNorm (z - y) - β * euclideanNorm (z - y) ^ 2 ≤ 1 / (4 * β) := by
    have e : 1 / (4 * β) - (euclideanNorm (z - y) - β * euclideanNorm (z - y) ^ 2) =
        (2 * β * euclideanNorm (z - y) - 1) ^ 2 / (4 * β) := by
      field_simp
      ring
    have : 0 ≤ (2 * β * euclideanNorm (z - y) - 1) ^ 2 / (4 * β) := by positivity
    linarith
  simp only [gaussWeight, expMask, Real.one_rpow, one_mul, div_one]
  rw [← Real.exp_add, Real.exp_le_exp, h2]
  linarith

theorem continuous_expMask_one : Continuous (expMask d 1) := by
  unfold expMask
  exact continuous_const.mul (Real.continuous_exp.comp
    (PDE.continuous_vecEuclideanNorm.neg.div_const 1))

/-- **A potential with the hypotheses of the heat calculus is square integrable against the
Gaussian weight.** -/
theorem weightedL2_of_heatCalculusData {f : Vec d → ℝ} {g : Vec d → Vec d}
    (H : HeatCalculusData f g) (y : Vec d) {β : ℝ} (hβ : 0 < β) :
    WeightedL2 (gaussWeight y β) f := by
  refine ⟨H.aestronglyMeasurable, ?_⟩
  have hI : Integrable (fun z => expMask d 1 z * f z ^ 2) := by
    refine ⟨continuous_expMask_one.aestronglyMeasurable.mul (H.aestronglyMeasurable.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z =>
      mul_nonneg (expMask_pos one_pos z).le (sq_nonneg _))]
    exact H.lintegral_expMask_lt_top 1 one_pos
  refine (hI.const_mul (Real.exp (euclideanNorm y + 1 / (4 * β)))).mono'
    ((isWeight_gaussWeight y hβ).integrable.aestronglyMeasurable.mul
      (H.aestronglyMeasurable.pow 2)) (Eventually.of_forall fun z => ?_)
  have h0 : 0 ≤ gaussWeight y β z := (isWeight_gaussWeight y hβ).nonneg z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _)), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (gaussWeight_le_expMask y hβ z) (sq_nonneg _)

/-- **The gradient of a corrector is square integrable against the Gaussian weight**: the
Gaussian energy of the element `e·x + φ_e` of `A₁`. -/
theorem weightedL2_grad_of_corrector {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (e : Vec d) {u : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient Set.univ u g)
    (hloc : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball 0 R)) ∧
      MemLp g 2 (volume.restrict (ball 0 R)))
    (hharm : HasWeakDivergence Set.univ (fun x => (a x).mulVec (e + g x)) (fun _ => 0))
    (hsub : Tendsto (fun R : ℝ => R⁻¹ * Real.sqrt (⨍ x in ball 0 R,
      (u x - ⨍ y in ball 0 R, u y ∂volume) ^ 2 ∂volume)) atTop (𝓝 0))
    (y : Vec d) {β : ℝ} (hβ : 0 < β) (j : Fin d) :
    WeightedL2 (gaussWeight y β) (fun z => g z j) := by
  obtain ⟨w, -, hwg⟩ := exists_harmonicA1_of_corrector a e hw hloc hharm hsub
  set r : ℝ := 1 / (2 * Real.sqrt β) with hrdef
  have hr : 0 < r := by positivity
  have hE := w.integrable_heatKernel_mul_euclideanSq_grad hΛ y hr
  rw [hwg] at hE
  have hr2 : r ^ 2 = 1 / (4 * β) := by
    rw [hrdef, div_pow, mul_pow, Real.sq_sqrt hβ.le]
    ring
  set c₀ : ℝ := (4 * Real.pi * r ^ 2) ^ (-(d : ℝ) / 2) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hk : ∀ z, heatKernel y r z = c₀ * gaussWeight y β z := by
    intro z
    simp only [heatKernel, euclideanHeatKernel, gaussWeight, hc₀]
    congr 2
    rw [hr2]
    field_simp
  have hgm : AEStronglyMeasurable (fun z => g z j) volume :=
    (locallyIntegrableOn_univ.1 (hw j).2.1).aestronglyMeasurable
  have hW := isWeight_gaussWeight y hβ
  refine ⟨hgm, ((hE.const_mul (2 * c₀⁻¹)).add (hW.integrable.const_mul (2 * e j ^ 2))).mono'
    (hW.integrable.aestronglyMeasurable.mul (hgm.pow 2)) (Eventually.of_forall fun z => ?_)⟩
  have h0 := hW.nonneg z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (sq_nonneg _))]
  show gaussWeight y β z * g z j ^ 2 ≤
    2 * c₀⁻¹ * (heatKernel y r z * euclideanSq (e + g z)) + 2 * e j ^ 2 * gaussWeight y β z
  rw [hk z]
  have hsq : (e + g z) j ^ 2 ≤ euclideanSq (e + g z) := sq_apply_le_euclideanSq_hk _ j
  have hg : g z j = (e + g z) j - e j := by simp
  have hg2 : g z j ^ 2 ≤ 2 * euclideanSq (e + g z) + 2 * e j ^ 2 := by
    rw [hg]
    nlinarith [sq_nonneg ((e + g z) j + e j)]
  calc gaussWeight y β z * g z j ^ 2
      ≤ gaussWeight y β z * (2 * euclideanSq (e + g z) + 2 * e j ^ 2) :=
        mul_le_mul_of_nonneg_left hg2 h0
    _ = 2 * c₀⁻¹ * (c₀ * gaussWeight y β z * euclideanSq (e + g z)) +
          2 * e j ^ 2 * gaussWeight y β z := by
        field_simp

/-- **Almost surely, a corrector and its gradient are square integrable against every Gaussian
weight.** -/
theorem Corrector.ae_weightedL2 {Λ : ℝ} (hΛ : 1 ≤ Λ) {P : Measure (CoefficientField d Λ)}
    {e : Vec d} (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ (y : Vec d) (β : ℝ), 0 < β →
      WeightedL2 (gaussWeight y β) (φ.potential a) ∧
        ∀ j, WeightedL2 (gaussWeight y β) (fun z => φ.grad a z j) := by
  filter_upwards [φ.ae_heatCalculusData hΛ, φ.weak_gradient, φ.locally_square_integrable,
    φ.harmonic, φ.sublinear] with a H h1 h2 h3 h4 y β hβ
  exact ⟨weightedL2_of_heatCalculusData H y hβ, fun j => weightedL2_grad_of_corrector hΛ a e h1 h2 h3 h4 y hβ j⟩

end Lemma919

end QSH
