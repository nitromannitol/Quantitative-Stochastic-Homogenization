import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Heat

/-!
# Lemma 9.19, Step 1: the time derivative of `K` in (9.87)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23755-23771: the integrand of (9.87)
has `∂ₜK(t′, z, y)` (9.59) against `P(t + s − t′, x, z)`.

Filled gap (c95j): `∂ₜK` exists at every `t′ > 0` and is
`A′(t′, z) + ∑_k B′_k(t′, z) φ_{e_k}(z)` (`hasDerivAt_twoScaleFirstMoment` of Lemma919Duhamel),
given the differentiability of `m(·, y)` (Lemma 9.14) and of the heat averages `(φ_{e_k} ∗ Φ(t, ·))(y)`
(`hasDerivAt_correctorHeatAverage`). At a fixed time `A′` and `B′_k` are combinations of the Gaussian
class, hence `|A′| ≤ M` and `|B′_k| ≤ M exp(-|z − y|²/(16Λt′))` (`combFun_decay`), so `∂ₜK P(r, x, ·)`
is integrable when `φ_{e_k}` is square integrable against the Gaussian weight (the hypothesis `hφ`
of `abs_integral_le_9_87_slice`). `abs_integral_le_9_87_time` is (9.87) at one time slice with the
statement's `∂ₜK` and every integrability discharged.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- `A′(t′, ·)` is continuous and bounded at a fixed time `t′ > 0`. -/
theorem kernelCoeffATime_bounded {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) (G : ℝ → Vec d → Vec d → ℝ)
    (h h' : Fin d → ℝ → ℝ) (y : Vec d) {t' : ℝ} (ht' : 0 < t') :
    Continuous (kernelCoeffATime A G h h' y t') ∧
      ∃ M : ℝ, ∀ z, |kernelCoeffATime A G h h' y t' z| ≤ M := by
  have hgc : ∀ l, GaussClass A (Sum.elim (aFun A) (fun l => sliceT (aFun A l)) l) := fun l => by
    rcases l with l | l
    · exact gaussClass_aFun hsymm l
    · exact (gaussClass_aFun hsymm l).sliceT
  obtain ⟨M, hM0, hM⟩ := combFun_decay hsymm hA hΛ hgc
    (Sum.elim (aCoeffTime G h h' y) (aCoeff G h y)) ht' y
  refine ⟨(contDiff_combFun (contDiffOn_kernelCoeffATime_fun A) ht' y).continuous, M,
    fun z => (hM z).trans ?_⟩
  exact mul_le_of_le_one_right hM0 ((isWeight_gaussWeight y (by positivity)).le_one z)

/-- `B′_k(t′, ·)` is continuous with Gaussian decay at a fixed time `t′ > 0`. -/
theorem kernelCoeffBTime_bounded {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) (G : ℝ → Vec d → Vec d → ℝ)
    (y : Vec d) (k : Fin d) {t' : ℝ} (ht' : 0 < t') :
    Continuous (kernelCoeffBTime A G y k t') ∧
      ∃ M : ℝ, ∀ z, |kernelCoeffBTime A G y k t' z| ≤ M * gaussWeight y (Λ⁻¹ / (16 * t')) z := by
  have hgc : ∀ l, GaussClass A (Sum.elim (fun l => sliceD k (qFun A l))
      (fun l => sliceT (sliceD k (qFun A l))) l) := fun l => by
    rcases l with l | l
    · exact (gaussClass_qFun hsymm l).sliceD hsymm k
    · exact ((gaussClass_qFun hsymm l).sliceD hsymm k).sliceT
  obtain ⟨M, -, hM⟩ := combFun_decay hsymm hA hΛ hgc
    (Sum.elim (qCoeffTime G y) (qCoeff G y)) ht' y
  exact ⟨(contDiff_combFun (contDiffOn_kernelCoeffBTime_fun A k) ht' y).continuous, M, hM⟩

/-- **`∂ₜK(t′, ·, y) P(r, x, ·)` is integrable** at a time `t′ > 0`, for `P(r, x, ·)` bounded and
integrable and `φ_{e_k}` square integrable against the Gaussian weight. Filled gap (c95j). -/
theorem integrable_deriv_twoScaleFirstMoment_mul {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) (G : ℝ → Vec d → Vec d → ℝ)
    (φ : Fin d → Vec d → ℝ) (y : Vec d)
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {h' : Fin d → ℝ → ℝ} (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    {t' : ℝ} (ht' : 0 < t')
    (hφ : ∀ k, WeightedL2 (gaussWeight y (Λ⁻¹ / (16 * t'))) (φ k))
    {u : Vec d → ℝ} (hu : Integrable u) {K : ℝ} (huK : ∀ z, |u z| ≤ K) :
    Integrable fun z => deriv (fun τ => twoScaleFirstMoment A G φ τ z y) t' * u z := by
  have hβ : 0 < Λ⁻¹ / (16 * t') := by positivity
  have hω := isWeight_gaussWeight y hβ
  have e : (fun z => deriv (fun τ => twoScaleFirstMoment A G φ τ z y) t' * u z) = fun z =>
      kernelCoeffATime A G (heatAvg φ y) h' y t' z * u z +
        ∑ k : Fin d, (kernelCoeffBTime A G y k t' z * φ k z) * u z := by
    funext z
    rw [(hasDerivAt_twoScaleFirstMoment A G φ y hm hh ht' z).deriv]
    simp only [twoScaleClassTime, add_mul, Finset.sum_mul]
  rw [e]
  obtain ⟨hAc, MA, hMA⟩ := kernelCoeffATime_bounded hsymm hA hΛ G (heatAvg φ y) h' y ht'
  have hbA : ∀ᵐ z ∂(volume : Measure (Vec d)), ‖kernelCoeffATime A G (heatAvg φ y) h' y t' z‖ ≤
      MA := Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hMA z
  have hu2 := memLp_two_of_bdd_integrable hu huK
  refine (hu.bdd_mul hAc.aestronglyMeasurable hbA).add (integrable_finsetSum _ fun k _ => ?_)
  obtain ⟨hBc, MB, hMB⟩ := kernelCoeffBTime_bounded hsymm hA hΛ G y k ht'
  have hf : MemLp (fun z => kernelCoeffBTime A G y k t' z * φ k z) 2 volume := by
    refine memLp_two_of_le hω (hφ k) (hBc.aestronglyMeasurable.mul (hφ k).1) MB fun z => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hMB z) (abs_nonneg _)
  exact integrable_mul_of_memLp_two hf hu2

/-- **(9.87) at one time slice, with the statement's `∂ₜK`**: `abs_integral_le_9_87_heat` with
`τK = ∂ₜK(t′, ·, y)` (the time derivative of `lemma_9_19_statement`) and its integrability against
`P(r, x, ·)` discharged. Filled gap (c95j). -/
theorem abs_integral_le_9_87_time {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ)
    {A : Mat d} (hsymm : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : ℝ → Vec d → Vec d → Vec d} (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ τ : ℝ, 0 < τ → ∀ x : Vec d, HasWeakGradient univ (G τ x) (DyG τ x))
    (φv : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    (hφ : ∀ k (y : Vec d) (β : ℝ), 0 < β → WeightedL2 (gaussWeight y β) (φv k) ∧
      ∀ j, WeightedL2 (gaussWeight y β) (fun z => Dφ k z j))
    (S : Fin d → Vec d → Mat d) (cS : Fin d → Mat d)
    (hS : ∀ k i j (y : Vec d) (β : ℝ), 0 < β → WeightedL2 (gaussWeight y β) (fun z => S k z i j))
    (hrow : ∀ k i, HasWeakDivergence univ (fun z m => S k z i m)
      (fun z => (a z).mulVec (unitVector k + Dφ k z) i - A.mulVec (unitVector k) i))
    (hsym : ∀ k i j, ∃ C : ℝ, ∀ᵐ z ∂(volume : Measure (Vec d)), S k z i j + S k z j i = C)
    (x y : Vec d)
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {h' : Fin d → ℝ → ℝ} (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φv y k) (h' k t) t)
    {t' r : ℝ} (ht' : 0 < t') (hr : 0 < r)
    (hg2 : ∀ i, MemLp (fun z => DyG r x z i) 2 volume) :
    ENNReal.ofReal |∫ z, (deriv (fun τ => twoScaleFirstMoment A G φv τ z y) t' * G r x z +
        dot ((a z).mulVec (twoScaleFirstMomentGrad A G φv Dφ t' z y)) (DyG r x z))| ≤
      (∫⁻ z, ENNReal.ofReal ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |S k z i j - cS k i j| +
          ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
            |a z i j * (φv k z - correctorHeatAverage (φv k) t' y)|) *
          hessianNorm (fun x' => firstMomentHeatKernel A G t' x' y) z *
          euclideanNorm (DyG r x z))) +
        ENNReal.ofReal |∫ z, heatW A G t' y z * G r x z| +
        ENNReal.ofReal |∫ z, (deriv (fun τ => twoScaleFirstMoment A G φv τ z y) t' -
          heatT A t' y z) * G r x z| := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  obtain ⟨C, hC⟩ := green_le_heatKernel hE1 hΛ
  have hpre : 0 ≤ (4 * Real.pi * (2 * Λ * r)) ^ (-(d : ℝ) / 2) := by positivity
  have huK : ∀ z, |G r x z| ≤ |C| * (4 * Real.pi * (2 * Λ * r)) ^ (-(d : ℝ) / 2) := by
    intro z
    have hΦ0 := euclideanHeatKernel_nonneg (d := d) (by positivity : 0 ≤ 2 * Λ * r) (x - z)
    have hΦ : euclideanHeatKernel (2 * Λ * r) (x - z) ≤
        (4 * Real.pi * (2 * Λ * r)) ^ (-(d : ℝ) / 2) := by
      unfold euclideanHeatKernel
      refine (mul_le_of_le_one_right hpre ?_)
      rw [Real.exp_le_one_iff]
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      have := euclideanSq_nonneg_hk (x - z)
      linarith
    refine (hC a G DxG DyG hG r hr x z).trans ?_
    calc C * euclideanHeatKernel (2 * Λ * r) (x - z)
        ≤ |C| * euclideanHeatKernel (2 * Λ * r) (x - z) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hΦ0
      _ ≤ _ := mul_le_mul_of_nonneg_left hΦ (abs_nonneg C)
  have hτK := integrable_deriv_twoScaleFirstMoment_mul hsymm hA hΛ0 G φv y hm hh ht'
    (fun k => (hφ k y _ (by positivity)).1)
    (SemigroupRegularity.integrable_green_snd hG hr x) huK
  exact abs_integral_le_9_87_heat hΛ hE1 hsymm hA a hG hY φv Dφ hφ S cS hS hrow hsym x y ht' hr
    hg2 _ hτK

end Lemma919

end QSH
