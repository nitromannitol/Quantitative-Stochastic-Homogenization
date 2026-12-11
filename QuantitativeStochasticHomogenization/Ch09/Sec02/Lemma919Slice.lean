import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Weights
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display85

/-!
# Lemma 9.19, Step 1: (9.87) at one time slice for the objects of Lemma 9.19

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23766-23790: "for each
t′ ∈ (t, t + s − 1), [(9.87)]". Here, at one coefficient field `a` and one time `t′ > 0`, with
`r = t + s − t′ > 0`, (9.87) for the integrand of `lemma_9_19_statement`:
`K = twoScaleFirstMoment` (9.59), `∇K = twoScaleFirstMomentGrad`, `Q` of (9.57), the centring
constants `c_k = (φ_{e_k} ∗ Φ(t′, ·))(y)`, `u = P(r, x, ·)` and `g = ∇_zP(r, x, ·)`.

Filled gap (c95i): the integrability hypotheses of `abs_integral_le_9_87` are discharged by
`abs_integral_le_9_87_of_weight` with the Gaussian weight `ω(z) = exp(-|z − y|²/(16Λt′))`:
* the derivatives of `Q` (`firstMoment_bounds`);
* `φ_{e_k}`, `∇φ_{e_k}` and the entries of `S_{e_k}` against `ω` (hypothesis `hφ`, `hS`; almost
  surely true by `Corrector.ae_weightedL2` and `weightedL2_of_heatCalculusData` with
  `FluxCorrector.ae_heatCalculusData`);
* `u`: bounded by (E.7) (`green_le_heatKernel`) and integrable (`integrable_green_snd`);
* `g ∈ L²` (hypothesis `hg2`; true for almost every `r > 0` by `ae_memLp_gradY_of_E1`).
The flux-corrector equations (6.5), (6.6) (`hrow`, `hsym`), the heat equation of `Q` (`hheat`) and
the integrability of the time derivatives against `u` remain hypotheses here.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- **(9.87) at one time slice, for the objects of Lemma 9.19, at one coefficient field.** -/
theorem abs_integral_le_9_87_slice {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ)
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
    (x y : Vec d) {t' r : ℝ} (ht' : 0 < t') (hr : 0 < r)
    (hg2 : ∀ i, MemLp (fun z => DyG r x z i) 2 volume)
    (τK τP W : Vec d → ℝ)
    (hheat : ∀ z, divMulVecGrad A (fun x' => firstMomentHeatKernel A G t' x' y) z = τP z - W z)
    (hτK : Integrable fun z => τK z * G r x z) (hτP : Integrable fun z => τP z * G r x z)
    (hW : Integrable fun z => W z * G r x z) :
    ENNReal.ofReal |∫ z, (τK z * G r x z +
        dot ((a z).mulVec (twoScaleFirstMomentGrad A G φv Dφ t' z y)) (DyG r x z))| ≤
      (∫⁻ z, ENNReal.ofReal ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |S k z i j - cS k i j| +
          ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
            |a z i j * (φv k z - correctorHeatAverage (φv k) t' y)|) *
          hessianNorm (fun x' => firstMomentHeatKernel A G t' x' y) z *
          euclideanNorm (DyG r x z))) +
        ENNReal.ofReal |∫ z, W z * G r x z| +
        ENNReal.ofReal |∫ z, (τK z - τP z) * G r x z| := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  obtain ⟨M, hQ1, hQ2, hQ3⟩ := firstMoment_bounds hsymm hA hΛ0 G y ht'
  have hβ : 0 < Λ⁻¹ / (16 * t') := by positivity
  have hω := isWeight_gaussWeight y hβ
  have hQ : ContDiff ℝ (⊤ : ℕ∞) (fun x' => firstMomentHeatKernel A G t' x' y) := by
    have e : (fun x' => firstMomentHeatKernel A G t' x' y) = combFun (qCoeff G y) (qFun A) y t' :=
      funext fun x' => firstMomentHeatKernel_eq_combFun A G t' x' y
    rw [e]
    exact contDiff_combFun (contDiffOn_qFun A) ht' y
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
  exact abs_integral_le_9_87_of_weight a A hQ φv Dφ (fun k => correctorHeatAverage (φv k) t' y)
    S cS hrow hsym hω (fun k => (hφ k y _ hβ).1) (fun k j => (hφ k y _ hβ).2 j)
    (fun k i j => hS k i j y _ hβ) hQ1 hQ2 hQ3 (hY r hr x)
    (SemigroupRegularity.integrable_green_snd hG hr x) huK hg2 τK τP W hheat hτK hτP hW

end Lemma919

end QSH
