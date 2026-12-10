import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17
import QuantitativeStochasticHomogenization.Ch01.Sec02.Lemma11

/-!
# Proposition 1.7: the homogenized matrix `ā` and the convergence of `a(□_m)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.3, Definition 1.2 and Proposition 1.7, (1.30). The modulus `ω`, the variance bound
(1.31) and (1.32) are in `Proposition17`; the results below use the coarse matrix `a(U)` of
Lemma 1.1, so they live in this separate file.

* `homogenizedMatrix P`: the matrix `ā` of Definition 1.2, `μ̄(p) = ½ p·āp`
  (`limitDirichletEnergy_eq_homogenizedMatrix`);
* `proposition_1_7`: (1.30), `E|a(□_m) - ā| ≤ C 3^{-dm/4} + C ω(⌈m/2⌉)` with `C` depending only on
  `d` and `Λ`, for the Frobenius norm of matrices.
-/

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-- **The homogenized matrix `ā`** of Definition 1.2. -/
def homogenizedMatrix (P : Measure (CoefficientField d Λ)) : Mat d :=
  polarizationMatrix (limitDirichletEnergy P)

theorem homogenizedMatrix_transpose {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (hΛ : 0 ≤ Λ) : (homogenizedMatrix P).transpose = homogenizedMatrix P :=
  polarizationMatrix_transpose (limitDirichletEnergy_parallelogram hP hΛ)

/-- `μ̄(p) = ½ p·āp`. -/
theorem limitDirichletEnergy_eq_homogenizedMatrix {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 0 ≤ Λ) (e : Vec d) :
    limitDirichletEnergy P e = (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e) :=
  eq_half_dot_polarizationMatrix (limitDirichletEnergy_parallelogram hP hΛ)
    (by positivity : (0 : ℝ) ≤ 1 / 2 * Λ) (fun x => by
      rw [abs_of_nonneg (limitDirichletEnergy_nonneg P x)]
      exact limitDirichletEnergy_le hP hΛ x) e

theorem measurable_coarseMatrix_apply (hΛ : 0 ≤ Λ) {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (i j : Fin d) : Measurable fun a : CoefficientField d Λ => coarseMatrix a U i j := by
  simp only [coarseMatrix, polarizationMatrix, Matrix.of_apply, polarization]
  exact measurable_const.mul (((measurable_dirichletEnergy hU hΛ _).sub
    (measurable_dirichletEnergy hU hΛ _)).div_const _)

theorem measurable_frobeniusNorm_coarseMatrix_sub (hΛ : 0 ≤ Λ) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) (A : Mat d) :
    Measurable fun a : CoefficientField d Λ => frobeniusNorm (coarseMatrix a U - A) := by
  unfold frobeniusNorm frobeniusSq
  refine Measurable.sqrt (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
  simp only [Matrix.sub_apply]
  exact ((measurable_coarseMatrix_apply hΛ hU i j).sub_const _).mul
    ((measurable_coarseMatrix_apply hΛ hU i j).sub_const _)

theorem dirichletEnergy_smul (a : CoefficientField d Λ) {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hU : volume U ≠ ⊤) (hΛ : 0 ≤ Λ) (c : ℝ) (e : Vec d) :
    dirichletEnergy a U (c • e) = c ^ 2 * dirichletEnergy a U e := by
  rw [dirichletEnergy_eq_coarseMatrix a hU0 hU hΛ, dirichletEnergy_eq_coarseMatrix a hU0 hU hΛ]
  simp only [dot_eq_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem limitDirichletEnergy_smul {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (hΛ : 0 ≤ Λ) (c : ℝ) (e : Vec d) :
    limitDirichletEnergy P (c • e) = c ^ 2 * limitDirichletEnergy P e := by
  rw [limitDirichletEnergy_eq_homogenizedMatrix hP hΛ, limitDirichletEnergy_eq_homogenizedMatrix hP hΛ]
  simp only [dot_eq_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- The entries of `a(U) - ā` from the deviations at `¼(eᵢ ± eⱼ)`. -/
theorem coarseMatrix_sub_homogenizedMatrix_apply {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤) (i j : Fin d) :
    (coarseMatrix a U - homogenizedMatrix P) i j =
      8 * (energyDeviation P U ((1 / 4 : ℝ) • (unitVector i + unitVector j)) a -
        energyDeviation P U ((1 / 4 : ℝ) • (unitVector i - unitVector j)) a) := by
  simp only [Matrix.sub_apply, coarseMatrix, homogenizedMatrix, polarizationMatrix, Matrix.of_apply,
    energyDeviation]
  rw [polarization_eq_quarter (dirichletEnergy_smul a hU0 hU hΛ),
    polarization_eq_quarter (limitDirichletEnergy_smul hP hΛ)]
  ring

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08 route-sweep ruling): in the proof of
Proposition 1.7, the printed route (Step 1, covariance of neighbouring subcubes: Hölder,
stationarity and (1.14), cov ≤ var[μ(□_n, p)] ≤ C) is replaced by: E[Y_k Y_l] ≤ B^2 from the
pointwise bound |Y_k| ≤ B = Λ|p|^2/2 (0 ≤ μ ≤ Λ|p|^2/2); the printed step is correct.

**Proposition 1.7**, (1.30): there is `C(d, Λ)` such that for every law satisfying
(0.10)–(0.11) and every `m`, `E|a(□_m) - ā| ≤ C 3^{-dm/4} + C ω(⌈m/2⌉)`, with
`⌈m/2⌉ = (m + 1)/2` and the Frobenius norm of matrices. -/
theorem proposition_1_7 [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ m : ℕ,
      Integrable (fun a => frobeniusNorm (coarseMatrix a (triadicCube d m) - homogenizedMatrix P))
        P ∧
      ∫ a, frobeniusNorm (coarseMatrix a (triadicCube d m) - homogenizedMatrix P) ∂P ≤
        C * (3 : ℝ) ^ (-((d : ℝ) * m) / 4) + C * omegaModulus P ((m + 1) / 2) := by
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = Real.sqrt (5 ^ d * Λ ^ 2 / 4) := ⟨_, rfl⟩
  have hS : 0 ≤ S := hSdef ▸ Real.sqrt_nonneg _
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (3 : ℝ) ^ ((d : ℝ) / 4) := ⟨_, rfl⟩
  have hK : 0 ≤ K := hKdef ▸ by positivity
  refine ⟨32 * (d : ℝ) ^ 2 * (S * K + 1), by positivity, fun P hP m => ?_⟩
  have := hP.1
  have hΛ : 0 ≤ Λ := by
    rcases isEmpty_or_nonempty (CoefficientField d Λ) with h | h
    · have h0 : P = 0 := Measure.eq_zero_of_isEmpty P
      have h1 := measure_univ (μ := P)
      rw [h0, Measure.coe_zero, Pi.zero_apply] at h1
      exact absurd h1 zero_ne_one
    · obtain ⟨a⟩ := h
      exact zero_le_one.trans (one_le_of_coefficientField a)
  have hnr : (m + 1) / 2 + m / 2 = m := by omega
  have hU0 : volume (triadicCube d m) ≠ 0 := volume_triadicCube_ne_zero d m
  have hUt : volume (triadicCube d m) ≠ ⊤ := volume_triadicCube_ne_top d m
  have hqp : ∀ i j : Fin d, (1 / 4 : ℝ) • (unitVector i + unitVector j) ∈ originBall d 1 :=
    fun i j => by simpa using mem_originBall_quarter i j 1 (by simp)
  have hqm : ∀ i j : Fin d, (1 / 4 : ℝ) • (unitVector i - unitVector j) ∈ originBall d 1 :=
    fun i j => by
      simpa [neg_one_smul, ← sub_eq_add_neg] using mem_originBall_quarter i j (-1) (by simp)
  have hDi : ∀ q, Integrable (fun a => |energyDeviation P (triadicCube d m) q a|) P := fun q =>
    ((integrable_dirichletEnergy_triadicCube hΛ m q).sub (integrable_const _)).abs
  have hterm : ∀ i j : Fin d, Integrable (fun a =>
      8 * |energyDeviation P (triadicCube d m) ((1 / 4 : ℝ) • (unitVector i + unitVector j)) a| +
      8 * |energyDeviation P (triadicCube d m) ((1 / 4 : ℝ) • (unitVector i - unitVector j)) a|)
      P := fun i j => ((hDi _).const_mul 8).add ((hDi _).const_mul 8)
  have hGi : Integrable (fun a => ∑ i, ∑ j,
      (8 * |energyDeviation P (triadicCube d m) ((1 / 4 : ℝ) • (unitVector i + unitVector j)) a| +
      8 * |energyDeviation P (triadicCube d m) ((1 / 4 : ℝ) • (unitVector i - unitVector j)) a|))
      P := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j
  have hpt : ∀ a, frobeniusNorm (coarseMatrix a (triadicCube d m) - homogenizedMatrix P) ≤
      ∑ i, ∑ j,
      (8 * |energyDeviation P (triadicCube d m) ((1 / 4 : ℝ) • (unitVector i + unitVector j)) a| +
      8 * |energyDeviation P (triadicCube d m) ((1 / 4 : ℝ) • (unitVector i - unitVector j)) a|) := by
    intro a
    refine (frobeniusNorm_le_sum_abs _).trans (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => ?_)
    rw [coarseMatrix_sub_homogenizedMatrix_apply hP hΛ a hU0 hUt, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have := abs_sub (energyDeviation P (triadicCube d m)
      ((1 / 4 : ℝ) • (unitVector i + unitVector j)) a)
      (energyDeviation P (triadicCube d m) ((1 / 4 : ℝ) • (unitVector i - unitVector j)) a)
    linarith
  have hmeas := measurable_frobeniusNorm_coarseMatrix_sub hΛ hUt (homogenizedMatrix P)
  have hint : Integrable (fun a => frobeniusNorm (coarseMatrix a (triadicCube d m) -
      homogenizedMatrix P)) P :=
    hGi.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ frobeniusNorm (coarseMatrix a (triadicCube d m) -
        homogenizedMatrix P) from Real.sqrt_nonneg _)]
      exact hpt a)
  refine ⟨hint, ?_⟩
  set ω := omegaModulus P ((m + 1) / 2)
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = S * (K * (3 : ℝ) ^ (-((d : ℝ) * m) / 4)) := ⟨_, rfl⟩
  have hω0 : 0 ≤ ω := omegaModulus_nonneg hP hΛ _
  have hD : ∀ q ∈ originBall d 1, ∫ a, |energyDeviation P (triadicCube d m) q a| ∂P ≤
      2 * T + 2 * ω := by
    intro q hq
    have h1 := integral_abs_sub_limitDirichletEnergy_le hP hΛ ((m + 1) / 2) (m / 2) hq
    have h2 := integral_sq_posPart_le hP hΛ ((m + 1) / 2) (m / 2) q
    rw [hnr] at h1 h2
    have hq1 := euclideanSq_le_one_of_mem_originBall hq
    have hB : ((1 / 2 : ℝ) * Λ * euclideanSq q) ^ 2 ≤ Λ ^ 2 / 4 := by
      have h0 : 0 ≤ (1 / 2 : ℝ) * Λ * euclideanSq q := by
        have := euclideanSq_nonneg q; positivity
      have h3 : (1 / 2 : ℝ) * Λ * euclideanSq q ≤ (1 / 2 : ℝ) * Λ := by nlinarith
      nlinarith
    have h3 : Real.sqrt (∫ a, (max (dirichletEnergy a (triadicCube d m) q -
        expectedDirichletEnergy P ((m + 1) / 2) q) 0) ^ 2 ∂P) ≤ T := by
      have h4 : 5 ^ d * ((1 / 2 : ℝ) * Λ * euclideanSq q) ^ 2 / ((3 : ℝ) ^ (m / 2)) ^ d ≤
          5 ^ d * Λ ^ 2 / 4 * (1 / ((3 : ℝ) ^ (m / 2)) ^ d) := by
        rw [div_eq_mul_one_div, mul_div_assoc]
        gcongr
      calc _ ≤ Real.sqrt (5 ^ d * Λ ^ 2 / 4 * (1 / ((3 : ℝ) ^ (m / 2)) ^ d)) :=
            Real.sqrt_le_sqrt (h2.trans h4)
        _ = S * Real.sqrt (1 / ((3 : ℝ) ^ (m / 2)) ^ d) := by
            rw [Real.sqrt_mul (by positivity), hSdef]
        _ ≤ T := by
            rw [hTdef, hKdef]
            exact mul_le_mul_of_nonneg_left (sqrt_inv_three_pow_le d m) hS
    unfold energyDeviation
    linarith
  calc ∫ a, frobeniusNorm (coarseMatrix a (triadicCube d m) - homogenizedMatrix P) ∂P
      ≤ ∫ a, ∑ i, ∑ j,
          (8 * |energyDeviation P (triadicCube d m) ((1 / 4 : ℝ) • (unitVector i + unitVector j)) a| +
          8 * |energyDeviation P (triadicCube d m) ((1 / 4 : ℝ) • (unitVector i - unitVector j)) a|)
          ∂P := integral_mono hint hGi hpt
    _ = ∑ i, ∑ j, (8 * ∫ a, |energyDeviation P (triadicCube d m)
          ((1 / 4 : ℝ) • (unitVector i + unitVector j)) a| ∂P +
          8 * ∫ a, |energyDeviation P (triadicCube d m)
            ((1 / 4 : ℝ) • (unitVector i - unitVector j)) a| ∂P) := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => hterm i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_add ((hDi _).const_mul 8) ((hDi _).const_mul 8), integral_const_mul,
          integral_const_mul]
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (32 * T + 32 * ω) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          have := hD _ (hqp i j)
          have := hD _ (hqm i j)
          linarith
    _ = (d : ℝ) ^ 2 * (32 * T + 32 * ω) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ 32 * (d : ℝ) ^ 2 * (S * K + 1) * (3 : ℝ) ^ (-((d : ℝ) * m) / 4) +
          32 * (d : ℝ) ^ 2 * (S * K + 1) * ω := by
        have h3m : 0 ≤ (3 : ℝ) ^ (-((d : ℝ) * m) / 4) := by positivity
        have hd2 : 0 ≤ (d : ℝ) ^ 2 := sq_nonneg _
        have key : 32 * (d : ℝ) ^ 2 * (S * K + 1) * (3 : ℝ) ^ (-((d : ℝ) * m) / 4) +
            32 * (d : ℝ) ^ 2 * (S * K + 1) * ω - (d : ℝ) ^ 2 * (32 * T + 32 * ω) =
            32 * ((d : ℝ) ^ 2 * (3 : ℝ) ^ (-((d : ℝ) * m) / 4)) + 32 * ((d : ℝ) ^ 2 * S * K * ω) := by
          rw [hTdef]; ring
        have e1 : 0 ≤ (d : ℝ) ^ 2 * (3 : ℝ) ^ (-((d : ℝ) * m) / 4) := mul_nonneg hd2 h3m
        have e2 : 0 ≤ (d : ℝ) ^ 2 * S * K * ω :=
          mul_nonneg (mul_nonneg (mul_nonneg hd2 hS) hK) hω0
        linarith

end QSH
