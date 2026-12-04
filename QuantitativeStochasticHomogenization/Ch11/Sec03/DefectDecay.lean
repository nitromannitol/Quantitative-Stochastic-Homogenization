import QuantitativeStochasticHomogenization.Ch11.Sec03.Lemma117
import QuantitativeStochasticHomogenization.Ch11.Sec03.DefectIteration
import QuantitativeStochasticHomogenization.Ch11.Sec03.DefectSequence
import QuantitativeStochasticHomogenization.Ch11.Sec03.TauStarScales
import QuantitativeStochasticHomogenization.Ch11.Sec03.CoarseLagrangianScales

/-!
# Decay of the expected duality defect and Cauchy property of the gradients

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, proof of Proposition 11.8, Step 2: the expected duality defect
`Fₙ(p) = E J(□ₙ, p, D L̄ₙ(p))` decays like `3^{-nα}`, and the gradients `D L̄ₙ(p)` form a
Cauchy sequence.

* `exists_integral_dualityDefect_le_and_euclideanNorm_gradient_sub_le`: there are `α ∈ (0, 1/2]`
  and `C` depending only on `Λ` such that `Fₙ(p) ≤ C (K + |p|)² 3^{-nα}` and
  `|D L̄ₘ(p) - D L̄ₙ(p)| ≤ C (K + |p|) 3^{-nα/2}` for `n ≤ m`.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ}

private lemma three_rpow_neg_mul_div_two_eq_pow (k : ℕ) (α : ℝ) :
    (3 : ℝ) ^ (-((k : ℝ) * α / 2)) = ((3 : ℝ) ^ (-(α / 2))) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private lemma three_rpow_neg_mul_sq (k : ℕ) (α : ℝ) :
    ((3 : ℝ) ^ (-((k : ℝ) * α / 2))) ^ 2 = (3 : ℝ) ^ (-((k : ℝ) * α)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  push_cast
  ring

/-- **Proposition 11.8, Step 2.** There are `α ∈ (0, 1/2]` and `C`, depending only on `Λ`, such
that for all `K ≥ 1`, laws `P` and `p`, the expected duality defects
`Fₙ(p) = E J(□ₙ, p, D L̄ₙ(p))` satisfy `Fₙ(p) ≤ C (K + |p|)² 3^{-nα}`, and the gradients satisfy
`|D L̄ₘ(p) - D L̄ₙ(p)| ≤ C (K + |p|) 3^{-nα/2}` for `n ≤ m`. -/
theorem exists_integral_dualityDefect_le_and_euclideanNorm_gradient_sub_le [NeZero d] (Λ : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ p : Vec d,
        (∀ n : ℕ, ∫ L, L.dualityDefect (triadicCube d n) p
            (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P ≤
          C * (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α))) ∧
        ∀ n m : ℕ, n ≤ m →
          euclideanNorm (gradient (coarseLagrangian P (triadicCube d m)) p -
              gradient (coarseLagrangian P (triadicCube d n)) p) ≤
            C * (K + euclideanNorm p) * (3 : ℝ) ^ (-((n : ℝ) * α / 2)) := by
  obtain ⟨κ, hκ, h7⟩ := lemma_11_7 (d := d)
  obtain ⟨C₇, hC₇, h7Λ⟩ := h7 Λ
  have hC₀ : 0 ≤ max C₇ (|Λ| + 1) := le_max_of_le_left hC₇
  obtain ⟨α, C', hα, hα2, hC', hmain⟩ :=
    exists_le_mul_three_rpow_of_le_weighted_sum hκ hC₀
  set r : ℝ := (3 : ℝ) ^ (-(α / 2)) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set B : ℝ := Λ ^ 2 * Real.sqrt (2 * C') with hB
  have hB0 : 0 ≤ B := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨α, max C' (B / (1 - r)), hα, hα2,
    le_max_of_le_left hC', fun K hK P hP p => ?_⟩
  have hKp : 0 ≤ K + euclideanNorm p := by linarith [euclideanNorm_nonneg p]
  have hA : 0 ≤ (K + euclideanNorm p) ^ 2 := sq_nonneg _
  have hF : ∀ n : ℕ, 0 ≤ ∫ L, L.dualityDefect (triadicCube d n) p
      (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P := fun n =>
    integral_nonneg fun L => Lagrangian.dualityDefect_triadicCube_nonneg L n p _
  have hT : ∀ n : ℕ, 0 ≤ tauStar P n (gradient (coarseLagrangian P (triadicCube d n)) p) +
      tau P n p := fun n => add_nonneg (tauStar_nonneg hP _ _) (tau_nonneg hP _ _)
  have hFT : ∀ n : ℕ, tauStar P n (gradient (coarseLagrangian P (triadicCube d n)) p) +
      tau P n p ≤ (∫ L, L.dualityDefect (triadicCube d n) p
          (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P) -
        ∫ L, L.dualityDefect (triadicCube d (n + 1)) p
          (gradient (coarseLagrangian P (triadicCube d (n + 1))) p) ∂P := fun n => by
    rw [add_comm]
    exact tau_add_tauStar_le_integral_dualityDefect_sub hP n p
  have hF0 : (∫ L, L.dualityDefect (triadicCube d 0) p
      (gradient (coarseLagrangian P (triadicCube d 0)) p) ∂P) ≤
      max C₇ (|Λ| + 1) * (K + euclideanNorm p) ^ 2 :=
    (integral_dualityDefect_zero_le hP (by linarith) p).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hA)
  have h : ∀ n : ℕ, (∫ L, L.dualityDefect (triadicCube d n) p
      (gradient (coarseLagrangian P (triadicCube d n)) p) ∂P) ≤
      max C₇ (|Λ| + 1) * ((K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-(κ * n)) +
        ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
          (tauStar P m (gradient (coarseLagrangian P (triadicCube d m)) p) +
            tau P m p)) := fun n =>
    ((h7Λ K hK P hP p n).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg (by positivity)
          (Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (hT m))))
  have hdecay := hmain ((K + euclideanNorm p) ^ 2) _ _ hA hF hT hFT hF0 h
  refine ⟨fun n => (hdecay n).trans ?_, fun n m hnm => ?_⟩
  · have : 0 ≤ (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α)) := by positivity
    calc _ = C' * ((K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α))) := by ring
      _ ≤ max C' (B / (1 - r)) * ((K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((n : ℝ) * α))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ = _ := by ring
  · have hstep : ∀ k : ℕ, euclideanNorm (gradient (coarseLagrangian P (triadicCube d (k + 1))) p -
        gradient (coarseLagrangian P (triadicCube d k)) p) ≤
        B * (K + euclideanNorm p) * r ^ k := fun k => by
      have h1 := euclideanSq_gradient_coarseLagrangian_succ_sub_le hP k p
      have h2 : tauStar P k (gradient (coarseLagrangian P (triadicCube d k)) p) ≤
          C' * (K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-((k : ℝ) * α)) := by
        have := hFT k
        have := hT k
        have := hF (k + 1)
        have := tau_nonneg hP k p
        have := hdecay k
        linarith
      have h3 : 0 ≤ 2 * Λ ^ 4 := by positivity
      have h4 := h1.trans (mul_le_mul_of_nonneg_left h2 h3)
      rw [euclideanNorm, Real.sqrt_le_iff]
      refine ⟨by positivity, h4.trans (le_of_eq ?_)⟩
      rw [← three_rpow_neg_mul_sq k α, three_rpow_neg_mul_div_two_eq_pow k α]
      have hB2 : B ^ 2 = Λ ^ 4 * (2 * C') := by
        rw [hB, mul_pow, ← pow_mul, Real.sq_sqrt (by positivity)]
      have hexp : (B * (K + euclideanNorm p) * r ^ k) ^ 2 =
          B ^ 2 * (K + euclideanNorm p) ^ 2 * (r ^ k) ^ 2 := by ring
      rw [hexp, hB2]
      ring
    calc _ ≤ ∑ i ∈ Finset.Ico n m, euclideanNorm
          (gradient (coarseLagrangian P (triadicCube d (i + 1))) p -
            gradient (coarseLagrangian P (triadicCube d i)) p) :=
          euclideanNorm_sub_le_sum_Ico
            (fun k => gradient (coarseLagrangian P (triadicCube d k)) p) hnm
      _ ≤ ∑ i ∈ Finset.Ico n m, B * (K + euclideanNorm p) * r ^ i :=
          Finset.sum_le_sum fun i _ => hstep i
      _ = B * (K + euclideanNorm p) * ∑ i ∈ Finset.Ico n m, r ^ i := by rw [Finset.mul_sum]
      _ ≤ B * (K + euclideanNorm p) * (r ^ n / (1 - r)) :=
          mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0.le hr1)
            (mul_nonneg hB0 hKp)
      _ = B / (1 - r) * (K + euclideanNorm p) * r ^ n := by ring
      _ ≤ max C' (B / (1 - r)) * (K + euclideanNorm p) * r ^ n := by
          gcongr
          exact le_max_right _ _
      _ = _ := by rw [hr, three_rpow_neg_mul_div_two_eq_pow]

end QSH
