import QuantitativeStochasticHomogenization.Ch01.Sec04.SubcubeAveragesCore
import QuantitativeStochasticHomogenization.Ch01.Sec04.TriadicChildren
import QuantitativeStochasticHomogenization.Ch03.Sec04.FrobeniusNorm
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg

/-!
# Matrix and average bounds for Proposition 1.10

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.4: elementary bounds used in the proof of Proposition 1.10 (`Proposition110`) and of
Lemma 1.13: entries of `A eⱼ`, `|Mv|² ≤ |M|²|v|²`, the monotonicity and linearity of averages,
`|x - y|² ≤ 2|x|² + 2|y|²`, and the subcube mean of the trivial partition.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

theorem mulVec_unitVector_apply_entry (A : Mat d) (i j : Fin d) :
    A.mulVec (unitVector j) i = A i j := by
  simp [Matrix.mulVec, dotProduct, unitVector, Pi.single_apply]

theorem euclideanSq_mulVec_le_frobeniusSq (M : Mat d) (v : Vec d) :
    euclideanSq (M.mulVec v) ≤ frobeniusSq M * euclideanSq v := by
  unfold euclideanSq dot frobeniusSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) v
  simp only [Matrix.mulVec, dotProduct]
  simpa only [pow_two] using h

theorem abs_dot_mulVec_le_frobeniusNorm (M : Mat d) (v : Vec d) :
    |dot v (M.mulVec v)| ≤ frobeniusNorm M * euclideanSq v := by
  have h1 : dot v (M.mulVec v) ^ 2 ≤ euclideanSq v * euclideanSq (M.mulVec v) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (M.mulVec v)
    simpa only [euclideanSq, dot, pow_two] using this
  have h2 := euclideanSq_mulVec_le_frobeniusSq M v
  have hF : frobeniusNorm M ^ 2 = frobeniusSq M := Real.sq_sqrt (frobeniusSq_nonneg M)
  have hv := euclideanSq_nonneg v
  have h3 : dot v (M.mulVec v) ^ 2 ≤ (frobeniusNorm M * euclideanSq v) ^ 2 := by
    calc dot v (M.mulVec v) ^ 2 ≤ euclideanSq v * euclideanSq (M.mulVec v) := h1
      _ ≤ euclideanSq v * (frobeniusSq M * euclideanSq v) := mul_le_mul_of_nonneg_left h2 hv
      _ = (frobeniusNorm M * euclideanSq v) ^ 2 := by rw [← hF]; ring
  have hf0 : 0 ≤ frobeniusNorm M := Real.sqrt_nonneg _
  have := Real.abs_le_sqrt h3
  rwa [Real.sqrt_sq (mul_nonneg hf0 hv)] at this

theorem dot_sub_right' (v x y : Vec d) : dot v (x - y) = dot v x - dot v y := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-! ## Averages -/

theorem setAverage_mono_of_integrableOn {U : Set (Vec d)} {f h : Vec d → ℝ}
    (hf : IntegrableOn f U) (hh : IntegrableOn h U) (hfh : ∀ x, f x ≤ h x) :
    ⨍ x in U, f x ≤ ⨍ x in U, h x := by
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono hf hh hfh) (inv_nonneg.mpr measureReal_nonneg)

theorem setAverage_mul_add_const {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤)
    {A : Vec d → ℝ} (hA : IntegrableOn A U) (c₁ c₂ : ℝ) :
    ⨍ x in U, (c₁ * A x + c₂) = c₁ * (⨍ x in U, A x) + c₂ := by
  rw [setAverage_add_of_integrableOn (hA.const_mul c₁) (integrableOn_const hU),
    setAverage_const hU0 hU]
  congr 1
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul]
  ring

theorem setAverage_sub_const_of_integrableOn {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hU : volume U ≠ ⊤) {f : Vec d → ℝ} (hf : IntegrableOn f U) (c : ℝ) :
    ⨍ x in U, (f x - c) = (⨍ x in U, f x) - c := by
  have h := setAverage_mul_add_const hU0 hU hf 1 (-c)
  simp only [one_mul, ← sub_eq_add_neg] at h
  exact h

theorem euclideanSq_sub_le_two_mul_add (x y : Vec d) :
    euclideanSq (x - y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i + y i)]

theorem subcubeMean_partitionCube_of_eq_zero (m : ℕ) (F : Set (Vec d) → ℝ) :
    ∀ r, r = 0 → subcubeMean r (fun k => F (partitionCube m r k)) = F (triadicCube d m) := by
  rintro r rfl
  simp only [subcubeMean, partitionCube_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, pow_zero, one_pow, one_smul]
  norm_num

end QSH
