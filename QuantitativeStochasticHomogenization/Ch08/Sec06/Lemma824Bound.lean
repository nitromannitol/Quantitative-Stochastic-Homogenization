import QuantitativeStochasticHomogenization.Ch08.Sec06.CorrectorHeatAverage
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma824Identity
import QuantitativeStochasticHomogenization.Ch08.Sec06.HomogenizedHeatKernelUniform

/-!
# Section 8.6, Lemma 8.24: the pointwise form of the bound (8.84)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 8.24, the bound (8.84) (AKM.txt 20925-20957). The print bounds the fields

`F_i(t, x, y) = ∑_{j,k} ∂_{x_j}∂_{x_k}P̄(t, x - y) (S̃_{e_k,ij}(t, x, y) - a_{ij}(x) φ̃_{e_k}(t, x, y))`,
`f(t, x, y) = ∂ₜ(∑_k φ̃_{e_k}(t, x, y) ∂_{x_k}P̄(t, x - y))`

with "the last three displays": the `L²` bounds on `S̃`, `φ̃`, `∂ₜφ̃` (step 1, the file
`CorrectorHeatAverage.lean`) and the Gaussian bound on the derivatives of `P̄` (AKM.txt
20942-20953):
`max_{k ∈ {1,2,3}} t^k |∇^kP̄(t, x − y)|² exp(α|x − y|²/(2t)) ⩽ C t^{-d} exp(−(Λ⁻¹ − α)|x − y|²/(4t))`.

This file proves:

* `HomogenizedKernelWeightedBound d Λ α`: that display, coordinatewise, with the constant `C`
  chosen before the matrix (uniform over the symmetric `A` with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²`), the form
  in which (8.84) uses it (its constant does not depend on `ā`). The proved display
  `exists_derivatives_homogenizedHeatKernel_weighted_sq_le` chooses `C` after `A`; the uniform
  form is `homogenizedKernelWeightedBound`, from
  `exists_derivatives_homogenizedHeatKernel_weighted_sq_le_uniform`.
* `homogenizedSlopeTimeDeriv_eq_sum`: `∂ₜ∂_kP̄ = ∑_{i,j} ā_{ij} ∂_i∂_j∂_kP̄` (the derivative of
  the heat equation (8.46) in `x_k`; Filled gap: the print uses `|∂ₜ∇P̄| ≤ C|∇³P̄|` silently), by
  the explicit formulas of `∂ₜ∂_kP̄` and of `∂_i∂_j∂_kP̄`.
* `flux_sq_mul_le`, `source_sq_mul_le`: the algebra of the two fields against the weight, by the
  Cauchy–Schwarz inequality on the finite sums and `|a_{ij}|, |ā_{ij}| ≤ Λ`.
* `greenExpansion_weighted_sq_le`: the pointwise bound of the integrand of (8.84),
  `((|F| + t^{1/2}|f|) exp(α|x - y|²/(4t)))² ≤ V(x) (C t⁻² ∑ (S̃² + φ̃²) + C ∑_k (∂ₜ(φ_{e_k} ∗ Φ(t, ·))(y))²)`
  with `V(x) = C₀ t^{-d} exp(−(Λ⁻¹ − α)|x − y|²/(4t))`.
-/

open MeasureTheory Set Filter
open scoped Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The display on the derivatives of `P̄`, uniform in the matrix -/

/-- **The Gaussian bound on the derivatives of `P̄` with a constant uniform in the matrix**
(AKM.txt 20942-20953, coordinatewise): there is `C(α, d, Λ)` such that for every symmetric `A`
with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²`, `t > 0`, `x` and `i, j, k`,
`t^m |∂^mP̄(t, x)|² exp(α|x|²/(2t)) ⩽ C t^{-d} exp(−(Λ⁻¹ − α)|x|²/(4t))`, `m = 1, 2, 3`. -/
def HomogenizedKernelWeightedBound (d : ℕ) (Λ α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i j k : Fin d,
      t * coordinateDerivative i (homogenizedHeatKernel A t) x ^ 2 *
          Real.exp (α * euclideanSq x / (2 * t)) ≤
        C * t ^ (-(d : ℝ)) * Real.exp (-((Λ⁻¹ - α) * euclideanSq x) / (4 * t)) ∧
      t ^ 2 * coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) x ^ 2 *
          Real.exp (α * euclideanSq x / (2 * t)) ≤
        C * t ^ (-(d : ℝ)) * Real.exp (-((Λ⁻¹ - α) * euclideanSq x) / (4 * t)) ∧
      t ^ 3 * coordinateDerivative i (coordinateDerivative j
            (coordinateDerivative k (homogenizedHeatKernel A t))) x ^ 2 *
          Real.exp (α * euclideanSq x / (2 * t)) ≤
        C * t ^ (-(d : ℝ)) * Real.exp (-((Λ⁻¹ - α) * euclideanSq x) / (4 * t))

/-- The display on the derivatives of `P̄` holds with `C(α, d, Λ)` uniform in the matrix. -/
theorem homogenizedKernelWeightedBound {Λ α : ℝ} (hα : α ∈ Ico (0 : ℝ) Λ⁻¹) :
    HomogenizedKernelWeightedBound d Λ α :=
  exists_derivatives_homogenizedHeatKernel_weighted_sq_le_uniform hα

/-! ## `∂ₜ∂_kP̄ = ∑_{i,j} ā_{ij} ∂_i∂_j∂_kP̄` -/

/-- **The heat equation differentiated in `x_k`**: `∂ₜ∂_kP̄ = ∑_{i,j} A_{ij} ∂_i∂_j∂_kP̄` for a
symmetric invertible `A`. -/
theorem homogenizedSlopeTimeDeriv_eq_sum {A : Mat d} (hsymm : A.transpose = A)
    (hdet : IsUnit A.det) (t : ℝ) (w : Vec d) (k : Fin d) :
    homogenizedSlopeTimeDeriv A t w k = ∑ i, ∑ j, A i j * coordinateDerivative i
      (coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t))) w := by
  unfold homogenizedSlopeTimeDeriv
  simp only [coordinateDerivative_three_homogenizedHeatKernel hsymm]
  have S1 := sum_mul_inv_mulVec_eq hdet w
  have S4 := sum_mul_inv_apply_eq hsymm hdet
  have hAM : ∀ i l, ∑ j, A i j * A⁻¹ j l = if i = l then 1 else 0 := fun i l => by
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv A hdet) i) l
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  have hsym : ∀ i j, A i j = A j i := fun i j => by
    have h := congrFun (congrFun hsymm i) j
    rw [Matrix.transpose_apply] at h
    exact h.symm
  set b := A⁻¹ *ᵥ w with hb
  set M := A⁻¹ with hM
  set P := homogenizedHeatKernel A t w with hP
  have S2 : ∑ i, ∑ j, A i j * (b i * M j k) = b k := by
    have e : ∀ i, ∑ j, A i j * (b i * M j k) = b i * ∑ j, A i j * M j k := fun i => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e, hAM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have S3 : ∑ i, ∑ j, A i j * (b j * M i k) = b k := by
    rw [Finset.sum_comm]
    have e : ∀ j, ∑ i, A i j * (b j * M i k) = b j * ∑ i, A j i * M i k := fun j => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hsym i j]; ring
    simp only [e, hAM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have e : ∀ i j, A i j * (P * (-(b i * b j * b k) / (8 * t ^ 3) +
      (b i * M j k + b j * M i k + b k * M i j) / (4 * t ^ 2))) =
      -(P * b k) / (8 * t ^ 3) * (A i j * (b i * b j)) + P / (4 * t ^ 2) * (A i j * (b i * M j k)) +
        P / (4 * t ^ 2) * (A i j * (b j * M i k)) + P * b k / (4 * t ^ 2) * (A i j * M i j) :=
    fun i j => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, S1, S2, S3, S4]
  ring

/-! ## The algebra of the two fields -/

/-- `(∑_{j,k} u_{jk})² ≤ d² ∑_{j,k} u_{jk}²`. -/
theorem sq_sum_sum_le (u : Fin d → Fin d → ℝ) :
    (∑ j, ∑ k, u j k) ^ 2 ≤ (d : ℝ) ^ 2 * ∑ j, ∑ k, u j k ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ∑ k, u j k)
  have h2 : ∀ j, (∑ k, u j k) ^ 2 ≤ (d : ℝ) * ∑ k, u j k ^ 2 := fun j => by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => u j k)
    simpa only [Finset.card_univ, Fintype.card_fin] using this
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  calc (∑ j, ∑ k, u j k) ^ 2 ≤ (d : ℝ) * ∑ j, (∑ k, u j k) ^ 2 := h1
    _ ≤ (d : ℝ) * ∑ j, (d : ℝ) * ∑ k, u j k ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h2 j) (Nat.cast_nonneg d)
    _ = (d : ℝ) ^ 2 * ∑ j, ∑ k, u j k ^ 2 := by rw [← Finset.mul_sum]; ring

/-- **The field `F` against the weight**: if `t² D_{jk}² E ≤ V` and `|A_{ij}| ≤ L`, then
`∑_i (∑_{j,k} D_{jk}(σ_{kij} - A_{ij} p_k))² E ≤ 2d²(1 + L²)(V/t²) ∑_{i,j,k} (σ_{kij}² + p_k²)`. -/
theorem flux_sq_mul_le {D2 : Fin d → Fin d → ℝ} {σ : Fin d → Fin d → Fin d → ℝ}
    {A : Fin d → Fin d → ℝ} {p : Fin d → ℝ} {E V t L : ℝ} (hE : 0 ≤ E) (ht : 0 < t)
    (hA : ∀ i j, |A i j| ≤ L) (hD2 : ∀ j k, t ^ 2 * D2 j k ^ 2 * E ≤ V) :
    (∑ i, (∑ j, ∑ k, D2 j k * (σ k i j - A i j * p k)) ^ 2) * E ≤
      2 * (d : ℝ) ^ 2 * (1 + L ^ 2) * (V / t ^ 2) * ∑ i, ∑ j, ∑ k, (σ k i j ^ 2 + p k ^ 2) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have hterm : ∀ i j k, (D2 j k * (σ k i j - A i j * p k)) ^ 2 * E ≤
      V / t ^ 2 * (2 * (1 + L ^ 2) * (σ k i j ^ 2 + p k ^ 2)) := fun i j k => by
    have h1 : D2 j k ^ 2 * E ≤ V / t ^ 2 := by
      rw [le_div_iff₀ ht2]
      nlinarith [hD2 j k]
    have hA2 : A i j ^ 2 ≤ L ^ 2 := by
      have h := hA i j
      nlinarith [abs_nonneg (A i j), sq_abs (A i j)]
    have hAp : (A i j * p k) ^ 2 ≤ L ^ 2 * p k ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hA2 (sq_nonneg _)
    have h2 : (σ k i j - A i j * p k) ^ 2 ≤ 2 * (1 + L ^ 2) * (σ k i j ^ 2 + p k ^ 2) := by
      nlinarith [sq_nonneg (σ k i j + A i j * p k), sq_nonneg (σ k i j), sq_nonneg (p k),
        sq_nonneg L, mul_nonneg (sq_nonneg L) (sq_nonneg (σ k i j))]
    have h3 : 0 ≤ D2 j k ^ 2 * E := mul_nonneg (sq_nonneg _) hE
    calc (D2 j k * (σ k i j - A i j * p k)) ^ 2 * E
        = (D2 j k ^ 2 * E) * (σ k i j - A i j * p k) ^ 2 := by ring
      _ ≤ (V / t ^ 2) * (2 * (1 + L ^ 2) * (σ k i j ^ 2 + p k ^ 2)) :=
          mul_le_mul h1 h2 (sq_nonneg _) (h3.trans h1)
  calc (∑ i, (∑ j, ∑ k, D2 j k * (σ k i j - A i j * p k)) ^ 2) * E
      = ∑ i, (∑ j, ∑ k, D2 j k * (σ k i j - A i j * p k)) ^ 2 * E := Finset.sum_mul _ _ _
    _ ≤ ∑ i, ((d : ℝ) ^ 2 * ∑ j, ∑ k, (D2 j k * (σ k i j - A i j * p k)) ^ 2) * E :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sq_sum_sum_le _) hE
    _ = ∑ i, (d : ℝ) ^ 2 * ∑ j, ∑ k, (D2 j k * (σ k i j - A i j * p k)) ^ 2 * E := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ i, (d : ℝ) ^ 2 * ∑ j, ∑ k, V / t ^ 2 * (2 * (1 + L ^ 2) * (σ k i j ^ 2 + p k ^ 2)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm i j k) (by positivity)
    _ = 2 * (d : ℝ) ^ 2 * (1 + L ^ 2) * (V / t ^ 2) * ∑ i, ∑ j, ∑ k, (σ k i j ^ 2 + p k ^ 2) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => by ring

/-- **The field `f` against the weight**: if `T_k = ∑_{i,j} A_{ij} D³_{ijk}`, `|A_{ij}| ≤ L`,
`t D¹_k² E ≤ V` and `t³ D³_{ijk}² E ≤ V`, then
`t (∑_k (-h_k D¹_k + p_k T_k))² E ≤ 2d ∑_k (V h_k² + d⁴ L² (V/t²) p_k²)`. -/
theorem source_sq_mul_le {D1 h p T : Fin d → ℝ} {D3 : Fin d → Fin d → Fin d → ℝ}
    {A : Fin d → Fin d → ℝ} {E V t L : ℝ} (hE : 0 ≤ E) (ht : 0 < t)
    (hA : ∀ i j, |A i j| ≤ L) (hT : ∀ k, T k = ∑ i, ∑ j, A i j * D3 i j k)
    (hD1 : ∀ k, t * D1 k ^ 2 * E ≤ V) (hD3 : ∀ i j k, t ^ 3 * D3 i j k ^ 2 * E ≤ V) :
    t * (∑ k, (-h k * D1 k + p k * T k)) ^ 2 * E ≤
      2 * d * ∑ k, (V * h k ^ 2 + (d : ℝ) ^ 4 * L ^ 2 * (V / t ^ 2) * p k ^ 2) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have htE : 0 ≤ t * E := mul_nonneg ht.le hE
  have hTk : ∀ k, t * T k ^ 2 * E ≤ (d : ℝ) ^ 4 * L ^ 2 * (V / t ^ 2) := fun k => by
    rw [hT k]
    have h2 : ∀ i j, t * (A i j * D3 i j k) ^ 2 * E ≤ L ^ 2 * (V / t ^ 2) := fun i j => by
      have hA2 : A i j ^ 2 ≤ L ^ 2 := by
        have h := hA i j
        nlinarith [abs_nonneg (A i j), sq_abs (A i j)]
      have h3 : t * D3 i j k ^ 2 * E ≤ V / t ^ 2 := by
        rw [le_div_iff₀ ht2]
        nlinarith [hD3 i j k]
      have h4 : 0 ≤ t * D3 i j k ^ 2 * E := mul_nonneg (mul_nonneg ht.le (sq_nonneg _)) hE
      calc t * (A i j * D3 i j k) ^ 2 * E = A i j ^ 2 * (t * D3 i j k ^ 2 * E) := by ring
        _ ≤ L ^ 2 * (V / t ^ 2) := mul_le_mul hA2 h3 h4 (sq_nonneg _)
    calc t * (∑ i, ∑ j, A i j * D3 i j k) ^ 2 * E
        = (t * E) * (∑ i, ∑ j, A i j * D3 i j k) ^ 2 := by ring
      _ ≤ (t * E) * ((d : ℝ) ^ 2 * ∑ i, ∑ j, (A i j * D3 i j k) ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_sum_sum_le _) htE
      _ = (d : ℝ) ^ 2 * ∑ i, ∑ j, t * (A i j * D3 i j k) ^ 2 * E := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ (d : ℝ) ^ 2 * ∑ _i : Fin d, ∑ _j : Fin d, L ^ 2 * (V / t ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h2 i j) (by positivity)
      _ = (d : ℝ) ^ 4 * L ^ 2 * (V / t ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hX : ∀ k, t * (-h k * D1 k + p k * T k) ^ 2 * E ≤
      2 * (V * h k ^ 2 + (d : ℝ) ^ 4 * L ^ 2 * (V / t ^ 2) * p k ^ 2) := fun k => by
    have hsq : (-h k * D1 k + p k * T k) ^ 2 ≤ 2 * (h k ^ 2 * D1 k ^ 2) + 2 * (p k ^ 2 * T k ^ 2) := by
      nlinarith [sq_nonneg (-h k * D1 k - p k * T k)]
    have e1 : t * (-h k * D1 k + p k * T k) ^ 2 * E ≤
        2 * (h k ^ 2 * (t * D1 k ^ 2 * E)) + 2 * (p k ^ 2 * (t * T k ^ 2 * E)) :=
      calc t * (-h k * D1 k + p k * T k) ^ 2 * E = (t * E) * (-h k * D1 k + p k * T k) ^ 2 := by
            ring
        _ ≤ (t * E) * (2 * (h k ^ 2 * D1 k ^ 2) + 2 * (p k ^ 2 * T k ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq htE
        _ = _ := by ring
    have e2 := mul_le_mul_of_nonneg_left (hD1 k) (sq_nonneg (h k))
    have e3 := mul_le_mul_of_nonneg_left (hTk k) (sq_nonneg (p k))
    nlinarith [e1, e2, e3]
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun k => -h k * D1 k + p k * T k)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  calc t * (∑ k, (-h k * D1 k + p k * T k)) ^ 2 * E
      = (t * E) * (∑ k, (-h k * D1 k + p k * T k)) ^ 2 := by ring
    _ ≤ (t * E) * ((d : ℝ) * ∑ k, (-h k * D1 k + p k * T k) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 htE
    _ = (d : ℝ) * ∑ k, t * (-h k * D1 k + p k * T k) ^ 2 * E := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ (d : ℝ) * ∑ k, 2 * (V * h k ^ 2 + (d : ℝ) ^ 4 * L ^ 2 * (V / t ^ 2) * p k ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hX k) (Nat.cast_nonneg d)
    _ = _ := by
        rw [← Finset.mul_sum]
        ring

/-! ## The pointwise bound of the integrand of (8.84) -/

/-- `exp(u/(4t))² = exp(u/(2t))`. -/
theorem exp_div_four_sq (u t : ℝ) :
    Real.exp (u / (4 * t)) ^ 2 = Real.exp (u / (2 * t)) := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- **The integrand of (8.84), pointwise.** For `t > 0`, with
`V(x) = C₀ t^{-d} exp(−(Λ⁻¹ − α)|x - y|²/(4t))` and the derivative bounds of `P̄` at `x - y`
(`HomogenizedKernelWeightedBound`, constant `C₀`), `|a_{ij}|, |ā_{ij}| ≤ L`, and heat averages of
the correctors at every time,
`((|F| + t^{1/2}|f|) exp(α|x - y|²/(4t)))² ≤
  4d²(1 + L²)(V/t²) ∑_{i,j,k} (S̃_{e_k,ij}² + φ̃_{e_k}²) + 4d ∑_k (V h_k² + d⁴L²(V/t²) φ̃_{e_k}²)`,
where `h_k = ∂ₜ(φ_{e_k} ∗ Φ(t, ·))(y)`. -/
theorem greenExpansion_weighted_sq_le {Λ L : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}
    (hsymm : aBar.transpose = aBar) (hdet : IsUnit aBar.det)
    (haBar : ∀ i j, |aBar i j| ≤ L) (ha : ∀ x i j, |a x i j| ≤ L)
    {φ : Vec d → Vec d → ℝ} {S : Vec d → Vec d → Mat d} {y : Vec d}
    (hφ : ∀ k : Fin d, ∀ s : ℝ, 0 < s → HasHeatAverage (φ (unitVector k)) s y)
    {α β C₀ t : ℝ} (ht : 0 < t) (x : Vec d)
    (hG : ∀ i j k : Fin d,
      t * coordinateDerivative i (homogenizedHeatKernel aBar t) (x - y) ^ 2 *
          Real.exp (α * euclideanSq (x - y) / (2 * t)) ≤
        C₀ * t ^ (-(d : ℝ)) * Real.exp (-(β * euclideanSq (x - y)) / (4 * t)) ∧
      t ^ 2 * coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel aBar t))
          (x - y) ^ 2 * Real.exp (α * euclideanSq (x - y) / (2 * t)) ≤
        C₀ * t ^ (-(d : ℝ)) * Real.exp (-(β * euclideanSq (x - y)) / (4 * t)) ∧
      t ^ 3 * coordinateDerivative i (coordinateDerivative j
            (coordinateDerivative k (homogenizedHeatKernel aBar t))) (x - y) ^ 2 *
          Real.exp (α * euclideanSq (x - y) / (2 * t)) ≤
        C₀ * t ^ (-(d : ℝ)) * Real.exp (-(β * euclideanSq (x - y)) / (4 * t))) :
    ((euclideanNorm (greenExpansionFlux a aBar φ S t x y) +
        Real.sqrt t * |greenExpansionSource aBar φ t x y|) *
        Real.exp (α * euclideanSq (x - y) / (4 * t))) ^ 2 ≤
      4 * (d : ℝ) ^ 2 * (1 + L ^ 2) *
          (C₀ * t ^ (-(d : ℝ)) * Real.exp (-(β * euclideanSq (x - y)) / (4 * t)) / t ^ 2) *
          ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
            ((S (unitVector k) x i j - ⨍ w in ball y (Real.sqrt t), S (unitVector k) w i j) ^ 2 +
              (φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y) ^ 2) +
        4 * d * ∑ k : Fin d,
          (C₀ * t ^ (-(d : ℝ)) * Real.exp (-(β * euclideanSq (x - y)) / (4 * t)) *
              heatAverageTimeDeriv (φ (unitVector k)) t y ^ 2 +
            (d : ℝ) ^ 4 * L ^ 2 *
              (C₀ * t ^ (-(d : ℝ)) * Real.exp (-(β * euclideanSq (x - y)) / (4 * t)) / t ^ 2) *
              (φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y) ^ 2) := by
  set V := C₀ * t ^ (-(d : ℝ)) * Real.exp (-(β * euclideanSq (x - y)) / (4 * t)) with hV
  set E := Real.exp (α * euclideanSq (x - y) / (2 * t)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  -- the flux
  have hF := flux_sq_mul_le (D2 := fun j k =>
      coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel aBar t)) (x - y))
    (σ := fun k i j => S (unitVector k) x i j - ⨍ w in ball y (Real.sqrt t), S (unitVector k) w i j)
    (A := fun i j => a x i j)
    (p := fun k => φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y)
    hE0 ht (fun i j => ha x i j) (fun j k => (hG j k k).2.1)
  have eF : euclideanSq (greenExpansionFlux a aBar φ S t x y) =
      ∑ i, (∑ j, ∑ k,
        coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel aBar t)) (x - y) *
          ((S (unitVector k) x i j - ⨍ w in ball y (Real.sqrt t), S (unitVector k) w i j) -
            a x i j * (φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y))) ^ 2 := by
    unfold euclideanSq dot greenExpansionFlux
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  beta_reduce at hF
  rw [← eF] at hF
  -- the source
  have hf := source_sq_mul_le
    (D1 := fun k => coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y))
    (h := fun k => heatAverageTimeDeriv (φ (unitVector k)) t y)
    (p := fun k => φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y)
    (T := fun k => homogenizedSlopeTimeDeriv aBar t (x - y) k)
    (D3 := fun i j k => coordinateDerivative i (coordinateDerivative j
      (coordinateDerivative k (homogenizedHeatKernel aBar t))) (x - y))
    (A := fun i j => aBar i j) hE0 ht haBar
    (fun k => homogenizedSlopeTimeDeriv_eq_sum hsymm hdet t (x - y) k)
    (fun k => (hG k k k).1) (fun i j k => (hG i j k).2.2)
  have ef : greenExpansionSource aBar φ t x y =
      ∑ k, (-heatAverageTimeDeriv (φ (unitVector k)) t y *
          coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y) +
        (φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y) *
          homogenizedSlopeTimeDeriv aBar t (x - y) k) := by
    rw [greenExpansionSource_eq hsymm hφ ht x]
    rfl
  beta_reduce at hf
  rw [← ef] at hf
  -- the sum
  have hnorm : euclideanNorm (greenExpansionFlux a aBar φ S t x y) ^ 2 =
      euclideanSq (greenExpansionFlux a aBar φ S t x y) :=
    Real.sq_sqrt (by unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have hst : (Real.sqrt t * |greenExpansionSource aBar φ t x y|) ^ 2 =
      t * greenExpansionSource aBar φ t x y ^ 2 := by
    rw [mul_pow, Real.sq_sqrt ht.le, sq_abs]
  have hsum : ((euclideanNorm (greenExpansionFlux a aBar φ S t x y) +
        Real.sqrt t * |greenExpansionSource aBar φ t x y|) *
        Real.exp (α * euclideanSq (x - y) / (4 * t))) ^ 2 ≤
      2 * (euclideanSq (greenExpansionFlux a aBar φ S t x y) * E) +
        2 * (t * greenExpansionSource aBar φ t x y ^ 2 * E) := by
    rw [mul_pow, exp_div_four_sq, ← hE, ← hnorm, ← hst]
    nlinarith [mul_nonneg (sq_nonneg (euclideanNorm (greenExpansionFlux a aBar φ S t x y) -
      Real.sqrt t * |greenExpansionSource aBar φ t x y|)) hE0]
  refine hsum.trans ?_
  linarith [hF, hf]

end QSH
