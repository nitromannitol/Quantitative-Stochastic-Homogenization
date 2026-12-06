import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010

/-!
# Lemma 10.8: the algebra of the bilinear form `B`

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2, the algebra used in the proof of Lemma 10.8.
For `X = (p, q)`, `X' = (p', q')` the bilinear form `B(X', X) = X'·A X` is
`representativePairing` of (10.7). Pointwise, for a field `a` of `Ω` (10.2):

* `representativePairing_cross_le`: `B(W, S) ≤ ε B(S, S) + (4ε)⁻¹ B(W, W)` for `ε > 0`
  (Cauchy–Schwarz for the symmetric nonnegative form `B`);
* `representativePairing_self_le_const`: `B(W, W) ≤ (3 + 2Λ²)|W|²`, with `|W|² = |W₁|² + |W₂|²`
  (a restatement of `representativePairing_self_le`);
* `euclideanSq_add_le_const_mul_representativePairing`: the coercivity
  `|S₁|² + |S₂|² ≤ (1 + 2Λ² + 2 max(Λ, 1)) B(S, S)`
  (a restatement of `euclideanSq_add_le_mul_representativePairing`).

Integrated over a set `U`:

* `integral_representativePairing_cross_le`: the integral form of the Cauchy–Schwarz estimate;
* `IsResponseField.integral_representativePairing_grad_eq_zero`: the orthogonality
  `∫_U B((∇φ, σ), S) = 0` for `φ ∈ H¹₀(U)`, `σ ∈ L²_sol,0(U)` and `S ∈ S(U)`, (10.19).
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-- **Cauchy–Schwarz for `B`, pointwise**: `B(W, S) ≤ ε B(S, S) + (4ε)⁻¹ B(W, W)` for `ε > 0`. -/
theorem representativePairing_cross_le (x : Vec d) {ε : ℝ} (hε : 0 < ε) (W₁ W₂ S₁ S₂ : Vec d) :
    representativePairing (a x) W₁ W₂ S₁ S₂ ≤
      ε * representativePairing (a x) S₁ S₂ S₁ S₂ +
        (4 * ε)⁻¹ * representativePairing (a x) W₁ W₂ W₁ W₂ := by
  have h := a.representativePairing_self_nonneg x (W₁ + (-(2 * ε)) • S₁) (W₂ + (-(2 * ε)) • S₂)
  rw [representativePairing_add_smul] at h
  have h4 : (4 * ε)⁻¹ * (4 * ε) = 1 := inv_mul_cancel₀ (by positivity)
  have h5 : (4 * ε)⁻¹ * ((-(2 * ε)) ^ 2) = ε := by
    field_simp
    ring
  have key : 0 ≤ (4 * ε)⁻¹ *
      (representativePairing (a x) W₁ W₂ W₁ W₂ +
        2 * (-(2 * ε)) * representativePairing (a x) W₁ W₂ S₁ S₂ +
        (-(2 * ε)) ^ 2 * representativePairing (a x) S₁ S₂ S₁ S₂) :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) h
  have e : (4 * ε)⁻¹ *
      (representativePairing (a x) W₁ W₂ W₁ W₂ +
        2 * (-(2 * ε)) * representativePairing (a x) W₁ W₂ S₁ S₂ +
        (-(2 * ε)) ^ 2 * representativePairing (a x) S₁ S₂ S₁ S₂) =
      (4 * ε)⁻¹ * representativePairing (a x) W₁ W₂ W₁ W₂ -
        representativePairing (a x) W₁ W₂ S₁ S₂ +
        ε * representativePairing (a x) S₁ S₂ S₁ S₂ := by
    rw [mul_add, mul_add, ← mul_assoc ((4 * ε)⁻¹) ((-(2 * ε)) ^ 2), h5]
    have : (4 * ε)⁻¹ * (2 * (-(2 * ε)) * representativePairing (a x) W₁ W₂ S₁ S₂) =
        -((4 * ε)⁻¹ * (4 * ε)) * representativePairing (a x) W₁ W₂ S₁ S₂ := by ring
    rw [this, h4]
    ring
  linarith

/-- `B(W, W) ≤ (3 + 2Λ²)(|W₁|² + |W₂|²)`. -/
theorem representativePairing_self_le_const (x : Vec d) (W₁ W₂ : Vec d) :
    representativePairing (a x) W₁ W₂ W₁ W₂ ≤
      (3 + 2 * Λ ^ 2) * (euclideanSq W₁ + euclideanSq W₂) := by
  have h := a.representativePairing_self_le x W₁ W₂
  have h1 := euclideanSq_nonneg W₁
  have h2 := euclideanSq_nonneg W₂
  have h3 : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  nlinarith [mul_nonneg h3 h1, mul_nonneg h3 h2]

/-- The coercivity of `B`: `|S₁|² + |S₂|² ≤ (1 + 2Λ² + 2 max(Λ, 1)) B(S, S)`. -/
theorem euclideanSq_add_le_const_mul_representativePairing (x : Vec d) (S₁ S₂ : Vec d) :
    euclideanSq S₁ + euclideanSq S₂ ≤
      (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * representativePairing (a x) S₁ S₂ S₁ S₂ :=
  a.euclideanSq_add_le_mul_representativePairing x S₁ S₂

/-- The integral form of `representativePairing_cross_le`. -/
theorem integral_representativePairing_cross_le (U : Set (Vec d)) {ε : ℝ} (hε : 0 < ε)
    {W₁ W₂ S₁ S₂ : Vec d → Vec d}
    (hWS : IntegrableOn (fun x => representativePairing (a x) (W₁ x) (W₂ x) (S₁ x) (S₂ x)) U)
    (hSS : IntegrableOn (fun x => representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) U)
    (hWW : IntegrableOn (fun x => representativePairing (a x) (W₁ x) (W₂ x) (W₁ x) (W₂ x)) U) :
    ∫ x in U, representativePairing (a x) (W₁ x) (W₂ x) (S₁ x) (S₂ x) ≤
      ε * (∫ x in U, representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) +
        (4 * ε)⁻¹ * ∫ x in U, representativePairing (a x) (W₁ x) (W₂ x) (W₁ x) (W₂ x) := by
  have hint : IntegrableOn
      (fun x => ε * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) +
        (4 * ε)⁻¹ * representativePairing (a x) (W₁ x) (W₂ x) (W₁ x) (W₂ x)) U :=
    (hSS.const_mul ε).add (hWW.const_mul _)
  have h := integral_mono hWS hint fun x => a.representativePairing_cross_le x hε _ _ _ _
  rw [integral_add (hSS.const_mul ε) (hWW.const_mul _), integral_const_mul,
    integral_const_mul] at h
  linarith

/-- **Orthogonality** `∫_U B((∇φ, σ), S) = 0` for `φ ∈ H¹₀(U)`, `σ ∈ L²_sol,0(U)` and `S ∈ S(U)`:
`(∇φ, σ) ∈ L²_pot,0(U) × L²_sol,0(U)`, so this is the defining property (10.19) of `S(U)`. -/
theorem IsResponseField.integral_representativePairing_grad_eq_zero {U : Set (Vec d)}
    {S₁ S₂ σ : Vec d → Vec d} (hS : a.IsResponseField U S₁ S₂) (hσ : IsL2Sol0On U σ)
    (φ : _root_.Homogenization.H10Function U) :
    ∫ x in U, representativePairing (a x) (φ.toH1Function.grad x) (σ x) (S₁ x) (S₂ x) = 0 :=
  hS.2.2 _ _ ⟨φ.toH1Function.grad_memVectorL2, φ, Filter.EventuallyEq.rfl⟩ hσ

end GeneralCoefficientField

end QSH
