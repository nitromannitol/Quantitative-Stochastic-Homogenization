import QuantitativeStochasticHomogenization.Ch02.Sec02.Lemma216
import QuantitativeStochasticHomogenization.Ch02.Sec02.PartitionMeanGradient

/-!
# The iteration in the proof of Proposition 2.11

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.2, proof of Proposition 2.11 (AKM 4594-4788). With `ā_n := ā_{□_n}` (Definition 2.14),
the quantities of the proof are
* `E_n := sup_{p ∈ B₁} E[J(□_n, p, ā_n p)]` (`propIterE`, the quantity of (2.56));
* `F_n := Σ_{i=1}^d E[J(□_n, e_i, ā_n e_i)]` (`propIterF`, (2.57));
* `F̃_n := 3^{-κn/2} Σ_{m=0}^n 3^{κm/2} F_m` (`propIterFTilde`), with `κ` the exponent of Lemma 2.16.

This module does not import Theorem 2.4: the book proves Proposition 2.11 from Chapter 2 only, and
Theorem 2.4 from it.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `E_n := sup_{p ∈ B₁} E[J(□_n, p, ā_n p)]`, the quantity of (2.56). -/
def propIterE (P : Measure (CoefficientField d Λ)) (n : ℕ) : ℝ :=
  ⨆ p : originBall d 1,
    ∫ a, dualityDefect a (triadicCube d n) p
      ((averagedDualMatrix P (triadicCube d n)).mulVec p) ∂P

/-- `F_n := Σ_{i=1}^d E[J(□_n, e_i, ā_n e_i)]`, (2.57). -/
def propIterF (P : Measure (CoefficientField d Λ)) (n : ℕ) : ℝ :=
  ∑ i : Fin d, ∫ a, dualityDefect a (triadicCube d n) (unitVector i)
    ((averagedDualMatrix P (triadicCube d n)).mulVec (unitVector i)) ∂P

/-- `F̃_n := 3^{-κn/2} Σ_{m=0}^n 3^{κm/2} F_m`, the weighted average of `F_m` over the scales below
`n` used for (2.61). -/
def propIterFTilde (P : Measure (CoefficientField d Λ)) (κ : ℝ) (n : ℕ) : ℝ :=
  (3 : ℝ) ^ (-(κ / 2 * n)) * ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (κ / 2 * m) * propIterF P m

/-! ## Integrability of `J(U, p, q)` for all loads

Lemma 2.16 and `integrable_dualityDefect` take `p, q ∈ B₁`; the proof of Proposition 2.11 uses
`q = ā_n p` and `p = e_i`. By the homogeneity `J(U, tp, tq) = t² J(U, p, q)`
(`dualityDefect_smul_smul`) the loads are rescaled into `B₁`. -/

/-- `E[J(U, p, q)]` is defined for all `p, q`: `J(U, p, q) = s² J(U, p/s, q/s)` with
`s = 1 + |p|² + |q|²` and `p/s, q/s ∈ B₁`. -/
theorem integrable_dualityDefect_all [NeZero d] {P : Measure (CoefficientField d Λ)}
    [IsFiniteMeasure P] (hΛ : 0 ≤ Λ) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (p q : Vec d) :
    Integrable (fun a => dualityDefect a U p q) P := by
  set s : ℝ := 1 + euclideanSq p + euclideanSq q with hs
  have hp0 := euclideanSq_nonneg p
  have hq0 := euclideanSq_nonneg q
  have hs1 : 1 ≤ s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have hball : ∀ v : Vec d, euclideanSq v ≤ s - 1 → s⁻¹ • v ∈ originBall d 1 := fun v hv => by
    refine mem_originBall_of_euclideanSq_lt_one ?_
    rw [euclideanSq_smul, inv_pow, inv_mul_lt_iff₀ (by positivity)]
    nlinarith
  have hpB := hball p (by rw [hs]; linarith)
  have hqB := hball q (by rw [hs]; linarith)
  have e : (fun a : CoefficientField d Λ => dualityDefect a U p q) =
      fun a => s ^ 2 * dualityDefect a U (s⁻¹ • p) (s⁻¹ • q) := by
    funext a
    rw [← dualityDefect_smul_smul a hUo hUb hUc hne, smul_smul, smul_smul,
      mul_inv_cancel₀ hs0.ne', one_smul, one_smul]
  rw [e]
  exact (integrable_dualityDefect hΛ hUo hUb hUc hne hpB hqB).const_mul _

end QSH
