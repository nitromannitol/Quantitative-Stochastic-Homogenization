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

end QSH
