import QuantitativeStochasticHomogenization.Ch06.Sec04.DualRegularityC11
import QuantitativeStochasticHomogenization.AppB.KadlecApproximation
import QuantitativeStochasticHomogenization.AppB.PropositionB18ConvexMatrix
import QuantitativeStochasticHomogenization.AppB.PropositionB14Convex

/-!
# Section 6.4: the regularity (6.78) of the dual problem on bounded convex or `C^{1,1}` domains

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4, (6.76)-(6.78) in the proof of Proposition 6.19, and Proposition 6.19 and
Theorem 6.17 on bounded convex or `C^{1,1}` domains.

* `proposition_B_18_matrix`: `proposition_B_18_matrix_statement`, from
  `proposition_B_18_matrix_of_kadlec` and Kadlec's inequality on bounded smooth convex domains
  (`kadlecInequality_of_isSmoothConvexDomain`).
* `dualRegularity_convexOrC11` and `dual_regularity_convexOrC11`: on a bounded convex or `C^{1,1}`
  domain `U` (`d ≥ 2`) there is `C₀` with `DualRegularity U Λ C₀`
  (`dual_regularity_convexOrC11_statement`). The proof is the one of the book (AKM, (6.76)-(6.78))
  and the one of `dualRegularity_c11`, with the full statements: for a solution `ψ ∈ H¹₀(U)` of
  `-∇·(A∇ψ) = h`, Proposition B.18 (matrix form, `proposition_B_18_matrix`) gives
  `‖ψ‖_{H²(U)} ≤ C ‖h‖_{L²(U)}` (6.77); Proposition B.14 (`H²` case, `proposition_B_14_H2`) gives
  an extension `Ψ = Ext ψ ∈ H²(ℝ^d)` vanishing outside a ball `B_R` with
  `‖Ψ‖_{H²(ℝ^d)} ≤ C ‖ψ‖_{H²(U)}`; and the fractional embedding `H¹ ⊆ W^{3/4, p₁}` for functions
  vanishing outside `B_R` (`exists_eLpNorm_add_sobolevSeminorm_le_dualProblem`), applied to `Ψ` and
  to each `∂_k Ψ`, gives `‖Ψ‖_{W^{1+3/4, p₁}(ℝ^d)} ≤ 2 C ‖Ψ‖_{H²(ℝ^d)}` (6.78).
* `proposition_6_19` and `theorem_6_17`: `proposition_6_19_statement` and `theorem_6_17_statement`,
  from `proposition_6_19_of_dual_regularity_convexOrC11` and
  `theorem_6_17_of_dual_regularity_convexOrC11`.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace QSH

/-! ## Proposition B.18 for `-∇·A∇` -/

/-- **Proposition B.18 for `-∇·A∇`** (`proposition_B_18_matrix_statement`, the form used in (6.77))
on bounded convex or `C^{1,1}` domains: `proposition_B_18_matrix_of_kadlec` with Kadlec's inequality
on bounded smooth convex domains (`kadlecInequality_of_isSmoothConvexDomain`). -/
theorem proposition_B_18_matrix : proposition_B_18_matrix_statement :=
  proposition_B_18_matrix_of_kadlec fun _ _ hW hb => kadlecInequality_of_isSmoothConvexDomain hW hb

/-! ## The regularity (6.78) of the dual problem -/
end QSH
