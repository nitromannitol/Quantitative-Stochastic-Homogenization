import QuantitativeStochasticHomogenization.AppE.GreenUniquenessSteps

/-!
# Uniqueness of the parabolic Green function

`parabolicGreenFunction_unique : parabolicGreenFunction_unique_statement d Λ`, the library
statement of AppE/Statements.lean behind the definite article of AKM.txt 30134: two parabolic
Green functions agree at every `t > 0`. The steps are in AppE/GreenUniquenessSteps.lean:
* A: `exists_green_le` (bounded at positive times);
* B: `isCauchySolution_greenColumn` (on `[ε, T]`, `P(·, ·, y)` solves the Cauchy problem in
  `ℝ^d` with datum `P(ε, ·, y)`; the energy bound is `exists_green_energy_bound`);
* C: `green_eq_of_pos_dim` (duality of two Cauchy solutions and the initial traces (E.1));
  `green_eq_one_of_dim_zero` in dimension `0`.
-/

noncomputable section

namespace QSH

/-- **The parabolic Green function is unique** (`parabolicGreenFunction_unique_statement`). -/
theorem parabolicGreenFunction_unique (d : ℕ) (Λ : ℝ) :
    parabolicGreenFunction_unique_statement d Λ := by
  intro a P P' DxP DyP DxP' DyP' hP hP' t ht x y
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [green_eq_one_of_dim_zero hP ht x y, green_eq_one_of_dim_zero hP' ht x y]
  · exact green_eq_of_pos_dim hd a hP hP' ht x y

end QSH
