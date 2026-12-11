import QuantitativeStochasticHomogenization.Ch09.Sec01.Statements

/-!
# The solution of (9.1) has a spatial gradient, solves (9.1), and is continuous

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 9, AKM.txt 21516–21526:

"Consider the parabolic initial-value problem ∂t u − ∇ · (a∇u) = 0 in (0, ∞) × Rd,
u(0, ·) = ∇ · g on Rd, (9.1) [...] The solution of (9.1) can be written by the Green function
formula u(t, x) := −∫_{Rd} g(y) · ∇_y P(t, x, y) dy. (9.2)"

This is a library FILL behind the book's phrase "u is the solution of (9.1)", not a numbered result.
The statements of Section 9.1 model `u` by formula (9.2) (`semigroupSolution`). The proofs of
Theorem 9.1 and Lemma 9.5 use three properties of the book's `u` that formula (9.2) does not give by
itself:

* a spatial gradient `∇u` (`IsSolutionGradient`), consumed by Lemmas 9.2, 9.8 and 9.10;
* the equation (9.1) in `H¹_par,loc((0, ∞) × ℝ^d)` (`IsHalfSpaceParabolicSolution`), consumed by
  Lemma 9.2 (batch b14);
* continuity of `u(t, ·)` for `t > 0`. The `L^∞` bound of Lemma 9.2 (an essential supremum in `x`)
  is then a bound at every `x`, the form of the hypothesis (9.26) of Lemma 9.6 and (9.44) of
  Lemma 9.10.

`semigroupSolution_regular_statement d Λ` states all three for every datum `IsSemigroupDecayData`.
It is an open input of `theorem_9_1_of` and `lemma_9_5_of` (batch b16).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

/-- **The solution (9.2) of (9.1) is regular** (FILL behind AKM.txt 21516–21526, batch b16): for
every datum of Section 9.1 there is a spatial gradient `Du` of `u = semigroupSolution g DyG`
(`IsSolutionGradient`) such that, for every `a`, `(u, Du)` solves `(∂ₜ - ∇·a∇)u = 0` in
`(0, ∞) × ℝ^d` (`IsHalfSpaceParabolicSolution`), and `u(a, t, ·)` is continuous for every `a` and
`t > 0`. -/
def semigroupSolution_regular_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
    IsSemigroupDecayData P g G DxG DyG →
    ∃ Du : CoefficientField d Λ → ℝ → Vec d → Vec d,
      IsSolutionGradient (semigroupSolution g DyG) Du ∧
      (∀ a : CoefficientField d Λ, IsHalfSpaceParabolicSolution a
        (fun z => semigroupSolution g DyG a z.2 z.1) (fun z => Du a z.2 z.1)) ∧
      ∀ (a : CoefficientField d Λ) (t : ℝ), 0 < t → Continuous (semigroupSolution g DyG a t)

end QSH
