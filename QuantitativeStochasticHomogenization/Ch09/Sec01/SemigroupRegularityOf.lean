import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularity
import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityEquation

/-!
# The solution (9.2) is regular, from Proposition E.1

Proof of `semigroupSolution_regular_statement` (batch b16, library FILL behind AKM.txt
21516–21526) from Proposition E.1 (`propositionE1_statement`, open input). The gradient is
`Du(t, x) = ∫ u(t/2, z) ∇_yP(t/2, z, x) dz` (`semigroupGradient`):

* `IsSolutionGradient`: `isSolutionGradient_semigroupGradient` (piece P4), with the semigroup
  identity `semigroupSolution_semigroup` (piece P2);
* the equation in `(0, ∞) × ℝ^d`: on every cylinder `B_R × [t₀, t₁]`, `0 < t₀ < t₁`, the function
  `semigroupParH1` of `H¹_par` (piece P5a) has the values of `u` and `Du` and solves the equation
  (`isParabolicSolution_semigroupParH1`, piece P5b);
* continuity of `u(t, ·)`: `continuous_semigroupSolution` (piece P3).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

open SemigroupRegularity

/-- **The solution (9.2) of (9.1) is regular, from Proposition E.1** (batch b16). Library
FILL behind AKM.txt 21516–21526 (no printed proof), proved from Proposition E.1 (open input). -/
theorem semigroupSolution_regular_of (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ)
    (d : ℕ) (Λ : ℝ) : semigroupSolution_regular_statement d Λ := by
  intro P g G DxG DyG hD
  have hsg : ∀ (a : CoefficientField d Λ) (s t : ℝ), 0 < s → s < t → ∀ x : Vec d,
      semigroupSolution g DyG a t x = ∫ z, G a (t - s) x z * semigroupSolution g DyG a s z :=
    fun a s t hs hst x => semigroupSolution_semigroup (hE1 d Λ) hD a hs hst x
  refine ⟨semigroupGradient g DyG, isSolutionGradient_semigroupGradient (hE1 d Λ) hD hsg,
    fun a R _ t₀ t₁ ht₀ ht₀₁ => ⟨semigroupParH1 (t₁ := t₁) (hE1 d Λ) hD a R ht₀,
      fun _ _ => ⟨rfl, rfl⟩, isParabolicSolution_semigroupParH1 (hE1 d Λ) hD a R ht₀ ht₀₁⟩,
    fun a t ht => continuous_semigroupSolution (hE1 d Λ) hD a ht⟩

end QSH
