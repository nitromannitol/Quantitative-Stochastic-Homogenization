import QuantitativeStochasticHomogenization.Ch09.Sec01.Statements

/-!
# Lemma 9.10, Step 1: the quenched Green-gradient bound as a named library statement

Armstrong–Kuusi–Mourrat, proof of Lemma 9.10, Step 1 (AKM.txt 22659-22668). The book obtains the
bound of the integrand of (9.46) from Lemma 8.19, which needs `s ⩾ X_σ(y)²` (AKM.txt 20338-20341)
for a Lipschitz scale `X_σ`, while Step 1 uses it for every `s ⩾ t`.

ROUTE DEVIATION (erratum L910-input, approved by lc-coord2 10 Dec 00:39Z): Lemma 9.10 takes, in
place of Lemma 8.19, the deterministic bound `quenchedGreenGradient_9_10_statement` for every
`s ⩾ t`: no scale is needed, because the datum `∇P̄(s, x − ·)` is bounded. It is a named library
statement (open input, tracked in `teams/C/OPEN-INPUTS.md`), to be proved from Proposition E.1.
The absolute value is inside the integral (the form Step 1 uses), and the integral is a lower
Lebesgue integral, so the statement also asserts integrability.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

/-- The quenched bound of AKM.txt 22659-22668 (proof of Lemma 9.10, Step 1), deterministic form,
for every `s ⩾ t > 0`: for a coefficient field `a`, a symmetric matrix `A` with `1 ⩽ A ⩽ Λ`, and
the parabolic Green function `G` of `a` with gradient `DxG` in its first space variable,
`∫ |(A − a(y)) ∇ₓG(t, y, z) · ∇P̄_A(s, x − y)| dy ⩽ C t^{-1/2} s^{-1/2} (t + s)^{-d/2}
exp(−α|z − x|² / (4(t + s)))`. ROUTE DEVIATION (erratum L910-input): replaces the use of
Lemma 8.19 in Step 1. The absolute value is inside the integral and `t ⩽ s` (with `0 < t`):
this is stronger than the printed display and implies the printed bound at time `t/2`. -/
def quenchedGreenGradient_9_10_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ, 0 < C ∧
    ∀ (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      (∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (G : ℝ → Vec d → Vec d → ℝ) (DxG DyG : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a G DxG DyG →
      (∀ t : ℝ, 0 < t → ∀ y, HasWeakGradient univ (fun z => G t z y) (fun z => DxG t z y)) →
      ∀ t s : ℝ, 0 < t → t ≤ s → ∀ x z : Vec d,
        ∫⁻ y, ENNReal.ofReal
            |dot ((A - a y).mulVec (DxG t y z))
              (gradient (homogenizedHeatKernel A s) (x - y))| ≤
          ENNReal.ofReal (C * t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (z - x)) / (4 * (t + s))))

end QSH
