import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorFracScales

/-!
# (4.126) for non-integer orders `α`, `α − ⌊α⌋ ≠ 1/2`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.6, Theorem 4.24, (4.126) with `p = 2` (AKM.txt 11101-11124) for `α ∉ ℕ`, in the norm
(B.4) of `H^{-α}(B₁)` (`negativeSobolevNormBall`); statement draft qa-424f, approved by lc-coord2.
The critical exponent `α − ⌊α⌋ = 1/2` of (D.28) is excluded (statement erratum D6-frac, lc-coord
ruling 2026-12-09T04:00Z option (a)); `α = d/2` is then impossible for `α ∉ ℕ`.

The proof is the printed one for `α ∉ ℕ` (AKM.txt 11535-11600) at `p = 2`: (D.28)
(`remarkD6_D28`), the split of the times at `ε²`, the small times by (4.143) without the
mollifier (the Meyers bound `weightedEnergy_rescaled_osBound`), the large times by (4.142):
* `α < d/2`: `heatKernel_component_below` at `λ = (2α/d + 1)/2 ∈ (2α/d, 1)`, decay
  `r^{-λd/2}`, `λd/2 > α`, with the exponent `σ > 2` of Lemma A.3 (ii);
* `α > d/2`: Theorem 4.1, (4.2)–(4.3) (`theorem_4_1_gradient`, `theorem_4_1_flux`), decay
  `r^{-d/2}`, at the exponent `s`;
and Lemma A.4 over `(x, t)` (`exists_osBound_vectorFrac_rescaled`). The time integrals give
`ε^{2 min(α, b)}` (`fracSquareScale_le`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **(4.126), `p = 2`, `α ∉ ℕ`, `α − ⌊α⌋ ≠ 1/2`, `α < d/2`**: `O_{2+δ}(C ε^α)` in the norm
(B.4) of `H^{-α}(B₁)` (componentwise sum), `δ = δ(α, d, Λ) > 0` and `C` chosen before the law.
The order `α − ⌊α⌋ = 1/2` is excluded (statement erratum D6-frac). Statement draft qa-424f. -/
def NegativeSobolevCorrectorFracBelow : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∀ α : ℝ, 0 < α → (∀ k : ℕ, α ≠ k) →
    α - ⌊α⌋ ≠ 1 / 2 → α < (d : ℝ) / 2 →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z (2 + δ) (C * ε ^ α) ∧
          ∀ᵐ a ∂P,
            (∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)) +
            ∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) j) ≤
            ENNReal.ofReal (Z a)

/-- **(4.126), `p = 2`, `α ∉ ℕ`, `α − ⌊α⌋ ≠ 1/2`, `α > d/2`**: `O_s(C ε^{d/2})` for every
`s ∈ (0, 2)`, in the norm (B.4) of `H^{-α}(B₁)` (componentwise sum), `C` chosen before the law.
The order `α − ⌊α⌋ = 1/2` is excluded (statement erratum D6-frac). Statement draft qa-424f. -/
def NegativeSobolevCorrectorFracAbove : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 < Λ → 0 < s → s < 2 → ∀ α : ℝ, (∀ k : ℕ, α ≠ k) →
    α - ⌊α⌋ ≠ 1 / 2 → (d : ℝ) / 2 < α →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P,
            (∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)) +
            ∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) j) ≤
            ENNReal.ofReal (Z a)

end QSH
