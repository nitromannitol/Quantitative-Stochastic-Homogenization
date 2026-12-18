import QuantitativeStochasticHomogenization.Ch06.Sec03.SobolevNormWeak
import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomFormsConvex

/-!
# Proposition 6.19 for `α > 1`

Armstrong-Kuusi-Mourrat, Section 6.4, Proposition 6.19 (p. 270). The library statements
`proposition619RandomAt` and `proposition_6_19_random_statement` have `α ≤ 1`; the print has
`α ∈ (0, ∞)` (p. 270). This file states the `α > 1` form, with the norm (B.3)
`sobolevNormWeak (1 + α)`, and proves it from the `α ≤ 1` form at `α = 1`.

α > 1 by the reduction to α = 1 (the print's own reduction in Theorem 6.11, p. 264:
"Without loss of generality, we assume that α ≤ 1"). For `α ≥ 1` and `p > 2` every printed
parameter set and rate is the one at `α = 1`:

* the rate: `1/p < 1 ≤ α`, so the `d = 2` branch of `boundaryLayerSolutionRate` is
  `ε |log ε|^{1/2}`, as at `α = 1`, and the `d > 2` branch `ε^β` does not depend on `α`
  (`boundaryLayerSolutionRate_of_one_le`);
* the range of `β`: `β ≤ 1 < 2 - 1/p`, so `β ∈ (0, 1]` is in the range (6.70) at `α = 1`;
* the norm: `‖u‖_{W^{2,p}} ≤ ‖u‖_{W^{1+α,p}}` (`sobolevOnePlusNorm_one_le_sobolevNormWeak`).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Proposition 6.19 for `α > 1`, random form -/

/-- **Proposition 6.19** as printed for `α > 1` at fixed `d` and `Λ`, (6.70)-(6.71): the body of
`proposition619RandomAt` with `α > 1` and the norm `sobolevNormWeak (1 + α)` of `u = Dw []` (weak
derivatives `Dw` up to order `⌊1 + α⌋`, gradient `familyGradient Dw`; `Dw'` is the weak gradient
of `w^ε`). α > 1 by the reduction to α = 1 (the print's own reduction in Theorem 6.11,
p. 264). The other differences with the print are those of
`proposition_6_19_random_statement`. -/
def proposition619RandomGtOneAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α β : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 1 < α → 2 < p → 0 < β → β ≤ 1 →
    β < 1 + α - 1 / p.toReal →
  ∀ U : Set (Vec d), Bornology.IsBounded U → IsConvexOrC11Domain U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (productIntegrabilityExponent d s δ)
        (C * boundaryLayerSolutionRate d p α β ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ Dw : List (Fin d) → Vec d → ℝ, IsWeakDerivativeFamily Set.univ p ⌊1 + α⌋₊ Dw →
    ∀ Dw' : Vec d → Vec d,
      HasWeakGradient U (twoScaleExpansion ε (Dw []) (familyGradient Dw) D.φ) Dw' →
    ∀ (vε : Vec d → ℝ) (gv : Vec d → Vec d),
    H01 U (fun x => vε x - (twoScaleExpansion ε (Dw []) (familyGradient Dw) D.φ x - Dw [] x))
      (fun x => gv x - (Dw' x - familyGradient Dw x)) →
    HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0) →
      eLpNorm vε 2 (volume.restrict U) +
          eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) 2 (volume.restrict U) ≤
        ENNReal.ofReal (X ε a) * sobolevNormWeak (1 + α) p Dw

/-- **Proposition 6.19** as printed for `α > 1`: `proposition619RandomGtOneAt d Λ` for every
`d ≥ 2` and `Λ ≥ 1`. α > 1 by the reduction to α = 1 (the print's own reduction in Theorem 6.11,
p. 264). -/
def proposition_6_19_random_gt_one_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → proposition619RandomGtOneAt d Λ

/-- The rate of Proposition 6.19 for `α ≥ 1` is the rate at `α = 1` (`p > 2`, so `1/p < 1`).
α > 1 by the reduction to α = 1 (the print's own reduction in Theorem 6.11, p. 264). -/
theorem boundaryLayerSolutionRate_of_one_le {p : ℝ≥0∞} (hp : 2 < p) {α β ε : ℝ} (hα : 1 ≤ α) :
    boundaryLayerSolutionRate d p α β ε = boundaryLayerSolutionRate d p 1 β ε := by
  have h1 := one_div_toReal_lt_one_of_one_lt ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp)
  unfold boundaryLayerSolutionRate
  simp only [h1.trans_le hα, h1, ↓reduceIte]

/-- Proposition 6.19 for `α > 1` at fixed `d`, `Λ` from Proposition 6.19 at `α = 1` (the reduction
of p. 264): same `δ`, `C`, `X` and correctors; `β ≤ 1 < 2 - 1/p` puts `β` in the range at
`α = 1`. α > 1 by the reduction to α = 1 (the print's own reduction in Theorem 6.11, p. 264). -/
theorem proposition619RandomGtOneAt_of_proposition619RandomAt {Λ : ℝ}
    (h : proposition619RandomAt d Λ) : proposition619RandomGtOneAt d Λ := by
  obtain ⟨δ, hδ, H⟩ := h
  refine ⟨δ, hδ, fun s α β p hs hs2 hα hp hβ hβ1 _ U hUb hU => ?_⟩
  have hp1 := one_div_toReal_lt_one_of_one_lt ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp)
  obtain ⟨C, hC, HC⟩ :=
    H s 1 β p hs hs2 one_pos le_rfl hp hβ hβ1 (by linarith) U hUb hU
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨X, hX, hae⟩ := HC P hP
  refine ⟨X, fun ε hε hε2 => ?_, ?_⟩
  · rw [boundaryLayerSolutionRate_of_one_le hp hα.le]
    exact hX ε hε hε2
  · filter_upwards [hae] with a ha
    obtain ⟨D, hD⟩ := ha
    refine ⟨D, fun ε hε hε2 Dw hDw Dw' hDw' vε gv hH01 hdiv => ?_⟩
    have hk : 2 ≤ ⌊1 + α⌋₊ := Nat.le_floor (by push_cast; linarith)
    refine (hD ε hε hε2 (Dw []) (familyGradient Dw) (familyHessian Dw)
      (hDw.isW1p (by omega)) (fun _ k => hDw.isW1p_gradient hk k) Dw' hDw' vε gv hH01
      hdiv).trans ?_
    gcongr
    exact sobolevOnePlusNorm_one_le_sobolevNormWeak
      ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp).le (by linarith) hDw

/-- Proposition 6.19 for `α > 1` from Proposition 6.19 for `α ≤ 1`. α > 1 by the reduction to
α = 1 (the print's own reduction in Theorem 6.11, p. 264). -/
theorem proposition_6_19_random_gt_one_of (h : proposition_6_19_random_statement) :
    proposition_6_19_random_gt_one_statement := fun d Λ hd hΛ =>
  proposition619RandomGtOneAt_of_proposition619RandomAt
    ((proposition_6_19_random_statement_iff_forall.1 h) d Λ hd hΛ)

end QSH
