import QuantitativeStochasticHomogenization.Ch06.Sec03.SobolevNormWeak
import QuantitativeStochasticHomogenization.Ch07.Sec03.RandomForms

/-!
# Lemma 7.18 for `α > 1`

Armstrong-Kuusi-Mourrat, Section 7.3, (7.46)-(7.48). The library statement
`lemma_7_18_random_statement` has `α ≤ 1`; the print has `α ∈ (0, ∞)`. This file states the
`α > 1` form, with the norm (B.3) `sobolevNormWeak (1 + α)`, and proves it from the `α ≤ 1` form
at `α = 1` (`lemma_7_18_random_gt_one_of`).

α > 1 by the reduction to α = 1 (the print's own reduction in Theorem 6.11, p. 264). For
`α ≥ 1` the printed parameter set and rate are the ones at `α = 1` (`α > 1/q`;
`lpBoundaryLayerRate_of_one_le`), and `‖u‖_{W^{2,q}} ≤ ‖u‖_{W^{1+α,q}}`
(`sobolevOnePlusNorm_one_le_sobolevNormWeak`).

The form at fixed `d` and `Λ` is `lemma718RandomGtOneAt d Λ`, proved from `lemma718RandomAt d Λ`
(`lemma718RandomGtOneAt_of_lemma718RandomAt`); hence the forms for `d ≥ 3`
(`lemma718RandomGtOneAt_of_three_le`) and for `d = 2` from (4.7) with `log^{1/2}` and (6.16)
(`lemma718RandomGtOneAt_two_of`), both in `Lemma718AlphaGtOneByDimension.lean`.
The global statement `lemma_7_18_random_gt_one_statement`
(`∀ d Λ`, as `lemma_7_18_random_statement`) follows from the global `α ≤ 1` form.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-- **Lemma 7.18** as printed for `α > 1`, (7.46)-(7.48): for `d ≥ 2` and `Λ ≥ 1` there is
`δ(d, Λ) > 0` such that for `s ∈ (0, 2)`, `p ∈ (2, ∞)`, `q ∈ (p, ∞)`, `α > 1`,
`β ∈ (0, 1/p] ∩ (0, 1/p + α - 1/q)` and a bounded Lipschitz domain `U` there is
`C(s, p, q, α, β, U, d, Λ)` with, for every law satisfying (0.10)-(0.11), random variables `Z_ε`
satisfying (7.47) and almost surely correctors `D` such that for every `ε ∈ (0, 1/2]`,
`u = Dw [] ∈ W^{1+α,q}(ℝ^d)` (weak derivatives `Dw` up to order `⌊1 + α⌋`) and weak gradient `DT`
of `T_ε` in `U`, `‖ζ_ε ∗ 1_U |DT|²‖^{1/2}_{L^{p/2}(U)} ≤ Z_ε ‖u‖_{W^{1+α,q}(ℝ^d)}`.
α > 1 by the reduction to α = 1 (the print's own reduction in Theorem 6.11, p. 264). The other
differences with the print are those of `lemma_7_18_random_statement`. -/
def lemma_7_18_random_gt_one_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s p q α β : ℝ), 0 < s → s < 2 → 2 < p → p < q → 1 < α → 0 < β → β ≤ 1 / p →
    β < 1 / p + α - 1 / q →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ Z : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (Z ε) (twoScaleIntegrabilityExponent d s δ)
        (C * lpBoundaryLayerRate d p q α β ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ Dw : List (Fin d) → Vec d → ℝ,
    IsWeakDerivativeFamily Set.univ (ENNReal.ofReal q) ⌊1 + α⌋₊ Dw →
    ∀ DT : Vec d → Vec d,
      HasWeakGradient U (boundaryLayerTest U ε (Dw []) (familyGradient Dw) D.φ) DT →
      eLpNorm (mollifierConv ε (indicatorSqNorm U DT)) (ENNReal.ofReal (p / 2))
          (volume.restrict U) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Z ε a) * sobolevNormWeak (1 + α) (ENNReal.ofReal q) Dw

/-- **Lemma 7.18** as printed for `α > 1` at fixed `d` and `Λ`, (7.46)-(7.48): the body of
`lemma_7_18_random_gt_one_statement`. α > 1 by the reduction to α = 1 (the print's own reduction
in Theorem 6.11, p. 264). -/
def lemma718RandomGtOneAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (s p q α β : ℝ), 0 < s → s < 2 → 2 < p → p < q → 1 < α → 0 < β → β ≤ 1 / p →
    β < 1 / p + α - 1 / q →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ Z : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (Z ε) (twoScaleIntegrabilityExponent d s δ)
        (C * lpBoundaryLayerRate d p q α β ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ Dw : List (Fin d) → Vec d → ℝ,
    IsWeakDerivativeFamily Set.univ (ENNReal.ofReal q) ⌊1 + α⌋₊ Dw →
    ∀ DT : Vec d → Vec d,
      HasWeakGradient U (boundaryLayerTest U ε (Dw []) (familyGradient Dw) D.φ) DT →
      eLpNorm (mollifierConv ε (indicatorSqNorm U DT)) (ENNReal.ofReal (p / 2))
          (volume.restrict U) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Z ε a) * sobolevNormWeak (1 + α) (ENNReal.ofReal q) Dw

/-- The rate (7.47) for `α ≥ 1` is the rate at `α = 1`. -/
theorem lpBoundaryLayerRate_of_one_le {d : ℕ} {p q α β ε : ℝ} (hq : 2 < q) (hα : 1 ≤ α) :
    lpBoundaryLayerRate d p q α β ε = lpBoundaryLayerRate d p q 1 β ε := by
  have h1 : 1 / q < 1 := by rw [div_lt_one (by linarith)]; linarith
  unfold lpBoundaryLayerRate
  simp only [h1.trans_le hα, h1]

/-- Lemma 7.18 for `α > 1` at fixed `d`, `Λ` from Lemma 7.18 at `α = 1` (the reduction of
p. 264): same `δ`, `C`, `Z` and correctors. -/
theorem lemma718RandomGtOneAt_of_lemma718RandomAt {d : ℕ} {Λ : ℝ} (h : lemma718RandomAt d Λ) :
    lemma718RandomGtOneAt d Λ := by
  obtain ⟨δ, hδ, H⟩ := h
  refine ⟨δ, hδ, fun s p q α β hs hs2 hp hpq hα hβ hβp _ U hU hUb => ?_⟩
  have hq2 : 2 < q := hp.trans hpq
  have hq1 : 1 / q < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨C, hC, HC⟩ := H s p q 1 β hs hs2 hp hpq one_pos le_rfl hβ hβp (by linarith) U hU hUb
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨Z, hZ, hae⟩ := HC P hP
  refine ⟨Z, fun ε hε hε2 => ?_, ?_⟩
  · rw [lpBoundaryLayerRate_of_one_le hq2 hα.le]
    exact hZ ε hε hε2
  · filter_upwards [hae] with a ha
    obtain ⟨D, hD⟩ := ha
    refine ⟨D, fun ε hε hε2 Dw hDw DT hDT => ?_⟩
    have hk : 2 ≤ ⌊1 + α⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hq1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine (hD ε hε hε2 (Dw []) (familyGradient Dw) (familyHessian Dw)
      (hDw.isW1p (by omega)) (fun _ k => hDw.isW1p_gradient hk k) DT hDT).trans ?_
    gcongr
    exact sobolevOnePlusNorm_one_le_sobolevNormWeak hq1' (by linarith) hDw

/-- Lemma 7.18 for `α > 1` from Lemma 7.18 for `α ≤ 1` (the reduction of p. 264). -/
theorem lemma_7_18_random_gt_one_of (h : lemma_7_18_random_statement) :
    lemma_7_18_random_gt_one_statement := fun d Λ hd hΛ =>
  show lemma718RandomGtOneAt d Λ from
    lemma718RandomGtOneAt_of_lemma718RandomAt
      ((lemma_7_18_random_statement_iff_forall.1 h) d Λ hd hΛ)

end QSH
