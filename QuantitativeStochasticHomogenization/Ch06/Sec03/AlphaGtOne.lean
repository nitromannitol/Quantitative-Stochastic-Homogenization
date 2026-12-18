import QuantitativeStochasticHomogenization.Ch06.Sec03.SobolevNormWeak
import QuantitativeStochasticHomogenization.Ch06.Sec03.RandomForms
import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma614

/-!
# Theorem 6.11 and Lemmas 6.13, 6.14 for `α > 1`

Armstrong-Kuusi-Mourrat, Section 6.3. The library statements `lemma_6_14_statement`,
`lemma613RandomAt`, `theorem611RandomAt` (and the global `lemma_6_13_random_statement`,
`theorem_6_11_random_statement`) have `α ≤ 1`; the print has `α ∈ (0, ∞)`. This file states the
`α > 1` forms, with the norm (B.3) `sobolevNormWeak (1 + α)` (`sobolevNormWeak α` for Lemma 6.14),
and proves each of them from the `α ≤ 1` form at `α = 1`.

α > 1 by the reduction to α = 1 (the print's own reduction in Theorem 6.11, p. 264:
"Without loss of generality, we assume that α ≤ 1"). For `α ≥ 1` every printed parameter set and
rate is the one at `α = 1` (`α > 1/p`; `boundaryLayerRate_of_one_le`,
`dirichletTwoScaleRate_of_one_le`), and `‖u‖_{W^{2,p}} ≤ ‖u‖_{W^{1+α,p}}`
(`sobolevOnePlusNorm_one_le_sobolevNormWeak`).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Lemma 6.14 for `α > 1` -/

/-- **Lemma 6.14** (6.50) for `α > 1`: for a bounded Lipschitz domain `U`, `α > 1`, `p ∈ (1, ∞]`,
`q ∈ [1, p]` and `β ∈ (0, 1/q] ∩ (0, 1/q - 1/p + α)` there is `C(α, β, p, q, U, d)` such that for
every `f ∈ W^{α,p}(ℝ^d)` (weak derivatives `Dw` up to order `⌊α⌋`, `f = Dw []`) and `r ∈ (0, 1]`,
`‖f‖_{L^q(∂U + B_r)} ≤ C r^β ‖f‖_{W^{α,p}(ℝ^d)}`. With `lemma_6_14_statement` this is the printed
`α ∈ (0, ∞)`. α > 1 by the reduction to α = 1 (the print's own reduction in Theorem 6.11,
p. 264). The other differences with the print are those of `lemma_6_14_statement`. -/
def lemma_6_14_gt_one_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
  ∀ (α β : ℝ) (p q : ℝ≥0∞), 1 < α → 1 < p → 1 ≤ q → q ≤ p → 0 < β →
    β ≤ 1 / q.toReal → β < 1 / q.toReal - 1 / p.toReal + α →
  ∃ C : ℝ, 0 < C ∧ ∀ Dw : List (Fin d) → Vec d → ℝ,
    IsWeakDerivativeFamily Set.univ p ⌊α⌋₊ Dw → ∀ r : ℝ, 0 < r → r ≤ 1 →
      eLpNorm (Dw []) q (volume.restrict (Metric.thickening r (frontier U))) ≤
        ENNReal.ofReal (C * r ^ β) * sobolevNormWeak α p Dw

/-- Lemma 6.14 for `α > 1` from Lemma 6.14 at `α = 1` (the reduction of p. 264). -/
theorem lemma_6_14_gt_one_of (h : lemma_6_14_statement) : lemma_6_14_gt_one_statement := by
  intro d U hU hUb α β p q hα hp hq hqp hβ hβq _
  have hp1 := one_div_toReal_lt_one_of_one_lt hp
  obtain ⟨C, hC, HC⟩ :=
    h d U hU hUb 1 β p q one_pos le_rfl hp hq hqp hβ hβq (by linarith)
  refine ⟨C, hC, fun Dw hDw r hr hr1 => ?_⟩
  have hk : 1 ≤ ⌊α⌋₊ := Nat.le_floor (by push_cast; linarith)
  obtain ⟨hW1, -, hW3⟩ := hDw.isW1p hk
  rw [Measure.restrict_univ] at hW1
  refine (HC (Dw []) (familyGradient Dw) hW1 (fun _ => hW3) r hr hr1).trans ?_
  gcongr
  exact eLpNorm_add_sobolevSeminorm_one_le_sobolevNormWeak hp.le hα.le hDw

/-- **Lemma 6.14 for `α > 1`.** -/
theorem lemma_6_14_gt_one : lemma_6_14_gt_one_statement :=
  lemma_6_14_gt_one_of lemma_6_14

/-! ## Lemma 6.13 for `α > 1`, random form -/

/-- **Lemma 6.13** as printed for `α > 1` at fixed `d` and `Λ`, (6.44)-(6.45): the body of
`lemma613RandomAt` with `α > 1` and the norm `sobolevNormWeak (1 + α)` of `u = Dw []` (weak
derivatives `Dw` up to order `⌊1 + α⌋`). α > 1 by the reduction to α = 1 (the print's own
reduction in Theorem 6.11, p. 264). The other differences with the print are those of
`lemma_6_13_random_statement`. -/
def lemma613RandomGtOneAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α β : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 1 < α → 2 < p → 0 < β → β ≤ 1 / 2 →
    β < 1 / 2 + α - 1 / p.toReal →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ Z : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (Z ε) (twoScaleIntegrabilityExponent d s δ) (C * boundaryLayerRate d p α β ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ Dw : List (Fin d) → Vec d → ℝ, IsWeakDerivativeFamily Set.univ p ⌊1 + α⌋₊ Dw →
    ∀ DT : Vec d → Vec d,
      HasWeakGradient U (boundaryLayerTest U ε (Dw []) (familyGradient Dw) D.φ) DT →
      ENNReal.ofReal ((boundaryLayerWidth d ε)⁻¹) *
          eLpNorm (boundaryLayerTest U ε (Dw []) (familyGradient Dw) D.φ) 2 (volume.restrict U) +
        eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal (Z ε a) * sobolevNormWeak (1 + α) p Dw

/-- **Lemma 6.13** as printed for `α > 1`: `lemma613RandomGtOneAt d Λ` for every `d ≥ 2` and
`Λ ≥ 1`. α > 1 by the reduction to α = 1 (the print's own reduction in Theorem 6.11,
p. 264). -/
def lemma_6_13_random_gt_one_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → lemma613RandomGtOneAt d Λ

/-- The rate (6.44) for `α ≥ 1` is the rate at `α = 1`. -/
theorem boundaryLayerRate_of_one_le {p : ℝ≥0∞} (hp : 2 < p) {α β ε : ℝ} (hα : 1 ≤ α) :
    boundaryLayerRate d p α β ε = boundaryLayerRate d p 1 β ε := by
  have h1 := one_div_toReal_lt_one_of_one_lt ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp)
  unfold boundaryLayerRate
  simp only [h1.trans_le hα, h1]

/-- Lemma 6.13 for `α > 1` at fixed `d`, `Λ` from Lemma 6.13 at `α = 1` (the reduction of
p. 264): same `δ`, `C`, `Z` and correctors. -/
theorem lemma613RandomGtOneAt_of_lemma613RandomAt {Λ : ℝ} (h : lemma613RandomAt d Λ) :
    lemma613RandomGtOneAt d Λ := by
  obtain ⟨δ, hδ, H⟩ := h
  refine ⟨δ, hδ, fun s α β p hs hs2 hα hp hβ hβ2 _ U hU hUb => ?_⟩
  have hp1 := one_div_toReal_lt_one_of_one_lt ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp)
  obtain ⟨C, hC, HC⟩ := H s 1 β p hs hs2 one_pos le_rfl hp hβ hβ2 (by linarith) U hU hUb
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨Z, hZ, hae⟩ := HC P hP
  refine ⟨Z, fun ε hε hε2 => ?_, ?_⟩
  · rw [boundaryLayerRate_of_one_le hp hα.le]
    exact hZ ε hε hε2
  · filter_upwards [hae] with a ha
    obtain ⟨D, hD⟩ := ha
    refine ⟨D, fun ε hε hε2 Dw hDw DT hDT => ?_⟩
    have hk : 2 ≤ ⌊1 + α⌋₊ := Nat.le_floor (by push_cast; linarith)
    refine (hD ε hε hε2 (Dw []) (familyGradient Dw) (familyHessian Dw)
      (hDw.isW1p (by omega)) (fun _ k => hDw.isW1p_gradient hk k) DT hDT).trans ?_
    gcongr
    exact sobolevOnePlusNorm_one_le_sobolevNormWeak
      ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp).le (by linarith) hDw

/-- Lemma 6.13 for `α > 1` from Lemma 6.13 for `α ≤ 1`. -/
theorem lemma_6_13_random_gt_one_of (h : lemma_6_13_random_statement) :
    lemma_6_13_random_gt_one_statement := fun d Λ hd hΛ =>
  lemma613RandomGtOneAt_of_lemma613RandomAt
    ((lemma_6_13_random_statement_iff_forall.1 h) d Λ hd hΛ)

/-! ## Theorem 6.11 for `α > 1`, random form -/

/-- **Theorem 6.11** as printed for `α > 1` at fixed `d` and `Λ`, (6.37)-(6.38): the body of
`theorem611RandomAt` with `α > 1` and the norm `sobolevNormWeak (1 + α)` of `u = Dw []` (weak
derivatives `Dw` up to order `⌊1 + α⌋`). α > 1 by the reduction to α = 1 (the print's own
reduction in Theorem 6.11, p. 264). The other differences with the print are those of
`theorem_6_11_random_statement`. -/
def theorem611RandomGtOneAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 1 < α → 2 < p →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (twoScaleIntegrabilityExponent d s δ) (C * dirichletTwoScaleRate d α ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ Dw : List (Fin d) → Vec d → ℝ, IsWeakDerivativeFamily Set.univ p ⌊1 + α⌋₊ Dw →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
    H01 U (fun x => uε x - Dw [] x) (fun x => gε x - familyGradient Dw x) →
    HasWeakDivergence U
      (fun x => (a (ε⁻¹ • x)).mulVec (gε x) -
        (homogenizedMatrix P).mulVec (familyGradient Dw x)) (fun _ => 0) →
    ∀ Dw' : Vec d → Vec d,
      HasWeakGradient U (twoScaleExpansion ε (Dw []) (familyGradient Dw) D.φ) Dw' →
      w1pNorm U 2 (fun x => uε x - twoScaleExpansion ε (Dw []) (familyGradient Dw) D.φ x)
          (fun x => gε x - Dw' x) ≤
        ENNReal.ofReal (X ε a) * sobolevNormWeak (1 + α) p Dw

/-- **Theorem 6.11** as printed for `α > 1`: `theorem611RandomGtOneAt d Λ` for every `d ≥ 2` and
`Λ ≥ 1`. α > 1 by the reduction to α = 1 (the print's own reduction in Theorem 6.11,
p. 264). -/
def theorem_6_11_random_gt_one_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → theorem611RandomGtOneAt d Λ

/-- The rate (6.37) for `α ≥ 1` is the rate at `α = 1`. -/
theorem dirichletTwoScaleRate_of_one_le {α ε : ℝ} (hα : 1 ≤ α) :
    dirichletTwoScaleRate d α ε = dirichletTwoScaleRate d 1 ε := by
  unfold dirichletTwoScaleRate
  have h1 : ¬ α ≤ 1 / 2 := by linarith
  have h2 : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
  simp only [h1, h2, ↓reduceIte, min_eq_right (by linarith : (1 / 2 : ℝ) ≤ α),
    min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)]

/-- Theorem 6.11 for `α > 1` at fixed `d`, `Λ` from Theorem 6.11 at `α = 1` (the reduction of
p. 264): same `δ`, `C`, `X` and correctors. -/
theorem theorem611RandomGtOneAt_of_theorem611RandomAt {Λ : ℝ} (h : theorem611RandomAt d Λ) :
    theorem611RandomGtOneAt d Λ := by
  obtain ⟨δ, hδ, H⟩ := h
  refine ⟨δ, hδ, fun s α p hs hs2 hα hp U hU hUb => ?_⟩
  obtain ⟨C, hC, HC⟩ := H s 1 p hs hs2 one_pos le_rfl hp U hU hUb
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨X, hX, hae⟩ := HC P hP
  refine ⟨X, fun ε hε hε2 => ?_, ?_⟩
  · rw [dirichletTwoScaleRate_of_one_le hα.le]
    exact hX ε hε hε2
  · filter_upwards [hae] with a ha
    obtain ⟨D, hD⟩ := ha
    refine ⟨D, fun ε hε hε2 Dw hDw uε gε hH01 hdiv Dw' hDw' => ?_⟩
    have hk : 2 ≤ ⌊1 + α⌋₊ := Nat.le_floor (by push_cast; linarith)
    refine (hD ε hε hε2 (Dw []) (familyGradient Dw) (familyHessian Dw)
      (hDw.isW1p (by omega)) (fun _ k => hDw.isW1p_gradient hk k) uε gε hH01 hdiv Dw'
      hDw').trans ?_
    gcongr
    exact sobolevOnePlusNorm_one_le_sobolevNormWeak
      ((by norm_num : (1 : ℝ≥0∞) < 2).trans hp).le (by linarith) hDw

/-- Theorem 6.11 for `α > 1` from Theorem 6.11 for `α ≤ 1`. -/
theorem theorem_6_11_random_gt_one_of (h : theorem_6_11_random_statement) :
    theorem_6_11_random_gt_one_statement := fun d Λ hd hΛ =>
  theorem611RandomGtOneAt_of_theorem611RandomAt
    ((theorem_6_11_random_statement_iff_forall.1 h) d Λ hd hΛ)

end QSH
