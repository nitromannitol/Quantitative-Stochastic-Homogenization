import QuantitativeStochasticHomogenization.Ch07.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch11.Sec04.EffectiveFlux
import QuantitativeStochasticHomogenization.Ch04.Sec01.BaseExponent
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext

/-!
# Statements of Lemmas 3.29, 3.31 and 3.32 (proof of Theorem 3.26)

The frozen statements `lemma_3_29_statement`, `lemma_3_31_statement` and `lemma_3_32_statement`,
copied verbatim (definitions and their docstrings) from the frozen text of qa-323, which records
the reading choices and the errata E-3.29-gnorm, E-3.31-bc, E3-31-large and E3-32-ball.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace QSH

/-- **Lemma 3.29** (3.119).

ROUTE DEVIATION (erratum E-3.29-gnorm, approved 2026-12-09T23:36Z): the print takes the norms of
`g` on `∂B_R ∩ U`; (3.119) fails there, so they are taken on `B_R ∩ U`, as in (3.114). -/
def lemma_3_29_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 ≤ Λ → 0 < γ → γ ≤ 1 →
    IsCkAlphaDomain 1 γ U → Bornology.IsBounded U → (0 : Vec d) ∈ frontier U →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ R : ℝ, 0 < R → ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 R ∩ U) u G →
      HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x) (fun x => G x - gradient g x) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 →
        ENNReal.ofReal (⨅ q : Vec d,
            scalarRms volume (ball 0 (θ * R) ∩ U) (fun x => u x - (g 0 + dot q x))) ≤
          ENNReal.ofReal (C * θ ^ 2 * ⨅ q : Vec d,
            scalarRms volume (ball 0 R ∩ U) (fun x => u x - (g 0 + dot q x))) +
          ENNReal.ofReal (C * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ)) *
            (ENNReal.ofReal (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x)) +
              ENNReal.ofReal R * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g))

/-- **Lemma 3.31** (3.134)-(3.136).

ROUTE DEVIATION (erratum E-3.31-bc, approved 2026-12-09T23:36Z): the print omits the hypothesis
`u = g on B_{εR} ∩ ∂U`, which (3.136) and its Caccioppoli step use; it is added.

ROUTE DEVIATION (erratum E3-31-large, approved 2026-12-10T03:07Z): the print allows every `εR`;
for `U` with disconnected boundary (3.136) fails as `εR → ∞`, so a scale `T(U) > 0` is chosen
with `C` and the conclusion is stated for `εR ≤ T`. -/
def lemma_3_31_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ α : ℝ, 0 < α ∧
  ∀ (s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 0 < s → s < d → 0 < γ → γ ≤ 1 →
    IsCkAlphaDomain 1 γ U → Bornology.IsBounded U → (0 : Vec d) ∈ frontier U →
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R : ℝ, X a ≤ R → ε * R ≤ T →
      ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 (ε * R) ∩ U) u G →
        HasWeakDivergence (ball 0 (ε * R) ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 (ε * R)) U (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∃ (ubar : Vec d → ℝ) (Gbar : Vec d → Vec d),
          H1 (ball 0 (ε * R / 2) ∩ U) ubar Gbar ∧
          HasWeakDivergence (ball 0 (ε * R / 2) ∩ U)
            (fun x => (homogenizedMatrix P).mulVec (Gbar x)) (fun _ => 0) ∧
          VanishesOnFrontierWithin (ball 0 (ε * R / 2)) U (fun x => ubar x - u x)
            (fun x => Gbar x - G x) ∧
          ENNReal.ofReal (scalarRms volume (ball 0 (ε * R / 2) ∩ U) (fun x => u x - ubar x)) ≤
            ENNReal.ofReal (C * R ^ (-(α * (d - s)))) *
              (ENNReal.ofReal (scalarRms volume (ball 0 (ε * R) ∩ U) (fun x => u x - g 0)) +
                ENNReal.ofReal (ε * R) *
                  ⨆ x ∈ ball (0 : Vec d) (ε * R) ∩ frontier U,
                    ENNReal.ofReal (euclideanNorm (gradient g x)))

/-- **Lemma 3.32** (3.137)-(3.139).

ROUTE DEVIATION (erratum E-3.29-gnorm, approved 2026-12-09T23:36Z): the seminorms of `∇g` in
(3.139) are taken on `B_R ∩ U`, as in (3.114), not on `∂B_R ∩ U`.

ROUTE DEVIATION (erratum E3-32-ball, approved 2026-12-10T03:10Z): the print asks for `w_r` on
`B_r ∩ U`, but Lemma 3.31 gives it on `B_{r/2} ∩ U` only; (3.137) is asked on `B_{r/2} ∩ U`, which
is all the proof uses. -/
def lemma_3_32_statement : Prop :=
  ∀ (d : ℕ) (Λ α K : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 ≤ Λ → 0 < α → α ≤ 1 → 1 ≤ K →
    0 < γ → γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U → (0 : Vec d) ∈ frontier U →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ X ε R : ℝ, 1 ≤ X → 0 < ε → ε < 1 → 2 * ε * X ≤ R →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ U)) →
    (∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        ENNReal.ofReal (scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x)) ≤
          ENNReal.ofReal (K * (ε / r) ^ α) *
            (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) +
              ENNReal.ofReal r *
                ⨆ x ∈ ball (0 : Vec d) r ∩ frontier U,
                  ENNReal.ofReal (euclideanNorm (gradient g x)))) →
    ∀ r : ℝ, ε * X ≤ r → r ≤ R →
      ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) ≤
        ENNReal.ofReal (C / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) +
        ENNReal.ofReal (C * R ^ (γ : ℝ)) * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) +
        ENNReal.ofReal C *
          ⨆ x ∈ ball (0 : Vec d) R ∩ U, ENNReal.ofReal (euclideanNorm (gradient g x))

end QSH
