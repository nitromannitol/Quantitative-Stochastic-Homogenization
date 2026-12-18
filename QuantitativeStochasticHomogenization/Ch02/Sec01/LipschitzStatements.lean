import QuantitativeStochasticHomogenization.Ch02.Sec01.Lemma27
import QuantitativeStochasticHomogenization.AppB.DefinitionB1

/-!
# Lemmas 2.1, 2.2 and 2.7 on every bounded Lipschitz domain: the statements

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.1, Lemma 2.1 (p. 40), Lemma 2.2 (p. 41) and Lemma 2.7 (p. 46), all for every
bounded Lipschitz domain `U ⊆ ℝ^d`. The propositions below are the convex statements
`lemma_2_1_convex`, `lemma_2_2_convex`, `lemma_2_7_convex` with the hypotheses "open,
bounded, convex and nonempty" replaced by `IsLipschitzDomain U` and `Bornology.IsBounded U` (open
and nonempty are parts of `IsLipschitzDomain U`), the conclusions unchanged token for token.

* `lemma_2_1_statement`, `lemma_2_2_statement`, `lemma_2_7_statement`: the statements. In
  `lemma_2_7_statement` the constant `C` is chosen before the matrix, the field and `U`, so
  `C = C(d, Λ)` is uniform over bounded Lipschitz domains, as printed.

The theorems `lemma_2_1`,
`lemma_2_2` and `lemma_2_7` have exactly these types (`lemma_2_1_statement_holds`,
`lemma_2_2_statement_holds`, `lemma_2_7_statement_holds`).
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

open BaseExponent

/-- **Lemma 2.1** on every bounded Lipschitz domain: the statement of `lemma_2_1` with
`(hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)` in place of the bounded open convex
nonempty hypotheses. -/
def lemma_2_1_statement : Prop :=
  ∀ {d : ℕ} {Λ : ℝ} [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (_hUL : IsLipschitzDomain U) (_hUb : Bornology.IsBounded U) (p q : Vec d),
    (dualityDefect a U p q = sSup {E : ℝ | ∃ (w : Vec d → ℝ) (h : Vec d → Vec d),
        IsAHarmonic a U w h ∧ E = defectTrialEnergy a U p q h} ∧
      BddAbove {E : ℝ | ∃ (w : Vec d → ℝ) (h : Vec d → Vec d), IsAHarmonic a U w h ∧
        E = defectTrialEnergy a U p q h}) ∧
    (∃ (u : Vec d → ℝ) (g : Vec d → Vec d), IsDualMaximizer a U q u g) ∧
    ∀ (uN : Vec d → ℝ) (gN : Vec d → Vec d) (u : Vec d → ℝ) (g : Vec d → Vec d),
      IsDualMaximizer a U q uN gN → IsDirichletMinimizer a U p u g →
      IsDefectMaximizer a U p q (fun x => uN x - (dot p x + u x)) (fun x => gN x - (p + g x))

/-- **Lemma 2.2** on every bounded Lipschitz domain: the statement of `lemma_2_2` with
`(hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)` in place of the bounded open convex
nonempty hypotheses. -/
def lemma_2_2_statement : Prop :=
  ∀ {d : ℕ} {Λ : ℝ} [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (_hUL : IsLipschitzDomain U) (_hUb : Bornology.IsBounded U),
    ((coarseDualMatrix a U).transpose = coarseDualMatrix a U ∧
      (coarseDualMatrix a U)⁻¹ = coarseDualInvMatrix a U ∧
      (∀ p : Vec d, euclideanSq p ≤ dot p ((coarseDualMatrix a U).mulVec p) ∧
        dot p ((coarseDualMatrix a U).mulVec p) ≤ dot p ((coarseMatrix a U).mulVec p) ∧
        dot p ((coarseMatrix a U).mulVec p) ≤ Λ * euclideanSq p) ∧
      (∀ p q : Vec d, dualityDefect a U p q = (1 / 2 : ℝ) * dot p ((coarseMatrix a U).mulVec p) +
        (1 / 2 : ℝ) * dot q ((coarseDualInvMatrix a U).mulVec q) - dot p q) ∧
      (∀ (p : Vec d) (v : Vec d → ℝ) (g : Vec d → Vec d), IsDefectMaximizer a U p 0 v g →
        (coarseMatrix a U).mulVec p = fun i => -⨍ x in U, (a x).mulVec (g x) i) ∧
      ∀ (q : Vec d) (v : Vec d → ℝ) (g : Vec d → Vec d), IsDefectMaximizer a U 0 q v g →
        (coarseDualInvMatrix a U).mulVec q = fun i => ⨍ x in U, g x i) ∧
    (∀ (ι : Type) [Fintype ι] (Q : ι → Set (Vec d)), (∀ k, IsOpen (Q k)) →
      Pairwise (Function.onFun Disjoint Q) → (∀ k, Q k ⊆ U) → volume (U \ ⋃ k, Q k) = 0 →
      ∀ p q : Vec d, dualityDefect a U p q ≤
        ∑ k, (volume.real (Q k) / volume.real U) * dualityDefect a (Q k) p q) ∧
    (∀ p q : Vec d, (∃ (v : Vec d → ℝ) (g : Vec d → Vec d), IsDefectMaximizer a U p q v g) ∧
      (∀ (v₁ v₂ : Vec d → ℝ) (g₁ g₂ : Vec d → Vec d), IsDefectMaximizer a U p q v₁ g₁ →
        IsDefectMaximizer a U p q v₂ g₂ → g₁ =ᵐ[volume.restrict U] g₂) ∧
      ∀ (v : Vec d → ℝ) (g : Vec d → Vec d), IsAHarmonic a U v g →
        (IsDefectMaximizer a U p q v g ↔ ∀ (w : Vec d → ℝ) (h : Vec d → Vec d),
          IsAHarmonic a U w h → ⨍ x in U, dot (h x) ((a x).mulVec (g x)) =
            ⨍ x in U, (-dot p ((a x).mulVec (h x)) + dot q (h x)))) ∧
    (∀ (p q : Vec d) (v w : Vec d → ℝ) (g h : Vec d → Vec d), IsDefectMaximizer a U p q v g →
      IsAHarmonic a U w h →
      ⨍ x in U, (1 / 2 : ℝ) * dot (h x - g x) ((a x).mulVec (h x - g x)) =
        dualityDefect a U p q - defectTrialEnergy a U p q h)

/-- **Lemma 2.7** on every bounded Lipschitz domain: the statement of `lemma_2_7` with
`IsLipschitzDomain U → Bornology.IsBounded U →` in place of the bounded open convex nonempty
hypotheses; `∃ C` stays before `∀ A, a, U`. -/
def lemma_2_7_statement : Prop := ∀ {d : ℕ} {Λ : ℝ} [NeZero d],
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (a : CoefficientField d Λ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
        BddAbove ((fun p => Real.sqrt (dualityDefect a U p (A.mulVec p))) '' originBall d 1) ∧
        frobeniusNorm (coarseMatrix a U - A) + frobeniusNorm (coarseDualMatrix a U - A) ≤
          C * sSup ((fun p => Real.sqrt (dualityDefect a U p (A.mulVec p))) '' originBall d 1)

theorem lemma_2_1_statement_holds : lemma_2_1_statement := @lemma_2_1

theorem lemma_2_2_statement_holds : lemma_2_2_statement := @lemma_2_2

theorem lemma_2_7_statement_holds : lemma_2_7_statement := lemma_2_7

end QSH
