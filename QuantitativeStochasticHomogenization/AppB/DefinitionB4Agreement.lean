import QuantitativeStochasticHomogenization.AppB.DefinitionB4
import QuantitativeStochasticHomogenization.AppD.RemarkD6Statements
import QuantitativeStochasticHomogenization.AppD.PropositionD5Fractional

/-!
# Definition B.4: agreement with the variants of Appendix D

The generic norm (B.4) of `AppB/DefinitionB4.lean` agrees with the
norms of `W^{-α,p}` already in the library:
* the test norm `sobolevTestNormOn` with `sobolevNormOn` (AppD/RemarkD6Statements.lean);
* on `B₁`, the function form with `negativeSobolevNormBall` (Remark D.6), `p ∈ (1, ∞)`;
* on `ℝ^d`, `α = m + β ∉ ℕ`, `p ∈ (1, ∞)`: the function form with
  `negativeFractionalSobolevNorm` (Proposition D.1), and the functional form with
  `negativeFractionalSobolevNormDistrib` (`u = ∑_{l ∈ S} ∂^l f_l`, Remark B.6 class) and
  `negativeFractionalSobolevNormDeriv` (`∂^l u`, Proposition D.5).

The comparisons with the normalized norms of Theorem C.7 and Lemma 3.22 are not part of this
module; the scaling law from `B₁` to `B_R` is stated in `AppB/DefinitionB4.lean`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Statements -/

/-- The test norm agrees with `sobolevNormOn` (AppD/RemarkD6Statements.lean:51). -/
def sobolevTestNormOn_eq_sobolevNormOn_statement (d : ℕ) : Prop :=
  ∀ (α q : ℝ) (U : Set (Vec d)) (g : Vec d → ℝ),
    sobolevTestNormOn α (ENNReal.ofReal q) U g = sobolevNormOn α q U g

/-- **Agreement on `B₁`** with `negativeSobolevNormBall` (AppD/RemarkD6Statements.lean:63),
`p ∈ (1, ∞)`. -/
def negativeSobolevNormOnFun_ball_statement (d : ℕ) : Prop :=
  ∀ (α p : ℝ), 1 < p → ∀ u : Vec d → ℝ,
    negativeSobolevNormOnFun α (ENNReal.ofReal p) (originBall d 1) u =
      negativeSobolevNormBall α p u

/-- **Agreement on `ℝ^d`** with `negativeFractionalSobolevNorm`
(AppD/PropositionD1Fractional.lean:40), `α = m + β ∉ ℕ`, `p ∈ (1, ∞)`. -/
def negativeSobolevNormOnFun_univ_statement (d : ℕ) : Prop :=
  ∀ (m : ℕ) (β p : ℝ), 0 < β → β < 1 → 1 < p → ∀ u : Vec d → ℝ,
    negativeSobolevNormOnFun ((m : ℝ) + β) (ENNReal.ofReal p) (univ : Set (Vec d)) u =
      negativeFractionalSobolevNorm m β p u

/-- **Agreement on `ℝ^d` for `u = ∑_{l ∈ S} ∂^l f_l`** with `negativeFractionalSobolevNormDistrib`
(AppD/PropositionD1Distribution.lean:336). -/
def negativeSobolevNormOn_distrib_statement (d : ℕ) : Prop :=
  ∀ (m : ℕ) (β p : ℝ), 0 < β → β < 1 → 1 < p →
    ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ)
      (h : PDE.WeakTestFunction (univ : Set (Vec d)) →ₗ[ℝ] ℝ),
      (∀ g : PDE.WeakTestFunction (univ : Set (Vec d)), h g = distribPairing S f g.toFun) →
        negativeSobolevNormOn ((m : ℝ) + β) (ENNReal.ofReal p) univ h =
          negativeFractionalSobolevNormDistrib m β p S f

/-- **Agreement on `ℝ^d` for `∂^l u`** with `negativeFractionalSobolevNormDeriv`
(AppD/PropositionD5Fractional.lean:35); `h` is `g ↦ ∫ u ∂_l g` (the sign `(-1)^{|l|}` of
`⟨∂^l u, g⟩` does not change `|h g|`). -/
def negativeSobolevNormOn_deriv_statement (d : ℕ) : Prop :=
  ∀ (m : ℕ) (β p : ℝ), 0 < β → β < 1 → 1 < p →
    ∀ (l : List (Fin d)) (u : Vec d → ℝ)
      (h : PDE.WeakTestFunction (univ : Set (Vec d)) →ₗ[ℝ] ℝ),
      (∀ g : PDE.WeakTestFunction (univ : Set (Vec d)),
        h g = ∫ x, u x * l.foldr coordinateDerivative g.toFun x) →
        negativeSobolevNormOn ((m : ℝ) + β) (ENNReal.ofReal p) univ h =
          negativeFractionalSobolevNormDeriv m β p l u

/-! ## Proofs -/

/-- `p' = p/(p−1)` for `p ∈ (1, ∞)`. -/
theorem conjExponent_ofReal_eq_div {p : ℝ} (hp : 1 < p) :
    (ENNReal.ofReal p).conjExponent = ENNReal.ofReal (p / (p - 1)) := by
  have h1 : 0 < p - 1 := by linarith
  rw [ENNReal.conjExponent, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one,
    ← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_add zero_le_one (inv_nonneg.2 h1.le)]
  congr 1
  field_simp
  ring

/-- Two suprema over subtypes with equivalent predicates agree. -/
private theorem iSup_subtype_congr_of_iff {X : Type*} {P Q : X → Prop} (h : ∀ x, P x ↔ Q x)
    (F : X → ℝ≥0∞) : (⨆ g : {g // P g}, F g.1) = ⨆ g : {g // Q g}, F g.1 := by
  obtain rfl : P = Q := funext fun x => propext (h x)
  rfl

/-- The tests of `ℝ^d` are the smooth compactly supported functions. -/
private theorem iSup_weakTestFunction_univ (P : (Vec d → ℝ) → Prop) (F : (Vec d → ℝ) → ℝ≥0∞) :
    (⨆ g : {g : PDE.WeakTestFunction (univ : Set (Vec d)) // P g.toFun}, F g.1.toFun) =
      ⨆ g : {g : Vec d → ℝ // ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ P g}, F g.1 := by
  apply le_antisymm
  · exact iSup_le fun g => le_iSup_of_le (⟨g.1.toFun, g.1.contDiff, g.1.hasCompactSupport, g.2⟩ :
      {g : Vec d → ℝ // ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧ P g}) le_rfl
  · exact iSup_le fun g => le_iSup_of_le (⟨⟨g.1, g.2.1, g.2.2.1, subset_univ _⟩, g.2.2.2⟩ :
      {g : PDE.WeakTestFunction (univ : Set (Vec d)) // P g.toFun}) le_rfl

theorem sobolevTestNormOn_eq_sobolevNormOn : sobolevTestNormOn_eq_sobolevNormOn_statement d := by
  intro α q U g
  unfold sobolevTestNormOn sobolevNormOn fractionalSobolevNormOn wkpNorm
  split_ifs <;> simp only [listDerivative, add_zero]

theorem negativeSobolevNormOnFun_ball : negativeSobolevNormOnFun_ball_statement d := by
  intro α p hp u
  unfold negativeSobolevNormOnFun negativeSobolevNormBall
  refine iSup_subtype_congr_of_iff (fun g => ?_)
    (fun (g : Vec d → ℝ) => ENNReal.ofReal |∫ x in originBall d 1, u x * g x|)
  rw [conjExponent_ofReal_eq_div hp, sobolevTestNormOn_eq_sobolevNormOn]

/-- On `ℝ^d`, the fractional seminorm of Definition B.3 is the one of Appendix D. -/
theorem fractionalSeminormOn_univ (β : ℝ) {q : ℝ} (hq : 0 ≤ q) (v : Vec d → ℝ) :
    fractionalSeminormOn β (ENNReal.ofReal q) univ v = fractionalSeminorm β q v := by
  simp [fractionalSeminormOn, fractionalSeminorm, ENNReal.toReal_ofReal hq]

/-- On `ℝ^d`, at the order `m + β`, the test norm is `fractionalSobolevNorm m β`. -/
theorem sobolevTestNormOn_univ (m : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {q : ℝ} (hq : 0 ≤ q)
    (g : Vec d → ℝ) :
    sobolevTestNormOn ((m : ℝ) + β) (ENNReal.ofReal q) univ g = fractionalSobolevNorm m β q g := by
  have hfl : ⌊(m : ℝ) + β⌋₊ = m :=
    (Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩
  have hne : ¬((m : ℝ) + β = (m : ℝ)) := by intro h; linarith
  rw [sobolevTestNormOn, hfl]
  simp only [hne, ↓reduceIte]
  simp only [fractionalSobolevNormOn, fractionalSobolevNorm, fractionalSobolevSeminorm, wkpNorm,
    Measure.restrict_univ, add_sub_cancel_left, fractionalSeminormOn_univ β hq, listDerivative]

theorem negativeSobolevNormOnFun_univ : negativeSobolevNormOnFun_univ_statement d := by
  intro m β p hβ hβ1 hp u
  have hq : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
  unfold negativeSobolevNormOnFun negativeFractionalSobolevNorm
  simp only [Measure.restrict_univ]
  refine iSup_subtype_congr_of_iff (fun g => ?_)
    (fun (g : Vec d → ℝ) => ENNReal.ofReal |∫ x, u x * g x|)
  rw [conjExponent_ofReal_eq_div hp, sobolevTestNormOn_univ m hβ hβ1 hq]
  simp [IsSpatialTest, and_assoc]

theorem negativeSobolevNormOn_distrib : negativeSobolevNormOn_distrib_statement d := by
  intro m β p hβ hβ1 hp S f h hh
  have hq : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
  unfold negativeSobolevNormOn negativeFractionalSobolevNormDistrib
  simp only [hh]
  refine (iSup_weakTestFunction_univ
    (fun (g : Vec d → ℝ) =>
      sobolevTestNormOn ((m : ℝ) + β) (ENNReal.ofReal p).conjExponent univ g ≤ 1)
    (fun (g : Vec d → ℝ) => ENNReal.ofReal |distribPairing S f g|)).trans ?_
  refine iSup_subtype_congr_of_iff (fun g => ?_)
    (fun (g : Vec d → ℝ) => ENNReal.ofReal |distribPairing S f g|)
  rw [conjExponent_ofReal_eq_div hp, sobolevTestNormOn_univ m hβ hβ1 hq]

theorem negativeSobolevNormOn_deriv : negativeSobolevNormOn_deriv_statement d := by
  intro m β p hβ hβ1 hp l u h hh
  have hq : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
  unfold negativeSobolevNormOn negativeFractionalSobolevNormDeriv
  simp only [hh]
  refine (iSup_weakTestFunction_univ
    (fun (g : Vec d → ℝ) =>
      sobolevTestNormOn ((m : ℝ) + β) (ENNReal.ofReal p).conjExponent univ g ≤ 1)
    (fun (g : Vec d → ℝ) => ENNReal.ofReal |∫ x, u x * l.foldr coordinateDerivative g x|)).trans ?_
  refine iSup_subtype_congr_of_iff (fun g => ?_)
    (fun (g : Vec d → ℝ) => ENNReal.ofReal |∫ x, u x * l.foldr coordinateDerivative g x|)
  rw [conjExponent_ofReal_eq_div hp, sobolevTestNormOn_univ m hβ hβ1 hq]

end QSH
