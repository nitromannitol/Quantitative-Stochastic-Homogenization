import QuantitativeStochasticHomogenization.AppB.PropositionB14OnePlus

/-!
# Proposition B.14, all nonnegative real orders

Definitions B.2 and B.3 supply respectively the integer and the
noninteger positive-order norms. At a real order α≥0 use m=⌊α⌋ and,
if α is nonintegral, its fractional part α−m. The integer and higher
fractional extension theorems therefore give the printed real-order
statement with one bounded linear extension at each α.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace QSH

variable {d : ℕ}

/-- Sobolev membership with the weak derivative family, using the
integer-order space at integers and Definition B.3 at other orders. -/
def IsWαp (U : Set (Vec d)) (p : ℝ≥0∞) (α : ℝ) (u : Vec d → ℝ)
    (g : List (Fin d) → Vec d → ℝ) : Prop :=
  if α = (⌊α⌋₊ : ℝ) then IsWkp U p ⌊α⌋₊ u g
  else IsWkαp U p ⌊α⌋₊ (α-⌊α⌋₊) u g

/-- The exact corresponding real-order norm, using (B.1) and (B.3). -/
def wαpNorm (U : Set (Vec d)) (p : ℝ≥0∞) (α : ℝ)
    (g : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  if α = (⌊α⌋₊ : ℝ) then wkpNorm U p ⌊α⌋₊ g
  else fractionalSobolevNormOn ⌊α⌋₊ (α-⌊α⌋₊) p U g

/-- **Proposition B.14 (Extension theorem)** (pp. 469–470).
For a bounded Lipschitz domain U, α≥0, 1<p<∞, the restriction operator
has a bounded linear right inverse at the full Sobolev order α.
Weak derivatives and the norm use the list convention of Definitions B.2
and B.3. -/
def proposition_B_14_statement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (α : ℝ) (p : ℝ≥0∞), 0 ≤ α → 1 < p → p ≠ ⊤ →
    ∀ U : Set (Vec d), Bornology.IsBounded U → IsLipschitzDomain U →
      ∃ (C : ℝ) (Ext : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)), 0 ≤ C ∧
        ∀ u g, IsWαp U p α u g →
          ∃ G, IsWαp univ p α (Ext u) G ∧ Ext u =ᵐ[volume.restrict U] u ∧
            wαpNorm univ p α G ≤ ENNReal.ofReal C * wαpNorm U p α g

/-- No printed proof (the cited [124, Chap. VI, Theorem 5] and
[47, Theorem 5.4] are unavailable); standard argument, reconstructed,
not compared with the sources. No deviation row. -/
theorem proposition_B_14 : proposition_B_14_statement := by
  intro d hd α p hα hp hpTop U hUb hU
  by_cases hαint : α = (⌊α⌋₊ : ℝ)
  · obtain ⟨C,E,hC,H⟩ := proposition_B_14_k d hd ⌊α⌋₊ p hp hpTop U hUb hU
    refine ⟨C,E,hC,fun u g hu => ?_⟩
    rw [IsWαp,ite_eq_left hαint] at hu
    obtain ⟨G,hG,he,hGb⟩ := H u g hu
    refine ⟨G,?_,he,?_⟩
    · rw [IsWαp,ite_eq_left hαint]
      exact hG
    · simp only [wαpNorm,ite_eq_left hαint]
      exact hGb
  · have hβ : 0 < α - (⌊α⌋₊ : ℝ) :=
      sub_pos.2 (lt_of_le_of_ne (Nat.floor_le hα) (Ne.symm hαint))
    have hβ1 : α - (⌊α⌋₊ : ℝ) < 1 := by linarith [Nat.lt_floor_add_one α]
    let r := p.toReal
    have hr : 1 < r := by rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop).2 hp
    have hpr : ENNReal.ofReal r = p := ENNReal.ofReal_toReal hpTop
    obtain ⟨E,C,_,H⟩ := proposition_B_14_higher_fractional (by omega : 0 < d) ⌊α⌋₊ hβ hβ1 hr hUb hU
    rw [hpr] at H
    refine ⟨(C : ℝ),E,NNReal.zero_le_coe,fun u g hu => ?_⟩
    rw [IsWαp,ite_eq_right hαint] at hu
    obtain ⟨G,hG,he,hGb⟩ := H u g hu
    refine ⟨G,?_,he,?_⟩
    · rw [IsWαp,ite_eq_right hαint]
      exact hG
    · simp only [wαpNorm,ite_eq_right hαint]
      simpa only [ENNReal.ofReal_coe_nnreal] using hGb

end QSH
