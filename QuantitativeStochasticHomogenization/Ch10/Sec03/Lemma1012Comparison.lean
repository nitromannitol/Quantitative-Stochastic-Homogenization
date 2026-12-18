import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg
import QuantitativeStochasticHomogenization.Ch10.Sec02.LipschitzHodge
import QuantitativeStochasticHomogenization.Ch10.Sec03.ExpectedDecay

/-!
# Lemma 10.12 for an independent comparison bound

p. 408 allows the comparison matrix to have its own
ellipticity bound K. Apply the bounded Lipschitz result with the larger
of K and Λ. The two coefficient fields coincide pointwise and therefore
give the same polarizations and the same supremum in (10.50).
-/

open MeasureTheory
namespace QSH
variable {d : ℕ} {Λ : ℝ}

open _root_.Homogenization in
/-- (10.50) with C depending only on d, Λ and the comparison bound. -/
theorem lemma_10_12_comparison {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Abar : BlockMat d, IsSymmetricBlockMat Abar →
      (∀ X : BlockVec d,
        K⁻¹ * (euclideanSq X.1 + euclideanSq X.2) ≤ blockVecDot X (blockMatVecMul Abar X) ∧
          blockVecDot X (blockMatVecMul Abar X) ≤ K * (euclideanSq X.1 + euclideanSq X.2)) →
      ∀ (a : GeneralCoefficientField d Λ) (U : Set (Vec d)),
        IsLipschitzDomain U → Bornology.IsBounded U →
        BddAbove ((fun X : BlockVec d => Real.sqrt (a.doubleJ U X.1 X.2
          (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2)) '' blockUnitBall d) ∧
        blockFrobeniusDist (a.coarseMatrixOn U) Abar + blockFrobeniusDist (a.coarseStarOn U) Abar ≤
          C * sSup ((fun X : BlockVec d => Real.sqrt (a.doubleJ U X.1 X.2
            (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2)) '' blockUnitBall d) := by
  obtain ⟨C,hC,H⟩ := lemma_10_12_of_isLipschitzDomain (d := d) (Λ := max Λ K)
  refine ⟨C,hC,fun Abar hs hb a U hU hUb => ?_⟩
  have hw : ∀ X : BlockVec d,
      (max Λ K)⁻¹ * (euclideanSq X.1 + euclideanSq X.2) ≤ blockVecDot X (blockMatVecMul Abar X) ∧
      blockVecDot X (blockMatVecMul Abar X) ≤ max Λ K * (euclideanSq X.1 + euclideanSq X.2) := by
    intro X
    have hn : 0 ≤ euclideanSq X.1 + euclideanSq X.2 :=
      add_nonneg (euclideanSq_nonneg X.1) (euclideanSq_nonneg X.2)
    exact ⟨(mul_le_mul_of_nonneg_right
      (inv_anti₀ (one_pos.trans_le hK) (le_max_right Λ K)) hn).trans (hb X).1,
      (hb X).2.trans (mul_le_mul_of_nonneg_right (le_max_right Λ K) hn)⟩
  exact H Abar hs hw (a.relaxEllipticity (le_max_left Λ K)) U hU hUb

end QSH
