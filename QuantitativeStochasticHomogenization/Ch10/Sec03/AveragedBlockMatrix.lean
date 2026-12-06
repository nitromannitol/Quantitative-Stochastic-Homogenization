import QuantitativeStochasticHomogenization.Ch10.Sec03.ExpectedSubadditivity
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010Averages

/-!
# Section 10.3: the averaged matrix `Ā_U = E[A*⁻¹(U)]⁻¹`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.3, Definition 10.15 and (10.52).

## Contents

* `expectedBlockMat_coarseStarInv_quad_bounds`: `C⁻¹|X|² ≤ X·E[A*(U)⁻¹]X ≤ C|X|²`, `C = blockBoundConst Λ`,
  for every domain `U` (the bounds of `CubeBounds.lean` pass to the expectation of the bounded
  measurable entries);
* `blockMatVecMul_expectedBlockMat`: `E[M] X = E[M X]` componentwise;
* `averagedBlockMatrix_holds`: the statement `averagedBlockMatrix_statement`, Definition 10.15 and
  (10.52): `Ā_U` is symmetric, `C⁻¹|X|² ≤ X·Ā_UX ≤ C|X|²`, and `Ā_U⁻¹X* = E ⨍_U S(·, U, 0, X*)`
  for every choice of the maximizers (Lemma 10.10, (10.43): `⨍_U S = A*(U)⁻¹X*`).
-/

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec BlockMat BlockCoord blockVecDot blockMatVecMul blockMatEntry
  IsSymmetricBlockMat toFullBlockVec toFullBlockVec_blockMatVecMul)
open _root_.Homogenization.Book.Ch02 (Domain blockMatInv)

variable {d : ℕ} {Λ : ℝ}

/-- The frozen statement of Definition 10.15 and (10.52): for every law satisfying (0.10)-(0.11)
and every domain `U`, `Ā_U = E[A*⁻¹(U)]⁻¹` is symmetric with `C⁻¹ Id ≤ Ā_U ≤ C Id`, `C = C(Λ)`, and
`Ā_U⁻¹ X* = E ⨍_U S(·, U, 0, X*)` for every choice of the maximizers `S(·, U, 0, X*)`. -/
def averagedBlockMatrix_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
    ∀ U : _root_.Homogenization.Book.Ch02.Domain d,
      _root_.Homogenization.IsSymmetricBlockMat (averagedBlockMatrix P U) ∧
      (∀ X : _root_.Homogenization.BlockVec d,
        C⁻¹ * (euclideanSq X.1 + euclideanSq X.2) ≤ _root_.Homogenization.blockVecDot X
            (_root_.Homogenization.blockMatVecMul (averagedBlockMatrix P U) X) ∧
          _root_.Homogenization.blockVecDot X
            (_root_.Homogenization.blockMatVecMul (averagedBlockMatrix P U) X) ≤
            C * (euclideanSq X.1 + euclideanSq X.2)) ∧
      ∀ (Xs : _root_.Homogenization.BlockVec d) (S₁ S₂ : GeneralCoefficientField d Λ → Vec d → Vec d),
        (∀ a : GeneralCoefficientField d Λ,
          a.IsResponseMaximizer (U : Set (Vec d)) 0 0 Xs.1 Xs.2 (S₁ a) (S₂ a)) →
          _root_.Homogenization.blockMatVecMul
              (_root_.Homogenization.Book.Ch02.blockMatInv (averagedBlockMatrix P U)) Xs =
            (fun i => ∫ a, (⨍ x in (U : Set (Vec d)), S₁ a x i) ∂P,
              fun i => ∫ a, (⨍ x in (U : Set (Vec d)), S₂ a x i) ∂P)

variable {P : Measure (GeneralCoefficientField d Λ)}

/-- **(10.40) for `E[A*(U)⁻¹]`**: `C⁻¹|X|² ≤ X·E[A*(U)⁻¹]X ≤ C|X|²` for every domain `U`. -/
theorem expectedBlockMat_coarseStarInv_quad_bounds [IsProbabilityMeasure P] (U : Domain d)
    (X : BlockVec d) :
    (blockBoundConst Λ)⁻¹ * blockVecDot X X ≤
        blockVecDot X (blockMatVecMul (expectedBlockMat P fun a => a.coarseStarInv U) X) ∧
      blockVecDot X (blockMatVecMul (expectedBlockMat P fun a => a.coarseStarInv U) X) ≤
        blockBoundConst Λ * blockVecDot X X :=
  blockVecDot_expectedBlockMat_mem_Icc (M := fun a => a.coarseStarInv U)
    (integrable_blockMatEntry_coarseStarInv U) X fun a => a.coarseStarInv_quad_bounds U X

/-- The coordinates of `E[M] X` are the expectations of those of `M X`. -/
theorem toFullBlockVec_blockMatVecMul_expectedBlockMat {M : GeneralCoefficientField d Λ → BlockMat d}
    (hM : ∀ α β, Integrable (fun a => blockMatEntry (M a) α β) P) (X : BlockVec d)
    (α : BlockCoord d) :
    toFullBlockVec (blockMatVecMul (expectedBlockMat P M) X) α =
      ∫ a, toFullBlockVec (blockMatVecMul (M a) X) α ∂P := by
  simp only [toFullBlockVec_blockMatVecMul, Matrix.mulVec, dotProduct, toFullBlockMat_apply,
    blockMatEntry_expectedBlockMat]
  rw [integral_finsetSum _ fun β _ => (hM α β).mul_const _]
  exact Finset.sum_congr rfl fun β _ => (integral_mul_const _ _).symm

/-- `E[M] X = E[M X]`, componentwise. -/
theorem blockMatVecMul_expectedBlockMat {M : GeneralCoefficientField d Λ → BlockMat d}
    (hM : ∀ α β, Integrable (fun a => blockMatEntry (M a) α β) P) (X : BlockVec d) :
    blockMatVecMul (expectedBlockMat P M) X =
      (fun i => ∫ a, (blockMatVecMul (M a) X).1 i ∂P,
        fun i => ∫ a, (blockMatVecMul (M a) X).2 i ∂P) :=
  Prod.ext (funext fun i => toFullBlockVec_blockMatVecMul_expectedBlockMat hM X (Sum.inl i))
    (funext fun i => toFullBlockVec_blockMatVecMul_expectedBlockMat hM X (Sum.inr i))

/-- **Definition 10.15 and (10.52)**: `averagedBlockMatrix_statement`. -/
theorem averagedBlockMatrix_holds (d : ℕ) (Λ : ℝ) : averagedBlockMatrix_statement d Λ := by
  refine ⟨blockBoundConst Λ, one_le_blockBoundConst Λ, fun P hP U => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hsym : IsSymmetricBlockMat (expectedBlockMat P fun a => a.coarseStarInv U) :=
    isSymmetricBlockMat_expectedBlockMat fun a => a.isSymmetricBlockMat_coarseStarInv U
  obtain ⟨hdet, hinvsym, hb⟩ := blockMatInv_quad_bounds_of_inv_le hsym (one_le_blockBoundConst Λ)
    (fun X => expectedBlockMat_coarseStarInv_quad_bounds U X)
  refine ⟨hinvsym, fun X => ?_, fun Xs S₁ S₂ hS => ?_⟩
  · rw [← blockVecDot_self_eq_euclideanSq X]
    exact hb X
  · unfold averagedBlockMatrix
    rw [blockMatInv_blockMatInv hdet,
      blockMatVecMul_expectedBlockMat (integrable_blockMatEntry_coarseStarInv U)]
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact integral_congr_ae (Eventually.of_forall fun a =>
        ((a.lemma_10_10_average U (hS a)).1 i).symm)
    · exact integral_congr_ae (Eventually.of_forall fun a =>
        ((a.lemma_10_10_average U (hS a)).2 i).symm)

end QSH
