import QuantitativeStochasticHomogenization.Ch10.Sec03.Translation
import QuantitativeStochasticHomogenization.Ch10.Sec03.CubeBounds
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010Subadditivity

/-!
# Section 10.3: expected subadditivity, the effective matrix `Ā`, and the defect `τ_n`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.3, (10.45)-(10.51).

## Contents

* (a) `integral_blockJ_triadicCube_succ_le`: `E[J(□_{n+1}, X, X*)] ≤ E[J(□_n, X, X*)]`, from the
  subadditivity of Lemma 10.10 for the `3^d` cells `triadicSubcube n k` of `□_{n+1}` and the
  stationarity of Section 10.3 (`integral_blockJ_shiftDomain`). Consequently the matrices
  `E[A(□_n)]` and `E[A*(□_n)⁻¹]` decrease in the Löwner order
  (`expectedCoarseMatrix_loewner_succ_le`, `expectedCoarseStarInv_loewner_succ_le`).
* (b) `effectiveBlockMatrix_holds`: the statement `effectiveBlockMatrix_statement`, (10.47)-(10.48):
  the monotone bounded quadratic forms `X ↦ X·E[A(□_n)]X` converge, the entries converge by
  polarization, the limit `Ā` is symmetric and `C⁻¹|X|² ≤ X·ĀX ≤ C|X|²`.
* (c) The defect `τ_n` of (10.51): `0 ≤ τ_n` (`blockSubadditivityDefect_nonneg`), the set defining
  `τ_n` is bounded above (`bddAbove_blockSubadditivityDefect`), and `τ_n` is bounded by the
  decrease of the expected quadratic forms on the basis of `ℝ^{2d}`
  (`blockSubadditivityDefect_le_sum_basis`).
-/

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec BlockMat BlockCoord blockVecDot blockMatVecMul blockMatEntry
  blockBasis IsSymmetricBlockMat ofFullBlockMat toFullBlockMat toFullBlockVec BlockMatLoewnerLE
  blockMatEntry_ofFullBlockMat blockBasis_pairing dotProduct_toFullBlockVec blockVecDot_nonneg
  blockVecDot_blockMatVecMul_eq_toLinearMap₂')
open _root_.Homogenization.Book.Ch02 (Domain)

variable {d : ℕ} {Λ : ℝ}

/-! ## Algebra of block matrices and quadratic forms -/

theorem toFullBlockMat_apply (M : BlockMat d) (α β : BlockCoord d) :
    toFullBlockMat M α β = blockMatEntry M α β := by
  cases α <;> cases β <;> rfl

theorem blockVecDot_zero_left (Y : BlockVec d) : blockVecDot 0 Y = 0 := by
  simp [blockVecDot, _root_.Homogenization.vecDot_zero_left]

theorem blockVecDot_zero_right (X : BlockVec d) : blockVecDot X 0 = 0 := by
  simp [blockVecDot, _root_.Homogenization.vecDot_zero_right]

theorem mem_blockUnitBall_iff {X : BlockVec d} : X ∈ blockUnitBall d ↔ blockVecDot X X < 1 := by
  have h := blockVecDot_self_eq_euclideanSq X
  constructor
  · intro hX
    rw [h]
    exact hX
  · intro hX
    rw [h] at hX
    exact hX

/-- The quadratic form of a block matrix as a double sum over the coordinates. -/
theorem blockVecDot_blockMatVecMul_self_eq_sum (M : BlockMat d) (X : BlockVec d) :
    blockVecDot X (blockMatVecMul M X) =
      ∑ α, ∑ β, toFullBlockVec X α * blockMatEntry M α β * toFullBlockVec X β := by
  rw [blockVecDot_blockMatVecMul_eq_toLinearMap₂', Matrix.toLinearMap₂'_apply]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [smul_eq_mul, smul_eq_mul, toFullBlockMat_apply]
  ring

/-- If the entries of `M n` converge to those of `M'`, the quadratic forms converge. -/
theorem tendsto_blockVecDot_blockMatVecMul {M : ℕ → BlockMat d} {M' : BlockMat d}
    (h : ∀ α β, Tendsto (fun n => blockMatEntry (M n) α β) atTop (𝓝 (blockMatEntry M' α β)))
    (X : BlockVec d) :
    Tendsto (fun n => blockVecDot X (blockMatVecMul (M n) X)) atTop
      (𝓝 (blockVecDot X (blockMatVecMul M' X))) := by
  simp only [blockVecDot_blockMatVecMul_self_eq_sum]
  exact tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ =>
    ((h α β).const_mul _).mul_const _

/-- **Trace bound**: a symmetric positive semidefinite block matrix satisfies
`X·MX ≤ |X|² Σ_α e_α·M e_α`. -/
theorem quad_le_sum_basis {M : BlockMat d} (hM : IsSymmetricBlockMat M)
    (h0 : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul M X)) (X : BlockVec d) :
    blockVecDot X (blockMatVecMul M X) ≤
      blockVecDot X X * ∑ α, blockVecDot (blockBasis α) (blockMatVecMul M (blockBasis α)) := by
  simp only [blockBasis_pairing]
  have hdiag : ∀ α, 0 ≤ blockMatEntry M α α := fun α => by
    have := h0 (blockBasis α)
    rwa [blockBasis_pairing] at this
  have hentry : ∀ α β, |blockMatEntry M α β| ≤
      Real.sqrt (blockMatEntry M α α) * Real.sqrt (blockMatEntry M β β) := by
    intro α β
    have hcs := sq_blockVecDot_blockMatVecMul_le hM h0 (blockBasis β) (blockBasis α)
    simp only [blockBasis_pairing] at hcs
    rw [← Real.sqrt_mul (hdiag α)]
    exact Real.abs_le_sqrt hcs
  have hXX : blockVecDot X X = ∑ α, toFullBlockVec X α ^ 2 := by
    rw [← dotProduct_toFullBlockVec]
    simp only [dotProduct, sq]
  rw [blockVecDot_blockMatVecMul_self_eq_sum, hXX]
  generalize toFullBlockVec X = x
  have e1 : ∑ α, |x α| ^ 2 = ∑ α, x α ^ 2 := Finset.sum_congr rfl fun α _ => sq_abs _
  have e2 : ∑ α, Real.sqrt (blockMatEntry M α α) ^ 2 = ∑ α, blockMatEntry M α α :=
    Finset.sum_congr rfl fun α _ => Real.sq_sqrt (hdiag α)
  calc ∑ α, ∑ β, x α * blockMatEntry M α β * x β
      ≤ ∑ α, ∑ β, (|x α| * Real.sqrt (blockMatEntry M α α)) *
          (|x β| * Real.sqrt (blockMatEntry M β β)) := by
        refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_
        have hb := hentry α β
        calc x α * blockMatEntry M α β * x β ≤ |x α * blockMatEntry M α β * x β| := le_abs_self _
          _ = |x α| * |blockMatEntry M α β| * |x β| := by rw [abs_mul, abs_mul]
          _ ≤ |x α| * (Real.sqrt (blockMatEntry M α α) * Real.sqrt (blockMatEntry M β β)) *
              |x β| := by gcongr
          _ = (|x α| * Real.sqrt (blockMatEntry M α α)) *
              (|x β| * Real.sqrt (blockMatEntry M β β)) := by ring
    _ = (∑ α, |x α| * Real.sqrt (blockMatEntry M α α)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
    _ ≤ (∑ α, |x α| ^ 2) * ∑ α, Real.sqrt (blockMatEntry M α α) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ α, x α ^ 2) * ∑ α, blockMatEntry M α α := by rw [e1, e2]

/-- **Trace bound for a decrease**: if `A ≥ B` are symmetric in the Löwner order,
`X·AX - X·BX ≤ |X|² Σ_α (e_α·Ae_α - e_α·Be_α)`. -/
theorem quad_sub_le_sum_basis {A B : BlockMat d} (hA : IsSymmetricBlockMat A)
    (hB : IsSymmetricBlockMat B)
    (hAB : ∀ X : BlockVec d,
      blockVecDot X (blockMatVecMul B X) ≤ blockVecDot X (blockMatVecMul A X))
    (X : BlockVec d) :
    blockVecDot X (blockMatVecMul A X) - blockVecDot X (blockMatVecMul B X) ≤
      blockVecDot X X * ∑ α, (blockVecDot (blockBasis α) (blockMatVecMul A (blockBasis α)) -
        blockVecDot (blockBasis α) (blockMatVecMul B (blockBasis α))) := by
  have hsub := _root_.Homogenization.blockVecDot_blockMatVecMul_sub_eq_ofFullBlockMat_sub A B
  have h := quad_le_sum_basis
    (_root_.Homogenization.isSymmetricBlockMat_ofFullBlockMat_sub hA hB)
    (fun Y => by rw [← hsub]; linarith [hAB Y]) X
  simpa only [← hsub] using h

/-! ## The cells of the triadic partition -/

/-- The cell `3^n (k - 1) + □_n` of `□_{n+1}` as a domain. -/
def subcubeDomain (d n : ℕ) (k : Fin d → Fin 3) : Domain d :=
  shiftDomain (triadicCubeDomain d n) (latticeShift (subcubeOffset n k))

theorem coe_subcubeDomain (n : ℕ) (k : Fin d → Fin 3) :
    ((subcubeDomain d n k : Domain d) : Set (Vec d)) = triadicSubcube n k := by
  ext x
  exact _root_.Homogenization.mem_translateSet_iff_sub_mem
    (z := latticeShift (subcubeOffset n k)) (U := triadicCube d n)

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-- **Subadditivity (10.44) for the partition of `□_{n+1}`**: `J(□_{n+1}, X, X*)` is at most the
mean of the `J(z + □_n, X, X*)` over the `3^d` cells. -/
theorem blockJ_triadicCube_succ_le_sum (n : ℕ) (X Xs : BlockVec d) :
    a.blockJ (triadicCube d (n + 1)) X Xs ≤
      ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * a.blockJ (triadicSubcube n k) X Xs := by
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin d → Fin 3 =>
      ((subcubeDomain d n k : Domain d) : Set (Vec d))) := by
    intro k k' hkk'
    have h := pairwise_disjoint_triadicSubcube (d := d) n hkk'
    simpa only [Function.onFun, coe_subcubeDomain] using h
  have hsub : ∀ k : Fin d → Fin 3, ((subcubeDomain d n k : Domain d) : Set (Vec d)) ⊆
      ((triadicCubeDomain d (n + 1) : Domain d) : Set (Vec d)) := fun k => by
    rw [coe_subcubeDomain, coe_triadicCubeDomain]
    exact triadicSubcube_subset n k
  have hcover : volume (((triadicCubeDomain d (n + 1) : Domain d) : Set (Vec d)) \
      ⋃ k : Fin d → Fin 3, ((subcubeDomain d n k : Domain d) : Set (Vec d))) = 0 := by
    simp only [coe_subcubeDomain, coe_triadicCubeDomain]
    exact volume_triadicCube_diff n
  have h := a.lemma_10_10_subadditive (triadicCubeDomain d (n + 1)) (subcubeDomain d n) hdisj hsub
    hcover X.1 X.2 Xs.1 Xs.2
  simp only [coe_subcubeDomain, coe_triadicCubeDomain, volumeReal_triadicSubcube_div] at h
  exact h

end GeneralCoefficientField

/-! ## Integrability and expectations of matrices -/

section Expected

variable {P : Measure (GeneralCoefficientField d Λ)}

/-- `J(D, X, X*)` is integrable. -/
theorem integrable_blockJ [IsFiniteMeasure P] (D : Domain d) (X Xs : BlockVec d) :
    Integrable (fun a : GeneralCoefficientField d Λ => a.blockJ (D : Set (Vec d)) X Xs) P :=
  Integrable.of_bound (measurable_blockJ_general D X Xs).aestronglyMeasurable
    (blockBoundConst Λ * (blockVecDot X X + blockVecDot Xs Xs))
    (Eventually.of_forall fun a => by
      rw [Real.norm_of_nonneg (a.blockJ_nonneg D X Xs)]
      exact a.blockJ_le D X Xs)

theorem integrable_blockMatEntry_coarseMatrix [IsFiniteMeasure P] (D : Domain d)
    (α β : BlockCoord d) :
    Integrable (fun a : GeneralCoefficientField d Λ => blockMatEntry (a.coarseMatrix D) α β) P :=
  Integrable.of_bound (measurable_blockMatEntry_coarseMatrix_general D α β).aestronglyMeasurable
    (blockBoundConst Λ)
    (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs]
      exact a.abs_blockMatEntry_coarseMatrix_le D α β)

theorem integrable_blockMatEntry_coarseStarInv [IsFiniteMeasure P] (D : Domain d)
    (α β : BlockCoord d) :
    Integrable (fun a : GeneralCoefficientField d Λ => blockMatEntry (a.coarseStarInv D) α β) P :=
  Integrable.of_bound (measurable_blockMatEntry_coarseStarInv_general D α β).aestronglyMeasurable
    (blockBoundConst Λ)
    (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs]
      exact a.abs_blockMatEntry_coarseStarInv_le D α β)

theorem blockMatEntry_expectedBlockMat (M : GeneralCoefficientField d Λ → BlockMat d)
    (α β : BlockCoord d) :
    blockMatEntry (expectedBlockMat P M) α β = ∫ a, blockMatEntry (M a) α β ∂P := by
  simp only [expectedBlockMat, blockMatEntry_ofFullBlockMat, Matrix.of_apply]

theorem integrable_blockVecDot_blockMatVecMul {M : GeneralCoefficientField d Λ → BlockMat d}
    (hM : ∀ α β, Integrable (fun a => blockMatEntry (M a) α β) P) (X : BlockVec d) :
    Integrable (fun a => blockVecDot X (blockMatVecMul (M a) X)) P := by
  simp only [blockVecDot_blockMatVecMul_self_eq_sum]
  exact integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
    ((hM α β).const_mul _).mul_const _

/-- The quadratic form of `E[M]` is `E` of the quadratic form of `M`. -/
theorem blockVecDot_expectedBlockMat {M : GeneralCoefficientField d Λ → BlockMat d}
    (hM : ∀ α β, Integrable (fun a => blockMatEntry (M a) α β) P) (X : BlockVec d) :
    blockVecDot X (blockMatVecMul (expectedBlockMat P M) X) =
      ∫ a, blockVecDot X (blockMatVecMul (M a) X) ∂P := by
  simp only [blockVecDot_blockMatVecMul_self_eq_sum, blockMatEntry_expectedBlockMat]
  rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ =>
    ((hM α β).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_finsetSum _ fun β _ => ((hM α β).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [integral_mul_const, integral_const_mul]

theorem isSymmetricBlockMat_expectedBlockMat {M : GeneralCoefficientField d Λ → BlockMat d}
    (hM : ∀ a, IsSymmetricBlockMat (M a)) : IsSymmetricBlockMat (expectedBlockMat P M) :=
  fun α β => by
    rw [blockMatEntry_expectedBlockMat, blockMatEntry_expectedBlockMat]
    exact integral_congr_ae (Eventually.of_forall fun a => hM a α β)

/-- Quadratic bounds pass to the expectation. -/
theorem blockVecDot_expectedBlockMat_mem_Icc [IsProbabilityMeasure P]
    {M : GeneralCoefficientField d Λ → BlockMat d}
    (hM : ∀ α β, Integrable (fun a => blockMatEntry (M a) α β) P) (X : BlockVec d) {c C : ℝ}
    (h : ∀ a, c ≤ blockVecDot X (blockMatVecMul (M a) X) ∧
      blockVecDot X (blockMatVecMul (M a) X) ≤ C) :
    c ≤ blockVecDot X (blockMatVecMul (expectedBlockMat P M) X) ∧
      blockVecDot X (blockMatVecMul (expectedBlockMat P M) X) ≤ C := by
  rw [blockVecDot_expectedBlockMat hM X]
  refine ⟨?_, ?_⟩
  · have := integral_mono (integrable_const c) (integrable_blockVecDot_blockMatVecMul hM X)
      fun a => (h a).1
    simpa using this
  · have := integral_mono (integrable_blockVecDot_blockMatVecMul hM X) (integrable_const C)
      fun a => (h a).2
    simpa using this

/-- The matrix `E[A*(□_n)⁻¹]`. -/
def expectedCoarseStarInv (P : Measure (GeneralCoefficientField d Λ)) (n : ℕ) : BlockMat d :=
  expectedBlockMat P fun a => a.coarseStarInv (triadicCubeDomain d n)

theorem isSymmetricBlockMat_expectedCoarseMatrix (n : ℕ) :
    IsSymmetricBlockMat (expectedCoarseMatrix P n) :=
  isSymmetricBlockMat_expectedBlockMat fun a => a.isSymmetricBlockMat_coarseMatrix _

theorem isSymmetricBlockMat_expectedCoarseStarInv (n : ℕ) :
    IsSymmetricBlockMat (expectedCoarseStarInv P n) :=
  isSymmetricBlockMat_expectedBlockMat fun a => a.isSymmetricBlockMat_coarseStarInv _

/-- **(10.40) for `E[A(□_n)]`**: `C⁻¹|X|² ≤ X·E[A(□_n)]X ≤ C|X|²`. -/
theorem expectedCoarseMatrix_quad_bounds [IsProbabilityMeasure P] (n : ℕ) (X : BlockVec d) :
    (blockBoundConst Λ)⁻¹ * blockVecDot X X ≤
        blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) ∧
      blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) ≤
        blockBoundConst Λ * blockVecDot X X :=
  blockVecDot_expectedBlockMat_mem_Icc
    (M := fun a => a.coarseMatrix (triadicCubeDomain d n))
    (integrable_blockMatEntry_coarseMatrix _) X fun a => a.coarseMatrix_quad_bounds _ X

end Expected

/-! ## (a) Expected subadditivity -/

section Subadditivity

variable {P : Measure (GeneralCoefficientField d Λ)}

/-- **Stationarity and subadditivity (10.45)**: `E[J(□_{n+1}, X, X*)] ≤ E[J(□_n, X, X*)]`. -/
theorem integral_blockJ_triadicCube_succ_le (hP : GeneralLawHypotheses P) (n : ℕ)
    (X Xs : BlockVec d) :
    ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P ≤ ∫ a, a.blockJ (triadicCube d n) X Xs ∂P := by
  have : IsProbabilityMeasure P := hP.1
  have hint : ∀ D : Domain d,
      Integrable (fun a : GeneralCoefficientField d Λ => a.blockJ (D : Set (Vec d)) X Xs) P :=
    fun D => integrable_blockJ D X Xs
  have hintS : ∀ k : Fin d → Fin 3,
      Integrable (fun a : GeneralCoefficientField d Λ => a.blockJ (triadicSubcube n k) X Xs) P :=
    fun k => by simpa only [coe_subcubeDomain] using hint (subcubeDomain d n k)
  have hsub : ∀ k : Fin d → Fin 3, ∫ a, a.blockJ (triadicSubcube n k) X Xs ∂P =
      ∫ a, a.blockJ (triadicCube d n) X Xs ∂P := fun k => by
    have h := integral_blockJ_shiftDomain (triadicCubeDomain d n) hP (subcubeOffset n k) X Xs
    have e : (triadicSubcube n k : Set (Vec d)) =
        ((subcubeDomain d n k : Domain d) : Set (Vec d)) := (coe_subcubeDomain n k).symm
    rw [e]
    exact h
  calc ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P
      ≤ ∫ a, ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * a.blockJ (triadicSubcube n k) X Xs ∂P :=
        integral_mono (hint (triadicCubeDomain d (n + 1)))
          (integrable_finsetSum _ fun k _ => (hintS k).const_mul _)
          fun a => a.blockJ_triadicCube_succ_le_sum n X Xs
    _ = ∑ k : Fin d → Fin 3, (1 / 3 ^ d : ℝ) * ∫ a, a.blockJ (triadicSubcube n k) X Xs ∂P := by
        rw [integral_finsetSum _ fun k _ => (hintS k).const_mul _]
        exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    _ = ∫ a, a.blockJ (triadicCube d n) X Xs ∂P := by
        simp only [hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        field_simp

/-- `E[J(□_n, X, X*)]` in terms of `E[A(□_n)]` and `E[A*(□_n)⁻¹]`, from (10.41). -/
theorem integral_blockJ_triadicCube_eq [IsProbabilityMeasure P] (n : ℕ) (X Xs : BlockVec d) :
    ∫ a, a.blockJ (triadicCube d n) X Xs ∂P =
      (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) +
        (1 / 2 : ℝ) * blockVecDot Xs (blockMatVecMul (expectedCoarseStarInv P n) Xs) -
          blockVecDot X Xs := by
  have h1 := integrable_blockVecDot_blockMatVecMul
    (M := fun a : GeneralCoefficientField d Λ => a.coarseMatrix (triadicCubeDomain d n))
    (integrable_blockMatEntry_coarseMatrix (P := P) _) X
  have h2 := integrable_blockVecDot_blockMatVecMul
    (M := fun a : GeneralCoefficientField d Λ => a.coarseStarInv (triadicCubeDomain d n))
    (integrable_blockMatEntry_coarseStarInv (P := P) _) Xs
  unfold expectedCoarseMatrix expectedCoarseStarInv
  rw [blockVecDot_expectedBlockMat (P := P)
      (integrable_blockMatEntry_coarseMatrix (P := P) (triadicCubeDomain d n)) X,
    blockVecDot_expectedBlockMat (P := P)
      (integrable_blockMatEntry_coarseStarInv (P := P) (triadicCubeDomain d n)) Xs]
  have e : ∀ a : GeneralCoefficientField d Λ, a.blockJ (triadicCube d n) X Xs =
      (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul (a.coarseMatrix (triadicCubeDomain d n)) X) +
        (1 / 2 : ℝ) * blockVecDot Xs (blockMatVecMul (a.coarseStarInv (triadicCubeDomain d n)) Xs) -
          blockVecDot X Xs := fun a => a.blockJ_eq_blockQuad (triadicCubeDomain d n) X Xs
  simp only [e]
  have hsum : Integrable (fun a : GeneralCoefficientField d Λ =>
      (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul (a.coarseMatrix (triadicCubeDomain d n)) X) +
        (1 / 2 : ℝ) * blockVecDot Xs
          (blockMatVecMul (a.coarseStarInv (triadicCubeDomain d n)) Xs)) P := by
    have := (h1.const_mul (1 / 2 : ℝ)).add (h2.const_mul (1 / 2 : ℝ))
    exact this
  rw [integral_sub hsum (integrable_const _), integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const]
  simp

theorem integral_blockJ_triadicCube_zero_right [IsProbabilityMeasure P] (n : ℕ) (X : BlockVec d) :
    ∫ a, a.blockJ (triadicCube d n) X 0 ∂P =
      (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) := by
  rw [integral_blockJ_triadicCube_eq, blockVecDot_zero_left, blockVecDot_zero_right]
  ring

theorem integral_blockJ_triadicCube_zero_left [IsProbabilityMeasure P] (n : ℕ) (Xs : BlockVec d) :
    ∫ a, a.blockJ (triadicCube d n) 0 Xs ∂P =
      (1 / 2 : ℝ) * blockVecDot Xs (blockMatVecMul (expectedCoarseStarInv P n) Xs) := by
  simp only [integral_blockJ_triadicCube_eq, blockVecDot_zero_left]
  ring

/-- **(a), Löwner form**: `E[A(□_{n+1})] ≤ E[A(□_n)]`. -/
theorem expectedCoarseMatrix_loewner_succ_le (hP : GeneralLawHypotheses P) (n : ℕ) :
    BlockMatLoewnerLE (expectedCoarseMatrix P (n + 1)) (expectedCoarseMatrix P n) := by
  have : IsProbabilityMeasure P := hP.1
  intro X
  rw [← integral_blockJ_triadicCube_zero_right (P := P), ← integral_blockJ_triadicCube_zero_right (P := P)]
  exact integral_blockJ_triadicCube_succ_le hP n X 0

/-- **(a), Löwner form**: `E[A*(□_{n+1})⁻¹] ≤ E[A*(□_n)⁻¹]`. -/
theorem expectedCoarseStarInv_loewner_succ_le (hP : GeneralLawHypotheses P) (n : ℕ) :
    BlockMatLoewnerLE (expectedCoarseStarInv P (n + 1)) (expectedCoarseStarInv P n) := by
  have : IsProbabilityMeasure P := hP.1
  intro Xs
  rw [← integral_blockJ_triadicCube_zero_left (P := P), ← integral_blockJ_triadicCube_zero_left (P := P)]
  exact integral_blockJ_triadicCube_succ_le hP n 0 Xs

end Subadditivity

/-! ## (b) The effective matrix -/

section Effective

variable {P : Measure (GeneralCoefficientField d Λ)}

/-- The quadratic forms `X·E[A(□_n)]X` converge. -/
theorem exists_tendsto_expectedCoarseMatrix_quad (hP : GeneralLawHypotheses P) (X : BlockVec d) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X))
      atTop (𝓝 L) := by
  have : IsProbabilityMeasure P := hP.1
  have hanti : Antitone
      (fun n : ℕ => blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X)) :=
    antitone_nat_of_succ_le fun n => by
      have := expectedCoarseMatrix_loewner_succ_le hP n X
      show blockVecDot X (blockMatVecMul (expectedCoarseMatrix P (n + 1)) X) ≤
        blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X)
      linarith
  have hbdd : BddBelow (Set.range
      fun n : ℕ => blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (mul_nonneg (inv_nonneg.mpr (blockBoundConst_pos Λ).le) (blockVecDot_nonneg X)).trans
      (expectedCoarseMatrix_quad_bounds n X).1
  exact ⟨_, tendsto_atTop_ciInf hanti hbdd⟩

/-- The entries of `E[A(□_n)]` converge, by polarization. -/
theorem exists_tendsto_blockMatEntry_expectedCoarseMatrix (hP : GeneralLawHypotheses P)
    (α β : BlockCoord d) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => blockMatEntry (expectedCoarseMatrix P n) α β) atTop (𝓝 L) := by
  obtain ⟨L1, h1⟩ := exists_tendsto_expectedCoarseMatrix_quad hP (blockBasis α + blockBasis β)
  obtain ⟨L2, h2⟩ := exists_tendsto_expectedCoarseMatrix_quad hP (blockBasis α)
  obtain ⟨L3, h3⟩ := exists_tendsto_expectedCoarseMatrix_quad hP (blockBasis β)
  refine ⟨(1 / 2 : ℝ) * L1 - (1 / 2 : ℝ) * L2 - (1 / 2 : ℝ) * L3, ?_⟩
  refine (((h1.const_mul (1 / 2 : ℝ)).sub (h2.const_mul (1 / 2 : ℝ))).sub
    (h3.const_mul (1 / 2 : ℝ))).congr fun n => ?_
  exact (GeneralCoefficientField.blockMatEntry_eq_polarization
    (isSymmetricBlockMat_expectedCoarseMatrix (P := P) n) α β).symm

theorem blockMatEntry_effectiveBlockMatrix (α β : BlockCoord d) :
    blockMatEntry (effectiveBlockMatrix P) α β =
      limUnder atTop fun n : ℕ => blockMatEntry (expectedCoarseMatrix P n) α β := by
  simp only [effectiveBlockMatrix, blockMatEntry_ofFullBlockMat, Matrix.of_apply]

/-- **(10.47)**: the entries of `E[A(□_n)]` converge to those of `Ā`. -/
theorem tendsto_blockMatEntry_effectiveBlockMatrix (hP : GeneralLawHypotheses P)
    (α β : BlockCoord d) :
    Tendsto (fun n : ℕ => blockMatEntry (expectedCoarseMatrix P n) α β) atTop
      (𝓝 (blockMatEntry (effectiveBlockMatrix P) α β)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_blockMatEntry_expectedCoarseMatrix hP α β
  rw [blockMatEntry_effectiveBlockMatrix, hL.limUnder_eq]
  exact hL

/-- The frozen statement of (10.47)-(10.48): the limit defining `Ā` exists, `Ā` is symmetric and
`C⁻¹ Id ≤ Ā ≤ C Id`, with `C = C(Λ)`. (Copy of the statement fixed before the proof.) -/
def effectiveBlockMatrix_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
    (∀ α β : _root_.Homogenization.BlockCoord d,
      Tendsto (fun n : ℕ =>
        _root_.Homogenization.blockMatEntry (expectedCoarseMatrix P n) α β) atTop
        (𝓝 (_root_.Homogenization.blockMatEntry (effectiveBlockMatrix P) α β))) ∧
    _root_.Homogenization.IsSymmetricBlockMat (effectiveBlockMatrix P) ∧
    ∀ X : _root_.Homogenization.BlockVec d,
      C⁻¹ * (euclideanSq X.1 + euclideanSq X.2) ≤ _root_.Homogenization.blockVecDot X
          (_root_.Homogenization.blockMatVecMul (effectiveBlockMatrix P) X) ∧
        _root_.Homogenization.blockVecDot X
          (_root_.Homogenization.blockMatVecMul (effectiveBlockMatrix P) X) ≤
          C * (euclideanSq X.1 + euclideanSq X.2)

/-- **(10.47)-(10.48)**: `effectiveBlockMatrix_statement`. -/
theorem effectiveBlockMatrix_holds (d : ℕ) (Λ : ℝ) : effectiveBlockMatrix_statement d Λ := by
  refine ⟨blockBoundConst Λ, one_le_blockBoundConst Λ, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hT := tendsto_blockMatEntry_effectiveBlockMatrix hP
  refine ⟨hT, ?_, fun X => ?_⟩
  · intro α β
    exact tendsto_nhds_unique (hT α β)
      (Tendsto.congr (fun n => isSymmetricBlockMat_expectedCoarseMatrix (P := P) n β α) (hT β α))
  · have hq := tendsto_blockVecDot_blockMatVecMul hT X
    have e := blockVecDot_self_eq_euclideanSq X
    rw [← e]
    exact ⟨ge_of_tendsto hq (Eventually.of_forall fun n =>
        (expectedCoarseMatrix_quad_bounds n X).1),
      le_of_tendsto hq (Eventually.of_forall fun n => (expectedCoarseMatrix_quad_bounds n X).2)⟩

end Effective

/-! ## (c) The subadditivity defect -/

section Defect

variable {P : Measure (GeneralCoefficientField d Λ)}

theorem integral_blockJ_triadicCube_sub_nonneg (hP : GeneralLawHypotheses P) (n : ℕ)
    (X Xs : BlockVec d) :
    0 ≤ ∫ a, a.blockJ (triadicCube d n) X Xs ∂P -
      ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P :=
  sub_nonneg.mpr (integral_blockJ_triadicCube_succ_le hP n X Xs)

theorem integral_blockJ_triadicCube_le [IsProbabilityMeasure P] (n : ℕ) {X Xs : BlockVec d}
    (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d) :
    ∫ a, a.blockJ (triadicCube d n) X Xs ∂P ≤ 2 * blockBoundConst Λ := by
  have h : ∫ a, a.blockJ (triadicCube d n) X Xs ∂P ≤ ∫ _, 2 * blockBoundConst Λ ∂P :=
    integral_mono (integrable_blockJ (triadicCubeDomain d n) X Xs) (integrable_const _)
      fun a => a.blockJ_triadicCube_le_of_mem_blockUnitBall n hX hXs
  simpa using h

/-- The set defining `τ_n` is bounded above by `2C`. -/
theorem bddAbove_blockSubadditivityDefect (hP : GeneralLawHypotheses P) (n : ℕ) :
    BddAbove (Set.range fun XXs : blockUnitBall d × blockUnitBall d =>
      (∫ a, a.blockJ (triadicCube d n) XXs.1 XXs.2 ∂P -
        ∫ a, a.blockJ (triadicCube d (n + 1)) XXs.1 XXs.2 ∂P)) := by
  have : IsProbabilityMeasure P := hP.1
  refine ⟨2 * blockBoundConst Λ, ?_⟩
  rintro _ ⟨⟨⟨X, hX⟩, ⟨Xs, hXs⟩⟩, rfl⟩
  have h1 := integral_blockJ_triadicCube_le (P := P) n hX hXs
  have h2 : 0 ≤ ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P :=
    integral_nonneg fun a => a.blockJ_triadicCube_nonneg (n + 1) X Xs
  have key : ∫ a, a.blockJ (triadicCube d n) X Xs ∂P -
      ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P ≤ 2 * blockBoundConst Λ := by linarith
  exact key

/-- **(c)**: `0 ≤ τ_n`. -/
theorem blockSubadditivityDefect_nonneg (hP : GeneralLawHypotheses P) (n : ℕ) :
    0 ≤ blockSubadditivityDefect P n := by
  have h0 : (0 : BlockVec d) ∈ blockUnitBall d :=
    mem_blockUnitBall_iff.mpr (by rw [blockVecDot_zero_left]; exact one_pos)
  unfold blockSubadditivityDefect
  exact le_trans (integral_blockJ_triadicCube_sub_nonneg hP n 0 0)
    (le_ciSup (bddAbove_blockSubadditivityDefect hP n) ((⟨0, h0⟩, ⟨0, h0⟩) :
      blockUnitBall d × blockUnitBall d))

theorem integral_blockJ_triadicCube_sub_eq [IsProbabilityMeasure P] (n : ℕ) (X Xs : BlockVec d) :
    ∫ a, a.blockJ (triadicCube d n) X Xs ∂P - ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P =
      (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) -
        blockVecDot X (blockMatVecMul (expectedCoarseMatrix P (n + 1)) X)) +
      (1 / 2 : ℝ) * (blockVecDot Xs (blockMatVecMul (expectedCoarseStarInv P n) Xs) -
        blockVecDot Xs (blockMatVecMul (expectedCoarseStarInv P (n + 1)) Xs)) := by
  rw [integral_blockJ_triadicCube_eq, integral_blockJ_triadicCube_eq]
  ring

theorem integral_blockJ_triadicCube_sub_zero_right [IsProbabilityMeasure P] (n : ℕ)
    (X : BlockVec d) :
    ∫ a, a.blockJ (triadicCube d n) X 0 ∂P - ∫ a, a.blockJ (triadicCube d (n + 1)) X 0 ∂P =
      (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) -
        blockVecDot X (blockMatVecMul (expectedCoarseMatrix P (n + 1)) X)) := by
  rw [integral_blockJ_triadicCube_zero_right, integral_blockJ_triadicCube_zero_right]
  ring

theorem integral_blockJ_triadicCube_sub_zero_left [IsProbabilityMeasure P] (n : ℕ)
    (Xs : BlockVec d) :
    ∫ a, a.blockJ (triadicCube d n) 0 Xs ∂P - ∫ a, a.blockJ (triadicCube d (n + 1)) 0 Xs ∂P =
      (1 / 2 : ℝ) * (blockVecDot Xs (blockMatVecMul (expectedCoarseStarInv P n) Xs) -
        blockVecDot Xs (blockMatVecMul (expectedCoarseStarInv P (n + 1)) Xs)) := by
  rw [integral_blockJ_triadicCube_zero_left, integral_blockJ_triadicCube_zero_left]
  ring

/-- **(c)**: `τ_n` is bounded by the decrease of the expected quadratic forms on the basis
`e_α` of `ℝ^{2d}`:
`τ_n ≤ Σ_α [(E J(□_n, e_α, 0) - E J(□_{n+1}, e_α, 0)) + (E J(□_n, 0, e_α) - E J(□_{n+1}, 0, e_α))]`,
where `E J(□_n, X, 0) = ½ X·E[A(□_n)]X` and `E J(□_n, 0, X*) = ½ X*·E[A*(□_n)⁻¹]X*`. -/
theorem blockSubadditivityDefect_le_sum_basis (hP : GeneralLawHypotheses P) (n : ℕ) :
    blockSubadditivityDefect P n ≤ ∑ α : BlockCoord d,
      ((∫ a, a.blockJ (triadicCube d n) (blockBasis α) 0 ∂P -
          ∫ a, a.blockJ (triadicCube d (n + 1)) (blockBasis α) 0 ∂P) +
        (∫ a, a.blockJ (triadicCube d n) 0 (blockBasis α) ∂P -
          ∫ a, a.blockJ (triadicCube d (n + 1)) 0 (blockBasis α) ∂P)) := by
  have : IsProbabilityMeasure P := hP.1
  have h0 : (0 : BlockVec d) ∈ blockUnitBall d :=
    mem_blockUnitBall_iff.mpr (by rw [blockVecDot_zero_left]; exact one_pos)
  have : Nonempty (blockUnitBall d × blockUnitBall d) := ⟨(⟨0, h0⟩, ⟨0, h0⟩)⟩
  have hAB : ∀ X : BlockVec d,
      blockVecDot X (blockMatVecMul (expectedCoarseMatrix P (n + 1)) X) ≤
        blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) := fun X => by
    have := expectedCoarseMatrix_loewner_succ_le hP n X
    linarith
  have hBB : ∀ X : BlockVec d,
      blockVecDot X (blockMatVecMul (expectedCoarseStarInv P (n + 1)) X) ≤
        blockVecDot X (blockMatVecMul (expectedCoarseStarInv P n) X) := fun X => by
    have := expectedCoarseStarInv_loewner_succ_le hP n X
    linarith
  have hSA : 0 ≤ ∑ α : BlockCoord d,
      (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P n) (blockBasis α)) -
        blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P (n + 1))
          (blockBasis α))) :=
    Finset.sum_nonneg fun α _ => sub_nonneg.mpr (hAB _)
  have hSB : 0 ≤ ∑ α : BlockCoord d,
      (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseStarInv P n) (blockBasis α)) -
        blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseStarInv P (n + 1))
          (blockBasis α))) :=
    Finset.sum_nonneg fun α _ => sub_nonneg.mpr (hBB _)
  unfold blockSubadditivityDefect
  refine ciSup_le fun XXs => ?_
  obtain ⟨⟨X, hX⟩, ⟨Xs, hXs⟩⟩ := XXs
  have hX1 : blockVecDot X X ≤ 1 := (mem_blockUnitBall_iff.mp hX).le
  have hXs1 : blockVecDot Xs Xs ≤ 1 := (mem_blockUnitBall_iff.mp hXs).le
  have hA := quad_sub_le_sum_basis (isSymmetricBlockMat_expectedCoarseMatrix (P := P) n)
    (isSymmetricBlockMat_expectedCoarseMatrix (P := P) (n + 1)) hAB X
  have hB := quad_sub_le_sum_basis (isSymmetricBlockMat_expectedCoarseStarInv (P := P) n)
    (isSymmetricBlockMat_expectedCoarseStarInv (P := P) (n + 1)) hBB Xs
  have hA' := hA.trans (mul_le_of_le_one_left hSA hX1)
  have hB' := hB.trans (mul_le_of_le_one_left hSB hXs1)
  have e := integral_blockJ_triadicCube_sub_eq (P := P) n X Xs
  have hrhs : ∑ α : BlockCoord d,
      ((∫ a, a.blockJ (triadicCube d n) (blockBasis α) 0 ∂P -
          ∫ a, a.blockJ (triadicCube d (n + 1)) (blockBasis α) 0 ∂P) +
        (∫ a, a.blockJ (triadicCube d n) 0 (blockBasis α) ∂P -
          ∫ a, a.blockJ (triadicCube d (n + 1)) 0 (blockBasis α) ∂P)) =
      (1 / 2 : ℝ) * ∑ α : BlockCoord d,
        (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P n) (blockBasis α)) -
          blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P (n + 1))
            (blockBasis α))) +
      (1 / 2 : ℝ) * ∑ α : BlockCoord d,
        (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseStarInv P n) (blockBasis α)) -
          blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseStarInv P (n + 1))
            (blockBasis α))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_blockJ_triadicCube_sub_zero_right, integral_blockJ_triadicCube_sub_zero_left]
  show ∫ a, a.blockJ (triadicCube d n) X Xs ∂P -
    ∫ a, a.blockJ (triadicCube d (n + 1)) X Xs ∂P ≤ _
  rw [hrhs, e]
  linarith

end Defect

end QSH
