import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010

/-!
# Lemma 10.12: the matrices `A(U)` and `A*(U)` are controlled by `J(U, X, Ā X)`

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.3, Lemma 10.12, (10.50): fix `Λ ≥ 1`. There is
`C(Λ, d) < ∞` such that, for every symmetric matrix `Ā ∈ ℝ^{2d×2d}` with `Λ⁻¹ I ≤ Ā ≤ Λ I` and every
domain `U`, `|A*(U) - Ā| + |A(U) - Ā| ≤ C sup_{X ∈ B₁} J(U, X, Ā X)^{1/2}` (`lemma_10_12`), for the
Frobenius norm `blockFrobeniusDist` of a block matrix and the open unit ball `blockUnitBall` of
`ℝ^{2d}`.

The proof is that of Lemma 2.7 (p. 47). By (10.41), for fixed `X`, the minimum of
`X* ↦ J(U, X, X*)` is at `A*(U)X` and
`J(U, X, X*) = ½ X·(A(U) - A*(U))X + ½ (X* - A*X)·A*(U)⁻¹(X* - A*X)`
(`doubleJ_eq_completedSquare`); for fixed `X*`, the minimum of `X ↦ J(U, X, X*)` is at
`A(U)⁻¹X*` and `J(U, X, X*) = ½ X*·(A*(U)⁻¹ - A(U)⁻¹)X* + ½ (X - A⁻¹X*)·A(U)(X - A⁻¹X*)`
(`doubleJ_eq_completedSquare_left`). The first terms are nonnegative by `A* ≤ A` (10.40). Choosing
`X* = ĀX` and `X ∈ B₁` gives `|A*(U) - Ā|² ≤ Cδ` and `|A(U) - Ā|² ≤ Cδ`
(`blockFrobeniusDist_add_le_of_doubleJ_le`, which uses no property of `Ā`); the bounds of `Ā` only
give the bound of `J` (`lemma_10_12`).

Every statement is proved on a set `U` with the Hodge property (the versions `…_of_isL2HodgeSet`,
with `coarseMatrixOn`, `coarseStarOn`, `coarseStarInvOn`; `lemma_10_12_of_isL2HodgeSet`, with the
constant of (10.40), uniform in `U`); the statements for a domain `D` are their special cases. On
sets, the bounds of `A*(U)⁻¹` come from (10.40) by inversion (`blockQuad_inv_bounds`), as "by
(2.11)" in the proof of Lemma 2.7 (p. 47).
-/

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The open unit ball `B₁` of `ℝ^{2d}`: the `X = (p, q)` with `|p|² + |q|² < 1`. -/
def blockUnitBall (d : ℕ) : Set (_root_.Homogenization.BlockVec d) :=
  {X | euclideanSq X.1 + euclideanSq X.2 < 1}

/-- The Frobenius distance `|A - B|` of two `2d × 2d` block matrices: the square root of the sum of
the squares of the `4d²` entries of `A - B`. -/
noncomputable def blockFrobeniusDist (A B : _root_.Homogenization.BlockMat d) : ℝ :=
  Real.sqrt (∑ α, ∑ β, (_root_.Homogenization.blockMatEntry A α β -
    _root_.Homogenization.blockMatEntry B α β) ^ 2)

open _root_.Homogenization

section BlockLinearAlgebra

theorem blockMatVecMul_sub_blockVec (M : BlockMat d) (X Y : BlockVec d) :
    blockMatVecMul M (X - Y) = blockMatVecMul M X - blockMatVecMul M Y := by
  have h := blockMatVecMul_add M (X - Y) Y
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

theorem blockVecDot_sub_left_blockVec (X Y Z : BlockVec d) :
    blockVecDot (X - Y) Z = blockVecDot X Z - blockVecDot Y Z := by
  rw [blockVecDot_comm, blockVecDot_sub_right, blockVecDot_comm Z X, blockVecDot_comm Z Y]

theorem blockQuad_smul (M : BlockMat d) (c : ℝ) (X : BlockVec d) :
    blockVecDot (c • X) (blockMatVecMul M (c • X)) = c ^ 2 * blockVecDot X (blockMatVecMul M X) := by
  rw [blockMatVecMul_smul, blockVecDot_smul_left, blockVecDot_smul_right]
  ring

theorem blockNormSq_smul (c : ℝ) (X : BlockVec d) :
    blockVecDot (c • X) (c • X) = c ^ 2 * blockVecDot X X := by
  rw [blockVecDot_smul_left, blockVecDot_smul_right]
  ring

theorem blockNormSq_swap (X : BlockVec d) : blockVecDot X.swap X.swap = blockVecDot X X := by
  obtain ⟨p, q⟩ := X
  simp only [blockVecDot, Prod.swap_prod_mk]
  ring

theorem blockVecDot_blockBasis_self (α : BlockCoord d) :
    blockVecDot (blockBasis α) (blockBasis α) = 1 := by
  cases α <;> simp [blockBasis, blockVecDot, vecDot_single_left, vecDot_zero_left]

theorem toFullBlockMat_apply_eq (M : BlockMat d) (α β : BlockCoord d) :
    toFullBlockMat M α β = blockMatEntry M α β := by
  cases α <;> cases β <;> rfl

/-- The Cauchy–Schwarz inequality `(w·Mv)² ≤ (w·Mw)(v·Mv)` for a symmetric positive semidefinite
block matrix. -/
theorem sq_blockVecDot_blockMatVecMul_le {M : BlockMat d} (hM : IsSymmetricBlockMat M)
    (hpos : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul M X)) (v w : BlockVec d) :
    blockVecDot w (blockMatVecMul M v) ^ 2 ≤
      blockVecDot w (blockMatVecMul M w) * blockVecDot v (blockMatVecMul M v) := by
  have hs := blockVecDot_blockMatVecMul_comm_of_isSymmetricBlockMat hM v w
  have key : ∀ t : ℝ, 0 ≤ blockVecDot v (blockMatVecMul M v) * (t * t) +
      (2 * blockVecDot w (blockMatVecMul M v)) * t + blockVecDot w (blockMatVecMul M w) := by
    intro t
    have h := hpos (w + t • v)
    simp only [blockMatVecMul_add, blockMatVecMul_smul, blockVecDot_add_left,
      blockVecDot_add_right, blockVecDot_smul_left, blockVecDot_smul_right] at h
    rw [hs] at h
    linarith
  have hd := discrim_le_zero key
  simp only [discrim] at hd
  nlinarith

/-- A symmetric block matrix with `0 ≤ X·MX ≤ c|X|²` satisfies `|MX|² ≤ c²|X|²`. -/
theorem blockNormSq_blockMatVecMul_le {M : BlockMat d} (hM : IsSymmetricBlockMat M) {c : ℝ}
    (h0 : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul M X))
    (h1 : ∀ X : BlockVec d, blockVecDot X (blockMatVecMul M X) ≤ c * blockVecDot X X)
    (v : BlockVec d) :
    blockVecDot (blockMatVecMul M v) (blockMatVecMul M v) ≤ c ^ 2 * blockVecDot v v := by
  have hcs := sq_blockVecDot_blockMatVecMul_le hM h0 v (blockMatVecMul M v)
  have h2 := h1 (blockMatVecMul M v)
  have h3 := h1 v
  have h4 := h0 (blockMatVecMul M v)
  have h5 := h0 v
  have h6 : blockVecDot (blockMatVecMul M v) (blockMatVecMul M (blockMatVecMul M v)) *
      blockVecDot v (blockMatVecMul M v) ≤
      (c * blockVecDot (blockMatVecMul M v) (blockMatVecMul M v)) * (c * blockVecDot v v) :=
    mul_le_mul h2 h3 h5 (h4.trans h2)
  have hS : 0 ≤ blockVecDot (blockMatVecMul M v) (blockMatVecMul M v) := blockVecDot_nonneg _
  rcases hS.eq_or_lt with h7 | h7
  · rw [← h7]
    exact mul_nonneg (sq_nonneg _) (blockVecDot_nonneg _)
  · have h8 : blockVecDot (blockMatVecMul M v) (blockMatVecMul M v) *
        blockVecDot (blockMatVecMul M v) (blockMatVecMul M v) ≤
        (c ^ 2 * blockVecDot v v) * blockVecDot (blockMatVecMul M v) (blockMatVecMul M v) := by
      nlinarith
    exact le_of_mul_le_mul_right h8 h7

/-- **The completed square**: if `S⁻¹` is a symmetric left inverse of `S`, then
`½ X·AX + ½ Y·S⁻¹Y - X·Y = ½ X·(A - S)X + ½ (Y - SX)·S⁻¹(Y - SX)`. -/
theorem blockQuad_completedSquare {A S Si : BlockMat d} (hSi : IsSymmetricBlockMat Si)
    (hinv : ∀ X : BlockVec d, blockMatVecMul Si (blockMatVecMul S X) = X) (X Y : BlockVec d) :
    (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul A X) +
        (1 / 2 : ℝ) * blockVecDot Y (blockMatVecMul Si Y) - blockVecDot X Y =
      (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul A X) - blockVecDot X (blockMatVecMul S X)) +
        (1 / 2 : ℝ) * blockVecDot (Y - blockMatVecMul S X)
          (blockMatVecMul Si (Y - blockMatVecMul S X)) := by
  have h1 := blockVecDot_blockMatVecMul_comm_of_isSymmetricBlockMat hSi Y (blockMatVecMul S X)
  rw [hinv] at h1
  rw [blockMatVecMul_sub_blockVec, hinv, blockVecDot_sub_left_blockVec, blockVecDot_sub_right,
    blockVecDot_sub_right]
  have h2 := blockVecDot_comm (blockMatVecMul S X) X
  have h3 := blockVecDot_comm X Y
  linarith

/-- The reflection `A ↦ [[A₂₂, A₂₁], [A₁₂, A₁₁]]` exchanges the two blocks of a vector. -/
theorem blockQuad_blockReflect (A : BlockMat d) (X : BlockVec d) :
    blockVecDot X (blockMatVecMul (blockReflect A) X) =
      blockVecDot X.swap (blockMatVecMul A X.swap) := by
  obtain ⟨p, q⟩ := X
  simp only [blockVecDot, blockMatVecMul_fst, blockMatVecMul_snd, blockReflect_upperLeft,
    blockReflect_upperRight, blockReflect_lowerLeft, blockReflect_lowerRight, Prod.swap_prod_mk,
    vecDot_add_right]
  ring

/-- If `C⁻¹|X|² ≤ X·AX ≤ C|X|²` then the same holds for the reflection of `A`. -/
theorem blockQuad_blockReflect_bounds {A : BlockMat d} {C : ℝ}
    (h : ∀ X : BlockVec d, C⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul A X) ∧
      blockVecDot X (blockMatVecMul A X) ≤ C * blockVecDot X X) (X : BlockVec d) :
    C⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul (blockReflect A) X) ∧
      blockVecDot X (blockMatVecMul (blockReflect A) X) ≤ C * blockVecDot X X := by
  rw [blockQuad_blockReflect]
  have := h X.swap
  rwa [blockNormSq_swap] at this

theorem blockFrobeniusDist_le_of_abs_sub_le {A B : BlockMat d} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ α β : BlockCoord d, |blockMatEntry A α β - blockMatEntry B α β| ≤ b) :
    blockFrobeniusDist A B ≤ 2 * d * b := by
  unfold blockFrobeniusDist
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc ∑ α : BlockCoord d, ∑ β : BlockCoord d,
        (blockMatEntry A α β - blockMatEntry B α β) ^ 2
      ≤ ∑ _α : BlockCoord d, ∑ _β : BlockCoord d, b ^ 2 :=
        Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ =>
          sq_le_sq' (abs_le.mp (h α β)).1 (abs_le.mp (h α β)).2
    _ = (2 * d * b) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

end BlockLinearAlgebra

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : Book.Ch02.Domain d)

theorem coarseStarInv_eq_blockReflect : a.coarseStarInv D = blockReflect (a.coarseMatrix D) := by
  rw [a.coarseStarInv_eq_coarseStarredBlockMatrixInv D, a.coarseMatrix_eq_coarseBlockMatrix D]
  rfl

theorem isSymmetricBlockMat_coarseMatrixOn (U : Set (Vec d)) :
    IsSymmetricBlockMat (a.coarseMatrixOn U) :=
  QSH.isSymmetricBlockMat_polarBlockMat _

theorem isSymmetricBlockMat_coarseStarInvOn (U : Set (Vec d)) :
    IsSymmetricBlockMat (a.coarseStarInvOn U) :=
  QSH.isSymmetricBlockMat_polarBlockMat _

theorem isSymmetricBlockMat_coarseStarOn (U : Set (Vec d)) :
    IsSymmetricBlockMat (a.coarseStarOn U) := by
  have hsym : (toFullBlockMat (a.coarseStarInvOn U)).IsSymm :=
    isSymm_toFullBlockMat_of_isSymmetricBlockMat (a.isSymmetricBlockMat_coarseStarInvOn U)
  have h : (toFullBlockMat (a.coarseStarInvOn U))⁻¹.IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_nonsing_inv, hsym.eq]
  exact isSymmetricBlockMat_of_isSymm (M := (toFullBlockMat (a.coarseStarInvOn U))⁻¹) h

theorem isSymmetricBlockMat_coarseMatrix : IsSymmetricBlockMat (a.coarseMatrix D) :=
  a.isSymmetricBlockMat_coarseMatrixOn D

theorem isSymmetricBlockMat_coarseStarInv : IsSymmetricBlockMat (a.coarseStarInv D) :=
  a.isSymmetricBlockMat_coarseStarInvOn D

theorem isSymmetricBlockMat_coarseStar : IsSymmetricBlockMat (a.coarseStar D) :=
  a.isSymmetricBlockMat_coarseStarOn D

theorem coarseStarInvOn_mulVec_coarseStarOn_mulVec_of_isL2HodgeSet {U : Set (Vec d)}
    (hU : IsL2HodgeSet U) (X : BlockVec d) :
    blockMatVecMul (a.coarseStarInvOn U) (blockMatVecMul (a.coarseStarOn U) X) = X := by
  obtain ⟨-, -, -, -, hMN⟩ := a.lemma_10_10_posDef_of_isL2HodgeSet hU
  rw [← blockMatVecMul_blockMatMul, hMN, blockMatVecMul_blockIdentity]

theorem coarseStarOn_mulVec_coarseStarInvOn_mulVec_of_isL2HodgeSet {U : Set (Vec d)}
    (hU : IsL2HodgeSet U) (X : BlockVec d) :
    blockMatVecMul (a.coarseStarOn U) (blockMatVecMul (a.coarseStarInvOn U) X) = X := by
  obtain ⟨-, -, -, hMN, -⟩ := a.lemma_10_10_posDef_of_isL2HodgeSet hU
  rw [← blockMatVecMul_blockMatMul, hMN, blockMatVecMul_blockIdentity]

theorem coarseStarInv_mulVec_coarseStar_mulVec (X : BlockVec d) :
    blockMatVecMul (a.coarseStarInv D) (blockMatVecMul (a.coarseStar D) X) = X :=
  a.coarseStarInvOn_mulVec_coarseStarOn_mulVec_of_isL2HodgeSet (isL2HodgeSet_of_domain D) X

/-- **(10.41) for `X ∈ ℝ^{2d}` and `X* = Y`**, on a set with the Hodge property:
`J(U, X, Y) = ½ X·A(U)X + ½ Y·A*(U)⁻¹Y - X·Y`. -/
theorem doubleJ_eq_blockQuad_of_isL2HodgeSet {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    (X Y : BlockVec d) :
    a.doubleJ U X.1 X.2 Y.1 Y.2 =
      (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul (a.coarseMatrixOn U) X) +
        (1 / 2 : ℝ) * blockVecDot Y (blockMatVecMul (a.coarseStarInvOn U) Y) -
          blockVecDot X Y := by
  have h := a.lemma_10_10_quadratic_of_isL2HodgeSet hU X.1 X.2 Y.1 Y.2
  rw [Prod.mk.eta, Prod.mk.eta] at h
  exact h

/-- **(10.41) for `X ∈ ℝ^{2d}` and `X* = Y`**:
`J(U, X, Y) = ½ X·A(U)X + ½ Y·A*(U)⁻¹Y - X·Y`. -/
theorem doubleJ_eq_blockQuad (X Y : BlockVec d) :
    a.doubleJ D X.1 X.2 Y.1 Y.2 =
      (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) +
        (1 / 2 : ℝ) * blockVecDot Y (blockMatVecMul (a.coarseStarInv D) Y) - blockVecDot X Y :=
  a.doubleJ_eq_blockQuad_of_isL2HodgeSet (isL2HodgeSet_of_domain D) X Y

/-- On a set with the Hodge property,
`J(U, X, Y) = ½ X·(A(U) - A*(U))X + ½ (Y - A*(U)X)·A*(U)⁻¹(Y - A*(U)X)`. -/
theorem doubleJ_eq_completedSquare_of_isL2HodgeSet {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    (X Y : BlockVec d) :
    a.doubleJ U X.1 X.2 Y.1 Y.2 =
      (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul (a.coarseMatrixOn U) X) -
          blockVecDot X (blockMatVecMul (a.coarseStarOn U) X)) +
        (1 / 2 : ℝ) * blockVecDot (Y - blockMatVecMul (a.coarseStarOn U) X)
          (blockMatVecMul (a.coarseStarInvOn U) (Y - blockMatVecMul (a.coarseStarOn U) X)) := by
  rw [a.doubleJ_eq_blockQuad_of_isL2HodgeSet hU X Y]
  exact blockQuad_completedSquare (a.isSymmetricBlockMat_coarseStarInvOn U)
    (a.coarseStarInvOn_mulVec_coarseStarOn_mulVec_of_isL2HodgeSet hU) X Y

/-- `J(U, X, Y) = ½ X·(A(U) - A*(U))X + ½ (Y - A*(U)X)·A*(U)⁻¹(Y - A*(U)X)`. -/
theorem doubleJ_eq_completedSquare (X Y : BlockVec d) :
    a.doubleJ D X.1 X.2 Y.1 Y.2 =
      (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) -
          blockVecDot X (blockMatVecMul (a.coarseStar D) X)) +
        (1 / 2 : ℝ) * blockVecDot (Y - blockMatVecMul (a.coarseStar D) X)
          (blockMatVecMul (a.coarseStarInv D) (Y - blockMatVecMul (a.coarseStar D) X)) :=
  a.doubleJ_eq_completedSquare_of_isL2HodgeSet (isL2HodgeSet_of_domain D) X Y

end GeneralCoefficientField

/-- A symmetric block matrix with `0 ≤ X·MX ≤ c|X|²` satisfies `|Mv|² ≤ c v·Mv`; for an invertible
`M` this is the lower bound `c⁻¹|Mv|² ≤ (Mv)·M⁻¹(Mv)` of `M⁻¹`. -/
theorem blockNormSq_blockMatVecMul_le_mul_quad {M : BlockMat d} (hM : IsSymmetricBlockMat M)
    {c : ℝ} (hc : 0 ≤ c) (h0 : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul M X))
    (h1 : ∀ X : BlockVec d, blockVecDot X (blockMatVecMul M X) ≤ c * blockVecDot X X)
    (v : BlockVec d) :
    blockVecDot (blockMatVecMul M v) (blockMatVecMul M v) ≤
      c * blockVecDot v (blockMatVecMul M v) := by
  have hcs := sq_blockVecDot_blockMatVecMul_le hM h0 v (blockMatVecMul M v)
  have h2 := h1 (blockMatVecMul M v)
  have h4 := h0 v
  have hS : 0 ≤ blockVecDot (blockMatVecMul M v) (blockMatVecMul M v) := blockVecDot_nonneg _
  rcases hS.eq_or_lt with h7 | h7
  · rw [← h7]
    exact mul_nonneg hc h4
  · have h5 := mul_le_mul_of_nonneg_right h2 h4
    have h8 : blockVecDot (blockMatVecMul M v) (blockMatVecMul M v) *
        blockVecDot (blockMatVecMul M v) (blockMatVecMul M v) ≤
        (c * blockVecDot v (blockMatVecMul M v)) *
          blockVecDot (blockMatVecMul M v) (blockMatVecMul M v) := by
      nlinarith
    exact le_of_mul_le_mul_right h8 h7

/-- **The bounds of an inverse**: if `M` is symmetric with `C⁻¹|X|² ≤ X·MX ≤ C|X|²` and
`M N = Id`, then `C⁻¹|X|² ≤ X·NX ≤ C|X|²`. This is the inversion of (10.40) used for `A*(U)⁻¹`
(as "by (2.11)" in the proof of Lemma 2.7, p. 47). With `Y = NX`, `X = MY` and
`X·NX = Y·MY`; the upper bound from `C⁻¹|Y|² ≤ Y·MY = X·Y ≤ |X||Y|`, the lower bound from
`|MY|² ≤ C Y·MY` (Cauchy–Schwarz for the form of `M`). -/
theorem blockQuad_inv_bounds {M N : BlockMat d} (hM : IsSymmetricBlockMat M) {C : ℝ} (hC : 0 < C)
    (h : ∀ X : BlockVec d, C⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul M X) ∧
      blockVecDot X (blockMatVecMul M X) ≤ C * blockVecDot X X)
    (hMN : ∀ X : BlockVec d, blockMatVecMul M (blockMatVecMul N X) = X) (X : BlockVec d) :
    C⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul N X) ∧
      blockVecDot X (blockMatVecMul N X) ≤ C * blockVecDot X X := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = blockMatVecMul N X := ⟨_, rfl⟩
  have hX : X = blockMatVecMul M Y := by rw [hY, hMN]
  rw [← hY]
  have e : blockVecDot X Y = blockVecDot Y (blockMatVecMul M Y) := by
    rw [blockVecDot_comm, hX]
  have h0 : ∀ Z : BlockVec d, 0 ≤ blockVecDot Z (blockMatVecMul M Z) := fun Z =>
    (mul_nonneg (inv_nonneg.mpr hC.le) (blockVecDot_nonneg Z)).trans (h Z).1
  constructor
  · have hl := blockNormSq_blockMatVecMul_le_mul_quad hM hC.le h0 (fun Z => (h Z).2) Y
    rw [show blockVecDot (blockMatVecMul M Y) (blockMatVecMul M Y) = blockVecDot X X by
      rw [← hX]] at hl
    rw [e]
    exact (inv_mul_le_iff₀ hC).mpr hl
  · have hY2 : blockVecDot Y Y ≤ C * blockVecDot X Y := by
      rw [e]
      exact (inv_mul_le_iff₀ hC).mp (h Y).1
    have hcs := sq_blockVecDot_le_blockVecDot_mul_blockVecDot X Y
    have hXY0 : 0 ≤ blockVecDot X Y := e ▸ h0 Y
    have hXX := blockVecDot_nonneg X
    rcases hXY0.eq_or_lt with h7 | h7
    · rw [← h7]
      exact mul_nonneg hC.le hXX
    · have h8 : blockVecDot X Y * blockVecDot X Y ≤ (C * blockVecDot X X) * blockVecDot X Y := by
        nlinarith
      exact le_of_mul_le_mul_right h8 h7

/-- A block matrix with `c|X|² ≤ X·MX`, `0 < c`, is invertible. -/
private theorem isUnit_det_toFullBlockMat_of_le {M : BlockMat d} {c : ℝ} (hc : 0 < c)
    (h : ∀ X : BlockVec d, c * blockVecDot X X ≤ blockVecDot X (blockMatVecMul M X)) :
    IsUnit (toFullBlockMat M).det := by
  refine (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)
  intro x y hxy
  have hX := h (ofFullBlockVec (x - y))
  have e : blockVecDot (ofFullBlockVec (x - y))
      (blockMatVecMul M (ofFullBlockVec (x - y))) = 0 := by
    rw [← dotProduct_toFullBlockVec, toFullBlockVec_blockMatVecMul, toFullBlockVec_ofFullBlockVec,
      Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero]
  rw [e] at hX
  have hn := blockVecDot_nonneg (ofFullBlockVec (x - y))
  have h0 : blockVecDot (ofFullBlockVec (x - y)) (ofFullBlockVec (x - y)) = 0 :=
    le_antisymm (by nlinarith) hn
  rw [← dotProduct_toFullBlockVec, toFullBlockVec_ofFullBlockVec] at h0
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0)

/-- `M (M⁻¹ X) = X` for an invertible block matrix. -/
private theorem blockMatVecMul_blockMatInv_apply {M : BlockMat d}
    (hdet : IsUnit (toFullBlockMat M).det) (X : BlockVec d) :
    blockMatVecMul M (blockMatVecMul (Book.Ch02.blockMatInv M) X) = X := by
  have h : toFullBlockVec (blockMatVecMul M (blockMatVecMul (Book.Ch02.blockMatInv M) X)) =
      toFullBlockVec X := by
    rw [toFullBlockVec_blockMatVecMul, toFullBlockVec_blockMatVecMul]
    unfold Book.Ch02.blockMatInv
    rw [toFullBlockMat_ofFullBlockMat, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have h' := congrArg ofFullBlockVec h
  rwa [ofFullBlockVec_toFullBlockVec, ofFullBlockVec_toFullBlockVec] at h'

namespace GeneralCoefficientField

/-- **The completed square in `X`** (the step "fixing `X*` and minimizing `X ↦ J(U, X, X*)`" of
the proof of Lemma 2.7, p. 47): if `A(U)` is invertible, the minimum of `X ↦ J(U, X, Y)`
is attained at `X̂ = A(U)⁻¹Y`, and, on a set with the Hodge property,
`J(U, X, Y) = ½ Y·(A*(U)⁻¹ - A(U)⁻¹)Y + ½ (X - X̂)·A(U)(X - X̂)`. -/
theorem doubleJ_eq_completedSquare_left_of_isL2HodgeSet (a : GeneralCoefficientField d Λ)
    {U : Set (Vec d)} (hU : IsL2HodgeSet U)
    (hdet : IsUnit (toFullBlockMat (a.coarseMatrixOn U)).det)
    (X Y : BlockVec d) :
    a.doubleJ U X.1 X.2 Y.1 Y.2 =
      (1 / 2 : ℝ) * (blockVecDot Y (blockMatVecMul (a.coarseStarInvOn U) Y) -
          blockVecDot Y (blockMatVecMul (Book.Ch02.blockMatInv (a.coarseMatrixOn U)) Y)) +
        (1 / 2 : ℝ) *
          blockVecDot (X - blockMatVecMul (Book.Ch02.blockMatInv (a.coarseMatrixOn U)) Y)
          (blockMatVecMul (a.coarseMatrixOn U)
            (X - blockMatVecMul (Book.Ch02.blockMatInv (a.coarseMatrixOn U)) Y)) := by
  rw [a.doubleJ_eq_blockQuad_of_isL2HodgeSet hU X Y]
  have h := blockQuad_completedSquare (A := a.coarseStarInvOn U)
    (S := Book.Ch02.blockMatInv (a.coarseMatrixOn U))
    (a.isSymmetricBlockMat_coarseMatrixOn U)
    (blockMatVecMul_blockMatInv_apply hdet) Y X
  have hc := blockVecDot_comm X Y
  linarith

/-- **The completed square in `X`** (the step "fixing `X*` and minimizing `X ↦ J(U, X, X*)`" of the
proof of Lemma 2.7, p. 47): if `A(U)` is invertible, the minimum of `X ↦ J(U, X, Y)` is
attained at `X̂ = A(U)⁻¹Y`, and
`J(U, X, Y) = ½ Y·(A*(U)⁻¹ - A(U)⁻¹)Y + ½ (X - X̂)·A(U)(X - X̂)`. -/
theorem doubleJ_eq_completedSquare_left (a : GeneralCoefficientField d Λ) (D : Book.Ch02.Domain d)
    (hdet : IsUnit (toFullBlockMat (a.coarseMatrix D)).det) (X Y : BlockVec d) :
    a.doubleJ D X.1 X.2 Y.1 Y.2 =
      (1 / 2 : ℝ) * (blockVecDot Y (blockMatVecMul (a.coarseStarInv D) Y) -
          blockVecDot Y (blockMatVecMul (Book.Ch02.blockMatInv (a.coarseMatrix D)) Y)) +
        (1 / 2 : ℝ) * blockVecDot (X - blockMatVecMul (Book.Ch02.blockMatInv (a.coarseMatrix D)) Y)
          (blockMatVecMul (a.coarseMatrix D)
            (X - blockMatVecMul (Book.Ch02.blockMatInv (a.coarseMatrix D)) Y)) :=
  a.doubleJ_eq_completedSquare_left_of_isL2HodgeSet (isL2HodgeSet_of_domain D) hdet X Y

end GeneralCoefficientField

/-- **The bound of the proof of Lemma 10.12, for any matrix `Ā`**: if `J(U, X, Ā X) ≤ δ²` for every
`X ∈ B₁`, then `|A(U) - Ā| + |A*(U) - Ā| ≤ 6 d √(32 C) δ`, where `C` bounds `A(U)`, `A*(U)` as in
(10.40). This bound uses no property of `Ā`. On a set with the Hodge property.

The proof of Lemma 2.7 (p. 47). For fixed `X* = Ā X`, the minimum of `J(U, X, ·)` is at
`A*(U)X` and the completed square (`doubleJ_eq_completedSquare`) gives
`½ (ĀX - A*X)·A*(U)⁻¹(ĀX - A*X) ≤ J(U, X, ĀX)`, the other term being nonnegative by `A* ≤ A`
(10.40). For fixed `X*`, the minimum of `X ↦ J(U, X, X*)` is at `X̂ = A(U)⁻¹X*`, and the completed
square in `X` (`doubleJ_eq_completedSquare_left`) gives, with `X* = ĀX`,
`½ (A - Ā)X·A(U)⁻¹(A - Ā)X ≤ J(U, X, ĀX)`, the other term `½ X*·(A*⁻¹ - A⁻¹)X*` being the value
`J(U, X̂, X*) ≥ 0`, again by `A* ≤ A`. The lower bounds `C⁻¹` of `A*(U)⁻¹` and `A(U)⁻¹` then bound
`|(A* - Ā)X|²` and `|(A - Ā)X|²` by `2Cδ²` on `B₁`, hence the entries and the Frobenius norms. -/
theorem blockFrobeniusDist_add_le_of_doubleJ_le_of_isL2HodgeSet (a : GeneralCoefficientField d Λ)
    {U : Set (Vec d)} (hU : IsL2HodgeSet U) {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ p q : Vec d,
      C⁻¹ * (euclideanSq p + euclideanSq q) ≤
          blockVecDot (p, q) (blockMatVecMul (a.coarseStarOn U) (p, q)) ∧
        blockVecDot (p, q) (blockMatVecMul (a.coarseStarOn U) (p, q)) ≤
          blockVecDot (p, q) (blockMatVecMul (a.coarseMatrixOn U) (p, q)) ∧
        blockVecDot (p, q) (blockMatVecMul (a.coarseMatrixOn U) (p, q)) ≤
          C * (euclideanSq p + euclideanSq q))
    (Abar : BlockMat d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδJ : ∀ X ∈ blockUnitBall d,
      a.doubleJ U X.1 X.2 (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2 ≤ δ ^ 2) :
    blockFrobeniusDist (a.coarseMatrixOn U) Abar + blockFrobeniusDist (a.coarseStarOn U) Abar ≤
      6 * d * Real.sqrt (32 * C) * δ := by
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  have hCi : 0 ≤ C⁻¹ := inv_nonneg.mpr hC0.le
  have hB : ∀ X : BlockVec d,
      C⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul (a.coarseStarOn U) X) ∧
        blockVecDot X (blockMatVecMul (a.coarseStarOn U) X) ≤
          blockVecDot X (blockMatVecMul (a.coarseMatrixOn U) X) ∧
        blockVecDot X (blockMatVecMul (a.coarseMatrixOn U) X) ≤ C * blockVecDot X X :=
    fun X => hC X.1 X.2
  have hBi : ∀ X : BlockVec d,
      C⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul (a.coarseStarInvOn U) X) ∧
        blockVecDot X (blockMatVecMul (a.coarseStarInvOn U) X) ≤ C * blockVecDot X X := by
    -- the bounds of `A*(U)⁻¹` from (10.40) by inversion
    exact blockQuad_inv_bounds (a.isSymmetricBlockMat_coarseStarOn U) hC0
      (fun X => ⟨(hB X).1, (hB X).2.1.trans (hB X).2.2⟩)
      (a.coarseStarOn_mulVec_coarseStarInvOn_mulVec_of_isL2HodgeSet hU)
  have hAsym := a.isSymmetricBlockMat_coarseMatrixOn U
  have hAlow : ∀ X : BlockVec d,
      C⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul (a.coarseMatrixOn U) X) :=
    fun X => (hB X).1.trans (hB X).2.1
  have hA0 : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul (a.coarseMatrixOn U) X) :=
    fun X => (mul_nonneg hCi (blockVecDot_nonneg X)).trans (hAlow X)
  have hdet := isUnit_det_toFullBlockMat_of_le (inv_pos.mpr hC0) hAlow
  -- `J(U, X, X*) ≥ 0`, from the completed square in `X*` and `A* ≤ A` (10.40)
  have hJ0 : ∀ X Y : BlockVec d, 0 ≤ a.doubleJ U X.1 X.2 Y.1 Y.2 := fun X Y => by
    rw [a.doubleJ_eq_completedSquare_of_isL2HodgeSet hU X Y]
    have h1 := (hB X).2.1
    have h2 := (hBi (Y - blockMatVecMul (a.coarseStarOn U) X)).1
    have h3 := mul_nonneg hCi (blockVecDot_nonneg (Y - blockMatVecMul (a.coarseStarOn U) X))
    linarith
  -- the step for `A*(U)`: fix `X` and minimize `X* ↦ J(U, X, X*)`, then `X* = ĀX`
  have keyS : ∀ X ∈ blockUnitBall d,
      blockVecDot (blockMatVecMul Abar X - blockMatVecMul (a.coarseStarOn U) X)
        (blockMatVecMul Abar X - blockMatVecMul (a.coarseStarOn U) X) ≤ 2 * C * δ ^ 2 := by
    intro X hX
    have hJ := a.doubleJ_eq_completedSquare_of_isL2HodgeSet hU X (blockMatVecMul Abar X)
    have hδ := hδJ X hX
    rw [hJ] at hδ
    have hd0 := (hB X).2.1
    have hR := (hBi (blockMatVecMul Abar X - blockMatVecMul (a.coarseStarOn U) X)).1
    have h1 := (inv_mul_le_iff₀ hC0).mp hR
    have h2 : blockVecDot (blockMatVecMul Abar X - blockMatVecMul (a.coarseStarOn U) X)
        (blockMatVecMul (a.coarseStarInvOn U)
          (blockMatVecMul Abar X - blockMatVecMul (a.coarseStarOn U) X)) ≤ 2 * δ ^ 2 := by
      linarith
    calc _ ≤ _ := h1
      _ ≤ C * (2 * δ ^ 2) := mul_le_mul_of_nonneg_left h2 hC0.le
      _ = 2 * C * δ ^ 2 := by ring
  -- the step for `A(U)`: fix `X*` and minimize `X ↦ J(U, X, X*)`, at `X̂ = A(U)⁻¹X*`
  have hmin : ∀ Y : BlockVec d,
      0 ≤ blockVecDot Y (blockMatVecMul (a.coarseStarInvOn U) Y) -
        blockVecDot Y (blockMatVecMul (Book.Ch02.blockMatInv (a.coarseMatrixOn U)) Y) := fun Y => by
    have h := a.doubleJ_eq_completedSquare_left_of_isL2HodgeSet hU hdet
      (blockMatVecMul (Book.Ch02.blockMatInv (a.coarseMatrixOn U)) Y) Y
    rw [sub_self] at h
    have e : blockVecDot (0 : BlockVec d) (blockMatVecMul (a.coarseMatrixOn U) 0) = 0 := by
      simp [blockVecDot, vecDot_zero_left]
    rw [e] at h
    have := hJ0 (blockMatVecMul (Book.Ch02.blockMatInv (a.coarseMatrixOn U)) Y) Y
    linarith
  have keyA : ∀ X ∈ blockUnitBall d,
      blockVecDot (blockMatVecMul (a.coarseMatrixOn U) X - blockMatVecMul Abar X)
        (blockMatVecMul (a.coarseMatrixOn U) X - blockMatVecMul Abar X) ≤ 2 * C * δ ^ 2 := by
    intro X hX
    have hJ := a.doubleJ_eq_completedSquare_left_of_isL2HodgeSet hU hdet X (blockMatVecMul Abar X)
    have hδ := hδJ X hX
    rw [hJ] at hδ
    have hm := hmin (blockMatVecMul Abar X)
    obtain ⟨W, hW⟩ : ∃ W, W = X - blockMatVecMul (Book.Ch02.blockMatInv (a.coarseMatrixOn U))
        (blockMatVecMul Abar X) := ⟨_, rfl⟩
    rw [← hW] at hδ
    have hAW : blockMatVecMul (a.coarseMatrixOn U) W =
        blockMatVecMul (a.coarseMatrixOn U) X - blockMatVecMul Abar X := by
      rw [hW, blockMatVecMul_sub_blockVec, blockMatVecMul_blockMatInv_apply hdet]
    have hq : blockVecDot W (blockMatVecMul (a.coarseMatrixOn U) W) ≤ 2 * δ ^ 2 := by linarith
    have h1 := blockNormSq_blockMatVecMul_le_mul_quad hAsym hC0.le hA0 (fun X => (hB X).2.2) W
    rw [← hAW]
    calc _ ≤ _ := h1
      _ ≤ C * (2 * δ ^ 2) := mul_le_mul_of_nonneg_left hq hC0.le
      _ = 2 * C * δ ^ 2 := by ring
  -- the test vectors `¼ e_β`
  have hdV : ∀ β : BlockCoord d,
      blockVecDot (blockMatVecMul Abar (blockBasis β) -
            blockMatVecMul (a.coarseStarOn U) (blockBasis β))
          (blockMatVecMul Abar (blockBasis β) -
            blockMatVecMul (a.coarseStarOn U) (blockBasis β)) ≤ 32 * C * δ ^ 2 ∧
        blockVecDot (blockMatVecMul (a.coarseMatrixOn U) (blockBasis β) -
            blockMatVecMul Abar (blockBasis β))
          (blockMatVecMul (a.coarseMatrixOn U) (blockBasis β) -
            blockMatVecMul Abar (blockBasis β)) ≤ 32 * C * δ ^ 2 := fun β => by
    have hmem : (1 / 4 : ℝ) • blockBasis β ∈ blockUnitBall d := by
      show blockVecDot ((1 / 4 : ℝ) • blockBasis β) ((1 / 4 : ℝ) • blockBasis β) < 1
      rw [blockNormSq_smul, blockVecDot_blockBasis_self]
      norm_num
    have h1 := keyS _ hmem
    have h2 := keyA _ hmem
    have e1 : ∀ M N : BlockMat d, blockMatVecMul M ((1 / 4 : ℝ) • blockBasis β) -
        blockMatVecMul N ((1 / 4 : ℝ) • blockBasis β) =
        (1 / 4 : ℝ) • (blockMatVecMul M (blockBasis β) - blockMatVecMul N (blockBasis β)) :=
      fun M N => by rw [blockMatVecMul_smul, blockMatVecMul_smul, smul_sub]
    rw [e1, blockNormSq_smul] at h1 h2
    constructor <;> linarith
  -- the entries
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt (32 * C) * δ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ mul_nonneg (Real.sqrt_nonneg _) hδ0
  have hcsq : c ^ 2 = 32 * C * δ ^ 2 := by
    rw [hc, mul_pow, Real.sq_sqrt (by positivity)]
  have hentry1 : ∀ α β : BlockCoord d,
      |blockMatEntry (a.coarseStarOn U) α β - blockMatEntry Abar α β| ≤ c := fun α β => by
    refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ hc0)
    rw [← blockBasis_pairing (a.coarseStarOn U), ← blockBasis_pairing Abar, hcsq]
    have hcs := sq_blockVecDot_le_blockVecDot_mul_blockVecDot (blockBasis α)
      (blockMatVecMul Abar (blockBasis β) - blockMatVecMul (a.coarseStarOn U) (blockBasis β))
    rw [blockVecDot_sub_right, blockVecDot_blockBasis_self, one_mul] at hcs
    have e : blockVecDot (blockBasis α) (blockMatVecMul (a.coarseStarOn U) (blockBasis β)) -
        blockVecDot (blockBasis α) (blockMatVecMul Abar (blockBasis β)) =
        -(blockVecDot (blockBasis α) (blockMatVecMul Abar (blockBasis β)) -
          blockVecDot (blockBasis α) (blockMatVecMul (a.coarseStarOn U) (blockBasis β))) := by
      ring
    rw [e, neg_sq]
    exact hcs.trans (hdV β).1
  have hentry2 : ∀ α β : BlockCoord d,
      |blockMatEntry (a.coarseMatrixOn U) α β - blockMatEntry Abar α β| ≤ c := fun α β => by
    refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ hc0)
    rw [← blockBasis_pairing (a.coarseMatrixOn U), ← blockBasis_pairing Abar, hcsq]
    have hcs := sq_blockVecDot_le_blockVecDot_mul_blockVecDot (blockBasis α)
      (blockMatVecMul (a.coarseMatrixOn U) (blockBasis β) - blockMatVecMul Abar (blockBasis β))
    rw [blockVecDot_sub_right, blockVecDot_blockBasis_self, one_mul] at hcs
    exact hcs.trans (hdV β).2
  have hB' := blockFrobeniusDist_le_of_abs_sub_le hc0 hentry1
  have hA' := blockFrobeniusDist_le_of_abs_sub_le hc0 hentry2
  have hdc : 0 ≤ (d : ℝ) * c := mul_nonneg (Nat.cast_nonneg d) hc0
  calc blockFrobeniusDist (a.coarseMatrixOn U) Abar + blockFrobeniusDist (a.coarseStarOn U) Abar
      ≤ 2 * d * c + 2 * d * c := add_le_add hA' hB'
    _ ≤ 6 * d * c := by nlinarith
    _ = 6 * d * Real.sqrt (32 * C) * δ := by rw [hc]; ring

/-- **The bound of the proof of Lemma 10.12, for any matrix `Ā`**: if `J(U, X, Ā X) ≤ δ²` for every
`X ∈ B₁`, then `|A(U) - Ā| + |A*(U) - Ā| ≤ 6 d √(32 C) δ`, where `C` bounds `A(U)`, `A*(U)` as in
(10.40). This bound uses no property of `Ā`.

The proof of Lemma 2.7 (p. 47). For fixed `X* = Ā X`, the minimum of `J(U, X, ·)` is at
`A*(U)X` and the completed square (`doubleJ_eq_completedSquare`) gives
`½ (ĀX - A*X)·A*(U)⁻¹(ĀX - A*X) ≤ J(U, X, ĀX)`, the other term being nonnegative by `A* ≤ A`
(10.40). For fixed `X*`, the minimum of `X ↦ J(U, X, X*)` is at `X̂ = A(U)⁻¹X*`, and the completed
square in `X` (`doubleJ_eq_completedSquare_left`) gives, with `X* = ĀX`,
`½ (A - Ā)X·A(U)⁻¹(A - Ā)X ≤ J(U, X, ĀX)`, the other term `½ X*·(A*⁻¹ - A⁻¹)X*` being the value
`J(U, X̂, X*) ≥ 0`, again by `A* ≤ A`. The lower bounds `C⁻¹` of `A*(U)⁻¹` and `A(U)⁻¹` then bound
`|(A* - Ā)X|²` and `|(A - Ā)X|²` by `2Cδ²` on `B₁`, hence the entries and the Frobenius norms. -/
theorem blockFrobeniusDist_add_le_of_doubleJ_le (a : GeneralCoefficientField d Λ)
    (D : Book.Ch02.Domain d) {C : ℝ} (hC1 : 1 ≤ C)
    (hC : ∀ p q : Vec d,
      C⁻¹ * (euclideanSq p + euclideanSq q) ≤
          blockVecDot (p, q) (blockMatVecMul (a.coarseStar D) (p, q)) ∧
        blockVecDot (p, q) (blockMatVecMul (a.coarseStar D) (p, q)) ≤
          blockVecDot (p, q) (blockMatVecMul (a.coarseMatrix D) (p, q)) ∧
        blockVecDot (p, q) (blockMatVecMul (a.coarseMatrix D) (p, q)) ≤
          C * (euclideanSq p + euclideanSq q))
    (Abar : BlockMat d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδJ : ∀ X ∈ blockUnitBall d,
      a.doubleJ D X.1 X.2 (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2 ≤ δ ^ 2) :
    blockFrobeniusDist (a.coarseMatrix D) Abar + blockFrobeniusDist (a.coarseStar D) Abar ≤
      6 * d * Real.sqrt (32 * C) * δ :=
  blockFrobeniusDist_add_le_of_doubleJ_le_of_isL2HodgeSet a (isL2HodgeSet_of_domain D) hC1 hC Abar
    hδ0 hδJ

/-- **Lemma 10.12.** Fix `Λ`. There is `C(Λ, d) < ∞` such that, for every symmetric matrix
`Ā ∈ ℝ^{2d×2d}` with `Λ⁻¹ I ≤ Ā ≤ Λ I` and every domain `U`,
`|A(U) - Ā| + |A*(U) - Ā| ≤ C sup_{X ∈ B₁} J(U, X, Ā X)^{1/2}` (10.50), the supremum of a set
bounded above, for the Frobenius norm. On every set `U` with the Hodge property; the constant
is that of (10.40) (`lemma_10_10_bounds_of_isL2HodgeSet`) and does not depend on `U`. -/
theorem lemma_10_12_of_isL2HodgeSet :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Abar : BlockMat d, IsSymmetricBlockMat Abar →
      (∀ X : BlockVec d,
        Λ⁻¹ * (euclideanSq X.1 + euclideanSq X.2) ≤ blockVecDot X (blockMatVecMul Abar X) ∧
          blockVecDot X (blockMatVecMul Abar X) ≤ Λ * (euclideanSq X.1 + euclideanSq X.2)) →
      ∀ (a : GeneralCoefficientField d Λ) (U : Set (Vec d)), IsL2HodgeSet U →
        BddAbove ((fun X : BlockVec d => Real.sqrt (a.doubleJ U X.1 X.2
          (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2)) '' blockUnitBall d) ∧
        blockFrobeniusDist (a.coarseMatrixOn U) Abar + blockFrobeniusDist (a.coarseStarOn U) Abar ≤
          C * sSup ((fun X : BlockVec d => Real.sqrt (a.doubleJ U X.1 X.2
            (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2)) '' blockUnitBall d) := by
  obtain ⟨C, hC1, hC⟩ := lemma_10_10_bounds_of_isL2HodgeSet (d := d) (Λ := Λ)
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  refine ⟨6 * d * Real.sqrt (32 * C), by positivity, fun Abar hsym hell a U hU => ?_⟩
  have hq0 : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul Abar X) := fun X => by
    rcases le_or_gt 0 Λ with hΛ | hΛ
    · exact le_trans (mul_nonneg (inv_nonneg.mpr hΛ)
        (add_nonneg (euclideanSq_nonneg _) (euclideanSq_nonneg _))) (hell X).1
    · have hz : ∀ ξ : Vec d, euclideanSq ξ = 0 := fun ξ => by
        have h := (a.elliptic 0 ξ).2
        have hn : 0 ≤ euclideanNorm ξ := Real.sqrt_nonneg _
        have h0 : 0 ≤ Λ * euclideanNorm ξ := le_trans (Real.sqrt_nonneg _) h
        have h1 : euclideanNorm ξ ≤ 0 := by
          by_contra hlt
          exact absurd h0 (not_le.mpr (mul_neg_of_neg_of_pos hΛ (not_le.mp hlt)))
        rw [← euclideanNorm_mul_self, le_antisymm h1 hn]
        ring
      have h := hell X
      rw [hz X.1, hz X.2] at h
      simpa using h.1
  have hJ0 : ∀ X : BlockVec d, 0 ≤ a.doubleJ U X.1 X.2
      (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2 := fun X =>
        a.doubleJ_nonneg_of_isL2HodgeSet hU _ _ _ _
  have hBi : ∀ X : BlockVec d,
      blockVecDot X (blockMatVecMul (a.coarseStarInvOn U) X) ≤ C * blockVecDot X X := by
    have hB : ∀ X : BlockVec d, C⁻¹ * blockVecDot X X ≤
          blockVecDot X (blockMatVecMul (a.coarseMatrixOn U) X) ∧
        blockVecDot X (blockMatVecMul (a.coarseMatrixOn U) X) ≤ C * blockVecDot X X :=
      fun X => ⟨((hC a U hU X.1 X.2).1).trans (hC a U hU X.1 X.2).2.1, (hC a U hU X.1 X.2).2.2⟩
    -- the bound of `A*(U)⁻¹` from (10.40) by inversion
    have hBs : ∀ X : BlockVec d, C⁻¹ * blockVecDot X X ≤
          blockVecDot X (blockMatVecMul (a.coarseStarOn U) X) ∧
        blockVecDot X (blockMatVecMul (a.coarseStarOn U) X) ≤ C * blockVecDot X X :=
      fun X => ⟨(hC a U hU X.1 X.2).1, (hC a U hU X.1 X.2).2.1.trans (hB X).2⟩
    exact fun X => (blockQuad_inv_bounds (a.isSymmetricBlockMat_coarseStarOn U) hC0 hBs
      (a.coarseStarOn_mulVec_coarseStarInvOn_mulVec_of_isL2HodgeSet hU) X).2
  have hbdd : BddAbove ((fun X : BlockVec d => Real.sqrt (a.doubleJ U X.1 X.2
      (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2)) '' blockUnitBall d) := by
    refine ⟨Real.sqrt ((1 / 2 : ℝ) * C + (1 / 2 : ℝ) * (C * Λ ^ 2)), ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    have hn : blockVecDot X X < 1 := hX
    have hn0 := blockVecDot_nonneg X
    have hY := blockNormSq_blockMatVecMul_le hsym hq0 (fun X => (hell X).2) X
    have h1 : blockVecDot X (blockMatVecMul (a.coarseMatrixOn U) X) ≤ C * blockVecDot X X :=
      (hC a U hU X.1 X.2).2.2
    have h2 := hBi (blockMatVecMul Abar X)
    have h3 := hq0 X
    have h4 := a.doubleJ_eq_blockQuad_of_isL2HodgeSet hU X (blockMatVecMul Abar X)
    have h6 : C * blockVecDot (blockMatVecMul Abar X) (blockMatVecMul Abar X) ≤
        C * (Λ ^ 2 * blockVecDot X X) := mul_le_mul_of_nonneg_left hY hC0.le
    have h7 : C * blockVecDot X X ≤ C * 1 := mul_le_mul_of_nonneg_left hn.le hC0.le
    have h8 : Λ ^ 2 * blockVecDot X X ≤ Λ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hn.le (sq_nonneg Λ)
    have h9 := mul_le_mul_of_nonneg_left h8 hC0.le
    rw [h4]
    nlinarith
  refine ⟨hbdd, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = sSup ((fun X : BlockVec d => Real.sqrt (a.doubleJ U X.1 X.2
      (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2)) '' blockUnitBall d) := ⟨_, rfl⟩
  rw [← hδ]
  have hδJ : ∀ X ∈ blockUnitBall d, a.doubleJ U X.1 X.2
      (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2 ≤ δ ^ 2 := fun X hX => by
    have h := le_csSup hbdd ⟨X, hX, rfl⟩
    rw [← hδ] at h
    rw [← Real.sq_sqrt (hJ0 X)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    refine (Real.sqrt_nonneg _).trans (le_csSup hbdd ⟨0, ?_, rfl⟩)
    show euclideanSq (0 : BlockVec d).1 + euclideanSq (0 : BlockVec d).2 < 1
    simp [euclideanSq, dot]
  exact blockFrobeniusDist_add_le_of_doubleJ_le_of_isL2HodgeSet a hU hC1 (hC a U hU) Abar hδ0 hδJ

/-- **Lemma 10.12.** Fix `Λ`. There is `C(Λ, d) < ∞` such that, for every symmetric matrix
`Ā ∈ ℝ^{2d×2d}` with `Λ⁻¹ I ≤ Ā ≤ Λ I` and every domain `U`,
`|A(U) - Ā| + |A*(U) - Ā| ≤ C sup_{X ∈ B₁} J(U, X, Ā X)^{1/2}` (10.50), the supremum of a set
bounded above, for the Frobenius norm. -/
theorem lemma_10_12 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Abar : BlockMat d, IsSymmetricBlockMat Abar →
      (∀ X : BlockVec d,
        Λ⁻¹ * (euclideanSq X.1 + euclideanSq X.2) ≤ blockVecDot X (blockMatVecMul Abar X) ∧
          blockVecDot X (blockMatVecMul Abar X) ≤ Λ * (euclideanSq X.1 + euclideanSq X.2)) →
      ∀ (a : GeneralCoefficientField d Λ) (D : Book.Ch02.Domain d),
        BddAbove ((fun X : BlockVec d => Real.sqrt (a.doubleJ D X.1 X.2
          (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2)) '' blockUnitBall d) ∧
        blockFrobeniusDist (a.coarseMatrix D) Abar + blockFrobeniusDist (a.coarseStar D) Abar ≤
          C * sSup ((fun X : BlockVec d => Real.sqrt (a.doubleJ D X.1 X.2
            (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2)) '' blockUnitBall d) := by
  obtain ⟨C, hC0, hC⟩ := lemma_10_12_of_isL2HodgeSet (d := d) (Λ := Λ)
  exact ⟨C, hC0, fun Abar hsym hell a D => hC Abar hsym hell a D (isL2HodgeSet_of_domain D)⟩

end QSH
