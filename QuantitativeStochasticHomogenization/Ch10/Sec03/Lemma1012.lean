import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010

/-!
# Lemma 10.12: the matrices `A(U)` and `A*(U)` are controlled by `J(U, X, Ā X)`

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.3, Lemma 10.12, (10.50): fix `Λ ≥ 1`. There is
`C(Λ, d) < ∞` such that, for every symmetric matrix `Ā ∈ ℝ^{2d×2d}` with `Λ⁻¹ I ≤ Ā ≤ Λ I` and every
domain `U`, `|A*(U) - Ā| + |A(U) - Ā| ≤ C sup_{X ∈ B₁} J(U, X, Ā X)^{1/2}` (`lemma_10_12`), for the
Frobenius norm `blockFrobeniusDist` of a block matrix and the open unit ball `blockUnitBall` of
`ℝ^{2d}`.

The proof is that of Lemma 2.7. By (10.41), with `S = A*(U)` and `R = Ā X - S X`, and since
`A*(U)⁻¹ S X = X`,
`J(U, X, Ā X) = ½ X·(A(U) - S)X + ½ R·A*(U)⁻¹R`
(`blockQuad_completedSquare`), and both terms are nonnegative by (10.40). The matrix `A*(U)⁻¹` is the
reflection of `A(U)`, so it satisfies the bounds (10.40) of `A(U)`, and the second term bounds
`|R|²`. The first bounds the diagonal of the nonnegative symmetric matrix `A(U) - A*(U)`, whose
entries are then bounded by the Cauchy–Schwarz inequality and the bound `A(U) - A*(U) ≤ C`. The
book's minimization in `X` for `A(U)` is replaced by this bound of `A(U) - A*(U)`. The bound uses
no property of the matrix in `J(U, X, A X)` (`blockFrobeniusDist_add_le_of_doubleJ_le`); the bounds
of `Ā` only give the bound of `J` (`doubleJ_le_of_bounds`).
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

theorem coarseStarInv_eq_blockReflect : a.coarseStarInv D = blockReflect (a.coarseMatrix D) := rfl

theorem isSymmetricBlockMat_coarseMatrix : IsSymmetricBlockMat (a.coarseMatrix D) :=
  Book.Ch02.isSymmetricBlockMat_coarseBlockMatrix D (a.toCGCoeffOn D)

theorem isSymmetricBlockMat_coarseStarInv : IsSymmetricBlockMat (a.coarseStarInv D) :=
  isSymmetricBlockMat_blockReflect (a.isSymmetricBlockMat_coarseMatrix D)

theorem isSymmetricBlockMat_coarseStar : IsSymmetricBlockMat (a.coarseStar D) := by
  have hsym : (toFullBlockMat (a.coarseStarInv D)).IsSymm :=
    isSymm_toFullBlockMat_of_isSymmetricBlockMat (a.isSymmetricBlockMat_coarseStarInv D)
  have h : (toFullBlockMat (a.coarseStarInv D))⁻¹.IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_nonsing_inv, hsym.eq]
  exact isSymmetricBlockMat_of_isSymm (M := (toFullBlockMat (a.coarseStarInv D))⁻¹) h

theorem coarseStarInv_mulVec_coarseStar_mulVec (X : BlockVec d) :
    blockMatVecMul (a.coarseStarInv D) (blockMatVecMul (a.coarseStar D) X) = X := by
  obtain ⟨-, -, -, -, hMN⟩ := a.lemma_10_10_posDef D
  rw [← blockMatVecMul_blockMatMul, hMN, blockMatVecMul_blockIdentity]

/-- **(10.41) for `X ∈ ℝ^{2d}` and `X* = Y`**:
`J(U, X, Y) = ½ X·A(U)X + ½ Y·A*(U)⁻¹Y - X·Y`. -/
theorem doubleJ_eq_blockQuad (X Y : BlockVec d) :
    a.doubleJ D X.1 X.2 Y.1 Y.2 =
      (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) +
        (1 / 2 : ℝ) * blockVecDot Y (blockMatVecMul (a.coarseStarInv D) Y) - blockVecDot X Y := by
  have h := a.lemma_10_10_quadratic D X.1 X.2 Y.1 Y.2
  rw [Prod.mk.eta, Prod.mk.eta] at h
  exact h

/-- `J(U, X, Y) = ½ X·(A(U) - A*(U))X + ½ (Y - A*(U)X)·A*(U)⁻¹(Y - A*(U)X)`. -/
theorem doubleJ_eq_completedSquare (X Y : BlockVec d) :
    a.doubleJ D X.1 X.2 Y.1 Y.2 =
      (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) -
          blockVecDot X (blockMatVecMul (a.coarseStar D) X)) +
        (1 / 2 : ℝ) * blockVecDot (Y - blockMatVecMul (a.coarseStar D) X)
          (blockMatVecMul (a.coarseStarInv D) (Y - blockMatVecMul (a.coarseStar D) X)) := by
  rw [a.doubleJ_eq_blockQuad D X Y]
  exact blockQuad_completedSquare (a.isSymmetricBlockMat_coarseStarInv D)
    (a.coarseStarInv_mulVec_coarseStar_mulVec D) X Y

end GeneralCoefficientField

/-- **The bound of the proof of Lemma 10.12, for any matrix `Ā`**: if `J(U, X, Ā X) ≤ δ²` for every
`X ∈ B₁`, then `|A(U) - Ā| + |A*(U) - Ā| ≤ 6 d √(32 C) δ`, where `C` bounds `A(U)`, `A*(U)` as in
(10.40). This bound uses no property of `Ā`. -/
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
      6 * d * Real.sqrt (32 * C) * δ := by
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  have hCi : 0 ≤ C⁻¹ := inv_nonneg.mpr hC0.le
  have hB : ∀ X : BlockVec d,
      C⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul (a.coarseStar D) X) ∧
        blockVecDot X (blockMatVecMul (a.coarseStar D) X) ≤
          blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) ∧
        blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) ≤ C * blockVecDot X X :=
    fun X => hC X.1 X.2
  have hBi : ∀ X : BlockVec d,
      C⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul (a.coarseStarInv D) X) ∧
        blockVecDot X (blockMatVecMul (a.coarseStarInv D) X) ≤ C * blockVecDot X X := by
    rw [a.coarseStarInv_eq_blockReflect D]
    exact blockQuad_blockReflect_bounds fun X => ⟨(hB X).1.trans (hB X).2.1, (hB X).2.2⟩
  have hAsym := a.isSymmetricBlockMat_coarseMatrix D
  have hBsym := a.isSymmetricBlockMat_coarseStar D
  -- the two terms of the completed square, for `X ∈ B₁`
  have key : ∀ X ∈ blockUnitBall d,
      blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) -
          blockVecDot X (blockMatVecMul (a.coarseStar D) X) ≤ 2 * δ ^ 2 ∧
        blockVecDot (blockMatVecMul Abar X - blockMatVecMul (a.coarseStar D) X)
          (blockMatVecMul Abar X - blockMatVecMul (a.coarseStar D) X) ≤ 2 * C * δ ^ 2 := by
    intro X hX
    have hJ := a.doubleJ_eq_completedSquare D X (blockMatVecMul Abar X)
    have hδ := hδJ X hX
    rw [hJ] at hδ
    have hd0 := (hB X).2.1
    have hR := (hBi (blockMatVecMul Abar X - blockMatVecMul (a.coarseStar D) X)).1
    have hR0 : 0 ≤ blockVecDot (blockMatVecMul Abar X - blockMatVecMul (a.coarseStar D) X)
        (blockMatVecMul (a.coarseStarInv D)
          (blockMatVecMul Abar X - blockMatVecMul (a.coarseStar D) X)) :=
      le_trans (mul_nonneg hCi (blockVecDot_nonneg _)) hR
    refine ⟨by linarith, ?_⟩
    have h1 := (inv_mul_le_iff₀ hC0).mp hR
    have h2 : blockVecDot (blockMatVecMul Abar X - blockMatVecMul (a.coarseStar D) X)
        (blockMatVecMul (a.coarseStarInv D)
          (blockMatVecMul Abar X - blockMatVecMul (a.coarseStar D) X)) ≤ 2 * δ ^ 2 := by
      linarith
    calc _ ≤ _ := h1
      _ ≤ C * (2 * δ ^ 2) := mul_le_mul_of_nonneg_left h2 hC0.le
      _ = 2 * C * δ ^ 2 := by ring
  -- the test vectors `¼ e_α`
  have hdV : ∀ α : BlockCoord d,
      blockVecDot (blockBasis α) (blockMatVecMul (a.coarseMatrix D) (blockBasis α)) -
          blockVecDot (blockBasis α) (blockMatVecMul (a.coarseStar D) (blockBasis α)) ≤
            32 * δ ^ 2 ∧
        blockVecDot (blockMatVecMul Abar (blockBasis α) -
            blockMatVecMul (a.coarseStar D) (blockBasis α))
          (blockMatVecMul Abar (blockBasis α) -
            blockMatVecMul (a.coarseStar D) (blockBasis α)) ≤ 32 * C * δ ^ 2 := fun α => by
    have hmem : (1 / 4 : ℝ) • blockBasis α ∈ blockUnitBall d := by
      show blockVecDot ((1 / 4 : ℝ) • blockBasis α) ((1 / 4 : ℝ) • blockBasis α) < 1
      rw [blockNormSq_smul, blockVecDot_blockBasis_self]
      norm_num
    obtain ⟨h1, h2⟩ := key _ hmem
    have e1 : blockVecDot ((1 / 4 : ℝ) • blockBasis α)
          (blockMatVecMul (a.coarseMatrix D) ((1 / 4 : ℝ) • blockBasis α)) -
        blockVecDot ((1 / 4 : ℝ) • blockBasis α)
          (blockMatVecMul (a.coarseStar D) ((1 / 4 : ℝ) • blockBasis α)) =
        (1 / 16 : ℝ) * (blockVecDot (blockBasis α) (blockMatVecMul (a.coarseMatrix D) (blockBasis α)) -
          blockVecDot (blockBasis α) (blockMatVecMul (a.coarseStar D) (blockBasis α))) := by
      rw [blockQuad_smul, blockQuad_smul]
      ring
    have e2 : blockMatVecMul Abar ((1 / 4 : ℝ) • blockBasis α) -
        blockMatVecMul (a.coarseStar D) ((1 / 4 : ℝ) • blockBasis α) =
        (1 / 4 : ℝ) • (blockMatVecMul Abar (blockBasis α) -
          blockMatVecMul (a.coarseStar D) (blockBasis α)) := by
      rw [blockMatVecMul_smul, blockMatVecMul_smul, smul_sub]
    rw [e1] at h1
    rw [e2, blockNormSq_smul] at h2
    constructor <;> linarith
  -- bounds of the diagonal of `A(U) - A*(U)`
  have hdiag : ∀ α : BlockCoord d,
      0 ≤ blockVecDot (blockBasis α) (blockMatVecMul (a.coarseMatrix D) (blockBasis α)) -
          blockVecDot (blockBasis α) (blockMatVecMul (a.coarseStar D) (blockBasis α)) ∧
        blockVecDot (blockBasis α) (blockMatVecMul (a.coarseMatrix D) (blockBasis α)) -
          blockVecDot (blockBasis α) (blockMatVecMul (a.coarseStar D) (blockBasis α)) ≤ C := fun α => by
    have h := hB (blockBasis α)
    rw [blockVecDot_blockBasis_self] at h
    have : 0 ≤ C⁻¹ * 1 := by positivity
    constructor <;> linarith [h.1, h.2.1, h.2.2]
  -- the entries
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt (32 * C) * δ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ mul_nonneg (Real.sqrt_nonneg _) hδ0
  have hcsq : c ^ 2 = 32 * C * δ ^ 2 := by
    rw [hc, mul_pow, Real.sq_sqrt (by positivity)]
  have hentry1 : ∀ α β : BlockCoord d,
      |blockMatEntry (a.coarseStar D) α β - blockMatEntry Abar α β| ≤ c := fun α β => by
    refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ hc0)
    rw [← blockBasis_pairing (a.coarseStar D), ← blockBasis_pairing Abar, hcsq]
    have hcs := sq_blockVecDot_le_blockVecDot_mul_blockVecDot (blockBasis α)
      (blockMatVecMul Abar (blockBasis β) - blockMatVecMul (a.coarseStar D) (blockBasis β))
    rw [blockVecDot_sub_right, blockVecDot_blockBasis_self, one_mul] at hcs
    have e : blockVecDot (blockBasis α) (blockMatVecMul (a.coarseStar D) (blockBasis β)) -
        blockVecDot (blockBasis α) (blockMatVecMul Abar (blockBasis β)) =
        -(blockVecDot (blockBasis α) (blockMatVecMul Abar (blockBasis β)) -
          blockVecDot (blockBasis α) (blockMatVecMul (a.coarseStar D) (blockBasis β))) := by
      ring
    rw [e, neg_sq]
    exact hcs.trans (hdV β).2
  -- the matrix `A(U) - A*(U)` is symmetric and nonnegative
  have hNsym : IsSymmetricBlockMat
      (ofFullBlockMat (toFullBlockMat (a.coarseMatrix D) - toFullBlockMat (a.coarseStar D))) :=
    isSymmetricBlockMat_ofFullBlockMat_sub hAsym hBsym
  have hNq : ∀ X : BlockVec d,
      blockVecDot X (blockMatVecMul
        (ofFullBlockMat (toFullBlockMat (a.coarseMatrix D) - toFullBlockMat (a.coarseStar D))) X) =
      blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) -
        blockVecDot X (blockMatVecMul (a.coarseStar D) X) :=
    blockVecDot_blockMatVecMul_ofFullBlockMat_sub _ _
  have hNpos : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul
      (ofFullBlockMat (toFullBlockMat (a.coarseMatrix D) - toFullBlockMat (a.coarseStar D))) X) :=
    fun X => by rw [hNq]; linarith [(hB X).2.1]
  have hNentry : ∀ α β : BlockCoord d,
      blockMatEntry
        (ofFullBlockMat (toFullBlockMat (a.coarseMatrix D) - toFullBlockMat (a.coarseStar D)))
          α β = blockMatEntry (a.coarseMatrix D) α β - blockMatEntry (a.coarseStar D) α β :=
    fun α β => by
      rw [blockMatEntry_ofFullBlockMat, Matrix.sub_apply, toFullBlockMat_apply_eq,
        toFullBlockMat_apply_eq]
  have hentry2 : ∀ α β : BlockCoord d,
      |blockMatEntry (a.coarseMatrix D) α β - blockMatEntry (a.coarseStar D) α β| ≤ c :=
    fun α β => by
    refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ hc0)
    have hcs := sq_blockVecDot_blockMatVecMul_le hNsym hNpos (blockBasis β) (blockBasis α)
    rw [blockBasis_pairing, hNentry, hNq, hNq] at hcs
    rw [hcsq]
    have hα := hdiag α
    have hβ := hdiag β
    have hα2 := (hdV α).1
    calc _ ≤ _ := hcs
      _ ≤ (32 * δ ^ 2) * C := mul_le_mul hα2 hβ.2 hβ.1 (by positivity)
      _ = 32 * C * δ ^ 2 := by ring
  have hentry3 : ∀ α β : BlockCoord d,
      |blockMatEntry (a.coarseMatrix D) α β - blockMatEntry Abar α β| ≤ 2 * c := fun α β => by
    have e : blockMatEntry (a.coarseMatrix D) α β - blockMatEntry Abar α β =
        (blockMatEntry (a.coarseMatrix D) α β - blockMatEntry (a.coarseStar D) α β) +
          (blockMatEntry (a.coarseStar D) α β - blockMatEntry Abar α β) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith [hentry1 α β, hentry2 α β])
  have hB' := blockFrobeniusDist_le_of_abs_sub_le hc0 hentry1
  have hA' := blockFrobeniusDist_le_of_abs_sub_le (by linarith) hentry3
  calc blockFrobeniusDist (a.coarseMatrix D) Abar + blockFrobeniusDist (a.coarseStar D) Abar
      ≤ 2 * d * (2 * c) + 2 * d * c := add_le_add hA' hB'
    _ = 6 * d * Real.sqrt (32 * C) * δ := by rw [hc]; ring

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08T20:37Z): the minimization of `X ↦ J(U, X, X*)` for `|A(U) − Ā|² ≤ Cδ` (AKM 3906-3910) replaced by the bound of the nonnegative matrix `A(U) − A*(U)` by its diagonal and Cauchy-Schwarz; the printed step is correct.

**Lemma 10.12.** Fix `Λ`. There is `C(Λ, d) < ∞` such that, for every symmetric matrix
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
  obtain ⟨C, hC1, hC⟩ := lemma_10_10_bounds (d := d) (Λ := Λ)
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  refine ⟨6 * d * Real.sqrt (32 * C), by positivity, fun Abar hsym hell a D => ?_⟩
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
  have hJ0 : ∀ X : BlockVec d, 0 ≤ a.doubleJ D X.1 X.2
      (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2 := fun X => a.doubleJ_nonneg D _ _ _ _
  have hBi : ∀ X : BlockVec d,
      blockVecDot X (blockMatVecMul (a.coarseStarInv D) X) ≤ C * blockVecDot X X := by
    have hB : ∀ X : BlockVec d, C⁻¹ * blockVecDot X X ≤
          blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) ∧
        blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) ≤ C * blockVecDot X X :=
      fun X => ⟨((hC a D X.1 X.2).1).trans (hC a D X.1 X.2).2.1, (hC a D X.1 X.2).2.2⟩
    rw [a.coarseStarInv_eq_blockReflect D]
    exact fun X => (blockQuad_blockReflect_bounds hB X).2
  have hbdd : BddAbove ((fun X : BlockVec d => Real.sqrt (a.doubleJ D X.1 X.2
      (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2)) '' blockUnitBall d) := by
    refine ⟨Real.sqrt ((1 / 2 : ℝ) * C + (1 / 2 : ℝ) * (C * Λ ^ 2)), ?_⟩
    rintro _ ⟨X, hX, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    have hn : blockVecDot X X < 1 := hX
    have hn0 := blockVecDot_nonneg X
    have hY := blockNormSq_blockMatVecMul_le hsym hq0 (fun X => (hell X).2) X
    have h1 : blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) ≤ C * blockVecDot X X :=
      (hC a D X.1 X.2).2.2
    have h2 := hBi (blockMatVecMul Abar X)
    have h3 := hq0 X
    have h4 := a.doubleJ_eq_blockQuad D X (blockMatVecMul Abar X)
    have h6 : C * blockVecDot (blockMatVecMul Abar X) (blockMatVecMul Abar X) ≤
        C * (Λ ^ 2 * blockVecDot X X) := mul_le_mul_of_nonneg_left hY hC0.le
    have h7 : C * blockVecDot X X ≤ C * 1 := mul_le_mul_of_nonneg_left hn.le hC0.le
    have h8 : Λ ^ 2 * blockVecDot X X ≤ Λ ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hn.le (sq_nonneg Λ)
    have h9 := mul_le_mul_of_nonneg_left h8 hC0.le
    rw [h4]
    nlinarith
  refine ⟨hbdd, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = sSup ((fun X : BlockVec d => Real.sqrt (a.doubleJ D X.1 X.2
      (blockMatVecMul Abar X).1 (blockMatVecMul Abar X).2)) '' blockUnitBall d) := ⟨_, rfl⟩
  rw [← hδ]
  have hδJ : ∀ X ∈ blockUnitBall d, a.doubleJ D X.1 X.2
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
  exact blockFrobeniusDist_add_le_of_doubleJ_le a D hC1 (hC a D) Abar hδ0 hδJ

end QSH
