import QuantitativeStochasticHomogenization.Ch10.Sec03.Setting

/-!
# Section 10.3: deterministic bounds on cubes

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.3: the deterministic bounds on the quantities
`J(U, X, X*)`, `A(U)` and `A*(U)⁻¹` that hold for every field of `Ω` and every domain `U`
(in particular every triadic cube `□_n`), and the facts about inverses of symmetric block matrices
that are used for `Ā_U = E[A*⁻¹(U)]⁻¹` (Definition 10.15).

* `blockBoundConst Λ = 1 + 2 Λ² + 2 max(Λ, 1)` is the constant of (10.40): for `X ∈ ℝ^{2d}`,
  `C⁻¹|X|² ≤ X·A*(U)X ≤ X·A(U)X ≤ C|X|²` (Lemma 10.10); the same bounds hold for `A*(U)⁻¹`
  (the reflection of `A(U)`), and the entries of `A(U)` and `A*(U)⁻¹` are bounded by `C`
  (`abs_blockMatEntry_coarseMatrix_le`, `abs_blockMatEntry_coarseStarInv_le`).
* `0 ≤ J(U, X, X*)` (`blockJ_nonneg`) and
  `J(U, X, X*) ≤ C (|X|² + |X*|²)` (`blockJ_le`); in particular `J ≤ 2C` on `B₁ × B₁`
  (`blockJ_le_of_mem_blockUnitBall`), with the versions for the cubes `□_n`.
* For a symmetric `2d × 2d` matrix `M` with `c|X|² ≤ X·MX ≤ C|X|²`, `0 < c ≤ C`, the inverse
  `blockMatInv M` is symmetric and `C⁻¹|X|² ≤ X·M⁻¹X ≤ c⁻¹|X|²` (`blockMatInv_quad_bounds`), the
  two products of `M` and `M⁻¹` act as the identity and `blockMatInv (blockMatInv M) = M`.
-/

noncomputable section

namespace QSH

open _root_.Homogenization

variable {d : ℕ} {Λ : ℝ}

/-! ## The inverse of a symmetric matrix with quadratic bounds -/

section Inverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bounds of the inverse**: a symmetric matrix with `c|x|² ≤ x·Mx ≤ C|x|²`, `0 < c ≤ C`, is
invertible and `C⁻¹|p|² ≤ p·M⁻¹p ≤ c⁻¹|p|²`. -/
theorem dotProduct_inv_mulVec_bounds {M : Matrix ι ι ℝ} (hM : M.IsSymm) {c C : ℝ} (hc : 0 < c)
    (hcC : c ≤ C) (h1 : ∀ x : ι → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ M.mulVec x)
    (h2 : ∀ x : ι → ℝ, x ⬝ᵥ M.mulVec x ≤ C * (x ⬝ᵥ x)) :
    IsUnit M.det ∧ ∀ p : ι → ℝ, C⁻¹ * (p ⬝ᵥ p) ≤ p ⬝ᵥ M⁻¹.mulVec p ∧
      p ⬝ᵥ M⁻¹.mulVec p ≤ c⁻¹ * (p ⬝ᵥ p) := by
  have hC : 0 < C := hc.trans_le hcC
  have hCne : C ≠ 0 := hC.ne'
  have hnn : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ x := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hsymm : ∀ x y : ι → ℝ, x ⬝ᵥ M.mulVec y = y ⬝ᵥ M.mulVec x := fun x y => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq]
    exact dotProduct_comm _ _
  have hdet : IsUnit M.det := by
    refine (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)
    intro x y hxy
    have h := h1 (x - y)
    rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero] at h
    have h0 : (x - y) ⬝ᵥ (x - y) = 0 :=
      le_antisymm (by nlinarith [hnn (x - y)]) (hnn _)
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0)
  refine ⟨hdet, fun p => ?_⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ι → ℝ, s = M⁻¹.mulVec p := ⟨_, rfl⟩
  have hMs : M.mulVec s = p := by
    rw [hsdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [← hsdef]
  have hps : p ⬝ᵥ s = s ⬝ᵥ M.mulVec s := by rw [hMs, dotProduct_comm]
  constructor
  · obtain ⟨r, hrdef⟩ : ∃ r : ι → ℝ, r = C⁻¹ • p := ⟨_, rfl⟩
    have h0 := h1 (r - s)
    have hcn : 0 ≤ c * ((r - s) ⬝ᵥ (r - s)) := mul_nonneg hc.le (hnn _)
    have e : (r - s) ⬝ᵥ M.mulVec (r - s) =
        r ⬝ᵥ M.mulVec r - r ⬝ᵥ M.mulVec s - s ⬝ᵥ M.mulVec r + s ⬝ᵥ M.mulVec s := by
      simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
      ring
    have hsym := hsymm s r
    have hrMs : r ⬝ᵥ M.mulVec s = C⁻¹ * (p ⬝ᵥ p) := by
      rw [hMs]
      simp only [hrdef, smul_dotProduct, smul_eq_mul]
    have hrr : r ⬝ᵥ r = C⁻¹ * (C⁻¹ * (p ⬝ᵥ p)) := by
      simp only [hrdef, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hCr : C * (r ⬝ᵥ r) = C⁻¹ * (p ⬝ᵥ p) := by
      rw [hrr]
      exact mul_inv_cancel_left₀ hCne _
    have hr := h2 r
    linarith
  · have hcs : (p ⬝ᵥ s) ^ 2 ≤ (p ⬝ᵥ p) * (s ⬝ᵥ s) := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ p s
      simpa only [dotProduct, pow_two] using this
    have hlow := h1 s
    rw [← hps] at hlow
    have hX0 : 0 ≤ p ⬝ᵥ s := (mul_nonneg hc.le (hnn s)).trans hlow
    have hp0 := hnn p
    have key : c * (p ⬝ᵥ s) ≤ p ⬝ᵥ p := by
      rcases hX0.eq_or_lt with h | h
      · rw [← h, mul_zero]
        exact hp0
      · have h3 : c * (p ⬝ᵥ s) ^ 2 ≤ (p ⬝ᵥ p) * (p ⬝ᵥ s) := by
          calc c * (p ⬝ᵥ s) ^ 2 ≤ c * ((p ⬝ᵥ p) * (s ⬝ᵥ s)) :=
                mul_le_mul_of_nonneg_left hcs hc.le
            _ = (p ⬝ᵥ p) * (c * (s ⬝ᵥ s)) := by ring
            _ ≤ (p ⬝ᵥ p) * (p ⬝ᵥ s) := mul_le_mul_of_nonneg_left hlow hp0
        have h4 : (c * (p ⬝ᵥ s)) * (p ⬝ᵥ s) ≤ (p ⬝ᵥ p) * (p ⬝ᵥ s) := by nlinarith
        exact le_of_mul_le_mul_right h4 h
    rw [le_inv_mul_iff₀ hc]
    exact key

end Inverse

/-! ## Block matrices: inverses and entries -/

/-- The block quadratic form as an ordinary quadratic form on `ℝ^{BlockCoord d}`. -/
private theorem blockVecDot_blockMatVecMul_eq_dotProduct (M : BlockMat d) (X Y : BlockVec d) :
    blockVecDot X (blockMatVecMul M Y) =
      toFullBlockVec X ⬝ᵥ (toFullBlockMat M).mulVec (toFullBlockVec Y) := by
  rw [← dotProduct_toFullBlockVec, toFullBlockVec_blockMatVecMul]

/-- The full matrix of `blockMatInv M` is the inverse of the full matrix of `M`. -/
private theorem toFullBlockMat_blockMatInv (M : BlockMat d) :
    toFullBlockMat (Book.Ch02.blockMatInv M) = (toFullBlockMat M)⁻¹ :=
  toFullBlockMat_ofFullBlockMat _

/-- The inverse of a symmetric block matrix is symmetric. -/
theorem isSymmetricBlockMat_blockMatInv {M : BlockMat d} (hM : IsSymmetricBlockMat M) :
    IsSymmetricBlockMat (Book.Ch02.blockMatInv M) := by
  have hsym := isSymm_toFullBlockMat_of_isSymmetricBlockMat hM
  have h : (toFullBlockMat M)⁻¹.IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_nonsing_inv, hsym.eq]
  exact isSymmetricBlockMat_of_isSymm h

/-- `blockMatInv` is an involution on invertible block matrices. -/
theorem blockMatInv_blockMatInv {M : BlockMat d} (hdet : IsUnit (toFullBlockMat M).det) :
    Book.Ch02.blockMatInv (Book.Ch02.blockMatInv M) = M := by
  unfold Book.Ch02.blockMatInv
  rw [toFullBlockMat_ofFullBlockMat, Matrix.nonsing_inv_nonsing_inv _ hdet,
    ofFullBlockMat_toFullBlockMat]

/-- `M (M⁻¹ X) = X` for an invertible block matrix. -/
theorem blockMatVecMul_blockMatInv_blockMatVecMul {M : BlockMat d}
    (hdet : IsUnit (toFullBlockMat M).det) (X : BlockVec d) :
    blockMatVecMul M (blockMatVecMul (Book.Ch02.blockMatInv M) X) = X := by
  have h : toFullBlockVec (blockMatVecMul M (blockMatVecMul (Book.Ch02.blockMatInv M) X)) =
      toFullBlockVec X := by
    rw [toFullBlockVec_blockMatVecMul, toFullBlockVec_blockMatVecMul, toFullBlockMat_blockMatInv,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h' := congrArg ofFullBlockVec h
  rwa [ofFullBlockVec_toFullBlockVec, ofFullBlockVec_toFullBlockVec] at h'

/-- `M⁻¹ (M X) = X` for an invertible block matrix. -/
theorem blockMatVecMul_blockMatVecMul_blockMatInv {M : BlockMat d}
    (hdet : IsUnit (toFullBlockMat M).det) (X : BlockVec d) :
    blockMatVecMul (Book.Ch02.blockMatInv M) (blockMatVecMul M X) = X := by
  have h : toFullBlockVec (blockMatVecMul (Book.Ch02.blockMatInv M) (blockMatVecMul M X)) =
      toFullBlockVec X := by
    rw [toFullBlockVec_blockMatVecMul, toFullBlockVec_blockMatVecMul, toFullBlockMat_blockMatInv,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have h' := congrArg ofFullBlockVec h
  rwa [ofFullBlockVec_toFullBlockVec, ofFullBlockVec_toFullBlockVec] at h'

/-- **The `2d` version of `inv_mulVec_bounds`**: for a symmetric `2d × 2d` block matrix `M` with
`c|X|² ≤ X·MX ≤ C|X|²`, `0 < c ≤ C`, the matrix is invertible, its inverse `blockMatInv M` is
symmetric and `C⁻¹|X|² ≤ X·M⁻¹X ≤ c⁻¹|X|²`. -/
theorem blockMatInv_quad_bounds {M : BlockMat d} (hM : IsSymmetricBlockMat M) {c C : ℝ}
    (hc : 0 < c) (hcC : c ≤ C)
    (h1 : ∀ X : BlockVec d, c * blockVecDot X X ≤ blockVecDot X (blockMatVecMul M X))
    (h2 : ∀ X : BlockVec d, blockVecDot X (blockMatVecMul M X) ≤ C * blockVecDot X X) :
    IsUnit (toFullBlockMat M).det ∧ IsSymmetricBlockMat (Book.Ch02.blockMatInv M) ∧
      ∀ X : BlockVec d,
        C⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul (Book.Ch02.blockMatInv M) X) ∧
          blockVecDot X (blockMatVecMul (Book.Ch02.blockMatInv M) X) ≤ c⁻¹ * blockVecDot X X := by
  have key := dotProduct_inv_mulVec_bounds (isSymm_toFullBlockMat_of_isSymmetricBlockMat hM) hc hcC
    (fun x => by
      have h := h1 (ofFullBlockVec x)
      rwa [blockVecDot_blockMatVecMul_eq_dotProduct, ← dotProduct_toFullBlockVec,
        toFullBlockVec_ofFullBlockVec] at h)
    (fun x => by
      have h := h2 (ofFullBlockVec x)
      rwa [blockVecDot_blockMatVecMul_eq_dotProduct, ← dotProduct_toFullBlockVec,
        toFullBlockVec_ofFullBlockVec] at h)
  refine ⟨key.1, isSymmetricBlockMat_blockMatInv hM, fun X => ?_⟩
  have h := key.2 (toFullBlockVec X)
  have e1 : blockVecDot X X = toFullBlockVec X ⬝ᵥ toFullBlockVec X :=
    (dotProduct_toFullBlockVec X X).symm
  have e2 : blockVecDot X (blockMatVecMul (Book.Ch02.blockMatInv M) X) =
      toFullBlockVec X ⬝ᵥ (toFullBlockMat M)⁻¹.mulVec (toFullBlockVec X) := by
    rw [blockVecDot_blockMatVecMul_eq_dotProduct, toFullBlockMat_blockMatInv]
  rw [e1, e2]
  exact h

/-- The inverse of a symmetric block matrix with `K⁻¹|X|² ≤ X·MX ≤ K|X|²`, `1 ≤ K`, satisfies the
same bounds. -/
theorem blockMatInv_quad_bounds_of_inv_le {M : BlockMat d} (hM : IsSymmetricBlockMat M) {K : ℝ}
    (hK : 1 ≤ K)
    (h : ∀ X : BlockVec d, K⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul M X) ∧
      blockVecDot X (blockMatVecMul M X) ≤ K * blockVecDot X X) :
    IsUnit (toFullBlockMat M).det ∧ IsSymmetricBlockMat (Book.Ch02.blockMatInv M) ∧
      ∀ X : BlockVec d,
        K⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul (Book.Ch02.blockMatInv M) X) ∧
          blockVecDot X (blockMatVecMul (Book.Ch02.blockMatInv M) X) ≤ K * blockVecDot X X := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hc : 0 < K⁻¹ := inv_pos.mpr hK0
  have hcC : K⁻¹ ≤ K := (inv_le_one_of_one_le₀ hK).trans hK
  obtain ⟨hdet, hsym, hb⟩ := blockMatInv_quad_bounds hM hc hcC (fun X => (h X).1)
    (fun X => (h X).2)
  exact ⟨hdet, hsym, fun X => by simpa only [inv_inv] using hb X⟩

/-- **The entries of a symmetric block matrix** with `0 ≤ X·MX ≤ C|X|²` are bounded by `C`. -/
theorem abs_blockMatEntry_le_of_quad_le {M : BlockMat d} (hM : IsSymmetricBlockMat M) {C : ℝ}
    (h0 : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul M X))
    (h1 : ∀ X : BlockVec d, blockVecDot X (blockMatVecMul M X) ≤ C * blockVecDot X X)
    (α β : BlockCoord d) : |blockMatEntry M α β| ≤ C := by
  have hd : ∀ γ : BlockCoord d, blockMatEntry M γ γ ≤ C := fun γ => by
    have h := h1 (blockBasis γ)
    rwa [blockVecDot_blockBasis_self, mul_one, blockBasis_pairing] at h
  have hd0 : ∀ γ : BlockCoord d, 0 ≤ blockMatEntry M γ γ := fun γ => by
    have h := h0 (blockBasis γ)
    rwa [blockBasis_pairing] at h
  have hC0 : 0 ≤ C := (hd0 α).trans (hd α)
  have hcs := sq_blockVecDot_blockMatVecMul_le hM h0 (blockBasis β) (blockBasis α)
  simp only [blockBasis_pairing] at hcs
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ hC0)
  calc blockMatEntry M α β ^ 2 ≤ blockMatEntry M α α * blockMatEntry M β β := hcs
    _ ≤ C * C := mul_le_mul (hd α) (hd β) (hd0 β) hC0
    _ = C ^ 2 := by ring

/-- `|X|² = |p|² + |q|²` for `X = (p, q)`. -/
theorem blockVecDot_self_eq_euclideanSq (X : BlockVec d) :
    blockVecDot X X = euclideanSq X.1 + euclideanSq X.2 := by
  obtain ⟨p, q⟩ := X
  rfl

/-! ## The deterministic bounds of Lemma 10.10 with an explicit constant -/

/-- **The constant of (10.40)**: `C = 1 + 2 Λ² + 2 max(Λ, 1)`. -/
def blockBoundConst (Λ : ℝ) : ℝ := 1 + 2 * Λ ^ 2 + 2 * max Λ 1

theorem one_le_blockBoundConst (Λ : ℝ) : 1 ≤ blockBoundConst Λ := by
  unfold blockBoundConst
  nlinarith [sq_nonneg Λ, le_max_right Λ 1]

theorem blockBoundConst_pos (Λ : ℝ) : 0 < blockBoundConst Λ :=
  lt_of_lt_of_le one_pos (one_le_blockBoundConst Λ)

/-- The coarse domain of the triadic cube `□_n` has the cube as underlying set. -/
theorem coe_triadicCubeDomain (d n : ℕ) :
    ((triadicCubeDomain d n : Book.Ch02.Domain d) : Set (Vec d)) = triadicCube d n :=
  rfl

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : Book.Ch02.Domain d)

/-- **(10.40) for `A(D)`**: `C⁻¹|X|² ≤ X·A(D)X ≤ C|X|²` with `C = blockBoundConst Λ`. -/
theorem coarseMatrix_quad_bounds (X : BlockVec d) :
    (blockBoundConst Λ)⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) ∧
      blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) ≤ blockBoundConst Λ * blockVecDot X X := by
  obtain ⟨p, q⟩ := X
  have hlow := a.lemma_10_10_lower D p q
  have hstar := a.lemma_10_10_star_le D p q
  have hle := a.lemma_10_10_le D p q
  have hp := euclideanSq_nonneg p
  have hq := euclideanSq_nonneg q
  have hΛ : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  have hM : 1 ≤ max Λ 1 := le_max_right _ _
  have hXX : blockVecDot (p, q) (p, q) = euclideanSq p + euclideanSq q := rfl
  unfold blockBoundConst
  rw [hXX]
  refine ⟨hlow.trans hstar, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right (show 1 + 2 * Λ ^ 2 ≤ 1 + 2 * Λ ^ 2 + 2 * max Λ 1 by
    linarith) hp, mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ 1 + 2 * Λ ^ 2 + 2 * max Λ 1 by
    linarith) hq]

/-- **(10.40) for `A*(D)⁻¹`** (the reflection of `A(D)`): `C⁻¹|X|² ≤ X·A*(D)⁻¹X ≤ C|X|²`. -/
theorem coarseStarInv_quad_bounds (X : BlockVec d) :
    (blockBoundConst Λ)⁻¹ * blockVecDot X X ≤
        blockVecDot X (blockMatVecMul (a.coarseStarInv D) X) ∧
      blockVecDot X (blockMatVecMul (a.coarseStarInv D) X) ≤
        blockBoundConst Λ * blockVecDot X X := by
  rw [a.coarseStarInv_eq_blockReflect D]
  exact blockQuad_blockReflect_bounds (a.coarseMatrix_quad_bounds D) X

/-- The entries of `A(D)` are bounded by the constant of (10.40). -/
theorem abs_blockMatEntry_coarseMatrix_le (α β : BlockCoord d) :
    |blockMatEntry (a.coarseMatrix D) α β| ≤ blockBoundConst Λ :=
  abs_blockMatEntry_le_of_quad_le (a.isSymmetricBlockMat_coarseMatrix D)
    (fun X => (mul_nonneg (inv_nonneg.mpr (blockBoundConst_pos Λ).le)
      (blockVecDot_nonneg X)).trans (a.coarseMatrix_quad_bounds D X).1)
    (fun X => (a.coarseMatrix_quad_bounds D X).2) α β

/-- The entries of `A*(D)⁻¹` are bounded by the constant of (10.40). -/
theorem abs_blockMatEntry_coarseStarInv_le (α β : BlockCoord d) :
    |blockMatEntry (a.coarseStarInv D) α β| ≤ blockBoundConst Λ :=
  abs_blockMatEntry_le_of_quad_le (a.isSymmetricBlockMat_coarseStarInv D)
    (fun X => (mul_nonneg (inv_nonneg.mpr (blockBoundConst_pos Λ).le)
      (blockVecDot_nonneg X)).trans (a.coarseStarInv_quad_bounds D X).1)
    (fun X => (a.coarseStarInv_quad_bounds D X).2) α β

/-- **(10.41) for `X, X* ∈ ℝ^{2d}`**:
`J(D, X, X*) = ½ X·A(D)X + ½ X*·A*(D)⁻¹X* - X·X*`. -/
theorem blockJ_eq_blockQuad (X Xs : BlockVec d) :
    a.blockJ D X Xs = (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) +
      (1 / 2 : ℝ) * blockVecDot Xs (blockMatVecMul (a.coarseStarInv D) Xs) -
        blockVecDot X Xs :=
  a.doubleJ_eq_blockQuad D X Xs

/-- `J(D, X, X*) ≥ 0`. -/
theorem blockJ_nonneg (X Xs : BlockVec d) : 0 ≤ a.blockJ D X Xs :=
  a.doubleJ_nonneg D X.1 X.2 Xs.1 Xs.2

/-- **The upper bound of `J`**: `J(D, X, X*) ≤ C (|X|² + |X*|²)` with `C = blockBoundConst Λ`. -/
theorem blockJ_le (X Xs : BlockVec d) :
    a.blockJ D X Xs ≤ blockBoundConst Λ * (blockVecDot X X + blockVecDot Xs Xs) := by
  rw [a.blockJ_eq_blockQuad D]
  have h1 := (a.coarseMatrix_quad_bounds D X).2
  have h2 := (a.coarseStarInv_quad_bounds D Xs).2
  have hs := blockVecDot_nonneg (X + Xs)
  simp only [blockVecDot_add_left, blockVecDot_add_right] at hs
  have hc := blockVecDot_comm Xs X
  have hK := one_le_blockBoundConst Λ
  have hX := blockVecDot_nonneg X
  have hXs := blockVecDot_nonneg Xs
  nlinarith [mul_nonneg (sub_nonneg.mpr hK) (add_nonneg hX hXs)]

/-- `J(D, X, X*) ≤ 2 C` for `X, X* ∈ B₁`. -/
theorem blockJ_le_of_mem_blockUnitBall {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) : a.blockJ D X Xs ≤ 2 * blockBoundConst Λ := by
  have h := a.blockJ_le D X Xs
  have h1 : blockVecDot X X < 1 := hX
  have h2 : blockVecDot Xs Xs < 1 := hXs
  nlinarith [mul_nonneg (blockBoundConst_pos Λ).le
    (show 0 ≤ 2 - (blockVecDot X X + blockVecDot Xs Xs) by linarith)]

/-- `J(□_n, X, X*) ≥ 0`. -/
theorem blockJ_triadicCube_nonneg (n : ℕ) (X Xs : BlockVec d) :
    0 ≤ a.blockJ (triadicCube d n) X Xs :=
  a.blockJ_nonneg (triadicCubeDomain d n) X Xs

/-- `J(□_n, X, X*) ≤ C (|X|² + |X*|²)`. -/
theorem blockJ_triadicCube_le (n : ℕ) (X Xs : BlockVec d) :
    a.blockJ (triadicCube d n) X Xs ≤ blockBoundConst Λ * (blockVecDot X X + blockVecDot Xs Xs) :=
  a.blockJ_le (triadicCubeDomain d n) X Xs

/-- `J(□_n, X, X*) ≤ 2 C` for `X, X* ∈ B₁`. -/
theorem blockJ_triadicCube_le_of_mem_blockUnitBall (n : ℕ) {X Xs : BlockVec d}
    (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d) :
    a.blockJ (triadicCube d n) X Xs ≤ 2 * blockBoundConst Λ :=
  a.blockJ_le_of_mem_blockUnitBall (triadicCubeDomain d n) hX hXs

end GeneralCoefficientField

end QSH
