import QuantitativeStochasticHomogenization.Ch10.Sec03.CubeBounds
import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1012

/-!
# Section 10.3: deterministic comparison of `J(U, X, X*)` with `J(X, X*)`

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.3, the deterministic step used at the end of the
proof of Theorem 10.11 (the book does not state it): for a symmetric matrix `Ā` with
`Λ⁻¹ I ≤ Ā ≤ Λ I`, a field `a` of `Ω` and a domain `U`,
`|J(U, X, X*) - J_Ā(X, X*)| ≤ C sup_{X' ∈ B₁} J(U, X', Ā X')^{1/2}` for `X, X* ∈ B₁`
(`abs_blockJ_sub_matrixBlockJ_le_sSup`), with `C = C(d, Λ)`, where
`J_Ā(X, X*) = ½ X·ĀX + ½ X*·Ā⁻¹X* - X·X*` (`matrixBlockJ`).

The proof is that of Lemma 2.7 and Theorem 2.4 combined with Lemma 10.12:
by (10.41), `J(U, X, X*) - J_Ā(X, X*) = ½ X·(A(U) - Ā)X + ½ X*·(A*(U)⁻¹ - Ā⁻¹)X*`; the first term is
bounded by the Frobenius distance `|A(U) - Ā|`. For the second term, `A*(U)⁻¹ - Ā⁻¹ =
A*(U)⁻¹ (Ā - A*(U)) Ā⁻¹`, so it equals `Z·(Ā - A*(U))Y` with `Z = A*(U)⁻¹X*` and `Y = Ā⁻¹X*`,
which is bounded by `|Ā - A*(U)| |Z| |Y|`; the norms of `Z` and `Y` are bounded through the
bounds (10.40) of `A*(U)⁻¹` and the bounds of `Ā⁻¹` (`blockMatInv_quad_bounds_of_inv_le`). The
distances are bounded by Lemma 10.12 (`lemma_10_12`).

The deterministic quantity of the random setting is `effectiveBlockJ P = matrixBlockJ (Ā P)`
(`effectiveBlockJ_eq_matrixBlockJ`), see `abs_blockJ_sub_effectiveBlockJ_le_sSup`.
-/

open MeasureTheory

noncomputable section

namespace QSH

open _root_.Homogenization

variable {d : ℕ} {Λ : ℝ}

/-! ## The deterministic function `J_M(X, X*)` -/

/-- **`J_M(X, X*) = ½ X·MX + ½ X*·M⁻¹X* - X·X*`** for a `2d × 2d` block matrix `M`. -/
def matrixBlockJ (M : BlockMat d) (X Xs : BlockVec d) : ℝ :=
  (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul M X) +
    (1 / 2 : ℝ) * blockVecDot Xs (blockMatVecMul (Book.Ch02.blockMatInv M) Xs) -
      blockVecDot X Xs

/-- The deterministic limit `J(X, X*)` of Section 10.3 is `J_Ā(X, X*)`. -/
theorem effectiveBlockJ_eq_matrixBlockJ (P : Measure (GeneralCoefficientField d Λ))
    (X Xs : BlockVec d) :
    effectiveBlockJ P X Xs = matrixBlockJ (effectiveBlockMatrix P) X Xs :=
  rfl

/-! ## Linear algebra -/

theorem blockFrobeniusDist_nonneg (A B : BlockMat d) : 0 ≤ blockFrobeniusDist A B :=
  Real.sqrt_nonneg _

theorem blockFrobeniusDist_comm (A B : BlockMat d) :
    blockFrobeniusDist A B = blockFrobeniusDist B A := by
  unfold blockFrobeniusDist
  congr 1
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

theorem sum_sq_toFullBlockVec (u : BlockVec d) :
    ∑ α, toFullBlockVec u α ^ 2 = blockVecDot u u := by
  rw [← dotProduct_toFullBlockVec]
  simp only [dotProduct, sq]

/-- `u·Mv` as a double sum over the coordinates. -/
theorem blockVecDot_blockMatVecMul_eq_sum (M : BlockMat d) (X Y : BlockVec d) :
    blockVecDot X (blockMatVecMul M Y) =
      ∑ α, ∑ β, blockMatEntry M α β * (toFullBlockVec X α * toFullBlockVec Y β) := by
  rw [← dotProduct_toFullBlockVec, toFullBlockVec_blockMatVecMul]
  simp only [dotProduct, Matrix.mulVec, toFullBlockMat_apply_eq]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by ring

/-- `(u·Av - u·Bv)² ≤ |A - B|² |u|² |v|²` for the Frobenius distance. -/
theorem sq_blockVecDot_sub_le (A B : BlockMat d) (u v : BlockVec d) :
    (blockVecDot u (blockMatVecMul A v) - blockVecDot u (blockMatVecMul B v)) ^ 2 ≤
      blockFrobeniusDist A B ^ 2 * (blockVecDot u u * blockVecDot v v) := by
  have e : blockVecDot u (blockMatVecMul A v) - blockVecDot u (blockMatVecMul B v) =
      ∑ p : BlockCoord d × BlockCoord d, (blockMatEntry A p.1 p.2 - blockMatEntry B p.1 p.2) *
        (toFullBlockVec u p.1 * toFullBlockVec v p.2) := by
    rw [blockVecDot_blockMatVecMul_eq_sum, blockVecDot_blockMatVecMul_eq_sum,
      Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun β _ => by ring
  have hF : blockFrobeniusDist A B ^ 2 = ∑ p : BlockCoord d × BlockCoord d,
      (blockMatEntry A p.1 p.2 - blockMatEntry B p.1 p.2) ^ 2 := by
    unfold blockFrobeniusDist
    rw [Real.sq_sqrt (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => sq_nonneg _)]
    simp only [Fintype.sum_prod_type]
  have hG : ∑ p : BlockCoord d × BlockCoord d, (toFullBlockVec u p.1 * toFullBlockVec v p.2) ^ 2 =
      blockVecDot u u * blockVecDot v v := by
    rw [← sum_sq_toFullBlockVec u, ← sum_sq_toFullBlockVec v, Finset.sum_mul_sum]
    simp only [Fintype.sum_prod_type, mul_pow]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : BlockCoord d × BlockCoord d => blockMatEntry A p.1 p.2 - blockMatEntry B p.1 p.2)
    (fun p : BlockCoord d × BlockCoord d => toFullBlockVec u p.1 * toFullBlockVec v p.2)
  rw [e, hF, ← hG]
  exact hcs

/-- `|u·Av - u·Bv| ≤ |A - B| c` if `|u|²|v|² ≤ c²`. -/
theorem abs_blockVecDot_sub_le (A B : BlockMat d) (u v : BlockVec d) {c : ℝ} (hc : 0 ≤ c)
    (huv : blockVecDot u u * blockVecDot v v ≤ c ^ 2) :
    |blockVecDot u (blockMatVecMul A v) - blockVecDot u (blockMatVecMul B v)| ≤
      blockFrobeniusDist A B * c := by
  refine abs_le.mpr (abs_le_of_sq_le_sq' ?_ (mul_nonneg (blockFrobeniusDist_nonneg A B) hc))
  calc _ ≤ blockFrobeniusDist A B ^ 2 * (blockVecDot u u * blockVecDot v v) :=
        sq_blockVecDot_sub_le A B u v
    _ ≤ blockFrobeniusDist A B ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_left huv (sq_nonneg _)
    _ = (blockFrobeniusDist A B * c) ^ 2 := by ring

/-- `X*·S⁻¹X* - X*·Ā⁻¹X* = Z·ĀY - Z·SY` with `Z = S⁻¹X*` and `Y = Ā⁻¹X*`, that is
`S⁻¹ - Ā⁻¹ = S⁻¹(Ā - S)Ā⁻¹`, for a symmetric left inverse `S⁻¹` of `S` and a right inverse `Ā⁻¹`
of `Ā`. -/
theorem blockQuad_inv_sub {S Si Ab Abi : BlockMat d} (hSi : IsSymmetricBlockMat Si)
    (hinv : ∀ X : BlockVec d, blockMatVecMul Si (blockMatVecMul S X) = X)
    (hAb : ∀ X : BlockVec d, blockMatVecMul Ab (blockMatVecMul Abi X) = X) (Xs : BlockVec d) :
    blockVecDot Xs (blockMatVecMul Si Xs) - blockVecDot Xs (blockMatVecMul Abi Xs) =
      blockVecDot (blockMatVecMul Si Xs) (blockMatVecMul Ab (blockMatVecMul Abi Xs)) -
        blockVecDot (blockMatVecMul Si Xs) (blockMatVecMul S (blockMatVecMul Abi Xs)) := by
  rw [hAb]
  have h1 := blockVecDot_blockMatVecMul_comm_of_isSymmetricBlockMat hSi Xs
    (blockMatVecMul S (blockMatVecMul Abi Xs))
  rw [hinv] at h1
  have h2 := blockVecDot_comm (blockMatVecMul Si Xs) Xs
  have h3 := blockVecDot_comm (blockMatVecMul S (blockMatVecMul Abi Xs)) (blockMatVecMul Si Xs)
  linarith

/-! ## The comparison -/

namespace GeneralCoefficientField

/-- Either `1 ≤ Λ`, or the space is trivial: `|ξ|² ≤ ξ·a(x)ξ ≤ Λ|ξ|²`. -/
theorem one_le_or_forall_euclideanSq_eq_zero (a : GeneralCoefficientField d Λ) :
    1 ≤ Λ ∨ ∀ ξ : Vec d, euclideanSq ξ = 0 := by
  by_cases h : 1 ≤ Λ
  · exact Or.inl h
  · refine Or.inr fun ξ => ?_
    have h1 := (a.elliptic 0 ξ).1
    have h2 := a.dot_mulVec_le 0 ξ
    have h0 := euclideanSq_nonneg ξ
    have h3 : Λ < 1 := not_le.mp h
    exact le_antisymm (by nlinarith [h1.trans h2]) h0

/-- **The deterministic comparison in terms of Frobenius distances**: if `Ā` is symmetric with
`Λ⁻¹|X|² ≤ X·ĀX ≤ Λ|X|²` and `1 ≤ Λ`, then
`|J(D, X, X*) - J_Ā(X, X*)| ≤ ½ |A(D) - Ā| |X|² + ½ C Λ |A*(D) - Ā| |X*|²`, `C = blockBoundConst Λ`. -/
theorem abs_blockJ_sub_matrixBlockJ_le (a : GeneralCoefficientField d Λ)
    (D : Book.Ch02.Domain d) {Abar : BlockMat d} (hsym : IsSymmetricBlockMat Abar) (hΛ : 1 ≤ Λ)
    (hell : ∀ X : BlockVec d, Λ⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul Abar X) ∧
      blockVecDot X (blockMatVecMul Abar X) ≤ Λ * blockVecDot X X) (X Xs : BlockVec d) :
    |a.blockJ D X Xs - matrixBlockJ Abar X Xs| ≤
      (1 / 2 : ℝ) * blockFrobeniusDist (a.coarseMatrix D) Abar * blockVecDot X X +
        (1 / 2 : ℝ) * (blockBoundConst Λ * Λ) * blockFrobeniusDist (a.coarseStar D) Abar *
          blockVecDot Xs Xs := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hK0 := blockBoundConst_pos Λ
  have hw := blockVecDot_nonneg Xs
  obtain ⟨hdet, hAisym, hAiB⟩ := blockMatInv_quad_bounds_of_inv_le hsym hΛ hell
  have hAbar : ∀ Z : BlockVec d, blockMatVecMul Abar
      (blockMatVecMul (Book.Ch02.blockMatInv Abar) Z) = Z :=
    blockMatVecMul_blockMatInv_blockMatVecMul hdet
  have hZ : blockVecDot (blockMatVecMul (a.coarseStarInv D) Xs)
      (blockMatVecMul (a.coarseStarInv D) Xs) ≤ blockBoundConst Λ ^ 2 * blockVecDot Xs Xs :=
    blockNormSq_blockMatVecMul_le (a.isSymmetricBlockMat_coarseStarInv D)
      (fun Z => le_trans (mul_nonneg (inv_nonneg.mpr hK0.le) (blockVecDot_nonneg Z))
        (a.coarseStarInv_quad_bounds D Z).1)
      (fun Z => (a.coarseStarInv_quad_bounds D Z).2) Xs
  have hY : blockVecDot (blockMatVecMul (Book.Ch02.blockMatInv Abar) Xs)
      (blockMatVecMul (Book.Ch02.blockMatInv Abar) Xs) ≤ Λ ^ 2 * blockVecDot Xs Xs :=
    blockNormSq_blockMatVecMul_le hAisym
      (fun Z => le_trans (mul_nonneg (inv_nonneg.mpr hΛ0.le) (blockVecDot_nonneg Z)) (hAiB Z).1)
      (fun Z => (hAiB Z).2) Xs
  have T1 := abs_blockVecDot_sub_le (a.coarseMatrix D) Abar X X (c := blockVecDot X X)
    (blockVecDot_nonneg X) (sq _).ge
  have T2 := abs_blockVecDot_sub_le Abar (a.coarseStar D) (blockMatVecMul (a.coarseStarInv D) Xs)
    (blockMatVecMul (Book.Ch02.blockMatInv Abar) Xs)
    (c := blockBoundConst Λ * Λ * blockVecDot Xs Xs)
    (mul_nonneg (mul_nonneg hK0.le hΛ0.le) hw)
    (calc _ ≤ (blockBoundConst Λ ^ 2 * blockVecDot Xs Xs) * (Λ ^ 2 * blockVecDot Xs Xs) :=
          mul_le_mul hZ hY (blockVecDot_nonneg _) (mul_nonneg (sq_nonneg _) hw)
      _ = (blockBoundConst Λ * Λ * blockVecDot Xs Xs) ^ 2 := by ring)
  rw [← blockQuad_inv_sub (a.isSymmetricBlockMat_coarseStarInv D)
    (a.coarseStarInv_mulVec_coarseStar_mulVec D) hAbar Xs,
    blockFrobeniusDist_comm Abar (a.coarseStar D)] at T2
  have e1 : a.blockJ D X Xs - matrixBlockJ Abar X Xs =
      (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul (a.coarseMatrix D) X) -
          blockVecDot X (blockMatVecMul Abar X)) +
        (1 / 2 : ℝ) * (blockVecDot Xs (blockMatVecMul (a.coarseStarInv D) Xs) -
          blockVecDot Xs (blockMatVecMul (Book.Ch02.blockMatInv Abar) Xs)) := by
    rw [a.blockJ_eq_blockQuad D]
    unfold matrixBlockJ
    ring
  rw [e1]
  have hT1 := abs_le.mp T1
  have hT2 := abs_le.mp T2
  rw [abs_le]
  constructor <;> linarith [hT1.1, hT1.2, hT2.1, hT2.2]

end GeneralCoefficientField

/-- **The deterministic comparison of `J(U, X, X*)` with `J_Ā(X, X*)`.** There is `C(d, Λ) < ∞`
such that for every symmetric matrix `Ā` with `Λ⁻¹ I ≤ Ā ≤ Λ I`, every field `a` of `Ω`, every
domain `U` and all `X, X* ∈ B₁`,
`|J(U, X, X*) - J_Ā(X, X*)| ≤ C sup_{X' ∈ B₁} J(U, X', Ā X')^{1/2}`. -/
theorem abs_blockJ_sub_matrixBlockJ_le_sSup :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Abar : BlockMat d, IsSymmetricBlockMat Abar →
      (∀ X : BlockVec d,
        Λ⁻¹ * (euclideanSq X.1 + euclideanSq X.2) ≤ blockVecDot X (blockMatVecMul Abar X) ∧
          blockVecDot X (blockMatVecMul Abar X) ≤ Λ * (euclideanSq X.1 + euclideanSq X.2)) →
      ∀ (a : GeneralCoefficientField d Λ) (D : Book.Ch02.Domain d) (X Xs : BlockVec d),
        X ∈ blockUnitBall d → Xs ∈ blockUnitBall d →
        |a.blockJ D X Xs - matrixBlockJ Abar X Xs| ≤
          C * sSup ((fun X' : BlockVec d => Real.sqrt (a.doubleJ D X'.1 X'.2
            (blockMatVecMul Abar X').1 (blockMatVecMul Abar X').2)) '' blockUnitBall d) := by
  obtain ⟨C12, hC12, h12⟩ := lemma_10_12 (d := d) (Λ := Λ)
  have hC0 : 0 ≤ blockBoundConst Λ * max Λ 1 * C12 :=
    mul_nonneg (mul_nonneg (blockBoundConst_pos Λ).le (le_trans zero_le_one (le_max_right _ _)))
      hC12
  refine ⟨blockBoundConst Λ * max Λ 1 * C12, hC0, fun Abar hsym hell a D X Xs hX hXs => ?_⟩
  obtain ⟨hbdd, hdist⟩ := h12 Abar hsym hell a D
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = sSup ((fun X' : BlockVec d => Real.sqrt (a.doubleJ D X'.1 X'.2
      (blockMatVecMul Abar X').1 (blockMatVecMul Abar X').2)) '' blockUnitBall d) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    exact Real.sSup_nonneg (by rintro _ ⟨X', _, rfl⟩; exact Real.sqrt_nonneg _)
  rw [← hδ] at hdist ⊢
  rcases a.one_le_or_forall_euclideanSq_eq_zero with hΛ | hz
  · rw [max_eq_left hΛ]
    have hell' : ∀ X : BlockVec d, Λ⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul Abar X) ∧
        blockVecDot X (blockMatVecMul Abar X) ≤ Λ * blockVecDot X X := fun X => by
      rw [blockVecDot_self_eq_euclideanSq]
      exact hell X
    have hb := a.abs_blockJ_sub_matrixBlockJ_le D hsym hΛ hell' X Xs
    have hw1 : blockVecDot X X ≤ 1 := by
      have h : euclideanSq X.1 + euclideanSq X.2 < 1 := hX
      rw [blockVecDot_self_eq_euclideanSq]
      exact h.le
    have hw2 : blockVecDot Xs Xs ≤ 1 := by
      have h : euclideanSq Xs.1 + euclideanSq Xs.2 < 1 := hXs
      rw [blockVecDot_self_eq_euclideanSq]
      exact h.le
    have hdA := blockFrobeniusDist_nonneg (a.coarseMatrix D) Abar
    have hdS := blockFrobeniusDist_nonneg (a.coarseStar D) Abar
    have hm1 : 1 ≤ blockBoundConst Λ * Λ := one_le_mul_of_one_le_of_one_le
      (one_le_blockBoundConst Λ) hΛ
    have hm0 : 0 ≤ blockBoundConst Λ * Λ := le_trans zero_le_one hm1
    have a1 : blockFrobeniusDist (a.coarseMatrix D) Abar * blockVecDot X X ≤
        blockFrobeniusDist (a.coarseMatrix D) Abar := mul_le_of_le_one_right hdA hw1
    have a2 : blockBoundConst Λ * Λ * (blockFrobeniusDist (a.coarseStar D) Abar *
          blockVecDot Xs Xs) ≤ blockBoundConst Λ * Λ * blockFrobeniusDist (a.coarseStar D) Abar :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hdS hw2) hm0
    have g1 : blockFrobeniusDist (a.coarseMatrix D) Abar ≤
        blockBoundConst Λ * Λ * blockFrobeniusDist (a.coarseMatrix D) Abar :=
      le_mul_of_one_le_left hdA hm1
    have g2 : blockBoundConst Λ * Λ * (blockFrobeniusDist (a.coarseMatrix D) Abar +
        blockFrobeniusDist (a.coarseStar D) Abar) ≤ blockBoundConst Λ * Λ * (C12 * δ) :=
      mul_le_mul_of_nonneg_left hdist hm0
    have g3 : blockBoundConst Λ * Λ * (C12 * δ) ≤ 2 * (blockBoundConst Λ * Λ * (C12 * δ)) := by
      have := mul_nonneg hm0 (mul_nonneg hC12 hδ0)
      linarith
    refine hb.trans ?_
    linarith [a1, a2, g1, g2, g3]
  · have hz0 : ∀ Z W : BlockVec d, blockVecDot Z W = 0 := fun Z W => by
      have h1 := sq_blockVecDot_le_blockVecDot_mul_blockVecDot Z W
      have h2 : blockVecDot Z Z = 0 := by
        simp [blockVecDot_self_eq_euclideanSq, hz]
      rw [h2, zero_mul] at h1
      exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h1 (sq_nonneg _))
    have h0 : |a.blockJ D X Xs - matrixBlockJ Abar X Xs| = 0 := by
      rw [a.blockJ_eq_blockQuad D]
      unfold matrixBlockJ
      simp [hz0]
    rw [h0]
    exact mul_nonneg hC0 hδ0

/-- **The comparison for the random setting**: `J(X, X*) = effectiveBlockJ P X X*` is `J_Ā` for
`Ā = effectiveBlockMatrix P`. If `Ā` is symmetric with `Λ⁻¹ I ≤ Ā ≤ Λ I`
(`effectiveBlockMatrix_statement`), then for every field `a`, domain `U` and `X, X* ∈ B₁`,
`|J(U, X, X*) - J(X, X*)| ≤ C sup_{X' ∈ B₁} J(U, X', Ā X')^{1/2}`. -/
theorem abs_blockJ_sub_effectiveBlockJ_le_sSup :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Measure (GeneralCoefficientField d Λ),
      IsSymmetricBlockMat (effectiveBlockMatrix P) →
      (∀ X : BlockVec d,
        Λ⁻¹ * (euclideanSq X.1 + euclideanSq X.2) ≤
            blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) ∧
          blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) ≤
            Λ * (euclideanSq X.1 + euclideanSq X.2)) →
      ∀ (a : GeneralCoefficientField d Λ) (D : Book.Ch02.Domain d) (X Xs : BlockVec d),
        X ∈ blockUnitBall d → Xs ∈ blockUnitBall d →
        |a.blockJ D X Xs - effectiveBlockJ P X Xs| ≤
          C * sSup ((fun X' : BlockVec d => Real.sqrt (a.doubleJ D X'.1 X'.2
            (blockMatVecMul (effectiveBlockMatrix P) X').1
            (blockMatVecMul (effectiveBlockMatrix P) X').2)) '' blockUnitBall d) := by
  obtain ⟨C, hC0, h⟩ := abs_blockJ_sub_matrixBlockJ_le_sSup (d := d) (Λ := Λ)
  exact ⟨C, hC0, fun P hsym hell a D X Xs hX hXs => h _ hsym hell a D X Xs hX hXs⟩

end QSH
