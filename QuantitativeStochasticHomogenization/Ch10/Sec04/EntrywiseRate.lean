import QuantitativeStochasticHomogenization.Ch10.Sec03.Theorem1011
import QuantitativeStochasticHomogenization.Ch10.Sec03.DoubleMuMeasurability
import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Section 10.4: the entrywise `O₁` rate of the coarse matrices

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.4: the rate of `J(□_n, X, X*)` of Theorem 10.11
gives the rate of the coarse matrices themselves, as in (2.12) and (2.65) of Chapter 2.

By (10.41), `J(□_n, X, 0) = ½ X·A(□_n)X` and `J(□_n, 0, X*) = ½ X*·A*(□_n)⁻¹X*`, and the
deterministic functions `J(X, 0)`, `J(0, X*)` are the same forms of `Ā` and `Ā⁻¹`. A symmetric
matrix is recovered from its quadratic form by polarization; the test vectors are `¼ e_α`,
`¼ (e_α + e_β)`, which lie in the open unit ball `B₁`. Hence every entry of `A(□_n) - Ā` and of
`A*(□_n)⁻¹ - Ā⁻¹` is a combination of three values of `J(□_n, ·) - J(·)` with the factor `16`,
and the Frobenius distance is at most the sum of the absolute values of its entries
(`blockFrobeniusDist_le_sum_abs`). Theorem 10.11 bounds each of the `6 (2d)²` values, and the
triangle inequality for `O₁` (`osBound_finset_sum`) adds them.

## Main results

* `coarseMatrix_entrywise_rate`: there is `α ∈ (0, ½]` such that for every `s ∈ (0, d)` there is
  `C < ∞` with, for every law `P` satisfying (0.10)-(0.11) and every `n`,
  `|A(□_n) - Ā| + |A*(□_n)⁻¹ - Ā⁻¹| ≤ C 3^{-nα(d-s)} + O₁(C 3^{-ns})`.
-/

open MeasureTheory

noncomputable section

namespace QSH

open _root_.Homogenization

variable {d : ℕ} {Λ : ℝ}

/-! ## Polarization of a difference of symmetric block matrices -/

/-- The quadratic form `X ↦ ½ X·MX - ½ X·M'X` of the difference of two block matrices. -/
def blockQuadDiff (M M' : BlockMat d) (X : BlockVec d) : ℝ :=
  (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul M X) -
    (1 / 2 : ℝ) * blockVecDot X (blockMatVecMul M' X)

/-- **Polarization**: for symmetric `M`, `M'`, the entry `(α, β)` of `M - M'` is `16` times a
combination of three values of `blockQuadDiff M M'` at points of the form `¼ e_α`,
`¼ (e_α + e_β)`. -/
theorem blockMatEntry_sub_eq_blockQuadDiff {M M' : BlockMat d} (hM : IsSymmetricBlockMat M)
    (hM' : IsSymmetricBlockMat M') (α β : BlockCoord d) :
    blockMatEntry M α β - blockMatEntry M' α β =
      16 * (blockQuadDiff M M' ((1 / 4 : ℝ) • (blockBasis α + blockBasis β)) -
        blockQuadDiff M M' ((1 / 4 : ℝ) • blockBasis α) -
        blockQuadDiff M M' ((1 / 4 : ℝ) • blockBasis β)) := by
  unfold blockQuadDiff
  simp only [blockQuad_smul, blockBasis_sum_pairing, blockBasis_pairing]
  rw [hM β α, hM' β α]
  ring

theorem abs_sub_sub_le (x y z : ℝ) : |x - y - z| ≤ |x| + |y| + |z| := by
  rw [abs_le]
  constructor <;>
    linarith [abs_nonneg x, abs_nonneg y, abs_nonneg z, le_abs_self x, le_abs_self y,
      le_abs_self z, neg_abs_le x, neg_abs_le y, neg_abs_le z]

/-- The Frobenius distance is at most the sum of the absolute values of the entries. -/
theorem blockFrobeniusDist_le_sum_abs (A B : BlockMat d) :
    blockFrobeniusDist A B ≤
      ∑ α, ∑ β, |blockMatEntry A α β - blockMatEntry B α β| := by
  unfold blockFrobeniusDist
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    abs_nonneg _, ?_⟩
  calc ∑ α, ∑ β, (blockMatEntry A α β - blockMatEntry B α β) ^ 2
      = ∑ α, ∑ β, |blockMatEntry A α β - blockMatEntry B α β| ^ 2 := by
        simp only [sq_abs]
    _ ≤ ∑ α, (∑ β, |blockMatEntry A α β - blockMatEntry B α β|) ^ 2 :=
        Finset.sum_le_sum fun α _ =>
          Finset.sum_sq_le_sq_sum_of_nonneg fun β _ => abs_nonneg _
    _ ≤ (∑ α, ∑ β, |blockMatEntry A α β - blockMatEntry B α β|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun α _ =>
          Finset.sum_nonneg fun β _ => abs_nonneg _

/-- The Frobenius distance of two symmetric block matrices is bounded by the values of
`blockQuadDiff` at the polarization points. -/
theorem blockFrobeniusDist_le_sum_blockQuadDiff {M M' : BlockMat d} (hM : IsSymmetricBlockMat M)
    (hM' : IsSymmetricBlockMat M') :
    blockFrobeniusDist M M' ≤ ∑ α, ∑ β,
      16 * (|blockQuadDiff M M' ((1 / 4 : ℝ) • (blockBasis α + blockBasis β))| +
        |blockQuadDiff M M' ((1 / 4 : ℝ) • blockBasis α)| +
        |blockQuadDiff M M' ((1 / 4 : ℝ) • blockBasis β)|) := by
  refine (blockFrobeniusDist_le_sum_abs M M').trans
    (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_)
  rw [blockMatEntry_sub_eq_blockQuadDiff hM hM' α β, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 16)]
  exact mul_le_mul_of_nonneg_left (abs_sub_sub_le _ _ _) (by norm_num)

/-! ## The polarization points lie in `B₁` -/

theorem zero_mem_blockUnitBall : (0 : BlockVec d) ∈ blockUnitBall d :=
  mem_blockUnitBall_iff.mpr (by rw [blockVecDot_zero_left]; exact one_pos)

theorem smul_blockBasis_mem_blockUnitBall (α : BlockCoord d) :
    (1 / 4 : ℝ) • blockBasis α ∈ blockUnitBall d := by
  rw [mem_blockUnitBall_iff, blockNormSq_smul, blockVecDot_blockBasis_self]
  norm_num

theorem smul_blockBasis_add_mem_blockUnitBall (α β : BlockCoord d) :
    (1 / 4 : ℝ) • (blockBasis α + blockBasis β) ∈ blockUnitBall d := by
  rw [mem_blockUnitBall_iff, blockNormSq_smul]
  have hc : blockVecDot (blockBasis β) (blockBasis α) =
      blockVecDot (blockBasis α) (blockBasis β) := blockVecDot_comm _ _
  have h0 := blockVecDot_nonneg (blockBasis α - blockBasis β)
  simp only [blockVecDot_sub_left_blockVec, blockVecDot_sub_right] at h0
  simp only [blockVecDot_add_left, blockVecDot_add_right]
  rw [blockVecDot_blockBasis_self, blockVecDot_blockBasis_self] at h0 ⊢
  rw [hc] at h0 ⊢
  nlinarith

/-! ## The values of `J(□_n, ·) - J(·)` at the polarization points -/

/-- The three polarization points at the entry `(α, β)`. -/
def polarizationPoint (α β : BlockCoord d) : Fin 3 → BlockVec d :=
  ![(1 / 4 : ℝ) • (blockBasis α + blockBasis β), (1 / 4 : ℝ) • blockBasis α,
    (1 / 4 : ℝ) • blockBasis β]

theorem polarizationPoint_mem (α β : BlockCoord d) (ν : Fin 3) :
    polarizationPoint α β ν ∈ blockUnitBall d := by
  fin_cases ν
  · exact smul_blockBasis_add_mem_blockUnitBall α β
  · exact smul_blockBasis_mem_blockUnitBall α
  · exact smul_blockBasis_mem_blockUnitBall β

/-- The index of the polarization points: the entry `(α, β)`, the choice between `J(·, X, 0)` and
`J(·, 0, X*)`, and the point. -/
abbrev EntryIndex (d : ℕ) : Type := BlockCoord d × BlockCoord d × Bool × Fin 3

/-- `J(□_n, X, 0) - J(X, 0)` for the first value of the switch `σ`, and
`J(□_n, 0, X) - J(0, X)` for the second. -/
def slotJDiff (P : Measure (GeneralCoefficientField d Λ)) (n : ℕ) (σ : Bool) (X : BlockVec d)
    (a : GeneralCoefficientField d Λ) : ℝ :=
  a.blockJ (triadicCube d n) (cond σ X 0) (cond σ 0 X) -
    effectiveBlockJ P (cond σ X 0) (cond σ 0 X)

theorem cond_mem_blockUnitBall (σ : Bool) {X : BlockVec d} (hX : X ∈ blockUnitBall d) :
    cond σ X 0 ∈ blockUnitBall d ∧ cond σ 0 X ∈ blockUnitBall d := by
  cases σ
  · exact ⟨zero_mem_blockUnitBall, hX⟩
  · exact ⟨hX, zero_mem_blockUnitBall⟩

theorem slotJDiff_true (P : Measure (GeneralCoefficientField d Λ)) (n : ℕ) (X : BlockVec d)
    (a : GeneralCoefficientField d Λ) :
    slotJDiff P n true X a =
      blockQuadDiff (a.coarseMatrix (triadicCubeDomain d n)) (effectiveBlockMatrix P) X := by
  have h := a.blockJ_eq_blockQuad (triadicCubeDomain d n) X 0
  rw [coe_triadicCubeDomain] at h
  unfold slotJDiff effectiveBlockJ blockQuadDiff
  simp only [Bool.cond_true]
  rw [h]
  simp only [blockVecDot_zero_left, blockVecDot_zero_right]
  ring

theorem slotJDiff_false (P : Measure (GeneralCoefficientField d Λ)) (n : ℕ) (X : BlockVec d)
    (a : GeneralCoefficientField d Λ) :
    slotJDiff P n false X a =
      blockQuadDiff (a.coarseStarInv (triadicCubeDomain d n))
        (Book.Ch02.blockMatInv (effectiveBlockMatrix P)) X := by
  have h := a.blockJ_eq_blockQuad (triadicCubeDomain d n) 0 X
  rw [coe_triadicCubeDomain] at h
  unfold slotJDiff effectiveBlockJ blockQuadDiff
  simp only [Bool.cond_false]
  rw [h]
  simp only [blockVecDot_zero_left]
  ring

/-! ## The deterministic bound -/

/-- The sum of the Frobenius distances of `A(□_n)` and `A*(□_n)⁻¹` is bounded by
`16` times the sum of `|J(□_n, ·) - J(·)|` at the polarization points. -/
theorem blockFrobeniusDist_add_le_sum_slotJDiff (P : Measure (GeneralCoefficientField d Λ))
    (hAbar : IsSymmetricBlockMat (effectiveBlockMatrix P)) (n : ℕ)
    (a : GeneralCoefficientField d Λ) :
    blockFrobeniusDist (a.coarseMatrix (triadicCubeDomain d n)) (effectiveBlockMatrix P) +
        blockFrobeniusDist (a.coarseStarInv (triadicCubeDomain d n))
          (Book.Ch02.blockMatInv (effectiveBlockMatrix P)) ≤
      ∑ i : EntryIndex d,
        16 * |slotJDiff P n i.2.2.1 (polarizationPoint i.1 i.2.1 i.2.2.2) a| := by
  have h1 := blockFrobeniusDist_le_sum_blockQuadDiff
    (a.isSymmetricBlockMat_coarseMatrix (triadicCubeDomain d n)) hAbar
  have h2 := blockFrobeniusDist_le_sum_blockQuadDiff
    (a.isSymmetricBlockMat_coarseStarInv (triadicCubeDomain d n))
    (isSymmetricBlockMat_blockMatInv hAbar)
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  simp only [← Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, slotJDiff_true,
    slotJDiff_false, polarizationPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  ring

/-! ## The sum rule for `O₁` with one extra term -/

/-- The triangle inequality for `O₁` for `Z + ∑ i, Y i` over a finite (possibly empty) index set. -/
theorem osBound_add_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*} [Fintype ι]
    {Z : Ω → ℝ} {θ₀ : ℝ} {Y : ι → Ω → ℝ} {θ : ι → ℝ} (hZ : OsBound P Z 1 θ₀)
    (hY : ∀ i, OsBound P (Y i) 1 (θ i)) :
    OsBound P (fun ω => Z ω + ∑ i, Y i ω) 1 (θ₀ + ∑ i, θ i) := by
  have h := osBound_finset_sum (P := P) (Finset.univ : Finset (Option ι)) Finset.univ_nonempty
    (X := fun o ω => o.elim (Z ω) fun i => Y i ω) (s := 1) (θ := fun o => o.elim θ₀ θ) le_rfl
    (fun o _ => by
      cases o with
      | none => exact hZ
      | some i => exact hY i)
  simpa [Fintype.sum_option] using h

/-! ## Measurability -/

theorem measurable_blockFrobeniusDist_coarseMatrix (D : Book.Ch02.Domain d) (M : BlockMat d) :
    Measurable fun a : GeneralCoefficientField d Λ => blockFrobeniusDist (a.coarseMatrix D) M := by
  unfold blockFrobeniusDist
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ fun α _ => Finset.measurable_sum _ fun β _ =>
      ((measurable_blockMatEntry_coarseMatrix_general D α β).sub_const _).pow_const 2)

theorem measurable_blockFrobeniusDist_coarseStarInv (D : Book.Ch02.Domain d) (M : BlockMat d) :
    Measurable fun a : GeneralCoefficientField d Λ => blockFrobeniusDist (a.coarseStarInv D) M := by
  unfold blockFrobeniusDist
  exact Real.continuous_sqrt.measurable.comp
    (Finset.measurable_sum _ fun α _ => Finset.measurable_sum _ fun β _ =>
      ((measurable_blockMatEntry_coarseStarInv_general D α β).sub_const _).pow_const 2)

/-! ## The stochastic bound -/

/-- **The entrywise bound from the bounds of `J`**: if `|J(□_n, X, X*) - J(X, X*)| ≤ c₀ + O₁(θ₀)`
for all `X, X* ∈ B₁`, then `|A(□_n) - Ā| + |A*(□_n)⁻¹ - Ā⁻¹| ≤ N c₀ + O₁(N θ₀)`, with
`N = 16 · 6 (2d)² + 1`. -/
theorem osBound_blockFrobeniusDist_coarse_of_blockJ_bounds
    (P : Measure (GeneralCoefficientField d Λ))
    (hAbar : IsSymmetricBlockMat (effectiveBlockMatrix P)) (n : ℕ) {c₀ θ₀ : ℝ}
    (hJ : ∀ X ∈ blockUnitBall d, ∀ Xs ∈ blockUnitBall d,
      OsBound P (fun a => |a.blockJ (triadicCube d n) X Xs - effectiveBlockJ P X Xs| - c₀) 1 θ₀) :
    OsBound P (fun a =>
      blockFrobeniusDist (a.coarseMatrix (triadicCubeDomain d n)) (effectiveBlockMatrix P) +
        blockFrobeniusDist (a.coarseStarInv (triadicCubeDomain d n))
          (Book.Ch02.blockMatInv (effectiveBlockMatrix P)) -
        (16 * (Fintype.card (EntryIndex d) : ℝ) + 1) * c₀) 1
      ((16 * (Fintype.card (EntryIndex d) : ℝ) + 1) * θ₀) := by
  have hZ := hJ 0 zero_mem_blockUnitBall 0 zero_mem_blockUnitBall
  have hY : ∀ i : EntryIndex d, OsBound P (fun a =>
      16 * (|slotJDiff P n i.2.2.1 (polarizationPoint i.1 i.2.1 i.2.2.2) a| - c₀)) 1
      (16 * θ₀) := by
    intro i
    have hmem := cond_mem_blockUnitBall i.2.2.1 (polarizationPoint_mem i.1 i.2.1 i.2.2.2)
    exact (hJ _ hmem.1 _ hmem.2).const_mul (by norm_num : (0 : ℝ) < 16)
  have hsum := osBound_add_sum hZ hY
  have hθ : θ₀ + ∑ _i : EntryIndex d, 16 * θ₀ =
      (16 * (Fintype.card (EntryIndex d) : ℝ) + 1) * θ₀ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hθ] at hsum
  refine hsum.of_le ?_ fun a => ?_
  · exact (((measurable_blockFrobeniusDist_coarseMatrix _ _).add
      (measurable_blockFrobeniusDist_coarseStarInv _ _)).sub_const _)
  · have hd := blockFrobeniusDist_add_le_sum_slotJDiff P hAbar n a
    have hs : ∑ i : EntryIndex d,
        16 * (|slotJDiff P n i.2.2.1 (polarizationPoint i.1 i.2.1 i.2.2.2) a| - c₀) =
        (∑ i : EntryIndex d,
          16 * |slotJDiff P n i.2.2.1 (polarizationPoint i.1 i.2.1 i.2.2.2) a|) -
          (Fintype.card (EntryIndex d) : ℝ) * (16 * c₀) := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have h0 : 0 ≤ |a.blockJ (triadicCube d n) 0 0 - effectiveBlockJ P 0 0| := abs_nonneg _
    linarith

/-! ## The frozen-style statement -/

/-- **The entrywise rate of the coarse matrices** (Section 10.4): there is `α ∈ (0, ½]` such that
for every `s ∈ (0, d)` there is `C < ∞` with, for every law satisfying (0.10)-(0.11) and every
`n ∈ ℕ`, `|A(□_n) - Ā| + |A*(□_n)⁻¹ - Ā⁻¹| ≤ C 3^{-nα(d-s)} + O₁(C 3^{-ns})`. The statement
`Y ≤ A + O₁(θ)` is `OsBound P (Y - A) 1 θ`, as in (0.42). -/
def coarseMatrix_entrywise_rate_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P → ∀ n : ℕ,
      OsBound P (fun a =>
        blockFrobeniusDist (a.coarseMatrix (triadicCubeDomain d n)) (effectiveBlockMatrix P) +
          blockFrobeniusDist (a.coarseStarInv (triadicCubeDomain d n))
            (Book.Ch02.blockMatInv (effectiveBlockMatrix P)) -
          C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s)))) 1 (C * (3 : ℝ) ^ (-((n : ℝ) * s)))

/-- **The entrywise `O₁` rate of the coarse matrices**, from Theorem 10.11 by polarization. -/
theorem coarseMatrix_entrywise_rate (d : ℕ) (Λ : ℝ) :
    coarseMatrix_entrywise_rate_statement d Λ := by
  obtain ⟨α, hα0, hα1, h⟩ := theorem_10_11 d Λ
  refine ⟨α, hα0, hα1, fun s hs0 hs1 => ?_⟩
  obtain ⟨C₀, hC₀, hC⟩ := h s hs0 hs1
  refine ⟨(16 * (Fintype.card (EntryIndex d) : ℝ) + 1) * C₀, by positivity, fun P hP n => ?_⟩
  have := osBound_blockFrobeniusDist_coarse_of_blockJ_bounds P (isSymmetricBlockMat_effective hP)
    n (hC P hP n)
  simpa only [mul_assoc] using this

end QSH
