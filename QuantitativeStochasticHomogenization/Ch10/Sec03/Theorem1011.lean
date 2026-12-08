import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1016
import QuantitativeStochasticHomogenization.Ch10.Sec03.ExpectedDecay
import QuantitativeStochasticHomogenization.Ch10.Sec03.JComparison
import QuantitativeStochasticHomogenization.Ch10.Sec03.Translation
import QuantitativeStochasticHomogenization.Ch10.Sec03.DoubleMuMeasurability
import QuantitativeStochasticHomogenization.Ch01.Sec03.TriadicPartition
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Section 10.3: Theorem 10.11 from the decay of `E J(□_n, X, ĀX)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.3, proof of Theorem 10.11: the decay `E J(□_n, X, ĀX) ≤ C 3^{-nα}`
(`expected_blockJ_decay_statement`) implies the stochastic bound (10.49) of Theorem 10.11
(`theorem_10_11_of_expected_decay`).

## Contents

* The deterministic comparison of `J(□_n, X, X*)` with `J(X, X*)` by the square root of the trace
  `Σ_α J(□_n, e_α, Ā e_α)` (`exists_abs_blockJ_sub_effectiveBlockJ_le`): the comparison of
  `JComparison.lean` for the ellipticity constant `max Λ C`, the field being viewed as a field with
  that constant (`relaxEllipticity`), and the trace bound for the nonnegative quadratic form
  `X ↦ J(U, X, Ā X)` (`blockJ_effective_le_sum_basis`).
* Concentration (Lemma A.7): the subadditivity of `J` along the triadic partition of a cube
  (`blockJ_cube_le_sum`) and `osBound_blockJ_triadicCube_sub_two`:
  `J(□_{n+m+1}, X, X*) ≤ 2 E J(□_n, X, X*) + O_1(K 3^{-md})`.
* The stochastic bound for the trace and its square root (`osBound_abs_blockJ_sub_effectiveBlockJ`):
  `(a + b)^{1/2} ≤ a^{1/2} + (2 a^{1/2})⁻¹ b`.
* The choice of the scales and of the exponent `α` (`theorem_10_11_of_expected_decay`).
-/

open MeasureTheory Filter ProbabilityTheory

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec BlockMat BlockCoord blockVecDot blockMatVecMul blockBasis
  IsSymmetricBlockMat ofFullBlockMat toFullBlockMat toFullBlockVec dotProduct_toFullBlockVec
  toFullBlockVec_blockMatVecMul toFullBlockMat_ofFullBlockMat isSymmetricBlockMat_of_isSymm
  isSymm_toFullBlockMat_of_isSymmetricBlockMat blockMatVecMul_smul blockVecDot_smul_left
  blockVecDot_smul_right blockVecDot_nonneg)
open _root_.Homogenization.Book.Ch02 (Domain)

variable {d : ℕ} {Λ : ℝ}

/-! ## The frozen statement -/

/-- **Theorem 10.11**, (10.49): there is `α(d, Λ) ∈ (0, ½]` such that for every `s ∈ (0, d)` there is
`C(s, d, Λ) < ∞` with, for every law satisfying (0.10)-(0.11), every `n ∈ ℕ` and every
`X, X* ∈ B₁`, `|J(□_n, X, X*) - J(X, X*)| ≤ C 3^{-nα(d-s)} + O₁(C 3^{-ns})`. The statement
`Y ≤ A + O₁(θ)` is `OsBound P (Y - A) 1 θ`, as in (0.42). -/
def theorem_10_11_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P → ∀ n : ℕ,
      ∀ X ∈ blockUnitBall d, ∀ Xs ∈ blockUnitBall d,
        OsBound P (fun a => |a.blockJ (triadicCube d n) X Xs - effectiveBlockJ P X Xs| -
          C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s)))) 1 (C * (3 : ℝ) ^ (-((n : ℝ) * s)))

/-! ## Fields with a larger ellipticity constant -/

/-- A field of `Ω(Λ)` is a field of `Ω(Λ')` for `Λ ≤ Λ'`: the same coefficients. -/
def GeneralCoefficientField.relaxEllipticity {Λ' : ℝ} (h : Λ ≤ Λ')
    (a : GeneralCoefficientField d Λ) : GeneralCoefficientField d Λ' where
  field := a.field
  aestronglyMeasurable := a.aestronglyMeasurable
  elliptic := fun x ξ => ⟨(a.elliptic x ξ).1,
    (a.elliptic x ξ).2.trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))⟩

theorem GeneralCoefficientField.relaxEllipticity_doubleJ {Λ' : ℝ} (h : Λ ≤ Λ')
    (a : GeneralCoefficientField d Λ) (U : Set (Vec d)) (p q qs ps : Vec d) :
    (a.relaxEllipticity h).doubleJ U p q qs ps = a.doubleJ U p q qs ps :=
  rfl

/-! ## The quadratic form `X ↦ J(U, X, ĀX)` -/

theorem GeneralCoefficientField.blockJ_smul_smul (a : GeneralCoefficientField d Λ) (D : Domain d)
    (c : ℝ) (X Y : BlockVec d) :
    a.blockJ (D : Set (Vec d)) (c • X) (c • Y) = c ^ 2 * a.blockJ (D : Set (Vec d)) X Y := by
  rw [a.blockJ_eq_blockQuad D, a.blockJ_eq_blockQuad D, blockQuad_smul, blockQuad_smul,
    blockVecDot_smul_left, blockVecDot_smul_right]
  ring

/-- **The trace bound**: for a symmetric `Ā`, the nonnegative quadratic form `X ↦ J(D, X, ĀX)`
satisfies `J(D, X, ĀX) ≤ |X|² Σ_α J(D, e_α, Ā e_α)`. -/
theorem GeneralCoefficientField.blockJ_effective_le_sum_basis (a : GeneralCoefficientField d Λ)
    (D : Domain d) {Ab : BlockMat d} (hAb : IsSymmetricBlockMat Ab) {X : BlockVec d}
    (hX : blockVecDot X X ≤ 1) :
    a.blockJ (D : Set (Vec d)) X (blockMatVecMul Ab X) ≤
      ∑ α, a.blockJ (D : Set (Vec d)) (blockBasis α) (blockMatVecMul Ab (blockBasis α)) := by
  have hA := isSymm_toFullBlockMat_of_isSymmetricBlockMat (a.isSymmetricBlockMat_coarseMatrix D)
  have hB := isSymm_toFullBlockMat_of_isSymmetricBlockMat (a.isSymmetricBlockMat_coarseStarInv D)
  have hC := isSymm_toFullBlockMat_of_isSymmetricBlockMat hAb
  have hCBC :
      (toFullBlockMat Ab * toFullBlockMat (a.coarseStarInv D) * toFullBlockMat Ab).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hC.eq, hB.eq, Matrix.mul_assoc]
  have hdot : ∀ y w : BlockCoord d → ℝ,
      dotProduct y (Matrix.mulVec (toFullBlockMat Ab) w) =
        dotProduct (Matrix.mulVec (toFullBlockMat Ab) y) w := by
    intro y w
    have h := Matrix.vecMul_transpose (toFullBlockMat Ab) y
    rw [hC.eq] at h
    rw [Matrix.dotProduct_mulVec, h]
  have hquad : ∀ (N : BlockMat d) (Y : BlockVec d), blockVecDot Y (blockMatVecMul N Y) =
      dotProduct (toFullBlockVec Y) (Matrix.mulVec (toFullBlockMat N) (toFullBlockVec Y)) := by
    intro N Y
    rw [← dotProduct_toFullBlockVec, toFullBlockVec_blockMatVecMul]
  obtain ⟨M, hMdef⟩ : ∃ M : BlockMat d, M = ofFullBlockMat ((1 / 2 : ℝ) •
      toFullBlockMat (a.coarseMatrix D) + (1 / 2 : ℝ) • (toFullBlockMat Ab *
        toFullBlockMat (a.coarseStarInv D) * toFullBlockMat Ab) - toFullBlockMat Ab) := ⟨_, rfl⟩
  have hMf : toFullBlockMat M = (1 / 2 : ℝ) • toFullBlockMat (a.coarseMatrix D) +
      (1 / 2 : ℝ) • (toFullBlockMat Ab * toFullBlockMat (a.coarseStarInv D) * toFullBlockMat Ab) -
        toFullBlockMat Ab := by
    rw [hMdef, toFullBlockMat_ofFullBlockMat]
  have hMsym : IsSymmetricBlockMat M := by
    rw [hMdef]
    exact isSymmetricBlockMat_of_isSymm (((hA.smul _).add (hCBC.smul _)).sub hC)
  have hq : ∀ Y : BlockVec d,
      blockVecDot Y (blockMatVecMul M Y) = a.blockJ (D : Set (Vec d)) Y (blockMatVecMul Ab Y) := by
    intro Y
    rw [a.blockJ_eq_blockQuad D, hquad M Y, hquad (a.coarseMatrix D) Y,
      hquad (a.coarseStarInv D) (blockMatVecMul Ab Y),
      ← dotProduct_toFullBlockVec Y (blockMatVecMul Ab Y), toFullBlockVec_blockMatVecMul Ab Y,
      hMf]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
    rw [hdot (toFullBlockVec Y)
      (Matrix.mulVec (toFullBlockMat (a.coarseStarInv D))
        (Matrix.mulVec (toFullBlockMat Ab) (toFullBlockVec Y)))]
  have h0 : ∀ Y : BlockVec d, 0 ≤ blockVecDot Y (blockMatVecMul M Y) := fun Y => by
    rw [hq Y]
    exact a.blockJ_nonneg D Y _
  have h := quad_le_sum_basis hMsym h0 X
  simp only [hq] at h
  have hS : 0 ≤ ∑ α, a.blockJ (D : Set (Vec d)) (blockBasis α)
      (blockMatVecMul Ab (blockBasis α)) :=
    Finset.sum_nonneg fun α _ => a.blockJ_nonneg D _ _
  exact h.trans (mul_le_of_le_one_left hS hX)

/-- The trace `Σ_α J(□_n, e_α, Ā e_α)` over the basis of `ℝ^{2d}`. -/
def blockTraceJ (P : Measure (GeneralCoefficientField d Λ)) (a : GeneralCoefficientField d Λ)
    (n : ℕ) : ℝ :=
  ∑ α : BlockCoord d, a.blockJ (triadicCube d n) (blockBasis α)
    (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α))

theorem blockTraceJ_nonneg (P : Measure (GeneralCoefficientField d Λ))
    (a : GeneralCoefficientField d Λ) (n : ℕ) : 0 ≤ blockTraceJ P a n :=
  Finset.sum_nonneg fun _ _ => a.blockJ_triadicCube_nonneg n _ _

/-! ## The deterministic comparison -/

/-- The constants of (10.47)-(10.48) seen through the quadratic forms: `Ā` is symmetric and
`|Āv|² ≤ C² |v|²`, with `C` depending only on `d` and `Λ`. -/
theorem exists_effective_bounds (d : ℕ) (Λ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      IsSymmetricBlockMat (effectiveBlockMatrix P) ∧ ∀ v : BlockVec d,
        blockVecDot (blockMatVecMul (effectiveBlockMatrix P) v)
          (blockMatVecMul (effectiveBlockMatrix P) v) ≤ C ^ 2 * blockVecDot v v := by
  obtain ⟨C, hC, h⟩ := effectiveBlockMatrix_holds d Λ
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨-, hsym, hq⟩ := h P hP
  refine ⟨hsym, fun v => blockNormSq_blockMatVecMul_le hsym (c := C) (fun X => ?_) (fun X => ?_) v⟩
  · have h1 := (hq X).1
    rw [← blockVecDot_self_eq_euclideanSq] at h1
    exact le_trans (mul_nonneg (inv_nonneg.2 hC0.le) (blockVecDot_nonneg X)) h1
  · have h2 := (hq X).2
    rwa [← blockVecDot_self_eq_euclideanSq] at h2

/-- **The comparison of `J(□_n, X, X*)` with `J(X, X*)`**: there is `C(d, Λ)` such that, for every
law satisfying (0.10)-(0.11), `|J(□_n, X, X*) - J(X, X*)| ≤ C (Σ_α J(□_n, e_α, Ā e_α))^{1/2}`. -/
theorem exists_abs_blockJ_sub_effectiveBlockJ_le (d : ℕ) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      ∀ (a : GeneralCoefficientField d Λ) (n : ℕ) (X Xs : BlockVec d),
        X ∈ blockUnitBall d → Xs ∈ blockUnitBall d →
        |a.blockJ (triadicCube d n) X Xs - effectiveBlockJ P X Xs| ≤
          C * Real.sqrt (blockTraceJ P a n) := by
  obtain ⟨C₁, hC₁, hall⟩ := effectiveBlockMatrix_holds d Λ
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  obtain ⟨C₆, hC₆, h6⟩ := abs_blockJ_sub_matrixBlockJ_le_sSup (d := d) (Λ := max Λ C₁)
  refine ⟨C₆, hC₆, fun P hP a n X Xs hX hXs => ?_⟩
  obtain ⟨-, hsym, hq⟩ := hall P hP
  have hell : ∀ Y : BlockVec d,
      (max Λ C₁)⁻¹ * (euclideanSq Y.1 + euclideanSq Y.2) ≤
          blockVecDot Y (blockMatVecMul (effectiveBlockMatrix P) Y) ∧
        blockVecDot Y (blockMatVecMul (effectiveBlockMatrix P) Y) ≤
          max Λ C₁ * (euclideanSq Y.1 + euclideanSq Y.2) := fun Y => by
    have hnn : 0 ≤ euclideanSq Y.1 + euclideanSq Y.2 :=
      add_nonneg (euclideanSq_nonneg _) (euclideanSq_nonneg _)
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hC₁0 (le_max_right _ _)) hnn)
        (hq Y).1,
      le_trans (hq Y).2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)⟩
  have hmain : |a.blockJ (triadicCube d n) X Xs - effectiveBlockJ P X Xs| ≤
      C₆ * sSup ((fun X' : BlockVec d => Real.sqrt (a.doubleJ (triadicCube d n) X'.1 X'.2
        (blockMatVecMul (effectiveBlockMatrix P) X').1
        (blockMatVecMul (effectiveBlockMatrix P) X').2)) '' blockUnitBall d) :=
    h6 (effectiveBlockMatrix P) hsym hell (a.relaxEllipticity (le_max_left Λ C₁))
      (triadicCubeDomain d n) X Xs hX hXs
  have h0 : (0 : BlockVec d) ∈ blockUnitBall d :=
    mem_blockUnitBall_iff.mpr (by rw [blockVecDot_zero_left]; exact one_pos)
  have hsup : sSup ((fun X' : BlockVec d => Real.sqrt (a.doubleJ (triadicCube d n) X'.1 X'.2
        (blockMatVecMul (effectiveBlockMatrix P) X').1
        (blockMatVecMul (effectiveBlockMatrix P) X').2)) '' blockUnitBall d) ≤
      Real.sqrt (blockTraceJ P a n) := by
    refine csSup_le ⟨_, 0, h0, rfl⟩ ?_
    rintro _ ⟨X', hX', rfl⟩
    exact Real.sqrt_le_sqrt (a.blockJ_effective_le_sum_basis (triadicCubeDomain d n) hsym
      (mem_blockUnitBall_iff.1 hX').le)
  exact hmain.trans (mul_le_mul_of_nonneg_left hsup hC₆)

/-! ## Subadditivity along the triadic partition of a cube -/

theorem latticeShift_partitionCenter_eq (N k : ℕ) (j : Fin d → Fin (3 ^ k)) :
    latticeShift (partitionCenter N k j) = (3 : ℝ) ^ N • triadicOffset k j := by
  funext i
  rw [latticeShift_partitionCenter_apply]
  simp [triadicOffset]

theorem cube_offset_eq_partitionCube (N k : ℕ) (j : Fin d → Fin (3 ^ k)) :
    cube ((3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N) = partitionCube N k j := by
  rw [partitionCube_eq_cube, latticeShift_partitionCenter_eq]

/-- The cell `z_j + □_N` of the partition of `□_{N+k}` as a domain. -/
def cellDomain (N k : ℕ) (j : Fin d → Fin (3 ^ k)) : Domain d :=
  centeredCubeDomain ((3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N) (by positivity)

theorem coe_cellDomain (N k : ℕ) (j : Fin d → Fin (3 ^ k)) :
    ((cellDomain N k j : Domain d) : Set (Vec d)) = partitionCube N k j :=
  cube_offset_eq_partitionCube N k j

theorem GeneralCoefficientField.blockJ_triadicCube_le_sum_partition
    (b : GeneralCoefficientField d Λ) (N k : ℕ) (X Xs : BlockVec d) :
    b.blockJ (triadicCube d (N + k)) X Xs ≤ ((3 : ℝ) ^ (k * d))⁻¹ *
      ∑ j : Fin d → Fin (3 ^ k), b.blockJ (partitionCube N k j) X Xs := by
  have hdisj : Pairwise (Function.onFun Disjoint fun j : Fin d → Fin (3 ^ k) =>
      ((cellDomain N k j : Domain d) : Set (Vec d))) := by
    intro j j' hjj'
    have h := pairwise_disjoint_partitionCube (d := d) N k hjj'
    simpa only [Function.onFun, coe_cellDomain] using h
  have hsub : ∀ j : Fin d → Fin (3 ^ k), ((cellDomain N k j : Domain d) : Set (Vec d)) ⊆
      ((triadicCubeDomain d (N + k) : Domain d) : Set (Vec d)) := fun j => by
    rw [coe_cellDomain, coe_triadicCubeDomain]
    exact partitionCube_subset N k j
  have hcover : volume (((triadicCubeDomain d (N + k) : Domain d) : Set (Vec d)) \
      ⋃ j : Fin d → Fin (3 ^ k), ((cellDomain N k j : Domain d) : Set (Vec d))) = 0 := by
    simpa only [coe_cellDomain, coe_triadicCubeDomain] using
      volume_triadicCube_diff_partitionCube (d := d) N k
  have h := b.lemma_10_10_subadditive (triadicCubeDomain d (N + k)) (cellDomain N k) hdisj hsub
    hcover X.1 X.2 Xs.1 Xs.2
  simp only [coe_cellDomain, coe_triadicCubeDomain, volumeReal_partitionCube_div] at h
  unfold GeneralCoefficientField.blockJ
  refine h.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_div, ← pow_mul]

/-- **Subadditivity on cubes**: `J(□_{3^{N+k}}(c))` is at most the mean of `J` over the `3^{kd}`
cubes of side `3^N` of the triadic partition. -/
theorem GeneralCoefficientField.blockJ_cube_le_sum (a : GeneralCoefficientField d Λ) (c : Vec d)
    (N k : ℕ) (X Xs : BlockVec d) :
    a.blockJ (cube c ((3 : ℝ) ^ (N + k))) X Xs ≤ ((3 : ℝ) ^ (k * d))⁻¹ *
      ∑ j : Fin d → Fin (3 ^ k),
        a.blockJ (cube (c + (3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)) X Xs := by
  have e0 : a.blockJ (cube c ((3 : ℝ) ^ (N + k))) X Xs =
      (a.translate c).blockJ (triadicCube d (N + k)) X Xs := by
    rw [GeneralCoefficientField.blockJ_translate, triadicCube_eq_cube, translateSet_cube,
      zero_add]
  have ej : ∀ j : Fin d → Fin (3 ^ k),
      a.blockJ (cube (c + (3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)) X Xs =
        (a.translate c).blockJ (partitionCube N k j) X Xs := by
    intro j
    rw [GeneralCoefficientField.blockJ_translate, ← cube_offset_eq_partitionCube,
      translateSet_cube, add_comm]
  rw [e0]
  simp_rw [ej]
  exact (a.translate c).blockJ_triadicCube_le_sum_partition N k X Xs

/-! ## Bounds and measurability on cubes -/

theorem cube_eq_empty_of_not_pos (hd : 0 < d) (c : Vec d) {R : ℝ} (hR : ¬ 0 < R) :
    cube c R = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h := hx ⟨0, hd⟩
  have := abs_nonneg (x ⟨0, hd⟩ - c ⟨0, hd⟩)
  linarith [not_lt.1 hR]

theorem blockJ_cube_bounds (hd : 0 < d) (a : GeneralCoefficientField d Λ) (c : Vec d) (R : ℝ)
    (X Xs : BlockVec d) :
    0 ≤ a.blockJ (cube c R) X Xs ∧
      a.blockJ (cube c R) X Xs ≤ blockBoundConst Λ * (blockVecDot X X + blockVecDot Xs Xs) := by
  by_cases hR : 0 < R
  · exact ⟨a.blockJ_nonneg (centeredCubeDomain c R hR) X Xs,
      a.blockJ_le (centeredCubeDomain c R hR) X Xs⟩
  · rw [cube_eq_empty_of_not_pos hd c hR, a.blockJ_empty]
    exact ⟨le_rfl, mul_nonneg (blockBoundConst_pos Λ).le
      (add_nonneg (blockVecDot_nonneg _) (blockVecDot_nonneg _))⟩

theorem measurable_blockJ_cube_local (hd : 0 < d) (c : Vec d) (R : ℝ) (X Xs : BlockVec d) :
    @Measurable (GeneralCoefficientField d Λ) ℝ (generalLocalSigma (cube c R)) _
      (fun a => a.blockJ (cube c R) X Xs) := by
  by_cases hR : 0 < R
  · exact measurable_blockJ_domain (centeredCubeDomain c R hR) X Xs
  · have h : (fun a : GeneralCoefficientField d Λ => a.blockJ (cube c R) X Xs) = fun _ => 0 := by
      funext a
      rw [cube_eq_empty_of_not_pos hd c hR, a.blockJ_empty]
    rw [h]
    exact @measurable_const _ _ _ (generalLocalSigma (cube c R)) _

/-! ## Concentration of `J` -/

/-- **Lemma A.7 for `J(□_n, X, X*)`**: `J(□_{n+m+1}, X, X*) ≤ 2 E J(□_n, X, X*) + O_1(K 3^{-md})`
for any `K ≥ C(|X|² + |X*|²)`. -/
theorem osBound_blockJ_triadicCube_sub_two (hd : 0 < d) {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) (X Xs : BlockVec d) {K : ℝ} (hK : 0 < K)
    (hXK : blockBoundConst Λ * (blockVecDot X X + blockVecDot Xs Xs) ≤ K) (m n : ℕ) :
    OsBound P (fun a => a.blockJ (triadicCube d (n + m + 1)) X Xs -
      2 * ∫ a', a'.blockJ (triadicCube d n) X Xs ∂P) 1 (K / 3 ^ (m * d)) := by
  have := hP.1
  exact osBound_triadicCube_sub_two_integral (P := P) (F := generalLocalSigma)
    hP.hasUnitRange monotone_generalLocalSigma generalLocalSigma_le
    (ρ := fun U a => a.blockJ U X Xs) hK
    (fun c R => measurable_blockJ_cube_local hd c R X Xs)
    (fun c R a => ⟨(blockJ_cube_bounds hd a c R X Xs).1,
      (blockJ_cube_bounds hd a c R X Xs).2.trans hXK⟩)
    (fun z c R => identDistrib_blockJ_cube hP z c R X Xs)
    (fun c N k a => a.blockJ_cube_le_sum c N k X Xs) m n

/-! ## The square root -/

/-- `(W)^{1/2} ≤ t + (W - t²) / (2t)`, in the form used for the comparison. -/
theorem sqrt_tangent_bound {C t W E J : ℝ} (hC : 0 < C) (ht : 0 < t) (hW : 0 ≤ W)
    (hE : E ≤ t ^ 2) (hJ : J ≤ C * Real.sqrt W) : J - C * t ≤ C / (2 * t) * (W - E) := by
  have htne : t ≠ 0 := ht.ne'
  have hr0 : 0 < C / (2 * t) := by positivity
  have hr : C / (2 * t) * (2 * t) = C := by field_simp
  have hCs : C * Real.sqrt W = C / (2 * t) * (2 * t * Real.sqrt W) := by rw [← mul_assoc, hr]
  have hCt : C * t = C / (2 * t) * (2 * t * t) := by rw [← mul_assoc, hr]
  have h : 2 * t * Real.sqrt W ≤ t ^ 2 + W := by
    nlinarith [sq_nonneg (Real.sqrt W - t), Real.sq_sqrt hW]
  have h1 := mul_le_mul_of_nonneg_left h hr0.le
  have h2 := mul_le_mul_of_nonneg_left hE hr0.le
  nlinarith [h1, h2, hJ, hCs, hCt]

/-- A measurable function that is nonpositive is `O_1` of any positive scale. -/
theorem osBound_one_of_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {θ : ℝ} (hf : Measurable f) (h : ∀ ω, f ω ≤ 0)
    (hθ : 0 < θ) : OsBound P f 1 θ := by
  refine ⟨hf, one_pos, hθ, ?_⟩
  have : ∀ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (f ω) 0) ^ (1 : ℝ))) = 1 := fun ω => by
    simp [max_eq_right (h ω)]
  simp only [this, lintegral_const, one_mul, measure_univ]
  norm_num

theorem measurable_abs_blockJ_sub_const (n : ℕ) (X Xs : BlockVec d) (c₁ c₂ : ℝ) :
    Measurable (fun a : GeneralCoefficientField d Λ =>
      |a.blockJ (triadicCube d n) X Xs - c₁| - c₂) :=
  ((measurable_blockJ_general (triadicCubeDomain d n) X Xs).sub_const _).abs.sub_const _

/-- **The stochastic bound for the comparison**: if `E` of the trace at scale `n₀` is at most
`t²/2`, then `|J(□_n, X, X*) - J(X, X*)| ≤ C t + O_1((C / 2t) N K 3^{-md})`, `n = n₀ + m + 1`. -/
theorem osBound_abs_blockJ_sub_effectiveBlockJ (hd : 0 < d)
    {P : Measure (GeneralCoefficientField d Λ)} (hP : GeneralLawHypotheses P) {C K' t : ℝ}
    (hC : 0 < C) (hK' : 0 < K') (ht : 0 < t)
    (hKα : ∀ α : BlockCoord d, blockBoundConst Λ * (blockVecDot (blockBasis α) (blockBasis α) +
      blockVecDot (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α))
        (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α))) ≤ K')
    (n₀ m : ℕ)
    (hE : ∑ α : BlockCoord d, 2 * ∫ a, a.blockJ (triadicCube d n₀) (blockBasis α)
      (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α)) ∂P ≤ t ^ 2)
    (hpt : ∀ (a : GeneralCoefficientField d Λ) (X Xs : BlockVec d), X ∈ blockUnitBall d →
      Xs ∈ blockUnitBall d → |a.blockJ (triadicCube d (n₀ + m + 1)) X Xs -
        effectiveBlockJ P X Xs| ≤ C * Real.sqrt (blockTraceJ P a (n₀ + m + 1)))
    {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d) :
    OsBound P (fun a => |a.blockJ (triadicCube d (n₀ + m + 1)) X Xs - effectiveBlockJ P X Xs| -
      C * t) 1 (C / (2 * t) * ((Fintype.card (BlockCoord d) : ℝ) * (K' / 3 ^ (m * d)))) := by
  have := hP.1
  have : Nonempty (BlockCoord d) := ⟨Sum.inl ⟨0, hd⟩⟩
  have hsum : OsBound P (fun a => ∑ α : BlockCoord d,
      (a.blockJ (triadicCube d (n₀ + m + 1)) (blockBasis α)
        (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α)) -
        2 * ∫ a', a'.blockJ (triadicCube d n₀) (blockBasis α)
          (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α)) ∂P)) 1
      (∑ _α : BlockCoord d, K' / 3 ^ (m * d)) :=
    osBound_finset_sum Finset.univ Finset.univ_nonempty le_rfl fun α _ =>
      osBound_blockJ_triadicCube_sub_two hd hP _ _ hK' (hKα α) m n₀
  have hscaled := hsum.const_mul (c := C / (2 * t)) (div_pos hC (mul_pos two_pos ht))
  have e : ∑ _α : BlockCoord d, K' / 3 ^ (m * d) =
      (Fintype.card (BlockCoord d) : ℝ) * (K' / 3 ^ (m * d)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [e] at hscaled
  refine hscaled.of_le (measurable_abs_blockJ_sub_const _ X Xs _ _) fun a => ?_
  have hW0 := blockTraceJ_nonneg P a (n₀ + m + 1)
  have h := sqrt_tangent_bound hC ht hW0 hE (hpt a X Xs hX hXs)
  have e2 : ∑ α : BlockCoord d, (a.blockJ (triadicCube d (n₀ + m + 1)) (blockBasis α)
        (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α)) -
        2 * ∫ a', a'.blockJ (triadicCube d n₀) (blockBasis α)
          (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α)) ∂P) =
      blockTraceJ P a (n₀ + m + 1) - ∑ α : BlockCoord d, 2 * ∫ a', a'.blockJ (triadicCube d n₀)
        (blockBasis α) (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α)) ∂P := by
    rw [blockTraceJ, Finset.sum_sub_distrib]
  rw [e2]
  exact h

/-- `E J(□_n, e_α, Ā e_α) ≤ 4 C₀ 3^{-nα₀}` from the decay on `B₁` (`e_α = 2 · (½ e_α)`). -/
theorem integral_blockJ_basis_le {P : Measure (GeneralCoefficientField d Λ)} {α₀ C₀ : ℝ}
    (hdec : ∀ (n : ℕ) (X : BlockVec d), X ∈ blockUnitBall d →
      ∫ a, a.blockJ (triadicCube d n) X (blockMatVecMul (effectiveBlockMatrix P) X) ∂P ≤
        C₀ * (3 : ℝ) ^ (-((n : ℝ) * α₀)))
    (α : BlockCoord d) (n : ℕ) :
    ∫ a, a.blockJ (triadicCube d n) (blockBasis α)
        (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α)) ∂P ≤
      4 * (C₀ * (3 : ℝ) ^ (-((n : ℝ) * α₀))) := by
  have hmem : (1 / 2 : ℝ) • blockBasis α ∈ blockUnitBall d := by
    rw [mem_blockUnitBall_iff, blockNormSq_smul, blockVecDot_blockBasis_self]
    norm_num
  have e : ∀ a : GeneralCoefficientField d Λ, a.blockJ (triadicCube d n) ((1 / 2 : ℝ) • blockBasis α)
      (blockMatVecMul (effectiveBlockMatrix P) ((1 / 2 : ℝ) • blockBasis α)) =
      (1 / 2 : ℝ) ^ 2 * a.blockJ (triadicCube d n) (blockBasis α)
        (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α)) := fun a => by
    rw [blockMatVecMul_smul]
    exact a.blockJ_smul_smul (triadicCubeDomain d n) _ _ _
  have h := hdec n _ hmem
  simp only [e] at h
  rw [integral_const_mul] at h
  linarith

/-! ## The choice of the scales -/

/-- The arithmetic of the proof: for `n ≥ 1` there are `n₀, m` with `n = n₀ + m + 1`,
`n₀ = ⌊εn⌋`, `ε = 2(d - s)/(2d + α₀)`, such that, with `α = α₀/(2d + α₀)`,
`3^{-n₀α₀/2} ≤ 3 · 3^{-nα(d-s)}` and `3^{n₀α₀/2} 3^{-md} ≤ 3^d 3^{-ns}`. -/
theorem exists_scales {α₀ s : ℝ} {d n : ℕ} (hα₀ : 0 < α₀) (hα₀2 : α₀ ≤ 1 / 2) (hd : 0 < d)
    (hs0 : 0 < s) (hsd : s < d) (hn : 0 < n) :
    ∃ n₀ m : ℕ, n = n₀ + m + 1 ∧
      (3 : ℝ) ^ (-((n₀ : ℝ) * α₀ / 2)) ≤
        3 * (3 : ℝ) ^ (-((n : ℝ) * (α₀ / (2 * d + α₀)) * ((d : ℝ) - s))) ∧
      ((3 : ℝ) ^ (-((n₀ : ℝ) * α₀ / 2)))⁻¹ * ((3 : ℝ) ^ (m * d))⁻¹ ≤
        (3 : ℝ) ^ d * (3 : ℝ) ^ (-((n : ℝ) * s)) := by
  have hD : 0 < 2 * (d : ℝ) + α₀ := by positivity
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = α₀ / (2 * d + α₀) := ⟨_, rfl⟩
  rw [← hα]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (d : ℝ) - s := ⟨_, rfl⟩
  rw [← hη]
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 * η / (2 * d + α₀) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one hD]
    linarith
  have hεE : ε * (α₀ / 2 + d) = η := by
    rw [hε, div_mul_eq_mul_div, div_eq_iff hD.ne']
    ring
  have hαη : α * η = ε * α₀ / 2 := by rw [hα, hε]; ring
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = ⌊ε * n⌋₊ := ⟨_, rfl⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀a : (n₀ : ℝ) ≤ ε * n := by
    rw [hn₀]
    exact Nat.floor_le (by positivity)
  have hn₀b : ε * n - 1 ≤ n₀ := by
    rw [hn₀]
    linarith [Nat.lt_floor_add_one (ε * n)]
  have hn₀c : n₀ < n := by
    have h1 : ε * n < n := mul_lt_of_lt_one_left (by linarith) hε1
    have : (n₀ : ℝ) < n := by linarith
    exact_mod_cast this
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = n₀ + m + 1 := ⟨n - 1 - n₀, by omega⟩
  have hmR : (n : ℝ) = n₀ + m + 1 := by exact_mod_cast hm
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have h3' : (0 : ℝ) < 3 := by norm_num
  refine ⟨n₀, m, hm, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hn₀b (show (0 : ℝ) ≤ α₀ / 2 by positivity)
    have h2 : (n : ℝ) * α * η = n * (ε * α₀ / 2) := by rw [mul_assoc, hαη]
    calc (3 : ℝ) ^ (-((n₀ : ℝ) * α₀ / 2)) ≤ (3 : ℝ) ^ (1 + -((n : ℝ) * α * η)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [h1, h2, hα₀2])
      _ = 3 * (3 : ℝ) ^ (-((n : ℝ) * α * η)) := by
          rw [Real.rpow_add h3', Real.rpow_one]
  · have e1 : ((3 : ℝ) ^ (-((n₀ : ℝ) * α₀ / 2)))⁻¹ * ((3 : ℝ) ^ (m * d))⁻¹ =
        (3 : ℝ) ^ ((n₀ : ℝ) * α₀ / 2 - (m : ℝ) * d) := by
      rw [← Real.rpow_neg h3, neg_neg, ← Real.rpow_natCast (3 : ℝ) (m * d),
        ← Real.rpow_neg h3, ← Real.rpow_add h3']
      congr 1
      push_cast
      ring
    have hexp : (n₀ : ℝ) * α₀ / 2 - (m : ℝ) * d ≤ (d : ℝ) - n * s := by
      have h1 := mul_le_mul_of_nonneg_right hn₀a (show (0 : ℝ) ≤ α₀ / 2 + d by positivity)
      have h2 : ε * n * (α₀ / 2 + d) = n * η := by
        rw [show ε * n * (α₀ / 2 + d) = n * (ε * (α₀ / 2 + d)) by ring, hεE]
      have h3 : (m : ℝ) * d = ((n : ℝ) - 1 - n₀) * d := by
        rw [show (m : ℝ) = n - 1 - n₀ by linarith]
      have h4 : (n : ℝ) * η = n * d - n * s := by rw [hη]; ring
      linarith [h1, h2, h3, h4]
    rw [e1, ← Real.rpow_natCast, ← Real.rpow_add h3']
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The expected value of the trace at scale `n₀`: `Σ_α 2 E J(□_{n₀}, e_α, Ā e_α) ≤ t²`. -/
theorem sum_two_integral_basis_le {P : Measure (GeneralCoefficientField d Λ)}
    {α₀ C₀ q u Nr : ℝ} (hN : 0 < Nr)
    (hNr : Nr = (Fintype.card (BlockCoord d) : ℝ)) (hq2 : q ^ 2 = 8 * Nr * (C₀ + 1)) (n₀ : ℕ)
    (hu2 : u ^ 2 = (3 : ℝ) ^ (-((n₀ : ℝ) * α₀)))
    (hdec : ∀ (n : ℕ) (X : BlockVec d), X ∈ blockUnitBall d →
      ∫ a, a.blockJ (triadicCube d n) X (blockMatVecMul (effectiveBlockMatrix P) X) ∂P ≤
        C₀ * (3 : ℝ) ^ (-((n : ℝ) * α₀))) :
    ∑ α' : BlockCoord d, 2 * ∫ a, a.blockJ (triadicCube d n₀) (blockBasis α')
      (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α')) ∂P ≤ (q * u) ^ 2 := by
  have hx0 : 0 ≤ (3 : ℝ) ^ (-((n₀ : ℝ) * α₀)) := Real.rpow_nonneg (by norm_num) _
  calc _ ≤ ∑ _α : BlockCoord d, 2 * (4 * (C₀ * (3 : ℝ) ^ (-((n₀ : ℝ) * α₀)))) :=
        Finset.sum_le_sum fun α' _ => by
          have := integral_blockJ_basis_le hdec α' n₀
          linarith
    _ = Nr * (8 * C₀ * (3 : ℝ) ^ (-((n₀ : ℝ) * α₀))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNr]
        ring
    _ ≤ (q * u) ^ 2 := by
        rw [mul_pow, hq2, hu2]
        nlinarith [mul_nonneg hN.le hx0]

/-! ## Theorem 10.11 -/

/-- **Theorem 10.11 from the decay of `E J(□_n, X, ĀX)`**: the proof of the book. The trace of
`J(□_n, ·, Ā ·)` is at most `2 · 4N C₀ 3^{-n₀α₀} + O_1(N K 3^{-md})` for `n = n₀ + m + 1`
(Lemma A.7), its square root is at most `t + (2t)⁻¹ (W - t²)`, and `n₀ = ⌊εn⌋` with
`ε = 2(d - s)/(2d + α₀)`, `α = α₀/(2d + α₀)`. -/
theorem theorem_10_11_of_expected_decay (d : ℕ) (Λ : ℝ) :
    expected_blockJ_decay_statement d Λ → theorem_10_11_statement d Λ := by
  rintro ⟨α₀, C₀, hα₀, hα₀2, hC₀, hdec⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1 / 2, by norm_num, le_rfl, fun s hs hsd => ?_⟩
    have h := hs.trans hsd
    simp at h
  obtain ⟨C₁, -, hbd⟩ := exists_effective_bounds d Λ
  obtain ⟨C₆, hC₆, hpt⟩ := exists_abs_blockJ_sub_effectiveBlockJ_le d Λ
  have : Nonempty (BlockCoord d) := ⟨Sum.inl ⟨0, hd⟩⟩
  have hdR : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  obtain ⟨Nr, hNr⟩ : ∃ Nr : ℝ, Nr = (Fintype.card (BlockCoord d) : ℝ) := ⟨_, rfl⟩
  have hN : 0 < Nr := by rw [hNr]; exact_mod_cast Fintype.card_pos
  have hKc := blockBoundConst_pos Λ
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = blockBoundConst Λ * (1 + C₁ ^ 2) := ⟨_, rfl⟩
  have hK'0 : 0 < K' := by rw [hK']; positivity
  have hKα : ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      ∀ α : BlockCoord d, blockBoundConst Λ * (blockVecDot (blockBasis α) (blockBasis α) +
        blockVecDot (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α))
          (blockMatVecMul (effectiveBlockMatrix P) (blockBasis α))) ≤ K' := by
    intro P hP α
    have h := (hbd P hP).2 (blockBasis α)
    rw [blockVecDot_blockBasis_self, mul_one] at h
    rw [blockVecDot_blockBasis_self, hK']
    exact mul_le_mul_of_nonneg_left (by linarith) hKc.le
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = α₀ / (2 * d + α₀) := ⟨_, rfl⟩
  have hD : 0 < 2 * (d : ℝ) + α₀ := by positivity
  have hα0 : 0 < α := by rw [hα]; positivity
  have hα2 : α ≤ 1 / 2 := by
    rw [hα, div_le_div_iff₀ hD (by norm_num)]
    linarith
  refine ⟨α, hα0, hα2, fun s hs0 hsd => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (d : ℝ) - s := ⟨_, rfl⟩
  rw [← hη]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.sqrt (8 * Nr * (C₀ + 1)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact Real.sqrt_pos.2 (by positivity)
  have hq2 : q ^ 2 = 8 * Nr * (C₀ + 1) := by rw [hq]; exact Real.sq_sqrt (by positivity)
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = C₆ + 1 := ⟨_, rfl⟩
  have hC'0 : 0 < C' := by rw [hC']; linarith
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 3 * C' * q + C' * Nr * K' * 3 ^ d / (2 * q) +
      C' * (Nr * K' + 1) := ⟨_, rfl⟩
  have hp1 : 0 ≤ 3 * C' * q := by positivity
  have hp2 : 0 ≤ C' * Nr * K' * 3 ^ d / (2 * q) := by positivity
  have hp3 : 0 ≤ C' * (Nr * K' + 1) := by positivity
  have hCpos : 0 < C := by rw [hCdef]; positivity
  have hC1 : 3 * C' * q ≤ C := by rw [hCdef]; linarith
  have hC2 : C' * Nr * K' * 3 ^ d / (2 * q) ≤ C := by rw [hCdef]; linarith
  have hC3 : C' * (Nr * K' + 1) ≤ C := by rw [hCdef]; linarith
  refine ⟨C, hCpos, fun P hP n X hX Xs hXs => ?_⟩
  have hPprob : IsProbabilityMeasure P := hP.1
  have hC'le : C₆ ≤ C' := by rw [hC']; linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one]
    refine osBound_one_of_nonpos (measurable_abs_blockJ_sub_const 0 X Xs _ _) (fun a => ?_) hCpos
    have hW : blockTraceJ P a 0 ≤ Nr * K' := by
      calc blockTraceJ P a 0 ≤ ∑ _α : BlockCoord d, K' :=
            Finset.sum_le_sum fun α _ => (a.blockJ_triadicCube_le 0 _ _).trans (hKα P hP α)
        _ = Nr * K' := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hNr]
    have hy0 : 0 ≤ Nr * K' := by positivity
    have hsq1 := Real.sqrt_le_sqrt hW
    have hsq2 : Real.sqrt (Nr * K') ≤ Nr * K' + 1 := by
      nlinarith [sq_nonneg (Real.sqrt (Nr * K') - 1), Real.sq_sqrt hy0]
    have hp := hpt P hP a 0 X Xs hX hXs
    have hp' : |a.blockJ (triadicCube d 0) X Xs - effectiveBlockJ P X Xs| ≤
        C' * Real.sqrt (blockTraceJ P a 0) :=
      hp.trans (mul_le_mul_of_nonneg_right hC'le (Real.sqrt_nonneg _))
    have hp'' : C' * Real.sqrt (blockTraceJ P a 0) ≤ C' * (Nr * K' + 1) :=
      mul_le_mul_of_nonneg_left (hsq1.trans hsq2) hC'0.le
    show |a.blockJ (triadicCube d 0) X Xs - effectiveBlockJ P X Xs| - C ≤ 0
    linarith
  · obtain ⟨n₀, m, hm, hu_le', hθ1'⟩ := exists_scales hα₀ hα₀2 hd hs0 hsd hn
    rw [← hα, ← hη] at hu_le' 
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (3 : ℝ) ^ (-((n₀ : ℝ) * α₀ / 2)) := ⟨_, rfl⟩
    rw [← hu] at hu_le' hθ1'
    have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos (by norm_num) _
    have hu2 : u ^ 2 = (3 : ℝ) ^ (-((n₀ : ℝ) * α₀)) := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have ht0 : 0 < q * u := mul_pos hq0 hu0
    have hE := sum_two_integral_basis_le hN hNr hq2 n₀ hu2
      (fun k Y hY => (hdec P hP k Y hY).2)
    have hmain := osBound_abs_blockJ_sub_effectiveBlockJ hd hP hC'0 hK'0 ht0 (hKα P hP) n₀ m hE
      (fun a X' Xs' hX' hXs' => (hpt P hP a (n₀ + m + 1) X' Xs' hX' hXs').trans
        (mul_le_mul_of_nonneg_right hC'le (Real.sqrt_nonneg _))) hX hXs
    rw [← hm, ← hNr] at hmain
    have hA : C' * (q * u) ≤ C * (3 : ℝ) ^ (-((n : ℝ) * α * η)) :=
      calc C' * (q * u) ≤ C' * (q * (3 * (3 : ℝ) ^ (-((n : ℝ) * α * η)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_le' hq0.le) hC'0.le
        _ = (3 * C' * q) * (3 : ℝ) ^ (-((n : ℝ) * α * η)) := by ring
        _ ≤ C * (3 : ℝ) ^ (-((n : ℝ) * α * η)) :=
            mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg (by norm_num) _)
    have hθ : C' / (2 * (q * u)) * (Nr * (K' / 3 ^ (m * d))) ≤
        C * (3 : ℝ) ^ (-((n : ℝ) * s)) :=
      calc C' / (2 * (q * u)) * (Nr * (K' / 3 ^ (m * d)))
          = (C' * Nr * K' / (2 * q)) * (u⁻¹ * ((3 : ℝ) ^ (m * d))⁻¹) := by ring
        _ ≤ (C' * Nr * K' / (2 * q)) * ((3 : ℝ) ^ d * (3 : ℝ) ^ (-((n : ℝ) * s))) :=
            mul_le_mul_of_nonneg_left hθ1' (by positivity)
        _ = (C' * Nr * K' * 3 ^ d / (2 * q)) * (3 : ℝ) ^ (-((n : ℝ) * s)) := by ring
        _ ≤ C * (3 : ℝ) ^ (-((n : ℝ) * s)) :=
            mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg (by norm_num) _)
    exact (hmain.of_le (measurable_abs_blockJ_sub_const n X Xs _
      (C * (3 : ℝ) ^ (-((n : ℝ) * α * η)))) (fun a => sub_le_sub_left hA _)).mono_scale hθ

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08T20:37Z): the passage to the limit matrix: `τ_n ≤ C3^{-nα}`, (2.44) makes `Ā_n` converge to `Ã`, (2.46) and (2.56) give (2.63) for `Ã`, Lemma 10.12 identifies `Ã` (AKM 4759-4790, transposed) replaced by the Loewner sandwich `Ā_n ≤ Ā ≤ E[A(□_n)]` from the monotone limits and a completed square (`integral_blockJ_effective_le`); the printed step is correct.

**Theorem 10.11**, from Lemma 10.16 and the iteration that follows it. -/
theorem theorem_10_11 (d : ℕ) (Λ : ℝ) : theorem_10_11_statement d Λ :=
  theorem_10_11_of_expected_decay d Λ (expected_blockJ_decay_of_lemma_10_16 d Λ (lemma_10_16_holds d))

end QSH
