import QuantitativeStochasticHomogenization.Ch10.Sec02.QuantitiesBridge

/-!
# Lemma 10.10: basic properties of `J`

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2, on a bounded open convex domain `D`, from the
block-matrix theory of the coarse-graining library (Armstrong and Kuusi,
`BlockCoarseMatrixTheory`, `DoubledResponseTheory`):

* the representation as a quadratic form (10.41), with the matrices `A(D)` (`coarseMatrix`) and
  `A*(D)⁻¹` (`coarseStarInv`), both positive definite, `A*(D)⁻¹` the inverse of `A*(D)`
  (`coarseStar`);
* existence and uniqueness (a.e.) of the maximizer `S(·, D, X, X*)`;
* the first variation (10.45) of the maximizer, its converse (an element of `S(D)` satisfying (10.45)
  is the maximizer), and the quadratic response (10.46).

The matrices are 2×2 block matrices of `d×d` matrices (`Homogenization.BlockMat d`), that is,
`2d×2d` matrices, and `X = (p, q)`, `X* = (q*, p*)` as in (10.21).
-/

open MeasureTheory
open scoped Matrix

namespace QSH

variable {d : ℕ} {Λ : ℝ}

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)

/-- The coarse-grained matrix `A(D)` of (10.40)–(10.41). -/
noncomputable def coarseMatrix : _root_.Homogenization.BlockMat d :=
  _root_.Homogenization.Book.Ch02.coarseBlockMatrix D (a.toCGCoeffOn D)

/-- The matrix `A*(D)⁻¹` of (10.41). -/
noncomputable def coarseStarInv : _root_.Homogenization.BlockMat d :=
  _root_.Homogenization.Book.Ch02.coarseStarredBlockMatrixInv D (a.toCGCoeffOn D)

/-- The matrix `A*(D)` of (10.40). -/
noncomputable def coarseStar : _root_.Homogenization.BlockMat d :=
  _root_.Homogenization.Book.Ch02.coarseStarredBlockMatrix D (a.toCGCoeffOn D)

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08T20:37Z): the proof of Lemma 2.2 carried over: (10.45) by `S + tT`, uniqueness from (10.46), linearity, `J = ⨍½S·AS` quadratic, (10.42)-(10.43) as (2.13)-(2.14), the bounds by the affine competitor and Young (AKM 3664-3767) replaced by citations of the coarse-graining library for (10.45), uniqueness and (10.41), perturbations in `X*` and `X` for the averages, and pointwise bounds; the printed step is correct.

**Lemma 10.10, (10.41)**: `J(D, X, X*) = ½ X·A(D)X + ½ X*·A*(D)⁻¹X* - X·X*`. -/
theorem lemma_10_10_quadratic (p q qs ps : Vec d) :
    a.doubleJ D p q qs ps =
      (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (p, q)
          (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) +
        (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot (qs, ps)
          (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) (qs, ps)) -
        (dot p qs + dot q ps) := by
  rw [a.doubleJ_eq D,
    (_root_.Homogenization.Book.Ch02.blockCoarseMatrixTheory D
      (a.toCGCoeffOn D)).doubled_response_splitting]
  rfl

/-- **Lemma 10.10**: `A(D)`, `A*(D)` and `A*(D)⁻¹` are positive definite, and `A*(D)⁻¹` is the
inverse of `A*(D)`. -/
theorem lemma_10_10_posDef :
    _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseMatrix D) ∧
      _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseStar D) ∧
      _root_.Homogenization.Book.Ch02.BlockPosDef (a.coarseStarInv D) ∧
      _root_.Homogenization.Book.Ch02.blockMatMul (a.coarseStar D) (a.coarseStarInv D) =
        _root_.Homogenization.Book.Ch02.blockIdentity d ∧
      _root_.Homogenization.Book.Ch02.blockMatMul (a.coarseStarInv D) (a.coarseStar D) =
        _root_.Homogenization.Book.Ch02.blockIdentity d :=
  let h := _root_.Homogenization.Book.Ch02.blockCoarseMatrixTheory D (a.toCGCoeffOn D)
  ⟨h.block_matrix_posDef, h.starred_matrix_posDef, h.starred_inverse_posDef,
    h.starred_left_inverse, h.starred_right_inverse⟩

/-- **Lemma 10.10**: the maximizer `S(·, D, X, X*)` of (10.20) exists. -/
theorem exists_isResponseMaximizer (p q qs ps : Vec d) :
    ∃ S₁ S₂ : Vec d → Vec d, a.IsResponseMaximizer D p q qs ps S₁ S₂ := by
  obtain ⟨X, hX⟩ :=
    (_root_.Homogenization.Book.Ch02.doubledResponseTheory D (a.toCGCoeffOn D)).maximizer_exists
      (p, q) (qs, ps)
  exact ⟨X.potential, X.flux, (a.isResponseMaximizer_iff D _ _ _ _ _ _).2 hX⟩

/-- **Lemma 10.10**: the maximizer of (10.20) is unique up to null sets. -/
theorem isResponseMaximizer_unique {p q qs ps : Vec d} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) (hT : a.IsResponseMaximizer D p q qs ps T₁ T₂) :
    S₁ =ᵐ[volume.restrict D] T₁ ∧ S₂ =ᵐ[volume.restrict D] T₂ :=
  (_root_.Homogenization.Book.Ch02.doubledResponseTheory D (a.toCGCoeffOn D)).maximizer_unique_ae
    (p, q) (qs, ps) ⟨S₁, S₂⟩ ⟨T₁, T₂⟩ ((a.isResponseMaximizer_iff D _ _ _ _ _ _).1 hS)
    ((a.isResponseMaximizer_iff D _ _ _ _ _ _).1 hT)

/-- **Lemma 10.10, first variation (10.45)**: for the maximizer `S = S(·, D, X, X*)` and every
`T ∈ S(D)`, `⨍_D T·AS = ⨍_D (-X·AT + X*·T)`. -/
theorem lemma_10_10_firstVariation {p q qs ps : Vec d} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) (hT : a.IsResponseField D T₁ T₂) :
    ⨍ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) =
      ⨍ x in (D : Set (Vec d)), (-representativePairing (a x) p q (T₁ x) (T₂ x) +
        (dot qs (T₁ x) + dot ps (T₂ x))) := by
  have h := (_root_.Homogenization.Book.Ch02.doubledResponseTheory D
    (a.toCGCoeffOn D)).first_variation (p, q) (qs, ps) ⟨S₁, S₂⟩ ⟨T₁, T₂⟩
    ((a.isResponseMaximizer_iff D _ _ _ _ _ _).1 hS) ((a.isResponseField_iff D _ _).1 hT)
  rw [cgAverage_eq_setAverage, cgAverage_eq_setAverage] at h
  simp only [_root_.Homogenization.Book.Ch02.DoubledField.eval, blockVecDot_blockMatrixField a] at h
  rw [← h]
  congr 1
  funext x
  simp only [_root_.Homogenization.blockVecDot]
  unfold _root_.Homogenization.vecDot dot
  ring

end GeneralCoefficientField

/-! ## The bilinear form `X'·A X` pointwise -/

private theorem dot_eq_dp (x y : Vec d) : dot x y = x ⬝ᵥ y := rfl

theorem inv_symmetricPart_transpose (m : Mat d) :
    ((symmetricPart m)⁻¹).transpose = (symmetricPart m)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, symmetricPart_transpose]

/-- The bilinear form `X'·A X` of (10.7) is symmetric. -/
theorem representativePairing_comm (m : Mat d) (p' q' p q : Vec d) :
    representativePairing m p' q' p q = representativePairing m p q p' q' := by
  have hS : ∀ v w : Vec d, v ⬝ᵥ ((symmetricPart m) *ᵥ w) = w ⬝ᵥ ((symmetricPart m) *ᵥ v) :=
    dot_mulVec_comm_of_symm (symmetricPart_transpose m)
  have hSi : ∀ v w : Vec d, v ⬝ᵥ ((symmetricPart m)⁻¹ *ᵥ w) =
      w ⬝ᵥ ((symmetricPart m)⁻¹ *ᵥ v) :=
    dot_mulVec_comm_of_symm (inv_symmetricPart_transpose m)
  unfold representativePairing
  simp only [dot_eq_dp, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
  have h1 := hS p' p
  have h2 := hSi q' q
  have h3 := hSi q' ((antisymmetricPart m) *ᵥ p)
  have h4 := hSi ((antisymmetricPart m) *ᵥ p') q
  have h5 := hSi ((antisymmetricPart m) *ᵥ p') ((antisymmetricPart m) *ᵥ p)
  linarith

/-- The quadratic form `X·A X` along a line `X + t Y`. -/
theorem representativePairing_add_smul (m : Mat d) (t : ℝ) (p₁ q₁ p₂ q₂ : Vec d) :
    representativePairing m (p₁ + t • p₂) (q₁ + t • q₂) (p₁ + t • p₂) (q₁ + t • q₂) =
      representativePairing m p₁ q₁ p₁ q₁ + 2 * t * representativePairing m p₁ q₁ p₂ q₂ +
        t ^ 2 * representativePairing m p₂ q₂ p₂ q₂ := by
  have hS : ∀ v w : Vec d, v ⬝ᵥ ((symmetricPart m) *ᵥ w) = w ⬝ᵥ ((symmetricPart m) *ᵥ v) :=
    dot_mulVec_comm_of_symm (symmetricPart_transpose m)
  have hSi : ∀ v w : Vec d, v ⬝ᵥ ((symmetricPart m)⁻¹ *ᵥ w) =
      w ⬝ᵥ ((symmetricPart m)⁻¹ *ᵥ v) :=
    dot_mulVec_comm_of_symm (inv_symmetricPart_transpose m)
  have hu : ∀ (p q p' q' : Vec d),
      (q + t • q') - (antisymmetricPart m) *ᵥ (p + t • p') =
        (q - (antisymmetricPart m) *ᵥ p) + t • (q' - (antisymmetricPart m) *ᵥ p') := by
    intro p q p' q'
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, smul_sub]
    abel
  unfold representativePairing
  rw [hu]
  simp only [dot_eq_dp, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hS p₂ p₁, hSi (q₂ - (antisymmetricPart m) *ᵥ p₂) (q₁ - (antisymmetricPart m) *ᵥ p₁)]
  ring

/-- `X'·A X'` for the difference of two elements. -/
theorem representativePairing_sub_self (m : Mat d) (p₁ q₁ p₂ q₂ : Vec d) :
    representativePairing m (p₁ - p₂) (q₁ - q₂) (p₁ - p₂) (q₁ - q₂) =
      representativePairing m p₁ q₁ p₁ q₁ - 2 * representativePairing m p₁ q₁ p₂ q₂ +
        representativePairing m p₂ q₂ p₂ q₂ := by
  have h := representativePairing_add_smul m (-1) p₁ q₁ p₂ q₂
  simp only [neg_smul, one_smul, ← sub_eq_add_neg] at h
  rw [h]
  ring

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-- `X·A(x) X ≥ 0`. -/
theorem representativePairing_self_nonneg (x : Vec d) (p q : Vec d) :
    0 ≤ representativePairing (a x) p q p q := by
  unfold representativePairing
  have h1 := (euclideanSq_nonneg p).trans (a.euclideanSq_le_dot_symmetricPart x p)
  have h2 := (a.dot_inv_symmetricPart_bounds x
    (q - (antisymmetricPart (a x)).mulVec p)).1
  have h3 : 0 ≤ (max Λ 1)⁻¹ * euclideanSq (q - (antisymmetricPart (a x)).mulVec p) :=
    mul_nonneg (inv_nonneg.mpr (le_trans zero_le_one (le_max_right _ _))) (euclideanSq_nonneg _)
  exact add_nonneg h1 (h3.trans h2)

private theorem two_dot_le (u v : Vec d) : 2 * dot u v ≤ euclideanSq u + euclideanSq v := by
  simp only [euclideanSq, dot]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i - v i)]

private theorem euclideanSq_sub_le' (u v : Vec d) :
    euclideanSq (u - v) ≤ 2 * euclideanSq u + 2 * euclideanSq v := by
  simp only [euclideanSq, dot]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (u i + v i)]

/-- `X·A(x) X ≤ (1 + 2Λ²)|p|² + 3|q|²`. -/
theorem representativePairing_self_le (x : Vec d) (p q : Vec d) :
    representativePairing (a x) p q p q ≤
      (1 + 2 * Λ ^ 2) * euclideanSq p + 3 * euclideanSq q := by
  have hpos : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ ((a x).mulVec ξ) := fun ξ hξ =>
    (euclideanSq_pos_of_ne_zero hξ).trans_le (a.elliptic x ξ).1
  have h1 := linearRepresentative_sub_dot hpos p q
  rw [linearRepresentative_eq_half_representativePairing] at h1
  have h2 := (a.dot_inv_symmetricPart_bounds x ((a x).mulVec p - q)).2
  have h3 := a.euclideanSq_mulVec_le x p
  have h4 := euclideanSq_sub_le' ((a x).mulVec p) q
  have h5 := two_dot_le p q
  linarith

end GeneralCoefficientField

/-! ## Integrability of `S'·A S` for `L²` fields -/

private theorem aestronglyMeasurable_mulVec_apply {μ : Measure (Vec d)} {M : Vec d → Mat d}
    {v : Vec d → Vec d} (hM : ∀ i j, AEStronglyMeasurable (fun x => M x i j) μ)
    (hv : ∀ i, AEStronglyMeasurable (fun x => v x i) μ) (i : Fin d) :
    AEStronglyMeasurable (fun x => (M x).mulVec (v x) i) μ := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hM i j).mul (hv j)

private theorem aestronglyMeasurable_dot {μ : Measure (Vec d)} {v w : Vec d → Vec d}
    (hv : ∀ i, AEStronglyMeasurable (fun x => v x i) μ)
    (hw : ∀ i, AEStronglyMeasurable (fun x => w x i) μ) :
    AEStronglyMeasurable (fun x => dot (v x) (w x)) μ := by
  unfold dot
  exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hv j).mul (hw j)

private theorem integrable_euclideanSq {U : Set (Vec d)} {f : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U)) :
    Integrable (fun x => euclideanSq (f x)) (volume.restrict U) := by
  simp only [euclideanSq, dot]
  exact integrable_finsetSum _ fun i _ =>
    (_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hf i).integrable_mul
      (_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hf i)

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

theorem aestronglyMeasurable_representativePairing {μ : Measure (Vec d)} (hμ : μ ≪ volume)
    {T₁ T₂ S₁ S₂ : Vec d → Vec d}
    (hT₁ : ∀ i, AEStronglyMeasurable (fun x => T₁ x i) μ)
    (hT₂ : ∀ i, AEStronglyMeasurable (fun x => T₂ x i) μ)
    (hS₁ : ∀ i, AEStronglyMeasurable (fun x => S₁ x i) μ)
    (hS₂ : ∀ i, AEStronglyMeasurable (fun x => S₂ x i) μ) :
    AEStronglyMeasurable
      (fun x => representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x)) μ := by
  have hs := a.aestronglyMeasurable_symmetricPart_apply hμ
  have hm := a.aestronglyMeasurable_antisymmetricPart_apply hμ
  have hsi := a.aestronglyMeasurable_inv_symmetricPart_apply hμ
  unfold representativePairing
  refine (aestronglyMeasurable_dot hT₁ (aestronglyMeasurable_mulVec_apply
    (M := fun x => symmetricPart (a x)) hs hS₁)).add ?_
  exact aestronglyMeasurable_dot
    (v := fun x => T₂ x - (antisymmetricPart (a x)).mulVec (T₁ x))
    (fun i => (hT₂ i).sub (aestronglyMeasurable_mulVec_apply
      (M := fun x => antisymmetricPart (a x)) hm hT₁ i))
    (aestronglyMeasurable_mulVec_apply (M := fun x => (symmetricPart (a x))⁻¹)
      (v := fun x => S₂ x - (antisymmetricPart (a x)).mulVec (S₁ x)) hsi
      (fun i => (hS₂ i).sub (aestronglyMeasurable_mulVec_apply
        (M := fun x => antisymmetricPart (a x)) hm hS₁ i)))

/-- For `L²(U)` fields `T = (T₁, T₂)` and `S = (S₁, S₂)`, the function `T·A S` is integrable
on `U`. -/
theorem integrable_representativePairing {U : Set (Vec d)} {T₁ T₂ S₁ S₂ : Vec d → Vec d}
    (hT₁ : MemLp T₁ 2 (volume.restrict U)) (hT₂ : MemLp T₂ 2 (volume.restrict U))
    (hS₁ : MemLp S₁ 2 (volume.restrict U)) (hS₂ : MemLp S₂ 2 (volume.restrict U)) :
    Integrable (fun x => representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x))
      (volume.restrict U) := by
  have hμ : volume.restrict U ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hcoord : ∀ {f : Vec d → Vec d}, MemLp f 2 (volume.restrict U) →
      ∀ i, AEStronglyMeasurable (fun x => f x i) (volume.restrict U) := fun hf i =>
    (_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hf i).aestronglyMeasurable
  have hg : Integrable (fun x => (4 + 2 * Λ ^ 2) *
      (euclideanSq (T₁ x) + euclideanSq (T₂ x) + euclideanSq (S₁ x) + euclideanSq (S₂ x)))
      (volume.restrict U) :=
    (((integrable_euclideanSq hT₁).add (integrable_euclideanSq hT₂)).add
      (integrable_euclideanSq hS₁) |>.add (integrable_euclideanSq hS₂)).const_mul _
  refine hg.mono' (a.aestronglyMeasurable_representativePairing hμ (hcoord hT₁) (hcoord hT₂)
    (hcoord hS₁) (hcoord hS₂)) (Filter.Eventually.of_forall fun x => ?_)
  have hsub := a.representativePairing_self_nonneg x (T₁ x - S₁ x) (T₂ x - S₂ x)
  rw [representativePairing_sub_self] at hsub
  have hadd := a.representativePairing_self_nonneg x (T₁ x + (1 : ℝ) • S₁ x)
    (T₂ x + (1 : ℝ) • S₂ x)
  rw [representativePairing_add_smul] at hadd
  have hTT := a.representativePairing_self_le x (T₁ x) (T₂ x)
  have hSS := a.representativePairing_self_le x (S₁ x) (S₂ x)
  have e1 := euclideanSq_nonneg (T₁ x)
  have e2 := euclideanSq_nonneg (T₂ x)
  have e3 := euclideanSq_nonneg (S₁ x)
  have e4 := euclideanSq_nonneg (S₂ x)
  have hΛ : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [mul_nonneg hΛ e1, mul_nonneg hΛ e3]

end GeneralCoefficientField

/-! ## Linearity of averages -/

private theorem average_lin2 {μ : Measure (Vec d)} {f g : Vec d → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (α β : ℝ) :
    ⨍ x, (α * f x + β * g x) ∂μ = α * ⨍ x, f x ∂μ + β * ⨍ x, g x ∂μ := by
  simp only [average_eq, smul_eq_mul]
  rw [integral_add (hf.const_mul α) (hg.const_mul β), integral_const_mul, integral_const_mul]
  ring

private theorem average_lin3 {μ : Measure (Vec d)} {f g h : Vec d → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hh : Integrable h μ) (α β γ : ℝ) :
    ⨍ x, (α * f x + β * g x + γ * h x) ∂μ =
      α * ⨍ x, f x ∂μ + β * ⨍ x, g x ∂μ + γ * ⨍ x, h x ∂μ := by
  simp only [average_eq, smul_eq_mul]
  have h12 : Integrable (fun x => α * f x + β * g x) μ :=
    (hf.const_mul α).add (hg.const_mul β)
  rw [integral_add h12 (hh.const_mul γ), integral_add (hf.const_mul α) (hg.const_mul β),
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)

private theorem memLp_fst {T₁ T₂ : Vec d → Vec d} (hT : a.IsResponseField D T₁ T₂) :
    MemLp T₁ 2 (volume.restrict (D : Set (Vec d))) :=
  hT.1.1

private theorem memLp_snd {T₁ T₂ : Vec d → Vec d} (hT : a.IsResponseField D T₁ T₂) :
    MemLp T₂ 2 (volume.restrict (D : Set (Vec d))) :=
  hT.2.1.1

private theorem integrable_pairing {T₁ T₂ S₁ S₂ : Vec d → Vec d}
    (hT : a.IsResponseField D T₁ T₂) (hS : a.IsResponseField D S₁ S₂) :
    Integrable (fun x => representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x))
      (volume.restrict (D : Set (Vec d))) :=
  a.integrable_representativePairing (a.memLp_fst D hT) (a.memLp_snd D hT) (a.memLp_fst D hS)
    (a.memLp_snd D hS)

private theorem integrable_pairing_const (p q : Vec d) {T₁ T₂ : Vec d → Vec d}
    (hT : a.IsResponseField D T₁ T₂) :
    Integrable (fun x => representativePairing (a x) p q (T₁ x) (T₂ x))
      (volume.restrict (D : Set (Vec d))) :=
  a.integrable_representativePairing (memLp_const p) (memLp_const q) (a.memLp_fst D hT)
    (a.memLp_snd D hT)

private theorem integrable_dot_const (qs : Vec d) {T : Vec d → Vec d}
    (hT : MemLp T 2 (volume.restrict (D : Set (Vec d)))) :
    Integrable (fun x => dot qs (T x)) (volume.restrict (D : Set (Vec d))) := by
  unfold dot
  exact integrable_finsetSum _ fun i _ =>
    ((_root_.Homogenization.memScalarL2_coord_of_memVectorL2 hT i).integrable
      (by norm_num)).const_mul (qs i)

private theorem integrable_linear (qs ps : Vec d) {T₁ T₂ : Vec d → Vec d}
    (hT : a.IsResponseField D T₁ T₂) :
    Integrable (fun x => dot qs (T₁ x) + dot ps (T₂ x)) (volume.restrict (D : Set (Vec d))) :=
  (integrable_dot_const D qs (a.memLp_fst D hT)).add
    (integrable_dot_const D ps (a.memLp_snd D hT))

/-- The difference of the response values of `S` and `T`, once the first variation (10.45)
holds at `T` and at `S`, is `⨍_D ½ (T - S)·A(T - S)`. -/
private theorem responseValue_sub_eq {p q qs ps : Vec d} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseField D S₁ S₂) (hT : a.IsResponseField D T₁ T₂)
    (hvarT : ⨍ x in (D : Set (Vec d)),
        representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) =
      ⨍ x in (D : Set (Vec d)), (-representativePairing (a x) p q (T₁ x) (T₂ x) +
        (dot qs (T₁ x) + dot ps (T₂ x))))
    (hvarS : ⨍ x in (D : Set (Vec d)),
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) =
      ⨍ x in (D : Set (Vec d)), (-representativePairing (a x) p q (S₁ x) (S₂ x) +
        (dot qs (S₁ x) + dot ps (S₂ x)))) :
    a.responseValue D p q qs ps S₁ S₂ - a.responseValue D p q qs ps T₁ T₂ =
      ⨍ x in (D : Set (Vec d)), (1 / 2 : ℝ) *
        representativePairing (a x) (T₁ x - S₁ x) (T₂ x - S₂ x) (T₁ x - S₁ x) (T₂ x - S₂ x) := by
  have iTT := a.integrable_pairing D hT hT
  have iTS := a.integrable_pairing D hT hS
  have iSS := a.integrable_pairing D hS hS
  have gT := a.integrable_pairing_const D p q hT
  have gS := a.integrable_pairing_const D p q hS
  have lT := a.integrable_linear D qs ps hT
  have lS := a.integrable_linear D qs ps hS
  have rv : ∀ {U₁ U₂ : Vec d → Vec d},
      Integrable (fun x => representativePairing (a x) (U₁ x) (U₂ x) (U₁ x) (U₂ x))
        (volume.restrict (D : Set (Vec d))) →
      Integrable (fun x => representativePairing (a x) p q (U₁ x) (U₂ x))
        (volume.restrict (D : Set (Vec d))) →
      Integrable (fun x => dot qs (U₁ x) + dot ps (U₂ x)) (volume.restrict (D : Set (Vec d))) →
      a.responseValue D p q qs ps U₁ U₂ =
        -(1 / 2 : ℝ) * (⨍ x in (D : Set (Vec d)),
            representativePairing (a x) (U₁ x) (U₂ x) (U₁ x) (U₂ x)) +
          -1 * (⨍ x in (D : Set (Vec d)), representativePairing (a x) p q (U₁ x) (U₂ x)) +
          1 * (⨍ x in (D : Set (Vec d)), (dot qs (U₁ x) + dot ps (U₂ x))) := by
    intro U₁ U₂ h1 h2 h3
    rw [← average_lin3 h1 h2 h3]
    unfold responseValue
    congr 1
    funext x
    ring
  have hvT : (⨍ x in (D : Set (Vec d)), (-representativePairing (a x) p q (T₁ x) (T₂ x) +
      (dot qs (T₁ x) + dot ps (T₂ x)))) =
      -1 * (⨍ x in (D : Set (Vec d)), representativePairing (a x) p q (T₁ x) (T₂ x)) +
        1 * (⨍ x in (D : Set (Vec d)), (dot qs (T₁ x) + dot ps (T₂ x))) := by
    rw [← average_lin2 gT lT]
    congr 1
    funext x
    ring
  have hvS : (⨍ x in (D : Set (Vec d)), (-representativePairing (a x) p q (S₁ x) (S₂ x) +
      (dot qs (S₁ x) + dot ps (S₂ x)))) =
      -1 * (⨍ x in (D : Set (Vec d)), representativePairing (a x) p q (S₁ x) (S₂ x)) +
        1 * (⨍ x in (D : Set (Vec d)), (dot qs (S₁ x) + dot ps (S₂ x))) := by
    rw [← average_lin2 gS lS]
    congr 1
    funext x
    ring
  have hq : (⨍ x in (D : Set (Vec d)), (1 / 2 : ℝ) *
        representativePairing (a x) (T₁ x - S₁ x) (T₂ x - S₂ x) (T₁ x - S₁ x) (T₂ x - S₂ x)) =
      (1 / 2 : ℝ) * (⨍ x in (D : Set (Vec d)),
          representativePairing (a x) (T₁ x) (T₂ x) (T₁ x) (T₂ x)) +
        (-1) * (⨍ x in (D : Set (Vec d)),
          representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x)) +
        (1 / 2 : ℝ) * (⨍ x in (D : Set (Vec d)),
          representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) := by
    rw [← average_lin3 iTT iTS iSS]
    congr 1
    funext x
    rw [representativePairing_sub_self]
    ring
  rw [hq, rv iSS gS lS, rv iTT gT lT]
  have e1 := hvarT.trans hvT
  have e2 := hvarS.trans hvS
  linarith

/-- `J(D, X, X*)` is attained at the maximizer. -/
theorem doubleJ_eq_responseValue {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) :
    a.doubleJ D p q qs ps = a.responseValue D p q qs ps S₁ S₂ := by
  unfold doubleJ
  refine IsGreatest.csSup_eq ⟨⟨S₁, S₂, hS.1, rfl⟩, ?_⟩
  rintro _ ⟨T₁, T₂, hT, rfl⟩
  exact hS.2 T₁ T₂ hT

/-- **Lemma 10.10, quadratic response (10.46)**: for `T ∈ S(D)`,
`⨍_D ½ (T - S)·A(T - S) = J(D, X, X*) - ⨍_D (-½ T·AT - X·AT + X*·T)`. -/
theorem lemma_10_10_quadraticResponse {p q qs ps : Vec d} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D p q qs ps S₁ S₂) (hT : a.IsResponseField D T₁ T₂) :
    ⨍ x in (D : Set (Vec d)), (1 / 2 : ℝ) *
        representativePairing (a x) (T₁ x - S₁ x) (T₂ x - S₂ x) (T₁ x - S₁ x) (T₂ x - S₂ x) =
      a.doubleJ D p q qs ps - a.responseValue D p q qs ps T₁ T₂ := by
  rw [a.doubleJ_eq_responseValue D hS,
    a.responseValue_sub_eq D hS.1 hT (a.lemma_10_10_firstVariation D hS hT)
      (a.lemma_10_10_firstVariation D hS hS.1)]

/-- **Lemma 10.10, (10.45)**: an element of `S(D)` satisfying the first variation is the
maximizer. -/
theorem isResponseMaximizer_of_firstVariation {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseField D S₁ S₂)
    (hvar : ∀ T₁ T₂ : Vec d → Vec d, a.IsResponseField D T₁ T₂ →
      ⨍ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) =
        ⨍ x in (D : Set (Vec d)), (-representativePairing (a x) p q (T₁ x) (T₂ x) +
          (dot qs (T₁ x) + dot ps (T₂ x)))) :
    a.IsResponseMaximizer D p q qs ps S₁ S₂ := by
  refine ⟨hS, fun T₁ T₂ hT => ?_⟩
  have h := a.responseValue_sub_eq D hS hT (hvar T₁ T₂ hT) (hvar S₁ S₂ hS)
  have hnn : 0 ≤ ⨍ x in (D : Set (Vec d)), (1 / 2 : ℝ) *
      representativePairing (a x) (T₁ x - S₁ x) (T₂ x - S₂ x) (T₁ x - S₁ x) (T₂ x - S₂ x) := by
    rw [setAverage_eq, smul_eq_mul]
    refine mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun x => ?_)
    exact mul_nonneg (by norm_num) (a.representativePairing_self_nonneg x _ _)
  linarith

/-- **Lemma 10.10, (10.45)** as a characterization: the maximizer `S(·, D, X, X*)` is the unique
element of `S(D)` with `⨍_D T·AS = ⨍_D (-X·AT + X*·T)` for all `T ∈ S(D)`. -/
theorem isResponseMaximizer_iff_firstVariation {p q qs ps : Vec d} {S₁ S₂ : Vec d → Vec d} :
    a.IsResponseMaximizer D p q qs ps S₁ S₂ ↔
      a.IsResponseField D S₁ S₂ ∧
        ∀ T₁ T₂ : Vec d → Vec d, a.IsResponseField D T₁ T₂ →
          ⨍ x in (D : Set (Vec d)), representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) =
            ⨍ x in (D : Set (Vec d)), (-representativePairing (a x) p q (T₁ x) (T₂ x) +
              (dot qs (T₁ x) + dot ps (T₂ x))) :=
  ⟨fun hS => ⟨hS.1, fun _ _ hT => a.lemma_10_10_firstVariation D hS hT⟩,
    fun h => a.isResponseMaximizer_of_firstVariation D h.1 h.2⟩

end GeneralCoefficientField

/-! ## The bounds (10.40) -/

private theorem euclideanSq_add_le' (u v : Vec d) :
    euclideanSq (u + v) ≤ 2 * euclideanSq u + 2 * euclideanSq v := by
  simp only [euclideanSq, dot]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (u i - v i)]

private theorem dot_le_half_add {K : ℝ} (hK : 0 < K) (u v : Vec d) :
    dot u v ≤ (1 / (2 * K)) * euclideanSq v + (K / 2) * euclideanSq u := by
  simp only [euclideanSq, dot]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : 1 / (2 * K) * (v i * v i) + K / 2 * (u i * u i) - u i * v i =
      (v i - K * u i) ^ 2 / (2 * K) := by
    field_simp
    ring
  have h := div_nonneg (sq_nonneg (v i - K * u i)) (by positivity : (0 : ℝ) ≤ 2 * K)
  linarith

private theorem representativePairing_zero_left (m : Mat d) (p q : Vec d) :
    representativePairing m 0 0 p q = 0 := by
  unfold representativePairing
  simp [dot]

private theorem blockVecDot_zero_pair (Y : _root_.Homogenization.BlockVec d) :
    _root_.Homogenization.blockVecDot ((0 : Vec d), (0 : Vec d)) Y = 0 := by
  simp [_root_.Homogenization.blockVecDot, _root_.Homogenization.vecDot]

private theorem blockVecDot_blockMatVecMul_comm_of_symm {A : _root_.Homogenization.BlockMat d}
    (hA : _root_.Homogenization.IsSymmetricBlockMat A) (X Y : _root_.Homogenization.BlockVec d) :
    _root_.Homogenization.blockVecDot X (_root_.Homogenization.blockMatVecMul A Y) =
      _root_.Homogenization.blockVecDot Y (_root_.Homogenization.blockMatVecMul A X) := by
  have e : ∀ α β, _root_.Homogenization.toFullBlockMat A α β =
      _root_.Homogenization.blockMatEntry A α β := fun α β => by
    cases α <;> cases β <;> rfl
  have hsym : (_root_.Homogenization.toFullBlockMat A).transpose =
      _root_.Homogenization.toFullBlockMat A := by
    ext α β
    simp only [Matrix.transpose_apply, e]
    exact (hA α β).symm
  rw [← _root_.Homogenization.dotProduct_toFullBlockVec,
    ← _root_.Homogenization.dotProduct_toFullBlockVec,
    _root_.Homogenization.toFullBlockVec_blockMatVecMul,
    _root_.Homogenization.toFullBlockVec_blockMatVecMul, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hsym, dotProduct_comm]

private theorem setAverage_le_const (D : _root_.Homogenization.Book.Ch02.Domain d)
    {f : Vec d → ℝ} {c : ℝ} (hf : Integrable f (volume.restrict (D : Set (Vec d))))
    (h : ∀ x, f x ≤ c) : ⨍ x in (D : Set (Vec d)), f x ≤ c := by
  have hfin : volume (D : Set (Vec d)) ≠ ⊤ := D.isDomain.volume_lt_top.ne
  have hpos : volume (D : Set (Vec d)) ≠ 0 :=
    (D.isDomain.isOpen.measure_pos volume D.nonempty).ne'
  have hμ : 0 < volume.real (D : Set (Vec d)) := ENNReal.toReal_pos hpos hfin
  have : IsFiniteMeasure (volume.restrict (D : Set (Vec d))) :=
    D.isDomain.2.1.isFiniteMeasure_restrict_volume
  have hint : ∫ x in (D : Set (Vec d)), f x ≤ ∫ x in (D : Set (Vec d)), c :=
    integral_mono hf (integrable_const c) fun x => h x
  rw [setIntegral_const, smul_eq_mul] at hint
  rw [setAverage_eq, smul_eq_mul]
  calc (volume.real (D : Set (Vec d)))⁻¹ * ∫ x in (D : Set (Vec d)), f x
      ≤ (volume.real (D : Set (Vec d)))⁻¹ * (volume.real (D : Set (Vec d)) * c) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hμ.le)
    _ = c := by field_simp

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ) (D : _root_.Homogenization.Book.Ch02.Domain d)

/-- `|a(x)ᵀ p|² ≤ Λ²|p|²`. -/
theorem euclideanSq_transpose_mulVec_le (x p : Vec d) :
    euclideanSq ((a x).transpose.mulVec p) ≤ Λ ^ 2 * euclideanSq p := by
  have h1 : euclideanSq ((a x).transpose.mulVec p) =
      dot ((a x).mulVec ((a x).transpose.mulVec p)) p :=
    dotProduct_mulVec_transpose (a x) _ p
  have h2 := dot_le_euclideanNorm_mul ((a x).mulVec ((a x).transpose.mulVec p)) p
  have h3 := (a.elliptic x ((a x).transpose.mulVec p)).2
  have hnw : 0 ≤ euclideanNorm ((a x).transpose.mulVec p) := Real.sqrt_nonneg _
  have hnp : 0 ≤ euclideanNorm p := Real.sqrt_nonneg _
  have hw := euclideanNorm_mul_self ((a x).transpose.mulVec p)
  have hp := euclideanNorm_mul_self p
  have h4 : euclideanNorm ((a x).transpose.mulVec p) * euclideanNorm ((a x).transpose.mulVec p) ≤
      euclideanNorm p * (Λ * euclideanNorm ((a x).transpose.mulVec p)) := by
    rw [hw, h1]
    exact h2.trans (by
      rw [mul_comm (euclideanNorm ((a x).mulVec _))]
      exact mul_le_mul_of_nonneg_left h3 hnp)
  rw [← hw, ← hp]
  rcases hnw.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact mul_nonneg (sq_nonneg Λ) (mul_self_nonneg _)
  · have h5 : euclideanNorm ((a x).transpose.mulVec p) ≤ Λ * euclideanNorm p := by
      refine le_of_mul_le_mul_left ?_ hpos
      nlinarith
    calc euclideanNorm ((a x).transpose.mulVec p) * euclideanNorm ((a x).transpose.mulVec p)
        ≤ (Λ * euclideanNorm p) * (Λ * euclideanNorm p) := mul_self_le_mul_self hnw h5
      _ = Λ ^ 2 * (euclideanNorm p * euclideanNorm p) := by ring

/-- `|m(x) p|² ≤ Λ²|p|²` for the antisymmetric part `m(x)` of `a(x)`. -/
theorem euclideanSq_antisymmetricPart_mulVec_le (x p : Vec d) :
    euclideanSq ((antisymmetricPart (a x)).mulVec p) ≤ Λ ^ 2 * euclideanSq p := by
  have e : (antisymmetricPart (a x)).mulVec p =
      (1 / 2 : ℝ) • ((a x).mulVec p - (a x).transpose.mulVec p) := by
    unfold antisymmetricPart
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec]
  rw [e, euclideanSq_smul]
  have h1 := euclideanSq_sub_le' ((a x).mulVec p) ((a x).transpose.mulVec p)
  have h2 := a.euclideanSq_mulVec_le x p
  have h3 := a.euclideanSq_transpose_mulVec_le x p
  have h4 : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
  rw [h4]
  linarith

/-- The coercivity of `X·A(x) X`: `|p|² + |q|² ≤ (1 + 2Λ² + 2 max(Λ, 1)) X·A(x) X`. -/
theorem euclideanSq_add_le_mul_representativePairing (x p q : Vec d) :
    euclideanSq p + euclideanSq q ≤
      (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * representativePairing (a x) p q p q := by
  unfold representativePairing
  set u := q - (antisymmetricPart (a x)).mulVec p with hu
  have hM : 0 < max Λ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h1 := a.euclideanSq_le_dot_symmetricPart x p
  have h2 := (a.dot_inv_symmetricPart_bounds x u).1
  have h2' : euclideanSq u ≤ max Λ 1 * dot u ((symmetricPart (a x))⁻¹.mulVec u) := by
    rwa [inv_mul_le_iff₀ hM] at h2
  have hq : q = u + (antisymmetricPart (a x)).mulVec p := by rw [hu]; abel
  have h3 : euclideanSq q ≤ 2 * euclideanSq u + 2 * (Λ ^ 2 * euclideanSq p) := by
    have h5 := euclideanSq_add_le' u ((antisymmetricPart (a x)).mulVec p)
    rw [← hq] at h5
    have h6 := a.euclideanSq_antisymmetricPart_mulVec_le x p
    linarith
  have hW : 0 ≤ dot u ((symmetricPart (a x))⁻¹.mulVec u) :=
    le_trans (mul_nonneg (inv_nonneg.mpr hM.le) (euclideanSq_nonneg u)) h2
  have hP : 0 ≤ dot p ((symmetricPart (a x)).mulVec p) := (euclideanSq_nonneg p).trans h1
  have hK1 : 0 ≤ 1 + 2 * Λ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hK1, mul_nonneg hM.le hP, mul_nonneg hK1 hW]

/-- `J(D, X, X*) ≥ 0`. -/
theorem doubleJ_nonneg (p q qs ps : Vec d) : 0 ≤ a.doubleJ D p q qs ps := by
  rw [a.doubleJ_eq D]
  exact _root_.Homogenization.Book.Ch02.doubledResponseJ_nonneg D _ _ _

/-- **Lemma 10.10, (10.40)**: `A*(D) ≤ A(D)`. -/
theorem lemma_10_10_star_le (p q : Vec d) :
    _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)) ≤
      _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) := by
  obtain ⟨-, -, -, -, hMN⟩ := a.lemma_10_10_posDef D
  have hMY : _root_.Homogenization.blockMatVecMul (a.coarseStarInv D)
      (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)) = (p, q) := by
    rw [← _root_.Homogenization.blockMatVecMul_blockMatMul, hMN,
      _root_.Homogenization.blockMatVecMul_blockIdentity]
  have hJ := a.doubleJ_nonneg D p q
    (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)).1
    (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)).2
  rw [a.lemma_10_10_quadratic D, Prod.mk.eta, hMY] at hJ
  have hc := _root_.Homogenization.blockVecDot_comm
    (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)) (p, q)
  have hd : dot p (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)).1 +
      dot q (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)).2 =
      _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)) := rfl
  linarith

private theorem integrable_response_integrand (p q qs ps : Vec d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseField D S₁ S₂) :
    Integrable (fun x => -(1 / 2 : ℝ) * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) -
      representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x)))
      (volume.restrict (D : Set (Vec d))) :=
  (((a.integrable_pairing D hS hS).const_mul _).sub (a.integrable_pairing_const D p q hS)).add
    (a.integrable_linear D qs ps hS)

/-- **Lemma 10.10, (10.40)**: `X·A(D)X ≤ (1 + 2Λ²)|p|² + 3|q|²`. -/
theorem lemma_10_10_le (p q : Vec d) :
    _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) ≤
      (1 + 2 * Λ ^ 2) * euclideanSq p + 3 * euclideanSq q := by
  obtain ⟨S₁, S₂, hS⟩ := a.exists_isResponseMaximizer D p q 0 0
  have hJ := a.doubleJ_eq_responseValue D hS
  have hq := a.lemma_10_10_quadratic D p q 0 0
  rw [blockVecDot_zero_pair] at hq
  have hz : ∀ v : Vec d, dot (0 : Vec d) v = 0 := fun v => by simp [dot]
  have hz' : dot p (0 : Vec d) = 0 := by simp [dot]
  have hz'' : dot q (0 : Vec d) = 0 := by simp [dot]
  have hbound : a.responseValue D p q 0 0 S₁ S₂ ≤
      (1 / 2 : ℝ) * ((1 + 2 * Λ ^ 2) * euclideanSq p + 3 * euclideanSq q) := by
    unfold responseValue
    refine setAverage_le_const D (a.integrable_response_integrand D p q 0 0 hS.1) fun x => ?_
    have hadd := a.representativePairing_self_nonneg x (p + (1 : ℝ) • S₁ x) (q + (1 : ℝ) • S₂ x)
    rw [representativePairing_add_smul] at hadd
    have hXX := a.representativePairing_self_le x p q
    rw [hz, hz]
    linarith
  rw [hq, hz', hz''] at hJ
  linarith

private theorem blockVecDot_blockMatVecMul_starInv_le (qs ps : Vec d) :
    _root_.Homogenization.blockVecDot (qs, ps)
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) (qs, ps)) ≤
      (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * (euclideanSq qs + euclideanSq ps) := by
  have hM : 0 < max Λ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK : 0 < 1 + 2 * Λ ^ 2 + 2 * max Λ 1 := by positivity
  set K := 1 + 2 * Λ ^ 2 + 2 * max Λ 1 with hKdef
  obtain ⟨S₁, S₂, hS⟩ := a.exists_isResponseMaximizer D 0 0 qs ps
  have hJ := a.doubleJ_eq_responseValue D hS
  have hq := a.lemma_10_10_quadratic D 0 0 qs ps
  rw [blockVecDot_zero_pair] at hq
  have hz : ∀ v : Vec d, dot (0 : Vec d) v = 0 := fun v => by simp [dot]
  have hbound : a.responseValue D 0 0 qs ps S₁ S₂ ≤ (1 / 2 : ℝ) * (K * (euclideanSq qs + euclideanSq ps)) := by
    unfold responseValue
    refine setAverage_le_const D (a.integrable_response_integrand D 0 0 qs ps hS.1) fun x => ?_
    have hlow := a.euclideanSq_add_le_mul_representativePairing x (S₁ x) (S₂ x)
    have h1 := dot_le_half_add hK qs (S₁ x)
    have h2 := dot_le_half_add hK ps (S₂ x)
    have hc : 0 ≤ 1 / (2 * K) := by positivity
    have h3 := mul_le_mul_of_nonneg_left hlow hc
    have e : 1 / (2 * K) * (K * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) =
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) / 2 := by
      field_simp
    rw [representativePairing_zero_left]
    nlinarith
  rw [hq, hz, hz] at hJ
  linarith

/-- **Lemma 10.10, (10.40)**: `X·A*(D)X ≥ (1 + 2Λ² + 2 max(Λ, 1))⁻¹ |X|²`. -/
theorem lemma_10_10_lower (p q : Vec d) :
    (1 + 2 * Λ ^ 2 + 2 * max Λ 1)⁻¹ * (euclideanSq p + euclideanSq q) ≤
      _root_.Homogenization.blockVecDot (p, q)
        (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)) := by
  have hM : 0 < max Λ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK : 0 < 1 + 2 * Λ ^ 2 + 2 * max Λ 1 := by positivity
  set K := 1 + 2 * Λ ^ 2 + 2 * max Λ 1 with hKdef
  obtain ⟨-, -, hpd, -, hMN⟩ := a.lemma_10_10_posDef D
  have hsymM : _root_.Homogenization.IsSymmetricBlockMat (a.coarseStarInv D) :=
    _root_.Homogenization.isSymmetricBlockMat_blockReflect
      (_root_.Homogenization.Book.Ch02.isSymmetricBlockMat_coarseBlockMatrix D (a.toCGCoeffOn D))
  have hMY : _root_.Homogenization.blockMatVecMul (a.coarseStarInv D)
      (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)) = (p, q) := by
    rw [← _root_.Homogenization.blockMatVecMul_blockMatMul, hMN,
      _root_.Homogenization.blockMatVecMul_blockIdentity]
  set Y := _root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q) with hY
  have hpsd : ∀ Z : _root_.Homogenization.BlockVec d,
      0 ≤ _root_.Homogenization.blockVecDot Z
        (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) Z) := fun Z => by
    by_cases hZ : Z = 0
    · subst hZ
      simp [_root_.Homogenization.blockVecDot, _root_.Homogenization.vecDot]
    · exact (hpd Z hZ).le
  have hup := a.blockVecDot_blockMatVecMul_starInv_le D p q
  have key := hpsd (Y + (-K⁻¹) • (p, q))
  simp only [_root_.Homogenization.blockMatVecMul_add, _root_.Homogenization.blockMatVecMul_smul,
    _root_.Homogenization.blockVecDot_add_left, _root_.Homogenization.blockVecDot_add_right,
    _root_.Homogenization.blockVecDot_smul_left, _root_.Homogenization.blockVecDot_smul_right,
    hMY] at key
  have h1 : _root_.Homogenization.blockVecDot Y
      (_root_.Homogenization.blockMatVecMul (a.coarseStarInv D) (p, q)) =
      _root_.Homogenization.blockVecDot (p, q) (p, q) := by
    rw [blockVecDot_blockMatVecMul_comm_of_symm hsymM, hMY]
  have h2 := _root_.Homogenization.blockVecDot_comm Y (p, q)
  have hXX : _root_.Homogenization.blockVecDot (p, q) (p, q) = euclideanSq p + euclideanSq q := rfl
  have e : K⁻¹ ^ 2 * (K * (euclideanSq p + euclideanSq q)) =
      K⁻¹ * (euclideanSq p + euclideanSq q) := by
    field_simp
  have h3 := mul_le_mul_of_nonneg_left hup (sq_nonneg K⁻¹)
  rw [h1, h2, hXX] at key
  nlinarith

end GeneralCoefficientField

/-- **Lemma 10.10, (10.40)**: `C⁻¹ ≤ A*(D) ≤ A(D) ≤ C`. -/
theorem lemma_10_10_bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (a : GeneralCoefficientField d Λ)
      (D : _root_.Homogenization.Book.Ch02.Domain d) (p q : Vec d),
      C⁻¹ * (euclideanSq p + euclideanSq q) ≤
          _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)) ∧
        _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseStar D) (p, q)) ≤
          _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) ∧
        _root_.Homogenization.blockVecDot (p, q)
            (_root_.Homogenization.blockMatVecMul (a.coarseMatrix D) (p, q)) ≤
          C * (euclideanSq p + euclideanSq q) := by
  have hM : 1 ≤ max Λ 1 := le_max_right _ _
  have hΛ : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  refine ⟨1 + 2 * Λ ^ 2 + 2 * max Λ 1, by linarith, fun a D p q => ?_⟩
  refine ⟨a.lemma_10_10_lower D p q, a.lemma_10_10_star_le D p q, ?_⟩
  have h := a.lemma_10_10_le D p q
  have hp := euclideanSq_nonneg p
  have hq := euclideanSq_nonneg q
  nlinarith [mul_le_mul_of_nonneg_right (show 1 + 2 * Λ ^ 2 ≤ 1 + 2 * Λ ^ 2 + 2 * max Λ 1 by
    linarith) hp, mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ 1 + 2 * Λ ^ 2 + 2 * max Λ 1 by
    linarith) hq]

end QSH
