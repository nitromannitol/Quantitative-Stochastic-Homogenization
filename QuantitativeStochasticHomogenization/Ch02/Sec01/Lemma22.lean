import QuantitativeStochasticHomogenization.Ch02.Sec01.DefectMaximizer

/-!
# Lemma 2.2: basic properties of `J`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.1, Lemma 2.2, (2.11)–(2.17), for a bounded Lipschitz domain `U` (see
`lemma_2_1` for the domains).

* `coarseDualInvMatrix a U`: the symmetric matrix `a*⁻¹(U)` with `μ*(U, q) = ½ q·a*⁻¹(U)q`, the
  polarization matrix of `q ↦ μ*(U, q)` (`dualEnergy_eq_coarseDualInvMatrix`), and
  `coarseDualMatrix a U = a*(U)`, its inverse.
* Step 2, following the printed proof: by (2.18) the maximizer is `v(·, U, 0, q) = Σᵢ qᵢ v(·, U, 0, eᵢ)`
  (`isDefectMaximizer_sum`), so by (2.6) and (2.19) `μ*(U, q) = J(U, 0, q) = ½ q·Bq` with
  `B_{ij} = ⨍_U ∇v(·, U, 0, eᵢ)·a∇v(·, U, 0, eⱼ)`, the quadratic form (2.20), and `a*⁻¹(U) = B`
  (`exists_coarseDualInvMatrix_eq`); then `p·a*⁻¹(U)q = ⨍_U ∇v(·, U, 0, p)·a∇v(·, U, 0, q)`
  (`dot_coarseDualInvMatrix_eq_setAverage`, p. 44) and, by (2.16), (2.14).
* Filled gap: the book defines `a*(U)` through `a*⁻¹(U)` (p. 44) without showing that the matrix
  of `μ*(U, ·)` is invertible; `Λ⁻¹ Id ≤ a*⁻¹(U)` by (2.4) and Lemma 1.1
  (`inv_mul_le_dot_coarseDualInvMatrix`, `isUnit_det_coarseDualInvMatrix`).
* (2.11), following the printed proof (Step 3): `a(U) ≤ Λ Id` is Lemma 1.1; `a*(U) ≤ a(U)` is (2.4)
  and (2.12) at `q = a*(U)p` (`coarseDualMatrix_le_coarseMatrix`); for `Id ≤ a*(U)`
  (`le_coarseDualMatrix`), (2.14) gives `q·a*⁻¹(U)q = ⨍_U q·∇v(·, U, 0, q)`, Young's inequality with
  `a⁻¹` and (2.19) give `½ q·a*⁻¹(U)q ≤ ½ ⨍_U q·a⁻¹q ≤ ½|q|²`
  (`dot_coarseDualInvMatrix_le_setAverage_inv`, `dot_coarseDualInvMatrix_le`). The average of
  the matrix `a⁻¹` in the book, `q·(⨍_U a⁻¹)q`, is written as the average `⨍_U q·a⁻¹q`.
* (2.12) `dualityDefect_eq_coarseMatrix`, (2.13) `coarseMatrix_mulVec_eq`, (2.14)
  `coarseDualInvMatrix_mulVec_eq`, (2.15) `dualityDefect_le_sum_of_partition`; (2.16) and (2.17)
  are in `DefectMaximizer.lean`.
* `lemma_2_2`: the four properties of the lemma.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

theorem dirichletEnergy_zero (a : CoefficientField d Λ) {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hU : volume U ≠ ⊤) (hΛ : 0 ≤ Λ) : dirichletEnergy a U 0 = 0 := by
  have h := dirichletEnergy_le a hU0 hU hΛ 0
  simp only [euclideanSq, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
  exact le_antisymm h (dirichletEnergy_nonneg a U 0)

/-- `J(U, 0, q) = μ*(U, q)`. -/
theorem dualityDefect_zero_left (a : CoefficientField d Λ) {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hU : volume U ≠ ⊤) (hΛ : 0 ≤ Λ) (q : Vec d) : dualityDefect a U 0 q = dualEnergy a U q := by
  rw [dualityDefect, dirichletEnergy_zero a hU0 hU hΛ, dot_zero_left']
  ring

theorem integral_parallelogram (a : CoefficientField d Λ) {U : Set (Vec d)} {g₁ g₂ : Vec d → Vec d}
    (hg₁ : MemLp g₁ 2 (volume.restrict U)) (hg₂ : MemLp g₂ 2 (volume.restrict U)) :
    (∫ x in U, (1 / 2 : ℝ) * dot (g₁ x + g₂ x) ((a x).mulVec (g₁ x + g₂ x))) +
        ∫ x in U, (1 / 2 : ℝ) * dot (g₁ x - g₂ x) ((a x).mulVec (g₁ x - g₂ x)) =
      2 * (∫ x in U, (1 / 2 : ℝ) * dot (g₁ x) ((a x).mulVec (g₁ x))) +
        2 * ∫ x in U, (1 / 2 : ℝ) * dot (g₂ x) ((a x).mulVec (g₂ x)) := by
  have ip : Integrable (fun x => (1 / 2 : ℝ) * dot (g₁ x + g₂ x) ((a x).mulVec (g₁ x + g₂ x)))
      (volume.restrict U) := (integrable_dot_mulVec a U (hg₁.add hg₂)).const_mul _
  have im : Integrable (fun x => (1 / 2 : ℝ) * dot (g₁ x - g₂ x) ((a x).mulVec (g₁ x - g₂ x)))
      (volume.restrict U) := (integrable_dot_mulVec a U (hg₁.sub hg₂)).const_mul _
  have i1 := ((integrable_dot_mulVec a U hg₁).const_mul (1 / 2 : ℝ)).const_mul (2 : ℝ)
  have i2 := ((integrable_dot_mulVec a U hg₂).const_mul (1 / 2 : ℝ)).const_mul (2 : ℝ)
  rw [← integral_add ip im, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h := dot_parallelogram (a x) (g₁ x) (g₂ x)
  simp only
  linarith

/-- **The parallelogram identity of `μ*(U, ·)`**, from the linearity (2.18) and the identity
(2.19) for `J(U, 0, ·) = μ*(U, ·)`. A library form: `lemma_2_2` does not use it (Step 2 writes the
matrix `a*⁻¹(U)` explicitly, `exists_coarseDualInvMatrix_eq`). -/
theorem dualEnergy_parallelogram [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (q₁ q₂ : Vec d) :
    dualEnergy a U (q₁ + q₂) + dualEnergy a U (q₁ - q₂) =
      2 * dualEnergy a U q₁ + 2 * dualEnergy a U q₂ := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hΛ : 0 ≤ Λ := zero_le_one.trans (one_le_of_coefficientField a)
  obtain ⟨v₁, g₁, h₁⟩ := exists_isDefectMaximizer a hUL hUb 0 q₁
  obtain ⟨v₂, g₂, h₂⟩ := exists_isDefectMaximizer a hUL hUb 0 q₂
  have hs := h₁.linearCombination hUL hUb h₂ 1 1
  have hd := h₁.linearCombination hUL hUb h₂ 1 (-1)
  simp only [one_smul, one_mul, smul_zero, add_zero] at hs
  simp only [one_smul, one_mul, smul_zero, add_zero, neg_smul, neg_one_mul,
    ← sub_eq_add_neg] at hd
  rw [← dualityDefect_zero_left a hU0 hU hΛ, ← dualityDefect_zero_left a hU0 hU hΛ,
    ← dualityDefect_zero_left a hU0 hU hΛ, ← dualityDefect_zero_left a hU0 hU hΛ,
    hs.dualityDefect_eq hUb hU0, hd.dualityDefect_eq hUb hU0, h₁.dualityDefect_eq hUb hU0,
    h₂.dualityDefect_eq hUb hU0]
  simp only [setAverage_eq, smul_eq_mul]
  rw [← mul_add, integral_parallelogram a h₁.1.1.2.1 h₂.1.1.2.1]
  ring

/-! ## The matrices `a*⁻¹(U)` and `a*(U)` -/

/-- **The matrix `a*⁻¹(U)`**: the symmetric matrix with `μ*(U, q) = ½ q·a*⁻¹(U)q`. -/
def coarseDualInvMatrix (a : CoefficientField d Λ) (U : Set (Vec d)) : Mat d :=
  polarizationMatrix (dualEnergy a U)

/-- **The coarse-grained matrix `a*(U)`** of Lemma 2.2 and Remark 2.3.
Filled gap: the book defines a*(U) through a*⁻¹(U) (p. 44) without showing that the matrix of
μ*(U, ·) is invertible; Λ⁻¹ Id ≤ a*⁻¹(U) by (2.4) and Lemma 1.1 (`isUnit_det_coarseDualInvMatrix`). -/
def coarseDualMatrix (a : CoefficientField d Λ) (U : Set (Vec d)) : Mat d :=
  (coarseDualInvMatrix a U)⁻¹

theorem dot_unitVector_left (i : Fin d) (v : Vec d) : dot (unitVector i) v = v i := by
  simp [dot, unitVector, Pi.single_apply]

/-- `(0, 0)` is a maximizer of `μ*(U, 0)`. -/
theorem isDualMaximizer_zero (a : CoefficientField d Λ) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) :
    IsDualMaximizer a U 0 (fun _ => 0) (fun _ => 0) := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  refine ⟨H1_zero U, ?_⟩
  rw [dualTrialEnergy_zero]
  have h := dualEnergy_le a hU0 hU 0
  simp only [euclideanSq, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
  exact le_antisymm (dualEnergy_nonneg a hU0 hU 0) h

/-- **Young's inequality with `A⁻¹`** (Step 3 of Lemma 2.2): for a symmetric `A ≥ Id`,
`q·g ≤ ½ q·A⁻¹q + ½ g·Ag`, and `0 ≤ q·A⁻¹q ≤ |q|²`. -/
theorem dot_le_inv_young {A : Mat d} (hA : A.transpose = A)
    (hA1 : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ)) (q g : Vec d) :
    dot q g ≤ (1 / 2 : ℝ) * dot q (A⁻¹.mulVec q) + (1 / 2 : ℝ) * dot g (A.mulVec g) ∧
      0 ≤ dot q (A⁻¹.mulVec q) ∧ dot q (A⁻¹.mulVec q) ≤ euclideanSq q := by
  have hdet : IsUnit A.det := by
    refine (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)
    intro x y hxy
    have h := hA1 (x - y)
    rw [Matrix.mulVec_sub, hxy, sub_self] at h
    simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
    exact sub_eq_zero.mp (_root_.Homogenization.vecNormSq_eq_zero
      (le_antisymm h (euclideanSq_nonneg _)))
  set s := A⁻¹.mulVec q
  have hs : A.mulVec s = q := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  -- `s·Ag = g·As = g·q`
  have hsym : dot s (A.mulVec g) = dot g q := by
    rw [dot_mulVec_comm_of_symm hA s g, hs]
  have h1 : 0 ≤ dot (s - g) (A.mulVec (s - g)) := (euclideanSq_nonneg _).trans (hA1 _)
  have h2 := hA1 s
  have h0 := euclideanSq_nonneg s
  have h3 := euclideanSq_nonneg (q - s)
  rw [hs] at h2
  simp only [euclideanSq, dot_eq_dotProduct, Matrix.mulVec_sub, dotProduct_sub,
    sub_dotProduct, hs] at h0 h1 h2 h3 hsym ⊢
  have c1 : g ⬝ᵥ q = q ⬝ᵥ g := dotProduct_comm _ _
  have c2 : s ⬝ᵥ q = q ⬝ᵥ s := dotProduct_comm _ _
  refine ⟨by linarith, by linarith, by linarith⟩

/-- `x ↦ q·a(x)⁻¹q` is integrable on a set of finite measure. -/
theorem integrable_dot_inv_mulVec (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) (q : Vec d) :
    Integrable (fun x => dot q ((a x)⁻¹.mulVec q)) (volume.restrict U) := by
  have := isFiniteMeasure_restrict.mpr hU
  -- `q·M⁻¹q = (det M)⁻¹ q·adj(M)q`, a measurable function of the entries
  let F : (Fin d → Fin d → ℝ) → ℝ := fun m =>
    (Matrix.det (Matrix.of m))⁻¹ * dot q ((Matrix.of m).adjugate.mulVec q)
  have hA : Continuous fun m : Fin d → Fin d → ℝ => Matrix.of m := continuous_id
  have hF : Measurable F :=
    (hA.matrix_det.measurable.inv).mul
      (continuous_const.dotProduct (hA.matrix_adjugate.matrix_mulVec continuous_const)).measurable
  have hE : AEMeasurable (fun x => fun i j => a x i j) (volume.restrict U) :=
    aemeasurable_pi_iff.mpr fun i => aemeasurable_pi_iff.mpr fun j =>
      (a.locally_integrable i j).aestronglyMeasurable.restrict.aemeasurable
  have hm : AEStronglyMeasurable (fun x => dot q ((a x)⁻¹.mulVec q)) (volume.restrict U) := by
    refine (hF.comp_aemeasurable hE).aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
    show (Matrix.det (a x))⁻¹ * dot q ((a x).adjugate.mulVec q) = dot q ((a x)⁻¹.mulVec q)
    simp only [dot_eq_dotProduct, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
  refine (integrable_const (euclideanSq q)).mono' hm (Eventually.of_forall fun x => ?_)
  obtain ⟨-, h0, h⟩ := dot_le_inv_young (a.symmetric x) (fun ξ => (a.elliptic x ξ).1) q 0
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h

/-! ## Step 2: the quadratic form (2.20) and the matrix `a*⁻¹(U)` -/

private theorem sum_smul_unitVector'' (x : Vec d) : ∑ i, x i • unitVector i = x := by
  funext j
  simp [unitVector, Finset.sum_apply, Pi.single_apply]

private theorem dot_sum_smul_left'' (v : Vec d) (p : Vec d) (X : Fin d → Vec d) :
    dot (∑ i, p i • X i) v = ∑ i, p i * dot (X i) v := by
  simp only [dot_eq_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]

private theorem dot_mulVec_sum_smul'' (A : Mat d) (h : Vec d) (p : Vec d) (X : Fin d → Vec d) :
    dot h (A.mulVec (∑ i, p i • X i)) = ∑ i, p i * dot h (A.mulVec (X i)) := by
  simp only [dot_eq_dotProduct, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]

private theorem polarizationMatrix_half_dot'' {B : Mat d} (hB : B.transpose = B) :
    polarizationMatrix (fun q => (1 / 2 : ℝ) * dot q (B.mulVec q)) = B := by
  ext i j
  have hs := dot_mulVec_comm_of_symm hB (unitVector i) (unitVector j)
  have hij : dot (unitVector i) (B.mulVec (unitVector j)) = B i j := by
    simp [dot, unitVector, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [polarizationMatrix, polarization, Matrix.of_apply]
  simp only [dot_eq_dotProduct, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add,
    add_dotProduct, dotProduct_sub, sub_dotProduct] at hs hij ⊢
  linarith

/-- The matrix `B_{ij} = ⨍_U ∇v(·, U, 0, eᵢ)·a∇v(·, U, 0, eⱼ)` of the maximizers `v(·, U, 0, eᵢ)`
of (2.9), of gradients `gᵢ`. -/
private def dualMaximizerMatrix (a : CoefficientField d Λ) (U : Set (Vec d))
    (g : Fin d → Vec d → Vec d) : Mat d :=
  Matrix.of fun i j => ⨍ x in U, dot (g i x) ((a x).mulVec (g j x))

private theorem dualMaximizerMatrix_transpose (a : CoefficientField d Λ) (U : Set (Vec d))
    (g : Fin d → Vec d → Vec d) :
    (dualMaximizerMatrix a U g).transpose = dualMaximizerMatrix a U g := by
  ext i j
  simp only [dualMaximizerMatrix, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  funext x
  exact dot_mulVec_comm_of_symm (a.symmetric x) _ _

/-- `⨍_U (Σᵢ pᵢ gᵢ)·a(Σⱼ qⱼ gⱼ) = p·Bq`. -/
private theorem setAverage_dot_sum_eq_dualMaximizerMatrix (a : CoefficientField d Λ)
    {U : Set (Vec d)} {g : Fin d → Vec d → Vec d} (hg : ∀ i, MemLp (g i) 2 (volume.restrict U))
    (p q : Vec d) :
    ⨍ x in U, dot (∑ i, p i • g i x) ((a x).mulVec (∑ j, q j • g j x)) =
      dot p ((dualMaximizerMatrix a U g).mulVec q) := by
  have hgg : ∀ i j, Integrable (fun x => dot (g i x) ((a x).mulVec (g j x)))
      (volume.restrict U) := fun i j => integrable_dot_mulVec_of_memLp a (hg i) (hg j)
  have hpt : ∀ x, dot (∑ i, p i • g i x) ((a x).mulVec (∑ j, q j • g j x)) =
      ∑ i, p i * ∑ j, q j * dot (g i x) ((a x).mulVec (g j x)) := by
    intro x
    rw [dot_sum_smul_left'']
    simp only [dot_mulVec_sum_smul'']
  simp only [hpt]
  rw [setAverage_eq, smul_eq_mul, integral_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => (hgg i j).const_mul _).const_mul _]
  simp only [integral_const_mul, integral_finsetSum _ fun j _ => (hgg _ j).const_mul _]
  simp only [dot, Matrix.mulVec, dotProduct, dualMaximizerMatrix, Matrix.of_apply, setAverage_eq,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

section Step2

variable [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)} (hUL : IsLipschitzDomain U)
  (hUb : Bornology.IsBounded U)
include hUL hUb

/-- **(2.18)** for the maximizers `v(·, U, 0, eᵢ)`: `Σᵢ qᵢ v(·, U, 0, eᵢ)` is a maximizer
`v(·, U, 0, q)`. -/
private theorem isDefectMaximizer_sum {v : Fin d → Vec d → ℝ} {g : Fin d → Vec d → Vec d}
    (hmax : ∀ i, IsDefectMaximizer a U 0 (unitVector i) (v i) (g i)) (q : Vec d) :
    IsDefectMaximizer a U 0 q (fun x => ∑ i, q i * v i x) (fun x => ∑ i, q i • g i x) := by
  classical
  have key : ∀ s : Finset (Fin d), IsDefectMaximizer a U 0 (∑ i ∈ s, q i • unitVector i)
      (fun x => ∑ i ∈ s, q i * v i x) (fun x => ∑ i ∈ s, q i • g i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h := (hmax 0).linearCombination hUL hUb (hmax 0) 0 0
      simp only [zero_smul, add_zero, zero_mul] at h
      simpa only [Finset.sum_empty] using h
    | insert j s hj ih =>
      have h := ih.linearCombination hUL hUb (hmax j) 1 (q j)
      simp only [one_smul, one_mul, smul_zero, add_zero] at h
      simp only [Finset.sum_insert hj]
      convert h using 1 <;> exact add_comm _ _
  have h := key Finset.univ
  rwa [sum_smul_unitVector''] at h

/-- **(2.19), (2.18) and (2.20)**, Step 2 of the proof of Lemma 2.2: by (2.18),
`v(·, U, 0, q) = Σᵢ qᵢ v(·, U, 0, eᵢ)`, so by (2.6) and (2.19)
`μ*(U, q) = J(U, 0, q) = ⨍_U ½ ∇v(·, U, 0, q)·a∇v(·, U, 0, q) = ½ q·Bq`, a quadratic form in `q`. -/
private theorem dualEnergy_eq_dualMaximizerMatrix {v : Fin d → Vec d → ℝ}
    {g : Fin d → Vec d → Vec d} (hmax : ∀ i, IsDefectMaximizer a U 0 (unitVector i) (v i) (g i))
    (q : Vec d) :
    dualEnergy a U q = (1 / 2 : ℝ) * dot q ((dualMaximizerMatrix a U g).mulVec q) := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hΛ : 0 ≤ Λ := zero_le_one.trans (one_le_of_coefficientField a)
  rw [← dualityDefect_zero_left a hU0 hU hΛ,
    (isDefectMaximizer_sum a hUL hUb hmax q).dualityDefect_eq hUb hU0,
    ← setAverage_dot_sum_eq_dualMaximizerMatrix a (fun i => (hmax i).1.1.2.1) q q,
    setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]
  ring

/-- **The matrix `a*⁻¹(U)`**: the symmetric matrix of the quadratic form `μ*(U, ·)` is the matrix
`B` of the maximizers `v(·, U, 0, eᵢ)`. -/
private theorem exists_coarseDualInvMatrix_eq :
    ∃ (v : Fin d → Vec d → ℝ) (g : Fin d → Vec d → Vec d),
      (∀ i, IsDefectMaximizer a U 0 (unitVector i) (v i) (g i)) ∧
        coarseDualInvMatrix a U = dualMaximizerMatrix a U g := by
  choose v g hmax using fun i : Fin d => exists_isDefectMaximizer a hUL hUb 0 (unitVector i)
  refine ⟨v, g, hmax, ?_⟩
  have h : dualEnergy a U = fun q => (1 / 2 : ℝ) * dot q ((dualMaximizerMatrix a U g).mulVec q) :=
    funext (dualEnergy_eq_dualMaximizerMatrix a hUL hUb hmax)
  rw [coarseDualInvMatrix, h, polarizationMatrix_half_dot'' (dualMaximizerMatrix_transpose a U g)]

end Step2

section Matrices

variable [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)} (hUL : IsLipschitzDomain U)
  (hUb : Bornology.IsBounded U)
include hUL hUb

theorem coarseDualInvMatrix_transpose :
    (coarseDualInvMatrix a U).transpose = coarseDualInvMatrix a U := by
  obtain ⟨v, g, -, hB⟩ := exists_coarseDualInvMatrix_eq a hUL hUb
  rw [hB]
  exact dualMaximizerMatrix_transpose a U g

/-- **`μ*(U, q) = ½ q·a*⁻¹(U)q`** (Remark 2.3). -/
theorem dualEnergy_eq_coarseDualInvMatrix (q : Vec d) :
    dualEnergy a U q = (1 / 2 : ℝ) * dot q ((coarseDualInvMatrix a U).mulVec q) := by
  obtain ⟨v, g, hmax, hB⟩ := exists_coarseDualInvMatrix_eq a hUL hUb
  rw [hB]
  exact dualEnergy_eq_dualMaximizerMatrix a hUL hUb hmax q

/-- `q·a*⁻¹(U)q ≥ Λ⁻¹|q|²`, from (2.4) at `p = Λ⁻¹q` and `μ(U, p) ≤ ½Λ|p|²`.
Filled gap: the book defines a*(U) through a*⁻¹(U) (p. 44) without showing that the matrix of
μ*(U, ·) is invertible; Λ⁻¹ Id ≤ a*⁻¹(U) by (2.4) and Lemma 1.1. -/
theorem inv_mul_le_dot_coarseDualInvMatrix (q : Vec d) :
    Λ⁻¹ * euclideanSq q ≤ dot q ((coarseDualInvMatrix a U).mulVec q) := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hΛ1 : 1 ≤ Λ := one_le_of_coefficientField a
  have hΛ : 0 < Λ := zero_lt_one.trans_le hΛ1
  have h4 := dot_le_dirichletEnergy_add_dualEnergy a hUb hU0 (Λ⁻¹ • q) q
  have hD := dirichletEnergy_le a hU0 hU hΛ.le (Λ⁻¹ • q)
  rw [dualEnergy_eq_coarseDualInvMatrix a hUL hUb] at h4
  have e1 : dot (Λ⁻¹ • q) q = Λ⁻¹ * euclideanSq q := by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have e2 : euclideanSq (Λ⁻¹ • q) = Λ⁻¹ ^ 2 * euclideanSq q := by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1] at h4
  rw [e2] at hD
  have hq := euclideanSq_nonneg q
  have e3 : (1 / 2 : ℝ) * Λ * (Λ⁻¹ ^ 2 * euclideanSq q) = (1 / 2 : ℝ) * (Λ⁻¹ * euclideanSq q) := by
    field_simp
  linarith

theorem isUnit_det_coarseDualInvMatrix : IsUnit (coarseDualInvMatrix a U).det := by
  have hΛ : 0 < Λ := zero_lt_one.trans_le (one_le_of_coefficientField a)
  refine (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)
  intro x y hxy
  have h := inv_mul_le_dot_coarseDualInvMatrix a hUL hUb (x - y)
  rw [Matrix.mulVec_sub, hxy, sub_self] at h
  simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
  have h0 : euclideanSq (x - y) = 0 :=
    le_antisymm (by nlinarith [inv_pos.mpr hΛ]) (euclideanSq_nonneg _)
  exact sub_eq_zero.mp (_root_.Homogenization.vecNormSq_eq_zero h0)

theorem coarseDualInvMatrix_mulVec_coarseDualMatrix_mulVec (p : Vec d) :
    (coarseDualInvMatrix a U).mulVec ((coarseDualMatrix a U).mulVec p) = p := by
  rw [coarseDualMatrix, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_coarseDualInvMatrix a hUL hUb), Matrix.one_mulVec]

theorem coarseDualMatrix_transpose : (coarseDualMatrix a U).transpose = coarseDualMatrix a U := by
  rw [coarseDualMatrix, Matrix.transpose_nonsing_inv,
    coarseDualInvMatrix_transpose a hUL hUb]

theorem inv_coarseDualMatrix : (coarseDualMatrix a U)⁻¹ = coarseDualInvMatrix a U :=
  Matrix.nonsing_inv_nonsing_inv _ (isUnit_det_coarseDualInvMatrix a hUL hUb)

/-- **`a*(U) ≤ a(U)`**, (2.11): (2.4) at `q = a*(U)p`. -/
theorem coarseDualMatrix_le_coarseMatrix (p : Vec d) :
    dot p ((coarseDualMatrix a U).mulVec p) ≤ dot p ((coarseMatrix a U).mulVec p) := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hΛ : 0 ≤ Λ := zero_le_one.trans (one_le_of_coefficientField a)
  set s := (coarseDualMatrix a U).mulVec p
  have h4 := dot_le_dirichletEnergy_add_dualEnergy a hUb hU0 p s
  rw [dirichletEnergy_eq_coarseMatrix a hU0 hU hΛ, dualEnergy_eq_coarseDualInvMatrix a hUL hUb,
    coarseDualInvMatrix_mulVec_coarseDualMatrix_mulVec a hUL hUb, dot_comm' s p] at h4
  linarith

/-- **(2.12)**: `J(U, p, q) = ½ p·a(U)p + ½ q·a*⁻¹(U)q - p·q`. -/
theorem dualityDefect_eq_coarseMatrix (p q : Vec d) :
    dualityDefect a U p q = (1 / 2 : ℝ) * dot p ((coarseMatrix a U).mulVec p) +
      (1 / 2 : ℝ) * dot q ((coarseDualInvMatrix a U).mulVec q) - dot p q := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hΛ : 0 ≤ Λ := zero_le_one.trans (one_le_of_coefficientField a)
  rw [dualityDefect, dirichletEnergy_eq_coarseMatrix a hU0 hU hΛ,
    dualEnergy_eq_coarseDualInvMatrix a hUL hUb]

/-- **The bilinear form of `a*⁻¹(U)`** (Step 2 of the proof of Lemma 2.2): by the identity
`q·a*⁻¹(U)q = ⨍_U ∇v(·, U, 0, q)·a∇v(·, U, 0, q)` and (2.18),
`p·a*⁻¹(U)q = ⨍_U ∇v(·, U, 0, p)·a∇v(·, U, 0, q)`: both sides are `p·Bq` for the matrix `B` of the
maximizers `v(·, U, 0, eᵢ)`. -/
theorem dot_coarseDualInvMatrix_eq_setAverage {p q : Vec d} {v₁ v₂ : Vec d → ℝ}
    {g₁ g₂ : Vec d → Vec d} (h₁ : IsDefectMaximizer a U 0 p v₁ g₁)
    (h₂ : IsDefectMaximizer a U 0 q v₂ g₂) :
    dot p ((coarseDualInvMatrix a U).mulVec q) = ⨍ x in U, dot (g₁ x) ((a x).mulVec (g₂ x)) := by
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  obtain ⟨v, g, hmax, hB⟩ := exists_coarseDualInvMatrix_eq a hUL hUb
  have e₁ := h₁.ae_eq hUb hU0 (isDefectMaximizer_sum a hUL hUb hmax p)
  have e₂ := h₂.ae_eq hUb hU0 (isDefectMaximizer_sum a hUL hUb hmax q)
  rw [hB, ← setAverage_dot_sum_eq_dualMaximizerMatrix a (fun i => (hmax i).1.1.2.1) p q,
    setAverage_eq, setAverage_eq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [e₁, e₂] with x hx₁ hx₂
  rw [hx₁, hx₂]

/-- **(2.14)**: `a*⁻¹(U)q = ⨍_U ∇v(·, U, 0, q)` for the maximizer `v(·, U, 0, q)` of (2.9),
following the printed proof: `eᵢ·a*⁻¹(U)q = ⨍_U ∇v(·, U, 0, eᵢ)·a∇v(·, U, 0, q)`
(`dot_coarseDualInvMatrix_eq_setAverage`), and by (2.16) for `v(·, U, 0, eᵢ)` tested with
`v(·, U, 0, q)` this is `⨍_U eᵢ·∇v(·, U, 0, q)`. -/
theorem coarseDualInvMatrix_mulVec_eq {q : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hmax : IsDefectMaximizer a U 0 q v g) :
    (coarseDualInvMatrix a U).mulVec q = fun i => ⨍ x in U, g x i := by
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  funext i
  obtain ⟨v', g', h'⟩ := exists_isDefectMaximizer a hUL hUb 0 (unitVector i)
  have h1 := dot_coarseDualInvMatrix_eq_setAverage a hUL hUb h' hmax
  rw [dot_unitVector_left] at h1
  -- (2.16) for `v(·, U, 0, eᵢ)` tested with `w = v(·, U, 0, q)`
  have hfv := h'.setIntegral_dot_eq hUb hU0 hmax.1
  simp only [dot_zero_left', neg_zero, zero_add] at hfv
  rw [h1, setAverage_eq, setAverage_eq]
  congr 1
  calc ∫ x in U, dot (g' x) ((a x).mulVec (g x))
      = ∫ x in U, dot (g x) ((a x).mulVec (g' x)) :=
        integral_congr_ae (Eventually.of_forall fun x =>
          dot_mulVec_comm_of_symm (a.symmetric x) (g' x) (g x))
    _ = ∫ x in U, g x i := by
        rw [hfv]
        exact integral_congr_ae (Eventually.of_forall fun x => dot_unitVector_left i (g x))

/-- **Step 3, the lower bound for `a*(U)`, following the printed proof**: by (2.14),
`q·a*⁻¹(U)q = ⨍_U q·∇v(·, U, 0, q)`; by Young's inequality,
`q·∇v ≤ ½ q·a⁻¹q + ½ ∇v·a∇v`; by (2.19), `⨍_U ½ ∇v·a∇v = J(U, 0, q) = μ*(U, q) = ½ q·a*⁻¹(U)q`.
Hence `½ q·a*⁻¹(U)q ≤ ½ ⨍_U q·a⁻¹q` (the book's `½ q·(⨍_U a⁻¹)q`). -/
theorem dot_coarseDualInvMatrix_le_setAverage_inv (q : Vec d) :
    dot q ((coarseDualInvMatrix a U).mulVec q) ≤ ⨍ x in U, dot q ((a x)⁻¹.mulVec q) := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hΛ : 0 ≤ Λ := zero_le_one.trans (one_le_of_coefficientField a)
  have := isFiniteMeasure_restrict.mpr hU
  obtain ⟨v, g, hmax⟩ := exists_isDefectMaximizer a hUL hUb 0 q
  have hg := hmax.1.1.2.1
  have hgi : ∀ i, Integrable (fun x => g x i) (volume.restrict U) := fun i =>
    (hg.eval i).integrable one_le_two
  have hqg : Integrable (fun x => dot q (g x)) (volume.restrict U) := by
    simp only [dot]
    exact integrable_finsetSum _ fun i _ => (hgi i).const_mul (q i)
  -- (2.14): `q·a*⁻¹(U)q = ⨍_U q·∇v(·, U, 0, q)`
  have hX : dot q ((coarseDualInvMatrix a U).mulVec q) = ⨍ x in U, dot q (g x) := by
    rw [coarseDualInvMatrix_mulVec_eq a hUL hUb hmax]
    simp only [dot, setAverage_eq, smul_eq_mul]
    rw [integral_finsetSum _ fun i _ => (hgi i).const_mul (q i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
    ring
  -- (2.19): `⨍_U ½ ∇v·a∇v = J(U, 0, q) = μ*(U, q) = ½ q·a*⁻¹(U)q`
  have h19 := hmax.dualityDefect_eq hUb hU0
  rw [dualityDefect_zero_left a hU0 hU hΛ, dualEnergy_eq_coarseDualInvMatrix a hUL hUb]
    at h19
  -- Young's inequality with `a⁻¹`
  have hY : ∀ x, dot q (g x) ≤ (1 / 2 : ℝ) * dot q ((a x)⁻¹.mulVec q) +
      (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) := fun x =>
    (dot_le_inv_young (a.symmetric x) (fun ξ => (a.elliptic x ξ).1) q (g x)).1
  have hai := integrable_dot_inv_mulVec a hU q
  have hgg := (integrable_dot_mulVec a U hg).const_mul (1 / 2 : ℝ)
  have hint : ∫ x in U, dot q (g x) ≤ ∫ x in U, ((1 / 2 : ℝ) * dot q ((a x)⁻¹.mulVec q) +
      (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x))) :=
    integral_mono hqg ((hai.const_mul (1 / 2 : ℝ)).add hgg) hY
  rw [integral_add (hai.const_mul _) hgg, integral_const_mul] at hint
  have hpos : 0 < (volume.real U)⁻¹ := inv_pos.mpr (ENNReal.toReal_pos hU0 hU)
  have hm := mul_le_mul_of_nonneg_left hint hpos.le
  simp only [setAverage_eq, smul_eq_mul] at hX h19 ⊢
  rw [← hX] at hm
  nlinarith

/-- **`q·a*⁻¹(U)q ≤ |q|²`**, Step 3 as printed: `½ q·a*⁻¹(U)q ≤ ½ q·(⨍_U a⁻¹)q ≤ ½|q|²`, the
last step by `a⁻¹ ≤ Id` (`dot_le_inv_young`). -/
theorem dot_coarseDualInvMatrix_le (q : Vec d) :
    dot q ((coarseDualInvMatrix a U).mulVec q) ≤ euclideanSq q := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have := isFiniteMeasure_restrict.mpr hU
  refine (dot_coarseDualInvMatrix_le_setAverage_inv a hUL hUb q).trans ?_
  have hb := integral_mono (integrable_dot_inv_mulVec a hU q) (integrable_const (euclideanSq q))
    fun x => (dot_le_inv_young (a.symmetric x) (fun ξ => (a.elliptic x ξ).1) q 0).2.2
  rw [← setAverage_const hU0 hU (euclideanSq q)]
  simp only [setAverage_eq, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr measureReal_nonneg)

/-- **`Id ≤ a*(U)`**, (2.11): "which gives the desired lower bound for `a*(U)`", from
`a*⁻¹(U) ≤ Id` (`dot_coarseDualInvMatrix_le`) and `a*⁻¹(U) > 0`. -/
theorem le_coarseDualMatrix (p : Vec d) :
    euclideanSq p ≤ dot p ((coarseDualMatrix a U).mulVec p) := by
  have hΛ : 0 < Λ := zero_lt_one.trans_le (one_le_of_coefficientField a)
  set M := coarseDualInvMatrix a U
  set s := (coarseDualMatrix a U).mulVec p
  have hMs : M.mulVec s = p := coarseDualInvMatrix_mulVec_coarseDualMatrix_mulVec a hUL hUb p
  have h0 := inv_mul_le_dot_coarseDualInvMatrix a hUL hUb (p - s)
  have hnn : 0 ≤ Λ⁻¹ * euclideanSq (p - s) :=
    mul_nonneg (inv_nonneg.mpr hΛ.le) (euclideanSq_nonneg _)
  have e : dot (p - s) (M.mulVec (p - s)) = dot p (M.mulVec p) - dot p (M.mulVec s) -
      dot s (M.mulVec p) + dot s (M.mulVec s) := by
    simp only [dot_eq_dotProduct, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    ring
  have hsym := dot_mulVec_comm_of_symm (coarseDualInvMatrix_transpose a hUL hUb) s p
  rw [e, hsym, hMs] at h0
  have hle := dot_coarseDualInvMatrix_le a hUL hUb p
  have hc : dot s p = dot p s := dot_comm' s p
  change dot p p ≤ dot p s
  change dot p (M.mulVec p) ≤ dot p p at hle
  linarith

omit hUL hUb in
/-- **(2.13)**: `a(U)p = -⨍_U a∇v(·, U, p, 0)` for the maximizer `v(·, U, p, 0)` of (2.9), from
Lemma 2.1 (it is minus the minimizer of `μ(U, p)`) and (1.49). -/
theorem coarseMatrix_mulVec_eq (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hne : U.Nonempty)
    {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hmax : IsDefectMaximizer a U p 0 v g) :
    (coarseMatrix a U).mulVec p = fun i => -⨍ x in U, (a x).mulVec (g x) i := by
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  obtain ⟨u, gD, hD⟩ := exists_isDirichletMinimizer a hUb hU0 p
  have hM := (isDualMaximizer_zero a hUo hUb hne).isDefectMaximizer_sub hUb hU0 hD
  have hae := hmax.ae_eq hUb hU0 hM
  funext i
  have hflux := hD.setAverage_flux_eq_of_isBounded hUb hU0 (unitVector i)
  rw [dot_unitVector_left] at hflux
  rw [← hflux]
  have hc : ⨍ x in U, (a x).mulVec (g x) i = ⨍ x in U, -dot (unitVector i) ((a x).mulVec (p + gD x)) := by
    simp only [setAverage_eq, smul_eq_mul]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx, dot_unitVector_left, zero_sub, Matrix.mulVec_neg, Pi.neg_apply]
  rw [hc]
  simp only [setAverage_eq, smul_eq_mul, integral_neg, mul_neg, neg_neg]

end Matrices

/-! ## Subadditivity (2.15) -/

/-- **Subadditivity (2.15)** for a partition of `U`, up to a null set, by pairwise disjoint open
sets: `J(U, p, q) ≤ Σᵢ |Uᵢ|/|U| J(Uᵢ, p, q)`. -/
theorem dualityDefect_le_sum_of_partition [NeZero d] (a : CoefficientField d Λ) {ι : Type*}
    [Fintype ι] {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    {Q : ι → Set (Vec d)} (hQo : ∀ k, IsOpen (Q k))
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hsub : ∀ k, Q k ⊆ U)
    (hcover : volume (U \ ⋃ k, Q k) = 0) (p q : Vec d) :
    dualityDefect a U p q ≤ ∑ k, (volume.real (Q k) / volume.real U) * dualityDefect a (Q k) p q := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  obtain ⟨v, g, hmax⟩ := exists_isDefectMaximizer a hUL hUb p q
  have hint := integrable_defectIntegrand a hU p q hmax.1.1.2.1
  have hae : U =ᵐ[volume] ⋃ k, Q k := by
    refine ae_eq_set.mpr ⟨hcover, ?_⟩
    rw [sdiff_eq_empty.mpr (iUnion_subset hsub), measure_empty]
  have hsplit : ∫ x in U, (-(1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) -
      dot p ((a x).mulVec (g x)) + dot q (g x)) =
      ∑ k, ∫ x in Q k, (-(1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) -
        dot p ((a x).mulVec (g x)) + dot q (g x)) := by
    rw [setIntegral_congr_set hae, integral_iUnion_fintype (fun k => (hQo k).measurableSet) hdisj
      fun k => IntegrableOn.mono_set hint (hsub k)]
  rw [← hmax.2, defectTrialEnergy, setAverage_eq, smul_eq_mul, hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hQ : volume (Q k) ≠ ⊤ := ne_top_of_le_ne_top hU (measure_mono (hsub k))
  rcases eq_or_ne (volume (Q k)) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
    simp [Measure.real, h0]
  · have hle := defectTrialEnergy_le_dualityDefect a (hUb.subset (hsub k)) h0
      (hmax.1.mono (hsub k)) p q
    have hpos : 0 < volume.real (Q k) := ENNReal.toReal_pos h0 hQ
    rw [defectTrialEnergy, setAverage_eq, smul_eq_mul] at hle
    calc (volume.real U)⁻¹ * ∫ x in Q k, (-(1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) -
          dot p ((a x).mulVec (g x)) + dot q (g x))
        = (volume.real (Q k) / volume.real U) * ((volume.real (Q k))⁻¹ *
            ∫ x in Q k, (-(1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) -
              dot p ((a x).mulVec (g x)) + dot q (g x))) := by
          field_simp
      _ ≤ (volume.real (Q k) / volume.real U) * dualityDefect a (Q k) p q :=
          mul_le_mul_of_nonneg_left hle (div_nonneg measureReal_nonneg measureReal_nonneg)

/-! ## Lemma 2.2 -/

/-- **Lemma 2.2 (Basic properties of `J`).** For a bounded Lipschitz domain `U ⊆ ℝ^d`:

* *representation as a quadratic form*: `a*(U)` is symmetric with inverse `a*⁻¹(U)`,
  `Id ≤ a*(U) ≤ a(U) ≤ Λ Id` (2.11), `J(U, p, q) = ½ p·a(U)p + ½ q·a*⁻¹(U)q - p·q` (2.12),
  `a(U)p = -⨍_U a∇v(·, U, p, 0)` (2.13) and `a*⁻¹(U)q = ⨍_U ∇v(·, U, 0, q)` (2.14) for the
  maximizers of (2.9);
* *subadditivity* (2.15): for open, pairwise disjoint `U₁, …, U_N ⊆ U` with `|U \ ⋃ Uᵢ| = 0`,
  `J(U, p, q) ≤ Σᵢ |Uᵢ|/|U| J(Uᵢ, p, q)`;
* *first variation*: the maximizer `v(·, U, p, q)` of (2.9) exists, its gradient is unique up to
  null sets, and the maximizers are exactly the `v ∈ A(U)` with
  `⨍_U ∇w·a∇v = ⨍_U (-p·a∇w + q·∇w)` for every `w ∈ A(U)` (2.16);
* *quadratic response* (2.17): for every `w ∈ A(U)`,
  `⨍_U ½ (∇w - ∇v)·a(∇w - ∇v) = J(U, p, q) - ⨍_U (-½ ∇w·a∇w - p·a∇w + q·∇w)`. -/
theorem lemma_2_2 [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ((coarseDualMatrix a U).transpose = coarseDualMatrix a U ∧
      (coarseDualMatrix a U)⁻¹ = coarseDualInvMatrix a U ∧
      (∀ p : Vec d, euclideanSq p ≤ dot p ((coarseDualMatrix a U).mulVec p) ∧
        dot p ((coarseDualMatrix a U).mulVec p) ≤ dot p ((coarseMatrix a U).mulVec p) ∧
        dot p ((coarseMatrix a U).mulVec p) ≤ Λ * euclideanSq p) ∧
      (∀ p q : Vec d, dualityDefect a U p q = (1 / 2 : ℝ) * dot p ((coarseMatrix a U).mulVec p) +
        (1 / 2 : ℝ) * dot q ((coarseDualInvMatrix a U).mulVec q) - dot p q) ∧
      (∀ (p : Vec d) (v : Vec d → ℝ) (g : Vec d → Vec d), IsDefectMaximizer a U p 0 v g →
        (coarseMatrix a U).mulVec p = fun i => -⨍ x in U, (a x).mulVec (g x) i) ∧
      ∀ (q : Vec d) (v : Vec d → ℝ) (g : Vec d → Vec d), IsDefectMaximizer a U 0 q v g →
        (coarseDualInvMatrix a U).mulVec q = fun i => ⨍ x in U, g x i) ∧
    (∀ (ι : Type) [Fintype ι] (Q : ι → Set (Vec d)), (∀ k, IsOpen (Q k)) →
      Pairwise (Function.onFun Disjoint Q) → (∀ k, Q k ⊆ U) → volume (U \ ⋃ k, Q k) = 0 →
      ∀ p q : Vec d, dualityDefect a U p q ≤
        ∑ k, (volume.real (Q k) / volume.real U) * dualityDefect a (Q k) p q) ∧
    (∀ p q : Vec d, (∃ (v : Vec d → ℝ) (g : Vec d → Vec d), IsDefectMaximizer a U p q v g) ∧
      (∀ (v₁ v₂ : Vec d → ℝ) (g₁ g₂ : Vec d → Vec d), IsDefectMaximizer a U p q v₁ g₁ →
        IsDefectMaximizer a U p q v₂ g₂ → g₁ =ᵐ[volume.restrict U] g₂) ∧
      ∀ (v : Vec d → ℝ) (g : Vec d → Vec d), IsAHarmonic a U v g →
        (IsDefectMaximizer a U p q v g ↔ ∀ (w : Vec d → ℝ) (h : Vec d → Vec d),
          IsAHarmonic a U w h → ⨍ x in U, dot (h x) ((a x).mulVec (g x)) =
            ⨍ x in U, (-dot p ((a x).mulVec (h x)) + dot q (h x)))) ∧
    (∀ (p q : Vec d) (v w : Vec d → ℝ) (g h : Vec d → Vec d), IsDefectMaximizer a U p q v g →
      IsAHarmonic a U w h →
      ⨍ x in U, (1 / 2 : ℝ) * dot (h x - g x) ((a x).mulVec (h x - g x)) =
        dualityDefect a U p q - defectTrialEnergy a U p q h) := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hU
  have hΛ : 0 ≤ Λ := zero_le_one.trans (one_le_of_coefficientField a)
  refine ⟨⟨coarseDualMatrix_transpose a hUL hUb, inv_coarseDualMatrix a hUL hUb,
    fun p => ⟨le_coarseDualMatrix a hUL hUb p,
      coarseDualMatrix_le_coarseMatrix a hUL hUb p,
      (coarseMatrix_bounds a hU0 hU hΛ p).2⟩, dualityDefect_eq_coarseMatrix a hUL hUb,
    fun p v g h => coarseMatrix_mulVec_eq a hUL.1 hUb hUL.2.1.nonempty h,
    fun q v g h => coarseDualInvMatrix_mulVec_eq a hUL hUb h⟩,
    fun ι _ Q hQo hdisj hsub hcover p q =>
      dualityDefect_le_sum_of_partition a hUL hUb hQo hdisj hsub hcover p q,
    fun p q => ⟨exists_isDefectMaximizer a hUL hUb p q,
      fun v₁ v₂ g₁ g₂ h₁ h₂ => h₁.ae_eq hUb hU0 h₂, fun v g hv => ⟨fun hmax w h hw => ?_,
        fun hfv => isDefectMaximizer_of_setIntegral_dot_eq hUL hUb hv fun w h hw => ?_⟩⟩,
    fun p q v w g h hmax hw => hmax.setAverage_sub_eq hUb hU0 hw⟩
  · simp only [setAverage_eq, smul_eq_mul]
    rw [hmax.setIntegral_dot_eq hUb hU0 hw]
  · have h := hfv w h hw
    simp only [setAverage_eq, smul_eq_mul] at h
    exact mul_left_cancel₀ (inv_ne_zero hV.ne') h

/-! ## Bounded open convex nonempty sets

The statements of this section are for bounded open convex nonempty sets, which are bounded
Lipschitz domains (`isLipschitzDomain_of_convex`). -/

section Convex

variable [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)} (hUo : IsOpen U)
  (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
include hUo hUb hUc hne

theorem coarseDualInvMatrix_transpose_convex :
    (coarseDualInvMatrix a U).transpose = coarseDualInvMatrix a U :=
  coarseDualInvMatrix_transpose a (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb

theorem inv_mul_le_dot_coarseDualInvMatrix_convex (q : Vec d) :
    Λ⁻¹ * euclideanSq q ≤ dot q ((coarseDualInvMatrix a U).mulVec q) :=
  inv_mul_le_dot_coarseDualInvMatrix a (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb q

theorem dualityDefect_eq_coarseMatrix_convex (p q : Vec d) :
    dualityDefect a U p q = (1 / 2 : ℝ) * dot p ((coarseMatrix a U).mulVec p) +
      (1 / 2 : ℝ) * dot q ((coarseDualInvMatrix a U).mulVec q) - dot p q :=
  dualityDefect_eq_coarseMatrix a (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb p q

theorem coarseDualInvMatrix_mulVec_eq_convex {q : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hmax : IsDefectMaximizer a U 0 q v g) :
    (coarseDualInvMatrix a U).mulVec q = fun i => ⨍ x in U, g x i :=
  coarseDualInvMatrix_mulVec_eq a (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb hmax

theorem dot_coarseDualInvMatrix_le_convex (q : Vec d) :
    dot q ((coarseDualInvMatrix a U).mulVec q) ≤ euclideanSq q :=
  dot_coarseDualInvMatrix_le a (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb q

/-- **Lemma 2.2** for a bounded open convex nonempty set `U` (the statement of `lemma_2_2` for convex
sets). -/
theorem lemma_2_2_convex :
    ((coarseDualMatrix a U).transpose = coarseDualMatrix a U ∧
      (coarseDualMatrix a U)⁻¹ = coarseDualInvMatrix a U ∧
      (∀ p : Vec d, euclideanSq p ≤ dot p ((coarseDualMatrix a U).mulVec p) ∧
        dot p ((coarseDualMatrix a U).mulVec p) ≤ dot p ((coarseMatrix a U).mulVec p) ∧
        dot p ((coarseMatrix a U).mulVec p) ≤ Λ * euclideanSq p) ∧
      (∀ p q : Vec d, dualityDefect a U p q = (1 / 2 : ℝ) * dot p ((coarseMatrix a U).mulVec p) +
        (1 / 2 : ℝ) * dot q ((coarseDualInvMatrix a U).mulVec q) - dot p q) ∧
      (∀ (p : Vec d) (v : Vec d → ℝ) (g : Vec d → Vec d), IsDefectMaximizer a U p 0 v g →
        (coarseMatrix a U).mulVec p = fun i => -⨍ x in U, (a x).mulVec (g x) i) ∧
      ∀ (q : Vec d) (v : Vec d → ℝ) (g : Vec d → Vec d), IsDefectMaximizer a U 0 q v g →
        (coarseDualInvMatrix a U).mulVec q = fun i => ⨍ x in U, g x i) ∧
    (∀ (ι : Type) [Fintype ι] (Q : ι → Set (Vec d)), (∀ k, IsOpen (Q k)) →
      Pairwise (Function.onFun Disjoint Q) → (∀ k, Q k ⊆ U) → volume (U \ ⋃ k, Q k) = 0 →
      ∀ p q : Vec d, dualityDefect a U p q ≤
        ∑ k, (volume.real (Q k) / volume.real U) * dualityDefect a (Q k) p q) ∧
    (∀ p q : Vec d, (∃ (v : Vec d → ℝ) (g : Vec d → Vec d), IsDefectMaximizer a U p q v g) ∧
      (∀ (v₁ v₂ : Vec d → ℝ) (g₁ g₂ : Vec d → Vec d), IsDefectMaximizer a U p q v₁ g₁ →
        IsDefectMaximizer a U p q v₂ g₂ → g₁ =ᵐ[volume.restrict U] g₂) ∧
      ∀ (v : Vec d → ℝ) (g : Vec d → Vec d), IsAHarmonic a U v g →
        (IsDefectMaximizer a U p q v g ↔ ∀ (w : Vec d → ℝ) (h : Vec d → Vec d),
          IsAHarmonic a U w h → ⨍ x in U, dot (h x) ((a x).mulVec (g x)) =
            ⨍ x in U, (-dot p ((a x).mulVec (h x)) + dot q (h x)))) ∧
    (∀ (p q : Vec d) (v w : Vec d → ℝ) (g h : Vec d → Vec d), IsDefectMaximizer a U p q v g →
      IsAHarmonic a U w h →
      ⨍ x in U, (1 / 2 : ℝ) * dot (h x - g x) ((a x).mulVec (h x - g x)) =
        dualityDefect a U p q - defectTrialEnergy a U p q h) :=
  lemma_2_2 a (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb

end Convex

theorem dualityDefect_le_sum_of_partition_convex [NeZero d] (a : CoefficientField d Λ) {ι : Type*}
    [Fintype ι] {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) (hne : U.Nonempty) {Q : ι → Set (Vec d)} (hQo : ∀ k, IsOpen (Q k))
    (hdisj : Pairwise (Function.onFun Disjoint Q)) (hsub : ∀ k, Q k ⊆ U)
    (hcover : volume (U \ ⋃ k, Q k) = 0) (p q : Vec d) :
    dualityDefect a U p q ≤
      ∑ k, (volume.real (Q k) / volume.real U) * dualityDefect a (Q k) p q :=
  dualityDefect_le_sum_of_partition a (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb hQo hdisj
    hsub hcover p q

end QSH
