import QuantitativeStochasticHomogenization.Ch02.Sec01.Lemma22

/-!
# Lemma 2.7: the matrices `a(U)` and `a*(U)` are controlled by `J(U, p, ā p)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.1, Lemma 2.7, (2.25): there is `C(d, Λ) < ∞` such that, for every symmetric matrix `ā`
with `Id ≤ ā ≤ Λ Id` and every `U`,
`|a(U) - ā| + |a*(U) - ā| ≤ C sup_{p ∈ B₁} J(U, p, ā p)^{1/2}` (`lemma_2_7`), for the Frobenius
norm and a bounded Lipschitz domain `U` (see `lemma_2_1`).

The proof follows the printed proof. By (2.12), for fixed `p` the function `q ↦ J(U, p, q)` is
minimal at `q̂ = a*(U)p` and `J(U, p, q) = ½ p·(a(U) - a*(U))p + ½ (q - q̂)·a*⁻¹(U)(q - q̂)`
(`dualityDefect_eq_completedSquare`), the first term nonnegative by (2.11); with `q = ā p` and
`a*⁻¹(U) ≥ Λ⁻¹` this gives `|(a*(U) - ā)p|² ≤ C J(U, p, ā p)`. The similar argument for `a(U)`:
for fixed `q`, `p ↦ J(U, p, q)` is minimal at `p̂ = a(U)⁻¹q` and
`J(U, p, q) = ½ (p - p̂)·a(U)(p - p̂) + ½ (q·a*⁻¹(U)q - q·a(U)⁻¹q)`
(`dualityDefect_eq_completedSquare_left`), the second term nonnegative by (2.11)
(`dot_inv_coarseMatrix_le`); with `q = ā p` and `a(U) ≤ Λ` this gives
`|(a(U) - ā)p|² ≤ C J(U, p, ā p)` (`euclideanSq_coarseMatrix_sub_le_dualityDefect`). The test
vectors are `p = ¼ e_k ∈ B₁`. The bound uses no property of the matrix in `J(U, p, A p)`
(`frobeniusNorm_sub_add_le_of_dualityDefect_le`); the bounds of `ā` only give the bound of `J`
(`dualityDefect_le_of_bounds`).
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-- **The completed square** in `q`:
`J(U, p, q) = ½ p·(a(U) - a*(U))p + ½ (q - a*(U)p)·a*⁻¹(U)(q - a*(U)p)`. -/
theorem dualityDefect_eq_completedSquare [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (p q : Vec d) :
    dualityDefect a U p q = (1 / 2 : ℝ) * (dot p ((coarseMatrix a U).mulVec p) -
        dot p ((coarseDualMatrix a U).mulVec p)) +
      (1 / 2 : ℝ) * dot (q - (coarseDualMatrix a U).mulVec p)
        ((coarseDualInvMatrix a U).mulVec (q - (coarseDualMatrix a U).mulVec p)) := by
  set M := coarseDualInvMatrix a U
  set B := coarseDualMatrix a U
  have hMB : M.mulVec (B.mulVec p) = p :=
    coarseDualInvMatrix_mulVec_coarseDualMatrix_mulVec a hUL hUb p
  have hMt : M.transpose = M := coarseDualInvMatrix_transpose a hUL hUb
  have h1 : dot (B.mulVec p) (M.mulVec q) = dot q p := by
    rw [dot_mulVec_comm_of_symm hMt, hMB]
  have h2 : dot (B.mulVec p) (M.mulVec (B.mulVec p)) = dot p (B.mulVec p) := by
    rw [hMB, dot_comm']
  have h3 : dot q (M.mulVec (B.mulVec p)) = dot q p := by rw [hMB]
  have e : dot (q - B.mulVec p) (M.mulVec (q - B.mulVec p)) = dot q (M.mulVec q) -
      dot q (M.mulVec (B.mulVec p)) - dot (B.mulVec p) (M.mulVec q) +
        dot (B.mulVec p) (M.mulVec (B.mulVec p)) := by
    simp only [dot_eq_dotProduct, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    ring
  rw [dualityDefect_eq_coarseMatrix a hUL hUb, e, h1, h2, h3, dot_comm' q p]
  ring

/-- `p·(a(U) - a*(U))p ≤ 2 J(U, p, q)`. -/
theorem dot_sub_mulVec_le_dualityDefect [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (p q : Vec d) :
    dot p ((coarseMatrix a U - coarseDualMatrix a U).mulVec p) ≤ 2 * dualityDefect a U p q := by
  have hΛ : 0 < Λ := zero_lt_one.trans_le (one_le_of_coefficientField a)
  have hJ := dualityDefect_eq_completedSquare a hUL hUb p q
  have hq := inv_mul_le_dot_coarseDualInvMatrix a hUL hUb
    (q - (coarseDualMatrix a U).mulVec p)
  have hq0 : 0 ≤ Λ⁻¹ * euclideanSq (q - (coarseDualMatrix a U).mulVec p) :=
    mul_nonneg (inv_nonneg.mpr hΛ.le) (euclideanSq_nonneg _)
  rw [Matrix.sub_mulVec, dot_sub_right_eq]
  linarith

/-- `|q - a*(U)p|² ≤ 2Λ J(U, p, q)`. -/
theorem euclideanSq_sub_le_dualityDefect [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (p q : Vec d) :
    euclideanSq (q - (coarseDualMatrix a U).mulVec p) ≤ 2 * Λ * dualityDefect a U p q := by
  have hΛ : 0 < Λ := zero_lt_one.trans_le (one_le_of_coefficientField a)
  have hJ := dualityDefect_eq_completedSquare a hUL hUb p q
  have hq := inv_mul_le_dot_coarseDualInvMatrix a hUL hUb
    (q - (coarseDualMatrix a U).mulVec p)
  have hd := coarseDualMatrix_le_coarseMatrix a hUL hUb p
  have hL : Λ * (Λ⁻¹ * euclideanSq (q - (coarseDualMatrix a U).mulVec p)) =
      euclideanSq (q - (coarseDualMatrix a U).mulVec p) := by
    field_simp
  nlinarith

/-- `a(U)` is invertible: `|v|² ≤ v·a(U)v` (Lemma 1.1). -/
theorem isUnit_det_coarseMatrix [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤) : IsUnit (coarseMatrix a U).det := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans (one_le_of_coefficientField a)
  refine (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)
  intro x y hxy
  have h := (coarseMatrix_bounds a hU0 hU hΛ (x - y)).1
  rw [Matrix.mulVec_sub, hxy, sub_self] at h
  simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
  exact sub_eq_zero.mp
    (_root_.Homogenization.vecNormSq_eq_zero (le_antisymm h (euclideanSq_nonneg _)))

/-- `a(U) (a(U)⁻¹ q) = q`: the minimizer `p̂ = a(U)⁻¹q` of `p ↦ J(U, p, q)`. -/
theorem coarseMatrix_mulVec_inv_mulVec [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤) (q : Vec d) :
    (coarseMatrix a U).mulVec ((coarseMatrix a U)⁻¹.mulVec q) = q := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_coarseMatrix a hU0 hU),
    Matrix.one_mulVec]

/-- **The completed square in `p`**: `p ↦ J(U, p, q)` is minimal at `p̂ = a(U)⁻¹q`, and
`J(U, p, q) = ½ (p - p̂)·a(U)(p - p̂) + ½ (q·a*⁻¹(U)q - q·a(U)⁻¹q)`, by (2.12). -/
theorem dualityDefect_eq_completedSquare_left [NeZero d] (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) (p q : Vec d) :
    dualityDefect a U p q = (1 / 2 : ℝ) * dot (p - (coarseMatrix a U)⁻¹.mulVec q)
        ((coarseMatrix a U).mulVec (p - (coarseMatrix a U)⁻¹.mulVec q)) +
      (1 / 2 : ℝ) * (dot q ((coarseDualInvMatrix a U).mulVec q) -
        dot q ((coarseMatrix a U)⁻¹.mulVec q)) := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  set A := coarseMatrix a U
  set N := A⁻¹
  have hAN : A.mulVec (N.mulVec q) = q := coarseMatrix_mulVec_inv_mulVec a hU0 hU q
  have hAt : A.transpose = A := coarseMatrix_transpose a hU
  have h1 : dot p (A.mulVec (N.mulVec q)) = dot p q := by rw [hAN]
  have h2 : dot (N.mulVec q) (A.mulVec p) = dot p q := by
    rw [dot_mulVec_comm_of_symm hAt, hAN]
  have h3 : dot (N.mulVec q) (A.mulVec (N.mulVec q)) = dot q (N.mulVec q) := by
    rw [hAN, dot_comm']
  have e : dot (p - N.mulVec q) (A.mulVec (p - N.mulVec q)) = dot p (A.mulVec p) -
      dot p (A.mulVec (N.mulVec q)) - dot (N.mulVec q) (A.mulVec p) +
        dot (N.mulVec q) (A.mulVec (N.mulVec q)) := by
    simp only [dot_eq_dotProduct, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    ring
  rw [dualityDefect_eq_coarseMatrix a hUL hUb, e, h1, h2, h3]
  ring

/-- `q·a(U)⁻¹q ≤ q·a*⁻¹(U)q`, from `a*(U) ≤ a(U)` (2.11): the minimum of `p ↦ J(U, p, q)` is
nonnegative. -/
theorem dot_inv_coarseMatrix_le [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (q : Vec d) :
    dot q ((coarseMatrix a U)⁻¹.mulVec q) ≤ dot q ((coarseDualInvMatrix a U).mulVec q) := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  set A := coarseMatrix a U
  set B := coarseDualMatrix a U
  set M := coarseDualInvMatrix a U
  set x := A⁻¹.mulVec q
  set y := M.mulVec q
  have hAx : A.mulVec x = q := coarseMatrix_mulVec_inv_mulVec a hU0 hU q
  have hBM : B * M = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det_coarseDualInvMatrix a hUL hUb)
  have hBy : B.mulVec y = q := by rw [Matrix.mulVec_mulVec, hBM, Matrix.one_mulVec]
  have hBt : B.transpose = B := coarseDualMatrix_transpose a hUL hUb
  have h0 := le_coarseDualMatrix a hUL hUb (x - y)
  have hxB := coarseDualMatrix_le_coarseMatrix a hUL hUb x
  have hs : dot y (B.mulVec x) = dot x q := by rw [dot_mulVec_comm_of_symm hBt, hBy]
  have e : dot (x - y) (B.mulVec (x - y)) = dot x (B.mulVec x) - dot x (B.mulVec y) -
      dot y (B.mulVec x) + dot y (B.mulVec y) := by
    simp only [dot_eq_dotProduct, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
    ring
  rw [e, hBy, hs] at h0
  rw [hAx] at hxB
  have hn := euclideanSq_nonneg (x - y)
  rw [dot_comm' q x, dot_comm' q y]
  linarith

/-- `|a(U)p - q|² ≤ 2Λ J(U, p, q)`: the first term of the completed square in `p`, with
`a(U) ≤ Λ`. -/
theorem euclideanSq_coarseMatrix_sub_le_dualityDefect [NeZero d] (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) (p q : Vec d) :
    euclideanSq ((coarseMatrix a U).mulVec p - q) ≤ 2 * Λ * dualityDefect a U p q := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hΛ : 0 < Λ := zero_lt_one.trans_le (one_le_of_coefficientField a)
  have hJ := dualityDefect_eq_completedSquare_left a hUL hUb p q
  have hb := dot_inv_coarseMatrix_le a hUL hUb q
  set A := coarseMatrix a U
  set x := p - A⁻¹.mulVec q
  have hAx : A.mulVec x = A.mulVec p - q := by
    rw [Matrix.mulVec_sub, coarseMatrix_mulVec_inv_mulVec a hU0 hU q]
  have hAt : A.transpose = A := coarseMatrix_transpose a hU
  have hA0 : ∀ v : Vec d, 0 ≤ dot v (A.mulVec v) := fun v =>
    (euclideanSq_nonneg v).trans (coarseMatrix_bounds a hU0 hU hΛ.le v).1
  have hcs := sq_dot_mulVec_le hAt hA0 x (A.mulVec x)
  have hΛb := (coarseMatrix_bounds a hU0 hU hΛ.le (A.mulVec x)).2
  have hS : dot (A.mulVec x) (A.mulVec x) = euclideanSq (A.mulVec x) := rfl
  rw [hS] at hcs
  have hT := hA0 x
  have hS0 := euclideanSq_nonneg (A.mulVec x)
  have key : euclideanSq (A.mulVec x) ≤ Λ * dot x (A.mulVec x) := by
    rcases hS0.lt_or_eq with hpos | hzero
    · have h := hcs.trans (mul_le_mul_of_nonneg_right hΛb hT)
      nlinarith
    · rw [← hzero]
      positivity
  rw [← hAx]
  nlinarith

theorem abs_le_of_sq_le {x c : ℝ} (hc : 0 ≤ c) (h : x ^ 2 ≤ c ^ 2) : |x| ≤ c := by
  have := Real.abs_le_sqrt h
  rwa [Real.sqrt_sq hc] at this

theorem euclideanSq_smul_eq (c : ℝ) (v : Vec d) : euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `J(U, p, A p) ≤ ½ Λ + ½ Λ²` for `p ∈ B₁` and a symmetric matrix `A` with `0 ≤ A ≤ Λ Id`. -/
theorem dualityDefect_le_of_bounds [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    {A : Mat d} (hAt : A.transpose = A) (hA0 : ∀ v : Vec d, 0 ≤ dot v (A.mulVec v))
    (hA : ∀ v : Vec d, dot v (A.mulVec v) ≤ Λ * euclideanSq v) {p : Vec d}
    (hp : p ∈ originBall d 1) :
    dualityDefect a U p (A.mulVec p) ≤ (1 / 2 : ℝ) * Λ + (1 / 2 : ℝ) * Λ ^ 2 := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hΛ : 0 < Λ := zero_lt_one.trans_le (one_le_of_coefficientField a)
  have hp1 : euclideanSq p ≤ 1 := euclideanSq_le_one_of_mem_originBall hp
  have hJ := dualityDefect_eq_coarseMatrix a hUL hUb p (A.mulVec p)
  have h1 := (coarseMatrix_bounds a hU0 hU hΛ.le p).2
  have h2 := dot_coarseDualInvMatrix_le a hUL hUb (A.mulVec p)
  have h3 := euclideanSq_mulVec_le_of_dot_le hAt hA0 hA p
  have h4 := hA0 p
  have h5 := mul_le_mul_of_nonneg_left hp1 hΛ.le
  have h6 := mul_le_mul_of_nonneg_left hp1 (sq_nonneg Λ)
  rw [hJ]
  nlinarith

/-- **The matrices `a(U)` and `a*(U)` from `J(U, p, A p)`**, for any matrix `A`: if
`J(U, p, A p) ≤ δ²` for every `p ∈ B₁`, then `|a(U) - A| + |a*(U) - A| ≤ 3 d² √(32 Λ) δ`, for the
Frobenius norm. This is the bound of the proof of Lemma 2.7, which uses no property of `A`. -/
theorem frobeniusNorm_sub_add_le_of_dualityDefect_le [NeZero d] (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (A : Mat d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδJ : ∀ p ∈ originBall d 1, dualityDefect a U p (A.mulVec p) ≤ δ ^ 2) :
    frobeniusNorm (coarseMatrix a U - A) + frobeniusNorm (coarseDualMatrix a U - A) ≤
      3 * (d : ℝ) ^ 2 * Real.sqrt (32 * Λ) * δ := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hΛ : 0 < Λ := zero_lt_one.trans_le (one_le_of_coefficientField a)
  -- the test vectors `¼ e_k`
  have hmem : ∀ k : Fin d, (1 / 4 : ℝ) • unitVector k ∈ originBall d 1 := fun k => by
    simpa using mem_originBall_quarter k k 0 (by simp)
  have hAB : ∀ k : Fin d,
      euclideanSq ((A - coarseDualMatrix a U).mulVec (unitVector k)) ≤ 32 * Λ * δ ^ 2 := fun k => by
    have h := euclideanSq_sub_le_dualityDefect a hUL hUb ((1 / 4 : ℝ) • unitVector k)
      (A.mulVec ((1 / 4 : ℝ) • unitVector k))
    have hδk := hδJ _ (hmem k)
    have hv : A.mulVec ((1 / 4 : ℝ) • unitVector k) -
        (coarseDualMatrix a U).mulVec ((1 / 4 : ℝ) • unitVector k) =
        (1 / 4 : ℝ) • (A - coarseDualMatrix a U).mulVec (unitVector k) := by
      simp only [Matrix.mulVec_smul, Matrix.sub_mulVec, smul_sub]
    rw [hv, euclideanSq_smul_eq] at h
    nlinarith
  -- the entries
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt (32 * Λ) * δ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hc ▸ mul_nonneg (Real.sqrt_nonneg _) hδ0
  have hcsq : c ^ 2 = 32 * Λ * δ ^ 2 := by
    rw [hc, mul_pow, Real.sq_sqrt (by positivity)]
  have hentry1 : ∀ i j : Fin d, |(coarseDualMatrix a U - A) i j| ≤ c := fun i j => by
    refine abs_le_of_sq_le hc0 ?_
    have h := sq_apply_le_euclideanSq ((A - coarseDualMatrix a U).mulVec (unitVector j)) i
    rw [mulVec_unitVector_apply_entry] at h
    have e : (coarseDualMatrix a U - A) i j ^ 2 = (A - coarseDualMatrix a U) i j ^ 2 := by
      simp only [Matrix.sub_apply]
      ring
    rw [e, hcsq]
    exact h.trans (hAB j)
  -- the `a(U)` half: the completed square in `p`, with `q = A p`
  have hAĀ : ∀ k : Fin d,
      euclideanSq ((coarseMatrix a U - A).mulVec (unitVector k)) ≤ 32 * Λ * δ ^ 2 := fun k => by
    have h := euclideanSq_coarseMatrix_sub_le_dualityDefect a hUL hUb
      ((1 / 4 : ℝ) • unitVector k) (A.mulVec ((1 / 4 : ℝ) • unitVector k))
    have hδk := hδJ _ (hmem k)
    have hv : (coarseMatrix a U).mulVec ((1 / 4 : ℝ) • unitVector k) -
        A.mulVec ((1 / 4 : ℝ) • unitVector k) =
        (1 / 4 : ℝ) • (coarseMatrix a U - A).mulVec (unitVector k) := by
      simp only [Matrix.mulVec_smul, Matrix.sub_mulVec, smul_sub]
    rw [hv, euclideanSq_smul_eq] at h
    nlinarith
  have hentry3 : ∀ i j : Fin d, |(coarseMatrix a U - A) i j| ≤ 2 * c := fun i j => by
    refine (abs_le_of_sq_le hc0 ?_).trans (by linarith)
    have h := sq_apply_le_euclideanSq ((coarseMatrix a U - A).mulVec (unitVector j)) i
    rw [mulVec_unitVector_apply_entry] at h
    rw [hcsq]
    exact h.trans (hAĀ j)
  have hsum : ∀ (N : Mat d) (b : ℝ), (∀ i j, |N i j| ≤ b) → frobeniusNorm N ≤ (d : ℝ) ^ 2 * b :=
    fun N b hN => (frobeniusNorm_le_sum_abs N).trans (by
      calc ∑ i, ∑ j, |N i j| ≤ ∑ _i : Fin d, ∑ _j : Fin d, b :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hN i j
        _ = (d : ℝ) ^ 2 * b := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring)
  have hB := hsum _ _ hentry1
  have hĀ := hsum _ _ hentry3
  calc frobeniusNorm (coarseMatrix a U - A) + frobeniusNorm (coarseDualMatrix a U - A)
      ≤ (d : ℝ) ^ 2 * (2 * c) + (d : ℝ) ^ 2 * c := add_le_add hĀ hB
    _ = 3 * (d : ℝ) ^ 2 * Real.sqrt (32 * Λ) * δ := by rw [hc]; ring

/-- **Lemma 2.7.** There is `C(d, Λ) < ∞` such that, for every symmetric matrix `ā` with
`Id ≤ ā ≤ Λ Id` and every bounded Lipschitz domain `U ⊆ ℝ^d`,
`|a(U) - ā| + |a*(U) - ā| ≤ C sup_{p ∈ B₁} J(U, p, ā p)^{1/2}` (2.25), the supremum of a set bounded
above, for the Frobenius norm. -/
theorem lemma_2_7 [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (a : CoefficientField d Λ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
        BddAbove ((fun p => Real.sqrt (dualityDefect a U p (A.mulVec p))) '' originBall d 1) ∧
        frobeniusNorm (coarseMatrix a U - A) + frobeniusNorm (coarseDualMatrix a U - A) ≤
          C * sSup ((fun p => Real.sqrt (dualityDefect a U p (A.mulVec p))) '' originBall d 1) := by
  refine ⟨3 * (d : ℝ) ^ 2 * Real.sqrt (32 * Λ), by positivity,
    fun A hAt hA a U hUL hUb => ?_⟩
  have hU0 : volume U ≠ 0 := (hUL.1.measure_pos volume hUL.2.1.nonempty).ne'
  have hA0 : ∀ v : Vec d, 0 ≤ dot v (A.mulVec v) := fun v =>
    (euclideanSq_nonneg v).trans (hA v).1
  have hJ0 : ∀ p : Vec d, 0 ≤ dualityDefect a U p (A.mulVec p) := fun p => by
    have := dot_le_dirichletEnergy_add_dualEnergy a hUb hU0 p (A.mulVec p)
    unfold dualityDefect
    linarith
  have hbdd :
      BddAbove ((fun p => Real.sqrt (dualityDefect a U p (A.mulVec p))) '' originBall d 1) := by
    refine ⟨Real.sqrt ((1 / 2 : ℝ) * Λ + (1 / 2 : ℝ) * Λ ^ 2), ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact Real.sqrt_le_sqrt
      (dualityDefect_le_of_bounds a hUL hUb hAt hA0 (fun v => (hA v).2) hp)
  refine ⟨hbdd, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = sSup ((fun p => Real.sqrt (dualityDefect a U p (A.mulVec p))) ''
      originBall d 1) := ⟨_, rfl⟩
  rw [← hδ]
  have hδJ : ∀ p ∈ originBall d 1, dualityDefect a U p (A.mulVec p) ≤ δ ^ 2 := fun p hp => by
    have h := le_csSup hbdd ⟨p, hp, rfl⟩
    rw [← hδ] at h
    rw [← Real.sq_sqrt (hJ0 p)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    exact (Real.sqrt_nonneg _).trans (le_csSup hbdd ⟨0, zero_mem_originBall, rfl⟩)
  exact frobeniusNorm_sub_add_le_of_dualityDefect_le a hUL hUb A hδ0 hδJ

/-! ## Bounded open convex nonempty sets

The statements of this file for
bounded open convex nonempty sets, which are bounded Lipschitz domains
(`isLipschitzDomain_of_convex`). -/

section Convex

variable [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)} (hUo : IsOpen U)
  (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
include hUo hUb hUc hne

theorem dualityDefect_eq_completedSquare_convex (p q : Vec d) :
    dualityDefect a U p q = (1 / 2 : ℝ) * (dot p ((coarseMatrix a U).mulVec p) -
        dot p ((coarseDualMatrix a U).mulVec p)) +
      (1 / 2 : ℝ) * dot (q - (coarseDualMatrix a U).mulVec p)
        ((coarseDualInvMatrix a U).mulVec (q - (coarseDualMatrix a U).mulVec p)) :=
  dualityDefect_eq_completedSquare a (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb p q

theorem dualityDefect_le_of_bounds_convex
    {A : Mat d} (hAt : A.transpose = A) (hA0 : ∀ v : Vec d, 0 ≤ dot v (A.mulVec v))
    (hA : ∀ v : Vec d, dot v (A.mulVec v) ≤ Λ * euclideanSq v) {p : Vec d}
    (hp : p ∈ originBall d 1) :
    dualityDefect a U p (A.mulVec p) ≤ (1 / 2 : ℝ) * Λ + (1 / 2 : ℝ) * Λ ^ 2 :=
  dualityDefect_le_of_bounds a (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb hAt hA0 hA hp

theorem frobeniusNorm_sub_add_le_of_dualityDefect_le_convex (A : Mat d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδJ : ∀ p ∈ originBall d 1, dualityDefect a U p (A.mulVec p) ≤ δ ^ 2) :
    frobeniusNorm (coarseMatrix a U - A) + frobeniusNorm (coarseDualMatrix a U - A) ≤
      3 * (d : ℝ) ^ 2 * Real.sqrt (32 * Λ) * δ :=
  frobeniusNorm_sub_add_le_of_dualityDefect_le a (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb A
    hδ0 hδJ

end Convex

/-- **Lemma 2.7** for bounded open convex nonempty sets (the convex case of `lemma_2_7`), with the same constant `C(d, Λ)`. -/
theorem lemma_2_7_convex [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (a : CoefficientField d Λ) (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U →
        Convex ℝ U → U.Nonempty →
        BddAbove ((fun p => Real.sqrt (dualityDefect a U p (A.mulVec p))) '' originBall d 1) ∧
        frobeniusNorm (coarseMatrix a U - A) + frobeniusNorm (coarseDualMatrix a U - A) ≤
          C * sSup ((fun p => Real.sqrt (dualityDefect a U p (A.mulVec p))) '' originBall d 1) := by
  obtain ⟨C, hC, h⟩ := lemma_2_7 (d := d) (Λ := Λ)
  exact ⟨C, hC, fun A hAt hA a U hUo hUb hUc hne =>
    h A hAt hA a U (isLipschitzDomain_of_convex hUo hne hUc hUb) hUb⟩

end QSH
