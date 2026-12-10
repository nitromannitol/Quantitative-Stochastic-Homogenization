import QuantitativeStochasticHomogenization.Ch09.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatPathwiseBoundProof

/-!
# The heat kernel `P̄` of `ā`, (8.45): the calculus used in Chapter 9

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
(8.45)–(8.46) (AKM.txt 19869–19881) and the facts on `P̄` used in the proofs of Lemma 9.8
(AKM.txt 22376–22414), Lemma 9.14, (9.66) and (9.70) (AKM.txt 23104–23270), and Lemmas 9.17 and
9.18 (AKM.txt 23396–23643). Each is a "direct computation" on a Gaussian.

`P̄(t, x) = (4πt)^{-d/2} (det A)^{-1/2} exp(-x·A⁻¹x/(4t))` (`homogenizedHeatKernel A t x`) for a
symmetric matrix `A` with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²` (`HomogenizedMatrixBounds A Λ`; `A = ā`,
`homogenizedMatrix_symmetric_elliptic`). Proved here:

* the eigenframe of `A` (`exists_inverse_eigenframe`) and `P̄` as a product of one-dimensional
  kernels in it (`homogenizedHeatKernel_eq_anisoKernel`);
* the derivatives: `∇P̄ = -P̄ A⁻¹x/(2t)`, `∂_i∂_jP̄ = P̄((A⁻¹x)_i(A⁻¹x)_j/(4t²) - (A⁻¹)_{ij}/(2t))`,
  `∂ₜP̄ = P̄(-d/(2t) + x·A⁻¹x/(4t²))`, `∂ₜ∂_iP̄`, and the heat equation (8.46)
  `∂ₜP̄ = ∇·A∇P̄` (`hasDerivAt_homogenizedHeatKernel_heat`);
* the Gaussian bounds, for every `α ∈ (0, Λ⁻¹)`, of `P̄`, `√t|∇P̄|`, `t|∇²P̄|`, `t|∂ₜP̄|` and
  `t^{3/2}|∂ₜ∂_iP̄|` by `C(α, d, Λ) t^{-d/2} exp(-α|x|²/(4t))`;
* `∫P̄ = 1`, `∫ x_k P̄ = 0`, `∫ x_j ∂_iP̄ = -δ_{ij}`, the identities (9.60)–(9.61) for `Q`, and the
  semigroup property `∫ P̄(s, x − y) P̄(t, y − z) dy = P̄(s + t, x − z)`.
-/

open MeasureTheory Set Filter
open scoped Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The eigenframe of `A` -/

/-- `Q x · Q y = x · y` for orthogonal `Q`. -/
private theorem dot_mulVec_of_orthogonal {Q : Mat d} (hQ : Q.transpose * Q = 1) (x y : Vec d) :
    dot (Q *ᵥ x) (Q *ᵥ y) = dot x y := by
  unfold dot
  change (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hQ,
    Matrix.vecMul_one]

/-- **The eigenframe of `A`**: an orthogonal `Q` and `1 ≤ λ_k ≤ Λ` with `det A = ∏ λ_k` and
`(Q A⁻¹ v)_k = (Q v)_k / λ_k`. -/
theorem exists_inverse_eigenframe {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) :
    ∃ (Q : Mat d) (lam : Fin d → ℝ), Q.transpose * Q = 1 ∧ (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) ∧
      A.det = ∏ k, lam k ∧ ∀ v, Q *ᵥ (A⁻¹ *ᵥ v) = fun k => (Q *ᵥ v) k / lam k := by
  obtain ⟨Q, lam, hQ, hQA, hlam⟩ := exists_eigenframe hsymm hA
  have hQA' : Q * A = Matrix.diagonal lam * Q := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hQA v]
    funext m
    rw [Matrix.mulVec_diagonal]
  have hdetQ : Q.det ≠ 0 := by
    intro h
    have h1 := congrArg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, h, mul_zero] at h1
    exact zero_ne_one h1
  have hdet : A.det = ∏ k, lam k := by
    have h := congrArg Matrix.det hQA'
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (∏ k, lam k)] at h
    exact mul_left_cancel₀ hdetQ h
  have hdet0 : IsUnit A.det := by
    rw [hdet, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => by linarith [(hlam k).1]
  refine ⟨Q, lam, hQ, hlam, hdet, fun v => ?_⟩
  have hv : A *ᵥ (A⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet0, Matrix.one_mulVec]
  funext k
  have h := congrFun (hQA (A⁻¹ *ᵥ v)) k
  rw [hv] at h
  rw [h, mul_div_cancel_left₀ _ (by linarith [(hlam k).1] : lam k ≠ 0)]

/-- `x·A⁻¹x = ∑_k (Q x)_k² / λ_k` in the eigenframe. -/
theorem dot_inv_mulVec_eq {A Q : Mat d} {lam : Fin d → ℝ} (hQ : Q.transpose * Q = 1)
    (hinv : ∀ v, Q *ᵥ (A⁻¹ *ᵥ v) = fun k => (Q *ᵥ v) k / lam k) (x : Vec d) :
    dot x (A⁻¹ *ᵥ x) = ∑ k, (Q *ᵥ x) k ^ 2 / lam k := by
  rw [← dot_mulVec_of_orthogonal hQ, hinv]
  unfold dot
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **`P̄` in the eigenframe**: `P̄(t, x) = ∏_k Φ₁(tλ_k, (Q x)_k)`. -/
theorem homogenizedHeatKernel_eq_anisoKernel {A Q : Mat d} {lam : Fin d → ℝ}
    (hQ : Q.transpose * Q = 1) (hlam : ∀ k, 0 < lam k) (hdet : A.det = ∏ k, lam k)
    (hinv : ∀ v, Q *ᵥ (A⁻¹ *ᵥ v) = fun k => (Q *ᵥ v) k / lam k) {t : ℝ} (ht : 0 < t)
    (x : Vec d) :
    homogenizedHeatKernel A t x = anisoKernel (fun k => t * lam k) 0 (Q *ᵥ x) := by
  simp only [anisoKernel, prodFun, Pi.zero_apply, heatKernel1D_zero, heatKernel1]
  rw [homogenizedHeatKernel, dot_inv_mulVec_eq hQ hinv, hdet, Finset.prod_mul_distrib]
  congr 1
  · rw [show -(d : ℝ) / 2 = (-(1 : ℝ) / 2) * (d : ℝ) by ring, Real.rpow_mul (by positivity),
      Real.rpow_natCast, ← Fin.prod_const d ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2)),
      ← Real.finsetProd_rpow _ _ (fun k _ => (hlam k).le), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [show 4 * Real.pi * (t * lam k) = (4 * Real.pi * t) * lam k by ring,
      Real.mul_rpow (by positivity) (hlam k).le, show -(1 / 2 : ℝ) = -(1 : ℝ) / 2 by ring]
  · rw [← Real.exp_sum]
    congr 1
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := hlam k
    field_simp

/-! ## Derivatives -/

/-- The coordinate derivative is the derivative along the coordinate line. -/
theorem coordinateDerivative_eq_of_hasDerivAt_line {f : Vec d → ℝ} {x : Vec d} {i : Fin d}
    {D : ℝ} (hf : DifferentiableAt ℝ f x)
    (h : HasDerivAt (fun s : ℝ => f (x + s • unitVector i)) D 0) :
    coordinateDerivative i f x = D := by
  have hl : HasDerivAt (fun s : ℝ => x + s • unitVector i) (unitVector i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector i)).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • unitVector i) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℝ) hl).unique h

/-- The derivative of `(B γ(r))_a` along a path. -/
theorem hasDerivAt_mulVec_apply (B : Mat d) {γ : ℝ → Vec d} {v : Vec d} {s : ℝ}
    (hγ : HasDerivAt γ v s) (a : Fin d) :
    HasDerivAt (fun r => (B *ᵥ γ r) a) ((B *ᵥ v) a) s := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun b _ => ((hasDerivAt_pi.1 hγ) b).const_mul (B a b)

/-- The derivative of the quadratic form `γ(r)·Bγ(r)` along a path. -/
theorem hasDerivAt_dot_mulVec (B : Mat d) {γ : ℝ → Vec d} {v : Vec d} {s : ℝ}
    (hγ : HasDerivAt γ v s) :
    HasDerivAt (fun r => dot (γ r) (B *ᵥ γ r)) (dot v (B *ᵥ γ s) + dot (γ s) (B *ᵥ v)) s := by
  unfold dot
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    ((hasDerivAt_pi.1 hγ) a).mul (hasDerivAt_mulVec_apply B hγ a)
  convert h using 1
  rw [← Finset.sum_add_distrib]

private theorem dot_mulVec_unitVector (B : Mat d) (x : Vec d) (i : Fin d) :
    dot x (B *ᵥ unitVector i) = (B.transpose *ᵥ x) i := by
  simp [dot, unitVector, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply,
    mul_comm]

private theorem mulVec_unitVector_apply (B : Mat d) (i j : Fin d) : (B *ᵥ unitVector i) j = B j i := by
  simp [unitVector, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- `A⁻¹` is symmetric. -/
private theorem transpose_inv_of_symm {A : Mat d} (hsymm : A.transpose = A) :
    (A⁻¹).transpose = A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hsymm]

theorem contDiff_homogenizedHeatKernel (A : Mat d) (t : ℝ) :
    ContDiff ℝ ⊤ (homogenizedHeatKernel A t) := by
  unfold homogenizedHeatKernel dot
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- `P̄` along a coordinate line. -/
theorem hasDerivAt_homogenizedHeatKernel_line {A : Mat d} (hsymm : A.transpose = A) (t : ℝ)
    (x : Vec d) (i : Fin d) :
    HasDerivAt (fun s : ℝ => homogenizedHeatKernel A t (x + s • unitVector i))
      (homogenizedHeatKernel A t x * (-((A⁻¹ *ᵥ x) i) / (2 * t))) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • unitVector i) (unitVector i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector i)).const_add x
  have hq := hasDerivAt_dot_mulVec A⁻¹ hl
  have h := ((hq.fun_neg.div_const (4 * t)).exp).const_mul
    ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)))
  unfold homogenizedHeatKernel
  convert h using 1
  simp only [zero_smul, add_zero, dot_unitVector_left, dot_mulVec_unitVector,
    transpose_inv_of_symm hsymm]
  ring

/-- **`∂_iP̄(t, x) = -P̄(t, x) (A⁻¹x)_i/(2t)`**. -/
theorem coordinateDerivative_homogenizedHeatKernel {A : Mat d} (hsymm : A.transpose = A)
    (t : ℝ) (x : Vec d) (i : Fin d) :
    coordinateDerivative i (homogenizedHeatKernel A t) x =
      homogenizedHeatKernel A t x * (-((A⁻¹ *ᵥ x) i) / (2 * t)) :=
  coordinateDerivative_eq_of_hasDerivAt_line
    ((contDiff_homogenizedHeatKernel A t).differentiable (by simp) x)
    (hasDerivAt_homogenizedHeatKernel_line hsymm t x i)

/-- **`∂_i∂_jP̄ = P̄((A⁻¹x)_i(A⁻¹x)_j/(4t²) - (A⁻¹)_{ij}/(2t))`**. -/
theorem coordinateDerivative_two_homogenizedHeatKernel {A : Mat d} (hsymm : A.transpose = A)
    (t : ℝ) (x : Vec d) (i j : Fin d) :
    coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) x =
      homogenizedHeatKernel A t x *
        ((A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j / (4 * t ^ 2) - A⁻¹ i j / (2 * t)) := by
  have hfun : coordinateDerivative j (homogenizedHeatKernel A t) =
      fun y => homogenizedHeatKernel A t y * (-((A⁻¹ *ᵥ y) j) / (2 * t)) :=
    funext fun y => coordinateDerivative_homogenizedHeatKernel hsymm t y j
  rw [hfun]
  have hdiff : DifferentiableAt ℝ
      (fun y => homogenizedHeatKernel A t y * (-((A⁻¹ *ᵥ y) j) / (2 * t))) x := by
    have h1 := (contDiff_homogenizedHeatKernel A t).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (fun y : Vec d => -((A⁻¹ *ᵥ y) j) / (2 * t)) x := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact h1.mul h2
  refine coordinateDerivative_eq_of_hasDerivAt_line hdiff ?_
  have hl : HasDerivAt (fun s : ℝ => x + s • unitVector i) (unitVector i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector i)).const_add x
  have hL := ((hasDerivAt_mulVec_apply A⁻¹ hl j).fun_neg.div_const (2 * t))
  have h := (hasDerivAt_homogenizedHeatKernel_line hsymm t x i).mul hL
  convert h using 1
  simp only [zero_smul, add_zero, mulVec_unitVector_apply]
  have hji : A⁻¹ j i = A⁻¹ i j := by
    rw [← Matrix.transpose_apply (A⁻¹) i j, transpose_inv_of_symm hsymm]
  rw [hji]
  ring

/-- **`∂ₜP̄(t, x) = P̄(t, x)(-d/(2t) + x·A⁻¹x/(4t²))`**. -/
theorem hasDerivAt_homogenizedHeatKernel_time (A : Mat d) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    HasDerivAt (fun τ => homogenizedHeatKernel A τ x)
      (homogenizedHeatKernel A t x * (-(d : ℝ) / (2 * t) + dot x (A⁻¹ *ᵥ x) / (4 * t ^ 2))) t := by
  have h4 : (4 * Real.pi * t) ≠ 0 := by positivity
  have hpow := ((hasDerivAt_id t).const_mul (4 * Real.pi)).rpow_const (p := -(d : ℝ) / 2)
    (Or.inl (by simpa using h4))
  have hexp := ((hasDerivAt_inv ht.ne').const_mul (-(dot x (A⁻¹ *ᵥ x)) / 4)).exp
  have h := (hpow.mul_const (A.det ^ (-(1 / 2 : ℝ)))).mul hexp
  unfold homogenizedHeatKernel
  convert h using 1
  · funext τ
    simp only [id]
    congr 2
    rw [div_mul_eq_mul_div, mul_comm 4 τ, ← div_div, div_eq_mul_inv]
    ring
  · simp only [id, mul_one]
    rw [Real.rpow_sub_one h4]
    have hexpeq : Real.exp (-dot x (A⁻¹ *ᵥ x) / (4 * t)) =
        Real.exp (-dot x (A⁻¹ *ᵥ x) / 4 * t⁻¹) := by
      congr 1
      field_simp
    rw [hexpeq]
    field_simp

/-- `∂_iP̄ (t, x)` as a function of `t`. -/
theorem coordinateDerivative_homogenizedHeatKernel_fun {A : Mat d} (hsymm : A.transpose = A)
    (x : Vec d) (i : Fin d) :
    (fun τ => coordinateDerivative i (homogenizedHeatKernel A τ) x) =
      fun τ => homogenizedHeatKernel A τ x * (-((A⁻¹ *ᵥ x) i) / (2 * τ)) :=
  funext fun τ => coordinateDerivative_homogenizedHeatKernel hsymm τ x i

/-- **`∂ₜ∂_iP̄`**: `∂ₜ(-P̄ (A⁻¹x)_i/(2t)) = ∂ₜP̄ · (-(A⁻¹x)_i/(2t)) + P̄ (A⁻¹x)_i/(2t²)`. -/
theorem hasDerivAt_coordinateDerivative_homogenizedHeatKernel_time {A : Mat d}
    (hsymm : A.transpose = A) {t : ℝ} (ht : 0 < t) (x : Vec d) (i : Fin d) :
    HasDerivAt (fun τ => coordinateDerivative i (homogenizedHeatKernel A τ) x)
      (homogenizedHeatKernel A t x * (-(d : ℝ) / (2 * t) + dot x (A⁻¹ *ᵥ x) / (4 * t ^ 2)) *
          (-((A⁻¹ *ᵥ x) i) / (2 * t)) +
        homogenizedHeatKernel A t x * ((A⁻¹ *ᵥ x) i / (2 * t ^ 2))) t := by
  rw [coordinateDerivative_homogenizedHeatKernel_fun hsymm x i]
  have hinv : HasDerivAt (fun τ : ℝ => -((A⁻¹ *ᵥ x) i) / (2 * τ))
      ((A⁻¹ *ᵥ x) i / (2 * t ^ 2)) t := by
    have h := (hasDerivAt_inv ht.ne').const_mul (-((A⁻¹ *ᵥ x) i) / 2)
    convert h using 1
    · funext τ
      rw [div_mul_eq_mul_div, mul_comm 2 τ, ← div_div, div_eq_mul_inv]
      ring
    · field_simp
  exact (hasDerivAt_homogenizedHeatKernel_time A ht x).mul hinv

/-- `∑_{i,j} A_{ij} (A⁻¹)_{ij} = d` for symmetric `A`. -/
theorem sum_mul_inv_apply_eq {A : Mat d} (hsymm : A.transpose = A) (hdet : IsUnit A.det) :
    ∑ i, ∑ j, A i j * A⁻¹ i j = d := by
  have h : ∀ i j, A⁻¹ i j = A⁻¹ j i := fun i j => by
    rw [← Matrix.transpose_apply (A⁻¹) j i, transpose_inv_of_symm hsymm]
  have htr := congrArg Matrix.trace (Matrix.mul_nonsing_inv A hdet)
  rw [Matrix.trace_one, Fintype.card_fin] at htr
  rw [← htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, h]

/-- `∑_{i,j} A_{ij} (A⁻¹x)_i (A⁻¹x)_j = x·A⁻¹x`. -/
theorem sum_mul_inv_mulVec_eq {A : Mat d} (hdet : IsUnit A.det)
    (x : Vec d) :
    ∑ i, ∑ j, A i j * ((A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j) = dot x (A⁻¹ *ᵥ x) := by
  have hv : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h : dot x (A⁻¹ *ᵥ x) = dot (A *ᵥ (A⁻¹ *ᵥ x)) (A⁻¹ *ᵥ x) := by rw [hv]
  rw [h]
  generalize A⁻¹ *ᵥ x = w
  simp only [dot, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **The heat equation (8.46)**, AKM.txt 19877–19881: `∂ₜP̄ − ∇·A∇P̄ = 0` in `(0, ∞) × ℝ^d`,
in the form `∂ₜP̄(t, x) = ∑_{i,j} A_{ij} ∂_i∂_jP̄(t, x)`. -/
theorem hasDerivAt_homogenizedHeatKernel_heat {A : Mat d} (hsymm : A.transpose = A)
    (hdet : IsUnit A.det) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    HasDerivAt (fun τ => homogenizedHeatKernel A τ x)
      (∑ i, ∑ j, A i j *
        coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) x) t := by
  convert hasDerivAt_homogenizedHeatKernel_time A ht x using 1
  simp only [coordinateDerivative_two_homogenizedHeatKernel hsymm]
  have e : ∀ i j, A i j * (homogenizedHeatKernel A t x *
      ((A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j / (4 * t ^ 2) - A⁻¹ i j / (2 * t))) =
      homogenizedHeatKernel A t x / (4 * t ^ 2) * (A i j * ((A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j)) -
        homogenizedHeatKernel A t x / (2 * t) * (A i j * A⁻¹ i j) := fun i j => by ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_mul_inv_mulVec_eq hdet,
    sum_mul_inv_apply_eq hsymm hdet]
  ring

/-! ## Gaussian bounds -/

/-- `|v|² ≥ 0` for the coordinate sum of squares `euclideanSq`. -/
theorem euclideanSq_nonneg_hk (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- One coordinate squared is at most `euclideanSq`. -/
theorem sq_apply_le_euclideanSq_hk (v : Vec d) (i : Fin d) : v i ^ 2 ≤ euclideanSq v := by
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- `euclideanNorm v ^ 2 = euclideanSq v`. -/
theorem euclideanNorm_sq_hk (v : Vec d) : euclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (euclideanSq_nonneg_hk v)

/-- **The frame bounds**: `|x|²/Λ ≤ x·A⁻¹x ≤ |x|²` and `|A⁻¹x|² ≤ |x|²`. -/
theorem homogenizedKernel_frame_bounds {A Q : Mat d} {lam : Fin d → ℝ} {Λ : ℝ}
    (hQ : Q.transpose * Q = 1) (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ)
    (hinv : ∀ v, Q *ᵥ (A⁻¹ *ᵥ v) = fun k => (Q *ᵥ v) k / lam k) (x : Vec d) :
    euclideanSq x / Λ ≤ dot x (A⁻¹ *ᵥ x) ∧ dot x (A⁻¹ *ᵥ x) ≤ euclideanSq x ∧
      euclideanSq (A⁻¹ *ᵥ x) ≤ euclideanSq x := by
  have hsx : euclideanSq x = ∑ k, (Q *ᵥ x) k ^ 2 := by
    rw [← euclideanSq_mulVec_of_orthogonal hQ x]
    unfold euclideanSq dot
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  have hpos : ∀ k, 0 < lam k := fun k => by linarith [(hlam k).1]
  refine ⟨?_, ?_, ?_⟩
  · rw [dot_inv_mulVec_eq hQ hinv, hsx, Finset.sum_div]
    exact Finset.sum_le_sum fun k _ =>
      div_le_div_of_nonneg_left (sq_nonneg _) (hpos k) (hlam k).2
  · rw [dot_inv_mulVec_eq hQ hinv, hsx]
    exact Finset.sum_le_sum fun k _ => div_le_self (sq_nonneg _) (hlam k).1
  · rw [← euclideanSq_mulVec_of_orthogonal hQ (A⁻¹ *ᵥ x), hinv, hsx]
    unfold euclideanSq dot
    refine Finset.sum_le_sum fun k _ => ?_
    rw [div_mul_div_comm, ← sq, ← sq]
    exact div_le_self (sq_nonneg _) (one_le_pow₀ (hlam k).1)

/-- `|(A⁻¹x)_i| ≤ |x|`. -/
theorem abs_inv_mulVec_apply_le {A Q : Mat d} {lam : Fin d → ℝ} {Λ : ℝ}
    (hQ : Q.transpose * Q = 1) (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ)
    (hinv : ∀ v, Q *ᵥ (A⁻¹ *ᵥ v) = fun k => (Q *ᵥ v) k / lam k) (x : Vec d) (i : Fin d) :
    |(A⁻¹ *ᵥ x) i| ≤ euclideanNorm x :=
  Real.abs_le_sqrt ((sq_apply_le_euclideanSq_hk _ i).trans
    (homogenizedKernel_frame_bounds hQ hlam hinv x).2.2)

/-- `|(A⁻¹)_{ij}| ≤ 1`. -/
theorem abs_inv_apply_le_one {A Q : Mat d} {lam : Fin d → ℝ} {Λ : ℝ}
    (hQ : Q.transpose * Q = 1) (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ)
    (hinv : ∀ v, Q *ᵥ (A⁻¹ *ᵥ v) = fun k => (Q *ᵥ v) k / lam k) (i j : Fin d) :
    |A⁻¹ i j| ≤ 1 := by
  have h := abs_inv_mulVec_apply_le hQ hlam hinv (unitVector j) i
  rw [mulVec_unitVector_apply] at h
  refine h.trans (le_of_eq ?_)
  have : euclideanSq (unitVector j : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [euclideanNorm, this, Real.sqrt_one]

theorem one_le_det_of_frame {A : Mat d} {lam : Fin d → ℝ} {Λ : ℝ}
    (hlam : ∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) (hdet : A.det = ∏ k, lam k) : 1 ≤ A.det := by
  rw [hdet]
  exact Finset.one_le_prod₀ fun k _ => (hlam k).1

theorem homogenizedHeatKernel_nonneg {A : Mat d} (hdet : 0 ≤ A.det) {t : ℝ} (ht : 0 < t)
    (x : Vec d) : 0 ≤ homogenizedHeatKernel A t x := by
  unfold homogenizedHeatKernel
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hdet _))
    (Real.exp_pos _).le

/-- `r^m e^{-εr} ≤ m!/ε^m`. -/
theorem pow_mul_exp_neg_le (m : ℕ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    r ^ m * Real.exp (-(ε * r)) ≤ m.factorial / ε ^ m := by
  have h := Real.pow_div_factorial_le_exp (ε * r) (mul_nonneg hε.le hr) m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [le_div_iff₀ (by positivity)]
  calc r ^ m * Real.exp (-(ε * r)) * ε ^ m = (ε ^ m * r ^ m) * Real.exp (-(ε * r)) := by ring
    _ ≤ (Real.exp (ε * r) * m.factorial) * Real.exp (-(ε * r)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = m.factorial := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mul_one]

/-- **The Gaussian bound with a polynomial weight**: for `α ∈ (0, Λ⁻¹)` and `m ∈ ℕ`,
`(|x|²/t)^m P̄(t, x) ≤ C t^{-d/2} exp(-α|x|²/(4t))`. -/
theorem exists_pow_mul_homogenizedHeatKernel_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (m : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      (euclideanSq x / t) ^ m * homogenizedHeatKernel A t x ≤
        C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hΛ : 0 < Λ := inv_pos.mp (hα.1.trans hα.2)
  set ε := (Λ⁻¹ - α) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith [hα.2]
  refine ⟨(4 * Real.pi) ^ (-(d : ℝ) / 2) * (m.factorial / ε ^ m), by positivity, fun t ht x => ?_⟩
  have hdet1 := one_le_det_of_frame hlam hdet
  have hr0 : 0 ≤ euclideanSq x / t := div_nonneg (euclideanSq_nonneg_hk x) ht.le
  have hP : homogenizedHeatKernel A t x ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
      (Real.exp (-α * euclideanSq x / (4 * t)) * Real.exp (-(ε * (euclideanSq x / t)))) := by
    unfold homogenizedHeatKernel
    have hd1 : A.det ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hdet1 (by norm_num)
    have hq := (homogenizedKernel_frame_bounds hQ hlam hinv x).1
    rw [← Real.exp_add, Real.mul_rpow (by positivity) ht.le]
    have he : -α * euclideanSq x / (4 * t) + -(ε * (euclideanSq x / t)) =
        -(euclideanSq x / Λ) / (4 * t) := by
      rw [hε]
      field_simp
      ring
    rw [he]
    calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) *
          Real.exp (-dot x (A⁻¹ *ᵥ x) / (4 * t))
        ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * 1 *
          Real.exp (-dot x (A⁻¹ *ᵥ x) / (4 * t)) := by gcongr
      _ ≤ _ := by
          rw [mul_one]
          gcongr
  calc (euclideanSq x / t) ^ m * homogenizedHeatKernel A t x
      ≤ (euclideanSq x / t) ^ m * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
          (Real.exp (-α * euclideanSq x / (4 * t)) *
            Real.exp (-(ε * (euclideanSq x / t))))) :=
        mul_le_mul_of_nonneg_left hP (pow_nonneg hr0 m)
    _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq x / (4 * t)) *
          ((euclideanSq x / t) ^ m * Real.exp (-(ε * (euclideanSq x / t)))) := by ring
    _ ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq x / (4 * t)) * (m.factorial / ε ^ m) :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le m hε0 hr0) (by positivity)
    _ = _ := by ring

/-- **The Gaussian bound with a quadratic weight**: `P̄(t, x)(c₀ + c₁r + c₂r²)`, `r = |x|²/t`. -/
theorem exists_poly_mul_homogenizedHeatKernel_le {A : Mat d} (hsymm : A.transpose = A)
    {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹)
    {c₀ c₁ c₂ : ℝ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      homogenizedHeatKernel A t x *
          (c₀ + c₁ * (euclideanSq x / t) + c₂ * (euclideanSq x / t) ^ 2) ≤
        C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)) := by
  obtain ⟨K₀, hK₀, hb₀⟩ := exists_pow_mul_homogenizedHeatKernel_le hsymm hA 0 hα
  obtain ⟨K₁, hK₁, hb₁⟩ := exists_pow_mul_homogenizedHeatKernel_le hsymm hA 1 hα
  obtain ⟨K₂, hK₂, hb₂⟩ := exists_pow_mul_homogenizedHeatKernel_le hsymm hA 2 hα
  refine ⟨c₀ * K₀ + c₁ * K₁ + c₂ * K₂, by positivity, fun t ht x => ?_⟩
  have e0 := hb₀ t ht x
  have e1 := hb₁ t ht x
  have e2 := hb₂ t ht x
  rw [pow_zero, one_mul] at e0
  rw [pow_one] at e1
  have hE : 0 ≤ t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)) := by positivity
  calc homogenizedHeatKernel A t x *
        (c₀ + c₁ * (euclideanSq x / t) + c₂ * (euclideanSq x / t) ^ 2)
      = c₀ * homogenizedHeatKernel A t x +
          c₁ * ((euclideanSq x / t) * homogenizedHeatKernel A t x) +
          c₂ * ((euclideanSq x / t) ^ 2 * homogenizedHeatKernel A t x) := by ring
    _ ≤ c₀ * (K₀ * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t))) +
          c₁ * (K₁ * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t))) +
          c₂ * (K₂ * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t))) := by
        gcongr
    _ = _ := by ring

/-! ## The derivative bounds -/

private theorem euclideanNorm_smul_hk (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  have h : ∑ i, (c • v) i * (c • v) i = c ^ 2 * ∑ i, v i * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- `∇P̄(t, x) = -P̄(t, x) A⁻¹x/(2t)`. -/
theorem gradient_homogenizedHeatKernel {A : Mat d} (hsymm : A.transpose = A) (t : ℝ)
    (x : Vec d) :
    gradient (homogenizedHeatKernel A t) x =
      (-(homogenizedHeatKernel A t x) / (2 * t)) • (A⁻¹ *ᵥ x) := by
  funext i
  simp only [gradient, Pi.smul_apply, smul_eq_mul]
  rw [coordinateDerivative_homogenizedHeatKernel hsymm]
  ring

/-- The Frobenius norm of a Hessian with entries bounded by `M`. -/
theorem hessianNorm_le_of_abs_le {f : Vec d → ℝ} {x : Vec d} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j, |coordinateDerivative i (coordinateDerivative j f) x| ≤ M) :
    hessianNorm f x ≤ d * M := by
  unfold hessianNorm
  rw [show (d : ℝ) * M = Real.sqrt (((d : ℝ) * M) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ∑ j : Fin d, coordinateDerivative i (coordinateDerivative j f) x ^ 2
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, M ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
    _ = ((d : ℝ) * M) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **`P̄(t, x) ≤ C t^{-d/2} exp(-α|x|²/(4t))`** for `α ∈ (0, Λ⁻¹)`. -/
theorem exists_homogenizedHeatKernel_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      homogenizedHeatKernel A t x ≤
        C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)) := by
  obtain ⟨C, hC, hb⟩ := exists_pow_mul_homogenizedHeatKernel_le hsymm hA 0 hα
  exact ⟨C, hC, fun t ht x => by simpa using hb t ht x⟩

/-- **`√t |∇P̄(t, x)| ≤ C t^{-d/2} exp(-α|x|²/(4t))`** for `α ∈ (0, Λ⁻¹)`. -/
theorem exists_gradient_homogenizedHeatKernel_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      Real.sqrt t * euclideanNorm (gradient (homogenizedHeatKernel A t) x) ≤
        C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  obtain ⟨C, hC, hb⟩ := exists_poly_mul_homogenizedHeatKernel_le hsymm hA hα
    (c₀ := 1 / 4) (c₁ := 1 / 4) (c₂ := 0) (by norm_num) (by norm_num) le_rfl
  refine ⟨C, hC, fun t ht x => le_trans ?_ (hb t ht x)⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  have hp := homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht x
  have hv : euclideanNorm (A⁻¹ *ᵥ x) ≤ euclideanNorm x :=
    Real.sqrt_le_sqrt (homogenizedKernel_frame_bounds hQ hlam hinv x).2.2
  rw [gradient_homogenizedHeatKernel hsymm, euclideanNorm_smul_hk, Real.sqrt_sq hs.le,
    ← euclideanNorm_sq_hk x, abs_div, abs_neg, abs_of_nonneg hp,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
  set p := homogenizedHeatKernel A (s ^ 2) x
  set n := euclideanNorm x
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  calc s * (p / (2 * s ^ 2) * euclideanNorm (A⁻¹ *ᵥ x)) ≤ s * (p / (2 * s ^ 2) * n) := by
        gcongr
    _ = p * (2 * s * n) / (4 * s ^ 2) := by field_simp; ring
    _ ≤ p * (s ^ 2 + n ^ 2) / (4 * s ^ 2) := by
        gcongr
        nlinarith [sq_nonneg (s - n)]
    _ = p * (1 / 4 + 1 / 4 * (n ^ 2 / s ^ 2) + 0 * (n ^ 2 / s ^ 2) ^ 2) := by
        field_simp
        ring

/-- **`t |∇²P̄(t, x)| ≤ C t^{-d/2} exp(-α|x|²/(4t))`** for `α ∈ (0, Λ⁻¹)`. -/
theorem exists_hessianNorm_homogenizedHeatKernel_le {A : Mat d} (hsymm : A.transpose = A)
    {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      t * hessianNorm (homogenizedHeatKernel A t) x ≤
        C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  obtain ⟨C, hC, hb⟩ := exists_poly_mul_homogenizedHeatKernel_le hsymm hA hα
    (c₀ := d / 2) (c₁ := d / 4) (c₂ := 0) (by positivity) (by positivity) le_rfl
  refine ⟨C, hC, fun t ht x => le_trans ?_ (hb t ht x)⟩
  have hp := homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht x
  set p := homogenizedHeatKernel A t x
  have hn2 := euclideanNorm_sq_hk x
  set n := euclideanNorm x
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hM : ∀ i j, |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) x|
      ≤ p * (n ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) := by
    intro i j
    rw [coordinateDerivative_two_homogenizedHeatKernel hsymm, abs_mul, abs_of_nonneg hp]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) hp
    · rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * t ^ 2), sq n]
      gcongr
      · exact abs_inv_mulVec_apply_le hQ hlam hinv x i
      · exact abs_inv_mulVec_apply_le hQ hlam hinv x j
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)]
      gcongr
      exact abs_inv_apply_le_one hQ hlam hinv i j
  calc t * hessianNorm (homogenizedHeatKernel A t) x
      ≤ t * (d * (p * (n ^ 2 / (4 * t ^ 2) + 1 / (2 * t)))) :=
        mul_le_mul_of_nonneg_left (hessianNorm_le_of_abs_le (by positivity) hM) ht.le
    _ = p * (d / 2 + d / 4 * (euclideanSq x / t) + 0 * (euclideanSq x / t) ^ 2) := by
        rw [← hn2]
        field_simp
        ring

/-- **`t |∂ₜP̄(t, x)| ≤ C t^{-d/2} exp(-α|x|²/(4t))`** for `α ∈ (0, Λ⁻¹)`. -/
theorem exists_deriv_time_homogenizedHeatKernel_le {A : Mat d} (hsymm : A.transpose = A)
    {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      t * |deriv (fun τ => homogenizedHeatKernel A τ x) t| ≤
        C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  obtain ⟨C, hC, hb⟩ := exists_poly_mul_homogenizedHeatKernel_le hsymm hA hα
    (c₀ := d / 2) (c₁ := 1 / 4) (c₂ := 0) (by positivity) (by norm_num) le_rfl
  refine ⟨C, hC, fun t ht x => le_trans ?_ (hb t ht x)⟩
  have hp := homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht x
  have hΛ : 0 < Λ := inv_pos.mp (hα.1.trans hα.2)
  obtain ⟨hq0, hq1, -⟩ := homogenizedKernel_frame_bounds hQ hlam hinv x
  have hq : 0 ≤ dot x (A⁻¹ *ᵥ x) :=
    (div_nonneg (euclideanSq_nonneg_hk x) hΛ.le).trans hq0
  rw [(hasDerivAt_homogenizedHeatKernel_time A ht x).deriv, abs_mul, abs_of_nonneg hp]
  set p := homogenizedHeatKernel A t x
  have h1 : |-(d : ℝ) / (2 * t) + dot x (A⁻¹ *ᵥ x) / (4 * t ^ 2)| ≤
      d / (2 * t) + euclideanSq x / (4 * t ^ 2) := by
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [abs_div, abs_neg, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)]
    · rw [abs_of_nonneg (div_nonneg hq (by positivity))]
      exact div_le_div_of_nonneg_right hq1 (by positivity)
  calc t * (p * |-(d : ℝ) / (2 * t) + dot x (A⁻¹ *ᵥ x) / (4 * t ^ 2)|)
      ≤ t * (p * (d / (2 * t) + euclideanSq x / (4 * t ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hp) ht.le
    _ = p * (d / 2 + 1 / 4 * (euclideanSq x / t) + 0 * (euclideanSq x / t) ^ 2) := by
        field_simp
        ring

/-- **`t^{3/2} |∂ₜ∂_iP̄(t, x)| ≤ C t^{-d/2} exp(-α|x|²/(4t))`** for `α ∈ (0, Λ⁻¹)`. -/
theorem exists_deriv_time_coordinateDerivative_homogenizedHeatKernel_le {A : Mat d}
    (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i : Fin d,
      t * Real.sqrt t *
          |deriv (fun τ => coordinateDerivative i (homogenizedHeatKernel A τ) x) t| ≤
        C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  set c : ℝ := d / 4 + 1 / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨C, hC, hb⟩ := exists_poly_mul_homogenizedHeatKernel_le hsymm hA hα
    (c₀ := c / 2) (c₁ := c / 2 + 1 / 16) (c₂ := 1 / 16) (by positivity) (by positivity)
    (by norm_num)
  refine ⟨C, hC, fun t ht x i => le_trans ?_ (hb t ht x)⟩
  have hp := homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht x
  have hΛ : 0 < Λ := inv_pos.mp (hα.1.trans hα.2)
  obtain ⟨hq0, hq1, -⟩ := homogenizedKernel_frame_bounds hQ hlam hinv x
  have hq : 0 ≤ dot x (A⁻¹ *ᵥ x) :=
    (div_nonneg (euclideanSq_nonneg_hk x) hΛ.le).trans hq0
  have ha := abs_inv_mulVec_apply_le hQ hlam hinv x i
  rw [(hasDerivAt_coordinateDerivative_homogenizedHeatKernel_time hsymm ht x i).deriv]
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  rw [Real.sqrt_sq hs.le, ← euclideanNorm_sq_hk x]
  rw [← euclideanNorm_sq_hk x] at hq1
  set p := homogenizedHeatKernel A (s ^ 2) x
  set n := euclideanNorm x
  set a := (A⁻¹ *ᵥ x) i
  set q := dot x (A⁻¹ *ᵥ x)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hD : |p * (-(d : ℝ) / (2 * s ^ 2) + q / (4 * (s ^ 2) ^ 2)) * (-a / (2 * s ^ 2)) +
      p * (a / (2 * (s ^ 2) ^ 2))| ≤
      p * (d / (2 * s ^ 2) + n ^ 2 / (4 * s ^ 4)) * (n / (2 * s ^ 2)) + p * (n / (2 * s ^ 4)) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg hp]
      have hX : |-(d : ℝ) / (2 * s ^ 2) + q / (4 * (s ^ 2) ^ 2)| ≤
          d / (2 * s ^ 2) + n ^ 2 / (4 * s ^ 4) := by
        refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
        · rw [abs_div, abs_neg, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
        · rw [abs_of_nonneg (div_nonneg hq (by positivity)), show (s ^ 2) ^ 2 = s ^ 4 by ring]
          exact div_le_div_of_nonneg_right hq1 (by positivity)
      have hY : |-a / (2 * s ^ 2)| ≤ n / (2 * s ^ 2) := by
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
        exact div_le_div_of_nonneg_right ha (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hX hp) hY (abs_nonneg _)
        (mul_nonneg hp (by positivity))
    · rw [abs_mul, abs_of_nonneg hp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (s ^ 2) ^ 2),
        show (s ^ 2) ^ 2 = s ^ 4 by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha (by positivity)) hp
  calc s ^ 2 * s * |p * (-(d : ℝ) / (2 * s ^ 2) + q / (4 * (s ^ 2) ^ 2)) * (-a / (2 * s ^ 2)) +
        p * (a / (2 * (s ^ 2) ^ 2))|
      ≤ s ^ 2 * s * (p * (d / (2 * s ^ 2) + n ^ 2 / (4 * s ^ 4)) * (n / (2 * s ^ 2)) +
          p * (n / (2 * s ^ 4))) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = p * (n * (8 * c * s ^ 2 + n ^ 2)) / (8 * s ^ 3) := by
        rw [hc]
        field_simp
        ring
    _ ≤ p * (c / 2 * s ^ 4 + (c / 2 + 1 / 16) * n ^ 2 * s ^ 2 + 1 / 16 * n ^ 4) / s ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have key : n * (8 * c * s ^ 2 + n ^ 2) * s ≤
            8 * (c / 2 * s ^ 4 + (c / 2 + 1 / 16) * n ^ 2 * s ^ 2 + 1 / 16 * n ^ 4) := by
          nlinarith [mul_nonneg hc0 (mul_nonneg (sq_nonneg s) (sq_nonneg (s - n))),
            mul_nonneg (sq_nonneg n) (sq_nonneg (n - s))]
        calc p * (n * (8 * c * s ^ 2 + n ^ 2)) * s ^ 4
            = (p * s ^ 3) * (n * (8 * c * s ^ 2 + n ^ 2) * s) := by ring
          _ ≤ (p * s ^ 3) * (8 * (c / 2 * s ^ 4 + (c / 2 + 1 / 16) * n ^ 2 * s ^ 2 +
              1 / 16 * n ^ 4)) := mul_le_mul_of_nonneg_left key (mul_nonneg hp (by positivity))
          _ = _ := by ring
    _ = p * (c / 2 + (c / 2 + 1 / 16) * (n ^ 2 / s ^ 2) + 1 / 16 * (n ^ 2 / s ^ 2) ^ 2) := by
        field_simp

/-! ## Integrals -/

/-- `exp(-α|x|²/(4t))` is integrable. -/
private theorem integrable_exp_neg_euclideanSq {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    Integrable (fun x : Vec d => Real.exp (-α * euclideanSq x / (4 * t))) := by
  have hs : 0 < t / α := div_pos ht hα
  refine ((integrable_euclideanHeatKernel hs).const_mul
    ((4 * Real.pi * (t / α)) ^ ((d : ℝ) / 2))).congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [← exp_neg_euclideanSq_eq hs]
  congr 1
  field_simp

/-- A function dominated by `C exp(-α|x|²/(4t))` is integrable. -/
theorem integrable_of_le_gaussian {f : Vec d → ℝ} (hf : Continuous f) {C α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) (h : ∀ x, |f x| ≤ C * Real.exp (-α * euclideanSq x / (4 * t))) :
    Integrable f :=
  ((integrable_exp_neg_euclideanSq (d := d) hα ht).const_mul C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact h x)

/-- The coordinates of `A⁻¹x` are continuous in `x`. -/
theorem continuous_inv_mulVec_apply (A : Mat d) (i : Fin d) :
    Continuous fun x : Vec d => (A⁻¹ *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- The domination used for the integrals: `(|c₀| + |c₁||x|²) P̄(t, x)` for fixed `t`. -/
theorem integrable_of_le_homogenizedHeatKernel {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {t : ℝ} (ht : 0 < t) {f : Vec d → ℝ}
    (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, |f x| ≤ c * ((1 + euclideanSq x / t) * homogenizedHeatKernel A t x)) :
    Integrable f := by
  have hα : (Λ⁻¹ / 2) ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, by linarith [inv_pos.mpr hΛ]⟩
  obtain ⟨C, hC, hb⟩ := exists_poly_mul_homogenizedHeatKernel_le hsymm hA hα
    (c₀ := 1) (c₁ := 1) (c₂ := 0) zero_le_one zero_le_one le_rfl
  refine integrable_of_le_gaussian hf (by positivity : (0 : ℝ) < Λ⁻¹ / 2) ht
    (C := c * (C * t ^ (-(d : ℝ) / 2))) fun x => (h x).trans ?_
  rw [mul_assoc c]
  refine mul_le_mul_of_nonneg_left ?_ hc
  calc (1 + euclideanSq x / t) * homogenizedHeatKernel A t x =
        homogenizedHeatKernel A t x *
          (1 + 1 * (euclideanSq x / t) + 0 * (euclideanSq x / t) ^ 2) := by ring
    _ ≤ _ := hb t ht x

theorem integrable_homogenizedHeatKernel {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {t : ℝ} (ht : 0 < t) :
    Integrable (homogenizedHeatKernel A t) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hpos : ∀ k, 0 < lam k := fun k => by linarith [(hlam k).1]
  have h := ((measurePreserving_mulVec_of_orthogonal hQ).integrable_comp_emb
    (orthogonalHomeomorph hQ).measurableEmbedding).2
      (integrable_anisoKernel_zero fun k => mul_pos ht (hpos k))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Function.comp]
  rw [homogenizedHeatKernel_eq_anisoKernel hQ hpos hdet hinv ht]

/-- **`∫ P̄(t, x) dx = 1`** (used in (9.61)). -/
theorem integral_homogenizedHeatKernel {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {t : ℝ} (ht : 0 < t) :
    ∫ x, homogenizedHeatKernel A t x = 1 := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hpos : ∀ k, 0 < lam k := fun k => by linarith [(hlam k).1]
  simp_rw [homogenizedHeatKernel_eq_anisoKernel hQ hpos hdet hinv ht]
  rw [integral_comp_mulVec_of_orthogonal hQ (anisoKernel (fun k => t * lam k) 0),
    integral_anisoKernel_zero fun k => mul_pos ht (hpos k)]

/-- **Integrability of the moments of `P̄`**: `∂_iP̄`, `x_j P̄` and `x_j ∂_iP̄` (`t > 0` fixed). -/
theorem integrable_moments_homogenizedHeatKernel {A : Mat d} (hsymm : A.transpose = A)
    {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {t : ℝ} (ht : 0 < t)
    (i j : Fin d) :
    Integrable (fun x => coordinateDerivative i (homogenizedHeatKernel A t) x) ∧
      Integrable (fun x : Vec d => x j * homogenizedHeatKernel A t x) ∧
      Integrable (fun x : Vec d => x j * coordinateDerivative i (homogenizedHeatKernel A t) x) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hp := fun x => homogenizedHeatKernel_nonneg (A := A)
    (by linarith [one_le_det_of_frame hlam hdet]) ht x
  have hcont := (contDiff_homogenizedHeatKernel A t).continuous
  have hxj : ∀ x : Vec d, |x j| ≤ 1 + euclideanSq x / t * t := fun x => by
    rw [div_mul_cancel₀ _ ht.ne']
    have h1 := Real.abs_le_sqrt (sq_apply_le_euclideanSq_hk x j)
    have h2 : Real.sqrt (euclideanSq x) ≤ 1 + euclideanSq x := by
      nlinarith [Real.sq_sqrt (euclideanSq_nonneg_hk x), Real.sqrt_nonneg (euclideanSq x),
        sq_nonneg (Real.sqrt (euclideanSq x) - 1)]
    linarith
  have hai : ∀ x : Vec d, |(A⁻¹ *ᵥ x) i| ≤ 1 + euclideanSq x / t * t := fun x => by
    rw [div_mul_cancel₀ _ ht.ne']
    have h1 := abs_inv_mulVec_apply_le hQ hlam hinv x i
    have h2 : euclideanNorm x ≤ 1 + euclideanSq x := by
      nlinarith [euclideanNorm_sq_hk x, Real.sqrt_nonneg (euclideanSq x),
        sq_nonneg (euclideanNorm x - 1)]
    linarith
  have hD : ∀ x, coordinateDerivative i (homogenizedHeatKernel A t) x =
      homogenizedHeatKernel A t x * (-((A⁻¹ *ᵥ x) i) / (2 * t)) := fun x =>
    coordinateDerivative_homogenizedHeatKernel hsymm t x i
  have hcD : Continuous fun x => homogenizedHeatKernel A t x * (-((A⁻¹ *ᵥ x) i) / (2 * t)) :=
    hcont.mul ((continuous_inv_mulVec_apply A i).neg.div_const _)
  have hr : ∀ x : Vec d, 0 ≤ euclideanSq x / t := fun x =>
    div_nonneg (euclideanSq_nonneg_hk x) ht.le
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hD]
    refine integrable_of_le_homogenizedHeatKernel hsymm hA hΛ ht hcD
      (c := (1 + t) / (2 * t)) (by positivity) fun x => ?_
    rw [abs_mul, abs_of_nonneg (hp x), abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * t)]
    have h := hai x
    have hmax : 1 + euclideanSq x / t * t ≤ (1 + t) * (1 + euclideanSq x / t) := by
      nlinarith [hr x]
    calc homogenizedHeatKernel A t x * (|(A⁻¹ *ᵥ x) i| / (2 * t))
        ≤ homogenizedHeatKernel A t x * ((1 + t) * (1 + euclideanSq x / t) / (2 * t)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h.trans hmax) (by positivity))
            (hp x)
      _ = _ := by ring
  · refine integrable_of_le_homogenizedHeatKernel hsymm hA hΛ ht
      ((continuous_apply j).mul hcont) (c := 1 + t) (by positivity) fun x => ?_
    rw [abs_mul, abs_of_nonneg (hp x)]
    have hmax : 1 + euclideanSq x / t * t ≤ (1 + t) * (1 + euclideanSq x / t) := by
      nlinarith [hr x]
    calc |x j| * homogenizedHeatKernel A t x
        ≤ (1 + t) * (1 + euclideanSq x / t) * homogenizedHeatKernel A t x :=
          mul_le_mul_of_nonneg_right ((hxj x).trans hmax) (hp x)
      _ = _ := by ring
  · simp_rw [hD]
    refine integrable_of_le_homogenizedHeatKernel hsymm hA hΛ ht
      ((continuous_apply j).mul hcD) (c := (1 + t) ^ 2 / (2 * t) * 2) (by positivity) fun x => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hp x), abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < 2 * t)]
    -- `|x_j| |(A⁻¹x)_i| ≤ |x|² ≤ t (1 + |x|²/t)`
    have h1 := Real.abs_le_sqrt (sq_apply_le_euclideanSq_hk x j)
    have h2 := abs_inv_mulVec_apply_le hQ hlam hinv x i
    have h3 : |x j| * |(A⁻¹ *ᵥ x) i| ≤ euclideanSq x := by
      calc |x j| * |(A⁻¹ *ᵥ x) i| ≤ euclideanNorm x * euclideanNorm x :=
            mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = euclideanSq x := by rw [← sq, euclideanNorm_sq_hk]
    have h4 : euclideanSq x ≤ (1 + t) ^ 2 * (1 + euclideanSq x / t) := by
      have he : euclideanSq x = t * (euclideanSq x / t) := by field_simp
      have ht2 : t ≤ (1 + t) ^ 2 := by nlinarith
      rw [he]
      calc t * (euclideanSq x / t) ≤ (1 + t) ^ 2 * (euclideanSq x / t) :=
            mul_le_mul_of_nonneg_right ht2 (hr x)
        _ ≤ (1 + t) ^ 2 * (1 + t * (euclideanSq x / t) / t) := by
            rw [mul_div_cancel_left₀ _ ht.ne']
            exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    calc |x j| * (homogenizedHeatKernel A t x * (|(A⁻¹ *ᵥ x) i| / (2 * t)))
        = homogenizedHeatKernel A t x * (|x j| * |(A⁻¹ *ᵥ x) i|) / (2 * t) := by ring
      _ ≤ homogenizedHeatKernel A t x * ((1 + t) ^ 2 * (1 + euclideanSq x / t)) / (2 * t) := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (h3.trans h4) (hp x)) (by positivity)
      _ ≤ _ := by
          rw [show (1 + t) ^ 2 / (2 * t) * 2 * ((1 + euclideanSq x / t) *
              homogenizedHeatKernel A t x) = 2 * (homogenizedHeatKernel A t x *
              ((1 + t) ^ 2 * (1 + euclideanSq x / t)) / (2 * t)) by ring]
          have h0 : 0 ≤ homogenizedHeatKernel A t x * ((1 + t) ^ 2 * (1 + euclideanSq x / t)) /
              (2 * t) := by
            have := hp x
            have := hr x
            positivity
          linarith

/-- **Integration by parts against a coordinate**: `∫ f ∂_iP̄ = -∫ (∂_i f) P̄`. -/
theorem integral_coordinate_mul_coordinateDerivative {A : Mat d} (hsymm : A.transpose = A)
    {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {t : ℝ} (ht : 0 < t) (i j : Fin d) :
    ∫ x : Vec d, x j * coordinateDerivative i (homogenizedHeatKernel A t) x =
      -(if i = j then 1 else 0) := by
  obtain ⟨-, hP1, hP2⟩ := integrable_moments_homogenizedHeatKernel hsymm hA hΛ ht i j
  have hdiff := (contDiff_homogenizedHeatKernel A t).differentiable (by simp)
  have hfd : ∀ x : Vec d, fderiv ℝ (fun y : Vec d => y j) x (unitVector i) =
      if i = j then 1 else 0 := fun x => by
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
    simp [unitVector, Pi.single_apply, eq_comm]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y : Vec d => y j) (g := homogenizedHeatKernel A t) (v := unitVector i)
    (by simp_rw [hfd]; exact (integrable_homogenizedHeatKernel hsymm hA ht).const_mul _)
    hP2 hP1 (fun x _ => (hasFDerivAt_apply (𝕜 := ℝ) j x).differentiableAt) (fun x _ => hdiff x)
  change ∫ x : Vec d, x j * fderiv ℝ (homogenizedHeatKernel A t) x (unitVector i) = _
  rw [h]
  simp_rw [hfd]
  rw [integral_const_mul, integral_homogenizedHeatKernel hsymm hA ht, mul_one]

/-- **`∫ ∂_iP̄(t, x) dx = 0`**. -/
theorem integral_coordinateDerivative_homogenizedHeatKernel {A : Mat d}
    (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {t : ℝ}
    (ht : 0 < t) (i : Fin d) :
    ∫ x, coordinateDerivative i (homogenizedHeatKernel A t) x = 0 := by
  obtain ⟨hD, -, -⟩ := integrable_moments_homogenizedHeatKernel hsymm hA hΛ ht i i
  have hdiff := (contDiff_homogenizedHeatKernel A t).differentiable (by simp)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Vec d => (1 : ℝ)) (g := homogenizedHeatKernel A t) (v := unitVector i)
    (by simp) (by simp only [one_mul]; exact hD)
    (by simp only [one_mul]; exact integrable_homogenizedHeatKernel hsymm hA ht)
    (fun x _ => differentiableAt_const _) (fun x _ => hdiff x)
  change ∫ x, fderiv ℝ (homogenizedHeatKernel A t) x (unitVector i) = 0
  simp only [one_mul] at h
  rw [h]
  simp

/-- **`∫ x_k P̄(t, x) dx = 0`**: `x P̄ = -2t A∇P̄`. -/
theorem integral_coordinate_mul_homogenizedHeatKernel {A : Mat d} (hsymm : A.transpose = A)
    {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {t : ℝ} (ht : 0 < t) (k : Fin d) :
    ∫ x : Vec d, x k * homogenizedHeatKernel A t x = 0 := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hdet0 : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    linarith [one_le_det_of_frame hlam hdet]
  have hpt : ∀ x : Vec d, x k * homogenizedHeatKernel A t x =
      ∑ i, (-2 * t * A k i) * coordinateDerivative i (homogenizedHeatKernel A t) x := by
    intro x
    have hv : A *ᵥ (A⁻¹ *ᵥ x) = x := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet0, Matrix.one_mulVec]
    simp only [coordinateDerivative_homogenizedHeatKernel hsymm]
    have hx : x k = ∑ i, A k i * (A⁻¹ *ᵥ x) i := by
      conv_lhs => rw [← hv]
      simp [Matrix.mulVec, dotProduct]
    rw [hx, Finset.sum_mul, Finset.sum_congr rfl fun i _ => ?_]
    · field_simp
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_finsetSum _ fun i _ =>
    ((integrable_moments_homogenizedHeatKernel hsymm hA hΛ ht i k).1.const_mul _)]
  simp only [integral_const_mul, integral_coordinateDerivative_homogenizedHeatKernel hsymm hA hΛ ht,
    mul_zero, Finset.sum_const_zero]

/-- **The identities (9.61)**, AKM.txt 23109–23111: "It is also easy to check that
∫_{Rd} Q(t, x, y) dx = 1 = ∫_{Rd} P(t, x, y) dx." The deterministic part:
`∫ Q(t, x, y) dx = 1` for every first moment `m` (the second equality is the mass of `P`). -/
theorem integral_firstMomentHeatKernel {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) (G : ℝ → Vec d → Vec d → ℝ) {t : ℝ}
    (ht : 0 < t) (y : Vec d) :
    ∫ x, firstMomentHeatKernel A G t x y = 1 := by
  unfold firstMomentHeatKernel
  set m := greenFirstMoment G t y
  have hI : ∀ i, Integrable (fun x => coordinateDerivative i (homogenizedHeatKernel A t) x) :=
    fun i => (integrable_moments_homogenizedHeatKernel hsymm hA hΛ ht i i).1
  have hdot : ∀ z, dot m (gradient (homogenizedHeatKernel A t) z) =
      ∑ i, m i * coordinateDerivative i (homogenizedHeatKernel A t) z := fun z => rfl
  simp_rw [hdot]
  rw [integral_sub ((integrable_homogenizedHeatKernel hsymm hA ht).comp_sub_right y)
      ((integrable_finsetSum _ fun i _ => (hI i).const_mul (m i)).comp_sub_right y),
    integral_sub_right_eq_self (fun z => homogenizedHeatKernel A t z),
    integral_sub_right_eq_self (fun z => ∑ i, m i * coordinateDerivative i
      (homogenizedHeatKernel A t) z),
    integral_homogenizedHeatKernel hsymm hA ht,
    integral_finsetSum _ fun i _ => (hI i).const_mul (m i)]
  simp only [integral_const_mul,
    integral_coordinateDerivative_homogenizedHeatKernel hsymm hA hΛ ht, mul_zero,
    Finset.sum_const_zero, sub_zero]

/-- **The identity (9.60)**, AKM.txt 23098–23105: "By the definitions of m(t, y) and Q(t, x, y)
and the identity ∫_{Rd} −x∂_{x_i}P̄(t, x) dx = ∫_{Rd} e_i P̄(t, x) dx = e_i, we have that
∫_{Rd} (x − y)Q(t, x, y) dx = m(t, y) = ∫_{Rd} (x − y)P(t, x, y) dx." -/
theorem integral_firstMomentHeatKernel_smul {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) (G : ℝ → Vec d → Vec d → ℝ) {t : ℝ}
    (ht : 0 < t) (y : Vec d) :
    ∫ x, firstMomentHeatKernel A G t x y • (x - y) = greenFirstMoment G t y := by
  set m := greenFirstMoment G t y
  have hM := fun i k => integrable_moments_homogenizedHeatKernel hsymm hA hΛ ht i k
  have hpt : ∀ k (z : Vec d), (homogenizedHeatKernel A t z -
      dot m (gradient (homogenizedHeatKernel A t) z)) * z k =
      z k * homogenizedHeatKernel A t z -
        ∑ i, m i * (z k * coordinateDerivative i (homogenizedHeatKernel A t) z) := by
    intro k z
    simp only [dot, gradient]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hIk : ∀ k, Integrable (fun z : Vec d => (homogenizedHeatKernel A t z -
      dot m (gradient (homogenizedHeatKernel A t) z)) * z k) := fun k => by
    simp_rw [hpt k]
    exact (hM k k).2.1.sub (integrable_finsetSum _ fun i _ => (hM i k).2.2.const_mul (m i))
  have hcomp : ∀ k, Integrable (fun x => (firstMomentHeatKernel A G t x y • (x - y)) k) :=
    fun k => by
      have := (hIk k).comp_sub_right y
      simpa [firstMomentHeatKernel, Pi.smul_apply, smul_eq_mul] using this
  funext k
  rw [eval_integral hcomp k]
  have h1 : ∫ x, (firstMomentHeatKernel A G t x y • (x - y)) k =
      ∫ z : Vec d, (homogenizedHeatKernel A t z -
        dot m (gradient (homogenizedHeatKernel A t) z)) * z k := by
    rw [← integral_sub_right_eq_self (fun z : Vec d => (homogenizedHeatKernel A t z -
      dot m (gradient (homogenizedHeatKernel A t) z)) * z k) y]
    rfl
  rw [h1]
  simp_rw [hpt k]
  rw [integral_sub (hM k k).2.1 (integrable_finsetSum _ fun i _ => (hM i k).2.2.const_mul (m i)),
    integral_coordinate_mul_homogenizedHeatKernel hsymm hA hΛ ht k,
    integral_finsetSum _ fun i _ => (hM i k).2.2.const_mul (m i)]
  simp only [integral_const_mul, integral_coordinate_mul_coordinateDerivative hsymm hA hΛ ht,
    mul_neg, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, zero_sub, neg_neg]

/-! ## The semigroup property -/

/-- `∫ Φ_e(c - u) Φ_{e'}(u) du = Φ_{e + e'}(c)` for the products of one-dimensional kernels. -/
theorem integral_anisoKernel_sub_mul_anisoKernel {e e' : Fin d → ℝ} (he : ∀ k, 0 < e k)
    (he' : ∀ k, 0 < e' k) (c : Vec d) :
    ∫ u, anisoKernel e 0 (c - u) * anisoKernel e' 0 u = anisoKernel (fun k => e k + e' k) 0 c := by
  simp only [anisoKernel, prodFun]
  simp only [Pi.zero_apply, heatKernel1D_zero, Pi.sub_apply]
  simp_rw [← Finset.prod_mul_distrib]
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
    (fun (k : Fin d) (u : ℝ) => heatKernel1 (e k) (c k - u) * heatKernel1 (e' k) u)
  rw [h]
  exact Finset.prod_congr rfl fun k _ => integral_heatKernel1_sub_mul (he k) (he' k) (c k)

/-- **The semigroup property of `P̄`**: `∫ P̄(s, x − y) P̄(t, y − z) dy = P̄(s + t, x − z)`. -/
theorem integral_homogenizedHeatKernel_mul {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x z : Vec d) :
    ∫ y, homogenizedHeatKernel A s (x - y) * homogenizedHeatKernel A t (y - z) =
      homogenizedHeatKernel A (s + t) (x - z) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hpos : ∀ k, 0 < lam k := fun k => by linarith [(hlam k).1]
  obtain ⟨g, hg⟩ : ∃ g : Vec d → ℝ, g = fun v => anisoKernel (fun k => s * lam k) 0
      (Q *ᵥ x - v) * anisoKernel (fun k => t * lam k) 0 (v - Q *ᵥ z) := ⟨_, rfl⟩
  have hfun : ∀ y, homogenizedHeatKernel A s (x - y) * homogenizedHeatKernel A t (y - z) =
      g (Q *ᵥ y) := fun y => by
    rw [homogenizedHeatKernel_eq_anisoKernel hQ hpos hdet hinv hs,
      homogenizedHeatKernel_eq_anisoKernel hQ hpos hdet hinv ht, hg, Matrix.mulVec_sub,
      Matrix.mulVec_sub]
  have hg' : ∀ u, g (u + Q *ᵥ z) = anisoKernel (fun k => s * lam k) 0 (Q *ᵥ (x - z) - u) *
      anisoKernel (fun k => t * lam k) 0 u := fun u => by
    rw [hg, Matrix.mulVec_sub]
    beta_reduce
    rw [show Q *ᵥ x - (u + Q *ᵥ z) = Q *ᵥ x - Q *ᵥ z - u by abel,
      show u + Q *ᵥ z - Q *ᵥ z = u by abel]
  calc ∫ y, homogenizedHeatKernel A s (x - y) * homogenizedHeatKernel A t (y - z)
      = ∫ y, g (Q *ᵥ y) := integral_congr_ae (Eventually.of_forall hfun)
    _ = ∫ v, g v := integral_comp_mulVec_of_orthogonal hQ g
    _ = ∫ u, g (u + Q *ᵥ z) := (integral_add_right_eq_self g (Q *ᵥ z)).symm
    _ = ∫ u, anisoKernel (fun k => s * lam k) 0 (Q *ᵥ (x - z) - u) *
          anisoKernel (fun k => t * lam k) 0 u := integral_congr_ae (Eventually.of_forall hg')
    _ = anisoKernel (fun k => s * lam k + t * lam k) 0 (Q *ᵥ (x - z)) :=
        integral_anisoKernel_sub_mul_anisoKernel (fun k => mul_pos hs (hpos k))
          (fun k => mul_pos ht (hpos k)) _
    _ = homogenizedHeatKernel A (s + t) (x - z) := by
        rw [homogenizedHeatKernel_eq_anisoKernel hQ hpos hdet hinv (add_pos hs ht)]
        congr 1
        funext k
        ring

end QSH
