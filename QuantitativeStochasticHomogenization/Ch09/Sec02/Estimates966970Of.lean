import QuantitativeStochasticHomogenization.Ch09.HomogenizedKernel

/-!
# The estimate (9.70) from Lemma 9.14 (printed step proved; inputs open)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 9.2, AKM.txt 23257–23266: "Observe that, as a consequence of (9.63), we obtain the
following deterministic decay estimate for Q: ... (9.70)".

Proved here: `estimate_9_70_of_lemma_9_14 : lemma_9_14_statement → estimate_9_70_statement`.
The printed step is the product rule on `Q(t, x, y) = P̄(t, x − y) − m(t, y)·∇P̄(t, x − y)`, the
bound (9.63) `|m| + t|∂ₜm| ≤ Ct^{1/2}`, and the Gaussian bounds of the derivatives of `P̄`.

FILL: the book does not write the derivative bounds on `P̄`. They are the direct computation on
the Gaussian, with the constant depending only on `(α, d, Λ)` (the bounds of
`Ch09/HomogenizedKernel.lean` hide their constant after the matrix, so the weight bound is
restated here with its constant), and the third spatial derivatives of `P̄`, which `∇²Q`
contains (`∇ₓ²(m·∇P̄)`), are computed here.
-/

open MeasureTheory Set Filter
open scoped Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! The helpers live in `QSH.Estimate970`; those used by the estimate (9.66)
(`Ch09/Sec02/Estimate966Of.lean`) are public. -/

namespace Estimate970

/-- `ā` is symmetric with `|ξ|² ≤ ξ·āξ ≤ Λ|ξ|²` (Definition 1.2 and (1.22)). -/
theorem homogenizedMatrix_symm_bounds {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 1 ≤ Λ) :
    (homogenizedMatrix P).transpose = homogenizedMatrix P ∧
      HomogenizedMatrixBounds (homogenizedMatrix P) Λ := by
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  refine ⟨homogenizedMatrix_transpose hP hΛ0, fun ξ => ?_⟩
  have he := limitDirichletEnergy_eq_homogenizedMatrix hP hΛ0 ξ
  have hup := limitDirichletEnergy_le hP hΛ0 ξ
  have hlow : (1 / 2 : ℝ) * euclideanSq ξ ≤ limitDirichletEnergy P ξ :=
    le_ciInf fun n => by
      have := hP.1
      have h := integral_mono (integrable_const ((1 / 2 : ℝ) * euclideanSq ξ))
        (integrable_dirichletEnergy_triadicCube (P := P) hΛ0 n ξ)
        fun a => le_dirichletEnergy a (volume_triadicCube_ne_zero d n)
          (volume_triadicCube_ne_top d n) ξ
      rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at h
      exact h
  constructor <;> linarith

/-! ## The Gaussian weight bound with its constant -/

/-- FILL: `(|x|²/t)^m P̄(t, x) ≤ (4π)^{-d/2} (m!/ε^m) t^{-d/2} exp(-α|x|²/(4t))`,
`ε = (Λ⁻¹ − α)/4`: the bound `exists_pow_mul_homogenizedHeatKernel_le` with its constant. -/
private theorem hkWeight_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (m : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹)
    {t : ℝ} (ht : 0 < t) (x : Vec d) :
    (euclideanSq x / t) ^ m * homogenizedHeatKernel A t x ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * (m.factorial / ((Λ⁻¹ - α) / 4) ^ m) *
        t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hΛ : 0 < Λ := inv_pos.mp (hα.1.trans hα.2)
  set ε := (Λ⁻¹ - α) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith [hα.2]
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

/-- The constant `K(α, d, Λ)` of the weight `1 + (|x|²/t)²`. -/
def gaussK (d : ℕ) (Λ α : ℝ) : ℝ :=
  (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((0 : ℕ).factorial / ((Λ⁻¹ - α) / 4) ^ 0) +
    (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((2 : ℕ).factorial / ((Λ⁻¹ - α) / 4) ^ 2)

/-- `0 ≤ K(α, d, Λ)` for `α < Λ⁻¹`. -/
theorem gaussK_nonneg (d : ℕ) {Λ α : ℝ} (hα : α < Λ⁻¹) : 0 ≤ gaussK d Λ α := by
  have : 0 < (Λ⁻¹ - α) / 4 := by linarith
  unfold gaussK
  positivity

/-- FILL: `P̄(t, x)(1 + (|x|²/t)²) ≤ K t^{-d/2} exp(-α|x|²/(4t))`. -/
theorem hkPoly_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹)
    {t : ℝ} (ht : 0 < t) (x : Vec d) :
    homogenizedHeatKernel A t x * (1 + (euclideanSq x / t) ^ 2) ≤
      gaussK d Λ α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)) := by
  have h0 := hkWeight_le hsymm hA 0 hα ht x
  have h2 := hkWeight_le hsymm hA 2 hα ht x
  have e : homogenizedHeatKernel A t x * (1 + (euclideanSq x / t) ^ 2) =
      (euclideanSq x / t) ^ 0 * homogenizedHeatKernel A t x +
        (euclideanSq x / t) ^ 2 * homogenizedHeatKernel A t x := by ring
  rw [e]
  refine (add_le_add h0 h2).trans (le_of_eq ?_)
  unfold gaussK
  ring

/-- `u^k ≤ 1 + u⁴` for `0 ≤ u` and `k ≤ 4`. -/
private theorem pow_le_one_add_pow_four' {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : k ≤ 4) :
    u ^ k ≤ 1 + u ^ 4 := by
  rcases le_total u 1 with h | h
  · linarith [pow_le_one₀ (n := k) hu h, pow_nonneg hu 4]
  · linarith [pow_le_pow_right₀ h hk]

/-- `(|z|²/s²)² = (|z|/s)⁴`. -/
theorem weight_eq (z : Vec d) (s : ℝ) :
    (euclideanSq z / s ^ 2) ^ 2 = (euclideanNorm z / s) ^ 4 := by
  rw [← euclideanNorm_sq_hk z]
  ring

/-! ## Pointwise bounds of the derivatives of `P̄` (FILL: direct computation) -/

/-- The frame facts of `A` used below. -/
private theorem frame_facts {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) :
    (∀ z : Vec d, ∀ i, |(A⁻¹ *ᵥ z) i| ≤ euclideanNorm z) ∧ (∀ i j, |A⁻¹ i j| ≤ 1) ∧
      (∀ t : ℝ, 0 < t → ∀ z, 0 ≤ homogenizedHeatKernel A t z) ∧
      (∀ z : Vec d, dot z (A⁻¹ *ᵥ z) ≤ euclideanSq z) ∧
      (∀ z : Vec d, 0 ≤ dot z (A⁻¹ *ᵥ z)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  exact ⟨fun z i => abs_inv_mulVec_apply_le hQ hlam hinv z i,
    fun i j => abs_inv_apply_le_one hQ hlam hinv i j,
    fun t ht z => homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht z,
    fun z => (homogenizedKernel_frame_bounds hQ hlam hinv z).2.1,
    fun z => (div_nonneg (euclideanSq_nonneg_hk z) hΛ.le).trans
      (homogenizedKernel_frame_bounds hQ hlam hinv z).1⟩

/-- `|∂_kP̄(s², z)| ≤ P̄(s², z)(1 + (|z|/s)⁴)/s`. -/
theorem pw_first {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d)
    (k : Fin d) :
    |coordinateDerivative k (homogenizedHeatKernel A (s ^ 2)) z| ≤
      homogenizedHeatKernel A (s ^ 2) z * (1 + (euclideanNorm z / s) ^ 4) / s := by
  obtain ⟨hb, -, hp, -, -⟩ := frame_facts hsymm hA hΛ
  have hp0 := hp (s ^ 2) (by positivity) z
  have hn : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
  have hu := pow_le_one_add_pow_four' (u := euclideanNorm z / s) (by positivity) (k := 1)
    (by norm_num)
  rw [pow_one] at hu
  rw [coordinateDerivative_homogenizedHeatKernel hsymm, abs_mul, abs_of_nonneg hp0, abs_div,
    abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2), le_div_iff₀ hs]
  have key : |(A⁻¹ *ᵥ z) k| / (2 * s ^ 2) * s ≤ 1 + (euclideanNorm z / s) ^ 4 := by
    have e : |(A⁻¹ *ᵥ z) k| / (2 * s ^ 2) * s = (|(A⁻¹ *ᵥ z) k| / s) / 2 := by
      field_simp
    rw [e]
    have h1 : |(A⁻¹ *ᵥ z) k| / s ≤ euclideanNorm z / s :=
      div_le_div_of_nonneg_right (hb z k) hs.le
    have h2 : 0 ≤ euclideanNorm z / s := by positivity
    linarith
  calc homogenizedHeatKernel A (s ^ 2) z * (|(A⁻¹ *ᵥ z) k| / (2 * s ^ 2)) * s
      = homogenizedHeatKernel A (s ^ 2) z * (|(A⁻¹ *ᵥ z) k| / (2 * s ^ 2) * s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key hp0

/-- The factor of `∂_i∂_jP̄`: `|b_ib_j/(4s⁴) − (A⁻¹)_{ij}/(2s²)| ≤ ((|z|/s)²/4 + 1/2)/s²`. -/
private theorem abs_second_factor_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d)
    (i j : Fin d) :
    |(A⁻¹ *ᵥ z) i * (A⁻¹ *ᵥ z) j / (4 * (s ^ 2) ^ 2) - A⁻¹ i j / (2 * s ^ 2)| ≤
      ((euclideanNorm z / s) ^ 2 / 4 + 1 / 2) / s ^ 2 := by
  obtain ⟨hb, hA1, -, -, -⟩ := frame_facts hsymm hA hΛ
  have hn : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * (s ^ 2) ^ 2),
    abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
  have h1 : |(A⁻¹ *ᵥ z) i| * |(A⁻¹ *ᵥ z) j| ≤ euclideanNorm z * euclideanNorm z :=
    mul_le_mul (hb z i) (hb z j) (abs_nonneg _) hn
  have e : ((euclideanNorm z / s) ^ 2 / 4 + 1 / 2) / s ^ 2 =
      euclideanNorm z * euclideanNorm z / (4 * (s ^ 2) ^ 2) + 1 / (2 * s ^ 2) := by
    field_simp
  rw [e]
  exact add_le_add (div_le_div_of_nonneg_right h1 (by positivity))
    (div_le_div_of_nonneg_right (hA1 i j) (by positivity))

/-- `|∂_i∂_jP̄(s², z)| ≤ P̄(s², z)(1 + (|z|/s)⁴)/s²`. -/
private theorem pw_second {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d)
    (i j : Fin d) :
    |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A (s ^ 2))) z| ≤
      homogenizedHeatKernel A (s ^ 2) z * (1 + (euclideanNorm z / s) ^ 4) / s ^ 2 := by
  obtain ⟨-, -, hp, -, -⟩ := frame_facts hsymm hA hΛ
  have hp0 := hp (s ^ 2) (by positivity) z
  have hf := abs_second_factor_le hsymm hA hΛ hs z i j
  have hn : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
  have hu2 := pow_le_one_add_pow_four' (u := euclideanNorm z / s) (by positivity) (k := 2)
    (by norm_num)
  have hu0 : 0 ≤ (euclideanNorm z / s) ^ 4 := by positivity
  rw [coordinateDerivative_two_homogenizedHeatKernel hsymm, abs_mul, abs_of_nonneg hp0]
  calc homogenizedHeatKernel A (s ^ 2) z * |(A⁻¹ *ᵥ z) i * (A⁻¹ *ᵥ z) j / (4 * (s ^ 2) ^ 2) -
        A⁻¹ i j / (2 * s ^ 2)|
      ≤ homogenizedHeatKernel A (s ^ 2) z * (((euclideanNorm z / s) ^ 2 / 4 + 1 / 2) / s ^ 2) :=
        mul_le_mul_of_nonneg_left hf hp0
    _ ≤ homogenizedHeatKernel A (s ^ 2) z * ((1 + (euclideanNorm z / s) ^ 4) / s ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity)) hp0
    _ = _ := by ring

/-- `(B e_i)_j = B_{ji}`. -/
private theorem mulVec_unitVector_apply_hk (B : Mat d) (i j : Fin d) :
    (B *ᵥ unitVector i) j = B j i := by
  simp [unitVector, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **The third derivatives of `P̄`** (FILL): `∂_i∂_j∂_kP̄ = ∂_iP̄ · (b_jb_k/(4t²) − (A⁻¹)_{jk}/(2t))
+ P̄ ((A⁻¹)_{ji}b_k + b_j(A⁻¹)_{ki})/(4t²)`, `b = A⁻¹x`. -/
private theorem coordinateDerivative_three_hk {A : Mat d} (hsymm : A.transpose = A) (t : ℝ)
    (x : Vec d) (i j k : Fin d) :
    coordinateDerivative i (coordinateDerivative j (coordinateDerivative k
        (homogenizedHeatKernel A t))) x =
      homogenizedHeatKernel A t x * (-((A⁻¹ *ᵥ x) i) / (2 * t)) *
          ((A⁻¹ *ᵥ x) j * (A⁻¹ *ᵥ x) k / (4 * t ^ 2) - A⁻¹ j k / (2 * t)) +
        homogenizedHeatKernel A t x *
          ((A⁻¹ j i * (A⁻¹ *ᵥ x) k + (A⁻¹ *ᵥ x) j * A⁻¹ k i) / (4 * t ^ 2)) := by
  have hfun : coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t)) =
      fun y => homogenizedHeatKernel A t y *
        ((A⁻¹ *ᵥ y) j * (A⁻¹ *ᵥ y) k / (4 * t ^ 2) - A⁻¹ j k / (2 * t)) :=
    funext fun y => coordinateDerivative_two_homogenizedHeatKernel hsymm t y j k
  rw [hfun]
  have hdiff : DifferentiableAt ℝ (fun y => homogenizedHeatKernel A t y *
      ((A⁻¹ *ᵥ y) j * (A⁻¹ *ᵥ y) k / (4 * t ^ 2) - A⁻¹ j k / (2 * t))) x := by
    have h1 := (contDiff_homogenizedHeatKernel A t).differentiable (by simp) x
    have h2 : DifferentiableAt ℝ (fun y : Vec d =>
        (A⁻¹ *ᵥ y) j * (A⁻¹ *ᵥ y) k / (4 * t ^ 2) - A⁻¹ j k / (2 * t)) x := by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact h1.mul h2
  refine coordinateDerivative_eq_of_hasDerivAt_line hdiff ?_
  have hl : HasDerivAt (fun s : ℝ => x + s • unitVector i) (unitVector i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector i)).const_add x
  have hj := hasDerivAt_mulVec_apply A⁻¹ hl j
  have hk := hasDerivAt_mulVec_apply A⁻¹ hl k
  have hL := ((hj.mul hk).div_const (4 * t ^ 2)).sub_const (A⁻¹ j k / (2 * t))
  have h := (hasDerivAt_homogenizedHeatKernel_line hsymm t x i).mul hL
  convert h using 1
  simp only [Pi.mul_apply, zero_smul, add_zero, mulVec_unitVector_apply_hk]

/-- `|∂_i∂_j∂_kP̄(s², z)| ≤ 2P̄(s², z)(1 + (|z|/s)⁴)/s³`. -/
private theorem pw_third {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d)
    (i j k : Fin d) :
    |coordinateDerivative i (coordinateDerivative j (coordinateDerivative k
        (homogenizedHeatKernel A (s ^ 2)))) z| ≤
      2 * (homogenizedHeatKernel A (s ^ 2) z * (1 + (euclideanNorm z / s) ^ 4)) / s ^ 3 := by
  obtain ⟨hb, hA1, hp, -, -⟩ := frame_facts hsymm hA hΛ
  have hp0 := hp (s ^ 2) (by positivity) z
  have hn : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
  have hu0 : 0 ≤ euclideanNorm z / s := by positivity
  have hX : |-((A⁻¹ *ᵥ z) i) / (2 * s ^ 2)| ≤ (euclideanNorm z / s / 2) / s := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
    have e : (euclideanNorm z / s / 2) / s = euclideanNorm z / (2 * s ^ 2) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (hb z i) (by positivity)
  have hY := abs_second_factor_le hsymm hA hΛ hs z j k
  have hZ : |(A⁻¹ j i * (A⁻¹ *ᵥ z) k + (A⁻¹ *ᵥ z) j * A⁻¹ k i) / (4 * (s ^ 2) ^ 2)| ≤
      (euclideanNorm z / s / 2) / s ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (s ^ 2) ^ 2)]
    have e : (euclideanNorm z / s / 2) / s ^ 3 = 2 * euclideanNorm z / (4 * (s ^ 2) ^ 2) := by
      field_simp
      ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc |A⁻¹ j i * (A⁻¹ *ᵥ z) k + (A⁻¹ *ᵥ z) j * A⁻¹ k i|
        ≤ |A⁻¹ j i| * |(A⁻¹ *ᵥ z) k| + |(A⁻¹ *ᵥ z) j| * |A⁻¹ k i| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ 1 * euclideanNorm z + euclideanNorm z * 1 :=
          add_le_add (mul_le_mul (hA1 j i) (hb z k) (abs_nonneg _) zero_le_one)
            (mul_le_mul (hb z j) (hA1 k i) (abs_nonneg _) hn)
      _ = 2 * euclideanNorm z := by ring
  have h1 := pow_le_one_add_pow_four' hu0 (k := 1) (by norm_num)
  have h3 := pow_le_one_add_pow_four' hu0 (k := 3) (by norm_num)
  rw [pow_one] at h1
  have hp1 := mul_le_mul_of_nonneg_left h1 hp0
  have hp3 := mul_le_mul_of_nonneg_left h3 hp0
  rw [coordinateDerivative_three_hk hsymm]
  set p := homogenizedHeatKernel A (s ^ 2) z
  set u := euclideanNorm z / s
  calc |p * (-((A⁻¹ *ᵥ z) i) / (2 * s ^ 2)) *
        ((A⁻¹ *ᵥ z) j * (A⁻¹ *ᵥ z) k / (4 * (s ^ 2) ^ 2) - A⁻¹ j k / (2 * s ^ 2)) +
        p * ((A⁻¹ j i * (A⁻¹ *ᵥ z) k + (A⁻¹ *ᵥ z) j * A⁻¹ k i) / (4 * (s ^ 2) ^ 2))|
      ≤ p * |-((A⁻¹ *ᵥ z) i) / (2 * s ^ 2)| *
          |(A⁻¹ *ᵥ z) j * (A⁻¹ *ᵥ z) k / (4 * (s ^ 2) ^ 2) - A⁻¹ j k / (2 * s ^ 2)| +
        p * |(A⁻¹ j i * (A⁻¹ *ᵥ z) k + (A⁻¹ *ᵥ z) j * A⁻¹ k i) / (4 * (s ^ 2) ^ 2)| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp0]
    _ ≤ p * ((u / 2) / s) * ((u ^ 2 / 4 + 1 / 2) / s ^ 2) + p * ((u / 2) / s ^ 3) :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hX hp0) hY (abs_nonneg _)
          (mul_nonneg hp0 (by positivity))) (mul_le_mul_of_nonneg_left hZ hp0)
    _ = (p * u ^ 3 / 8 + 3 / 4 * (p * u)) / s ^ 3 := by
        field_simp
        ring
    _ ≤ 2 * (p * (1 + u ^ 4)) / s ^ 3 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith

/-- The factor of `∂ₜP̄`: `|−d/(2s²) + z·A⁻¹z/(4s⁴)| ≤ (d/2 + (|z|/s)²/4)/s²`. -/
private theorem abs_time_factor_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d) :
    |-(d : ℝ) / (2 * s ^ 2) + dot z (A⁻¹ *ᵥ z) / (4 * (s ^ 2) ^ 2)| ≤
      ((d : ℝ) / 2 + (euclideanNorm z / s) ^ 2 / 4) / s ^ 2 := by
  obtain ⟨-, -, -, hq1, hq0⟩ := frame_facts hsymm hA hΛ
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_neg, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2),
    abs_of_pos (by positivity : (0 : ℝ) < 4 * (s ^ 2) ^ 2), abs_of_nonneg (hq0 z)]
  have e : ((d : ℝ) / 2 + (euclideanNorm z / s) ^ 2 / 4) / s ^ 2 =
      (d : ℝ) / (2 * s ^ 2) + euclideanNorm z ^ 2 / (4 * (s ^ 2) ^ 2) := by
    field_simp
  rw [e, euclideanNorm_sq_hk z]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (hq1 z) (by positivity))

/-- `|∂ₜP̄(s², z)| ≤ (d + 2)P̄(s², z)(1 + (|z|/s)⁴)/s²`, on the explicit value. -/
private theorem pw_time {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d) :
    |homogenizedHeatKernel A (s ^ 2) z *
        (-(d : ℝ) / (2 * s ^ 2) + dot z (A⁻¹ *ᵥ z) / (4 * (s ^ 2) ^ 2))| ≤
      ((d : ℝ) + 2) * (homogenizedHeatKernel A (s ^ 2) z * (1 + (euclideanNorm z / s) ^ 4)) /
        s ^ 2 := by
  obtain ⟨-, -, hp, -, -⟩ := frame_facts hsymm hA hΛ
  have hp0 := hp (s ^ 2) (by positivity) z
  have hn : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
  have hu0 : 0 ≤ euclideanNorm z / s := by positivity
  have h2 := pow_le_one_add_pow_four' hu0 (k := 2) (by norm_num)
  have hf := abs_time_factor_le hsymm hA hΛ hs z
  rw [abs_mul, abs_of_nonneg hp0]
  set p := homogenizedHeatKernel A (s ^ 2) z
  set u := euclideanNorm z / s
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp2 := mul_le_mul_of_nonneg_left h2 hp0
  have hu4 : 0 ≤ u ^ 4 := by positivity
  calc p * |-(d : ℝ) / (2 * s ^ 2) + dot z (A⁻¹ *ᵥ z) / (4 * (s ^ 2) ^ 2)|
      ≤ p * (((d : ℝ) / 2 + u ^ 2 / 4) / s ^ 2) := mul_le_mul_of_nonneg_left hf hp0
    _ = ((d : ℝ) / 2 * p + (p * u ^ 2) / 4) / s ^ 2 := by ring
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [mul_nonneg hd (mul_nonneg hp0 hu4), mul_nonneg hp0 hu4]

/-- `|∂ₜ∂_kP̄(s², z)| ≤ (d + 2)P̄(s², z)(1 + (|z|/s)⁴)/s³`, on the explicit value. -/
private theorem pw_time_first {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d)
    (k : Fin d) :
    |homogenizedHeatKernel A (s ^ 2) z *
          (-(d : ℝ) / (2 * s ^ 2) + dot z (A⁻¹ *ᵥ z) / (4 * (s ^ 2) ^ 2)) *
          (-((A⁻¹ *ᵥ z) k) / (2 * s ^ 2)) +
        homogenizedHeatKernel A (s ^ 2) z * ((A⁻¹ *ᵥ z) k / (2 * (s ^ 2) ^ 2))| ≤
      ((d : ℝ) + 2) * (homogenizedHeatKernel A (s ^ 2) z * (1 + (euclideanNorm z / s) ^ 4)) /
        s ^ 3 := by
  obtain ⟨hb, -, hp, -, -⟩ := frame_facts hsymm hA hΛ
  have hp0 := hp (s ^ 2) (by positivity) z
  have hn : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
  have hu0 : 0 ≤ euclideanNorm z / s := by positivity
  have hf := abs_time_factor_le hsymm hA hΛ hs z
  have hX : |-((A⁻¹ *ᵥ z) k) / (2 * s ^ 2)| ≤ (euclideanNorm z / s / 2) / s := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
    have e : (euclideanNorm z / s / 2) / s = euclideanNorm z / (2 * s ^ 2) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (hb z k) (by positivity)
  have hZ : |(A⁻¹ *ᵥ z) k / (2 * (s ^ 2) ^ 2)| ≤ (euclideanNorm z / s / 2) / s ^ 3 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (s ^ 2) ^ 2)]
    have e : (euclideanNorm z / s / 2) / s ^ 3 = euclideanNorm z / (2 * (s ^ 2) ^ 2) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (hb z k) (by positivity)
  have h1 := pow_le_one_add_pow_four' hu0 (k := 1) (by norm_num)
  have h3 := pow_le_one_add_pow_four' hu0 (k := 3) (by norm_num)
  rw [pow_one] at h1
  have hp1 := mul_le_mul_of_nonneg_left h1 hp0
  have hp3 := mul_le_mul_of_nonneg_left h3 hp0
  set p := homogenizedHeatKernel A (s ^ 2) z
  set u := euclideanNorm z / s
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdp1 := mul_le_mul_of_nonneg_left hp1 hd
  have hu4 : 0 ≤ u ^ 4 := by positivity
  calc |p * (-(d : ℝ) / (2 * s ^ 2) + dot z (A⁻¹ *ᵥ z) / (4 * (s ^ 2) ^ 2)) *
          (-((A⁻¹ *ᵥ z) k) / (2 * s ^ 2)) + p * ((A⁻¹ *ᵥ z) k / (2 * (s ^ 2) ^ 2))|
      ≤ p * |-(d : ℝ) / (2 * s ^ 2) + dot z (A⁻¹ *ᵥ z) / (4 * (s ^ 2) ^ 2)| *
          |-((A⁻¹ *ᵥ z) k) / (2 * s ^ 2)| + p * |(A⁻¹ *ᵥ z) k / (2 * (s ^ 2) ^ 2)| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp0]
    _ ≤ p * (((d : ℝ) / 2 + u ^ 2 / 4) / s ^ 2) * ((u / 2) / s) + p * ((u / 2) / s ^ 3) :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hf hp0) hX (abs_nonneg _)
          (mul_nonneg hp0 (by positivity))) (mul_le_mul_of_nonneg_left hZ hp0)
    _ = ((d : ℝ) / 4 * (p * u) + p * u ^ 3 / 8 + p * u / 2) / s ^ 3 := by
        field_simp
        ring
    _ ≤ _ := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [mul_nonneg hd (mul_nonneg hp0 hu4), mul_nonneg hp0 hu4]

/-! ## The derivatives of `Q` (the product rule of the printed step) -/

/-- `∂_i(f − ∑_k c_k g_k) = ∂_if − ∑_k c_k ∂_ig_k` at a point of differentiability. -/
private theorem q70_cd_sub_sum {f : Vec d → ℝ} {g : Fin d → Vec d → ℝ} (c : Fin d → ℝ)
    {z : Vec d} (hf : DifferentiableAt ℝ f z) (hg : ∀ k, DifferentiableAt ℝ (g k) z)
    (i : Fin d) :
    coordinateDerivative i (fun w => f w - ∑ k, c k * g k w) z =
      coordinateDerivative i f z - ∑ k, c k * coordinateDerivative i (g k) z := by
  have h : HasFDerivAt (fun w => f w - ∑ k, c k * g k w)
      (fderiv ℝ f z - ∑ k, c k • fderiv ℝ (g k) z) z :=
    hf.hasFDerivAt.sub (HasFDerivAt.fun_sum fun k _ => (hg k).hasFDerivAt.const_mul (c k))
  unfold coordinateDerivative
  rw [h.fderiv]
  simp [smul_eq_mul]

/-- The coordinate derivative of a translate. -/
private theorem q70_cd_comp_sub (f : Vec d → ℝ) (y z : Vec d) (i : Fin d) :
    coordinateDerivative i (fun x => f (x - y)) z = coordinateDerivative i f (z - y) := by
  unfold coordinateDerivative
  simp only [sub_eq_add_neg]
  rw [fderiv_comp_add_right]

private theorem q70_diff_hk (A : Mat d) (t : ℝ) (z : Vec d) :
    DifferentiableAt ℝ (homogenizedHeatKernel A t) z :=
  (contDiff_homogenizedHeatKernel A t).differentiable (by simp) z

private theorem q70_diff_cd1 {A : Mat d} (hsymm : A.transpose = A) (t : ℝ) (k : Fin d)
    (z : Vec d) : DifferentiableAt ℝ (coordinateDerivative k (homogenizedHeatKernel A t)) z := by
  rw [show coordinateDerivative k (homogenizedHeatKernel A t) =
      fun y => homogenizedHeatKernel A t y * (-((A⁻¹ *ᵥ y) k) / (2 * t)) from
    funext fun y => coordinateDerivative_homogenizedHeatKernel hsymm t y k]
  have h2 : DifferentiableAt ℝ (fun y : Vec d => -((A⁻¹ *ᵥ y) k) / (2 * t)) z := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact (q70_diff_hk A t z).mul h2

private theorem q70_diff_cd2 {A : Mat d} (hsymm : A.transpose = A) (t : ℝ) (j k : Fin d)
    (z : Vec d) : DifferentiableAt ℝ
      (coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t))) z := by
  rw [show coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t)) =
      fun y => homogenizedHeatKernel A t y *
        ((A⁻¹ *ᵥ y) j * (A⁻¹ *ᵥ y) k / (4 * t ^ 2) - A⁻¹ j k / (2 * t)) from
    funext fun y => coordinateDerivative_two_homogenizedHeatKernel hsymm t y j k]
  have h2 : DifferentiableAt ℝ (fun y : Vec d =>
      (A⁻¹ *ᵥ y) j * (A⁻¹ *ᵥ y) k / (4 * t ^ 2) - A⁻¹ j k / (2 * t)) z := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  exact (q70_diff_hk A t z).mul h2

/-- `Q` as a function of `z = x − y`: `P̄(t, z) − ∑_k m_k ∂_kP̄(t, z)`. -/
private def q70Profile (A : Mat d) (m : Vec d) (t : ℝ) (z : Vec d) : ℝ :=
  homogenizedHeatKernel A t z - ∑ k, m k * coordinateDerivative k (homogenizedHeatKernel A t) z

/-- `∂_jQ = ∂_jP̄ − ∑_k m_k ∂_j∂_kP̄`. -/
private theorem q70_cd_profile {A : Mat d} (hsymm : A.transpose = A) (m : Vec d) (t : ℝ)
    (z : Vec d) (j : Fin d) :
    coordinateDerivative j (q70Profile A m t) z =
      coordinateDerivative j (homogenizedHeatKernel A t) z -
        ∑ k, m k * coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t)) z :=
  q70_cd_sub_sum m (q70_diff_hk A t z) (fun k => q70_diff_cd1 hsymm t k z) j

/-- `∂_i∂_jQ = ∂_i∂_jP̄ − ∑_k m_k ∂_i∂_j∂_kP̄`. -/
private theorem q70_cd2_profile {A : Mat d} (hsymm : A.transpose = A) (m : Vec d) (t : ℝ)
    (z : Vec d) (i j : Fin d) :
    coordinateDerivative i (coordinateDerivative j (q70Profile A m t)) z =
      coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) z -
        ∑ k, m k * coordinateDerivative i (coordinateDerivative j (coordinateDerivative k
          (homogenizedHeatKernel A t))) z := by
  have h : coordinateDerivative j (q70Profile A m t) = fun w =>
      coordinateDerivative j (homogenizedHeatKernel A t) w -
        ∑ k, m k * coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t)) w :=
    funext fun w => q70_cd_profile hsymm m t w j
  rw [h]
  exact q70_cd_sub_sum m (q70_diff_cd1 hsymm t j z) (fun k => q70_diff_cd2 hsymm t j k z) i

/-! ## Sums and norms -/

private theorem q70_abs_sum_mul_le {a b : Fin d → ℝ} {α β : ℝ} (ha : ∀ k, |a k| ≤ α)
    (hb : ∀ k, |b k| ≤ β) (hα : 0 ≤ α) : |∑ k, a k * b k| ≤ d * (α * β) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |a k * b k| ≤ ∑ _k : Fin d, α * β := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (ha k) (hb k) (abs_nonneg _) hα
    _ = d * (α * β) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem q70_abs_sub_sum_le {v : ℝ} {a b : Fin d → ℝ} {α β : ℝ} (ha : ∀ k, |a k| ≤ α)
    (hb : ∀ k, |b k| ≤ β) (hα : 0 ≤ α) : |v - ∑ k, a k * b k| ≤ |v| + d * (α * β) :=
  (abs_sub _ _).trans (add_le_add le_rfl (q70_abs_sum_mul_le ha hb hα))

private theorem q70_abs_sub_sum_two_le {v : ℝ} {a b c e : Fin d → ℝ} {α β γ δ : ℝ}
    (ha : ∀ k, |a k| ≤ α) (hb : ∀ k, |b k| ≤ β) (hc : ∀ k, |c k| ≤ γ) (he : ∀ k, |e k| ≤ δ)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) :
    |v - ∑ k, (a k * b k + c k * e k)| ≤ |v| + d * (α * β) + d * (γ * δ) := by
  rw [Finset.sum_add_distrib]
  refine (abs_sub _ _).trans ?_
  have h := abs_add_le (∑ k, a k * b k) (∑ k, c k * e k)
  linarith [q70_abs_sum_mul_le ha hb hα, q70_abs_sum_mul_le hc he hγ]

private theorem q70_norm_le {v : Vec d} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i, |v i| ≤ M) :
    euclideanNorm v ≤ d * M := by
  unfold euclideanNorm euclideanSq dot
  rw [show (d : ℝ) * M = Real.sqrt (((d : ℝ) * M) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
  refine Real.sqrt_le_sqrt ?_
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ d := by exact_mod_cast h0
      nlinarith
  calc ∑ i, v i * v i ≤ ∑ _i : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = d * M ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ((d : ℝ) * M) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hdd (sq_nonneg M)

/-! ## The bounds on `Q` from `|m| ≤ Ct^{1/2}`, `|∂ₜm| ≤ Ct^{-1/2}` -/

/-- The weight `(d + 2)P̄(s², z)(1 + (|z|/s)⁴)`. -/
private def q70W (A : Mat d) (s : ℝ) (z : Vec d) : ℝ :=
  ((d : ℝ) + 2) * (homogenizedHeatKernel A (s ^ 2) z * (1 + (euclideanNorm z / s) ^ 4))

/-- The bounds of `P̄`, `∇P̄`, `∇²P̄`, `∇³P̄` by the weight. -/
private theorem q70_b {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d) :
    0 ≤ q70W A s z ∧ |homogenizedHeatKernel A (s ^ 2) z| ≤ q70W A s z ∧
      (∀ k, |coordinateDerivative k (homogenizedHeatKernel A (s ^ 2)) z| ≤ q70W A s z / s) ∧
      (∀ i j, |coordinateDerivative i (coordinateDerivative j
        (homogenizedHeatKernel A (s ^ 2))) z| ≤ q70W A s z / s ^ 2) ∧
      (∀ i j k, |coordinateDerivative i (coordinateDerivative j (coordinateDerivative k
        (homogenizedHeatKernel A (s ^ 2)))) z| ≤ q70W A s z / s ^ 3) := by
  have hp0 : 0 ≤ homogenizedHeatKernel A (s ^ 2) z :=
    (frame_facts hsymm hA hΛ).2.2.1 _ (by positivity) z
  have hnz : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
  have hu4 : 0 ≤ (euclideanNorm z / s) ^ 4 := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hpu := mul_nonneg hp0 hu4
  have hW0 : 0 ≤ homogenizedHeatKernel A (s ^ 2) z * (1 + (euclideanNorm z / s) ^ 4) :=
    mul_nonneg hp0 (by linarith)
  have hWW' : homogenizedHeatKernel A (s ^ 2) z * (1 + (euclideanNorm z / s) ^ 4) ≤
      q70W A s z := by
    unfold q70W
    nlinarith [mul_nonneg hd0 hW0]
  have hW2 : 2 * (homogenizedHeatKernel A (s ^ 2) z * (1 + (euclideanNorm z / s) ^ 4)) ≤
      q70W A s z := by
    unfold q70W
    nlinarith [mul_nonneg hd0 hW0]
  have hPW : homogenizedHeatKernel A (s ^ 2) z ≤
      homogenizedHeatKernel A (s ^ 2) z * (1 + (euclideanNorm z / s) ^ 4) := by
    nlinarith
  refine ⟨hW0.trans hWW', ?_, fun k => ?_, fun i j => ?_, fun i j k => ?_⟩
  · rw [abs_of_nonneg hp0]
    linarith
  · exact (pw_first hsymm hA hΛ hs z k).trans (div_le_div_of_nonneg_right hWW' hs.le)
  · exact (pw_second hsymm hA hΛ hs z i j).trans
      (div_le_div_of_nonneg_right hWW' (by positivity))
  · exact (pw_third hsymm hA hΛ hs z i j k).trans
      (div_le_div_of_nonneg_right hW2 (by positivity))

/-- `|Q| ≤ (1 + dM)W` when `|m_k| ≤ Ms`. -/
private theorem q70_Q0 {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d)
    {m : Vec d} {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hmk : ∀ k, |m k| ≤ M₁ * s) :
    |q70Profile A m (s ^ 2) z| ≤ (1 + d * M₁) * q70W A s z := by
  obtain ⟨hW0, b0, b1, -, -⟩ := q70_b hsymm hA hΛ hs z
  unfold q70Profile
  refine (q70_abs_sub_sum_le hmk b1 (mul_nonneg hM₁ hs.le)).trans ?_
  have e : M₁ * s * (q70W A s z / s) = M₁ * q70W A s z := by
    field_simp
  rw [e, show (1 + d * M₁) * q70W A s z = q70W A s z + d * (M₁ * q70W A s z) by ring]
  linarith

/-- `|∂_jQ| ≤ (1 + dM)W/s`. -/
private theorem q70_grad {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d)
    {m : Vec d} {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hmk : ∀ k, |m k| ≤ M₁ * s) (j : Fin d) :
    |coordinateDerivative j (q70Profile A m (s ^ 2)) z| ≤ (1 + d * M₁) * q70W A s z / s := by
  obtain ⟨hW0, -, b1, b2, -⟩ := q70_b hsymm hA hΛ hs z
  rw [q70_cd_profile hsymm]
  refine (q70_abs_sub_sum_le hmk (fun k => b2 j k) (mul_nonneg hM₁ hs.le)).trans ?_
  have e : M₁ * s * (q70W A s z / s ^ 2) = M₁ * q70W A s z / s := by
    field_simp
  rw [e, show (1 + d * M₁) * q70W A s z / s = q70W A s z / s + d * (M₁ * q70W A s z / s) by ring]
  linarith [b1 j]

/-- `|∂_i∂_jQ| ≤ (1 + dM)W/s²`. -/
private theorem q70_hess {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d)
    {m : Vec d} {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hmk : ∀ k, |m k| ≤ M₁ * s) (i j : Fin d) :
    |coordinateDerivative i (coordinateDerivative j (q70Profile A m (s ^ 2))) z| ≤
      (1 + d * M₁) * q70W A s z / s ^ 2 := by
  obtain ⟨hW0, -, -, b2, b3⟩ := q70_b hsymm hA hΛ hs z
  rw [q70_cd2_profile hsymm]
  refine (q70_abs_sub_sum_le hmk (fun k => b3 i j k) (mul_nonneg hM₁ hs.le)).trans ?_
  have e : M₁ * s * (q70W A s z / s ^ 3) = M₁ * q70W A s z / s ^ 2 := by
    field_simp
  rw [e, show (1 + d * M₁) * q70W A s z / s ^ 2 =
    q70W A s z / s ^ 2 + d * (M₁ * q70W A s z / s ^ 2) by ring]
  linarith [b2 i j]

/-- `|∂ₜQ| ≤ (1 + 2dM)W/s²` when `|m_k| ≤ Ms` and `|∂ₜm_k| ≤ M/s`, on the explicit value. -/
private theorem q70_time {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d)
    {m m' : Vec d} {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hmk : ∀ k, |m k| ≤ M₁ * s)
    (hm'k : ∀ k, |m' k| ≤ M₁ / s) :
    |homogenizedHeatKernel A (s ^ 2) z *
          (-(d : ℝ) / (2 * s ^ 2) + dot z (A⁻¹ *ᵥ z) / (4 * (s ^ 2) ^ 2)) -
        ∑ k, (m' k * coordinateDerivative k (homogenizedHeatKernel A (s ^ 2)) z +
          m k * (homogenizedHeatKernel A (s ^ 2) z *
            (-(d : ℝ) / (2 * s ^ 2) + dot z (A⁻¹ *ᵥ z) / (4 * (s ^ 2) ^ 2)) *
            (-((A⁻¹ *ᵥ z) k) / (2 * s ^ 2)) +
            homogenizedHeatKernel A (s ^ 2) z * ((A⁻¹ *ᵥ z) k / (2 * (s ^ 2) ^ 2))))| ≤
      (1 + 2 * d * M₁) * q70W A s z / s ^ 2 := by
  obtain ⟨hW0, -, b1, -, -⟩ := q70_b hsymm hA hΛ hs z
  have bt : |homogenizedHeatKernel A (s ^ 2) z *
      (-(d : ℝ) / (2 * s ^ 2) + dot z (A⁻¹ *ᵥ z) / (4 * (s ^ 2) ^ 2))| ≤ q70W A s z / s ^ 2 :=
    pw_time hsymm hA hΛ hs z
  have btk : ∀ k, |homogenizedHeatKernel A (s ^ 2) z *
          (-(d : ℝ) / (2 * s ^ 2) + dot z (A⁻¹ *ᵥ z) / (4 * (s ^ 2) ^ 2)) *
          (-((A⁻¹ *ᵥ z) k) / (2 * s ^ 2)) +
        homogenizedHeatKernel A (s ^ 2) z * ((A⁻¹ *ᵥ z) k / (2 * (s ^ 2) ^ 2))| ≤
      q70W A s z / s ^ 3 := fun k => pw_time_first hsymm hA hΛ hs z k
  refine (q70_abs_sub_sum_two_le hm'k b1 hmk btk (div_nonneg hM₁ hs.le)
    (mul_nonneg hM₁ hs.le)).trans ?_
  have ea : M₁ / s * (q70W A s z / s) = M₁ * q70W A s z / s ^ 2 := by
    field_simp
  have eb : M₁ * s * (q70W A s z / s ^ 3) = M₁ * q70W A s z / s ^ 2 := by
    field_simp
  rw [ea, eb, show (1 + 2 * d * M₁) * q70W A s z / s ^ 2 =
    q70W A s z / s ^ 2 + d * (M₁ * q70W A s z / s ^ 2) + d * (M₁ * q70W A s z / s ^ 2) by ring]
  linarith

end Estimate970

open Estimate970

/-! ## (9.70) -/

/-- **(9.70) from Lemma 9.14** (printed step proved; inputs open), AKM.txt 23257–23266:
"Observe that, as a consequence of (9.63), we obtain the following deterministic decay estimate for
Q: ... t|∂t Q| + t|∇x² Q| + √t|∇x Q| + |Q| ⩽ Ct^{−d/2} exp(−α|x − y|²/(4t)). (9.70)"

Only the first part (9.63) of Lemma 9.14 is used. The product rule on
`Q = P̄(t, x − y) − m(t, y)·∇P̄(t, x − y)` with `|m| ≤ Ct^{1/2}`, `|∂ₜm| ≤ Ct^{-1/2}` and the
bounds `t^{k/2}|∇^kP̄|`, `t|∂ₜP̄|`, `t^{3/2}|∂ₜ∇P̄| ≤ C(1 + (|z|²/t)²)P̄ ≤ Ct^{-d/2}exp(-α|z|²/(4t))`
(FILL: direct computation on the Gaussian, including `∇³P̄`). -/
theorem estimate_9_70_of_lemma_9_14 (h914 : lemma_9_14_statement) : estimate_9_70_statement := by
  intro d hd Λ hΛ α hα
  obtain ⟨C₁, hC₁⟩ := (h914 d hd Λ hΛ).1
  refine ⟨4 * d * (1 + 2 * d * |C₁|) * ((d + 2) * gaussK d Λ α), ?_⟩
  intro P G DxG DyG hdata a t ht x y
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  obtain ⟨hsymm, hA⟩ := homogenizedMatrix_symm_bounds hdata.law hΛ
  have hΛ0 : 0 < Λ := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hmd, hmb⟩ := hC₁ G DxG DyG hdata.family a (s ^ 2) ht y
  have hsq : (s ^ 2) ^ (1 / 2 : ℝ) = s := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
  rw [hsq] at hmb
  set A := homogenizedMatrix P with hAdef
  set M₁ := |C₁| with hM₁
  have hM₁0 : 0 ≤ M₁ := abs_nonneg _
  have hC₁M : C₁ ≤ M₁ := le_abs_self C₁
  set m := greenFirstMoment (G a) (s ^ 2) y with hm
  set m' := deriv (fun τ => greenFirstMoment (G a) τ y) (s ^ 2) with hm'
  have hn0 : 0 ≤ euclideanNorm m := Real.sqrt_nonneg _
  have hn1 : 0 ≤ euclideanNorm m' := Real.sqrt_nonneg _
  have hmn : euclideanNorm m ≤ M₁ * s := by
    nlinarith [mul_nonneg (sq_nonneg s) hn1, mul_le_mul_of_nonneg_right hC₁M hs.le]
  have hm'n : euclideanNorm m' ≤ M₁ / s := by
    rw [le_div_iff₀ hs]
    have h : s * (euclideanNorm m' * s) ≤ s * M₁ := by
      nlinarith [mul_le_mul_of_nonneg_right hC₁M hs.le]
    exact le_of_mul_le_mul_left h hs
  have hmk : ∀ k, |m k| ≤ M₁ * s := fun k =>
    (Real.abs_le_sqrt (sq_apply_le_euclideanSq_hk m k)).trans hmn
  have hm'k : ∀ k, |m' k| ≤ M₁ / s := fun k =>
    (Real.abs_le_sqrt (sq_apply_le_euclideanSq_hk m' k)).trans hm'n
  have hM₁s : 0 ≤ M₁ * s := mul_nonneg hM₁0 hs.le
  have hM₁s' : 0 ≤ M₁ / s := div_nonneg hM₁0 hs.le
  -- the Gaussian weight at `z = x − y`
  set z := x - y with hz
  have hp0 : 0 ≤ homogenizedHeatKernel A (s ^ 2) z :=
    (frame_facts hsymm hA hΛ0).2.2.1 _ (by positivity) z
  have hWE : homogenizedHeatKernel A (s ^ 2) z * (1 + (euclideanNorm z / s) ^ 4) ≤
      gaussK d Λ α * (s ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq z / (4 * s ^ 2)) := by
    have h := hkPoly_le hsymm hA hα (by positivity : (0 : ℝ) < s ^ 2) z
    rwa [weight_eq] at h
  obtain ⟨hW'0, -, -, -, -⟩ := q70_b hsymm hA hΛ0 hs z
  have hWE' : q70W A s z ≤ ((d : ℝ) + 2) * (gaussK d Λ α * (s ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-α * euclideanSq z / (4 * s ^ 2))) := mul_le_mul_of_nonneg_left hWE (by linarith)
  set W' := q70W A s z with hW'
  -- `Q` through its profile
  have e1 : (fun x' => firstMomentHeatKernel A (G a) (s ^ 2) x' y) =
      fun x' => q70Profile A m (s ^ 2) (x' - y) := rfl
  -- `|Q|`
  have hQ0 : |firstMomentHeatKernel A (G a) (s ^ 2) x y| ≤ (1 + d * M₁) * W' := by
    exact q70_Q0 hsymm hA hΛ0 hs z hM₁0 hmk
  -- `√t |∇ₓQ|`
  have hgrad : ∀ j, |gradient (fun x' => firstMomentHeatKernel A (G a) (s ^ 2) x' y) x j| ≤
      (1 + d * M₁) * W' / s := by
    intro j
    rw [e1]
    show |coordinateDerivative j (fun x' => q70Profile A m (s ^ 2) (x' - y)) x| ≤ _
    rw [q70_cd_comp_sub]
    exact q70_grad hsymm hA hΛ0 hs z hM₁0 hmk j
  have hG : s * euclideanNorm (gradient (fun x' => firstMomentHeatKernel A (G a) (s ^ 2) x' y) x)
      ≤ d * ((1 + d * M₁) * W') := by
    have h := q70_norm_le (by positivity) hgrad
    have e : s * (d * ((1 + d * M₁) * W' / s)) = d * ((1 + d * M₁) * W') := by field_simp
    calc _ ≤ s * (d * ((1 + d * M₁) * W' / s)) := mul_le_mul_of_nonneg_left h hs.le
      _ = _ := e
  -- `t |∇ₓ²Q|`
  have hhess : ∀ i j, |coordinateDerivative i (coordinateDerivative j
      (fun x' => firstMomentHeatKernel A (G a) (s ^ 2) x' y)) x| ≤ (1 + d * M₁) * W' / s ^ 2 := by
    intro i j
    rw [e1]
    have e2 : coordinateDerivative j (fun x' => q70Profile A m (s ^ 2) (x' - y)) =
        fun x' => coordinateDerivative j (q70Profile A m (s ^ 2)) (x' - y) :=
      funext fun x' => q70_cd_comp_sub _ y x' j
    rw [e2, q70_cd_comp_sub]
    exact q70_hess hsymm hA hΛ0 hs z hM₁0 hmk i j
  have hH : s ^ 2 * hessianNorm (fun x' => firstMomentHeatKernel A (G a) (s ^ 2) x' y) x ≤
      d * ((1 + d * M₁) * W') := by
    have h := hessianNorm_le_of_abs_le (by positivity) hhess
    have e : s ^ 2 * (d * ((1 + d * M₁) * W' / s ^ 2)) = d * ((1 + d * M₁) * W') := by
      field_simp
    calc _ ≤ s ^ 2 * (d * ((1 + d * M₁) * W' / s ^ 2)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := e
  -- `t |∂ₜQ|`
  have hmkd : ∀ k, HasDerivAt (fun τ => greenFirstMoment (G a) τ y k) (m' k) (s ^ 2) :=
    fun k => hasDerivAt_pi.1 hmd.hasDerivAt k
  have hD := (hasDerivAt_homogenizedHeatKernel_time A ht z).sub
    (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hmkd k).mul
      (hasDerivAt_coordinateDerivative_homogenizedHeatKernel_time hsymm ht z k))
  have hD' : HasDerivAt (fun τ => firstMomentHeatKernel A (G a) τ x y) _ (s ^ 2) := hD
  have hT : s ^ 2 * |deriv (fun τ => firstMomentHeatKernel A (G a) τ x y) (s ^ 2)| ≤
      (1 + 2 * d * M₁) * W' := by
    rw [hD'.deriv]
    have h3 := q70_time hsymm hA hΛ0 hs z hM₁0 hmk hm'k
    have e : s ^ 2 * ((1 + 2 * d * M₁) * W' / s ^ 2) = (1 + 2 * d * M₁) * W' := by field_simp
    calc _ ≤ s ^ 2 * ((1 + 2 * d * M₁) * W' / s ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := e
  -- assembly
  rw [Real.sqrt_sq hs.le]
  have hc : 0 ≤ 4 * (d : ℝ) * (1 + 2 * d * M₁) := by positivity
  have hx1 : 0 ≤ ((d : ℝ) - 1) * W' := mul_nonneg (by linarith) hW'0
  have hx2 : 0 ≤ (2 * (d : ℝ) ^ 2 - d) * (M₁ * W') :=
    mul_nonneg (by nlinarith) (mul_nonneg hM₁0 hW'0)
  calc _ ≤ 4 * (d : ℝ) * (1 + 2 * d * M₁) * W' := by nlinarith
    _ ≤ 4 * (d : ℝ) * (1 + 2 * d * M₁) * (((d : ℝ) + 2) * (gaussK d Λ α *
          (s ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq z / (4 * s ^ 2)))) :=
        mul_le_mul_of_nonneg_left hWE' hc
    _ = _ := by ring

end QSH
