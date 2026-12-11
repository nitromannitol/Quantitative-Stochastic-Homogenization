import QuantitativeStochasticHomogenization.Ch09.HomogenizedKernel
import QuantitativeStochasticHomogenization.Ch09.Sec02.Estimates966970Of
import QuantitativeStochasticHomogenization.AppD.LemmaD3
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Product
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds

/-!
# Lemma 9.14, `d = 2`: the kernel `P̄(1, ·)` is in `H²` with mass one

AKM.txt 23207–23213 (proof of Lemma 9.14, `d = 2`): "Once we prove (9.69), we may apply (4.7) and
Remark 4.28 obtain that, in dimension d = 2, …". Remark 4.28 (AKM.txt 12097–12104) is stated for
`f ∈ H²(ℝ²)` with `∫ f = 1`; the kernel used there is `f = P̄(1, ·)`.

Filled gap (not printed): `P̄(1, ·) ∈ H²(ℝ^d)`, `∫ P̄(1, ·) = 1`, and the two conditions added by
erratum E-4.28-f, (A1) `∇f ∈ L¹` and (A2) `∫ |z||f(z)| dz < ∞`, for the classical derivatives `g`
(`IsSobolevFamily 2 f g`, AppD/LemmaD3), stated with the explicit conditions.
The weak derivatives are the classical ones (`hasWeakPartialDerivative_of_contDiff`, from the
product rule `hasWeakPartialDerivative_mul_smooth` with the constant `1`); they are in `L²` since
`|∂^l P̄(1, x)| ≤ c(1 + |x|²)P̄(1, x)` for `|l| ≤ 2` (also giving (A1), and (A2) from `|z| ≤ 1 + |z|²`) (the formulas
`coordinateDerivative_homogenizedHeatKernel`, `coordinateDerivative_two_homogenizedHeatKernel`) and
the Gaussian bounds of `Ch09/HomogenizedKernel.lean`; the mass is `integral_homogenizedHeatKernel`.

| step | Lean | status |
|---|---|---|
| weak derivative of a smooth function on `ℝ^d` | `hasWeakPartialDerivative_of_contDiff` | proved |
| `L²` under `c(1 + |x|²)P̄(1, x)` | `memLp_two_of_le_homogenizedHeatKernel_one` | proved |
| `P̄(1, ·) ∈ H²`, `∫ P̄(1, ·) = 1` | `isSobolevFamily_homogenizedHeatKernel_one`, `integral_homogenizedHeatKernel` | proved (filled gap) |
| (A1) `∂_iP̄(1, ·) ∈ L¹`, (A2) `∫ |z|P̄(1, z) dz < ∞` (erratum E-4.28-f) | `integrable_coordinateDerivative_homogenizedHeatKernel_one`, `integrable_euclideanNorm_mul_homogenizedHeatKernel_one` | proved (filled gap) |
| all four, for `A` and for `ā = homogenizedMatrix P` | `homogenizedHeatKernel_one_remark428_hyps`, `homogenizedMatrix_heatKernel_one_remark428_hyps` | proved (filled gap) |
-/

open MeasureTheory Set Filter
open scoped Matrix

noncomputable section

namespace QSH

namespace Lemma914

variable {d : ℕ}

/-- The classical partial derivative of a smooth function on `ℝ^d` is its weak partial derivative
(the product rule `hasWeakPartialDerivative_mul_smooth` with the constant `1`). -/
theorem hasWeakPartialDerivative_of_contDiff {h : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (i : Fin d) : HasWeakPartialDerivative univ i h (coordinateDerivative i h) := by
  have h1 : HasWeakPartialDerivative univ i (fun _ : Vec d => (1 : ℝ)) (fun _ => 0) := by
    refine ⟨(locallyIntegrable_const _).locallyIntegrableOn _,
      (locallyIntegrable_const _).locallyIntegrableOn _, fun ψ hψ => ?_⟩
    simp only [Measure.restrict_univ, one_mul, zero_mul, integral_zero, neg_zero]
    exact integral_coordinateDerivative_eq_zero hψ i
  have h2 := hasWeakPartialDerivative_mul_smooth h1 hh
  simpa only [one_mul, mul_zero, zero_add] using h2

/-- Iterated classical derivatives of a smooth function are smooth. -/
theorem contDiff_foldr_coordinateDerivative {h : Vec d → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (l : List (Fin d)) : ContDiff ℝ (⊤ : ℕ∞) (l.foldr coordinateDerivative h) := by
  induction l with
  | nil => exact hh
  | cons i l ih => exact contDiff_coordinateDerivative_top ih i

/-- A continuous function under `c(1 + |x|²)P̄(1, x)` is in `L²(ℝ^d)`. -/
theorem memLp_two_of_le_homogenizedHeatKernel_one {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {f : Vec d → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ x, |f x| ≤ c * ((1 + euclideanSq x) * homogenizedHeatKernel A 1 x)) :
    MemLp f 2 volume := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hp0 : ∀ x, 0 ≤ homogenizedHeatKernel A 1 x := fun x =>
    homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) one_pos x
  have hα : (Λ⁻¹ / 2) ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, by linarith [inv_pos.mpr hΛ]⟩
  obtain ⟨K, hK, hKb⟩ := exists_homogenizedHeatKernel_le hsymm hA hα
  obtain ⟨C, hC, hCb⟩ := exists_poly_mul_homogenizedHeatKernel_le hsymm hA hα
    (c₀ := 1) (c₁ := 2) (c₂ := 1) zero_le_one zero_le_two zero_le_one
  have hP1 : ∀ x, homogenizedHeatKernel A 1 x ≤ K := fun x => by
    have := hKb 1 one_pos x
    rw [Real.one_rpow, mul_one] at this
    exact this.trans (mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 (by
      have := euclideanSq_nonneg_hk x
      have : 0 ≤ Λ⁻¹ / 2 * euclideanSq x / 4 := by positivity
      linarith)))
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine integrable_of_le_gaussian (hf.pow 2) (by positivity : (0 : ℝ) < Λ⁻¹ / 2) one_pos
    (C := c ^ 2 * K * C) fun x => ?_
  have hx0 := euclideanSq_nonneg_hk x
  have hb : homogenizedHeatKernel A 1 x *
      (1 + 2 * (euclideanSq x / 1) + 1 * (euclideanSq x / 1) ^ 2) ≤
      C * 1 ^ (-(d : ℝ) / 2) * Real.exp (-(Λ⁻¹ / 2) * euclideanSq x / (4 * 1)) := hCb 1 one_pos x
  rw [div_one, Real.one_rpow] at hb
  have e1 : |f x ^ 2| = |f x| ^ 2 := by rw [abs_pow]
  rw [e1]
  have hfx := h x
  have hq : 0 ≤ (1 + euclideanSq x) * homogenizedHeatKernel A 1 x :=
    mul_nonneg (by linarith) (hp0 x)
  calc |f x| ^ 2 ≤ (c * ((1 + euclideanSq x) * homogenizedHeatKernel A 1 x)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hfx 2
    _ = c ^ 2 * homogenizedHeatKernel A 1 x *
          (homogenizedHeatKernel A 1 x * (1 + 2 * euclideanSq x + 1 * euclideanSq x ^ 2)) := by
        ring
    _ ≤ c ^ 2 * K * (C * 1 * Real.exp (-(Λ⁻¹ / 2) * euclideanSq x / (4 * 1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hP1 x) (sq_nonneg c)) hb
          (mul_nonneg (hp0 x) (by positivity)) (mul_nonneg (sq_nonneg c) hK)
    _ = c ^ 2 * K * C * Real.exp (-(Λ⁻¹ / 2) * euclideanSq x / (4 * 1)) := by ring

/-- `|x| ≤ 1 + |x|²`. -/
theorem euclideanNorm_le_one_add_euclideanSq (x : Vec d) : euclideanNorm x ≤ 1 + euclideanSq x := by
  have h2 := euclideanNorm_sq_hk x
  have h0 : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (euclideanNorm x - 1)]

/-- `|∂_iP̄(1, x)| ≤ (1 + |x|²)P̄(1, x)`. -/
theorem abs_coordinateDerivative_homogenizedHeatKernel_one_le {A : Mat d}
    (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) (x : Vec d) (i : Fin d) :
    |coordinateDerivative i (homogenizedHeatKernel A 1) x| ≤
      1 * ((1 + euclideanSq x) * homogenizedHeatKernel A 1 x) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hp0 : 0 ≤ homogenizedHeatKernel A 1 x :=
    homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) one_pos x
  rw [coordinateDerivative_homogenizedHeatKernel hsymm, abs_mul, abs_of_nonneg hp0, one_mul,
    mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hp0
  rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 * 1)]
  have := (abs_inv_mulVec_apply_le hQ hlam hinv x i).trans (euclideanNorm_le_one_add_euclideanSq x)
  linarith [abs_nonneg ((A⁻¹ *ᵥ x) i)]

/-- **`P̄(1, ·) ∈ H²(ℝ^d)`** with its classical derivatives (filled gap, not printed). -/
theorem isSobolevFamily_homogenizedHeatKernel_one {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) :
    IsSobolevFamily 2 (homogenizedHeatKernel A 1)
      (fun l => l.foldr coordinateDerivative (homogenizedHeatKernel A 1)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hp0 : ∀ x, 0 ≤ homogenizedHeatKernel A 1 x := fun x =>
    homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) one_pos x
  have hs : ContDiff ℝ (⊤ : ℕ∞) (homogenizedHeatKernel A 1) :=
    (contDiff_homogenizedHeatKernel A 1).of_le le_top
  refine ⟨rfl, fun l hl => ?_, fun l i _ => ?_⟩
  · have hcont := (contDiff_foldr_coordinateDerivative hs l).continuous
    rcases l with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
    · refine memLp_two_of_le_homogenizedHeatKernel_one hsymm hA hΛ hcont (c := 1) fun x => ?_
      simp only [List.foldr_nil]
      rw [abs_of_nonneg (hp0 x), one_mul]
      exact le_mul_of_one_le_left (hp0 x) (by linarith [euclideanSq_nonneg_hk x])
    · exact memLp_two_of_le_homogenizedHeatKernel_one hsymm hA hΛ hcont (c := 1) fun x =>
        abs_coordinateDerivative_homogenizedHeatKernel_one_le hsymm hA x i
    · refine memLp_two_of_le_homogenizedHeatKernel_one hsymm hA hΛ hcont (c := 1) fun x => ?_
      simp only [List.foldr_cons, List.foldr_nil]
      rw [coordinateDerivative_two_homogenizedHeatKernel hsymm, abs_mul, abs_of_nonneg (hp0 x),
        one_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hp0 x)
      have hi := abs_inv_mulVec_apply_le hQ hlam hinv x i
      have hj := abs_inv_mulVec_apply_le hQ hlam hinv x j
      have hij := abs_inv_apply_le_one hQ hlam hinv i j
      have h2 := euclideanNorm_sq_hk x
      have hpr : |(A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j| ≤ euclideanSq x := by
        rw [abs_mul, ← h2, sq]
        exact mul_le_mul hi hj (abs_nonneg _) (Real.sqrt_nonneg _)
      calc |(A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j / (4 * 1 ^ 2) - A⁻¹ i j / (2 * 1)|
          ≤ |(A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j / (4 * 1 ^ 2)| + |A⁻¹ i j / (2 * 1)| := abs_sub _ _
        _ = |(A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j| / 4 + |A⁻¹ i j| / 2 := by
            rw [abs_div, abs_div]; norm_num
        _ ≤ 1 + euclideanSq x := by linarith [euclideanSq_nonneg_hk x]
    · simp at hl
  · exact hasWeakPartialDerivative_of_contDiff (contDiff_foldr_coordinateDerivative hs l) i

/-- (A1) for `f = P̄(1, ·)`: `∂_iP̄(1, ·) ∈ L¹(ℝ^d)`. -/
theorem integrable_coordinateDerivative_homogenizedHeatKernel_one {A : Mat d}
    (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ)
    (i : Fin d) : Integrable (coordinateDerivative i (homogenizedHeatKernel A 1)) :=
  integrable_of_le_homogenizedHeatKernel hsymm hA hΛ one_pos
    (contDiff_coordinateDerivative_top ((contDiff_homogenizedHeatKernel A 1).of_le le_top)
      i).continuous zero_le_one fun x => by
    rw [div_one]; exact abs_coordinateDerivative_homogenizedHeatKernel_one_le hsymm hA x i

/-- (A2) for `f = P̄(1, ·)`: `∫ |z| P̄(1, z) dz < ∞`. -/
theorem integrable_euclideanNorm_mul_homogenizedHeatKernel_one {A : Mat d}
    (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) :
    Integrable (fun z => euclideanNorm z * homogenizedHeatKernel A 1 z) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hn : Continuous fun z : Vec d => euclideanNorm z := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  refine integrable_of_le_homogenizedHeatKernel hsymm hA hΛ one_pos
    (hn.mul (contDiff_homogenizedHeatKernel A 1).continuous) zero_le_one fun x => ?_
  have hp0 : 0 ≤ homogenizedHeatKernel A 1 x :=
    homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) one_pos x
  rw [div_one, one_mul, abs_mul, abs_of_nonneg (show 0 ≤ euclideanNorm x from Real.sqrt_nonneg _),
    abs_of_nonneg hp0]
  exact mul_le_mul_of_nonneg_right (euclideanNorm_le_one_add_euclideanSq x) hp0

/-- **The hypotheses of Remark 4.28 (erratum E-4.28-f form) for `f = P̄(1, ·)`** (filled gap, not
printed), for a symmetric `A` with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²`: with `g` the classical derivatives,
`IsSobolevFamily 2 f g`, `∫ f = 1`, (A1) `∀ i, g [i] ∈ L¹` and (A2) `∫ |z| |f(z)| dz < ∞`. -/
theorem homogenizedHeatKernel_one_remark428_hyps {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) :
    ∃ g : List (Fin d) → Vec d → ℝ, IsSobolevFamily 2 (homogenizedHeatKernel A 1) g ∧
      ∫ x, homogenizedHeatKernel A 1 x = 1 ∧ (∀ i : Fin d, Integrable (g [i])) ∧
      Integrable (fun z => euclideanNorm z * homogenizedHeatKernel A 1 z) :=
  ⟨_, isSobolevFamily_homogenizedHeatKernel_one hsymm hA hΛ,
    integral_homogenizedHeatKernel hsymm hA one_pos,
    fun i => integrable_coordinateDerivative_homogenizedHeatKernel_one hsymm hA hΛ i,
    integrable_euclideanNorm_mul_homogenizedHeatKernel_one hsymm hA hΛ⟩

/-- **The hypotheses of Remark 4.28 for `f = P̄(1, ·)`, `P̄` the heat kernel of `ā`** (filled gap,
not printed), for every law with `LawHypotheses` and `1 ≤ Λ`. -/
theorem homogenizedMatrix_heatKernel_one_remark428_hyps {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) :
    ∃ g : List (Fin d) → Vec d → ℝ,
      IsSobolevFamily 2 (homogenizedHeatKernel (homogenizedMatrix P) 1) g ∧
      ∫ x, homogenizedHeatKernel (homogenizedMatrix P) 1 x = 1 ∧
      (∀ i : Fin d, Integrable (g [i])) ∧
      Integrable (fun z => euclideanNorm z * homogenizedHeatKernel (homogenizedMatrix P) 1 z) := by
  obtain ⟨hsymm, hA⟩ := Estimate970.homogenizedMatrix_symm_bounds hP hΛ
  exact homogenizedHeatKernel_one_remark428_hyps hsymm hA (by linarith)

end Lemma914

end QSH
