import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display92

/-!
# Lemma 9.19, Step 1: the bounds (9.90) on `Q`

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, p. 384:

"and, by (9.70), t′|∇_z²Q(t′, z, y)| + t′|∂_tQ(t′, z, y)| + (t′)^{3/2}|∇_z∂_tQ(t′, z, y)| ⩽
CΦ(t′/β, z − y). (9.90)"

The first two terms are (9.70) (`estimate_9_70_of_lemma_9_14`, from (9.63) of Lemma 9.14) at the
exponent `β`. Filled gap: (9.70) has no term `∇_z∂_tQ`; its bound is proved here by the same
computation as (9.70), from (9.63) (`|m| ≤ C(t′)^{1/2}`, `|∂ₜm| ≤ C(t′)^{−1/2}`) and the product rule
on `∂ₜ∂_{z_k}Q = ∂ₜ∂_kP̄ − ∑_j (∂ₜm_j ∂_k∂_jP̄ + m_j ∂ₜ∂_k∂_jP̄)` (`kernelCoeffBTime_eq`), with
`∂ₜ∂_kP̄` and `∂ₜ∂_k∂_jP̄` from the heat equation (8.46) and Schwarz (`sliceT_sliceD_kernelST`,
`sliceT_sliceD_sliceD_kernelST`), which need the fourth derivatives of `P̄` (`pw_fourth`,
`display_9_90_fourth`: `|∇⁴P̄(t′, w)| ≤ C(t′)^{−2}Φ(t′/β, w)`, direct computation). The bound
`(t′)^{1/2}|∇_zQ| ≤ CΦ` (in (9.70)) is restated in the same form for `∂_{z_k}Q` (`kernelCoeffB`),
as (9.96) uses it.

* `display_9_90_Q`: the three bounds, with one constant, for every coefficient field and `t′ > 0`.
-/

open MeasureTheory Set Filter
open scoped Topology Matrix

noncomputable section

namespace QSH

namespace Lemma919

open Estimate970

variable {d : ℕ}

/-! ## The fourth derivatives of `P̄` -/

/-- **The fourth derivatives of `P̄`** (filled gap): `∂_l` of the formula for `∂_i∂_j∂_kP̄`. -/
theorem coordinateDerivative_four_hk {A : Mat d} (hsymm : A.transpose = A) (t : ℝ)
    (x : Vec d) (l i j k : Fin d) :
    coordinateDerivative l (coordinateDerivative i (coordinateDerivative j (coordinateDerivative k
        (homogenizedHeatKernel A t)))) x =
      homogenizedHeatKernel A t x * (-((A⁻¹ *ᵥ x) l) / (2 * t)) * (-((A⁻¹ *ᵥ x) i) / (2 * t)) *
          ((A⁻¹ *ᵥ x) j * (A⁻¹ *ᵥ x) k / (4 * t ^ 2) - A⁻¹ j k / (2 * t)) +
        homogenizedHeatKernel A t x * (-(A⁻¹ i l) / (2 * t)) *
          ((A⁻¹ *ᵥ x) j * (A⁻¹ *ᵥ x) k / (4 * t ^ 2) - A⁻¹ j k / (2 * t)) +
        homogenizedHeatKernel A t x * (-((A⁻¹ *ᵥ x) i) / (2 * t)) *
          ((A⁻¹ j l * (A⁻¹ *ᵥ x) k + (A⁻¹ *ᵥ x) j * A⁻¹ k l) / (4 * t ^ 2)) +
        (homogenizedHeatKernel A t x * (-((A⁻¹ *ᵥ x) l) / (2 * t)) *
            ((A⁻¹ j i * (A⁻¹ *ᵥ x) k + (A⁻¹ *ᵥ x) j * A⁻¹ k i) / (4 * t ^ 2)) +
          homogenizedHeatKernel A t x *
            ((A⁻¹ j i * A⁻¹ k l + A⁻¹ j l * A⁻¹ k i) / (4 * t ^ 2))) := by
  have hP : ContDiff ℝ (⊤ : ℕ∞) (homogenizedHeatKernel A t) :=
    (contDiff_homogenizedHeatKernel A t).of_le le_top
  have hdiff : DifferentiableAt ℝ (coordinateDerivative i (coordinateDerivative j
      (coordinateDerivative k (homogenizedHeatKernel A t)))) x :=
    ((contDiff_top_coordinateDerivative (contDiff_top_coordinateDerivative
      (contDiff_top_coordinateDerivative hP k) j) i).differentiable (by simp)) x
  have hfun : coordinateDerivative i (coordinateDerivative j (coordinateDerivative k
      (homogenizedHeatKernel A t))) = fun y =>
        homogenizedHeatKernel A t y * (-((A⁻¹ *ᵥ y) i) / (2 * t)) *
          ((A⁻¹ *ᵥ y) j * (A⁻¹ *ᵥ y) k / (4 * t ^ 2) - A⁻¹ j k / (2 * t)) +
        homogenizedHeatKernel A t y *
          ((A⁻¹ j i * (A⁻¹ *ᵥ y) k + (A⁻¹ *ᵥ y) j * A⁻¹ k i) / (4 * t ^ 2)) :=
    funext fun y => coordinateDerivative_three_hk hsymm t y i j k
  rw [hfun] at hdiff ⊢
  refine coordinateDerivative_eq_of_hasDerivAt_line hdiff ?_
  have hl : HasDerivAt (fun s : ℝ => x + s • unitVector l) (unitVector l) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector l)).const_add x
  have hi := hasDerivAt_mulVec_apply A⁻¹ hl i
  have hj := hasDerivAt_mulVec_apply A⁻¹ hl j
  have hk := hasDerivAt_mulVec_apply A⁻¹ hl k
  have hPl := hasDerivAt_homogenizedHeatKernel_line hsymm t x l
  have hX := hi.neg.div_const (2 * t)
  have hY := ((hj.mul hk).div_const (4 * t ^ 2)).sub_const (A⁻¹ j k / (2 * t))
  have hZ := ((hk.const_mul (A⁻¹ j i)).add (hj.mul_const (A⁻¹ k i))).div_const (4 * t ^ 2)
  have h := ((hPl.mul hX).mul hY).add (hPl.mul hZ)
  convert h using 1
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.add_apply, zero_smul, add_zero,
    mulVec_unitVector_apply_hk]
  ring

/-- `|∂_l∂_i∂_j∂_kP̄(s², z)| ≤ 2P̄(s², z)(1 + (|z|/s)⁴)/s⁴`. Filled gap. -/
theorem pw_fourth {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {s : ℝ} (hs : 0 < s) (z : Vec d)
    (l i j k : Fin d) :
    |coordinateDerivative l (coordinateDerivative i (coordinateDerivative j (coordinateDerivative k
        (homogenizedHeatKernel A (s ^ 2))))) z| ≤
      2 * (homogenizedHeatKernel A (s ^ 2) z * (1 + (euclideanNorm z / s) ^ 4)) / s ^ 4 := by
  obtain ⟨hb, hA1, hp, -, -⟩ := frame_facts hsymm hA hΛ
  have hp0 := hp (s ^ 2) (by positivity) z
  have hn : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
  have hu0 : 0 ≤ euclideanNorm z / s := by positivity
  have hX : ∀ a, |-((A⁻¹ *ᵥ z) a) / (2 * s ^ 2)| ≤ (euclideanNorm z / s / 2) / s := fun a => by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
    have e : (euclideanNorm z / s / 2) / s = euclideanNorm z / (2 * s ^ 2) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (hb z a) (by positivity)
  have hW : |-(A⁻¹ i l) / (2 * s ^ 2)| ≤ (1 / 2) / s ^ 2 := by
    rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
    have e : (1 / 2 : ℝ) / s ^ 2 = 1 / (2 * s ^ 2) := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (hA1 i l) (by positivity)
  have hY := abs_second_factor_le hsymm hA hΛ hs z j k
  have hZ : ∀ c, |(A⁻¹ j c * (A⁻¹ *ᵥ z) k + (A⁻¹ *ᵥ z) j * A⁻¹ k c) / (4 * (s ^ 2) ^ 2)| ≤
      (euclideanNorm z / s / 2) / s ^ 3 := fun c => by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (s ^ 2) ^ 2)]
    have e : (euclideanNorm z / s / 2) / s ^ 3 = 2 * euclideanNorm z / (4 * (s ^ 2) ^ 2) := by
      field_simp
      ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc |A⁻¹ j c * (A⁻¹ *ᵥ z) k + (A⁻¹ *ᵥ z) j * A⁻¹ k c|
        ≤ |A⁻¹ j c| * |(A⁻¹ *ᵥ z) k| + |(A⁻¹ *ᵥ z) j| * |A⁻¹ k c| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ 1 * euclideanNorm z + euclideanNorm z * 1 :=
          add_le_add (mul_le_mul (hA1 j c) (hb z k) (abs_nonneg _) zero_le_one)
            (mul_le_mul (hb z j) (hA1 k c) (abs_nonneg _) hn)
      _ = 2 * euclideanNorm z := by ring
  have hZl : |(A⁻¹ j i * A⁻¹ k l + A⁻¹ j l * A⁻¹ k i) / (4 * (s ^ 2) ^ 2)| ≤ (1 / 2) / s ^ 4 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (s ^ 2) ^ 2)]
    have e : (1 / 2 : ℝ) / s ^ 4 = 2 / (4 * (s ^ 2) ^ 2) := by
      field_simp
      ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc |A⁻¹ j i * A⁻¹ k l + A⁻¹ j l * A⁻¹ k i|
        ≤ |A⁻¹ j i| * |A⁻¹ k l| + |A⁻¹ j l| * |A⁻¹ k i| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ 1 * 1 + 1 * 1 :=
          add_le_add (mul_le_mul (hA1 j i) (hA1 k l) (abs_nonneg _) zero_le_one)
            (mul_le_mul (hA1 j l) (hA1 k i) (abs_nonneg _) zero_le_one)
      _ = 2 := by ring
  rw [coordinateDerivative_four_hk hsymm]
  set p := homogenizedHeatKernel A (s ^ 2) z
  set u := euclideanNorm z / s
  set Xl := -((A⁻¹ *ᵥ z) l) / (2 * s ^ 2)
  set Xi := -((A⁻¹ *ᵥ z) i) / (2 * s ^ 2)
  set W := -(A⁻¹ i l) / (2 * s ^ 2)
  set Y := (A⁻¹ *ᵥ z) j * (A⁻¹ *ᵥ z) k / (4 * (s ^ 2) ^ 2) - A⁻¹ j k / (2 * s ^ 2)
  set Yl := (A⁻¹ j l * (A⁻¹ *ᵥ z) k + (A⁻¹ *ᵥ z) j * A⁻¹ k l) / (4 * (s ^ 2) ^ 2)
  set Z := (A⁻¹ j i * (A⁻¹ *ᵥ z) k + (A⁻¹ *ᵥ z) j * A⁻¹ k i) / (4 * (s ^ 2) ^ 2)
  set Zl := (A⁻¹ j i * A⁻¹ k l + A⁻¹ j l * A⁻¹ k i) / (4 * (s ^ 2) ^ 2)
  have hXl := hX l
  have hXi := hX i
  have hYl := hZ l
  have hZi := hZ i
  have a1 : |p * Xl * Xi * Y| ≤ p * ((u / 2) / s) * ((u / 2) / s) * ((u ^ 2 / 4 + 1 / 2) / s ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hXl hp0) hXi (abs_nonneg _)
      (by positivity)) hY (abs_nonneg _) (by positivity)
  have a2 : |p * W * Y| ≤ p * ((1 / 2) / s ^ 2) * ((u ^ 2 / 4 + 1 / 2) / s ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hW hp0) hY (abs_nonneg _) (by positivity)
  have a3 : |p * Xi * Yl| ≤ p * ((u / 2) / s) * ((u / 2) / s ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hXi hp0) hYl (abs_nonneg _) (by positivity)
  have a4 : |p * Xl * Z| ≤ p * ((u / 2) / s) * ((u / 2) / s ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hXl hp0) hZi (abs_nonneg _) (by positivity)
  have a5 : |p * Zl| ≤ p * ((1 / 2) / s ^ 4) := by
    rw [abs_mul, abs_of_nonneg hp0]
    exact mul_le_mul_of_nonneg_left hZl hp0
  have hq : u ^ 4 / 16 + 3 * u ^ 2 / 4 + 3 / 4 ≤ 2 * (1 + u ^ 4) := by
    nlinarith [sq_nonneg (u ^ 2 - 1)]
  calc |p * Xl * Xi * Y + p * W * Y + p * Xi * Yl + (p * Xl * Z + p * Zl)|
      ≤ |p * Xl * Xi * Y| + |p * W * Y| + |p * Xi * Yl| + (|p * Xl * Z| + |p * Zl|) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans le_rfl) le_rfl)) (abs_add_le _ _))
    _ ≤ p * ((u / 2) / s) * ((u / 2) / s) * ((u ^ 2 / 4 + 1 / 2) / s ^ 2) +
          p * ((1 / 2) / s ^ 2) * ((u ^ 2 / 4 + 1 / 2) / s ^ 2) +
          p * ((u / 2) / s) * ((u / 2) / s ^ 3) +
          (p * ((u / 2) / s) * ((u / 2) / s ^ 3) + p * ((1 / 2) / s ^ 4)) := by
        gcongr
    _ = p * (u ^ 4 / 16 + 3 * u ^ 2 / 4 + 3 / 4) / s ^ 4 := by
        field_simp
        ring
    _ ≤ 2 * (p * (1 + u ^ 4)) / s ^ 4 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [mul_le_mul_of_nonneg_left hq hp0]

/-- **`∇⁴P̄`**: `|∂_l∂_i∂_j∂_kP̄(t, w)| ≤ C t^{−2}Φ(t/β, w)`. Filled gap (for `∇∂ₜQ` in (9.90)). -/
theorem display_9_90_fourth {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹) {t : ℝ} (ht : 0 < t)
    (w : Vec d) (l i j k : Fin d) :
    |coordinateDerivative l (coordinateDerivative i (coordinateDerivative j (coordinateDerivative k
        (homogenizedHeatKernel A t)))) w| ≤
      2 * gaussK d Λ β * t ^ (-((4 : ℕ) : ℝ) / 2) * phiShort β t w := by
  have hΛ : 0 < Λ := inv_pos.mp (hβ.1.trans hβ.2)
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h1 := pw_fourth hsymm hA hΛ hs0 w l i j k
  rw [Real.sq_sqrt ht.le] at h1
  have h2 := weight_sqrt_le hsymm hA hβ ht w
  have e := sqrt_pow_inv_eq_rpow ht 4
  rw [neg_div, ← e]
  have hs4 : 0 < Real.sqrt t ^ 4 := by positivity
  calc _ ≤ 2 * (homogenizedHeatKernel A t w * (1 + (euclideanNorm w / Real.sqrt t) ^ 4)) /
          Real.sqrt t ^ 4 := h1
    _ ≤ 2 * (gaussK d Λ β * phiShort β t w) / Real.sqrt t ^ 4 :=
        div_le_div_of_nonneg_right (by linarith) hs4.le
    _ = _ := by field_simp

/-! ## `∂ₜ∂_kP̄` and `∂ₜ∂_k∂_jP̄` -/

/-- `∂_k` of `∑_{a,b} ā_{ab} f_{ab}`. -/
theorem coordinateDerivative_double_sum (A : Mat d) {f : Fin d → Fin d → Vec d → ℝ}
    (hf : ∀ a b, Differentiable ℝ (f a b)) (k : Fin d) (w : Vec d) :
    coordinateDerivative k (fun x' => ∑ a : Fin d, ∑ b : Fin d, A a b * f a b x') w =
      ∑ a : Fin d, ∑ b : Fin d, A a b * coordinateDerivative k (f a b) w := by
  have e2 : (fun x' => ∑ a : Fin d, ∑ b : Fin d, A a b * f a b x') =
      fun x' => ∑ a ∈ Finset.univ, (1 : ℝ) * ∑ b : Fin d, A a b * f a b x' := by
    funext x'
    simp
  rw [e2, coordinateDerivative_sum_const_mul Finset.univ (fun _ => (1 : ℝ))
    (G := fun a x' => ∑ b : Fin d, A a b * f a b x')
    (fun a => Differentiable.fun_sum fun b _ => (hf a b).const_mul _) k w]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [one_mul]
  exact coordinateDerivative_sum_const_mul Finset.univ (A a) (G := f a) (hf a) k w

/-- **`∂ₜ∂_k∂_jP̄ = ∑_{a,b} ā_{ab}∂_k∂_a∂_b∂_jP̄`**, by Schwarz and the heat equation (8.46). -/
theorem sliceT_sliceD_sliceD_kernelST {A : Mat d} (hsymm : A.transpose = A)
    (hdet : IsUnit A.det) {t : ℝ} (ht : 0 < t) (w : Vec d) (k j : Fin d) :
    sliceT (sliceD k (sliceD j (kernelST A))) (t, w) =
      ∑ a : Fin d, ∑ b : Fin d, A a b * coordinateDerivative k (coordinateDerivative a
        (coordinateDerivative b (coordinateDerivative j (homogenizedHeatKernel A t)))) w := by
  have hP : ContDiff ℝ (⊤ : ℕ∞) (homogenizedHeatKernel A t) :=
    (contDiff_homogenizedHeatKernel A t).of_le le_top
  have hD3 : ∀ a b, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative a (coordinateDerivative b
      (coordinateDerivative j (homogenizedHeatKernel A t)))) := fun a b =>
    contDiff_top_coordinateDerivative (contDiff_top_coordinateDerivative
      (contDiff_top_coordinateDerivative hP j) b) a
  rw [sliceT_sliceD_comm (F := sliceD j (kernelST A)) (contDiffOn_qFun A (some j))
    (p := (t, w)) ht k]
  have e : (fun x' => sliceT (sliceD j (kernelST A)) (t, x')) = fun x' =>
      ∑ a : Fin d, ∑ b : Fin d, A a b * coordinateDerivative a (coordinateDerivative b
        (coordinateDerivative j (homogenizedHeatKernel A t))) x' :=
    funext fun x' => sliceT_sliceD_kernelST hsymm hdet ht x' j
  show coordinateDerivative k (fun x' => sliceT (sliceD j (kernelST A)) (t, x')) w = _
  rw [e]
  exact coordinateDerivative_double_sum A (fun a b => (hD3 a b).differentiable (by simp)) k w

/-- `|∑_{a,b} ā_{ab}g_{ab}| ≤ d²ΛB` when every `|g_{ab}| ≤ B`. -/
theorem abs_double_sum_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) {g : Fin d → Fin d → ℝ} {B : ℝ}
    (hg : ∀ a b, |g a b| ≤ B) :
    |∑ a : Fin d, ∑ b : Fin d, A a b * g a b| ≤ (d : ℝ) ^ 2 * Λ * B := by
  calc |∑ a : Fin d, ∑ b : Fin d, A a b * g a b| ≤ ∑ _a : Fin d, ∑ _b : Fin d, Λ * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (abs_entry_le_91 hsymm hA a b) (hg a b) (abs_nonneg _) hΛ.le
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `|∂ₜ∂_jP̄(t, w)| ≤ d²Λ · 2K t^{−3/2}Φ(t/β, w)`. Filled gap. -/
theorem abs_sliceT_sliceD_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹) {t : ℝ} (ht : 0 < t)
    (w : Vec d) (j : Fin d) :
    |sliceT (sliceD j (kernelST A)) (t, w)| ≤
      (d : ℝ) ^ 2 * Λ * (2 * gaussK d Λ β * t ^ (-((3 : ℕ) : ℝ) / 2) * phiShort β t w) := by
  have hΛ : 0 < Λ := inv_pos.mp (hβ.1.trans hβ.2)
  rw [sliceT_sliceD_kernelST hsymm (isUnit_det_of_bounds hsymm hA) ht w j]
  exact abs_double_sum_le hsymm hA hΛ fun a b => display_9_90_third hsymm hA hβ ht w a b j

/-- `|∂ₜ∂_k∂_jP̄(t, w)| ≤ d²Λ · 2K t^{−2}Φ(t/β, w)`. Filled gap. -/
theorem abs_sliceT_sliceD_sliceD_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹) {t : ℝ} (ht : 0 < t)
    (w : Vec d) (k j : Fin d) :
    |sliceT (sliceD k (sliceD j (kernelST A))) (t, w)| ≤
      (d : ℝ) ^ 2 * Λ * (2 * gaussK d Λ β * t ^ (-((4 : ℕ) : ℝ) / 2) * phiShort β t w) := by
  have hΛ : 0 < Λ := inv_pos.mp (hβ.1.trans hβ.2)
  rw [sliceT_sliceD_sliceD_kernelST hsymm (isUnit_det_of_bounds hsymm hA) ht w k j]
  exact abs_double_sum_le hsymm hA hΛ fun a b => display_9_90_fourth hsymm hA hβ ht w k a b j

/-! ## `∂_{z_k}Q` and `∂ₜ∂_{z_k}Q` -/

/-- `∂_{z_k}Q = ∂_kP̄ − ∑_j m_j ∂_k∂_jP̄` at `(t, z − y)`. -/
theorem kernelCoeffB_eq (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (y : Vec d) (k : Fin d)
    {t : ℝ} (ht : 0 < t) (z : Vec d) :
    kernelCoeffB A G y k t z = sliceD k (kernelST A) (t, z - y) -
      ∑ j : Fin d, greenFirstMoment G t y j * sliceD k (sliceD j (kernelST A)) (t, z - y) := by
  rw [kernelCoeffB_eq_combFun A G y k ht z]
  simp only [combFun, Fintype.sum_option, qCoeff, qFun, one_mul, neg_mul,
    Finset.sum_neg_distrib]
  ring

/-- `∂ₜ∂_{z_k}Q = ∂ₜ∂_kP̄ − ∑_j (∂ₜm_j ∂_k∂_jP̄ + m_j ∂ₜ∂_k∂_jP̄)` at `(t, z − y)`
(`kernelCoeffBTime`, the time derivative of `kernelCoeffB` by `hasDerivAt_kernelCoeffB`). -/
theorem kernelCoeffBTime_eq (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (y : Vec d) (k : Fin d)
    (t : ℝ) (z : Vec d) :
    kernelCoeffBTime A G y k t z = sliceT (sliceD k (kernelST A)) (t, z - y) -
      ∑ j : Fin d, (deriv (fun τ => greenFirstMoment G τ y) t j *
          sliceD k (sliceD j (kernelST A)) (t, z - y) +
        greenFirstMoment G t y j * sliceT (sliceD k (sliceD j (kernelST A))) (t, z - y)) := by
  simp only [kernelCoeffBTime, combFun, Fintype.sum_sum_type, Fintype.sum_option, Sum.elim_inl,
    Sum.elim_inr, qCoeffTime, qCoeff, qFun, zero_mul, one_mul, zero_add, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_add_distrib]
  ring

/-- `|v_j| ≤ |v|`, summed: `∑_j |v_j| B ≤ d|v|B`. -/
theorem abs_sum_mul_le_norm {v : Vec d} {g : Fin d → ℝ} {B : ℝ} (hg : ∀ j, |g j| ≤ B) :
    |∑ j : Fin d, v j * g j| ≤ (d : ℝ) * euclideanNorm v * B := by
  have hv0 : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
  calc |∑ j : Fin d, v j * g j| ≤ ∑ _j : Fin d, euclideanNorm v * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (abs_apply_le_euclideanNorm_91 v j) (hg j) (abs_nonneg _) hv0
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `|∂_{z_k}Q(t, z, y)| ≤ 2K(t^{−1/2} + d|m(t, y)|t^{−1})Φ(t/β, z − y)`. -/
theorem abs_kernelCoeffB_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹)
    (G : ℝ → Vec d → Vec d → ℝ) (y : Vec d) (k : Fin d) {t : ℝ} (ht : 0 < t) (z : Vec d) :
    |kernelCoeffB A G y k t z| ≤
      2 * gaussK d Λ β * (t ^ (-((1 : ℕ) : ℝ) / 2) +
        (d : ℝ) * euclideanNorm (greenFirstMoment G t y) * t ^ (-((2 : ℕ) : ℝ) / 2)) *
        phiShort β t (z - y) := by
  rw [kernelCoeffB_eq A G y k ht z]
  have h1 : |sliceD k (kernelST A) (t, z - y)| ≤
      2 * gaussK d Λ β * t ^ (-((1 : ℕ) : ℝ) / 2) * phiShort β t (z - y) :=
    display_9_90_first hsymm hA hβ ht (z - y) k
  have h2 := abs_sum_mul_le_norm (v := greenFirstMoment G t y)
    (g := fun j => sliceD k (sliceD j (kernelST A)) (t, z - y))
    fun j => display_9_90_second hsymm hA hβ ht (z - y) k j
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
  ring

/-- `|∂ₜ∂_{z_k}Q(t, z, y)| ≤ 2K(d²Λt^{−3/2} + d|∂ₜm|t^{−1} + d³Λ|m|t^{−2})Φ(t/β, z − y)`. -/
theorem abs_kernelCoeffBTime_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹)
    (G : ℝ → Vec d → Vec d → ℝ) (y : Vec d) (k : Fin d) {t : ℝ} (ht : 0 < t) (z : Vec d) :
    |kernelCoeffBTime A G y k t z| ≤
      2 * gaussK d Λ β * ((d : ℝ) ^ 2 * Λ * t ^ (-((3 : ℕ) : ℝ) / 2) +
        (d : ℝ) * euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) t) *
          t ^ (-((2 : ℕ) : ℝ) / 2) +
        (d : ℝ) ^ 3 * Λ * euclideanNorm (greenFirstMoment G t y) * t ^ (-((4 : ℕ) : ℝ) / 2)) *
        phiShort β t (z - y) := by
  rw [kernelCoeffBTime_eq A G y k t z]
  have h1 := abs_sliceT_sliceD_le hsymm hA hβ ht (z - y) k
  have h2 := abs_sum_mul_le_norm (v := deriv (fun τ => greenFirstMoment G τ y) t)
    (g := fun j => sliceD k (sliceD j (kernelST A)) (t, z - y))
    fun j => display_9_90_second hsymm hA hβ ht (z - y) k j
  have h3 := abs_sum_mul_le_norm (v := greenFirstMoment G t y)
    (g := fun j => sliceT (sliceD k (sliceD j (kernelST A))) (t, z - y))
    fun j => abs_sliceT_sliceD_sliceD_le hsymm hA hβ ht (z - y) k j
  rw [Finset.sum_add_distrib]
  refine (abs_sub _ _).trans ((add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3))).trans
    (le_of_eq ?_))
  ring

/-! ## (9.90), second display -/

/-- **(9.90), second display** (p. 384): for every coefficient field and `t > 0`,
`t|∂ₜQ| + t|∇_z²Q| ≤ CΦ(t/β, z − y)` ((9.70) at the exponent `β`), and, for each `k`,
`t^{1/2}|∂_{z_k}Q| ≤ CΦ(t/β, z − y)` (in (9.70)) and `t^{3/2}|∂ₜ∂_{z_k}Q| ≤ CΦ(t/β, z − y)`
(`kernelCoeffBTime`). Filled gap: the last bound is not in (9.70); it follows from (9.63) as (9.70)
does (see the module docstring). -/
theorem display_9_90_Q (h914 : lemma_9_14_statement) (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ a (t : ℝ), 0 < t → ∀ y z : Vec d,
        (t * |deriv (fun τ => firstMomentHeatKernel (homogenizedMatrix P) (G a) τ z y) t| +
            t * hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t x' y) z ≤
          C * phiShort β t (z - y)) ∧
        ∀ k : Fin d,
          Real.sqrt t * |kernelCoeffB (homogenizedMatrix P) (G a) y k t z| ≤
              C * phiShort β t (z - y) ∧
            Real.sqrt t ^ 3 * |kernelCoeffBTime (homogenizedMatrix P) (G a) y k t z| ≤
              C * phiShort β t (z - y) := by
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨C₁, hC₁⟩ := (h914 d hd Λ hΛ).1
  obtain ⟨C₇, hC₇⟩ := estimate_9_70_of_lemma_9_14 h914 d hd Λ hΛ β hβ
  set M := |C₁| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  set K := 2 * gaussK d Λ β with hK
  have hK0 : 0 ≤ K := by rw [hK]; have := gaussK_nonneg d hβ.2; positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set C := |C₇| + K * (1 + d * M) + K * (d ^ 2 * Λ + d * M + d ^ 3 * Λ * M) with hC
  have hB1 : 0 ≤ K * (1 + d * M) := by positivity
  have hB2 : 0 ≤ K * (d ^ 2 * Λ + d * M + d ^ 3 * Λ * M) := by positivity
  refine ⟨C, by positivity, fun P G DxG DyG hG a t ht y z => ?_⟩
  obtain ⟨hsymm, hA⟩ := homogenizedMatrix_symm_bounds hG.law hΛ
  set A := homogenizedMatrix P
  have hΦ := phiShort_nonneg β ht (z - y)
  -- (9.63)
  obtain ⟨-, hmb⟩ := hC₁ G DxG DyG hG.family a t ht y
  set m := greenFirstMoment (G a) t y
  set m' := deriv (fun τ => greenFirstMoment (G a) τ y) t
  have hn0 : 0 ≤ euclideanNorm m := Real.sqrt_nonneg _
  have hn1 : 0 ≤ euclideanNorm m' := Real.sqrt_nonneg _
  set s := Real.sqrt t with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hts : t = s ^ 2 := (Real.sq_sqrt ht.le).symm
  have hhalf : t ^ (1 / 2 : ℝ) = s := by rw [hsdef, Real.sqrt_eq_rpow]
  rw [hhalf] at hmb
  have hmn : euclideanNorm m ≤ M * s := by
    have : 0 ≤ t * euclideanNorm m' := mul_nonneg ht.le hn1
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₁) hs.le]
  have hm'n : s ^ 2 * euclideanNorm m' ≤ M * s := by
    rw [← hts]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₁) hs.le]
  have r1 : t ^ (-((1 : ℕ) : ℝ) / 2) = (s ^ 1)⁻¹ := by rw [neg_div, sqrt_pow_inv_eq_rpow ht 1]
  have r2 : t ^ (-((2 : ℕ) : ℝ) / 2) = (s ^ 2)⁻¹ := by rw [neg_div, sqrt_pow_inv_eq_rpow ht 2]
  have r3 : t ^ (-((3 : ℕ) : ℝ) / 2) = (s ^ 3)⁻¹ := by rw [neg_div, sqrt_pow_inv_eq_rpow ht 3]
  have r4 : t ^ (-((4 : ℕ) : ℝ) / 2) = (s ^ 4)⁻¹ := by rw [neg_div, sqrt_pow_inv_eq_rpow ht 4]
  refine ⟨?_, fun k => ⟨?_, ?_⟩⟩
  · -- (9.70)
    have h := hC₇ P G DxG DyG hG a t ht z y
    have e : C₇ * t ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (z - y) / (4 * t)) =
        C₇ * phiShort β t (z - y) := by unfold phiShort; ring
    rw [e] at h
    have hg : 0 ≤ Real.sqrt t * euclideanNorm
        (gradient (fun x' => firstMomentHeatKernel A (G a) t x' y) z) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hq := abs_nonneg (firstMomentHeatKernel A (G a) t z y)
    have h7 : C₇ * phiShort β t (z - y) ≤ |C₇| * phiShort β t (z - y) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hΦ
    have hle : |C₇| * phiShort β t (z - y) ≤ C * phiShort β t (z - y) :=
      mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hΦ
    linarith
  · -- `∂_{z_k}Q`
    have h := abs_kernelCoeffB_le hsymm hA hβ (G a) y k ht z
    rw [r1, r2] at h
    have hb : s * |kernelCoeffB A (G a) y k t z| ≤ K * (1 + d * M) * phiShort β t (z - y) := by
      refine (mul_le_mul_of_nonneg_left h hs.le).trans ?_
      have hx : s * (K * ((s ^ 1)⁻¹ + d * euclideanNorm m * (s ^ 2)⁻¹)) ≤ K * (1 + d * M) := by
        have e : s * (K * ((s ^ 1)⁻¹ + d * euclideanNorm m * (s ^ 2)⁻¹)) =
            K * (1 + d * (euclideanNorm m / s)) := by field_simp
        rw [e]
        have : euclideanNorm m / s ≤ M := by rw [div_le_iff₀ hs]; linarith
        gcongr
      calc s * (K * ((s ^ 1)⁻¹ + d * euclideanNorm m * (s ^ 2)⁻¹) * phiShort β t (z - y))
          = s * (K * ((s ^ 1)⁻¹ + d * euclideanNorm m * (s ^ 2)⁻¹)) * phiShort β t (z - y) := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hx hΦ
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hΦ)
    rw [hC]
    linarith [abs_nonneg C₇]
  · -- `∂ₜ∂_{z_k}Q`
    have h := abs_kernelCoeffBTime_le hsymm hA hβ (G a) y k ht z
    rw [r2, r3, r4] at h
    have hb : s ^ 3 * |kernelCoeffBTime A (G a) y k t z| ≤
        K * (d ^ 2 * Λ + d * M + d ^ 3 * Λ * M) * phiShort β t (z - y) := by
      refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
      have hx : s ^ 3 * (K * ((d : ℝ) ^ 2 * Λ * (s ^ 3)⁻¹ + d * euclideanNorm m' * (s ^ 2)⁻¹ +
          (d : ℝ) ^ 3 * Λ * euclideanNorm m * (s ^ 4)⁻¹)) ≤
          K * (d ^ 2 * Λ + d * M + d ^ 3 * Λ * M) := by
        have e : s ^ 3 * (K * ((d : ℝ) ^ 2 * Λ * (s ^ 3)⁻¹ + d * euclideanNorm m' * (s ^ 2)⁻¹ +
            (d : ℝ) ^ 3 * Λ * euclideanNorm m * (s ^ 4)⁻¹)) =
            K * (d ^ 2 * Λ + d * (s * euclideanNorm m') + d ^ 3 * Λ * (euclideanNorm m / s)) := by
          field_simp
        rw [e]
        have h1 : s * euclideanNorm m' ≤ M := by nlinarith
        have h2 : euclideanNorm m / s ≤ M := by rw [div_le_iff₀ hs]; linarith
        gcongr
      calc s ^ 3 * (K * ((d : ℝ) ^ 2 * Λ * (s ^ 3)⁻¹ + d * euclideanNorm m' * (s ^ 2)⁻¹ +
            (d : ℝ) ^ 3 * Λ * euclideanNorm m * (s ^ 4)⁻¹) * phiShort β t (z - y))
          = s ^ 3 * (K * ((d : ℝ) ^ 2 * Λ * (s ^ 3)⁻¹ + d * euclideanNorm m' * (s ^ 2)⁻¹ +
            (d : ℝ) ^ 3 * Λ * euclideanNorm m * (s ^ 4)⁻¹)) * phiShort β t (z - y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hx hΦ
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hΦ)
    rw [hC]
    linarith [abs_nonneg C₇]

end Lemma919

end QSH
