import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919SliceAE
import QuantitativeStochasticHomogenization.Ch09.Sec02.Estimates966970Of
import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenConvolutionStatement
import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenConvolutionNoScaleStatement

/-!
# Lemma 9.19, Step 1: the bounds (9.90) on `P̄` and the estimate (9.91)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23792-23834:

"Each term appearing in (9.87) is a convolution with the parabolic Green function
P(t + s − t′, x, ·), or its gradient, and can thus be estimated using Lemma 8.19. For the
applications of that lemma, notice that,
(t′)^{1/2}|∇P̄(t′, z)| + t′|∇²P̄(t′, z)| + (t′)^{3/2}|∇³P̄(t′, z)| ⩽ CΦ(t′/β, z)
[...] (Here and below, we write Φ(t′/β, x − y) in place of (t′)^{−d/2} exp(−β|x − y|²/(4t′)) to
shorten some of our displays.) We first estimate the second term on the right of (9.87). By (9.65)
and the above bounds, we have
|∇z · ā∇²P̄(t′, z − y)m(t′, y)| ⩽ Oσ(C(t′)^{−3/2}Φ(t′/β, z − y)) [d > 2; with log^{1/2}(1 + t′) if
d = 2]. Therefore the first application of Lemma 8.19 yields
|∫ ∇z · ā∇²P̄(t′, z − y)m(t′, y) P(t + s − t′, x, z) dz| ⩽ Oσ(C(t′)^{−3/2}Φ(t′/β, z − y)) [...] (9.91)"

* `phiShort β t w` is the book's shorthand `Φ(t/β, w) = t^{−d/2} exp(−β|w|²/(4t))`.
* The bounds on `P̄` (first display): `display_9_90_first`, `display_9_90_second`,
  `display_9_90_third`, each derivative separately, with `C = 2K(β, d, Λ)` (`gaussK`); they are the
  pointwise bounds of the proof of (9.70) (`Estimate970.pw_first`, `pw_second`, `pw_third`) at
  `s = √t′`, with the weight bound `hkPoly_le`. FILL: the book does not write them.
* `abs_heatW_le`: the bound before (9.91) at one coefficient field,
  `|∇·ā∇²P̄(t′, z − y)m(t′, y)| ≤ C|m(t′, y)|(t′)^{−3/2}Φ(t′/β, z − y)`; `heatW` is the book's
  `∇z · ā∇²P̄(t′, z − y)m(t′, y)` (`Lemma919Heat`).
* `lintegral_heatKernel_green_le`: the application of Lemma 8.19 with `g ≡ 1` and `p = ∞`
  (`Γ_∞[1] ≤ 1`): `(Φ(t′/β, ·) ∗ |P(r, x, ·)|)(y) ≤ C(r + t′)^{−d/2}exp(−α|x − y|²/(4(r + t′)))`; by
  `greenConvolution_8_19` (b25) on `t′ ≥ X(y)²` and `greenConvolution_8_19_noScale` (b26) on
  `t′ < X(y)²`, both open inputs (hypotheses).
* `abs_integral_heatW_le` (pathwise (9.91)) and `display_9_91` (the `O_σ` form): the right side
  has the argument `((t + s)/α, x − y)`, not the printed `(t′/β, z − y)` (minor slip, RULING c95h,
  CORRESPONDENCE only): `|∫ heatW P(T − t′, x, ·)| ≤ X(a)` with
  `X = C|m(t′, y)|(t′)^{−3/2}T^{−d/2}exp(−α|x − y|²/(4T))` and `X ≤ O_σ(C dimLog(1 + t′)(t′)^{−3/2}
  T^{−d/2}exp(−α|x − y|²/(4T)))` by (9.65) (Lemma 9.14, a hypothesis as in `Estimates966970Of`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

namespace Lemma919

open Estimate970

variable {d : ℕ}

/-- **The book's shorthand `Φ(t/β, w)`** for `t^{−d/2} exp(−β|w|²/(4t))` (AKM.txt 23797-23799: "we
write Φ(t′/β, x − y) in place of (t′)^{−d/2} exp(−β|x − y|²/(4t′))"). -/
def phiShort (β t : ℝ) (w : Vec d) : ℝ :=
  t ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq w / (4 * t))

theorem phiShort_nonneg (β : ℝ) {t : ℝ} (ht : 0 < t) (w : Vec d) : 0 ≤ phiShort β t w := by
  unfold phiShort
  exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le

/-- `Φ(t/β, w) = (4π/β)^{d/2} Φ_{standard}(t/β, w)`. -/
theorem phiShort_eq_heatKernel {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (w : Vec d) :
    phiShort β t w = (4 * Real.pi / β) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / β) w := by
  unfold phiShort euclideanHeatKernel
  have e1 : 4 * Real.pi * (t / β) = (4 * Real.pi / β) * t := by ring
  have e2 : -euclideanSq w / (4 * (t / β)) = -β * euclideanSq w / (4 * t) := by
    field_simp
  rw [e1, e2, Real.mul_rpow (by positivity) ht.le]
  have hc : 0 < 4 * Real.pi / β := by positivity
  have h : (4 * Real.pi / β) ^ ((d : ℝ) / 2) * (4 * Real.pi / β) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hc, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  linear_combination (-(t ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq w / (4 * t)))) * h

theorem abs_apply_le_euclideanNorm_91 (v : Vec d) (i : Fin d) : |v i| ≤ euclideanNorm v := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- The entries of a symmetric matrix with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²` are bounded by `Λ`. -/
theorem abs_entry_le_91 {A : Mat d} (hAs : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (j k : Fin d) : |A j k| ≤ Λ := by
  have hs : A k j = A j k := by
    have h := congrFun (congrFun hAs j) k
    simpa [Matrix.transpose_apply] using h
  have quad : ∀ ξ : Vec d, dot ξ (A.mulVec ξ) = ∑ i, ∑ l, ξ i * A i l * ξ l := by
    intro ξ
    unfold dot
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hsq : ∀ ξ : Vec d, euclideanSq ξ = ∑ i, ξ i * ξ i := fun ξ => rfl
  by_cases hjk : j = k
  · subst hjk
    have h1 := (hA (unitVector j)).1
    have h2 := (hA (unitVector j)).2
    rw [quad, hsq] at h1 h2
    simp [unitVector, Pi.single_apply] at h1 h2
    rw [abs_of_nonneg (by linarith)]
    exact h2
  · have hp := (hA (unitVector j + unitVector k)).2
    have hm := (hA (unitVector j + unitVector k)).1
    have hjj := (hA (unitVector j)).1
    have hkk := (hA (unitVector k)).1
    have hjj' := (hA (unitVector j)).2
    have hkk' := (hA (unitVector k)).2
    rw [quad, hsq] at hp hm hjj hkk hjj' hkk'
    simp only [unitVector, Pi.add_apply, Pi.single_apply] at hp hm hjj hkk hjj' hkk'
    simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_add_distrib, add_mul, mul_add] at hp hm hjj hkk hjj' hkk'
    have hkj : k ≠ j := fun h => hjk h.symm
    simp only [hjk, hkj, ite_false, add_zero, zero_add] at hp hm hjj hkk hjj' hkk'
    rw [hs] at hp hm
    rw [abs_le]
    constructor <;> nlinarith

/-! ## The bounds (9.90) on `P̄` -/

/-- The weight at `s = √t`: `P̄(t, w)(1 + (|w|/√t)⁴) ≤ K Φ(t/β, w)`. -/
theorem weight_sqrt_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹) {t : ℝ} (ht : 0 < t)
    (w : Vec d) :
    homogenizedHeatKernel A t w * (1 + (euclideanNorm w / Real.sqrt t) ^ 4) ≤
      gaussK d Λ β * phiShort β t w := by
  have hs : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have e := weight_eq w (Real.sqrt t)
  rw [hs] at e
  rw [← e]
  refine (hkPoly_le hsymm hA hβ ht w).trans (le_of_eq ?_)
  unfold phiShort
  ring

theorem sqrt_pow_inv_eq_rpow {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (Real.sqrt t ^ n)⁻¹ = t ^ (-((n : ℝ) / 2)) := by
  rw [Real.rpow_neg ht.le, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 2
  ring

/-- **(9.90), first display, `∇P̄`**: `|∂_kP̄(t, w)| ≤ C t^{−1/2}Φ(t/β, w)`. FILL. -/
theorem display_9_90_first {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹) {t : ℝ} (ht : 0 < t)
    (w : Vec d) (k : Fin d) :
    |coordinateDerivative k (homogenizedHeatKernel A t) w| ≤
      2 * gaussK d Λ β * t ^ (-((1 : ℕ) : ℝ) / 2) * phiShort β t w := by
  have hΛ : 0 < Λ := inv_pos.mp (hβ.1.trans hβ.2)
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h1 := pw_first hsymm hA hΛ hs0 w k
  rw [Real.sq_sqrt ht.le] at h1
  have h2 := weight_sqrt_le hsymm hA hβ ht w
  have hK : 0 ≤ gaussK d Λ β * phiShort β t w :=
    mul_nonneg (gaussK_nonneg d hβ.2) (phiShort_nonneg β ht w)
  have e := sqrt_pow_inv_eq_rpow ht 1
  rw [neg_div]
  rw [← e]
  calc |coordinateDerivative k (homogenizedHeatKernel A t) w|
      ≤ homogenizedHeatKernel A t w * (1 + (euclideanNorm w / Real.sqrt t) ^ 4) / Real.sqrt t := h1
    _ ≤ gaussK d Λ β * phiShort β t w / Real.sqrt t := div_le_div_of_nonneg_right h2 hs0.le
    _ ≤ 2 * (gaussK d Λ β * phiShort β t w) / Real.sqrt t :=
        div_le_div_of_nonneg_right (by linarith) hs0.le
    _ = _ := by rw [pow_one]; field_simp

/-- **(9.90), first display, `∇²P̄`**: `|∂_i∂_jP̄(t, w)| ≤ C t^{−1}Φ(t/β, w)`. FILL. -/
theorem display_9_90_second {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹) {t : ℝ} (ht : 0 < t)
    (w : Vec d) (i j : Fin d) :
    |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) w| ≤
      2 * gaussK d Λ β * t ^ (-((2 : ℕ) : ℝ) / 2) * phiShort β t w := by
  have hΛ : 0 < Λ := inv_pos.mp (hβ.1.trans hβ.2)
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h1 := pw_second hsymm hA hΛ hs0 w i j
  rw [Real.sq_sqrt ht.le] at h1
  have h2 := weight_sqrt_le hsymm hA hβ ht w
  have hK : 0 ≤ gaussK d Λ β * phiShort β t w :=
    mul_nonneg (gaussK_nonneg d hβ.2) (phiShort_nonneg β ht w)
  have e := sqrt_pow_inv_eq_rpow ht 2
  rw [neg_div, ← e]
  have hs2 : 0 < Real.sqrt t ^ 2 := by positivity
  calc |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) w|
      ≤ homogenizedHeatKernel A t w * (1 + (euclideanNorm w / Real.sqrt t) ^ 4) /
          Real.sqrt t ^ 2 := by rw [Real.sq_sqrt ht.le]; exact h1
    _ ≤ gaussK d Λ β * phiShort β t w / Real.sqrt t ^ 2 := div_le_div_of_nonneg_right h2 hs2.le
    _ ≤ 2 * (gaussK d Λ β * phiShort β t w) / Real.sqrt t ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) hs2.le
    _ = _ := by field_simp

/-- **(9.90), first display, `∇³P̄`**: `|∂_i∂_j∂_kP̄(t, w)| ≤ C t^{−3/2}Φ(t/β, w)`. FILL. -/
theorem display_9_90_third {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹) {t : ℝ} (ht : 0 < t)
    (w : Vec d) (i j k : Fin d) :
    |coordinateDerivative i (coordinateDerivative j (coordinateDerivative k
        (homogenizedHeatKernel A t))) w| ≤
      2 * gaussK d Λ β * t ^ (-((3 : ℕ) : ℝ) / 2) * phiShort β t w := by
  have hΛ : 0 < Λ := inv_pos.mp (hβ.1.trans hβ.2)
  have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h1 := pw_third hsymm hA hΛ hs0 w i j k
  rw [Real.sq_sqrt ht.le] at h1
  have h2 := weight_sqrt_le hsymm hA hβ ht w
  have e := sqrt_pow_inv_eq_rpow ht 3
  rw [neg_div, ← e]
  have hs3 : 0 < Real.sqrt t ^ 3 := by positivity
  calc _ ≤ 2 * (homogenizedHeatKernel A t w * (1 + (euclideanNorm w / Real.sqrt t) ^ 4)) /
          Real.sqrt t ^ 3 := h1
    _ ≤ 2 * (gaussK d Λ β * phiShort β t w) / Real.sqrt t ^ 3 :=
        div_le_div_of_nonneg_right (by linarith) hs3.le
    _ = _ := by field_simp

/-! ## The bound before (9.91) -/

/-- `∇·ā∇²P̄(t′, z − y)m(t′, y) = ∑_{k,j} ā_{kj} ∑_l m_l(t′, y) ∂_k∂_j∂_lP̄(t′, z − y)`. -/
theorem heatW_eq (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (t' : ℝ) (y z : Vec d) :
    heatW A G t' y z = ∑ k : Fin d, ∑ j : Fin d, A k j * ∑ l : Fin d,
      greenFirstMoment G t' y l * coordinateDerivative k (coordinateDerivative j
        (coordinateDerivative l (homogenizedHeatKernel A t'))) (z - y) := by
  have hP : ContDiff ℝ (⊤ : ℕ∞) (homogenizedHeatKernel A t') :=
    (contDiff_homogenizedHeatKernel A t').of_le le_top
  have hD : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative l (homogenizedHeatKernel A t')) :=
    fun l => contDiff_top_coordinateDerivative hP l
  have hM : ContDiff ℝ (⊤ : ℕ∞)
      (fun w => dot (greenFirstMoment G t' y) (gradient (homogenizedHeatKernel A t') w)) := by
    simp only [dot, gradient]
    exact ContDiff.sum fun j _ => contDiff_const.mul (hD j)
  unfold heatW
  rw [divMulVecGrad_eq_sum A hM]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have e1 : coordinateDerivative j
      (fun w => dot (greenFirstMoment G t' y) (gradient (homogenizedHeatKernel A t') w)) =
      fun w => ∑ l ∈ Finset.univ, greenFirstMoment G t' y l *
        coordinateDerivative j (coordinateDerivative l (homogenizedHeatKernel A t')) w := by
    funext w
    exact coordinateDerivative_sum_const_mul Finset.univ (greenFirstMoment G t' y)
      (G := fun l => coordinateDerivative l (homogenizedHeatKernel A t'))
      (fun l => (hD l).differentiable (by simp)) j w
  rw [e1]
  exact coordinateDerivative_sum_const_mul Finset.univ (greenFirstMoment G t' y)
    (G := fun l => coordinateDerivative j (coordinateDerivative l (homogenizedHeatKernel A t')))
    (fun l => (contDiff_top_coordinateDerivative (hD l) j).differentiable (by simp)) k (z - y)

/-- **The bound before (9.91)**, at one coefficient field (AKM.txt 23812-23827, "By (9.65) and the
above bounds"): `|∇·ā∇²P̄(t′, z − y)m(t′, y)| ≤ C|m(t′, y)|(t′)^{−3/2}Φ(t′/β, z − y)`, with
`C = 2d³ΛK(β, d, Λ)`; (9.65) then bounds `|m(t′, y)|` (`display_9_91`). -/
theorem abs_heatW_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹)
    (G : ℝ → Vec d → Vec d → ℝ) {t' : ℝ} (ht' : 0 < t') (y z : Vec d) :
    |heatW A G t' y z| ≤ (d : ℝ) ^ 3 * Λ * (2 * gaussK d Λ β) *
      euclideanNorm (greenFirstMoment G t' y) * t' ^ (-((3 : ℕ) : ℝ) / 2) *
        phiShort β t' (z - y) := by
  have hΛ : 0 < Λ := inv_pos.mp (hβ.1.trans hβ.2)
  set B := 2 * gaussK d Λ β * t' ^ (-((3 : ℕ) : ℝ) / 2) * phiShort β t' (z - y) with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (gaussK_nonneg d hβ.2))
      (Real.rpow_nonneg ht'.le _)) (phiShort_nonneg β ht' _)
  set m := greenFirstMoment G t' y
  have hm0 : 0 ≤ euclideanNorm m := Real.sqrt_nonneg _
  rw [heatW_eq]
  calc |∑ k : Fin d, ∑ j : Fin d, A k j * ∑ l : Fin d, m l * coordinateDerivative k
        (coordinateDerivative j (coordinateDerivative l (homogenizedHeatKernel A t'))) (z - y)|
      ≤ ∑ _k : Fin d, ∑ _j : Fin d, Λ * ∑ _l : Fin d, euclideanNorm m * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        refine mul_le_mul (abs_entry_le_91 hsymm hA k j) ?_ (abs_nonneg _) hΛ.le
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (abs_apply_le_euclideanNorm_91 m l)
          (display_9_90_third hsymm hA hβ ht' (z - y) k j l) (abs_nonneg _) hm0
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB]
        ring

/-! ## The application of Lemma 8.19 -/

/-- `Γ_∞[1] ≤ 1`. -/
theorem lemma819Gamma_top_one_le {α β : ℝ} (hαβ : α < β) (t s : ℝ) (x y : Vec d) :
    lemma819Gamma ∞ α β t s x y (fun _ => (1 : ℝ)) ≤ 1 := by
  unfold lemma819Gamma
  refine (min_le_left _ _).trans ?_
  simp only [ENNReal.toReal_top, mul_zero, div_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  unfold greenTailLpNorm
  simp only [↓reduceIte]
  refine iSup₂_le fun r _ => ?_
  have h1 : ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) ≤ 1 := by
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    have : 0 ≤ (β - α) * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg r)
    linarith
  have h2 : ∀ μ : Measure (Vec d), eLpNorm (fun _ : Vec d => (1 : ℝ)) ∞ μ ≤ 1 := by
    intro μ
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    refine (eLpNormEssSup_le_of_ae_bound (C := 1) (ae_of_all _ fun _ => by simp)).trans ?_
    simp
  calc _ ≤ (1 : ℝ≥0∞) * 1 := mul_le_mul' h1 (h2 _)
    _ = 1 := one_mul 1

/-- **The application of Lemma 8.19 with `g ≡ 1`** (AKM.txt 23792-23794, 23831): almost surely,
for all `x, y`, `r, t′ > 0`,
`(Φ(t′/β, ·) ∗ |P(r, x, ·)|)(y) ≤ C(r + t′)^{−d/2}exp(−α|x − y|²/(4(r + t′)))`.
By (8.60) in the form `greenConvolution_8_19` (b25) where `t′ ≥ X(y)²` and in the form
`greenConvolution_8_19_noScale` (b26) where `t′ < X(y)²`, with `p = ∞` and `Γ_∞[1] ≤ 1`.
FILLED GAP: on {t' < X_sigma(y)^2} only (b26); Lemma 8.19 (b25) as printed for t' >= X_sigma(y)^2. -/
theorem lintegral_heatKernel_green_le (hb25 : greenConvolution_8_19)
    (hb26 : greenConvolution_8_19_noScale) (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβ : β < Λ⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ᵐ a ∂P, ∀ (x y : Vec d) (r t' : ℝ), 0 < r → 0 < t' →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z) * |G a r x z|) ≤
          ENNReal.ofReal (C * (r + t') ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (r + t')))) := by
  have hσ : (1 : ℝ) ∈ Ioo (0 : ℝ) d := ⟨one_pos, by exact_mod_cast (by omega : 1 < d)⟩
  obtain ⟨_C₀, _hC₀, C1, hC1, h1⟩ := hb25 d hd Λ hΛ 1 hσ
  obtain ⟨C2, hC2, h2⟩ := hb26 d hd Λ hΛ
  refine ⟨max (C1 ∞ α β) (C2 ∞ α β), lt_max_of_lt_left (hC1 _ _ _),
    fun P G DxG DyG hG => ?_⟩
  obtain ⟨X, -, -, -, -, hX⟩ := h1 P G DxG DyG hG
  filter_upwards [hX ∞ α β le_top hα hαβ hβ, h2 P G DxG DyG hG ∞ α β le_top hα hαβ hβ] with
    a ha1 ha2 x y r t' hr ht'
  have hΓ := lemma819Gamma_top_one_le hαβ r t' x y
  have hE0 : 0 ≤ (r + t') ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * (r + t'))) :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  have hmono : ∀ c : ℝ, 0 ≤ c →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z) * |G a r x z|) ≤
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z) * |(fun _ : Vec d => (1 : ℝ)) z| *
          (|G a r x z| + c * euclideanNorm (DyG a r x z))) := by
    intro c hc
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    have hK : 0 ≤ euclideanHeatKernel (t' / β) (y - z) := by
      unfold euclideanHeatKernel
      exact mul_nonneg (Real.rpow_nonneg
        (mul_nonneg (by positivity) (div_pos ht' (hα.trans hαβ)).le) _) (Real.exp_pos _).le
    have hn : 0 ≤ c * euclideanNorm (DyG a r x z) := mul_nonneg hc (Real.sqrt_nonneg _)
    rw [abs_one, mul_one]
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  have hfin : ∀ Ci : ℝ, Ci ≤ max (C1 ∞ α β) (C2 ∞ α β) →
      ENNReal.ofReal (Ci * (r + t') ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (r + t')))) *
        lemma819Gamma ∞ α β r t' x y (fun _ => (1 : ℝ)) ≤
      ENNReal.ofReal (max (C1 ∞ α β) (C2 ∞ α β) * (r + t') ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (r + t')))) := by
    intro Ci hCi
    refine (mul_le_mul' le_rfl hΓ).trans ?_
    rw [mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hCi hE0
  by_cases hXy : X y a ^ 2 ≤ t'
  · exact (hmono _ (Real.sqrt_nonneg _)).trans
      ((ha1 x y r t' hr hXy _ measurable_const).trans (hfin _ (le_max_left _ _)))
  · exact (hmono _ (Real.sqrt_nonneg _)).trans
      ((ha2 x y r t' hr ht' _ measurable_const).trans (hfin _ (le_max_right _ _)))

/-! ## (9.91) -/

/-- **(9.91), pathwise** (AKM.txt 23828-23834): almost surely, for all `x, y`, `0 < t′ < T`,
`|∫ ∇·ā∇²P̄(t′, z − y)m(t′, y) P(T − t′, x, z) dz| ≤ C|m(t′, y)|(t′)^{−3/2}T^{−d/2}exp(−α|x − y|²/(4T))`.
The bound before (9.91) (`abs_heatW_le`) and the application of Lemma 8.19
(`lintegral_heatKernel_green_le`). The right side has the argument `(T/α, x − y)`, `T = t + s`
(minor slip of the printed `(t′/β, z − y)`, RULING c95h). -/
theorem abs_integral_heatW_le (hb25 : greenConvolution_8_19)
    (hb26 : greenConvolution_8_19_noScale) (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ᵐ a ∂P, ∀ (x y : Vec d) (T t' : ℝ), 0 < t' → t' < T →
        |∫ z, heatW (homogenizedMatrix P) (G a) t' y z * G a (T - t') x z| ≤
          C * euclideanNorm (greenFirstMoment (G a) t' y) * t' ^ (-((3 : ℕ) : ℝ) / 2) *
            T ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * T)) := by
  set β := (α + Λ⁻¹) / 2 with hβdef
  have hαβ : α < β := by rw [hβdef]; linarith [hα.2]
  have hβ' : β < Λ⁻¹ := by rw [hβdef]; linarith [hα.2]
  have hβ0 : 0 < β := hα.1.trans hαβ
  obtain ⟨C8, hC8, h8⟩ := lintegral_heatKernel_green_le hb25 hb26 hd hΛ hα.1 hαβ hβ'
  set K := (d : ℝ) ^ 3 * Λ * (2 * gaussK d Λ β) * (4 * Real.pi / β) ^ ((d : ℝ) / 2) with hKdef
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    have := gaussK_nonneg d hβ'
    have : (0 : ℝ) ≤ Λ := by linarith
    positivity
  refine ⟨(K + 1) * C8, by positivity, fun P G DxG DyG hG => ?_⟩
  obtain ⟨hsymm, hA⟩ := homogenizedMatrix_symm_bounds hG.law hΛ
  filter_upwards [h8 P G DxG DyG hG] with a ha x y T t' ht' htT
  have hr : 0 < T - t' := by linarith
  set mN := euclideanNorm (greenFirstMoment (G a) t' y) with hmNdef
  have hmN : 0 ≤ mN := Real.sqrt_nonneg _
  set c := K * mN * t' ^ (-((3 : ℕ) : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]; exact mul_nonneg (mul_nonneg hK0 hmN) (Real.rpow_nonneg ht'.le _)
  have hpt : ∀ z, |heatW (homogenizedMatrix P) (G a) t' y z * G a (T - t') x z| ≤
      c * (euclideanHeatKernel (t' / β) (y - z) * |G a (T - t') x z|) := by
    intro z
    have h1 := abs_heatW_le hsymm hA ⟨hβ0, hβ'⟩ (G a) ht' y z
    rw [phiShort_eq_heatKernel hβ0 ht', show z - y = -(y - z) by abel,
      euclideanHeatKernel_neg] at h1
    calc |heatW (homogenizedMatrix P) (G a) t' y z * G a (T - t') x z|
        = |heatW (homogenizedMatrix P) (G a) t' y z| * |G a (T - t') x z| := abs_mul _ _
      _ ≤ _ * |G a (T - t') x z| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = c * (euclideanHeatKernel (t' / β) (y - z) * |G a (T - t') x z|) := by
          rw [hc, hKdef]; ring
  have hchain : ENNReal.ofReal |∫ z, heatW (homogenizedMatrix P) (G a) t' y z * G a (T - t') x z| ≤
      ENNReal.ofReal c * ENNReal.ofReal (C8 * (T - t' + t') ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (T - t' + t')))) := by
    calc ENNReal.ofReal |∫ z, heatW (homogenizedMatrix P) (G a) t' y z * G a (T - t') x z|
        = ‖∫ z, heatW (homogenizedMatrix P) (G a) t' y z * G a (T - t') x z‖ₑ :=
          (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ z, ‖heatW (homogenizedMatrix P) (G a) t' y z * G a (T - t') x z‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ z, ENNReal.ofReal c *
            ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z) * |G a (T - t') x z|) := by
          refine lintegral_mono fun z => ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hc0]
          exact ENNReal.ofReal_le_ofReal (hpt z)
      _ = ENNReal.ofReal c *
            ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z) * |G a (T - t') x z|) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul' le_rfl (ha x y (T - t') t' hr ht')
  rw [sub_add_cancel, ← ENNReal.ofReal_mul hc0] at hchain
  have hE0 : 0 ≤ C8 * T ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * T)) :=
    mul_nonneg (mul_nonneg hC8.le (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
  have hmain := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0 hE0)).1 hchain
  have hexp : Real.exp (-(α * euclideanSq (x - y)) / (4 * T)) =
      Real.exp (-α * euclideanSq (x - y) / (4 * T)) := by rw [neg_mul]
  rw [hexp] at hmain
  have hR0 : 0 ≤ C8 * mN * t' ^ (-((3 : ℕ) : ℝ) / 2) * T ^ (-(d : ℝ) / 2) *
      Real.exp (-α * euclideanSq (x - y) / (4 * T)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC8.le hmN) (Real.rpow_nonneg ht'.le _))
      (Real.rpow_nonneg (by linarith) _)) (Real.exp_pos _).le
  calc _ ≤ _ := hmain
    _ = K * (C8 * mN * t' ^ (-((3 : ℕ) : ℝ) / 2) * T ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * T))) := by rw [hc]; ring
    _ ≤ (K + 1) * (C8 * mN * t' ^ (-((3 : ℕ) : ℝ) / 2) * T ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * T))) :=
        mul_le_mul_of_nonneg_right (by linarith) hR0
    _ = _ := by ring

/-- **(9.91)** (AKM.txt 23812-23834), in the book's sense `|Y| ⩽ O_σ(θ)`: for `1 ≤ t′ < T`, the
convolution of the book's `∇z · ā∇²P̄(t′, z − y)m(t′, y)` with `P(T − t′, x, ·)` is bounded almost
surely by a random variable `X ≤ O_σ(C dimLog(1 + t′)(t′)^{−3/2}T^{−d/2}exp(−α|x − y|²/(4T)))`
(`X = C|m(t′, y)|(t′)^{−3/2}T^{−d/2}exp(−α|x − y|²/(4T))`, (9.65) for `|m(t′, y)|`). The argument
`(T/α, x − y)` of the right side, `T = t + s`, replaces the printed `(t′/β, z − y)` (minor slip,
RULING c95h). Lemma 9.14 is a hypothesis, as in `estimate_9_70_of_lemma_9_14`; b25 and b26 are the
open inputs of Lemma 8.19. -/
theorem display_9_91 (h914 : lemma_9_14_statement) (hb25 : greenConvolution_8_19)
    (hb26 : greenConvolution_8_19_noScale) (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ (x y : Vec d) (T t' : ℝ), 1 ≤ t' → t' < T →
        ∃ X : CoefficientField d Λ → ℝ,
          (∀ᵐ a ∂P, |∫ z, heatW (homogenizedMatrix P) (G a) t' y z * G a (T - t') x z| ≤ X a) ∧
          AEOsBound P X σ (C * dimLog d (1 + t') * t' ^ (-((3 : ℕ) : ℝ) / 2) *
            T ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * T))) := by
  obtain ⟨C, hC, h⟩ := abs_integral_heatW_le hb25 hb26 hd hΛ hα
  obtain ⟨-, h65⟩ := h914 d hd Λ hΛ
  obtain ⟨Cm, hCm⟩ := h65 σ hσ
  refine ⟨C * Cm, fun P G DxG DyG hG x y T t' ht' htT => ?_⟩
  have ht'0 : 0 < t' := by linarith
  set c := C * t' ^ (-((3 : ℕ) : ℝ) / 2) * T ^ (-(d : ℝ) / 2) *
    Real.exp (-α * euclideanSq (x - y) / (4 * T)) with hc
  have hcpos : 0 < c := by
    rw [hc]
    exact mul_pos (mul_pos (mul_pos hC (Real.rpow_pos_of_pos ht'0 _))
      (Real.rpow_pos_of_pos (by linarith) _)) (Real.exp_pos _)
  refine ⟨fun a => c * euclideanNorm (greenFirstMoment (G a) t' y), ?_, ?_⟩
  · filter_upwards [h P G DxG DyG hG] with a ha
    refine (ha x y T t' ht'0 htT).trans (le_of_eq ?_)
    rw [hc]; ring
  · have := ((hCm P G DxG DyG hG t' ht' y).2).const_mul hcpos
    convert this using 1
    rw [hc]; ring

end Lemma919

end QSH
