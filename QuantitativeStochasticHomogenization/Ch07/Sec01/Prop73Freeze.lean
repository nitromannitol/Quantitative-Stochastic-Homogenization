import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Approx
import QuantitativeStochasticHomogenization.Ch03.Sec01.Proposition32
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.AppC.GlobalMeyers

/-!
# Proposition 7.3, the freezing step

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.1, proof of Proposition 7.3 up to (7.17): on a ball `B = B_R(x)` (in the book `R = 2r`),
the field `a` is within `δ` of a constant symmetric matrix `a₀` in the operator norm, and `u ∈ H¹(B)`
solves `-∇·(a∇u) = ∇·F` in `B` with `F ∈ L²(B)`.

`exists_frozen_solution`: there is `v ∈ u + H¹₀(B)` (`v - u ∈ H¹₀(B)`, gradient `∇v = gv`) with
`∇·(a₀∇v) = 0` weakly in `B`, and, for the normalized `L²(B)` norms (`vectorRms`),

* `‖∇u - ∇v‖ ≤ 3 (δ ‖∇u‖ + ‖F‖)` (the form of the book's energy estimate after the absorption of
  the term `δ ‖∇v‖`), and
* `‖∇v‖ ≤ 4 (‖∇u‖ + ‖F‖)` (the bound on `∇v` used with (7.17) to apply Lemma 7.2).

The constants are absolute: they do not depend on `d`, on the ellipticity ratio `Λ` or on `R`. The
hypotheses are `0 ≤ δ ≤ 1/2` and the pointwise bound
`|(a(y) - a₀) ξ| ≤ δ |ξ|` on `B`. The matrix `a₀` is not assumed to be elliptic: from the
ellipticity of `a` (`|ξ|² ≤ ξ·a ξ ≤ Λ |ξ|²`) one gets `(1 - δ)|ξ|² ≤ ξ·a₀ξ ≤ (Λ + δ)|ξ|²`, which
gives the existence of `v` for the rescaled matrix `(1 - δ)⁻¹ a₀`.

The proof tests the equation of `u` and that of `v` with `v - u ∈ H¹₀(B)`
(`HasWeakDivergence.setIntegral_dot_eq_zero_of_H01`); the difference of the two identities is
`∫ e·a₀e = ∫ ((a - a₀)∇u + F)·e` for `e = ∇v - ∇u`, which with Young's inequality gives
`∫ |e|² ≤ 8 (δ² ∫ |∇u|² + ∫ |F|²)`. The book's sign of the `F` term in the testing identity
is corrected, and its first use of the ellipticity of `a` is replaced by that of `a₀`.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary algebra of the dot product -/

private theorem dot_add_left_aux (x y z : Vec d) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem dot_sub_left_aux (x y z : Vec d) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem dot_smul_left_aux (c : ℝ) (x y : Vec d) : dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem dot_smul_right_aux (c : ℝ) (x y : Vec d) : dot x (c • y) = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem dot_comm_aux (x y : Vec d) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem euclideanNorm_sq_eq_aux (v : Vec d) : euclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (euclideanSq_nonneg v)

private theorem abs_dot_le_mul_norm (x y : Vec d) :
    |dot x y| ≤ euclideanNorm x * euclideanNorm y := by
  have h : dot x y ^ 2 ≤ euclideanSq x * euclideanSq y :=
    calc dot x y ^ 2 = (∑ i, x i * y i) ^ 2 := rfl
      _ ≤ (∑ i, x i ^ 2) * ∑ i, y i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = euclideanSq x * euclideanSq y := by simp only [euclideanSq, dot, sq]
  rw [euclideanNorm, euclideanNorm, ← Real.sqrt_mul (euclideanSq_nonneg x)]
  exact Real.abs_le_sqrt h

private theorem euclideanSq_add_le_aux (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * euclideanSq x + 2 * euclideanSq y := by
  have h : ∑ i, (x + y) i * (x + y) i ≤ ∑ i, (2 * (x i * x i) + 2 * (y i * y i)) :=
    Finset.sum_le_sum fun i _ => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (x i - y i)]
  calc euclideanSq (x + y) = ∑ i, (x + y) i * (x + y) i := rfl
    _ ≤ _ := h
    _ = _ := by simp only [euclideanSq, dot, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem euclideanSq_sub_add_self (g e : Vec d) :
    euclideanSq (g - (g + e)) = euclideanSq e := by
  simp only [euclideanSq, dot, Pi.sub_apply, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem young_real {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : 2 * A * B = 1)
    (p f e : ℝ) : (p + f) * e ≤ A * (p * p + f * f) + B * (e * e) := by
  have h2 : A * B * (p + f) ^ 2 = (p + f) ^ 2 / 2 := by
    have : A * B = 1 / 2 := by linarith
    rw [this]; ring
  have h1 : 0 ≤ 2 * B * (B * e ^ 2 + A / 2 * (p + f) ^ 2 - (p + f) * e) := by
    nlinarith [sq_nonneg (2 * B * e - (p + f)), h2]
  have h3 : 0 ≤ B * e ^ 2 + A / 2 * (p + f) ^ 2 - (p + f) * e :=
    (mul_nonneg_iff_of_pos_left (by positivity)).1 h1
  nlinarith [h3, mul_nonneg hA.le (sq_nonneg (p - f))]

/-- Young's inequality for the dot product, with weights `A`, `B`, `2 A B = 1`. -/
private theorem young_dot {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (hAB : 2 * A * B = 1)
    (P Q e : Vec d) :
    dot (P + Q) e ≤ A * (euclideanSq P + euclideanSq Q) + B * euclideanSq e := by
  have h : ∑ i, (P + Q) i * e i ≤ ∑ i, (A * (P i * P i + Q i * Q i) + B * (e i * e i)) :=
    Finset.sum_le_sum fun i _ => by
      simpa only [Pi.add_apply] using young_real hA hB hAB (P i) (Q i) (e i)
  calc dot (P + Q) e = ∑ i, (P + Q) i * e i := rfl
    _ ≤ _ := h
    _ = _ := by simp only [euclideanSq, dot, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- The ellipticity of a matrix within `δ` of an elliptic one:
`(1 - δ)|ξ|² ≤ ξ·a₀ξ ≤ (Λ + δ)|ξ|²`. -/
private theorem frozen_elliptic {Λ δ : ℝ} {M a₀ : Mat d}
    (hM : ∀ ξ, euclideanSq ξ ≤ dot ξ (M.mulVec ξ) ∧ dot ξ (M.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (hclose : ∀ ξ, euclideanNorm ((M - a₀).mulVec ξ) ≤ δ * euclideanNorm ξ) (ξ : Vec d) :
    (1 - δ) * euclideanSq ξ ≤ dot ξ (a₀.mulVec ξ) ∧
      dot ξ (a₀.mulVec ξ) ≤ (Λ + δ) * euclideanSq ξ := by
  have h1 := abs_dot_le_mul_norm ξ ((M - a₀).mulVec ξ)
  have h2 : euclideanNorm ξ * euclideanNorm ((M - a₀).mulVec ξ) ≤
      euclideanNorm ξ * (δ * euclideanNorm ξ) :=
    mul_le_mul_of_nonneg_left (hclose ξ) (euclideanNorm_nonneg ξ)
  have h3 : euclideanNorm ξ * (δ * euclideanNorm ξ) = δ * euclideanSq ξ := by
    rw [← euclideanNorm_sq_eq_aux ξ]; ring
  have e : dot ξ ((M - a₀).mulVec ξ) = dot ξ (M.mulVec ξ) - dot ξ (a₀.mulVec ξ) := by
    rw [Matrix.sub_mulVec]
    simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have h4 := abs_le.1 (h1.trans (h2.trans_eq h3))
  rw [e] at h4
  have h5 := hM ξ
  constructor <;> nlinarith [h4.1, h4.2, h5.1, h5.2]

/-- The sum of the square roots dominates the square root of the sum, with weights. -/
private theorem sqrt_le_mul_add {X Y Z δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) (h : X ≤ K ^ 2 * (δ ^ 2 * Y + Z)) :
    Real.sqrt X ≤ K * (δ * Real.sqrt Y + Real.sqrt Z) := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e1 := Real.sq_sqrt hY
  have e2 := Real.sq_sqrt hZ
  have h3 : K ^ 2 * (δ ^ 2 * Real.sqrt Y ^ 2) = K ^ 2 * (δ ^ 2 * Y) := by rw [e1]
  have h5 : K ^ 2 * Real.sqrt Z ^ 2 = K ^ 2 * Z := by rw [e2]
  have h4 : 0 ≤ K ^ 2 * (δ * Real.sqrt Y * Real.sqrt Z) := by positivity
  nlinarith [h, h3, h5, h4]

/-- The absorption: from `c S ≤ c⁻¹ T + (c/2) S` with `c = 1 - δ`, `δ ≤ 1/2`, one gets `S ≤ 8 T`. -/
private theorem absorb_aux {δ c Se Sg SF : ℝ} (hδ : δ ≤ 1 / 2) (hc : c = 1 - δ) (hSe : 0 ≤ Se)
    (hfin : c * Se ≤ c⁻¹ * (δ ^ 2 * Sg + SF) + c / 2 * Se) :
    Se ≤ 8 * (δ ^ 2 * Sg + SF) := by
  have hc1 : 1 / 2 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have hcne : c ≠ 0 := hc0.ne'
  have h5 := mul_le_mul_of_nonneg_left hfin hc0.le
  have h6 : c * (c⁻¹ * (δ ^ 2 * Sg + SF) + c / 2 * Se) =
      (δ ^ 2 * Sg + SF) + c ^ 2 / 2 * Se := by
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hcne, one_mul]; ring
  have hc2 : 1 / 4 ≤ c ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hc1) (by linarith : (0 : ℝ) ≤ c + 1 / 2)]
  nlinarith [h5, h6, mul_nonneg (sub_nonneg.2 hc2) hSe]

private theorem rms_aux {V Se Sg SF δ : ℝ} (hV : 0 ≤ V) (hSg : 0 ≤ Sg) (hSF : 0 ≤ SF)
    (h : Se ≤ 8 * (δ ^ 2 * Sg + SF)) : V * Se ≤ 3 ^ 2 * (δ ^ 2 * (V * Sg) + V * SF) := by
  have h8 := mul_le_mul_of_nonneg_left h hV
  have hn : 0 ≤ δ ^ 2 * (V * Sg) + V * SF :=
    add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hV hSg)) (mul_nonneg hV hSF)
  nlinarith [h8, hn]

private theorem rms_aux2 {V Sk Sg SF : ℝ} (hV : 0 ≤ V) (h : Sk ≤ 16 * (Sg + SF)) :
    V * Sk ≤ 4 ^ 2 * ((1 : ℝ) ^ 2 * (V * Sg) + V * SF) := by
  have h8 := mul_le_mul_of_nonneg_left h hV
  nlinarith [h8]

private theorem sum_aux {δ Sk Sg Se SF : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hSg : 0 ≤ Sg)
    (h1 : Sk ≤ 2 * Sg + 2 * Se) (hb : Se ≤ 8 * (δ ^ 2 * Sg + SF)) :
    Sk ≤ 16 * (Sg + SF) := by
  have hδ2 : δ ^ 2 ≤ 1 / 4 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hδ2) hSg]

/-! ## The energy estimate -/

/-- The core of the freezing step, with integrals: there is `w ∈ H¹₀(B)` such that
`v = u + w` solves `∇·(a₀∇v) = 0` and `∫_B |∇w|² ≤ 8 (δ² ∫_B |∇u|² + ∫_B |F|²)`,
`∫_B |∇u + ∇w|² ≤ 16 (∫_B |∇u|² + ∫_B |F|²)`. -/
private theorem frozen_core {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) (a : CoefficientField d Λ)
    {x : Vec d} {R : ℝ} (hR : 0 < R) (a₀ : Mat d) (ha₀ : a₀.transpose = a₀) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hclose : ∀ y ∈ ball x R, ∀ ξ, euclideanNorm ((a y - a₀).mulVec ξ) ≤ δ * euclideanNorm ξ)
    {g F : Vec d → Vec d} (hg : MemLp g 2 (volume.restrict (ball x R)))
    (hF : ∀ i, MemLp (fun y => F y i) 2 (volume.restrict (ball x R)))
    (hdiv : HasWeakDivergence (ball x R) (fun y => (a y).mulVec (g y) + F y) (fun _ => 0)) :
    ∃ (w : Vec d → ℝ) (gw : Vec d → Vec d), H01 (ball x R) w gw ∧
      HasWeakDivergence (ball x R) (fun y => a₀.mulVec (g y + gw y)) (fun _ => 0) ∧
      (∫ y in ball x R, euclideanSq (gw y) ≤
        8 * (δ ^ 2 * (∫ y in ball x R, euclideanSq (g y)) + ∫ y in ball x R, euclideanSq (F y))) ∧
      ∫ y in ball x R, euclideanSq (g y + gw y) ≤
        16 * ((∫ y in ball x R, euclideanSq (g y)) + ∫ y in ball x R, euclideanSq (F y)) := by
  classical
  set U := ball x R with hU
  have hUm : MeasurableSet U := measurableSet_ball' x R
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hxU : x ∈ U := mem_ball_self x hR
  have hell : ∀ ξ, (1 - δ) * euclideanSq ξ ≤ dot ξ (a₀.mulVec ξ) ∧
      dot ξ (a₀.mulVec ξ) ≤ (Λ + δ) * euclideanSq ξ :=
    frozen_elliptic (a.elliptic x) (hclose x hxU)
  have hc0 : 0 < 1 - δ := by linarith
  set c := 1 - δ with hc
  have hcne : c ≠ 0 := hc0.ne'
  have hc1 : 1 / 2 ≤ c := by linarith
  have hAt : (c⁻¹ • a₀).transpose = c⁻¹ • a₀ := by rw [Matrix.transpose_smul, ha₀]
  have hAmul : ∀ v : Vec d, (c⁻¹ • a₀).mulVec v = c⁻¹ • a₀.mulVec v := fun v => by
    rw [Matrix.smul_mulVec]
  have hA1 : ∀ ξ, euclideanSq ξ ≤ dot ξ ((c⁻¹ • a₀).mulVec ξ) := fun ξ => by
    rw [hAmul, dot_smul_right_aux, inv_mul_eq_div, le_div_iff₀ hc0]
    linarith [(hell ξ).1]
  have hA2 : ∀ ξ, dot ξ ((c⁻¹ • a₀).mulVec ξ) ≤ (c⁻¹ * (Λ + δ)) * euclideanSq ξ := fun ξ => by
    rw [hAmul, dot_smul_right_aux]
    calc c⁻¹ * dot ξ (a₀.mulVec ξ) ≤ c⁻¹ * ((Λ + δ) * euclideanSq ξ) :=
          mul_le_mul_of_nonneg_left (hell ξ).2 (inv_nonneg.2 hc0.le)
      _ = c⁻¹ * (Λ + δ) * euclideanSq ξ := by ring
  have hΛ' : 1 ≤ c⁻¹ * (Λ + δ) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc0]; linarith
  have hgc : ∀ i, MemLp (fun y => g y i) 2 (volume.restrict U) := fun i => hg.eval i
  obtain ⟨w, gw, hw, hdw⟩ := exists_ballDirichlet_center hΛ' hd hAt (fun ξ => ⟨hA1 ξ, hA2 ξ⟩) x
    hR hg
  have hgw : MemLp gw 2 (volume.restrict U) := hw.2.1
  have hgwc : ∀ i, MemLp (fun y => gw y i) 2 (volume.restrict U) := fun i => hgw.eval i
  have hFm : MemLp F 2 (volume.restrict U) := memLp_pi_iff.2 hF
  -- the fluxes
  have hG1 : MemLp (fun y => (a y).mulVec (g y) + F y) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i => (memLp_coefficient_mulVec_apply_of_coord hΛ0 a hgc i).add (hF i)
  have hG2 : MemLp (fun y => (c⁻¹ • a₀).mulVec (gw y + g y)) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i =>
      TwoScale.memLp_const_mulVec _ (fun j => (hgwc j).add (hgc j)) i
  have hH0 : MemLp (fun y => a₀.mulVec (g y)) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i => TwoScale.memLp_const_mulVec _ hgc i
  have hK : MemLp (fun y => a₀.mulVec (gw y)) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i => TwoScale.memLp_const_mulVec _ hgwc i
  have p1 : ∫ y in U, dot ((a y).mulVec (g y) + F y) (gw y) = 0 :=
    HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hG1 hdiv hw
  have p2 : ∫ y in U, dot ((c⁻¹ • a₀).mulVec (gw y + g y)) (gw y) = 0 :=
    HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hG2 hdw hw
  have iG1 := integrable_dot_of_memLp_two hG1 hgw
  have iG2 := integrable_dot_of_memLp_two hG2 hgw
  have iH0 := integrable_dot_of_memLp_two hH0 hgw
  have iK := integrable_dot_of_memLp_two hK hgw
  have ig : Integrable (fun y => euclideanSq (g y)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hg hg
  have iF : Integrable (fun y => euclideanSq (F y)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hFm hFm
  have ie : Integrable (fun y => euclideanSq (gw y)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hgw hgw
  -- the identity `∫ e·a₀e = ∫ ((a - a₀)∇u + F)·e`
  have hpt : ∀ y, dot (a₀.mulVec (gw y)) (gw y) =
      c * dot ((c⁻¹ • a₀).mulVec (gw y + g y)) (gw y) - dot (a₀.mulVec (g y)) (gw y) := by
    intro y
    have h1 : (c⁻¹ • a₀).mulVec (gw y + g y) = c⁻¹ • (a₀.mulVec (gw y) + a₀.mulVec (g y)) := by
      rw [hAmul, Matrix.mulVec_add]
    have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hcne
    rw [h1, dot_smul_left_aux, dot_add_left_aux]
    linear_combination
      (-(dot (a₀.mulVec (gw y)) (gw y) + dot (a₀.mulVec (g y)) (gw y))) * hcc
  have hA : ∫ y in U, dot (a₀.mulVec (gw y)) (gw y) =
      -∫ y in U, dot (a₀.mulVec (g y)) (gw y) := by
    calc ∫ y in U, dot (a₀.mulVec (gw y)) (gw y)
        = ∫ y in U, (c * dot ((c⁻¹ • a₀).mulVec (gw y + g y)) (gw y) -
            dot (a₀.mulVec (g y)) (gw y)) := integral_congr_ae (Eventually.of_forall hpt)
      _ = c * (∫ y in U, dot ((c⁻¹ • a₀).mulVec (gw y + g y)) (gw y)) -
            ∫ y in U, dot (a₀.mulVec (g y)) (gw y) := by
          rw [integral_sub (iG2.const_mul c) iH0, integral_const_mul]
      _ = _ := by rw [p2]; ring
  have hB : ∫ y in U, dot ((a y).mulVec (g y) + F y - a₀.mulVec (g y)) (gw y) =
      -∫ y in U, dot (a₀.mulVec (g y)) (gw y) := by
    have e : ∀ y, dot ((a y).mulVec (g y) + F y - a₀.mulVec (g y)) (gw y) =
        dot ((a y).mulVec (g y) + F y) (gw y) - dot (a₀.mulVec (g y)) (gw y) :=
      fun y => dot_sub_left_aux _ _ _
    rw [integral_congr_ae (Eventually.of_forall e), integral_sub iG1 iH0, p1, zero_sub]
  -- pointwise bounds
  have hlow : ∀ y ∈ U, c * euclideanSq (gw y) ≤ dot (a₀.mulVec (gw y)) (gw y) := fun y _ => by
    rw [dot_comm_aux]; exact (hell (gw y)).1
  have hup : ∀ y ∈ U, dot ((a y).mulVec (g y) + F y - a₀.mulVec (g y)) (gw y) ≤
      c⁻¹ * (δ ^ 2 * euclideanSq (g y) + euclideanSq (F y)) + c / 2 * euclideanSq (gw y) := by
    intro y hy
    have e1 : (a y).mulVec (g y) + F y - a₀.mulVec (g y) = (a y - a₀).mulVec (g y) + F y := by
      rw [Matrix.sub_mulVec]; abel
    have hP : euclideanSq ((a y - a₀).mulVec (g y)) ≤ δ ^ 2 * euclideanSq (g y) := by
      have h := hclose y hy (g y)
      have h0 := euclideanNorm_nonneg ((a y - a₀).mulVec (g y))
      have h6 := pow_le_pow_left₀ h0 h 2
      rw [mul_pow, euclideanNorm_sq_eq_aux, euclideanNorm_sq_eq_aux] at h6
      exact h6
    have hy2 := young_dot (A := c⁻¹) (B := c / 2) (inv_pos.2 hc0) (by positivity)
      (by field_simp) ((a y - a₀).mulVec (g y)) (F y) (gw y)
    have h7 := mul_le_mul_of_nonneg_left hP (inv_nonneg.2 hc0.le)
    rw [e1]
    linarith [hy2, h7]
  have hS0 : 0 ≤ ∫ y in U, euclideanSq (gw y) := integral_nonneg fun y => euclideanSq_nonneg _
  have hSg0 : 0 ≤ ∫ y in U, euclideanSq (g y) := integral_nonneg fun y => euclideanSq_nonneg _
  have hSF0 : 0 ≤ ∫ y in U, euclideanSq (F y) := integral_nonneg fun y => euclideanSq_nonneg _
  have hmono1 : c * ∫ y in U, euclideanSq (gw y) ≤
      ∫ y in U, dot (a₀.mulVec (gw y)) (gw y) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (ie.const_mul c) iK hUm hlow
  have hmono2 : ∫ y in U, dot ((a y).mulVec (g y) + F y - a₀.mulVec (g y)) (gw y) ≤
      c⁻¹ * (δ ^ 2 * (∫ y in U, euclideanSq (g y)) + ∫ y in U, euclideanSq (F y)) +
        c / 2 * ∫ y in U, euclideanSq (gw y) := by
    have iX : Integrable (fun y => dot ((a y).mulVec (g y) + F y - a₀.mulVec (g y)) (gw y))
        (volume.restrict U) := integrable_dot_of_memLp_two (hG1.sub hH0) hgw
    have iR1 : Integrable (fun y => c⁻¹ * (δ ^ 2 * euclideanSq (g y) + euclideanSq (F y)))
        (volume.restrict U) := ((ig.const_mul _).add iF).const_mul _
    have iR : Integrable (fun y => c⁻¹ * (δ ^ 2 * euclideanSq (g y) + euclideanSq (F y)) +
        c / 2 * euclideanSq (gw y)) (volume.restrict U) := iR1.add (ie.const_mul _)
    have e1 : ∫ y in U, c⁻¹ * (δ ^ 2 * euclideanSq (g y) + euclideanSq (F y)) =
        c⁻¹ * (δ ^ 2 * (∫ y in U, euclideanSq (g y)) + ∫ y in U, euclideanSq (F y)) := by
      rw [integral_const_mul, integral_add (ig.const_mul _) iF, integral_const_mul]
    have e2 : ∫ y in U, c / 2 * euclideanSq (gw y) = c / 2 * ∫ y in U, euclideanSq (gw y) :=
      integral_const_mul _ _
    calc _ ≤ ∫ y in U, (c⁻¹ * (δ ^ 2 * euclideanSq (g y) + euclideanSq (F y)) +
          c / 2 * euclideanSq (gw y)) := setIntegral_mono_on iX iR hUm hup
      _ = _ := by rw [integral_add iR1 (ie.const_mul _), e1, e2]
  have hfin : c * ∫ y in U, euclideanSq (gw y) ≤
      c⁻¹ * (δ ^ 2 * (∫ y in U, euclideanSq (g y)) + ∫ y in U, euclideanSq (F y)) +
        c / 2 * ∫ y in U, euclideanSq (gw y) :=
    calc c * ∫ y in U, euclideanSq (gw y) ≤ ∫ y in U, dot (a₀.mulVec (gw y)) (gw y) := hmono1
      _ = ∫ y in U, dot ((a y).mulVec (g y) + F y - a₀.mulVec (g y)) (gw y) := by
          rw [hA, hB]
      _ ≤ _ := hmono2
  have hbound : ∫ y in U, euclideanSq (gw y) ≤
      8 * (δ ^ 2 * (∫ y in U, euclideanSq (g y)) + ∫ y in U, euclideanSq (F y)) :=
    absorb_aux hδ hc hS0 hfin
  refine ⟨w, gw, hw, ?_, hbound, ?_⟩
  · have h := hdw.const_smul' c
    have e : (fun y => c • (c⁻¹ • a₀).mulVec (gw y + g y)) =
        fun y => a₀.mulVec (g y + gw y) := funext fun y => by
      rw [hAmul, add_comm (gw y), smul_inv_smul₀ hcne]
    rwa [e] at h
  · have hk : MemLp (fun y => g y + gw y) 2 (volume.restrict U) := hg.add hgw
    have ik : Integrable (fun y => euclideanSq (g y + gw y)) (volume.restrict U) :=
      integrable_dot_of_memLp_two hk hk
    have h1 : ∫ y in U, euclideanSq (g y + gw y) ≤
        ∫ y in U, (2 * euclideanSq (g y) + 2 * euclideanSq (gw y)) :=
      integral_mono ik ((ig.const_mul 2).add (ie.const_mul 2))
        (fun y => euclideanSq_add_le_aux (g y) (gw y))
    rw [integral_add (ig.const_mul 2) (ie.const_mul 2), integral_const_mul,
      integral_const_mul] at h1
    exact sum_aux hδ0 hδ hSg0 h1 hbound

/-! ## The freezing step -/

/-- **The freezing step of Proposition 7.3** (Section 7.1, up to (7.17)). Let `a ∈ Ω`, `a₀` a
constant symmetric matrix and `0 ≤ δ ≤ 1/2` with `|(a(y) - a₀) ξ| ≤ δ |ξ|` for `y ∈ B_R(x)`
(`sup_{B_R(x)} |a - a₀| ≤ δ` in the operator norm), and let `u ∈ H¹(B_R(x))` with gradient `g` solve
`-∇·(a∇u) = ∇·F` in `B_R(x)`, `F ∈ L²(B_R(x))` (the flux `a g + F` has weak divergence `0`). Then
there is `v` with `v - u ∈ H¹₀(B_R(x))`, `v ∈ H¹(B_R(x))` of gradient `gv`, and `∇·(a₀ gv) = 0`
weakly in `B_R(x)`, with the estimates, in the normalized `L²(B_R(x))` norms,
`‖∇u - ∇v‖ ≤ 3 (δ ‖∇u‖ + ‖F‖)` and `‖∇v‖ ≤ 4 (‖∇u‖ + ‖F‖)`.

The constants `3`, `4` are absolute; the ellipticity of `a₀` is not assumed, it follows from that of
`a` (it is `(1 - δ)|ξ|² ≤ ξ·a₀ξ ≤ (Λ + δ)|ξ|²`). In the book `R = 2r` and `v = u_{x,r}`. -/
theorem exists_frozen_solution {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) (a : CoefficientField d Λ)
    {x : Vec d} {R : ℝ} (hR : 0 < R) (a₀ : Mat d) (ha₀ : a₀.transpose = a₀) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hclose : ∀ y ∈ ball x R, ∀ ξ, euclideanNorm ((a y - a₀).mulVec ξ) ≤ δ * euclideanNorm ξ)
    {u : Vec d → ℝ} {g F : Vec d → Vec d} (hu : H1 (ball x R) u g)
    (hF : ∀ i, MemLp (fun y => F y i) 2 (volume.restrict (ball x R)))
    (hdiv : HasWeakDivergence (ball x R) (fun y => (a y).mulVec (g y) + F y) (fun _ => 0)) :
    ∃ (v : Vec d → ℝ) (gv : Vec d → Vec d),
      H01 (ball x R) (fun y => v y - u y) (fun y => gv y - g y) ∧ H1 (ball x R) v gv ∧
      HasWeakDivergence (ball x R) (fun y => a₀.mulVec (gv y)) (fun _ => 0) ∧
      vectorRms volume (ball x R) (fun y => g y - gv y) ≤
        3 * (δ * vectorRms volume (ball x R) g + vectorRms volume (ball x R) F) ∧
      vectorRms volume (ball x R) gv ≤
        4 * (vectorRms volume (ball x R) g + vectorRms volume (ball x R) F) := by
  obtain ⟨w, gw, hw, hdw, hb1, hb2⟩ :=
    frozen_core hΛ hd a hR a₀ ha₀ hδ0 hδ hclose hu.2.1 hF hdiv
  refine ⟨fun y => u y + w y, fun y => g y + gw y, ?_, ?_, hdw, ?_, ?_⟩
  · show H01 (ball x R) (fun y => u y + w y - u y) (fun y => g y + gw y - g y)
    have e1 : (fun y => u y + w y - u y) = w := funext fun y => by ring
    have e2 : (fun y => g y + gw y - g y) = gw := funext fun y => by simp
    rw [e1, e2]; exact hw
  · exact ⟨hu.1.add hw.1, hu.2.1.add hw.2.1, hasWeakGradient_add hu.2.2 hw.2.2.1⟩
  · have hV : ∀ f : Vec d → Vec d, vectorRms volume (ball x R) f =
        Real.sqrt ((volume.real (ball x R))⁻¹ * ∫ y in ball x R, euclideanSq (f y)) :=
      fun f => by
        unfold vectorRms
        rw [setAverage_eq, smul_eq_mul]
    have hV0 : 0 ≤ (volume.real (ball x R))⁻¹ := inv_nonneg.2 measureReal_nonneg
    have e : vectorRms volume (ball x R) (fun y => g y - (g y + gw y)) =
        Real.sqrt ((volume.real (ball x R))⁻¹ * ∫ y in ball x R, euclideanSq (gw y)) := by
      rw [hV]
      simp only [euclideanSq_sub_add_self]
    show vectorRms volume (ball x R) (fun y => g y - (g y + gw y)) ≤ _
    rw [e, hV g, hV F]
    refine sqrt_le_mul_add hδ0 (by norm_num) (mul_nonneg hV0 (integral_nonneg fun y =>
      euclideanSq_nonneg _)) (mul_nonneg hV0 (integral_nonneg fun y => euclideanSq_nonneg _)) ?_
    exact rms_aux hV0 (integral_nonneg fun y => euclideanSq_nonneg _)
      (integral_nonneg fun y => euclideanSq_nonneg _) hb1
  · have hV : ∀ f : Vec d → Vec d, vectorRms volume (ball x R) f =
        Real.sqrt ((volume.real (ball x R))⁻¹ * ∫ y in ball x R, euclideanSq (f y)) :=
      fun f => by
        unfold vectorRms
        rw [setAverage_eq, smul_eq_mul]
    have hV0 : 0 ≤ (volume.real (ball x R))⁻¹ := inv_nonneg.2 measureReal_nonneg
    show vectorRms volume (ball x R) (fun y => g y + gw y) ≤ _
    rw [hV, hV g, hV F]
    have h := sqrt_le_mul_add (X := (volume.real (ball x R))⁻¹ *
        ∫ y in ball x R, euclideanSq (g y + gw y)) (δ := 1) (K := 4) zero_le_one (by norm_num)
      (mul_nonneg hV0 (integral_nonneg fun y => euclideanSq_nonneg _))
      (mul_nonneg hV0 (integral_nonneg fun y => euclideanSq_nonneg _)) (rms_aux2 hV0 hb2)
    simpa only [one_mul] using h

end QSH
