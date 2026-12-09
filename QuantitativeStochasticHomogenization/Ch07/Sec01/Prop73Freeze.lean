import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Approx
import QuantitativeStochasticHomogenization.Ch03.Sec01.Proposition32
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.AppC.GlobalMeyers
import QuantitativeStochasticHomogenization.Ch01.Sec05.Theorem117
import QuantitativeStochasticHomogenization.AppB.TheoremB9

/-!
# Proposition 7.3, the freezing step

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.1, proof of Proposition 7.3 up to (7.17): on a ball `B = B_R(x)` (in the book `R = 2r`),
the field `a` is within `δ` of a constant symmetric matrix `a₀` in the operator norm, and `u ∈ H¹(B)`
solves `-∇·(a∇u) = ∇·F` in `B` with `F ∈ L²(B)`.

`exists_frozen_solution`: there is `v ∈ u + H¹₀(B)` (`v - u ∈ H¹₀(B)`, gradient `∇v = gv`) with
`∇·(a₀∇v) = 0` weakly in `B`, and, for the normalized `L²(B)` norms (`vectorRms`),

* `‖∇u - ∇v‖ ≤ 3 (δ ‖∇u‖ + ‖F‖)` (the book's energy estimate after the reabsorption of the term
  `δ ‖∇v‖`), and
* `‖∇v‖ ≤ 4 (‖∇u‖ + ‖F‖)` (the bound on `∇v` used with (7.17) to apply Lemma 7.2).

The constants are absolute: they do not depend on `d`, on the ellipticity ratio `Λ` or on `R`. The
hypotheses are `0 ≤ δ ≤ 1/2` and the pointwise bound
`|(a(y) - a₀) ξ| ≤ δ |ξ|` on `B`. The matrix `a₀` is not assumed to be elliptic: from the
ellipticity of `a` (`|ξ|² ≤ ξ·a ξ ≤ Λ |ξ|²`) one gets `(1 - δ)|ξ|² ≤ ξ·a₀ξ ≤ (Λ + δ)|ξ|²` (the
book's `½ Id ≤ a₀ ≤ 2Λ Id` for `δ ≤ 1/2`), which gives the existence of `v` for the rescaled
matrix `(1 - δ)⁻¹ a₀`.

The proof is the book's (AKM 17571-17599). Testing the equations of `u` and `v` with
`v - u ∈ H¹₀(B)` (`HasWeakDivergence.setIntegral_dot_eq_zero_of_H01`) and subtracting gives, for
`e = ∇v - ∇u`, `∫ e·a e = ∫ ((a - a₀)∇v + F)·e` (the book writes it with `∇u - ∇v`; the sign of
its `F` term is corrected). The left side is at least `∫ |e|²` by the ellipticity of `a`. Young's
inequality gives `∫ |e|² ≤ ∫ |(a - a₀)∇v + F|²`, so `‖e‖ ≤ δ ‖∇v‖ + ‖F‖`. The triangle
inequality gives `‖∇v‖ ≤ ‖∇u‖ + δ ‖∇v‖ + ‖F‖`, and the reabsorption of `δ ‖∇v‖` (for
`δ ≤ 1/2`) gives `‖∇v‖ ≤ 2 (‖∇u‖ + ‖F‖)`, whence `‖e‖ ≤ 2δ ‖∇u‖ + 2 ‖F‖`.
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

private theorem euclideanSq_sub_add_self (g e : Vec d) :
    euclideanSq (g - (g + e)) = euclideanSq e := by
  simp only [euclideanSq, dot, Pi.sub_apply, Pi.add_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Young's inequality for the dot product: `x·e ≤ ½|x|² + ½|e|²`. -/
private theorem dot_le_half_add_half (x e : Vec d) :
    dot x e ≤ 1 / 2 * euclideanSq x + 1 / 2 * euclideanSq e := by
  have h : ∑ i, x i * e i ≤ ∑ i, (1 / 2 * (x i * x i) + 1 / 2 * (e i * e i)) :=
    Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - e i)]
  calc dot x e = ∑ i, x i * e i := rfl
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

/-- The normalized `L²` norm is monotone under a pointwise bound with a factor:
`|G| ≤ δ |H|` on `U` gives `‖G‖_{L̲²(U)} ≤ δ ‖H‖_{L̲²(U)}`. -/
private theorem vectorRms_le_mul_of_forall_le {U : Set (Vec d)} (hU : MeasurableSet U)
    {G H : Vec d → Vec d} {δ : ℝ} (hδ : 0 ≤ δ)
    (iG : Integrable (fun y => euclideanSq (G y)) (volume.restrict U))
    (iH : Integrable (fun y => euclideanSq (H y)) (volume.restrict U))
    (h : ∀ y ∈ U, euclideanSq (G y) ≤ δ ^ 2 * euclideanSq (H y)) :
    vectorRms volume U G ≤ δ * vectorRms volume U H := by
  unfold vectorRms
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hV0 : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.2 measureReal_nonneg
  have hint : ∫ y in U, euclideanSq (G y) ≤ δ ^ 2 * ∫ y in U, euclideanSq (H y) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on iG (iH.const_mul _) hU h
  calc Real.sqrt ((volume.real U)⁻¹ * ∫ y in U, euclideanSq (G y)) ≤
        Real.sqrt (δ ^ 2 * ((volume.real U)⁻¹ * ∫ y in U, euclideanSq (H y))) := by
        refine Real.sqrt_le_sqrt ?_
        calc (volume.real U)⁻¹ * ∫ y in U, euclideanSq (G y) ≤
              (volume.real U)⁻¹ * (δ ^ 2 * ∫ y in U, euclideanSq (H y)) :=
              mul_le_mul_of_nonneg_left hint hV0
          _ = _ := by ring
    _ = δ * Real.sqrt ((volume.real U)⁻¹ * ∫ y in U, euclideanSq (H y)) := by
        rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ]

/-! ## The energy estimate -/

/-- The core of the freezing step: there is `w ∈ H¹₀(B)` such that `v = u + w` solves
`∇·(a₀∇v) = 0`, and, with `e = ∇w = ∇v - ∇u`, `∫_B |e|² ≤ ∫_B |(a - a₀)∇v + F|²`. This is the
book's computation (AKM 17571-17587): testing the two equations with `v - u` and subtracting gives
`∫ e·a e = ∫ ((a - a₀)∇v + F)·e`; the left side is at least `∫ |e|²` (ellipticity of `a`), and
Young's inequality bounds the right side by `½ ∫ |(a - a₀)∇v + F|² + ½ ∫ |e|²`. -/
private theorem frozen_core {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) (a : CoefficientField d Λ)
    {x : Vec d} {R : ℝ} (hR : 0 < R) (a₀ : Mat d) (ha₀ : a₀.transpose = a₀) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hclose : ∀ y ∈ ball x R, ∀ ξ, euclideanNorm ((a y - a₀).mulVec ξ) ≤ δ * euclideanNorm ξ)
    {g F : Vec d → Vec d} (hg : MemLp g 2 (volume.restrict (ball x R)))
    (hF : ∀ i, MemLp (fun y => F y i) 2 (volume.restrict (ball x R)))
    (hdiv : HasWeakDivergence (ball x R) (fun y => (a y).mulVec (g y) + F y) (fun _ => 0)) :
    ∃ (w : Vec d → ℝ) (gw : Vec d → Vec d), H01 (ball x R) w gw ∧
      HasWeakDivergence (ball x R) (fun y => a₀.mulVec (g y + gw y)) (fun _ => 0) ∧
      ∫ y in ball x R, euclideanSq (gw y) ≤
        ∫ y in ball x R, euclideanSq ((a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y) + F y) := by
  classical
  set U := ball x R with hU
  have hUm : MeasurableSet U := measurableSet_ball' x R
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hxU : x ∈ U := mem_ball_self x hR
  -- the existence of `u_{x,r}`, with the ellipticity of `a₀`
  have hell : ∀ ξ, (1 - δ) * euclideanSq ξ ≤ dot ξ (a₀.mulVec ξ) ∧
      dot ξ (a₀.mulVec ξ) ≤ (Λ + δ) * euclideanSq ξ :=
    frozen_elliptic (a.elliptic x) (hclose x hxU)
  have hc0 : 0 < 1 - δ := by linarith
  set c := 1 - δ with hc
  have hcne : c ≠ 0 := hc0.ne'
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
  have hvc : ∀ i, MemLp (fun y => (g y + gw y) i) 2 (volume.restrict U) := fun i =>
    (hgc i).add (hgwc i)
  -- the fluxes
  have hG1 : MemLp (fun y => (a y).mulVec (g y) + F y) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i => (memLp_coefficient_mulVec_apply_of_coord hΛ0 a hgc i).add (hF i)
  have hG2 : MemLp (fun y => (c⁻¹ • a₀).mulVec (gw y + g y)) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i =>
      TwoScale.memLp_const_mulVec _ (fun j => (hgwc j).add (hgc j)) i
  have hX : MemLp (fun y => (a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y) + F y) 2
      (volume.restrict U) :=
    memLp_pi_iff.2 fun i => ((memLp_coefficient_mulVec_apply_of_coord hΛ0 a hvc i).sub
      (TwoScale.memLp_const_mulVec _ hvc i)).add (hF i)
  have hae : MemLp (fun y => (a y).mulVec (gw y)) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i => memLp_coefficient_mulVec_apply_of_coord hΛ0 a hgwc i
  -- testing the two equations with `v - u = w`
  have p1 : ∫ y in U, dot ((a y).mulVec (g y) + F y) (gw y) = 0 :=
    HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hG1 hdiv hw
  have p2 : ∫ y in U, dot ((c⁻¹ • a₀).mulVec (gw y + g y)) (gw y) = 0 :=
    HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hG2 hdw hw
  have iG1 := integrable_dot_of_memLp_two hG1 hgw
  have iG2 := integrable_dot_of_memLp_two hG2 hgw
  have iX := integrable_dot_of_memLp_two hX hgw
  have iae := integrable_dot_of_memLp_two hae hgw
  have iXX : Integrable (fun y => euclideanSq ((a y).mulVec (g y + gw y) -
      a₀.mulVec (g y + gw y) + F y)) (volume.restrict U) := integrable_dot_of_memLp_two hX hX
  have ie : Integrable (fun y => euclideanSq (gw y)) (volume.restrict U) :=
    integrable_dot_of_memLp_two hgw hgw
  -- the identity `∫ e·a e = ∫ ((a - a₀)∇v + F)·e`, after subtracting
  have hpt : ∀ y, dot ((a y).mulVec (gw y)) (gw y) =
      dot ((a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y) + F y) (gw y) -
        dot ((a y).mulVec (g y) + F y) (gw y) +
          c * dot ((c⁻¹ • a₀).mulVec (gw y + g y)) (gw y) := by
    intro y
    have h1 : (c⁻¹ • a₀).mulVec (gw y + g y) = c⁻¹ • a₀.mulVec (g y + gw y) := by
      rw [hAmul, add_comm (gw y)]
    have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hcne
    rw [h1, dot_smul_left_aux]
    simp only [Matrix.mulVec_add, dot_add_left_aux, dot_sub_left_aux]
    linear_combination
      (-(dot (a₀.mulVec (g y)) (gw y) + dot (a₀.mulVec (gw y)) (gw y))) * hcc
  have hid : ∫ y in U, dot ((a y).mulVec (gw y)) (gw y) =
      ∫ y in U, dot ((a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y) + F y) (gw y) := by
    have iS : Integrable (fun y =>
        dot ((a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y) + F y) (gw y) -
          dot ((a y).mulVec (g y) + F y) (gw y)) (volume.restrict U) := iX.sub iG1
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_add iS (iG2.const_mul c),
      integral_sub iX iG1, integral_const_mul, p1, p2]
    ring
  -- the ellipticity of `a` on the left
  have hlow : ∫ y in U, euclideanSq (gw y) ≤ ∫ y in U, dot ((a y).mulVec (gw y)) (gw y) :=
    setIntegral_mono_on ie iae hUm fun y _ => by
      rw [dot_comm_aux]; exact (a.elliptic y (gw y)).1
  -- Young's inequality on the right
  have hyoung : ∫ y in U, dot ((a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y) + F y) (gw y) ≤
      1 / 2 * (∫ y in U, euclideanSq ((a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y) + F y)) +
        1 / 2 * ∫ y in U, euclideanSq (gw y) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (iXX.const_mul (1 / 2)) (ie.const_mul (1 / 2))]
    exact integral_mono iX ((iXX.const_mul _).add (ie.const_mul _))
      fun y => dot_le_half_add_half _ _
  refine ⟨w, gw, hw, ?_, by linarith⟩
  have h := hdw.const_smul' c
  have e : (fun y => c • (c⁻¹ • a₀).mulVec (gw y + g y)) =
      fun y => a₀.mulVec (g y + gw y) := funext fun y => by
    rw [hAmul, add_comm (gw y), smul_inv_smul₀ hcne]
  rwa [e] at h

/-! ## The freezing step -/

/-- **The freezing step of Proposition 7.3** (Section 7.1, up to (7.17)). Let `a ∈ Ω`, `a₀` a
constant symmetric matrix and `0 ≤ δ ≤ 1/2` with `|(a(y) - a₀) ξ| ≤ δ |ξ|` for `y ∈ B_R(x)`
(`sup_{B_R(x)} |a - a₀| ≤ δ` in the operator norm), and let `u ∈ H¹(B_R(x))` with gradient `g` solve
`-∇·(a∇u) = ∇·F` in `B_R(x)`, `F ∈ L²(B_R(x))` (the flux `a g + F` has weak divergence `0`). Then
there is `v` with `v - u ∈ H¹₀(B_R(x))`, `v ∈ H¹(B_R(x))` of gradient `gv`, and `∇·(a₀ gv) = 0`
weakly in `B_R(x)`, with the estimates, in the normalized `L²(B_R(x))` norms,
`‖∇u - ∇v‖ ≤ 3 (δ ‖∇u‖ + ‖F‖)` and `‖∇v‖ ≤ 4 (‖∇u‖ + ‖F‖)`.

The proof is the book's: the energy estimate `‖∇u - ∇v‖ ≤ δ ‖∇v‖ + ‖F‖` (`frozen_core` and the
triangle inequality in `L²`), the triangle inequality `‖∇v‖ ≤ ‖∇u - ∇v‖ + ‖∇u‖`, and the
reabsorption of `δ ‖∇v‖` for `δ ≤ 1/2`, which give `‖∇v‖ ≤ 2 (‖∇u‖ + ‖F‖)` and
`‖∇u - ∇v‖ ≤ 2δ ‖∇u‖ + 2 ‖F‖`. The constants `3`, `4` are absolute; the ellipticity of `a₀` is not
assumed, it follows from that of `a` (it is `(1 - δ)|ξ|² ≤ ξ·a₀ξ ≤ (Λ + δ)|ξ|²`). In the book
`R = 2r` and `v = u_{x,r}`. -/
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
  obtain ⟨w, gw, hw, hdw, hb⟩ :=
    frozen_core hΛ hd a hR a₀ ha₀ hδ0 hδ hclose hu.2.1 hF hdiv
  refine ⟨fun y => u y + w y, fun y => g y + gw y, ?_, ?_, hdw, ?_⟩
  · show H01 (ball x R) (fun y => u y + w y - u y) (fun y => g y + gw y - g y)
    have e1 : (fun y => u y + w y - u y) = w := funext fun y => by ring
    have e2 : (fun y => g y + gw y - g y) = gw := funext fun y => by simp
    rw [e1, e2]; exact hw
  · exact ⟨hu.1.add hw.1, hu.2.1.add hw.2.1, hasWeakGradient_add hu.2.2 hw.2.2.1⟩
  set U := ball x R with hU
  have hUm : MeasurableSet U := measurableSet_ball' x R
  have hU0 : volume U ≠ 0 := (volume_ball_pos_of_pos x hR).ne'
  have hUt : volume U ≠ ⊤ := volume_ball_ne_top_of_pos x hR
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hg : MemLp g 2 (volume.restrict U) := hu.2.1
  have hgw : MemLp gw 2 (volume.restrict U) := hw.2.1
  have hgc : ∀ i, MemLp (fun y => g y i) 2 (volume.restrict U) := fun i => hg.eval i
  have hgwc : ∀ i, MemLp (fun y => gw y i) 2 (volume.restrict U) := fun i => hgw.eval i
  have hvc : ∀ i, MemLp (fun y => (g y + gw y) i) 2 (volume.restrict U) := fun i =>
    (hgc i).add (hgwc i)
  have hPc : ∀ i, MemLp (fun y => ((a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y)) i) 2
      (volume.restrict U) := fun i =>
    (memLp_coefficient_mulVec_apply_of_coord hΛ0 a hvc i).sub (TwoScale.memLp_const_mulVec _ hvc i)
  have hXc : ∀ i, MemLp (fun y =>
      ((a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y) + F y) i) 2 (volume.restrict U) :=
    fun i => (hPc i).add (hF i)
  have hP : MemLp (fun y => (a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y)) 2
      (volume.restrict U) := memLp_pi_iff.2 hPc
  have hX : MemLp (fun y => (a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y) + F y) 2
      (volume.restrict U) := memLp_pi_iff.2 hXc
  have hv : MemLp (fun y => g y + gw y) 2 (volume.restrict U) := hg.add hgw
  -- the energy estimate `‖e‖ ≤ ‖(a - a₀)∇v + F‖ ≤ δ ‖∇v‖ + ‖F‖`
  have h1 : vectorRms volume U gw ≤ vectorRms volume U
      (fun y => (a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y) + F y) := by
    have unf : ∀ G : Vec d → Vec d, vectorRms volume U G =
        Real.sqrt ((volume.real U)⁻¹ * ∫ y in U, euclideanSq (G y)) := fun G => by
      unfold vectorRms; rw [setAverage_eq, smul_eq_mul]
    rw [unf, unf]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb (inv_nonneg.2 measureReal_nonneg))
  have h2 := TwoScale.vectorRms_le_sub_add hU0 hUt hXc hF
  simp only [add_sub_cancel_right] at h2
  have h3 : vectorRms volume U (fun y => (a y).mulVec (g y + gw y) - a₀.mulVec (g y + gw y)) ≤
      δ * vectorRms volume U (fun y => g y + gw y) := by
    refine vectorRms_le_mul_of_forall_le hUm hδ0 (integrable_dot_of_memLp_two hP hP)
      (integrable_dot_of_memLp_two hv hv) fun y hy => ?_
    have h := hclose y hy (g y + gw y)
    have h0 := euclideanNorm_nonneg ((a y - a₀).mulVec (g y + gw y))
    have h6 := pow_le_pow_left₀ h0 h 2
    rw [mul_pow, euclideanNorm_sq_eq_aux, euclideanNorm_sq_eq_aux, Matrix.sub_mulVec] at h6
    exact h6
  -- the triangle inequality `‖∇v‖ ≤ ‖∇u‖ + ‖e‖`
  have h4 := TwoScale.vectorRms_le_sub_add hU0 hUt hvc hgwc
  simp only [add_sub_cancel_right] at h4
  have e5 : vectorRms volume U (fun y => g y - (g y + gw y)) = vectorRms volume U gw := by
    unfold vectorRms
    simp only [euclideanSq_sub_add_self]
  -- the reabsorption of `δ ‖∇v‖`
  obtain ⟨A, hA⟩ : ∃ A, A = vectorRms volume U g := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = vectorRms volume U gw := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = vectorRms volume U (fun y => g y + gw y) := ⟨_, rfl⟩
  obtain ⟨Fn, hFn⟩ : ∃ Fn, Fn = vectorRms volume U F := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; exact Real.sqrt_nonneg _
  have hFn0 : 0 ≤ Fn := by rw [hFn]; exact Real.sqrt_nonneg _
  have hV0 : 0 ≤ V := by rw [hV]; exact Real.sqrt_nonneg _
  rw [← hB] at h1
  rw [← hFn] at h2
  rw [← hV] at h3
  rw [← hV, ← hA, ← hB] at h4
  have hBe : B ≤ δ * V + Fn := by linarith
  have hVb : V ≤ A + B := by linarith
  have hV2 : V ≤ 2 * (A + Fn) := by nlinarith [mul_le_mul_of_nonneg_right hδ hV0]
  refine ⟨?_, ?_⟩
  · show vectorRms volume U (fun y => g y - (g y + gw y)) ≤ _
    rw [e5, ← hB, ← hA, ← hFn]
    nlinarith [mul_le_mul_of_nonneg_left hV2 hδ0, mul_le_mul_of_nonneg_right hδ hFn0]
  · show vectorRms volume U (fun y => g y + gw y) ≤ _
    rw [← hV, ← hA, ← hFn]
    linarith

end QSH
