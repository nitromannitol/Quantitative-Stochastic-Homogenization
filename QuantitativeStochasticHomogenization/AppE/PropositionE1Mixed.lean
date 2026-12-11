import QuantitativeStochasticHomogenization.AppE.PropositionE1Gradient
import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityIdentity

/-!
# Proposition E.1 from Lemma E.8: the mixed second derivative and (E.9)

A library alternative for (E.9), NOT the printed route. The printed proof (AKM.txt 30800-30810)
observes that `wᵢ := ∂_{yᵢ}P(·, ·, y)` solves the equation, applies Lemma E.4 to `wᵢ`, then, by
(E.3), Lemma E.4 once more after integrating in `y`, and (E.7); `propositionE1_of` follows that
route (AppE/PropositionE1PoleBound.lean, ruling c60fix-F1, route audit ra-c60 RQ1). This file
uses instead the representation

  `∇_y ∇ₓP(t, x, y) = ∫ ∇ₓP(t/2, x, ξ) ⊗ ∇_yP(t/2, ξ, y) dξ`

(from the semigroup property, which the print does not use for (E.9)), which is the definition of
`D2` here. Its bound integrates the bounds (E.31) at time `t/2` of the
columns with pole `ξ`:

* Cauchy–Schwarz in `ξ` with the weight `θ(ξ) = e^{α₀(|x - ξ|² - |y - ξ|²)/(2s)}` bounds
  `|D2(s, w, v)|²` by `d² ∫ |∇ₓP(s/2, w, ·)|² θ · ∫ |∇_yP(s/2, ·, v)|² θ⁻¹`
  (`sum_sq_D2_le`);
* integrating `w` over `B_r(x)` and `v` over `B_r(y)`, the `L²` bounds of the columns on balls
  (`lintegral_gradY_ball_le`) leave `∫ e^{-α₀(|x - ξ|² + |y - ξ|²)/(2s)} dξ`, which is
  `e^{-α₀|x - y|²/(4s)} (πs/α₀)^{d/2}`.

Main result (library): `D2_cylinder_le`, the bound of (E.9) for `D2` with the constant `CE9`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace PropositionE1

variable {d : ℕ} {Λ β : ℝ} {C : ℝ → ℝ} {a : CoefficientField d Λ} {u : Vec d → Vec d × ℝ → ℝ}
  {Du : Vec d → Vec d × ℝ → Vec d}

/-- The mixed second derivative `∇_y∇ₓP(t, x, y) = ∫ ∇ₓP(t/2, x, ξ) ⊗ ∇_yP(t/2, ξ, y) dξ`
(library alternative, NOT the printed route; see `gradYX`). -/
def D2 (u : Vec d → Vec d × ℝ → ℝ) (t : ℝ) (x y : Vec d) : Mat d :=
  Matrix.of fun i j => ∫ ξ, gradX u (t / 2) x ξ i * gradY u (t / 2) ξ y j

private theorem euclideanSq_nonneg_m (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem euclideanNorm_sq_m (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg_m x)

private theorem euclideanNorm_nonneg_m (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

private theorem abs_le_euclideanNorm_m (x : Vec d) (i : Fin d) : |x i| ≤ euclideanNorm x := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm x i).trans (norm_le_euclideanNorm x)

/-- `ξ ↦ |∇_yP(s, ξ, w)|²` (the columns with pole `ξ` at the point `w`) is measurable. -/
theorem measurable_gradY_sq_pole (hE : ∀ y, E8Column β C a y (u y) (Du y)) (s : ℝ) (w : Vec d) :
    Measurable (fun ξ => ENNReal.ofReal (euclideanSq (gradY u s ξ w))) := by
  have hm := measurable_gradY_comp hE (f := fun ξ : Vec d => (s, ξ, w)) (by fun_prop)
  have hc : Continuous (euclideanSq : Vec d → ℝ) := by unfold euclideanSq dot; fun_prop
  exact ENNReal.measurable_ofReal.comp (hc.measurable.comp hm)

/-- **Cauchy–Schwarz in the pole**: for a positive measurable weight `θ`,
`Σ |D2(s, w, v)_{ij}|² ≤ d² ∫ |∇ₓP(s/2, w, ·)|² θ · ∫ |∇_yP(s/2, ·, v)|² θ⁻¹`. -/
theorem sum_sq_D2_le (hE : ∀ y, E8Column β C a y (u y) (Du y)) (s : ℝ) (w v : Vec d)
    {θ : Vec d → ℝ} (hθ : ∀ ξ, 0 < θ ξ) (hθm : Measurable θ) :
    ENNReal.ofReal (∑ i : Fin d, ∑ j : Fin d, (D2 u s w v i j) ^ 2) ≤
      (d : ℝ≥0∞) ^ 2 *
        ((∫⁻ ξ, ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ w)) * ENNReal.ofReal (θ ξ)) *
          ∫⁻ ξ, ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ v)) *
            ENNReal.ofReal ((θ ξ)⁻¹)) := by
  set A : Vec d → Vec d := fun ξ => gradY u (s / 2) ξ w with hA
  set B : Vec d → Vec d := fun ξ => gradY u (s / 2) ξ v with hB
  set I₁ := ∫⁻ ξ, ENNReal.ofReal (euclideanSq (A ξ)) * ENNReal.ofReal (θ ξ) with hI₁
  set I₂ := ∫⁻ ξ, ENNReal.ofReal (euclideanSq (B ξ)) * ENNReal.ofReal ((θ ξ)⁻¹) with hI₂
  set J := ∫⁻ ξ, ENNReal.ofReal (euclideanNorm (A ξ) * euclideanNorm (B ξ)) with hJ
  have hDij : ∀ i j, ‖D2 u s w v i j‖ₑ ≤ J := fun i j => by
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ξ => ?_)
    rw [Real.enorm_eq_ofReal_abs, abs_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul (abs_le_euclideanNorm_m (A ξ) i)
      (abs_le_euclideanNorm_m (B ξ) j) (abs_nonneg _) (Real.sqrt_nonneg _))
  have hmA : Measurable (fun ξ => ENNReal.ofReal (euclideanSq (A ξ)) * ENNReal.ofReal (θ ξ)) :=
    (measurable_gradY_sq_pole hE (s / 2) w).mul (ENNReal.measurable_ofReal.comp hθm)
  have hmB : Measurable (fun ξ => ENNReal.ofReal (euclideanSq (B ξ)) *
      ENNReal.ofReal ((θ ξ)⁻¹)) :=
    (measurable_gradY_sq_pole hE (s / 2) v).mul
      (ENNReal.measurable_ofReal.comp (hθm.inv))
  have hJle : J ≤ I₁ ^ (1 / (2 : ℝ)) * I₂ ^ (1 / (2 : ℝ)) := by
    have e : ∀ ξ, ENNReal.ofReal (euclideanNorm (A ξ) * euclideanNorm (B ξ)) =
        (ENNReal.ofReal (euclideanSq (A ξ)) * ENNReal.ofReal (θ ξ)) ^ (1 / (2 : ℝ)) *
          (ENNReal.ofReal (euclideanSq (B ξ)) * ENNReal.ofReal ((θ ξ)⁻¹)) ^ (1 / (2 : ℝ)) := by
      intro ξ
      have h0 := hθ ξ
      have hA0 : 0 ≤ euclideanSq (A ξ) * θ ξ := mul_nonneg (euclideanSq_nonneg_m _) h0.le
      have hB0 : 0 ≤ euclideanSq (B ξ) * (θ ξ)⁻¹ :=
        mul_nonneg (euclideanSq_nonneg_m _) (inv_nonneg.2 h0.le)
      rw [← ENNReal.ofReal_mul (euclideanSq_nonneg_m _), ← ENNReal.ofReal_mul
          (euclideanSq_nonneg_m _),
        ENNReal.ofReal_rpow_of_nonneg hA0 (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg hB0 (by norm_num),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hA0 _), ← Real.sqrt_eq_rpow,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hA0]
      congr 1
      rw [← euclideanNorm_sq_m (A ξ), ← euclideanNorm_sq_m (B ξ),
        show euclideanNorm (A ξ) ^ 2 * θ ξ * (euclideanNorm (B ξ) ^ 2 * (θ ξ)⁻¹) =
          (euclideanNorm (A ξ) * euclideanNorm (B ξ)) ^ 2 by
            rw [mul_mul_mul_comm, mul_inv_cancel₀ h0.ne', mul_one, mul_pow],
        Real.sqrt_sq (mul_nonneg (euclideanNorm_nonneg_m _) (euclideanNorm_nonneg_m _))]
    rw [hJ, lintegral_congr e]
    exact ENNReal.lintegral_mul_norm_pow_le hmA.aemeasurable hmB.aemeasurable (by norm_num)
      (by norm_num) (by norm_num)
  have hJ2 : J ^ 2 ≤ I₁ * I₂ := by
    calc J ^ 2 ≤ (I₁ ^ (1 / (2 : ℝ)) * I₂ ^ (1 / (2 : ℝ))) ^ 2 := by gcongr
      _ = I₁ * I₂ := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have hsq : ∀ i j, ENNReal.ofReal ((D2 u s w v i j) ^ 2) ≤ I₁ * I₂ := fun i j => by
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
    exact (pow_le_pow_left₀ zero_le (hDij i j) 2).trans hJ2
  calc ENNReal.ofReal (∑ i : Fin d, ∑ j : Fin d, (D2 u s w v i j) ^ 2)
      = ∑ i : Fin d, ENNReal.ofReal (∑ j : Fin d, (D2 u s w v i j) ^ 2) :=
        ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    _ = ∑ i : Fin d, ∑ j : Fin d, ENNReal.ofReal ((D2 u s w v i j) ^ 2) :=
        Finset.sum_congr rfl fun i _ => ENNReal.ofReal_sum_of_nonneg fun j _ => sq_nonneg _
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, I₁ * I₂ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsq i j
    _ = (d : ℝ≥0∞) ^ 2 * (I₁ * I₂) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The weighted pole integral over a ball**: for `r ≤ √(s/2)` and a measurable weight
`θ ≥ 0`, `∫_{B_r(q)} ∫ |∇_yP(s/2, ξ, w)|² θ(ξ) dξ dw ≤
L ∫ θ(ξ) e^{-α₀|q - ξ|²/s} dξ`, `L` the constant of `lintegral_gradY_ball_le` at time `s/2`. -/
theorem lintegral_ball_pole_le (hE : ∀ y, E8Column β C a y (u y) (Du y)) {s : ℝ} (hs : 0 < s)
    {α₀ α : ℝ} (hα₀ : 0 < α₀) (h01 : α₀ < α) (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) (q : Vec d) {r : ℝ}
    (hr : 0 < r) (hrs : r ≤ Real.sqrt (s / 2)) {θ : Vec d → ℝ} (hθm : Measurable θ) :
    ∫⁻ w in ball q r, ∫⁻ ξ, ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ w)) *
        ENNReal.ofReal (θ ξ) ≤
      ENNReal.ofReal ((3 / 2) ^ d) * volume (ball (0 : Vec d) r) *
        ENNReal.ofReal ((2 * r⁻¹ * (C α * (s / 2) ^ (-(d : ℝ) / 2)) *
          Real.exp (9 * (α * α₀ / (α - α₀)) / 16)) ^ 2) *
        ∫⁻ ξ, ENNReal.ofReal (θ ξ * Real.exp (-α₀ * euclideanSq (q - ξ) / s)) := by
  set L := ENNReal.ofReal ((3 / 2) ^ d) * volume (ball (0 : Vec d) r) *
    ENNReal.ofReal ((2 * r⁻¹ * (C α * (s / 2) ^ (-(d : ℝ) / 2)) *
      Real.exp (9 * (α * α₀ / (α - α₀)) / 16)) ^ 2) with hL
  have hs2 : 0 < s / 2 := by positivity
  have hF : Measurable (fun p : Vec d × Vec d =>
      ENNReal.ofReal (euclideanSq (gradY u (s / 2) p.2 p.1)) * ENNReal.ofReal (θ p.2)) := by
    have hm := measurable_gradY_comp hE (f := fun p : Vec d × Vec d => (s / 2, p.2, p.1))
      (by fun_prop)
    have hc : Continuous (euclideanSq : Vec d → ℝ) := by unfold euclideanSq dot; fun_prop
    exact (ENNReal.measurable_ofReal.comp (hc.measurable.comp hm)).mul
      (ENNReal.measurable_ofReal.comp (hθm.comp measurable_snd))
  rw [lintegral_lintegral_swap hF.aemeasurable]
  calc ∫⁻ ξ, ∫⁻ w in ball q r, ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ w)) *
        ENNReal.ofReal (θ ξ)
      = ∫⁻ ξ, ENNReal.ofReal (θ ξ) *
          ∫⁻ w in ball q r, ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ w)) := by
        refine lintegral_congr fun ξ => ?_
        rw [← lintegral_const_mul _ (measurable_gradY_sq hE (s / 2) ξ)]
        exact lintegral_congr fun w => mul_comm _ _
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (θ ξ) * (L *
          ENNReal.ofReal (Real.exp (-α₀ * euclideanSq (q - ξ) / s))) := by
        refine lintegral_mono fun ξ => mul_le_mul_right ?_ _
        refine (lintegral_gradY_ball_le hE hs2 hα₀ h01 hα ξ q hr hrs).trans (le_of_eq ?_)
        have e : (2 * r⁻¹ * (C α * (s / 2) ^ (-(d : ℝ) / 2)) *
            Real.exp (9 * (α * α₀ / (α - α₀)) / 16) *
            Real.exp (-α₀ * euclideanSq (q - ξ) / (4 * (s / 2)))) ^ 2 =
            (2 * r⁻¹ * (C α * (s / 2) ^ (-(d : ℝ) / 2)) *
              Real.exp (9 * (α * α₀ / (α - α₀)) / 16)) ^ 2 *
            Real.exp (-α₀ * euclideanSq (q - ξ) / s) := by
          rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
          congr 2
          ring
        rw [e, ENNReal.ofReal_mul (sq_nonneg _), hL]
        ring
    _ = L * ∫⁻ ξ, ENNReal.ofReal (θ ξ * Real.exp (-α₀ * euclideanSq (q - ξ) / s)) := by
        rw [← lintegral_const_mul' _ _ ?_]
        · refine lintegral_congr fun ξ => ?_
          by_cases hθ : 0 ≤ θ ξ
          · rw [ENNReal.ofReal_mul hθ]; ring
          · rw [ENNReal.ofReal_of_nonpos (not_le.1 hθ).le, ENNReal.ofReal_of_nonpos
              (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hθ).le (Real.exp_pos _).le)]
            simp
        · rw [hL]
          exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (volume_ball_ne_top' 0 r)) ENNReal.ofReal_ne_top

/-- `|x - ξ|² + |y - ξ|² = 2|ξ - m|² + |x - y|²/2`, `m = (x + y)/2`. -/
theorem euclideanSq_add_euclideanSq (x y ξ : Vec d) :
    euclideanSq (x - ξ) + euclideanSq (y - ξ) =
      4 * euclideanSq (ξ - (1 / 2 : ℝ) • (x + y)) / 2 + euclideanSq (x - y) / 2 := by
  simp only [euclideanSq, dot, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The two Gaussian integrals**: with `θ(ξ) = e^{α₀(|x - ξ|² - |y - ξ|²)/(2s)}`, both
`∫ θ e^{-α₀|x - ξ|²/s}` and `∫ θ⁻¹ e^{-α₀|y - ξ|²/s}` equal
`e^{-α₀|x - y|²/(4s)} (πs/α₀)^{d/2}`. -/
theorem lintegral_weight_gauss {α₀ s : ℝ} (hα₀ : 0 < α₀) (hs : 0 < s) (x y : Vec d) :
    (∫⁻ ξ, ENNReal.ofReal (Real.exp (α₀ * (euclideanSq (x - ξ) - euclideanSq (y - ξ)) / (2 * s)) *
        Real.exp (-α₀ * euclideanSq (x - ξ) / s)) =
      ENNReal.ofReal (Real.exp (-α₀ * euclideanSq (x - y) / (4 * s)) *
        (Real.pi * s / α₀) ^ ((d : ℝ) / 2))) ∧
    (∫⁻ ξ, ENNReal.ofReal
        ((Real.exp (α₀ * (euclideanSq (x - ξ) - euclideanSq (y - ξ)) / (2 * s)))⁻¹ *
          Real.exp (-α₀ * euclideanSq (y - ξ) / s)) =
      ENNReal.ofReal (Real.exp (-α₀ * euclideanSq (x - y) / (4 * s)) *
        (Real.pi * s / α₀) ^ ((d : ℝ) / 2))) := by
  set m : Vec d := (1 / 2 : ℝ) • (x + y)
  have key : ∀ ξ, -α₀ * (euclideanSq (x - ξ) + euclideanSq (y - ξ)) / (2 * s) =
      -α₀ * euclideanSq (x - y) / (4 * s) + -(4 * α₀) * euclideanSq (ξ - m) / (4 * s) := by
    intro ξ
    rw [euclideanSq_add_euclideanSq]
    ring
  have hG : ∫⁻ ξ, ENNReal.ofReal (Real.exp (-α₀ * (euclideanSq (x - ξ) + euclideanSq (y - ξ)) /
      (2 * s))) = ENNReal.ofReal (Real.exp (-α₀ * euclideanSq (x - y) / (4 * s)) *
        (Real.pi * s / α₀) ^ ((d : ℝ) / 2)) := by
    simp_rw [key, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hcont : Continuous (fun ξ : Vec d => -(4 * α₀) * euclideanSq (ξ - m) / (4 * s)) := by
      unfold euclideanSq dot; fun_prop
    have hmeas : Measurable (fun ξ : Vec d =>
        ENNReal.ofReal (Real.exp (-(4 * α₀) * euclideanSq (ξ - m) / (4 * s)))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp hcont).measurable
    rw [lintegral_const_mul _ hmeas,
      SemigroupRegularity.lintegral_exp_neg_euclideanSq_sub (by positivity) hs m,
      show 4 * Real.pi * s / (4 * α₀) = Real.pi * s / α₀ by ring]
  constructor
  · rw [← hG]
    refine lintegral_congr fun ξ => ?_
    rw [← Real.exp_add]
    congr 2
    ring
  · rw [← hG]
    refine lintegral_congr fun ξ => ?_
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 2
    ring

/-- `w ↦ ∫ |∇_yP(s/2, ξ, w)|² θ(ξ) dξ` is measurable. -/
theorem measurable_lintegral_pole (hE : ∀ y, E8Column β C a y (u y) (Du y)) (s : ℝ)
    {θ : Vec d → ℝ} (hθm : Measurable θ) :
    Measurable (fun w => ∫⁻ ξ, ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ w)) *
      ENNReal.ofReal (θ ξ)) := by
  have hm := measurable_gradY_comp hE (f := fun p : Vec d × Vec d => (s / 2, p.2, p.1))
    (by fun_prop)
  have hc : Continuous (euclideanSq : Vec d → ℝ) := by unfold euclideanSq dot; fun_prop
  exact ((ENNReal.measurable_ofReal.comp (hc.measurable.comp hm)).mul
    (ENNReal.measurable_ofReal.comp (hθm.comp measurable_snd))).lintegral_prod_right'

/-- The entries of `D2` are jointly measurable. -/
theorem measurable_D2 (hE : ∀ y, E8Column β C a y (u y) (Du y)) (i j : Fin d) :
    Measurable (fun p : (Vec d × Vec d) × ℝ => D2 u p.2 p.1.1 p.1.2 i j) := by
  have hf : Measurable (fun q : ((Vec d × Vec d) × ℝ) × Vec d =>
      gradY u (q.1.2 / 2) q.2 q.1.1.1 i * gradY u (q.1.2 / 2) q.2 q.1.1.2 j) :=
    ((measurable_pi_apply i).comp (measurable_gradY_comp hE
      (f := fun q : ((Vec d × Vec d) × ℝ) × Vec d => (q.1.2 / 2, q.2, q.1.1.1))
      (by fun_prop))).mul
    ((measurable_pi_apply j).comp (measurable_gradY_comp hE
      (f := fun q : ((Vec d × Vec d) × ℝ) × Vec d => (q.1.2 / 2, q.2, q.1.1.2))
      (by fun_prop)))
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

/-- The constant of (E.9): `d (3/2)^d (2 C(α) (3/8)^{-d/2} e^{9κ/16})² (π/α₀)^{d/2}`,
`κ = α α₀/(α - α₀)`. -/
def CE9 (d : ℕ) (α₀ α Cα : ℝ) : ℝ :=
  d * (3 / 2) ^ d * (2 * (Cα * (3 / 8 : ℝ) ^ (-(d : ℝ) / 2)) *
    Real.exp (9 * (α * α₀ / (α - α₀)) / 16)) ^ 2 * (Real.pi / α₀) ^ ((d : ℝ) / 2)

/-- **(E.9) for `D2`** (library alternative, NOT the printed route of AKM.txt 30800-30810; the
printed route is `gradYX_cylinder_le`): `r² ‖∇_y∇ₓP‖_{L̲²((B_r(x) × B_r(y)) × (t - r², t))} ≤
CE9 t^{-d/2} e^{-α₀|x - y|²/(4t)}` for `r ≤ √t/2`, `α₀ < α < Λ⁻¹`. -/
theorem D2_cylinder_le (hE : ∀ y, E8Column β C a y (u y) (Du y)) {α₀ α : ℝ} (hα₀ : 0 < α₀)
    (h01 : α₀ < α) (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) {t : ℝ} (ht : 0 < t) (x y : Vec d) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2)) :
    ENNReal.ofReal (r ^ 2) *
        eLpNorm (fun p : (Vec d × Vec d) × ℝ =>
            Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (D2 u p.2 p.1.1 p.1.2 i j) ^ 2)) 2
          ((volume ((ball x r ×ˢ ball y r) ×ˢ Ioo (t - r ^ 2) t))⁻¹ •
            volume.restrict ((ball x r ×ˢ ball y r) ×ˢ Ioo (t - r ^ 2) t)) ≤
      ENNReal.ofReal (CE9 d α₀ α (C α) * t ^ (-(d : ℝ) / 2) *
        Real.exp (-α₀ * euclideanSq (x - y) / (4 * t))) := by
  have hr0 : 0 < r := hr.1
  have hr2 : r ^ 2 ≤ t / 4 := by
    have h := pow_le_pow_left₀ hr0.le hr.2 2
    rwa [div_pow, Real.sq_sqrt ht.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  have hC := (hE x).C_nonneg hα
  have hX0 : 0 ≤ euclideanSq (x - y) := euclideanSq_nonneg_m _
  have hV0 : volume (ball (0 : Vec d) r) ≠ 0 := volume_ball_ne_zero' 0 hr0
  have hVt : volume (ball (0 : Vec d) r) ≠ ⊤ := volume_ball_ne_top' 0 r
  -- the uniform real bound
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = 2 * r⁻¹ * (C α * (3 * t / 8) ^ (-(d : ℝ) / 2)) *
      Real.exp (9 * (α * α₀ / (α - α₀)) / 16) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (3 / 2) ^ d * ℓ ^ 2 *
      (Real.exp (-α₀ * euclideanSq (x - y) / (4 * t)) * (Real.pi * t / α₀) ^ ((d : ℝ) / 2)) :=
    ⟨_, rfl⟩
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  obtain ⟨S, hS⟩ : ∃ S : (Vec d × Vec d) × ℝ → ℝ, S = fun p =>
      ∑ i : Fin d, ∑ j : Fin d, (D2 u p.2 p.1.1 p.1.2 i j) ^ 2 := ⟨_, rfl⟩
  have hS0 : ∀ p, 0 ≤ S p := fun p => by
    rw [hS]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  -- each time slice
  have hslice : ∀ s ∈ Ioo (t - r ^ 2) t,
      ∫⁻ w in ball x r, ∫⁻ v in ball y r, ENNReal.ofReal (S ((w, v), s)) ≤
        volume (ball (0 : Vec d) r) ^ 2 * ENNReal.ofReal ((d : ℝ) ^ 2 * h ^ 2) := by
    rintro s ⟨hs1, hs2⟩
    have hs34 : 3 * t / 4 < s := by linarith
    have hs : 0 < s := by linarith
    have hrs : r ≤ Real.sqrt (s / 2) := (Real.le_sqrt' hr0).2 (by linarith)
    obtain ⟨hG1, hG2⟩ := lintegral_weight_gauss (d := d) hα₀ hs x y
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.exp (-α₀ * euclideanSq (x - y) / (4 * s)) *
        (Real.pi * s / α₀) ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
    rw [← hg] at hG1 hG2
    have hg0 : 0 ≤ g := by rw [hg]; positivity
    have hθm : Measurable (fun ξ : Vec d =>
        Real.exp (α₀ * (euclideanSq (x - ξ) - euclideanSq (y - ξ)) / (2 * s))) :=
      (Real.continuous_exp.comp (by unfold euclideanSq dot; fun_prop)).measurable
    have hθim : Measurable (fun ξ : Vec d =>
        (Real.exp (α₀ * (euclideanSq (x - ξ) - euclideanSq (y - ξ)) / (2 * s)))⁻¹) := hθm.inv
    have hB1 := lintegral_ball_pole_le hE hs hα₀ h01 hα x hr0 hrs hθm
    have hB2 := lintegral_ball_pole_le hE hs hα₀ h01 hα y hr0 hrs hθim
    rw [hG1] at hB1
    rw [hG2] at hB2
    have hm₂ := measurable_lintegral_pole hE s hθim
    have hpt := fun w v => sum_sq_D2_le hE s w v
      (θ := fun ξ => Real.exp (α₀ * (euclideanSq (x - ξ) - euclideanSq (y - ξ)) / (2 * s)))
      (fun ξ => Real.exp_pos _) hθm
    have hK := (lt_of_le_of_lt hB2 (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVt.lt_top) ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top)).ne
    -- the real comparison at time `s`
    have hcmp : (3 / 2) ^ d * (2 * r⁻¹ * (C α * (s / 2) ^ (-(d : ℝ) / 2)) *
        Real.exp (9 * (α * α₀ / (α - α₀)) / 16)) ^ 2 * g ≤ h := by
      have hp1 : (s / 2) ^ (-(d : ℝ) / 2) ≤ (3 * t / 8) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
          (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
      have hp2 : (Real.pi * s / α₀) ^ ((d : ℝ) / 2) ≤ (Real.pi * t / α₀) ^ ((d : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs2.le Real.pi_pos.le)
            hα₀.le) (by positivity)
      have hp3 : Real.exp (-α₀ * euclideanSq (x - y) / (4 * s)) ≤
          Real.exp (-α₀ * euclideanSq (x - y) / (4 * t)) := by
        apply Real.exp_le_exp.2
        rw [neg_mul, neg_div, neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith))
      rw [hh, hℓ, hg]
      gcongr
    have e : ENNReal.ofReal ((d : ℝ) ^ 2 * h ^ 2) =
        (d : ℝ≥0∞) ^ 2 * ENNReal.ofReal h ^ 2 := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_pow hh0, ENNReal.ofReal_natCast]
    calc ∫⁻ w in ball x r, ∫⁻ v in ball y r, ENNReal.ofReal (S ((w, v), s))
        ≤ ∫⁻ w in ball x r, ∫⁻ v in ball y r, ((d : ℝ≥0∞) ^ 2 *
            ∫⁻ ξ, ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ w)) *
              ENNReal.ofReal (Real.exp (α₀ * (euclideanSq (x - ξ) - euclideanSq (y - ξ)) /
                (2 * s)))) *
            ∫⁻ ξ, ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ v)) *
              ENNReal.ofReal ((Real.exp (α₀ * (euclideanSq (x - ξ) - euclideanSq (y - ξ)) /
                (2 * s)))⁻¹) :=
          lintegral_mono fun w => lintegral_mono fun v => by
            rw [hS, mul_assoc]; exact hpt w v
      _ = ((d : ℝ≥0∞) ^ 2 * ∫⁻ w in ball x r,
            ∫⁻ ξ, ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ w)) *
              ENNReal.ofReal (Real.exp (α₀ * (euclideanSq (x - ξ) - euclideanSq (y - ξ)) /
                (2 * s)))) *
            ∫⁻ v in ball y r, ∫⁻ ξ, ENNReal.ofReal (euclideanSq (gradY u (s / 2) ξ v)) *
              ENNReal.ofReal ((Real.exp (α₀ * (euclideanSq (x - ξ) - euclideanSq (y - ξ)) /
                (2 * s)))⁻¹) := by
          simp_rw [lintegral_const_mul _ hm₂]
          rw [lintegral_mul_const' _ _ hK, lintegral_const_mul' _ _ (by simp)]
      _ ≤ ((d : ℝ≥0∞) ^ 2 * (ENNReal.ofReal ((3 / 2) ^ d) * volume (ball (0 : Vec d) r) *
            ENNReal.ofReal ((2 * r⁻¹ * (C α * (s / 2) ^ (-(d : ℝ) / 2)) *
              Real.exp (9 * (α * α₀ / (α - α₀)) / 16)) ^ 2) * ENNReal.ofReal g)) *
          (ENNReal.ofReal ((3 / 2) ^ d) * volume (ball (0 : Vec d) r) *
            ENNReal.ofReal ((2 * r⁻¹ * (C α * (s / 2) ^ (-(d : ℝ) / 2)) *
              Real.exp (9 * (α * α₀ / (α - α₀)) / 16)) ^ 2) * ENNReal.ofReal g) :=
          mul_le_mul' (mul_le_mul_right hB1 _) hB2
      _ = volume (ball (0 : Vec d) r) ^ 2 * ((d : ℝ≥0∞) ^ 2 *
            ENNReal.ofReal ((3 / 2) ^ d * (2 * r⁻¹ * (C α * (s / 2) ^ (-(d : ℝ) / 2)) *
              Real.exp (9 * (α * α₀ / (α - α₀)) / 16)) ^ 2 * g) ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
          ring
      _ ≤ volume (ball (0 : Vec d) r) ^ 2 * ENNReal.ofReal ((d : ℝ) ^ 2 * h ^ 2) := by
          rw [e]
          exact mul_le_mul_right (mul_le_mul_right
            (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hcmp) 2) _) _
  -- the cylinder
  have hcyl : ∫⁻ p in (ball x r ×ˢ ball y r) ×ˢ Ioo (t - r ^ 2) t, ENNReal.ofReal (S p) ≤
      ENNReal.ofReal (r ^ 2) *
        (volume (ball (0 : Vec d) r) ^ 2 * ENNReal.ofReal ((d : ℝ) ^ 2 * h ^ 2)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← lintegral_prod_swap]
    refine (lintegral_prod_le _).trans ?_
    calc ∫⁻ s in Ioo (t - r ^ 2) t, ∫⁻ q in ball x r ×ˢ ball y r,
          ENNReal.ofReal (S (Prod.swap (s, q)))
        ≤ ∫⁻ s in Ioo (t - r ^ 2) t,
            volume (ball (0 : Vec d) r) ^ 2 * ENNReal.ofReal ((d : ℝ) ^ 2 * h ^ 2) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact (lintegral_prod_le _).trans (hslice s hs)
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioo, show t - (t - r ^ 2) = r ^ 2 by ring,
            mul_comm]
  set Q := (ball x r ×ˢ ball y r) ×ˢ Ioo (t - r ^ 2) t with hQ
  have hvolQ : volume Q = volume (ball (0 : Vec d) r) ^ 2 * ENNReal.ofReal (r ^ 2) := by
    rw [hQ, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo, show t - (t - r ^ 2) = r ^ 2 by ring,
      volume_ball_eq x r, volume_ball_eq y r]
    ring
  have hQ0 : volume Q ≠ 0 := by
    rw [hvolQ]
    exact mul_ne_zero (pow_ne_zero _ hV0) (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hQt : volume Q ≠ ⊤ := by
    rw [hvolQ]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top hVt) ENNReal.ofReal_ne_top
  have hmean : (volume Q)⁻¹ * ∫⁻ p in Q, ENNReal.ofReal (S p) ≤
      ENNReal.ofReal ((d * h) ^ 2) := by
    calc _ ≤ (volume Q)⁻¹ * (volume Q * ENNReal.ofReal ((d : ℝ) ^ 2 * h ^ 2)) := by
          gcongr
          refine hcyl.trans (le_of_eq ?_)
          rw [hvolQ]; ring
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hQ0 hQt, one_mul, mul_pow]
  have hnorm : eLpNorm (fun p : (Vec d × Vec d) × ℝ =>
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (D2 u p.2 p.1.1 p.1.2 i j) ^ 2)) 2
      ((volume Q)⁻¹ • volume.restrict Q) ≤ ENNReal.ofReal (d * h) := by
    have hmeas : Measurable (fun p : (Vec d × Vec d) × ℝ =>
        Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (D2 u p.2 p.1.1 p.1.2 i j) ^ 2)) :=
      (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
        (measurable_D2 hE i j).pow_const 2).sqrt
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      hmeas.aestronglyMeasurable, lintegral_smul_measure]
    have hpw : ∀ p : (Vec d × Vec d) × ℝ,
        ‖Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (D2 u p.2 p.1.1 p.1.2 i j) ^ 2)‖ₑ ^
          (2 : ℝ) = ENNReal.ofReal (S p) := fun p => by
      have := hS0 p
      simp only [hS] at this ⊢
      rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
        Real.sq_sqrt this]
    simp only [smul_eq_mul, ENNReal.toReal_ofNat, hpw]
    calc ((volume Q)⁻¹ * ∫⁻ p in Q, ENNReal.ofReal (S p)) ^ (1 / (2 : ℝ))
        ≤ ENNReal.ofReal ((d * h) ^ 2) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hmean (by norm_num)
      _ = ENNReal.ofReal (d * h) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (by positivity)]
  calc _ ≤ ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (d * h) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hT : t ^ (-(d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        have hT' : t ^ ((d : ℝ) / 2) = (t ^ (-(d : ℝ) / 2))⁻¹ := by
          rw [neg_div, Real.rpow_neg ht.le, inv_inv]
        rw [hh, hℓ, CE9, show 3 * t / 8 = 3 / 8 * t by ring,
          Real.mul_rpow (by norm_num) ht.le, show Real.pi * t / α₀ = Real.pi / α₀ * t by ring,
          Real.mul_rpow (by positivity) ht.le, hT']
        have hr' : r ≠ 0 := hr0.ne'
        field_simp

end PropositionE1

end QSH
