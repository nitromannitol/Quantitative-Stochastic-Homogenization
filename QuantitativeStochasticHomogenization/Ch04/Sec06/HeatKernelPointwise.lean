import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Kernels

/-!
# Proposition 4.27: pointwise bounds on the derivatives of the heat kernel

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, Steps 2 and 3 (AKM 11777-11787 and 11832-11847). The proof uses
`|∇^m Φ(t, x)| ≤ C t^{-m/2-1} exp(-|x|²/(Ct))` (`d = 2`) without proof. Here (fill), for every `d`:

* `∇Φ(t, ·)(y) = Φ(t, y) ℓ_t(y)` with the linear form `ℓ_t(y) = -(2t)⁻¹ ⟨y, ·⟩`
  (`p427_hasFDerivAt_heat`);
* by induction on `m` and Leibniz' rule, `‖∇^m Φ(t, ·)(y)‖ ≤ C w^m Φ(t, y)` with
  `w = t^{-1/2} + |y| t^{-1}` (`p427_exists_norm_iteratedFDeriv_heat_le`);
* with `(1 + σ)^m ≤ e^{2m²} e^{σ²/8}`,
  `‖∇^m Φ(t, ·)(y)‖ ≤ C t^{-(d+m)/2} exp(-|y|²/(8t))`
  (`p427_exists_norm_iteratedFDeriv_heat_le_exp`).
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

theorem p427_euclideanSq_nonneg (y : Vec d) : 0 ≤ euclideanSq y := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem p427_contDiff_euclideanSq : ContDiff ℝ ∞ (fun y : Vec d => euclideanSq y) := by
  unfold euclideanSq dot
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)

theorem p427_contDiff_heat (t : ℝ) : ContDiff ℝ ∞ (euclideanHeatKernel (d := d) t) := by
  unfold euclideanHeatKernel
  exact contDiff_const.mul ((p427_contDiff_euclideanSq.neg.div_const _).exp)

theorem p427_heat_nonneg {t : ℝ} (ht : 0 ≤ t) (y : Vec d) : 0 ≤ euclideanHeatKernel t y := by
  unfold euclideanHeatKernel
  exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) ht) _) (Real.exp_pos _).le

/-! ## The first derivative -/

/-- The linear form `v ↦ -(2t)⁻¹ Σᵢ yᵢ vᵢ`, as a continuous linear map of `y`. -/
def p427GradForm (d : ℕ) (t : ℝ) : Vec d →L[ℝ] (Vec d →L[ℝ] ℝ) :=
  (-(2 * t)⁻¹) • ∑ i : Fin d,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)

theorem p427GradForm_apply (t : ℝ) (y v : Vec d) :
    p427GradForm d t y v = -(2 * t)⁻¹ * ∑ i, y i * v i := by
  simp [p427GradForm]

theorem p427_abs_apply_le_norm (y : Vec d) (i : Fin d) : |y i| ≤ ‖y‖ := by
  have h := norm_le_pi_norm y i
  rwa [Real.norm_eq_abs] at h

theorem norm_p427GradForm_apply_le {t : ℝ} (ht : 0 < t) (y : Vec d) :
    ‖p427GradForm d t y‖ ≤ (2 * t)⁻¹ * d * ‖y‖ := by
  have ht2 : 0 < (2 * t)⁻¹ := inv_pos.mpr (by linarith)
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg ht2.le (Nat.cast_nonneg d)) (norm_nonneg y)) fun v => ?_
  rw [p427GradForm_apply, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ht2]
  have h : |∑ i, y i * v i| ≤ d * (‖y‖ * ‖v‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin d)), |y i * v i| ≤ ‖y‖ * ‖v‖ := fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (p427_abs_apply_le_norm y i) (p427_abs_apply_le_norm v i) (abs_nonneg _)
        (norm_nonneg _)
    refine (Finset.sum_le_sum hi).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc (2 * t)⁻¹ * |∑ i, y i * v i| ≤ (2 * t)⁻¹ * (d * (‖y‖ * ‖v‖)) :=
        mul_le_mul_of_nonneg_left h ht2.le
    _ = (2 * t)⁻¹ * d * ‖y‖ * ‖v‖ := by ring

theorem norm_p427GradForm_le {t : ℝ} (ht : 0 < t) : ‖p427GradForm d t‖ ≤ (2 * t)⁻¹ * d :=
  ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (inv_nonneg.mpr (by linarith)) (Nat.cast_nonneg d))
    fun y => norm_p427GradForm_apply_le ht y

/-- `∇Φ(t, ·)(y) = Φ(t, y) ℓ_t(y)` (fill). -/
theorem p427_hasFDerivAt_heat (t : ℝ) (y : Vec d) :
    HasFDerivAt (euclideanHeatKernel t) (euclideanHeatKernel t y • p427GradForm d t y) y := by
  set c := (4 * Real.pi * t) ^ (-(d : ℝ) / 2)
  have e : euclideanHeatKernel (d := d) t =
      fun x => c * Real.exp (-(4 * t)⁻¹ * ∑ i, x i * x i) := by
    funext x
    simp only [euclideanHeatKernel, euclideanSq, dot]
    congr 2
    ring
  have hq : HasFDerivAt (fun x : Vec d => ∑ i, x i * x i)
      (∑ i, (y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i +
        y i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)) y :=
    HasFDerivAt.fun_sum (A := fun i (x : Vec d) => x i * x i) fun i _ =>
      (hasFDerivAt_apply i y).mul (hasFDerivAt_apply i y)
  have h := ((hq.const_mul (-(4 * t)⁻¹)).exp).const_mul c
  rw [e]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [_root_.smul_apply, _root_.sum_apply,
    _root_.add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    p427GradForm_apply]
  have hs : ∑ i, (y i * v i + y i * v i) = 2 * ∑ i, y i * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hs]
  ring

theorem p427_fderiv_heat (t : ℝ) :
    fderiv ℝ (euclideanHeatKernel (d := d) t) =
      fun y => euclideanHeatKernel t y • p427GradForm d t y :=
  funext fun y => (p427_hasFDerivAt_heat t y).fderiv

/-- The derivatives of `ℓ_t`: `‖∇^j ℓ_t(y)‖ ≤ (d/2) w^{j+1}` with `w = t^{-1/2} + |y| t^{-1}`
(`ℓ_t` is linear, so `∇ℓ_t = ℓ_t` and `∇^j ℓ_t = 0` for `j ≥ 2`). -/
theorem p427_norm_iteratedFDeriv_gradForm_le {t : ℝ} (ht : 0 < t) (y : Vec d) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (p427GradForm d t) y‖ ≤
      d / 2 * ((Real.sqrt t)⁻¹ + ‖y‖ * (Real.sqrt t)⁻¹ ^ 2) ^ (j + 1) := by
  have hs0 : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hs2 : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, Real.sq_sqrt ht.le]
  have hy := norm_nonneg y
  have hw0 : 0 ≤ (Real.sqrt t)⁻¹ + ‖y‖ * (Real.sqrt t)⁻¹ ^ 2 :=
    add_nonneg hs0.le (mul_nonneg hy (sq_nonneg _))
  have hw : (Real.sqrt t)⁻¹ ≤ (Real.sqrt t)⁻¹ + ‖y‖ * (Real.sqrt t)⁻¹ ^ 2 :=
    le_add_of_nonneg_right (mul_nonneg hy (sq_nonneg _))
  have hd : (0 : ℝ) ≤ d / 2 := by positivity
  match j with
  | 0 =>
    rw [norm_iteratedFDeriv_zero, zero_add, pow_one]
    refine (norm_p427GradForm_apply_le ht y).trans ?_
    have e : (2 * t)⁻¹ * d * ‖y‖ = d / 2 * (‖y‖ * (Real.sqrt t)⁻¹ ^ 2) := by
      rw [hs2]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs0.le) hd
  | 1 =>
    have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := ⇑(p427GradForm d t)) (x := y) (n := 0)
    rw [zero_add] at h
    rw [← h, norm_iteratedFDeriv_zero, ContinuousLinearMap.fderiv]
    refine (norm_p427GradForm_le ht).trans ?_
    have e : (2 * t)⁻¹ * d = d / 2 * (Real.sqrt t)⁻¹ ^ 2 := by
      rw [hs2]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hw 2) hd
  | k + 2 =>
    have hf : fderiv ℝ ⇑(p427GradForm d t) = fun _ => p427GradForm d t :=
      funext fun z => (p427GradForm d t).fderiv
    have h := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := ⇑(p427GradForm d t)) (x := y)
      (n := k + 1)
    rw [show k + 2 = k + 1 + 1 from rfl, ← h, hf,
      iteratedFDeriv_const_of_ne (n := k + 1) (Nat.succ_ne_zero k)]
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg hd (pow_nonneg hw0 _)

/-! ## The derivatives of every order -/

/-- (fill) `‖∇^i Φ(t, ·)(y)‖ ≤ C w^i Φ(t, y)` for `i ≤ n`, `w = t^{-1/2} + |y| t^{-1}`, by
induction on `n`: `∇^{n+1} Φ = ∇^n (Φ ℓ_t)` and Leibniz' rule. -/
theorem p427_exists_norm_iteratedFDeriv_heat_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ i ≤ n, ∀ t : ℝ, 0 < t → ∀ y : Vec d,
      ‖iteratedFDeriv ℝ i (euclideanHeatKernel t) y‖ ≤
        C * ((Real.sqrt t)⁻¹ + ‖y‖ * (Real.sqrt t)⁻¹ ^ 2) ^ i * euclideanHeatKernel t y := by
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun i hi t ht y => ?_⟩
    obtain rfl : i = 0 := by omega
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (p427_heat_nonneg ht.le y)]
    simp
  | succ n ih =>
    obtain ⟨C, hC, hb⟩ := ih
    have hC1 : (1 : ℝ) ≤ 1 + d * 2 ^ n := by
      have : (0 : ℝ) ≤ d * 2 ^ n := by positivity
      linarith
    refine ⟨C * (1 + d * 2 ^ n), mul_nonneg hC (by positivity), fun i hi t ht y => ?_⟩
    have hs0 : 0 < (Real.sqrt t)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr ht)
    have hw0 : 0 ≤ (Real.sqrt t)⁻¹ + ‖y‖ * (Real.sqrt t)⁻¹ ^ 2 :=
      add_nonneg hs0.le (mul_nonneg (norm_nonneg y) (sq_nonneg _))
    have hΦ0 := p427_heat_nonneg ht.le y
    set w := (Real.sqrt t)⁻¹ + ‖y‖ * (Real.sqrt t)⁻¹ ^ 2
    have hC' : C ≤ C * (1 + d * 2 ^ n) := le_mul_of_one_le_right hC hC1
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · refine (hb i (by omega) t ht y).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (pow_nonneg hw0 i)) hΦ0
    · obtain rfl : i = n + 1 := by omega
      rw [← norm_iteratedFDeriv_fderiv, p427_fderiv_heat t]
      refine (norm_iteratedFDeriv_smul_le (p427_contDiff_heat t) (p427GradForm d t).contDiff y
        (n := n) (by exact_mod_cast le_top)).trans ?_
      have hterm : ∀ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (euclideanHeatKernel t) y‖ *
              ‖iteratedFDeriv ℝ (n - i) (p427GradForm d t) y‖ ≤
            (n.choose i : ℝ) * (C * (d / 2) * w ^ (n + 1) * euclideanHeatKernel t y) := by
        intro i hi
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := hb i hi' t ht y
        have h2 := p427_norm_iteratedFDeriv_gradForm_le ht y (n - i)
        have hpow : w ^ i * w ^ (n - i + 1) = w ^ (n + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (euclideanHeatKernel t) y‖ *
              ‖iteratedFDeriv ℝ (n - i) (p427GradForm d t) y‖
            ≤ (n.choose i : ℝ) * (C * w ^ i * euclideanHeatKernel t y) *
                (d / 2 * w ^ (n - i + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (mul_nonneg hC (pow_nonneg hw0 _)) hΦ0))
          _ = _ := by rw [← hpow]; ring
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      push_cast
      have hX : 0 ≤ w ^ (n + 1) * euclideanHeatKernel t y := mul_nonneg (pow_nonneg hw0 _) hΦ0
      have key : C * (d / 2) * 2 ^ n ≤ C * (1 + d * 2 ^ n) := by
        have h2 : (0 : ℝ) ≤ (d : ℝ) * 2 ^ n := by positivity
        nlinarith
      calc (2 : ℝ) ^ n * (C * (d / 2) * w ^ (n + 1) * euclideanHeatKernel t y)
          = C * (d / 2) * 2 ^ n * (w ^ (n + 1) * euclideanHeatKernel t y) := by ring
        _ ≤ C * (1 + d * 2 ^ n) * (w ^ (n + 1) * euclideanHeatKernel t y) :=
          mul_le_mul_of_nonneg_right key hX
        _ = C * (1 + d * 2 ^ n) * w ^ (n + 1) * euclideanHeatKernel t y := by ring

/-! ## The Gaussian bound -/

theorem p427_one_add_pow_le_exp (m : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    (1 + σ) ^ m ≤ Real.exp (2 * (m : ℝ) ^ 2) * Real.exp (σ ^ 2 / 8) := by
  rw [← Real.exp_add]
  calc (1 + σ) ^ m ≤ Real.exp σ ^ m :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp σ]) m
    _ = Real.exp (m * σ) := (Real.exp_nat_mul σ m).symm
    _ ≤ Real.exp (2 * (m : ℝ) ^ 2 + σ ^ 2 / 8) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (σ - 4 * m)])

/-- (fill) **The pointwise bound on the derivatives of the heat kernel**:
`‖∇^m Φ(t, ·)(y)‖ ≤ C t^{-(d+m)/2} exp(-|y|²/(8t))`, the bound
`|∇^m Φ(t, x)| ≤ C t^{-m/2-1} exp(-|x|²/(Ct))` used at AKM 11777-11787 and 11832-11847 (`d = 2`). -/
theorem p427_exists_norm_iteratedFDeriv_heat_le_exp (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 0 < t → ∀ y : Vec d,
      ‖iteratedFDeriv ℝ m (euclideanHeatKernel t) y‖ ≤
        C * t ^ (-((d : ℝ) + m) / 2) * Real.exp (-euclideanSq y / (8 * t)) := by
  obtain ⟨C₀, hC₀, hb⟩ := p427_exists_norm_iteratedFDeriv_heat_le (d := d) m
  refine ⟨C₀ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (2 * (m : ℝ) ^ 2),
    mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le,
    fun t ht y => ?_⟩
  refine (hb m le_rfl t ht y).trans ?_
  set s := (Real.sqrt t)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hs2 : s ^ 2 = t⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt ht.le]
  have hsm : s ^ m = t ^ (-(m : ℝ) / 2) := by
    rw [hs, Real.sqrt_eq_rpow, ← Real.rpow_neg ht.le, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    ring
  set E := euclideanSq y
  have hE0 : 0 ≤ E := p427_euclideanSq_nonneg y
  have hyE : ‖y‖ ^ 2 ≤ E := by
    have h := p427_norm_le_euclideanNorm y
    unfold euclideanNorm at h
    have h2 := pow_le_pow_left₀ (norm_nonneg y) h 2
    rwa [Real.sq_sqrt hE0] at h2
  set σ := ‖y‖ * s with hσ
  have hσ0 : 0 ≤ σ := mul_nonneg (norm_nonneg y) hs0.le
  have hσ2 : σ ^ 2 ≤ E / t := by
    rw [hσ, mul_pow, hs2, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hyE ht.le
  have hw : s + ‖y‖ * s ^ 2 = s * (1 + σ) := by rw [hσ]; ring
  have hexp : (1 + σ) ^ m * Real.exp (-E / (4 * t)) ≤
      Real.exp (2 * (m : ℝ) ^ 2) * Real.exp (-E / (8 * t)) := by
    have h1 := p427_one_add_pow_le_exp m hσ0
    have h2 : Real.exp (σ ^ 2 / 8) * Real.exp (-E / (4 * t)) ≤ Real.exp (-E / (8 * t)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have e1 : E / t / 8 = E / (8 * t) := by ring
      have e2 : -E / (4 * t) = -(2 * (E / (8 * t))) := by ring
      have e3 : -E / (8 * t) = -(E / (8 * t)) := by ring
      have h3 : σ ^ 2 / 8 ≤ E / (8 * t) := by
        rw [← e1]
        linarith
      rw [e2, e3]
      linarith
    calc (1 + σ) ^ m * Real.exp (-E / (4 * t))
        ≤ Real.exp (2 * (m : ℝ) ^ 2) * Real.exp (σ ^ 2 / 8) * Real.exp (-E / (4 * t)) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (2 * (m : ℝ) ^ 2) * (Real.exp (σ ^ 2 / 8) * Real.exp (-E / (4 * t))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hΦ : euclideanHeatKernel t y =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * Real.exp (-E / (4 * t)) := by
    rw [euclideanHeatKernel, Real.mul_rpow (x := 4 * Real.pi) (by positivity) ht.le]
  have htd : t ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2) = t ^ (-((d : ℝ) + m) / 2) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hA : 0 ≤ C₀ * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      (t ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2)) :=
    mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg (by positivity) _))
      (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg ht.le _))
  rw [hw, mul_pow, hΦ, hsm]
  calc _ = C₀ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (t ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2)) *
        ((1 + σ) ^ m * Real.exp (-E / (4 * t))) := by ring
    _ ≤ C₀ * (4 * Real.pi) ^ (-(d : ℝ) / 2) * (t ^ (-(d : ℝ) / 2) * t ^ (-(m : ℝ) / 2)) *
        (Real.exp (2 * (m : ℝ) ^ 2) * Real.exp (-E / (8 * t))) :=
        mul_le_mul_of_nonneg_left hexp hA
    _ = _ := by rw [htd]; ring

end QSH
