import QuantitativeStochasticHomogenization.Ch03.Sec04.Proposition321Printed
import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QuantitativeStochasticHomogenization.Ch03.Sec03.EndpointNegativeSobolev
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Dimension
import QuantitativeStochasticHomogenization.Ch11.Sec04.HatPairing
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition115

/-!
# Proposition 3.21 by the printed proof, second part: (3.104) for the Gaussian

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 3.21 (p. 103): "apply Lemma 3.22 with β = 2d and
ψ(x) = exp(−|x|²/4) ... (3.104) is valid with A(d)".

* `contDiff_p321Gauss`, `p321_norm_fderiv_le`: `ψ_b` is smooth and
  `|∇ψ_b(y)| ≤ (d/2)|y − b| ψ_b(y)` (the operator norm on the sup-normed `Vec d`).
* `p321Gauss_decay`: (3.104) for `ψ_b` at `k = 1`, `β = 2d`, with one constant `A(d)` for every
  exponent `q` and every centre `|b| ≤ 1` (the centres of `Φ_{c,r}` in `heatKernel_eq_p321Gauss`):
  `‖ψ_b‖_{W̲^{1,q}(B₁)} + sup_{t > 1} t^{2d+1} ‖ψ_b‖_{W̲^{1,q}(B_{2t} ∖ B_t)} ≤ A`.
* N1, `negativeSobolevNormK_two_le_hat`, `negativeSobolevNormK_two_le_vectorHat`: the norm of
  Lemma 3.22 at `k = 1`, `p = 2` is at most the `Ĥ⁻¹` norm of (0.31) used in (3.85), for a scalar
  and for each component of a vector field.
* N2, `negativeSobolevNormK_one_le_endpoint`: the norm of Lemma 3.22 at `k = 1`, `p = 1` is at most
  `(1 + d)` times the `W^{-1,1}` norm used in (3.85).

The test norm `sobolevTestNormK` of Lemma 3.22 uses the operator norm of `Dψ` on the sup-normed
`Vec d`. For a scalar test this is the ℓ¹ norm of its partial derivatives, so it bounds both
the Euclidean norm of the gradient and the magnitude of every partial derivative.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Pointwise bounds for `ψ_b` -/

private theorem p321_abs_le_euclideanNorm (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem p321_euclideanNorm_nonneg (v : Vec d) : 0 ≤ euclideanNorm v :=
  Real.sqrt_nonneg _

private theorem p321_euclideanSq_eq (v : Vec d) : euclideanSq v = euclideanNorm v ^ 2 := by
  unfold euclideanNorm
  rw [Real.sq_sqrt]
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- `ψ_b` is smooth. -/
theorem contDiff_p321Gauss (b : Vec d) : ContDiff ℝ (⊤ : ℕ∞) (p321Gauss b) := by
  unfold p321Gauss euclideanSq dot
  fun_prop

/-- The derivative of `ψ_b` at `y` divided by `ψ_b(y)`: `h ↦ −½ (y − b)·h`. -/
private def p321GaussFDeriv (b y : Vec d) : Vec d →L[ℝ] ℝ :=
  ∑ i, (-(y i - b i) / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

private theorem p321_hasFDerivAt (b y : Vec d) :
    HasFDerivAt (p321Gauss b) (p321Gauss b y • p321GaussFDeriv b y) y := by
  have e : p321Gauss b = fun x => Real.exp (∑ i, -(x i - b i) ^ 2 / 4) := by
    funext x
    unfold p321Gauss euclideanSq dot
    congr 1
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
    ring
  have h : ∀ i ∈ (Finset.univ : Finset (Fin d)), HasFDerivAt (fun x : Vec d => -(x i - b i) ^ 2 / 4)
      ((-(y i - b i) / 2) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) y := by
    intro i _
    have := (((hasFDerivAt_apply (𝕜 := ℝ) i y).sub_const (b i)).pow 2).mul_const (-1 / 4 : ℝ)
    convert this using 1
    · funext x
      ring
    ext v
    simp
    ring
  have h2 := (HasFDerivAt.fun_sum h).exp
  rw [e]
  simp only [p321GaussFDeriv]
  exact h2

/-- `|∇ψ_b(y)| ≤ (d/2) |y − b| ψ_b(y)`. -/
theorem p321_norm_fderiv_le (b y : Vec d) :
    ‖fderiv ℝ (p321Gauss b) y‖ ≤ p321Gauss b y * ((d : ℝ) / 2 * euclideanNorm (y - b)) := by
  have hg0 : 0 ≤ p321Gauss b y := (Real.exp_pos _).le
  rw [(p321_hasFDerivAt b y).fderiv, norm_smul, Real.norm_of_nonneg hg0]
  refine mul_le_mul_of_nonneg_left ?_ hg0
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (p321_euclideanNorm_nonneg _)) fun h => ?_
  calc ‖p321GaussFDeriv b y h‖ = ‖∑ i, -(y i - b i) / 2 * h i‖ := by simp [p321GaussFDeriv]
    _ ≤ ∑ i, ‖-(y i - b i) / 2 * h i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, euclideanNorm (y - b) / 2 * ‖h‖ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, Real.norm_eq_abs, abs_div, abs_neg, abs_two]
        exact mul_le_mul (div_le_div_of_nonneg_right (p321_abs_le_euclideanNorm (y - b) i)
          zero_le_two) (norm_le_pi_norm h i) (norm_nonneg _)
          (div_nonneg (p321_euclideanNorm_nonneg _) zero_le_two)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- `(1 + u)^n (1 + u) e^{−u²/4} ≤ e² (n+1)!` for `u ≥ 0`. -/
private theorem p321_poly_gauss_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    (1 + u) ^ n * ((1 + u) * Real.exp (-u ^ 2 / 4)) ≤
      Real.exp 2 * (Nat.factorial (n + 1) : ℝ) := by
  have h1 : Real.exp (-u ^ 2 / 4) ≤ Real.exp 2 * Real.exp (-(1 + u)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (u - 2)])
  have h2 := Real.pow_div_factorial_le_exp (1 + u) (show 0 ≤ 1 + u by linarith) (n + 1)
  have hf : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ hf] at h2
  have h3 : (1 + u) ^ (n + 1) * Real.exp (-(1 + u)) ≤ (Nat.factorial (n + 1) : ℝ) := by
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(1 + u))).le
    have he : Real.exp (1 + u) * Real.exp (-(1 + u)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (1 + u) ^ (n + 1) * Real.exp (-(1 + u))
        ≤ (Nat.factorial (n + 1) : ℝ) * Real.exp (1 + u) * Real.exp (-(1 + u)) := by
          simpa only [mul_comm (Real.exp (1 + u))] using this
      _ = (Nat.factorial (n + 1) : ℝ) := by rw [mul_assoc, he, mul_one]
  have hp : 0 ≤ (1 + u) ^ (n + 1) := by positivity
  calc (1 + u) ^ n * ((1 + u) * Real.exp (-u ^ 2 / 4))
      = (1 + u) ^ (n + 1) * Real.exp (-u ^ 2 / 4) := by ring
    _ ≤ (1 + u) ^ (n + 1) * (Real.exp 2 * Real.exp (-(1 + u))) :=
        mul_le_mul_of_nonneg_left h1 hp
    _ = Real.exp 2 * ((1 + u) ^ (n + 1) * Real.exp (-(1 + u))) := by ring
    _ ≤ Real.exp 2 * (Nat.factorial (n + 1) : ℝ) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos 2).le

/-- `|∇^j ψ_b(y)| ≤ (1 + d)(1 + u) e^{−u²/4}`, `u = |y − b|`, for `j = 0, 1`. -/
private theorem p321_norm_iteratedFDeriv_le (b y : Vec d) {j : ℕ} (hj : j ≤ 1) :
    ‖iteratedFDeriv ℝ j (p321Gauss b) y‖ ≤
      (1 + d) * ((1 + euclideanNorm (y - b)) * Real.exp (-euclideanNorm (y - b) ^ 2 / 4)) := by
  have hu := p321_euclideanNorm_nonneg (y - b)
  have hg : p321Gauss b y = Real.exp (-euclideanNorm (y - b) ^ 2 / 4) := by
    unfold p321Gauss
    rw [p321_euclideanSq_eq]
  have hE := Real.exp_pos (-euclideanNorm (y - b) ^ 2 / 4)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  interval_cases j
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (show 0 ≤ p321Gauss b y from
      (Real.exp_pos _).le), hg]
    nlinarith [mul_nonneg hd0 (mul_nonneg hu hE.le), mul_nonneg hd0 hE.le, mul_nonneg hu hE.le]
  · rw [norm_iteratedFDeriv_one]
    refine (p321_norm_fderiv_le b y).trans ?_
    rw [hg]
    have : (d : ℝ) / 2 * euclideanNorm (y - b) ≤ (1 + d) * (1 + euclideanNorm (y - b)) := by
      nlinarith [mul_nonneg hd0 hu]
    calc Real.exp (-euclideanNorm (y - b) ^ 2 / 4) * ((d : ℝ) / 2 * euclideanNorm (y - b))
        ≤ Real.exp (-euclideanNorm (y - b) ^ 2 / 4) * ((1 + d) * (1 + euclideanNorm (y - b))) :=
          mul_le_mul_of_nonneg_left this hE.le
      _ = _ := by ring

/-! ## The normalized `W^{1,q}` norm from pointwise bounds -/

private theorem p321_eLpMeanNormOn_le {U : Set (Vec d)} (hUm : MeasurableSet U)
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤) (q : ℝ≥0∞) {f : Vec d → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ x ∈ U, |f x| ≤ M) : PDE.eLpMeanNormOn U q f ≤ ENNReal.ofReal M := by
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn U) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.mpr hU0)
      (lt_top_iff_ne_top.mpr hUt)
  have hae : ∀ᵐ x ∂(PDE.normalizedVolumeOn U), ‖f x‖ ≤ M := by
    unfold PDE.normalizedVolumeOn
    refine Measure.ae_smul_measure ?_ _
    exact ae_restrict_of_forall_mem hUm fun x hx => by rw [Real.norm_eq_abs]; exact hM x hx
  unfold PDE.eLpMeanNormOn
  refine (eLpNorm_le_of_ae_bound hf.aestronglyMeasurable hae).trans ?_
  rw [measure_univ, ENNReal.one_rpow, one_mul]

/-- `‖ψ‖_{W̲^{1,q}(U)} ≤ (|U|^{−1/d} + 1) M` if `|ψ|, |∇ψ| ≤ M` on `U`. -/
private theorem p321_sobolevTestNormK_le {U : Set (Vec d)} (hUm : MeasurableSet U)
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤) (q : ℝ≥0∞) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {M : ℝ}
    (hM : ∀ j ≤ 1, ∀ x ∈ U, ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) :
    sobolevTestNormK 1 q U ψ ≤ (volume U ^ ((-1 : ℝ) / d) + 1) * ENNReal.ofReal M := by
  have hc : ∀ j : ℕ, j ≤ 1 → Continuous fun x => ‖iteratedFDeriv ℝ j ψ x‖ := fun j _ =>
    (hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm
  have hb : ∀ j : ℕ, j ≤ 1 →
      PDE.eLpMeanNormOn U q (fun x => ‖iteratedFDeriv ℝ j ψ x‖) ≤ ENNReal.ofReal M :=
    fun j hj => p321_eLpMeanNormOn_le hUm hU0 hUt q (hc j hj) fun x hx => by
      rw [abs_norm]; exact hM j hj x hx
  unfold sobolevTestNormK
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, zero_sub, sub_self, zero_div, ENNReal.rpow_zero,
    one_mul]
  rw [add_mul, one_mul, neg_div]
  gcongr
  · exact hb 0 (by norm_num)
  · exact hb 1 le_rfl

/-! ## (3.104) for `ψ_b` -/

private theorem p321_volume_ball_ne {ρ : ℝ} (hρ : 0 < ρ) :
    volume (ball (0 : Vec d) ρ) ≠ 0 ∧ volume (ball (0 : Vec d) ρ) ≠ ⊤ := by
  have h := ball_volume_pos_finite d ρ hρ
  rw [Measure.real] at h
  exact ⟨fun h0 => by simp [h0] at h, fun ht => by simp [ht] at h⟩

private theorem p321_ball_subset {ρ ρ' : ℝ} (h : ρ ≤ ρ') :
    ball (0 : Vec d) ρ ⊆ ball 0 ρ' := fun x hx => by
  rw [mem_ball_zero_iff'] at hx ⊢
  linarith

/-- `|B_{2t} ∖ B_t| ≥ |B_t| ≥ |B₁|` for `t ≥ 1`. -/
private theorem p321_volume_shell_ge (hd : 1 ≤ d) {t : ℝ} (ht : 1 ≤ t) :
    volume (ball (0 : Vec d) 1) ≤ volume (ball (0 : Vec d) (2 * t) \ ball 0 t) := by
  have ht0 : 0 < t := by linarith
  obtain ⟨_, htop⟩ := p321_volume_ball_ne (d := d) ht0
  have h2 : volume (ball (0 : Vec d) (2 * t)) =
      ENNReal.ofReal (2 ^ d) * volume (ball (0 : Vec d) t) := by
    rw [← smul_ball_zero two_pos, Measure.addHaar_smul, Module.finrank_fin_fun,
      abs_of_pos (pow_pos two_pos d)]
  rw [measure_sdiff (p321_ball_subset (by linarith)) (measurableSet_ball' _ _).nullMeasurableSet
    htop, h2]
  refine (measure_mono (p321_ball_subset ht)).trans (ENNReal.le_sub_of_add_le_left htop ?_)
  rw [← two_mul]
  gcongr
  have : (2 : ℝ) ≤ 2 ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ d := pow_le_pow_right₀ one_le_two hd
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal this

private theorem p321_rpow_le_rpow_of_nonpos {x y : ℝ≥0∞} {z : ℝ} (hz : z ≤ 0) (h : x ≤ y) :
    y ^ z ≤ x ^ z := by
  have e : ∀ w : ℝ≥0∞, w ^ z = w⁻¹ ^ (-z) := fun w => by
    rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_neg]
  rw [e x, e y]
  exact ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 h) (neg_nonneg.2 hz)

/-- **(3.104) for the Gaussian** (p. 103): with `β = 2d` and `k = 1`, there is `A(d)` with
`‖ψ_b‖_{W̲^{1,q}(B₁)} + sup_{t > 1} t^{2d+1} ‖ψ_b‖_{W̲^{1,q}(B_{2t} ∖ B_t)} ≤ A` for every exponent
`q` and every `|b| ≤ 1`. -/
theorem p321Gauss_decay (hd : 1 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : ℝ≥0∞) (b : Vec d), euclideanNorm b ≤ 1 →
      sobolevTestNormK 1 q (ball 0 1) (p321Gauss b) +
          ⨆ t ∈ Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (2 * (d : ℝ) + ((1 : ℕ) : ℝ))) *
            sobolevTestNormK 1 q (ball 0 (2 * t) \ ball 0 t) (p321Gauss b) ≤
        ENNReal.ofReal A := by
  obtain ⟨hV0, hVt⟩ := p321_volume_ball_ne (d := d) one_pos
  set W := volume (ball (0 : Vec d) 1) ^ ((-1 : ℝ) / d) with hW
  have hWt : W ≠ ⊤ := by simp [hW, ENNReal.rpow_eq_top_iff, hV0, hVt]
  set K : ℝ := (1 + d) * (Real.exp 2 * (Nat.factorial (2 * d + 1 + 1) : ℝ)) with hK
  have hK0 : 0 < K := by positivity
  -- the pointwise bound `(1 + |y - b|)^{2d+1} |∇^j ψ_b(y)| ≤ K`
  have hpt : ∀ b y : Vec d, ∀ j ≤ 1, (1 + euclideanNorm (y - b)) ^ (2 * d + 1) *
      ‖iteratedFDeriv ℝ j (p321Gauss b) y‖ ≤ K := by
    intro b y j hj
    have hu := p321_euclideanNorm_nonneg (y - b)
    have h1 := p321_norm_iteratedFDeriv_le b y hj
    have h2 := p321_poly_gauss_le hu (2 * d + 1)
    have hp : 0 ≤ (1 + euclideanNorm (y - b)) ^ (2 * d + 1) := by positivity
    calc (1 + euclideanNorm (y - b)) ^ (2 * d + 1) * ‖iteratedFDeriv ℝ j (p321Gauss b) y‖
        ≤ (1 + euclideanNorm (y - b)) ^ (2 * d + 1) * ((1 + d) * ((1 + euclideanNorm (y - b)) *
            Real.exp (-euclideanNorm (y - b) ^ 2 / 4))) := mul_le_mul_of_nonneg_left h1 hp
      _ = (1 + d) * ((1 + euclideanNorm (y - b)) ^ (2 * d + 1) * ((1 + euclideanNorm (y - b)) *
            Real.exp (-euclideanNorm (y - b) ^ 2 / 4))) := by ring
      _ ≤ K := by
          rw [hK]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast h2
  have hball : ∀ (q : ℝ≥0∞) (b : Vec d),
      sobolevTestNormK 1 q (ball 0 1) (p321Gauss b) ≤ (W + 1) * ENNReal.ofReal K := by
    intro q b
    refine p321_sobolevTestNormK_le (measurableSet_ball' _ _) hV0 hVt q (contDiff_p321Gauss b)
      fun j hj y _ => ?_
    have h1 : 1 ≤ (1 + euclideanNorm (y - b)) ^ (2 * d + 1) :=
      one_le_pow₀ (by linarith [p321_euclideanNorm_nonneg (y - b)])
    have := hpt b y j hj
    nlinarith [norm_nonneg (iteratedFDeriv ℝ j (p321Gauss b) y)]
  have hshell : ∀ (q : ℝ≥0∞) (b : Vec d), euclideanNorm b ≤ 1 → ∀ t : ℝ, 1 < t →
      ENNReal.ofReal (t ^ (2 * (d : ℝ) + ((1 : ℕ) : ℝ))) *
          sobolevTestNormK 1 q (ball 0 (2 * t) \ ball 0 t) (p321Gauss b) ≤
        (W + 1) * ENNReal.ofReal K := by
    intro q b hb t ht
    have ht0 : 0 < t := by linarith
    have hN : t ^ (2 * (d : ℝ) + ((1 : ℕ) : ℝ)) = t ^ (2 * d + 1) := by
      rw [← Real.rpow_natCast]
      push_cast
      ring_nf
    rw [hN]
    have htN : 0 < t ^ (2 * d + 1) := pow_pos ht0 _
    have hS0 : volume (ball (0 : Vec d) (2 * t) \ ball 0 t) ≠ 0 :=
      fun h => hV0 (le_antisymm ((p321_volume_shell_ge hd ht.le).trans h.le) bot_le)
    have hSt : volume (ball (0 : Vec d) (2 * t) \ ball 0 t) ≠ ⊤ :=
      ne_top_of_le_ne_top (p321_volume_ball_ne (d := d) (by linarith : 0 < 2 * t)).2
        (measure_mono sdiff_subset)
    have hS := p321_sobolevTestNormK_le (M := K / t ^ (2 * d + 1))
      ((measurableSet_ball' _ _).diff (measurableSet_ball' _ _)) hS0 hSt q (contDiff_p321Gauss b)
      (fun j hj y hy => by
        rw [le_div_iff₀ htN, mul_comm]
        refine le_trans ?_ (hpt b y j hj)
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0.le ?_ _) (norm_nonneg _)
        have hy1 : t ≤ euclideanNorm y := by
          have := hy.2
          rw [mem_ball_zero_iff', not_lt] at this
          exact this
        have htri := PDE.vecEuclideanNorm_add_le (y - b) b
        rw [sub_add_cancel] at htri
        change euclideanNorm y ≤ euclideanNorm (y - b) + euclideanNorm b at htri
        linarith)
    have hWS : volume (ball (0 : Vec d) (2 * t) \ ball 0 t) ^ ((-1 : ℝ) / d) ≤ W :=
      p321_rpow_le_rpow_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by norm_num)
        (Nat.cast_nonneg d)) (p321_volume_shell_ge hd ht.le)
    calc ENNReal.ofReal (t ^ (2 * d + 1)) *
          sobolevTestNormK 1 q (ball 0 (2 * t) \ ball 0 t) (p321Gauss b)
        ≤ ENNReal.ofReal (t ^ (2 * d + 1)) * ((W + 1) * ENNReal.ofReal (K / t ^ (2 * d + 1))) := by
          gcongr
          exact hS.trans (by gcongr)
      _ = (W + 1) * ENNReal.ofReal (t ^ (2 * d + 1) * (K / t ^ (2 * d + 1))) := by
          rw [ENNReal.ofReal_mul htN.le]
          ring
      _ = (W + 1) * ENNReal.ofReal K := by rw [mul_div_cancel₀ _ htN.ne']
  refine ⟨2 * ((W.toReal + 1) * K), by positivity, fun q b hb => ?_⟩
  have hsup : (⨆ t ∈ Set.Ioi (1 : ℝ), ENNReal.ofReal (t ^ (2 * (d : ℝ) + ((1 : ℕ) : ℝ))) *
      sobolevTestNormK 1 q (ball 0 (2 * t) \ ball 0 t) (p321Gauss b)) ≤
        (W + 1) * ENNReal.ofReal K :=
    iSup₂_le fun t ht => hshell q b hb t ht
  have he : ENNReal.ofReal (2 * ((W.toReal + 1) * K)) =
      (W + 1) * ENNReal.ofReal K + (W + 1) * ENNReal.ofReal K := by
    rw [← two_mul, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hWt]
    simp
  rw [he]
  exact add_le_add (hball q b) hsup

/-! ## N1, N2: the norms of Lemma 3.22 against the norms of (3.85) -/

/-- `|∇φ(x)| ≤ ‖Dφ(x)‖`: the Euclidean norm of the gradient is at most the operator norm of the
derivative on the sup-normed `Vec d`. -/
private theorem p321_euclideanNorm_gradient_le (φ : Vec d → ℝ) (x : Vec d) :
    euclideanNorm (gradient φ x) ≤ ‖fderiv ℝ φ x‖ := by
  set g := gradient φ x
  set L := fderiv ℝ φ x
  have hsq : euclideanSq g = L g := by
    conv_rhs => rw [← sum_smul_unitVector_eq g]
    simp only [map_sum, map_smul, smul_eq_mul, euclideanSq, dot]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  have hn := Real.sqrt_nonneg (euclideanSq g)
  have hle : euclideanSq g ≤ ‖L‖ * euclideanNorm g := by
    rw [hsq]
    refine (le_abs_self _).trans ((L.le_opNorm g).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (pi_norm_le_iff_of_nonneg hn).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact p321_abs_le_euclideanNorm g i
  rw [p321_euclideanSq_eq] at hle
  rcases hn.eq_or_lt with h0 | hpos
  · change Real.sqrt (euclideanSq g) ≤ ‖L‖
    rw [← h0]; exact norm_nonneg _
  · change euclideanNorm g ^ 2 ≤ ‖L‖ * euclideanNorm g at hle
    have hpos' : 0 < euclideanNorm g := hpos
    nlinarith

private theorem p321_conjExponent_two : (2 : ℝ≥0∞).conjExponent = 2 := by
  rw [ENNReal.conjExponent, show (2 : ℝ≥0∞) - 1 = 1 from
    ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top one_add_one_eq_two.symm, inv_one,
    one_add_one_eq_two]

private theorem p321_conjExponent_one : (1 : ℝ≥0∞).conjExponent = ⊤ := by
  simp [ENNReal.conjExponent]

/-- The two terms of `sobolevTestNormK 1 q U φ`. -/
private theorem p321_sobolevTestNormK_one (q : ℝ≥0∞) (U : Set (Vec d)) {φ : Vec d → ℝ}
    (hφ : Continuous φ) :
    sobolevTestNormK 1 q U φ = volume U ^ ((-1 : ℝ) / d) * PDE.eLpMeanNormOn U q φ +
      PDE.eLpMeanNormOn U q (fun x => ‖fderiv ℝ φ x‖) := by
  unfold sobolevTestNormK
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, zero_sub, sub_self, zero_div, ENNReal.rpow_zero,
    one_mul, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one, neg_div]
  congr 2
  unfold PDE.eLpMeanNormOn
  exact eLpNorm_norm φ hφ.aestronglyMeasurable

/-- **N1** for a scalar: `‖f‖_{W̲^{-1,2}(U)} ≤ ‖f‖_{Ĥ⁻¹(U)}` (Lemma 3.22's norm against (0.31)). -/
theorem negativeSobolevNormK_two_le_hat {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) (f : Vec d → ℝ) :
    negativeSobolevNormK 1 2 U f ≤ hatNegativeSobolevNorm U f := by
  refine iSup_le fun φ => ?_
  obtain ⟨φ, hφ, hφ1⟩ := φ
  rw [p321_conjExponent_two] at hφ1
  have hc : Continuous φ := hφ.1.continuous
  have hgc : Continuous (gradient φ) := continuous_pi fun i =>
    (contDiff_coordinateDerivative' hφ.1 i).continuous
  have hgs : HasCompactSupport (gradient φ) := by
    have hfd : HasCompactSupport (fderiv ℝ φ) := hφ.2.1.fderiv (𝕜 := ℝ)
    refine hfd.mono' fun x hx => subset_tsupport _ ?_
    intro h0
    apply hx
    funext i
    simp [gradient, coordinateDerivative, h0]
  have hm : MemLp φ 2 (volume.restrict U) := (hc.memLp_of_hasCompactSupport hφ.2.1).restrict U
  have hgm : MemLp (gradient φ) 2 (volume.restrict U) :=
    (hgc.memLp_of_hasCompactSupport hgs).restrict U
  have hH1 : H1 U φ (gradient φ) := ⟨hm, hgm, hasWeakGradient_of_contDiff hφ.1⟩
  have hfin : sobolevTestNormK 1 2 U φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hφ1
  rw [p321_sobolevTestNormK_one _ _ hφ.1.continuous] at hφ1 hfin
  have hN : h1Norm U φ (gradient φ) ≤ 1 := by
    have h0 : (volume U).toReal ^ ((-1 : ℝ) / d) * scalarRms volume U φ =
        (volume U ^ ((-1 : ℝ) / d) * PDE.eLpMeanNormOn U 2 φ).toReal := by
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, eLpMeanNormOn_two_eq_ofReal_scalarRms hU0 hm,
        ENNReal.toReal_ofReal (scalarRms_nonneg U φ)]
    have h1 : vectorRms volume U (gradient φ) ≤
        (PDE.eLpMeanNormOn U 2 (fun x => ‖fderiv ℝ φ x‖)).toReal := by
      have e := eLpMeanNormOn_two_euclideanNorm_eq_vectorRms hU0 hgm
      have hv : vectorRms volume U (gradient φ) =
          (PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (gradient φ x))).toReal := by
        have hvn : 0 ≤ vectorRms volume U (gradient φ) := Real.sqrt_nonneg _
        rw [e, ENNReal.toReal_ofReal hvn]
      rw [hv]
      refine ENNReal.toReal_mono (ENNReal.add_ne_top.1 hfin).2 ?_
      have hen : Continuous fun x => euclideanNorm (gradient φ x) := by
        unfold euclideanNorm euclideanSq dot
        exact Real.continuous_sqrt.comp (continuous_finsetSum Finset.univ fun i _ =>
          ((continuous_apply i).comp hgc).mul ((continuous_apply i).comp hgc))
      unfold PDE.eLpMeanNormOn
      refine eLpNorm_mono_real hen.aestronglyMeasurable fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (p321_euclideanNorm_nonneg _)]
      exact p321_euclideanNorm_gradient_le φ x
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top hφ1
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.1 hfin).1 (ENNReal.add_ne_top.1 hfin).2,
      ENNReal.toReal_one] at h2
    unfold h1Norm
    linarith
  refine (ofReal_abs_setAverage_mul_le_h1Norm hU0 hUt hH1).trans ?_
  calc hatNegativeSobolevNorm U f * ENNReal.ofReal (h1Norm U φ (gradient φ))
      ≤ hatNegativeSobolevNorm U f * ENNReal.ofReal 1 := by gcongr
    _ = hatNegativeSobolevNorm U f := by rw [ENNReal.ofReal_one, mul_one]

/-- **N1** (pp. 103–104, the `H^{-1}` norm of (3.85) under Lemma 3.22): for each component,
`‖F_i‖_{W̲^{-1,2}(U)} ≤ Σ_j ‖F_j‖_{Ĥ⁻¹(U)}`. -/
theorem negativeSobolevNormK_two_le_vectorHat {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) (F : Vec d → Vec d) (i : Fin d) :
    negativeSobolevNormK 1 2 U (fun x => F x i) ≤ vectorHatNegativeSobolevNorm U F :=
  (negativeSobolevNormK_two_le_hat hU0 hUt _).trans
    (Finset.single_le_sum (f := fun j => hatNegativeSobolevNorm U (fun x => F x j))
      (fun _ _ => bot_le) (Finset.mem_univ i))

/-- **N2** (p. 104, the `W^{-1,1}` norm of (3.85) under Lemma 3.22 at `p = 1`):
`‖f‖_{W̲^{-1,1}(U)} ≤ (1 + d) ‖f‖_{W^{-1,1}(U)}`, the second norm with the test norm
`|U|^{-1/d} ‖ψ‖_{L^∞} + Σ_i ‖∂_i ψ‖_{L^∞}` of (B.1). -/
theorem negativeSobolevNormK_one_le_endpoint {U : Set (Vec d)} (f : Vec d → ℝ) :
    negativeSobolevNormK 1 1 U f ≤ ENNReal.ofReal (1 + d) * negativeSobolevOneEndpointNorm U f := by
  refine iSup_le fun φ => ?_
  obtain ⟨φ, hφ, hφ1⟩ := φ
  rw [p321_conjExponent_one] at hφ1
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hfin : sobolevTestNormK 1 ⊤ U φ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hφ1
  rw [p321_sobolevTestNormK_one _ _ hφ.1.continuous] at hφ1 hfin
  have hS : sobolevOneTestNorm ⊤ U φ ≤ 1 + d := by
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top hφ1
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.1 hfin).1 (ENNReal.add_ne_top.1 hfin).2,
      ENNReal.toReal_one, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at h2
    have hm1 : 0 ≤ (PDE.eLpMeanNormOn U ⊤ (fun x => ‖fderiv ℝ φ x‖)).toReal := ENNReal.toReal_nonneg
    have hi : ∀ i : Fin d, (PDE.eLpMeanNormOn U ⊤ (coordinateDerivative i φ)).toReal ≤ 1 := by
      intro i
      refine le_trans ?_ (show (PDE.eLpMeanNormOn U ⊤ (fun x => ‖fderiv ℝ φ x‖)).toReal ≤ 1 by
        have : 0 ≤ (volume U).toReal ^ ((-1 : ℝ) / d) * (PDE.eLpMeanNormOn U ⊤ φ).toReal :=
          mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ENNReal.toReal_nonneg
        linarith)
      refine ENNReal.toReal_mono (ENNReal.add_ne_top.1 hfin).2 ?_
      unfold PDE.eLpMeanNormOn
      refine eLpNorm_mono_real
        (contDiff_coordinateDerivative' hφ.1 i).continuous.aestronglyMeasurable fun x => ?_
      rw [Real.norm_eq_abs]
      exact (p321_abs_le_euclideanNorm (gradient φ x) i).trans
        (p321_euclideanNorm_gradient_le φ x)
    unfold sobolevOneTestNorm
    have hsum : ∑ i : Fin d, (PDE.eLpMeanNormOn U ⊤ (coordinateDerivative i φ)).toReal ≤ d := by
      calc _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => hi i
        _ = d := by simp
    linarith
  set c : ℝ := (1 + d)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hψ : IsSpatialTest U (fun x => c * φ x) := isSpatialTest_const_mul hφ c
  have hψ1 : sobolevOneTestNorm ⊤ U (fun x => c * φ x) ≤ 1 := by
    rw [sobolevOneTestNorm_const_mul hφ.1 ⊤ U hc0.le, hc, inv_mul_le_iff₀ (by positivity),
      mul_one]
    exact hS
  have hpair := ofReal_abs_setAverage_le_negativeSobolevOneEndpointNorm (f := f) hψ hψ1
  have he : ⨍ x in U, f x * φ x ∂volume = (1 + d) * ⨍ x in U, f x * (c * φ x) ∂volume := by
    have : (fun x => f x * (c * φ x)) = fun x => c * (f x * φ x) := by
      funext x; ring
    rw [this, setAverage_eq, setAverage_eq, integral_const_mul, smul_eq_mul, smul_eq_mul, hc]
    field_simp
  rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + d),
    ENNReal.ofReal_mul (by positivity)]
  gcongr

end QSH
