import QuantitativeStochasticHomogenization.AppD.MaximalFunction
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses

/-!
# Appendix D: the maximal function bound (D.9)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, proof of Proposition D.2 for `α ∈ ℕ`, Step 1: for every `k ∈ ℕ` there is `C(k, d)`
such that `sup_{t > 0} (g_k(t, ·) ∗ |f|)(x) ≤ C M f(x)` (D.9), where
`g_k(t, x) = (1 + |x|²/t)^k Φ(t, x)` (D.10) and `M f` is the centered maximal function of Lemma D.4
(`heatSquareFunction_maximal_bound`).

As in the book, the kernel is cut along the dyadic balls `B_{2^j √t}(x)`: on the annulus
`B_{2^j √t} \ B_{2^{j-1} √t}` it is at most `(4πt)^{-d/2} (1 + 4^j)^k exp((1 - 4^j)/16)`
(`heatMaximalKernel_le_dyadic`), the integral of `|f|` over `B_{2^j √t}(x)` is at most
`|B_{2^j √t}| M f(x)`, and the series `∑_j 2^{jd} (1 + 4^j)^k exp((1 - 4^j)/16)` converges
(`summable_dyadicCoeff`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Nat

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The kernel `g_k(t, x) = (1 + |x|²/t)^k Φ(t, x)` of (D.10). -/
def heatMaximalKernel (k : ℕ) (t : ℝ) (x : Vec d) : ℝ :=
  (1 + euclideanSq x / t) ^ k * euclideanHeatKernel t x

private theorem euclideanSq_nonneg_hsm (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem euclideanSq_sub_comm_appD (x z : Vec d) : euclideanSq (x - z) = euclideanSq (z - x) := by
  unfold euclideanSq dot
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem heatMaximalKernel_nonneg (k : ℕ) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    0 ≤ heatMaximalKernel k t x :=
  mul_nonneg (pow_nonneg (by
    have h := div_nonneg (euclideanSq_nonneg_hsm x) ht.le
    linarith) k) (euclideanHeatKernel_nonneg ht.le x)

/-- The coefficient `(1 + 4^j)^k exp((1 - 4^j)/16)` of the dyadic decomposition of `g_k`. -/
def dyadicCoeff (k j : ℕ) : ℝ :=
  (1 + (4 : ℝ) ^ j) ^ k * Real.exp ((1 - (4 : ℝ) ^ j) / 16)

theorem dyadicCoeff_nonneg (k j : ℕ) : 0 ≤ dyadicCoeff k j := by
  unfold dyadicCoeff
  positivity

/-- On the dyadic annulus of the point `x`, `g_k(t, x) ≤ (4πt)^{-d/2} (1 + 4^j)^k exp((1 - 4^j)/16)`. -/
theorem heatMaximalKernel_le_dyadic (k : ℕ) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ∃ j : ℕ, euclideanSq x < (4 : ℝ) ^ j * t ∧
      heatMaximalKernel k t x ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * dyadicCoeff k j := by
  classical
  set u := euclideanSq x / t with hu
  have hu0 : 0 ≤ u := div_nonneg (euclideanSq_nonneg_hsm x) ht.le
  have hex : ∃ j : ℕ, u < (4 : ℝ) ^ j := pow_unbounded_of_one_lt u (by norm_num)
  set j := Nat.find hex with hj
  have hlt : u < (4 : ℝ) ^ j := Nat.find_spec hex
  have hlow : (4 : ℝ) ^ j - 1 ≤ 4 * u := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero]
      linarith
    · have hmin := Nat.find_min hex (Nat.pred_lt hpos.ne')
      rw [not_lt] at hmin
      have h4 : (4 : ℝ) ^ j = 4 * 4 ^ j.pred := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos hpos]
        rw [pow_succ']
      rw [h4]
      linarith
  refine ⟨j, ?_, ?_⟩
  · rwa [hu, div_lt_iff₀ ht] at hlt
  · unfold heatMaximalKernel euclideanHeatKernel dyadicCoeff
    rw [← hu]
    have he : Real.exp (-euclideanSq x / (4 * t)) = Real.exp (-u / 4) := by
      congr 1
      rw [hu, neg_div, neg_div, div_div, mul_comm t 4]
    rw [he]
    have h1 : (1 + u) ^ k ≤ (1 + (4 : ℝ) ^ j) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have h2 : Real.exp (-u / 4) ≤ Real.exp ((1 - (4 : ℝ) ^ j) / 16) :=
      Real.exp_le_exp.2 (by linarith)
    have hc : 0 ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    calc (1 + u) ^ k * ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-u / 4))
        ≤ (1 + (4 : ℝ) ^ j) ^ k * ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
            Real.exp ((1 - (4 : ℝ) ^ j) / 16)) := by gcongr
      _ = _ := by ring

/-- The terms of the dyadic series are at most `K 4^{-j}`. -/
theorem dyadicCoeff_mul_le (k d j : ℕ) :
    dyadicCoeff k j * ((2 : ℝ) ^ d) ^ j ≤
      (2 ^ k * Real.exp (1 / 16) * ((k + d + 1).factorial * 16 ^ (k + d + 1))) * (1 / 4 : ℝ) ^ j := by
  set n := k + d + 1 with hn
  set a : ℝ := (4 : ℝ) ^ j with ha
  have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num)
  have ha0 : 0 < a := by linarith
  have h2 : ((2 : ℝ) ^ d) ^ j ≤ a ^ d := by
    have he : ((2 : ℝ) ^ d) ^ j = ((2 : ℝ) ^ j) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [he, ha]
    exact pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4) j) d
  have h1 : (1 + a) ^ k ≤ 2 ^ k * a ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have h3 : Real.exp ((1 - a) / 16) ≤ Real.exp (1 / 16) * (n.factorial * 16 ^ n / a ^ n) := by
    have hs := Real.pow_div_factorial_le_exp (x := a / 16) (by positivity) n
    have hsplit : Real.exp ((1 - a) / 16) = Real.exp (1 / 16) / Real.exp (a / 16) := by
      rw [← Real.exp_sub]
      ring_nf
    rw [hsplit, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [div_pow, div_div] at hs
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    calc a ^ n / (n.factorial * 16 ^ n) = a ^ n / (16 ^ n * n.factorial) := by ring
      _ ≤ Real.exp (a / 16) := hs
  have hinv : (1 / 4 : ℝ) ^ j = 1 / a := by rw [ha, one_div_pow]
  have hpow : a ^ k * a ^ d / a ^ n = 1 / a := by
    rw [hn, ← pow_add, pow_succ]
    field_simp
  calc dyadicCoeff k j * ((2 : ℝ) ^ d) ^ j
      = (1 + a) ^ k * Real.exp ((1 - a) / 16) * ((2 : ℝ) ^ d) ^ j := rfl
    _ ≤ (2 ^ k * a ^ k) * (Real.exp (1 / 16) * (n.factorial * 16 ^ n / a ^ n)) * a ^ d := by
        gcongr
    _ = (2 ^ k * Real.exp (1 / 16) * (n.factorial * 16 ^ n)) * (a ^ k * a ^ d / a ^ n) := by
        ring
    _ = _ := by rw [hpow, hinv]

theorem summable_dyadicCoeff (k d : ℕ) :
    Summable fun j : ℕ => dyadicCoeff k j * ((2 : ℝ) ^ d) ^ j :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (dyadicCoeff_nonneg k j) (by positivity))
    (fun j => dyadicCoeff_mul_le k d j)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

/-- The integral of `|f|` over a ball is at most the volume of the ball times `M f` at its center. -/
theorem setLIntegral_ball_le_mul_maximalFunction (f : Vec d → ℝ) (x : Vec d) {r : ℝ} (hr : 0 < r) :
    ∫⁻ y in ball x r, ‖f y‖ₑ ≤ volume (ball x r) * maximalFunction f x := by
  have h0 : volume (ball x r) ≠ 0 := by
    rw [ball_eq_euclideanBall x hr]
    exact (PDE.volume_euclideanBall_pos x hr).ne'
  have htop : volume (ball x r) ≠ ⊤ := by
    rw [ball_eq_euclideanBall x hr]
    exact PDE.volume_euclideanBall_ne_top x hr.le
  have hle : (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ ≤ maximalFunction f x :=
    le_iSup₂_of_le (f := fun r (_ : 0 < r) =>
      (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ) r hr le_rfl
  calc ∫⁻ y in ball x r, ‖f y‖ₑ
      = volume (ball x r) * ((volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl hle

/-- `(4πt)^{-d/2} (2^j √t)^d = (4π)^{-d/2} (2^d)^j`. -/
theorem heat_rpow_mul_pow_eq {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * ((2 : ℝ) ^ j * Real.sqrt t) ^ d =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((2 : ℝ) ^ d) ^ j := by
  rw [Real.mul_rpow (by positivity) ht.le, mul_pow, ← pow_mul, mul_comm j d, pow_mul,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)), ← Real.rpow_mul ht.le]
  have : t ^ (-(d : ℝ) / 2) * t ^ ((1 / 2 : ℝ) * d) = 1 := by
    rw [← Real.rpow_add ht, show -(d : ℝ) / 2 + 1 / 2 * d = 0 by ring, Real.rpow_zero]
  calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
        (((2 : ℝ) ^ d) ^ j * t ^ ((1 / 2 : ℝ) * d))
      = (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((2 : ℝ) ^ d) ^ j *
          (t ^ (-(d : ℝ) / 2) * t ^ ((1 / 2 : ℝ) * d)) := by ring
    _ = _ := by rw [this, mul_one]

/-- **(D.9).** For every `k ∈ ℕ` there is `C(k, d)` such that for every measurable `f`, every
`t > 0` and every `x`, `(g_k(t, ·) ∗ |f|)(x) ≤ C M f(x)`, where `g_k(t, x) = (1 + |x|²/t)^k Φ(t, x)`
is the kernel (D.10) and `M f` the centered maximal function. -/
theorem heatSquareFunction_maximal_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, AEStronglyMeasurable f volume → ∀ t : ℝ, 0 < t →
      ∀ x : Vec d, ∫⁻ z, ENNReal.ofReal (heatMaximalKernel k t (x - z)) * ‖f z‖ₑ ≤
        ENNReal.ofReal C * maximalFunction f x := by
  set ω := volume (ball (0 : Vec d) 1) with hω
  have hωtop : ω ≠ ⊤ := by
    rw [hω, ball_eq_euclideanBall (0 : Vec d) one_pos]
    exact PDE.volume_euclideanBall_ne_top 0 zero_le_one
  set b : ℕ → ℝ := fun j => (4 * Real.pi) ^ (-(d : ℝ) / 2) *
    (dyadicCoeff k j * ((2 : ℝ) ^ d) ^ j) with hb
  have hb0 : ∀ j, 0 ≤ b j := fun j =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (dyadicCoeff_nonneg k j) (by positivity))
  have hbs : Summable b := (summable_dyadicCoeff k d).mul_left _
  refine ⟨(∑' j, b j) * ω.toReal, mul_nonneg (tsum_nonneg hb0) ENNReal.toReal_nonneg,
    fun f hf t ht x => ?_⟩
  set r : ℕ → ℝ := fun j => (2 : ℝ) ^ j * Real.sqrt t with hr
  have hr0 : ∀ j, 0 < r j := fun j => mul_pos (by positivity) (Real.sqrt_pos.2 ht)
  set a : ℕ → ℝ≥0∞ := fun j =>
    ENNReal.ofReal ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * dyadicCoeff k j) with ha
  -- the dyadic majorant of the kernel
  have hpt : ∀ z, ENNReal.ofReal (heatMaximalKernel k t (x - z)) ≤
      ∑' j, a j * (ball x (r j)).indicator 1 z := by
    intro z
    obtain ⟨j, hj, hle⟩ := heatMaximalKernel_le_dyadic k ht (x - z)
    have hrj : r j ^ 2 = (4 : ℝ) ^ j * t := by
      simp only [hr]
      rw [mul_pow, Real.sq_sqrt ht.le, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    have hz : z ∈ ball x (r j) := by
      show euclideanNorm (z - x) < r j
      rw [euclideanNorm, ← euclideanSq_sub_comm_appD, Real.sqrt_lt' (hr0 j), hrj]
      exact hj
    refine le_trans ?_ (ENNReal.le_tsum j)
    rw [indicator_of_mem hz, Pi.one_apply, mul_one]
    exact ENNReal.ofReal_le_ofReal hle
  have hmeas : ∀ j, AEMeasurable (fun z => a j * (ball x (r j)).indicator 1 z * ‖f z‖ₑ) volume := by
    intro j
    have hm : MeasurableSet (ball x (r j)) := by
      rw [ball_eq_euclideanBall x (hr0 j)]
      exact PDE.measurableSet_euclideanBall x _
    exact ((measurable_const.indicator hm).const_mul _).aemeasurable.mul hf.enorm
  calc ∫⁻ z, ENNReal.ofReal (heatMaximalKernel k t (x - z)) * ‖f z‖ₑ
      ≤ ∫⁻ z, ∑' j, a j * (ball x (r j)).indicator 1 z * ‖f z‖ₑ := by
        refine lintegral_mono fun z => ?_
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul' (hpt z) le_rfl
    _ = ∑' j, a j * ∫⁻ z in ball x (r j), ‖f z‖ₑ := by
        rw [lintegral_tsum hmeas]
        refine tsum_congr fun j => ?_
        have hm : MeasurableSet (ball x (r j)) := by
          rw [ball_eq_euclideanBall x (hr0 j)]
          exact PDE.measurableSet_euclideanBall x _
        rw [← lintegral_indicator hm,
          ← lintegral_const_mul' (a j) _ (show a j ≠ ⊤ from ENNReal.ofReal_ne_top)]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ ball x (r j)
        · simp only [indicator_of_mem hz, Pi.one_apply, mul_one]
        · simp only [indicator_of_notMem hz, mul_zero, zero_mul]
    _ ≤ ∑' j, a j * (volume (ball x (r j)) * maximalFunction f x) := by
        exact ENNReal.tsum_le_tsum fun j =>
          mul_le_mul' le_rfl (setLIntegral_ball_le_mul_maximalFunction f x (hr0 j))
    _ = ∑' j, ENNReal.ofReal (b j) * ω * maximalFunction f x := by
        refine tsum_congr fun j => ?_
        have key : a j * ENNReal.ofReal (r j ^ d) = ENNReal.ofReal (b j) := by
          simp only [ha, hr, hb]
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _)
            (dyadicCoeff_nonneg k j))]
          congr 1
          rw [mul_right_comm, heat_rpow_mul_pow_eq ht j]
          ring
        rw [ball_eq_euclideanBall x (hr0 j), PDE.volume_euclideanBall_eq_unit_mul_of_pos x (hr0 j),
          ← ball_eq_euclideanBall (0 : Vec d) one_pos, ← hω, ← key]
        ring
    _ = ENNReal.ofReal ((∑' j, b j) * ω.toReal) * maximalFunction f x := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hb0 hbs,
          ENNReal.ofReal_mul (tsum_nonneg hb0), ENNReal.ofReal_toReal hωtop]

/-- `Φ(t, x) ≤ g_k(t, x)`. -/
theorem euclideanHeatKernel_le_heatMaximalKernel (k : ℕ) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    euclideanHeatKernel t x ≤ heatMaximalKernel k t x := by
  unfold heatMaximalKernel
  have hu : 0 ≤ euclideanSq x / t := div_nonneg (euclideanSq_nonneg_hsm x) ht.le
  exact le_mul_of_one_le_left (euclideanHeatKernel_nonneg ht.le x) (one_le_pow₀ (by linarith))

/-- `g_k(t, x) ≤ C Φ(2t, x)`: the polynomial factor of `g_k` is absorbed by doubling the time. -/
theorem heatMaximalKernel_le_heat_two (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      heatMaximalKernel k t x ≤ C * euclideanHeatKernel (2 * t) x := by
  refine ⟨8 ^ k * k.factorial * Real.exp (1 / 8) * 2 ^ ((d : ℝ) / 2), by positivity,
    fun t ht x => ?_⟩
  unfold heatMaximalKernel euclideanHeatKernel
  have hS : 0 ≤ euclideanSq x := euclideanSq_nonneg_hsm x
  have hu : 0 ≤ euclideanSq x / t := div_nonneg hS ht.le
  have hpow : (1 + euclideanSq x / t) ^ k ≤
      8 ^ k * k.factorial * Real.exp ((1 + euclideanSq x / t) / 8) := by
    have h := Real.pow_div_factorial_le_exp (x := (1 + euclideanSq x / t) / 8) (by positivity) k
    rw [div_le_iff₀ (by positivity)] at h
    calc (1 + euclideanSq x / t) ^ k = 8 ^ k * ((1 + euclideanSq x / t) / 8) ^ k := by
          rw [div_pow, mul_div_cancel₀ _ (by positivity)]
      _ ≤ 8 ^ k * (Real.exp ((1 + euclideanSq x / t) / 8) * k.factorial) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hA : (4 * Real.pi * t) ^ (-(d : ℝ) / 2) =
      2 ^ ((d : ℝ) / 2) * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) := by
    rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring,
      Real.mul_rpow (x := 2) (y := 4 * Real.pi * t) (by norm_num) (by positivity), ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
  have hE : Real.exp ((1 + euclideanSq x / t) / 8) * Real.exp (-euclideanSq x / (4 * t)) =
      Real.exp (1 / 8) * Real.exp (-euclideanSq x / (4 * (2 * t))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (1 + euclideanSq x / t) ^ k *
        ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq x / (4 * t)))
      ≤ (8 ^ k * k.factorial * Real.exp ((1 + euclideanSq x / t) / 8)) *
          ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq x / (4 * t))) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 8 ^ k * k.factorial * 2 ^ ((d : ℝ) / 2) *
          (Real.exp ((1 + euclideanSq x / t) / 8) * Real.exp (-euclideanSq x / (4 * t))) *
          (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) := by
        rw [hA]
        ring
    _ = _ := by
        rw [hE]
        ring

end QSH
