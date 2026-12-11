import QuantitativeStochasticHomogenization.AppE.LemmaE8Step2
import QuantitativeStochasticHomogenization.Ch04.Sec04.HeatKernelMass

/-!
# Lemma E.8, Step 5: Gaussian bounds and Lebesgue points

Library piece for Step 5 of the proof of Lemma E.8 (AKM.txt 30730-30750): a nonnegative `u` with
`∫ u(t, ·) = 1` (E.29) and the Gaussian bound (E.30) concentrates at the pole `y`, tested against
an integrable `f` for which `y` is a Lebesgue point:
`∫ u(t, x) f(x) dx → f(y)` as `t → 0` (E.33).

The book uses "a layer-cake formula"; here the layer cake is discrete: the ball `B_ρ(y)` is
covered by `B_{√t}(y)` and the dyadic shells `B_{2^{j+1}√t}(y) \ B_{2^j√t}(y)`, on which the
Gaussian is at most `exp(-α 4^j/4)` and `∫ |f - f(y)|` is at most `η (2^{j+1}√t)^d |B_1|`; the
sum over `j` is finite by `exp(-x) ⩽ (d+1)!/x^{d+1}`. Outside `B_ρ(y)` the Gaussian is
`O(t^{-d/2} exp(-αρ²/(8t)))`, which tends to `0`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace E8

variable {d : ℕ}

/-- `exp(-x) ⩽ m!/x^m` for `x > 0`. -/
theorem exp_neg_le_factorial_div {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.exp (-x) ≤ m.factorial / x ^ m := by
  have h := Real.pow_div_factorial_le_exp x hx.le m
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [div_le_iff₀ hm] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (by positivity)]
  calc 1 * x ^ m = x ^ m := one_mul _
    _ ≤ Real.exp x * m.factorial := h
    _ = m.factorial * Real.exp x := mul_comm _ _

/-- The constant of the dyadic shells. -/
def shellConst (d : ℕ) (α : ℝ) : ℝ := 2 ^ d * ((d + 1).factorial * (4 / α) ^ (d + 1))

theorem shellConst_nonneg {α : ℝ} (hα : 0 < α) : 0 ≤ shellConst d α := by
  unfold shellConst; positivity

/-- `2^d q^d exp(-α q²/4) ⩽ c_{d,α} / q` for `q ⩾ 1`. -/
theorem shell_term_le {α : ℝ} (hα : 0 < α) {q : ℝ} (hq : 1 ≤ q) :
    2 ^ d * q ^ d * Real.exp (-(α * q ^ 2 / 4)) ≤ shellConst d α / q := by
  have hq0 : 0 < q := by linarith
  have hq0' : q ≠ 0 := hq0.ne'
  have hx : 0 < α * q ^ 2 / 4 := by positivity
  have he := exp_neg_le_factorial_div hx (d + 1)
  have h1 : ((d + 1).factorial : ℝ) / (α * q ^ 2 / 4) ^ (d + 1) =
      (d + 1).factorial * (4 / α) ^ (d + 1) / (q ^ 2) ^ (d + 1) := by
    rw [div_pow, div_pow, mul_pow, div_div_eq_mul_div]
    field_simp
  rw [h1] at he
  have hqq : q ^ d * q ≤ (q ^ 2) ^ (d + 1) := by
    rw [← pow_succ, ← pow_mul]
    exact pow_le_pow_right₀ hq (by omega)
  have hF : (0 : ℝ) ≤ (d + 1).factorial * (4 / α) ^ (d + 1) := by positivity
  have hQ : (0 : ℝ) < (q ^ 2) ^ (d + 1) := by positivity
  unfold shellConst
  rw [le_div_iff₀ hq0]
  calc 2 ^ d * q ^ d * Real.exp (-(α * q ^ 2 / 4)) * q
      = 2 ^ d * (q ^ d * q) * Real.exp (-(α * q ^ 2 / 4)) := by ring
    _ ≤ 2 ^ d * (q ^ d * q) *
        ((d + 1).factorial * (4 / α) ^ (d + 1) / (q ^ 2) ^ (d + 1)) := by gcongr
    _ ≤ 2 ^ d * (q ^ 2) ^ (d + 1) *
        ((d + 1).factorial * (4 / α) ^ (d + 1) / (q ^ 2) ^ (d + 1)) := by gcongr
    _ = 2 ^ d * ((d + 1).factorial * (4 / α) ^ (d + 1)) := by
        field_simp

/-- The sum over the dyadic shells. -/
theorem tsum_shell_le {α : ℝ} (hα : 0 < α) :
    ∑' j : ℕ, ENNReal.ofReal (2 ^ d * ((2 : ℝ) ^ j) ^ d * Real.exp (-(α * ((2 : ℝ) ^ j) ^ 2 / 4)))
      ≤ ENNReal.ofReal (2 * shellConst d α) := by
  have hc0 := shellConst_nonneg (d := d) hα
  calc ∑' j : ℕ, ENNReal.ofReal
          (2 ^ d * ((2 : ℝ) ^ j) ^ d * Real.exp (-(α * ((2 : ℝ) ^ j) ^ 2 / 4)))
      ≤ ∑' j : ℕ, ENNReal.ofReal (shellConst d α) * (2⁻¹ : ℝ≥0∞) ^ j := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        have h := shell_term_le (d := d) hα (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) :
          (1 : ℝ) ≤ 2 ^ j)
        refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
        rw [div_eq_mul_inv, ← inv_pow, ENNReal.ofReal_mul hc0, ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    _ = ENNReal.ofReal (shellConst d α) * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm]

/-- The Gaussian weight is at most `1`. -/
theorem ofReal_gauss_le_one {α : ℝ} (hα : 0 < α) (y x : Vec d) {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal (Real.exp (-α * euclideanSq (x - y) / (4 * τ))) ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_one_iff, neg_mul]
  have h0 : 0 ≤ α * euclideanSq (x - y) := mul_nonneg hα.le (euclideanSq_nonneg' _)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- **The inner part** (the discrete layer cake): if `∫_{B_h(y)} g ⩽ η h^d v₁` for `h < 2ρ`, then
`∫_{B_ρ(y)} exp(-α|x - y|²/(4s²)) g ⩽ η s^d v₁ (1 + 2c_{d,α})` for `0 < s < 2ρ`. -/
theorem inner_lintegral_le {α : ℝ} (hα : 0 < α) {g : Vec d → ℝ} {y : Vec d} {ρ η s v₁ : ℝ}
    (hs : 0 < s) (hsρ : s < 2 * ρ) (hη : 0 ≤ η) (hv₁ : 0 ≤ v₁)
    (havg : ∀ h : ℝ, 0 < h → h < 2 * ρ →
      ∫⁻ x in ball y h, ENNReal.ofReal (g x) ≤ ENNReal.ofReal (η * h ^ d * v₁)) :
    ∫⁻ x in ball y ρ, ENNReal.ofReal (Real.exp (-α * euclideanSq (x - y) / (4 * s ^ 2))) *
        ENNReal.ofReal (g x) ≤
      ENNReal.ofReal (η * s ^ d * v₁ * (1 + 2 * shellConst d α)) := by
  set F : Vec d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (-α * euclideanSq (x - y) / (4 * s ^ 2))) * ENNReal.ofReal (g x)
    with hF
  set A : ℕ → Set (Vec d) := fun j =>
    (ball y (2 * ((2 : ℝ) ^ j * s)) \ ball y ((2 : ℝ) ^ j * s)) ∩ ball y ρ with hA
  have hcover : ball y ρ ⊆ ball y s ∪ ⋃ j, A j := by
    intro x hx
    by_cases hxs : euclideanNorm (x - y) < s
    · exact Or.inl hxs
    · right
      push Not at hxs
      obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near
        (show 1 ≤ euclideanNorm (x - y) / s by rwa [le_div_iff₀ hs, one_mul])
        (by norm_num : (1 : ℝ) < 2)
      refine mem_iUnion.2 ⟨j, ⟨?_, ?_⟩, hx⟩
      · show euclideanNorm (x - y) < 2 * ((2 : ℝ) ^ j * s)
        rw [div_lt_iff₀ hs, pow_succ] at hj2
        calc euclideanNorm (x - y) < 2 ^ j * 2 * s := hj2
          _ = 2 * (2 ^ j * s) := by ring
      · show ¬ euclideanNorm (x - y) < (2 : ℝ) ^ j * s
        rw [le_div_iff₀ hs] at hj1
        exact not_lt.2 hj1
  have hmeasA : ∀ j, MeasurableSet (A j) := fun j =>
    ((isOpen_ball' y _).measurableSet.diff (isOpen_ball' y _).measurableSet).inter
      (isOpen_ball' y _).measurableSet
  have hcore : ∫⁻ x in ball y s, F x ≤ ENNReal.ofReal (η * s ^ d * v₁) :=
    (lintegral_mono fun x => (mul_le_mul' (ofReal_gauss_le_one hα y x
      (by positivity : (0 : ℝ) < s ^ 2)) le_rfl).trans_eq (one_mul _)).trans (havg s hs hsρ)
  have hshell : ∀ j : ℕ, ∫⁻ x in A j, F x ≤ ENNReal.ofReal (η * s ^ d * v₁) *
      ENNReal.ofReal (2 ^ d * ((2 : ℝ) ^ j) ^ d * Real.exp (-(α * ((2 : ℝ) ^ j) ^ 2 / 4))) := by
    intro j
    have hq1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    by_cases hqρ : ρ ≤ (2 : ℝ) ^ j * s
    · have hempty : A j = ∅ := by
        ext x
        simp only [hA, mem_empty_iff_false, iff_false]
        rintro ⟨⟨-, h2⟩, h3⟩
        exact h2 (show euclideanNorm (x - y) < (2 : ℝ) ^ j * s from lt_of_lt_of_le h3 hqρ)
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
      exact zero_le
    · push Not at hqρ
      have hwq : ∀ x ∈ A j, F x ≤ ENNReal.ofReal (Real.exp (-(α * ((2 : ℝ) ^ j) ^ 2 / 4))) *
          ENNReal.ofReal (g x) := by
        rintro x ⟨⟨-, h2⟩, -⟩
        have h2' : (2 : ℝ) ^ j * s ≤ euclideanNorm (x - y) := not_lt.1 h2
        refine mul_le_mul' ?_ le_rfl
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.2
        have hsq : ((2 : ℝ) ^ j * s) ^ 2 ≤ euclideanSq (x - y) := by
          have := pow_le_pow_left₀ (by positivity) h2' 2
          calc ((2 : ℝ) ^ j * s) ^ 2 ≤ euclideanNorm (x - y) ^ 2 := this
            _ = euclideanSq (x - y) := Real.sq_sqrt (euclideanSq_nonneg' _)
        rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
        calc α * ((2 : ℝ) ^ j) ^ 2 / 4 * (4 * s ^ 2) = α * ((2 : ℝ) ^ j * s) ^ 2 := by ring
          _ ≤ α * euclideanSq (x - y) := mul_le_mul_of_nonneg_left hsq hα.le
      have hr : 0 < 2 * ((2 : ℝ) ^ j * s) := by positivity
      have hr2 : 2 * ((2 : ℝ) ^ j * s) < 2 * ρ := by linarith
      calc ∫⁻ x in A j, F x
          ≤ ∫⁻ x in A j, ENNReal.ofReal (Real.exp (-(α * ((2 : ℝ) ^ j) ^ 2 / 4))) *
              ENNReal.ofReal (g x) := setLIntegral_mono' (hmeasA j) hwq
        _ = ENNReal.ofReal (Real.exp (-(α * ((2 : ℝ) ^ j) ^ 2 / 4))) *
              ∫⁻ x in A j, ENNReal.ofReal (g x) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.exp (-(α * ((2 : ℝ) ^ j) ^ 2 / 4))) *
              ENNReal.ofReal (η * (2 * ((2 : ℝ) ^ j * s)) ^ d * v₁) := by
            gcongr
            exact (lintegral_mono_set (fun x hx => hx.1.1)).trans (havg _ hr hr2)
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [mul_pow, mul_pow]
            ring
  calc ∫⁻ x in ball y ρ, F x ≤ ∫⁻ x in ball y s ∪ ⋃ j, A j, F x := lintegral_mono_set hcover
    _ ≤ (∫⁻ x in ball y s, F x) + ∫⁻ x in ⋃ j, A j, F x := lintegral_union_le _ _ _
    _ ≤ (∫⁻ x in ball y s, F x) + ∑' j, ∫⁻ x in A j, F x :=
        add_le_add le_rfl (lintegral_iUnion_le _ _)
    _ ≤ ENNReal.ofReal (η * s ^ d * v₁) + ∑' j : ℕ, ENNReal.ofReal (η * s ^ d * v₁) *
          ENNReal.ofReal (2 ^ d * ((2 : ℝ) ^ j) ^ d *
            Real.exp (-(α * ((2 : ℝ) ^ j) ^ 2 / 4))) :=
        add_le_add hcore (ENNReal.tsum_le_tsum hshell)
    _ = ENNReal.ofReal (η * s ^ d * v₁) * (1 + ∑' j : ℕ, ENNReal.ofReal (2 ^ d *
          ((2 : ℝ) ^ j) ^ d * Real.exp (-(α * ((2 : ℝ) ^ j) ^ 2 / 4)))) := by
        rw [ENNReal.tsum_mul_left]
        ring
    _ ≤ ENNReal.ofReal (η * s ^ d * v₁) * (1 + ENNReal.ofReal (2 * shellConst d α)) := by
        gcongr
        exact tsum_shell_le hα
    _ = _ := by
        have hc0 := shellConst_nonneg (d := d) hα
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]

/-- The Gaussian integral centred at `y`. -/
theorem lintegral_gauss_eq {b : ℝ} (hb : 0 < b) (y : Vec d) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-b * euclideanSq (x - y))) =
      ENNReal.ofReal ((Real.pi / b) ^ ((d : ℝ) / 2)) := by
  have hi : Integrable (fun x : Vec d => Real.exp (-b * euclideanSq (x - y))) :=
    (integrable_exp_neg_mul_euclideanSq hb).comp_sub_right y
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => (Real.exp_pos _).le)]
  have h := integral_sub_right_eq_self (μ := volume)
    (fun x : Vec d => Real.exp (-b * euclideanSq x)) y
  rw [h, integral_exp_neg_mul_euclideanSq hb]

/-- `t^{-d/2} exp(-c/t) ⩽ (d+1)!/c^{d+1} · t^{d/2+1}`. -/
theorem rpow_mul_exp_neg_le {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    t ^ (-(d : ℝ) / 2) * Real.exp (-(c / t)) ≤
      (d + 1).factorial / c ^ (d + 1) * t ^ ((d : ℝ) / 2 + 1) := by
  have he := exp_neg_le_factorial_div (div_pos hc ht) (d + 1)
  have h1 : ((d + 1).factorial : ℝ) / (c / t) ^ (d + 1) =
      (d + 1).factorial / c ^ (d + 1) * t ^ (d + 1) := by
    rw [div_pow]
    field_simp
  rw [h1] at he
  have h2 : t ^ (-(d : ℝ) / 2) * t ^ (d + 1) = t ^ ((d : ℝ) / 2 + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  calc t ^ (-(d : ℝ) / 2) * Real.exp (-(c / t))
      ≤ t ^ (-(d : ℝ) / 2) * ((d + 1).factorial / c ^ (d + 1) * t ^ (d + 1)) :=
        mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ht.le _)
    _ = (d + 1).factorial / c ^ (d + 1) * (t ^ (-(d : ℝ) / 2) * t ^ (d + 1)) := by ring
    _ = _ := by rw [h2]

/-- `t^{-d/2} exp(-c/t) → 0` as `t → 0⁺`. -/
theorem tendsto_rpow_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t ^ (-(d : ℝ) / 2) * Real.exp (-(c / t))) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ => (d + 1).factorial / c ^ (d + 1) * t ^ ((d : ℝ) / 2 + 1))
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t ^ ((d : ℝ) / 2 + 1)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 ((d : ℝ) / 2 + 1) (Or.inr (by positivity))).tendsto
      rwa [Real.zero_rpow (by positivity)] at this
    simpa using (h.const_mul ((d + 1).factorial / c ^ (d + 1))).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact rpow_mul_exp_neg_le hc ht

/-- **(E.33) from (E.29) and (E.30)** (AKM.txt 30730-30750, Step 5): if `u ⩾ 0`,
`∫ u(t, ·) = 1` and `|u(t, x)| ⩽ C₀ t^{-d/2} exp(-α|x - y|²/(4t))`, then
`∫ u(t, x) f(x) dx → f(y)` as `t → 0⁺` for every integrable `f` with `⨍_{B_h(y)} |f - f(y)| → 0`.
The layer cake of the book is discrete here (dyadic shells, `inner_lintegral_le`). -/
theorem tendsto_integral_mul_of_gaussian {u : Vec d × ℝ → ℝ} {y : Vec d} {α C₀ : ℝ}
    (hα : 0 < α) (hu0 : ∀ t : ℝ, 0 < t → ∀ x, 0 ≤ u (x, t))
    (hum : ∀ t : ℝ, 0 < t → AEStronglyMeasurable (fun x => u (x, t)) volume)
    (hmass : ∀ t : ℝ, 0 < t → ∫⁻ x, ENNReal.ofReal |u (x, t)| = 1)
    (hbd : ∀ t : ℝ, 0 < t → ∀ x,
      |u (x, t)| ≤ C₀ * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)))
    {f : Vec d → ℝ} (hf : Integrable f volume)
    (hleb : Tendsto (fun h => ⨍ x in ball y h, |f x - f y|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ∫ x, u (x, t) * f x) (𝓝[>] 0) (𝓝 (f y)) := by
  have hC₀ : 0 ≤ C₀ := by
    have h := (abs_nonneg _).trans (hbd 1 one_pos y)
    rw [Real.one_rpow, mul_one] at h
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h
  obtain ⟨v₁, hv₁def⟩ : ∃ v₁, v₁ = (volume (ball (0 : Vec d) 1)).toReal := ⟨_, rfl⟩
  have hv₁ : 0 < v₁ := hv₁def ▸ ENNReal.toReal_pos (volume_ball_ne_zero' one_pos)
    (volume_ball_zero_lt_top _).ne
  obtain ⟨X, hXdef⟩ : ∃ X, X = 1 + 2 * shellConst d α := ⟨_, rfl⟩
  have hX : 0 ≤ X := by have := shellConst_nonneg (d := d) hα; rw [hXdef]; linarith
  have hK0 : 0 ≤ C₀ * v₁ * X := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hηdef⟩ : ∃ η, η = ε / (4 * (C₀ * v₁ * X + 1)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hA : C₀ * η * v₁ * X ≤ ε / 4 := by
    rw [hηdef, show C₀ * (ε / (4 * (C₀ * v₁ * X + 1))) * v₁ * X =
      ε * (C₀ * v₁ * X) / (4 * (C₀ * v₁ * X + 1)) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- the radius `ρ` of the Lebesgue point
  obtain ⟨ρ, hρ, hρavg⟩ : ∃ ρ > 0, ∀ h : ℝ, 0 < h → h < 2 * ρ →
      ⨍ x in ball y h, |f x - f y| < η := by
    have h := hleb.eventually (gt_mem_nhds hη)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨δ, hδ, h⟩ := h
    refine ⟨δ / 2, by positivity, fun h' h0 h1 => h ?_ h0⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos h0]
    linarith
  have hg_int : ∀ h : ℝ, 0 < h → IntegrableOn (fun x => |f x - f y|) (ball y h) := fun h h0 =>
    (hf.integrableOn.sub (integrableOn_const (by
      rw [volume_ball_center y h0]; exact (volume_ball_zero_lt_top _).ne))).abs
  have havg : ∀ h : ℝ, 0 < h → h < 2 * ρ →
      ∫⁻ x in ball y h, ENNReal.ofReal |f x - f y| ≤ ENNReal.ofReal (η * h ^ d * v₁) := by
    intro h h0 h1
    have hV : volume.real (ball y h) = h ^ d * v₁ := by
      rw [measureReal_def, volume_ball_eq_pow y h0, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), hv₁def]
    have hVpos : 0 < h ^ d * v₁ := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (hg_int h h0)
      (Eventually.of_forall fun x => abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have ha := hρavg h h0 h1
    rw [setAverage_eq, hV, smul_eq_mul, inv_mul_lt_iff₀ hVpos] at ha
    linarith
  -- the outer part
  obtain ⟨c, hcdef⟩ : ∃ c, c = α * ρ ^ 2 / 8 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hT1 := tendsto_rpow_mul_exp_neg (d := d) hc
  have hT2 : Tendsto (fun t : ℝ => Real.exp (-(c / t))) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg (d := 0) hc
  have hT : Tendsto (fun t : ℝ => C₀ * (∫ x, |f x|) * (t ^ (-(d : ℝ) / 2) * Real.exp (-(c / t))) +
      C₀ * (8 * Real.pi / α) ^ ((d : ℝ) / 2) * |f y| * Real.exp (-(c / t))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hT1.const_mul (C₀ * ∫ x, |f x|)).add
      (hT2.const_mul (C₀ * (8 * Real.pi / α) ^ ((d : ℝ) / 2) * |f y|))
  filter_upwards [hT.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
    Ioo_mem_nhdsGT (show (0 : ℝ) < ρ ^ 2 by positivity)] with t hto htρ
  have ht : 0 < t := htρ.1
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt t := ⟨_, rfl⟩
  have hs : 0 < s := hsdef ▸ Real.sqrt_pos.2 ht
  have hs2 : s ^ 2 = t := hsdef ▸ Real.sq_sqrt ht.le
  have hsρ : s < ρ := by
    rw [hsdef, show ρ = Real.sqrt (ρ ^ 2) from (Real.sqrt_sq hρ.le).symm]
    exact Real.sqrt_lt_sqrt ht.le htρ.2
  have htd : t ^ (-(d : ℝ) / 2) * s ^ d = 1 := by
    rw [hsdef, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      ← Real.rpow_add ht, show -(d : ℝ) / 2 + 1 / 2 * d = 0 by ring, Real.rpow_zero]
  have htd' : t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add ht, show -(d : ℝ) / 2 + d / 2 = 0 by ring, Real.rpow_zero]
  have hCt : 0 ≤ C₀ * t ^ (-(d : ℝ) / 2) := mul_nonneg hC₀ (Real.rpow_nonneg ht.le _)
  -- integrability at time `t`
  have hui : Integrable (fun x => u (x, t)) := ⟨hum t ht, (hasFiniteIntegral_iff_norm _).2 (by
    simp only [Real.norm_eq_abs]
    rw [hmass t ht]
    exact ENNReal.one_lt_top)⟩
  have huM : ∀ x, ‖u (x, t)‖ ≤ C₀ * t ^ (-(d : ℝ) / 2) := fun x => by
    rw [Real.norm_eq_abs]
    refine (hbd t ht x).trans ?_
    have he : Real.exp (-α * euclideanSq (x - y) / (4 * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      have := mul_nonneg hα.le (euclideanSq_nonneg' (x - y))
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    calc C₀ * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))
        ≤ C₀ * t ^ (-(d : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left he hCt
      _ = _ := mul_one _
  have hufi : Integrable (fun x => u (x, t) * f x) :=
    hf.bdd_mul (hum t ht) (Eventually.of_forall huM)
  have hint1 : ∫ x, u (x, t) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hu0 t ht x) (hum t ht)]
    have : ∫⁻ x, ENNReal.ofReal (u (x, t)) = 1 := by
      rw [← hmass t ht]
      congr 1
      ext x
      rw [abs_of_nonneg (hu0 t ht x)]
    rw [this, ENNReal.toReal_one]
  have hdiff : (∫ x, u (x, t) * f x) - f y = ∫ x, u (x, t) * (f x - f y) := by
    simp_rw [mul_sub]
    rw [integral_sub hufi (hui.mul_const (f y)), integral_mul_const, hint1, one_mul]
  have hle : |(∫ x, u (x, t) * f x) - f y| ≤
      (∫⁻ x, ENNReal.ofReal (u (x, t) * |f x - f y|)).toReal := by
    rw [hdiff]
    calc |∫ x, u (x, t) * (f x - f y)| = ‖∫ x, u (x, t) * (f x - f y)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ (∫⁻ x, ENNReal.ofReal ‖u (x, t) * (f x - f y)‖).toReal :=
          norm_integral_le_lintegral_norm _
      _ = _ := by
          congr 2
          ext x
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu0 t ht x)]
  have hB : MeasurableSet (ball y ρ) := (isOpen_ball' y ρ).measurableSet
  -- inside `B_ρ(y)`
  have hin : ∫⁻ x in ball y ρ, ENNReal.ofReal (u (x, t) * |f x - f y|) ≤
      ENNReal.ofReal (C₀ * η * v₁ * X) := by
    calc ∫⁻ x in ball y ρ, ENNReal.ofReal (u (x, t) * |f x - f y|)
        ≤ ∫⁻ x in ball y ρ, ENNReal.ofReal (C₀ * t ^ (-(d : ℝ) / 2)) *
            (ENNReal.ofReal (Real.exp (-α * euclideanSq (x - y) / (4 * s ^ 2))) *
              ENNReal.ofReal |f x - f y|) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hCt, hs2]
          apply ENNReal.ofReal_le_ofReal
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hbd t ht x)) (abs_nonneg _)
      _ = ENNReal.ofReal (C₀ * t ^ (-(d : ℝ) / 2)) *
            ∫⁻ x in ball y ρ, ENNReal.ofReal (Real.exp (-α * euclideanSq (x - y) / (4 * s ^ 2))) *
              ENNReal.ofReal |f x - f y| := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C₀ * t ^ (-(d : ℝ) / 2)) *
            ENNReal.ofReal (η * s ^ d * v₁ * (1 + 2 * shellConst d α)) := by
          gcongr
          exact inner_lintegral_le hα hs (by linarith) hη.le hv₁.le havg
      _ = _ := by
          rw [← ENNReal.ofReal_mul hCt, ← hXdef]
          congr 1
          calc C₀ * t ^ (-(d : ℝ) / 2) * (η * s ^ d * v₁ * X)
              = C₀ * η * v₁ * X * (t ^ (-(d : ℝ) / 2) * s ^ d) := by ring
            _ = _ := by rw [htd, mul_one]
  -- outside `B_ρ(y)`
  obtain ⟨L, hLdef⟩ : ∃ L, L = C₀ * t ^ (-(d : ℝ) / 2) * Real.exp (-(c / t)) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hLdef]; exact mul_nonneg hCt (Real.exp_pos _).le
  have hb8 : 0 < α / (8 * t) := by positivity
  have hpt : ∀ x ∈ (ball y ρ)ᶜ, ENNReal.ofReal (u (x, t) * |f x - f y|) ≤
      ENNReal.ofReal L * (ENNReal.ofReal |f x| + ENNReal.ofReal |f y| *
        ENNReal.ofReal (Real.exp (-(α / (8 * t)) * euclideanSq (x - y)))) := by
    intro x hx
    have hxρ : ρ ≤ euclideanNorm (x - y) := not_lt.1 hx
    have hsq : ρ ^ 2 ≤ euclideanSq (x - y) :=
      (pow_le_pow_left₀ hρ.le hxρ 2).trans_eq (Real.sq_sqrt (euclideanSq_nonneg' _))
    have hE0 := euclideanSq_nonneg' (x - y)
    have hw : Real.exp (-α * euclideanSq (x - y) / (4 * t)) ≤
        Real.exp (-(c / t)) * Real.exp (-(α / (8 * t)) * euclideanSq (x - y)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have key : -(c / t) + -(α / (8 * t)) * euclideanSq (x - y) -
          (-α * euclideanSq (x - y) / (4 * t)) =
          (α * euclideanSq (x - y) - α * ρ ^ 2) / (8 * t) := by
        rw [hcdef]
        field_simp
        ring
      have h1 : α * ρ ^ 2 ≤ α * euclideanSq (x - y) := mul_le_mul_of_nonneg_left hsq hα.le
      have : 0 ≤ (α * euclideanSq (x - y) - α * ρ ^ 2) / (8 * t) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have he8 : Real.exp (-(α / (8 * t)) * euclideanSq (x - y)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := mul_nonneg hb8.le hE0
      linarith
    have hux : u (x, t) ≤ L * Real.exp (-(α / (8 * t)) * euclideanSq (x - y)) := by
      calc u (x, t) ≤ |u (x, t)| := le_abs_self _
        _ ≤ C₀ * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) :=
          hbd t ht x
        _ ≤ C₀ * t ^ (-(d : ℝ) / 2) *
            (Real.exp (-(c / t)) * Real.exp (-(α / (8 * t)) * euclideanSq (x - y))) :=
          mul_le_mul_of_nonneg_left hw hCt
        _ = L * Real.exp (-(α / (8 * t)) * euclideanSq (x - y)) := by rw [hLdef]; ring
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_add (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le), ← ENNReal.ofReal_mul hL0]
    apply ENNReal.ofReal_le_ofReal
    have h3 := mul_le_mul_of_nonneg_left he8 (mul_nonneg hL0 (abs_nonneg (f x)))
    have h4 : u (x, t) * |f x - f y| ≤
        L * Real.exp (-(α / (8 * t)) * euclideanSq (x - y)) * (|f x| + |f y|) :=
      (mul_le_mul_of_nonneg_left (abs_sub _ _) (hu0 t ht x)).trans
        (mul_le_mul_of_nonneg_right hux (by positivity))
    nlinarith
  have hfm : AEMeasurable (fun x => ENNReal.ofReal |f x|) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (continuous_abs.measurable.comp_aemeasurable hf.aemeasurable)
  have hN : ∫⁻ x, ENNReal.ofReal |f x| = ENNReal.ofReal (∫ x, |f x|) :=
    (ofReal_integral_eq_lintegral_ofReal hf.abs
      (Eventually.of_forall fun x => abs_nonneg _)).symm
  have hP : (Real.pi / (α / (8 * t))) ^ ((d : ℝ) / 2) =
      (8 * Real.pi / α) ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) ht.le]
    congr 1
    field_simp
  have hout : ∫⁻ x in (ball y ρ)ᶜ, ENNReal.ofReal (u (x, t) * |f x - f y|) ≤
      ENNReal.ofReal (C₀ * (∫ x, |f x|) * (t ^ (-(d : ℝ) / 2) * Real.exp (-(c / t))) +
        C₀ * (8 * Real.pi / α) ^ ((d : ℝ) / 2) * |f y| * Real.exp (-(c / t))) := by
    calc ∫⁻ x in (ball y ρ)ᶜ, ENNReal.ofReal (u (x, t) * |f x - f y|)
        ≤ ∫⁻ x in (ball y ρ)ᶜ, ENNReal.ofReal L * (ENNReal.ofReal |f x| +
            ENNReal.ofReal |f y| *
              ENNReal.ofReal (Real.exp (-(α / (8 * t)) * euclideanSq (x - y)))) :=
          setLIntegral_mono' hB.compl hpt
      _ ≤ ∫⁻ x, ENNReal.ofReal L * (ENNReal.ofReal |f x| + ENNReal.ofReal |f y| *
              ENNReal.ofReal (Real.exp (-(α / (8 * t)) * euclideanSq (x - y)))) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal L * (ENNReal.ofReal (∫ x, |f x|) + ENNReal.ofReal |f y| *
              ENNReal.ofReal ((Real.pi / (α / (8 * t))) ^ ((d : ℝ) / 2))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hfm,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hN, lintegral_gauss_eq hb8 y]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (abs_nonneg _),
            ← ENNReal.ofReal_add (integral_nonneg fun x => abs_nonneg _) (by positivity),
            ← ENNReal.ofReal_mul hL0, hP, hLdef]
          congr 1
          linear_combination (C₀ * Real.exp (-(c / t)) * |f y| *
            (8 * Real.pi / α) ^ ((d : ℝ) / 2)) * htd'
  -- conclusion
  have htot : ∫⁻ x, ENNReal.ofReal (u (x, t) * |f x - f y|) ≤
      ENNReal.ofReal (C₀ * η * v₁ * X + (C₀ * (∫ x, |f x|) *
        (t ^ (-(d : ℝ) / 2) * Real.exp (-(c / t))) +
          C₀ * (8 * Real.pi / α) ^ ((d : ℝ) / 2) * |f y| * Real.exp (-(c / t)))) := by
    rw [← lintegral_add_compl _ hB, ENNReal.ofReal_add (by positivity) (by
      have := mul_nonneg hCt (Real.exp_pos (-(c / t))).le
      positivity)]
    exact add_le_add hin hout
  have hfin := ENNReal.toReal_le_of_le_ofReal (by positivity) htot
  rw [Real.dist_eq]
  have hto' := hto
  linarith [hle.trans hfin]

/-- Every point is a Lebesgue point of a continuous function. -/
theorem tendsto_setAverage_of_continuous {φ : Vec d → ℝ} (hφ : Continuous φ) (y : Vec d) :
    Tendsto (fun h => ⨍ x in ball y h, |φ x - φ y|) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuous_iff.1 hφ y (ε / 2) (half_pos hε)
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  have hbd : ∀ x ∈ ball y h, ‖|φ x - φ y|‖ ≤ ε / 2 := fun x hx => by
    have hxy : dist x y < δ := by
      rw [dist_eq_norm]
      exact (norm_le_euclideanNorm _).trans_lt (lt_trans hx hh.2)
    have := hcont x hxy
    rw [Real.dist_eq] at this
    rw [Real.norm_eq_abs, abs_abs]
    exact this.le
  have hV0 : 0 < volume.real (ball y h) := by
    rw [measureReal_def, volume_ball_center y hh.1]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' hh.1) (volume_ball_zero_lt_top _).ne
  have hVt : volume (ball y h) < ⊤ := by
    rw [volume_ball_center y hh.1]; exact volume_ball_zero_lt_top _
  have hI := norm_setIntegral_le_of_norm_le_const hVt hbd
  rw [Real.dist_eq, sub_zero, setAverage_eq, smul_eq_mul, abs_mul, abs_inv,
    abs_of_pos hV0]
  rw [Real.norm_eq_abs] at hI
  calc (volume.real (ball y h))⁻¹ * |∫ x in ball y h, (|φ x - φ y|)|
      ≤ (volume.real (ball y h))⁻¹ * (ε / 2 * volume.real (ball y h)) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hV0.le)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

/-- **The initial condition `u(0, ·) = δ_y`** from (E.29) and (E.30) (`HasInitialDirac`; the
test functions are continuous with compact support, so (E.33) applies). -/
theorem hasInitialDirac_of_gaussian {u : Vec d × ℝ → ℝ} {y : Vec d} {α C₀ : ℝ}
    (hα : 0 < α) (hu0 : ∀ t : ℝ, 0 < t → ∀ x, 0 ≤ u (x, t))
    (hum : ∀ t : ℝ, 0 < t → AEStronglyMeasurable (fun x => u (x, t)) volume)
    (hmass : ∀ t : ℝ, 0 < t → ∫⁻ x, ENNReal.ofReal |u (x, t)| = 1)
    (hbd : ∀ t : ℝ, 0 < t → ∀ x,
      |u (x, t)| ≤ C₀ * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))) :
    HasInitialDirac u y := fun _ hφ hφc =>
  tendsto_integral_mul_of_gaussian hα hu0 hum hmass hbd (hφ.integrable_of_hasCompactSupport hφc)
    (tendsto_setAverage_of_continuous hφ y)

end E8

end QSH
