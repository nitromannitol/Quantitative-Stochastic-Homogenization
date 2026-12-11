import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma823
import QuantitativeStochasticHomogenization.Ch08.Sec06.GreenInputs

/-!
# Lemma 8.25, (8.87): Steps 2 and 3 from the integrated energy inequality (8.88)

Armstrong–Kuusi–Mourrat, Section 8.6, Lemma 8.25 (AKM.txt 20973–21117). With
`w = H - Q - v` (8.85), `F`, `f` of Lemma 8.24 and `ψ` a weight:

* Step 1 (20983–21032), (8.88):
  `½∂ₜ(w²ψ²) + (ε/2)ψ²a∇w·∇w ≤ -∇·(wψ²(a∇w + F)) + w²(|∇ψ|²/(1 - 2ε) + ψ∂ₜψ + εψ²/t)
    + (2/ε)ψ²(|F|² + t|f|²)`.
  Its integral over `ℝ^d × (s, t)`, with `w(s, ·) = 0` (8.86), is the hypothesis
  `IsIntegratedRemainderEnergy` below: `∫ w(t)²ψ(t)² ≤ ∫_s^t ∫ (2w²[ψ] + (4/ε)ψ²(|F|² + τ|f|²))`,
  where `[ψ] = Λ|∇ψ|²/(1 - 2ε) + ψ∂ₜψ + εψ²/τ` (`energyBracket`; the factor `Λ` comes from
  `a∇ψ·∇ψ ≤ Λ|∇ψ|²` in the first Young inequality of the print).
* Step 2 (21033–21067), (8.89): with `ψ = 1`, `ρ(t) = ∫ w²(t)` satisfies
  `ρ(t) ≤ ∫_s^t (2ε/τ) ρ + (4/ε) ∫_s^t ∫ (|F|² + τ|f|²)`; (8.84) bounds the last term by
  `C s^{-d/2-θ}`, and Grönwall's inequality gives `ρ(t) ≤ C s^{-d/2-θ} (t/s)^{2ε}`
  (`remainder_sq_integral_le`, with `le_mul_div_rpow_of_le_add_integral`).
* Step 3 (21068–21117): with `ψ = exp(α|x - y|²/(4t))`, the bracket is
  `(ψ²/t)((Λα²/(1 - 2ε) - α)|x - y|²/(4t) + ε) ≤ C/t` for `ε ≤ (1 - Λα)/4`
  (`energyBracket_remainderWeight`, `energyBracket_remainderWeight_le`); integrating in time with
  (8.84) and (8.89) gives (8.87) (`remainder_weighted_sq_integral_le`).

The factor `2` of `½∂ₜ` is kept: `ψ = 1` gives the rate `2ε/t` (the print writes `ε/t`), hence the
bound `(t/s)^{2ε}` for `ρ = ‖w‖²`, that is `(t/s)^ε` for `‖w‖`, as in (8.89).

Filled gap (ruling E9): Step 3 needs `ε ≤ ε₀ = (1 - Λα)/4`; for `ε ∈ (ε₀, 1/2]`, (8.87) follows
from the case `ε₁ = min ε ε₀` because `(t/s)^{ε₁} ≤ (t/s)^ε` for `t > s`
(`remainder_bound_of_energy`).

`lemma_8_25_of_energy` is (8.87) for `w` from two inputs taken as hypotheses:
* (8.84), in the form of the second part of `lemma_8_24_statement` (task G7, not merged);
* the integrated (8.88) for `w` with `ψ = 1` and with the Gaussian weight, together with the
  continuity of `t ↦ ‖w(t)‖²_{L²}` on `(s, ∞)` (next step: the weak equation (8.86) for `w` and
  the energy inequality on `ℝ^d`, module `Lemma825Energy`).

`lemma_8_25_heatAverage_integrable` gives the first two conjuncts of `lemma_8_25_statement`
(heat averages and the integrability of the integrands of `Q` and `v`).
-/

open MeasureTheory Set Filter
open scoped Topology Interval

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Integrals in time -/

/-- `∫_s^t τ^{-q-1} dτ ≤ s^{-q}/q` for `0 < s ≤ t` and `q > 0`. -/
theorem integral_rpow_neg_sub_one_le {s t q : ℝ} (hs : 0 < s) (hst : s ≤ t) (hq : 0 < q) :
    ∫ τ in s..t, τ ^ (-q - 1) ≤ s ^ (-q) / q := by
  have h0 : (0 : ℝ) ∉ [[s, t]] := by
    rw [uIcc_of_le hst]
    exact fun h => absurd h.1 (not_le.2 hs)
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)]
  have e : -q - 1 + 1 = -q := by ring
  rw [e, div_neg, ← neg_div, neg_sub]
  have ht : 0 < t ^ (-q) := Real.rpow_pos_of_pos (by linarith) _
  exact (div_le_div_iff_of_pos_right hq).2 (by linarith)

private theorem intervalIntegrable_rpow_l825 {s t r : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    IntervalIntegrable (fun τ : ℝ => τ ^ r) volume s t :=
  ContinuousOn.intervalIntegrable fun τ hτ => by
    rw [uIcc_of_le hst] at hτ
    exact (Real.continuousAt_rpow_const _ _
      (Or.inl (lt_of_lt_of_le hs hτ.1).ne')).continuousWithinAt

private theorem intervalIntegrable_div_rpow_l825 {s t κ : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hκ : 0 ≤ κ) : IntervalIntegrable (fun τ : ℝ => (τ / s) ^ κ / τ) volume s t :=
  ContinuousOn.intervalIntegrable fun τ hτ => by
    rw [uIcc_of_le hst] at hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hs hτ.1
    exact (((continuousAt_id.div_const s).rpow_const (Or.inr hκ)).div continuousAt_id
      hτ0.ne').continuousWithinAt

/-- `∫_s^t (τ/s)^κ/τ dτ ≤ (t/s)^κ/κ` for `0 < s ≤ t` and `κ > 0`. -/
theorem integral_div_rpow_div_le {s t κ : ℝ} (hs : 0 < s) (hst : s ≤ t) (hκ : 0 < κ) :
    ∫ τ in s..t, (τ / s) ^ κ / τ ≤ (t / s) ^ κ / κ := by
  have hderiv : ∀ τ ∈ [[s, t]], HasDerivAt (fun u => (u / s) ^ κ / κ) ((τ / s) ^ κ / τ) τ := by
    intro τ hτ
    rw [uIcc_of_le hst] at hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le hs hτ.1
    have hτs : 0 < τ / s := div_pos hτ0 hs
    have h1 : HasDerivAt (fun u => u / s) (1 / s) τ := (hasDerivAt_id τ).div_const s
    have h2 := (h1.rpow_const (p := κ) (Or.inl hτs.ne')).div_const κ
    have hκ0 := hκ.ne'
    have hτne := hτ0.ne'
    have hsne := hs.ne'
    convert h2 using 1
    rw [Real.rpow_sub_one hτs.ne']
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_div_rpow_l825 hs hst hκ.le)]
  have h0 : (s / s) ^ κ / κ = 1 / κ := by rw [div_self hs.ne', Real.one_rpow]
  rw [h0]
  have : 0 < 1 / κ := one_div_pos.2 hκ
  linarith

/-! ## Grönwall's inequality in integral form -/

/-- **Grönwall's inequality** with the kernel `κ/τ` (Step 2 of Lemma 8.25, AKM 21063–21067): if
`ρ(t) ≤ B + ∫_s^t (κ/τ) ρ(τ) dτ` for every `t > s`, then `ρ(t) ≤ B (t/s)^κ`. -/
theorem le_mul_div_rpow_of_le_add_integral {ρ : ℝ → ℝ} {s κ B : ℝ} (hs : 0 < s) (hκ : 0 ≤ κ)
    (hρc : ContinuousOn ρ (Ioi s)) (hρi : ∀ t, s < t → IntervalIntegrable ρ volume s t)
    (hρ : ∀ t, s < t → ρ t ≤ B + ∫ τ in s..t, κ / τ * ρ τ) {t : ℝ} (hst : s < t) :
    ρ t ≤ B * (t / s) ^ κ := by
  set R : ℝ → ℝ := fun u => ∫ τ in s..u, κ / τ * ρ τ with hR
  set g : ℝ → ℝ := fun u => (B + R u) * u ^ (-κ) with hg
  have hkc : ∀ u, s ≤ u → ContinuousOn (fun τ : ℝ => κ / τ) [[s, u]] := fun u hu => by
    rw [uIcc_of_le hu]
    exact continuousOn_const.div continuousOn_id fun τ hτ => (lt_of_lt_of_le hs hτ.1).ne'
  have hRi : ∀ u, s < u → IntervalIntegrable (fun τ => κ / τ * ρ τ) volume s u := fun u hu =>
    (hρi u hu).continuousOn_mul (hkc u hu.le)
  have hRc : ContinuousOn R (Icc s t) := by
    have := intervalIntegral.continuousOn_primitive_interval' (hRi t hst) left_mem_uIcc
    rwa [uIcc_of_le hst.le] at this
  have hpc : ContinuousOn (fun u : ℝ => u ^ (-κ)) (Icc s t) := fun u hu =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (lt_of_lt_of_le hs hu.1).ne')).continuousWithinAt
  have hgc : ContinuousOn g (Icc s t) := (continuousOn_const.add hRc).mul hpc
  have hderiv : ∀ u ∈ Ioo s t, HasDerivAt g
      (κ / u * ρ u * u ^ (-κ) + (B + R u) * (-κ * u ^ (-κ - 1))) u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hs hu.1
    have hc : ContinuousAt (fun τ => κ / τ * ρ τ) u :=
      (continuousAt_const.div continuousAt_id hu0.ne').mul
        (hρc.continuousAt (Ioi_mem_nhds hu.1))
    have hm : StronglyMeasurableAtFilter (fun τ => κ / τ * ρ τ) (𝓝 u) volume :=
      ((continuousOn_const.div continuousOn_id fun τ (hτ : τ ∈ Ioi s) =>
        (lt_trans hs hτ).ne').mul hρc).stronglyMeasurableAtFilter isOpen_Ioi u hu.1
    have hRu : HasDerivAt R (κ / u * ρ u) u :=
      intervalIntegral.integral_hasDerivAt_right (hRi u hu.1) hm hc
    exact (hRu.const_add B).mul (Real.hasDerivAt_rpow_const (Or.inl hu0.ne'))
  have hanti : AntitoneOn g (Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t) hgc ?_ ?_
    · rw [interior_Icc]
      exact fun u hu => (hderiv u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro u hu
      rw [(hderiv u hu).deriv]
      have hu0 : 0 < u := lt_trans hs hu.1
      have hle := hρ u hu.1
      have hRu : R u = ∫ τ in s..u, κ / τ * ρ τ := rfl
      rw [Real.rpow_sub_one hu0.ne']
      have hp : 0 < u ^ (-κ) := Real.rpow_pos_of_pos hu0 _
      have e : κ / u * ρ u * u ^ (-κ) + (B + R u) * (-κ * (u ^ (-κ) / u)) =
          κ * u ^ (-κ) / u * (ρ u - (B + R u)) := by ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (mul_nonneg hκ hp.le) hu0.le)
        (by linarith)
  have h1 : g t ≤ g s := hanti ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst.le
  have hgs : g s = B * s ^ (-κ) := by
    simp only [hg, hR, intervalIntegral.integral_same, add_zero]
  have ht0 : 0 < t := lt_trans hs hst
  have hle := hρ t hst
  have hRt : R t = ∫ τ in s..t, κ / τ * ρ τ := rfl
  have hpt : 0 < t ^ κ := Real.rpow_pos_of_pos ht0 κ
  have key : B + R t ≤ B * s ^ (-κ) * t ^ κ := by
    have e : B + R t = g t * t ^ κ := by
      change B + R t = (B + R t) * t ^ (-κ) * t ^ κ
      rw [mul_assoc, ← Real.rpow_add ht0, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [e]
    exact mul_le_mul_of_nonneg_right (h1.trans hgs.le) hpt.le
  have e : B * s ^ (-κ) * t ^ κ = B * (t / s) ^ κ := by
    rw [Real.div_rpow ht0.le hs.le, Real.rpow_neg hs.le]
    ring
  linarith

/-! ## The weight of Step 3 and the bracket of (8.88) -/

/-- The weight `ψ(t, x) = exp(β|x - y|²/(4t))` of Step 3 (`ψ = 1` for `β = 0`). -/
def remainderWeight (β : ℝ) (y : Vec d) (t : ℝ) (x : Vec d) : ℝ :=
  Real.exp (β * euclideanSq (x - y) / (4 * t))

theorem remainderWeight_zero (y : Vec d) (t : ℝ) (x : Vec d) : remainderWeight 0 y t x = 1 := by
  simp [remainderWeight]

/-- The bracket of (8.88): `Λ|∇ψ|²/(1 - 2ε) + ψ∂ₜψ + εψ²/t`. -/
def energyBracket (Λ ε : ℝ) (ψ : ℝ → Vec d → ℝ) (t : ℝ) (x : Vec d) : ℝ :=
  Λ * euclideanSq (gradient (ψ t) x) / (1 - 2 * ε) + ψ t x * deriv (fun τ => ψ τ x) t +
    ε * ψ t x ^ 2 / t

theorem coordinateDerivative_remainderWeight (β : ℝ) (y : Vec d) (t : ℝ) (x : Vec d)
    (i : Fin d) :
    coordinateDerivative i (remainderWeight β y t) x =
      remainderWeight β y t x * (β * (2 * (x - y) i) / (4 * t)) := by
  have e : remainderWeight β y t = fun z => Real.exp (β / (4 * t) * euclideanSq (z - y)) := by
    funext z
    unfold remainderWeight
    congr 1
    ring
  have h1 : HasFDerivAt (fun z : Vec d => euclideanSq (z - y))
      ((EnergyE4.sqFDeriv (x - y)).comp (ContinuousLinearMap.id ℝ (Vec d))) x := by
    have h := (EnergyE4.hasFDerivAt_euclideanSq (x - y)).comp x ((hasFDerivAt_id x).sub_const y)
    exact h
  have h2 := (h1.const_mul (β / (4 * t))).exp
  unfold coordinateDerivative
  rw [e, h2.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, EnergyE4.sqFDeriv_unitVector, smul_eq_mul]
  ring

theorem hasDerivAt_remainderWeight_time (β : ℝ) (y x : Vec d) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun τ => remainderWeight β y τ x)
      (remainderWeight β y t x * (-(β * euclideanSq (x - y)) / (4 * t ^ 2))) t := by
  have e : (fun τ => remainderWeight β y τ x) =
      fun τ => Real.exp (β * euclideanSq (x - y) / 4 * τ⁻¹) := by
    funext τ
    unfold remainderWeight
    congr 1
    ring
  have h := ((hasDerivAt_inv ht).const_mul (β * euclideanSq (x - y) / 4)).exp
  rw [e]
  convert h using 1
  unfold remainderWeight
  rw [show β * euclideanSq (x - y) / (4 * t) = β * euclideanSq (x - y) / 4 * t⁻¹ by ring]
  ring

/-- **The bracket for the Gaussian weight** (Step 3, AKM 21072–21076, "by a direct
computation"): `[ψ] = (ψ²/t)((Λβ²/(1 - 2ε) - β)|x - y|²/(4t) + ε)`. -/
theorem energyBracket_remainderWeight (Λ ε β : ℝ) (y : Vec d) {t : ℝ} (ht : 0 < t)
    (x : Vec d) :
    energyBracket Λ ε (remainderWeight β y) t x = remainderWeight β y t x ^ 2 / t *
      ((Λ * β ^ 2 / (1 - 2 * ε) - β) * (euclideanSq (x - y) / (4 * t)) + ε) := by
  have hg : euclideanSq (gradient (remainderWeight β y t) x) =
      remainderWeight β y t x ^ 2 * β ^ 2 / (4 * t ^ 2) * euclideanSq (x - y) := by
    simp only [euclideanSq, dot, gradient, coordinateDerivative_remainderWeight, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold energyBracket
  rw [hg, (hasDerivAt_remainderWeight_time β y x ht.ne').deriv]
  ring

/-- **The bracket of Step 3 is at most `M/t`** (AKM 21070–21076; ruling E9): for `0 ≤ α`,
`0 ≤ Λ` and `0 < ε ≤ (1 - Λα)/4` (so `Λα < 1`), the coefficient of `|x - y|²/(4t)` is at most
`-α(1 - Λα)/(1 + Λα) ≤ 0`, and `[ψ] ≤ M/t` with `M = ε exp(2ε(1 + Λα)/(1 - Λα))`. -/
theorem energyBracket_remainderWeight_le {Λ α ε : ℝ} (hΛ : 0 ≤ Λ) (hα : 0 ≤ α)
    (hε0 : 0 < ε) (hε : ε ≤ (1 - Λ * α) / 4) (y : Vec d) {t : ℝ} (ht : 0 < t)
    (x : Vec d) :
    energyBracket Λ ε (remainderWeight α y) t x ≤
      ε * Real.exp (2 * ε * (1 + Λ * α) / (1 - Λ * α)) / t := by
  rw [energyBracket_remainderWeight Λ ε α y ht x]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = euclideanSq (x - y) / (4 * t) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by
    rw [hu]
    exact div_nonneg (EnergyE4.euclideanSq_nonneg' _) (by linarith)
  have hψ : remainderWeight α y t x ^ 2 = Real.exp (2 * α * u) := by
    unfold remainderWeight
    rw [sq, ← Real.exp_add, hu]
    congr 1
    ring
  rw [← hu, hψ, div_mul_eq_mul_div]
  refine (div_le_div_iff_of_pos_right ht).2 ?_
  -- the coefficient `c = Λα²/(1 - 2ε) - α`, with `c (1 + Λα) ≤ -α(1 - Λα)`
  have hΛα0 : 0 ≤ Λ * α := mul_nonneg hΛ hα
  set q : ℝ := 1 + Λ * α with hq
  have hq0 : 0 < q := by linarith
  have hD : q / 2 ≤ 1 - 2 * ε := by linarith
  have hD0 : 0 < 1 - 2 * ε := by linarith
  have hc1 : Λ * α ^ 2 / (1 - 2 * ε) ≤ 2 * Λ * α ^ 2 / q := by
    rw [div_le_div_iff₀ hD0 hq0]
    have h := mul_le_mul_of_nonneg_left hD (mul_nonneg hΛ (sq_nonneg α))
    nlinarith
  set c : ℝ := Λ * α ^ 2 / (1 - 2 * ε) - α with hc
  have hcq : c * q ≤ -(α * (1 - Λ * α)) := by
    have h := mul_le_mul_of_nonneg_right (sub_le_sub_right hc1 α) hq0.le
    have e : (2 * Λ * α ^ 2 / q - α) * q = 2 * Λ * α ^ 2 - α * q := by
      rw [sub_mul, div_mul_cancel₀ _ hq0.ne']
    rw [e] at h
    calc c * q ≤ 2 * Λ * α ^ 2 - α * q := h
      _ = -(α * (1 - Λ * α)) := by rw [hq]; ring
  have hc0 : c ≤ 0 := by
    have : c * q ≤ 0 := hcq.trans (neg_nonpos.2 (mul_nonneg hα (by linarith)))
    by_contra hcon
    have := mul_pos (not_le.1 hcon) hq0
    linarith
  have hE0 : 0 < Real.exp (2 * ε * q / (1 - Λ * α)) := Real.exp_pos _
  rcases le_or_gt (c * u + ε) 0 with h | h
  · have : Real.exp (2 * α * u) * (c * u + ε) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h
    linarith [mul_pos hε0 hE0]
  · -- here `α u (1 - Λα) < ε q`, so `2αu ≤ 2εq/(1 - Λα)`
    have h1 : α * (1 - Λ * α) * u ≤ ε * q := by
      have hcu : c * q * u ≤ -(α * (1 - Λ * α)) * u := mul_le_mul_of_nonneg_right hcq hu0
      nlinarith
    have h2 : 2 * α * u ≤ 2 * ε * q / (1 - Λ * α) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h3 : Real.exp (2 * α * u) ≤ Real.exp (2 * ε * q / (1 - Λ * α)) := Real.exp_le_exp.2 h2
    have h4 : c * u + ε ≤ ε := by nlinarith
    calc Real.exp (2 * α * u) * (c * u + ε) ≤ Real.exp (2 * ε * q / (1 - Λ * α)) * ε :=
          mul_le_mul h3 h4 h.le hE0.le
      _ = ε * Real.exp (2 * ε * q / (1 - Λ * α)) := by ring

/-! ## The integrated energy inequality (8.88) -/

/-- The rate of the integrated (8.88): `2w²[ψ] + (4/ε)ψ²G`, with `G = |F|² + t|f|²`. -/
def energyRate (Λ ε : ℝ) (W G ψ : ℝ → Vec d → ℝ) (τ : ℝ) (x : Vec d) : ℝ :=
  2 * (W τ x ^ 2 * energyBracket Λ ε ψ τ x) + 4 / ε * (ψ τ x ^ 2 * G τ x)

/-- **The integrated (8.88)** for `W` on `(s, ∞) × ℝ^d` with `W(s, ·) = 0` and the weight `ψ`
(AKM 20983–20994, twice (8.88) integrated over `ℝ^d × (s, t)`; the divergence integrates to `0`
and `(ε/2)ψ²a∇w·∇w ≥ 0` is dropped), with the existence of every integral:
`∫ W(t)²ψ(t)² ≤ ∫_s^t ∫ (2W²[ψ] + (4/ε)ψ²G)`. -/
def IsIntegratedRemainderEnergy (Λ ε : ℝ) (W G ψ : ℝ → Vec d → ℝ) (s : ℝ) : Prop :=
  ∀ t : ℝ, s < t →
    MemLp (fun x => W t x * ψ t x) 2 volume ∧
    Integrable (fun x => W t x ^ 2 * energyBracket Λ ε ψ t x) ∧
    Integrable (fun x => ψ t x ^ 2 * G t x) ∧
    IntervalIntegrable (fun τ => ∫ x, energyRate Λ ε W G ψ τ x) volume s t ∧
    ∫ x, (W t x * ψ t x) ^ 2 ≤ ∫ τ in s..t, ∫ x, energyRate Λ ε W G ψ τ x

private theorem integrable_sq_of_energy_zero {Λ ε s : ℝ} {W G : ℝ → Vec d → ℝ} {y : Vec d}
    (hE : IsIntegratedRemainderEnergy Λ ε W G (remainderWeight 0 y) s) {τ : ℝ} (hτ : s < τ) :
    Integrable (fun x => W τ x ^ 2) := by
  have h := (hE τ hτ).1.integrable_sq
  simpa [remainderWeight_zero] using h

/-! ## Step 2: the diagonal estimate (8.89) -/

/-- **Step 2 of Lemma 8.25**, (8.89) squared (AKM 21033–21067): with `ψ = 1` in the integrated
(8.88), `∫ G(τ) ≤ A τ^{-d/2-1-θ}` (from (8.84)) and Grönwall's inequality,
`∫ W(t)² ≤ (4/ε) A (s^{-p}/p) (t/s)^{2ε}` with `p = d/2 + θ`. -/
theorem remainder_sq_integral_le {Λ ε θ A s : ℝ} (hε0 : 0 < ε) (hθ : 0 < θ) (hA : 0 ≤ A)
    (hs : 0 < s) {W G : ℝ → Vec d → ℝ} {y : Vec d}
    (hGA : ∀ τ, s < τ → ∫ x, G τ x ≤ A * τ ^ (-(d : ℝ) / 2 - 1 - θ))
    (hρc : ContinuousOn (fun τ => ∫ x, W τ x ^ 2) (Ioi s))
    (hρi : ∀ t, s < t → IntervalIntegrable (fun τ => ∫ x, W τ x ^ 2) volume s t)
    (hE : IsIntegratedRemainderEnergy Λ ε W G (remainderWeight 0 y) s) {t : ℝ} (hst : s < t) :
    ∫ x, W t x ^ 2 ≤
      4 / ε * A * (s ^ (-((d : ℝ) / 2 + θ)) / ((d : ℝ) / 2 + θ)) * (t / s) ^ (2 * ε) := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (d : ℝ) / 2 + θ := ⟨_, rfl⟩
  rw [← hp]
  have hp0 : 0 < p := by
    have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    rw [hp]
    linarith
  have er : (-(d : ℝ) / 2 - 1 - θ) = -p - 1 := by rw [hp]; ring
  rw [er] at hGA
  have h4 : 0 ≤ 4 / ε * A := mul_nonneg (div_nonneg (by norm_num) hε0.le) hA
  -- the rate at `ψ = 1`
  have hrate : ∀ τ, s < τ → ∫ x, energyRate Λ ε W G (remainderWeight 0 y) τ x =
      2 * ε / τ * (∫ x, W τ x ^ 2) + 4 / ε * ∫ x, G τ x := by
    intro τ hτ
    have hτ0 : 0 < τ := lt_trans hs hτ
    have hW := integrable_sq_of_energy_zero hE hτ
    have hG : Integrable (fun x => G τ x) := by
      simpa [remainderWeight_zero] using (hE τ hτ).2.2.1
    have e : (fun x => energyRate Λ ε W G (remainderWeight 0 y) τ x) =
        fun x => 2 * ε / τ * W τ x ^ 2 + 4 / ε * G τ x := by
      funext x
      simp only [energyRate, energyBracket_remainderWeight Λ ε 0 y hτ0 x, remainderWeight_zero]
      ring
    rw [e, integral_add (hW.const_mul _) (hG.const_mul _), integral_const_mul,
      integral_const_mul]
  have key : ∀ t', s < t' → ∫ x, W t' x ^ 2 ≤
      4 / ε * A * (s ^ (-p) / p) + ∫ τ in s..t', 2 * ε / τ * ∫ x, W τ x ^ 2 := by
    intro t' hst'
    obtain ⟨-, -, -, hII, hle⟩ := hE t' hst'
    simp only [remainderWeight_zero, mul_one] at hle
    have hI1 : IntervalIntegrable (fun τ => 2 * ε / τ * ∫ x, W τ x ^ 2) volume s t' := by
      refine (hρi t' hst').continuousOn_mul ?_
      rw [uIcc_of_le hst'.le]
      exact continuousOn_const.div continuousOn_id fun τ hτ => (lt_of_lt_of_le hs hτ.1).ne'
    have hI2 : IntervalIntegrable (fun τ => 4 / ε * (A * τ ^ (-p - 1))) volume s t' :=
      ((intervalIntegrable_rpow_l825 hs hst'.le).const_mul A).const_mul _
    have h1 : ∫ τ in s..t', ∫ x, energyRate Λ ε W G (remainderWeight 0 y) τ x ≤
        ∫ τ in s..t', (2 * ε / τ * ∫ x, W τ x ^ 2) + 4 / ε * (A * τ ^ (-p - 1)) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hst'.le hII (hI1.add hI2)
        fun τ hτ => ?_
      rw [hrate τ hτ.1]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hGA τ hτ.1)
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hε0.le)) _
    rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (integral_rpow_neg_sub_one_le hs hst'.le hp0) h4
    have e : 4 / ε * (A * ∫ τ in s..t', τ ^ (-p - 1)) =
        4 / ε * A * ∫ τ in s..t', τ ^ (-p - 1) := by ring
    linarith
  exact le_mul_div_rpow_of_le_add_integral (ρ := fun τ => ∫ x, W τ x ^ 2) hs (by linarith) hρc
    hρi key hst

/-! ## Step 3: the off-diagonal estimate -/

/-- **Step 3 of Lemma 8.25** (AKM 21068–21117): with the Gaussian weight `ψ` in the integrated
(8.88), the bracket bound `[ψ] ≤ M/τ`, (8.89) in the form `∫ W(τ)² ≤ B (τ/s)^{2ε}` and (8.84) in
the form `∫ ψ²G ≤ A τ^{-d/2-1-θ}`,
`∫ W(t)²ψ(t)² ≤ 2MB (t/s)^{2ε}/(2ε) + (4/ε) A s^{-p}/p`. -/
theorem remainder_weighted_sq_integral_le {Λ α ε θ A B s : ℝ} (hΛ : 0 ≤ Λ) (hα : 0 ≤ α)
    (hε0 : 0 < ε) (hε : ε ≤ (1 - Λ * α) / 4) (hθ : 0 < θ) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hs : 0 < s) {W G : ℝ → Vec d → ℝ} {y : Vec d}
    (hW : ∀ τ, s < τ → Integrable (fun x => W τ x ^ 2))
    (hρ : ∀ τ, s < τ → ∫ x, W τ x ^ 2 ≤ B * (τ / s) ^ (2 * ε))
    (hGA : ∀ τ, s < τ →
      ∫ x, remainderWeight α y τ x ^ 2 * G τ x ≤ A * τ ^ (-(d : ℝ) / 2 - 1 - θ))
    (hE : IsIntegratedRemainderEnergy Λ ε W G (remainderWeight α y) s) {t : ℝ} (hst : s < t) :
    ∫ x, (W t x * remainderWeight α y t x) ^ 2 ≤
      2 * (ε * Real.exp (2 * ε * (1 + Λ * α) / (1 - Λ * α))) * B *
          ((t / s) ^ (2 * ε) / (2 * ε)) +
        4 / ε * A * (s ^ (-((d : ℝ) / 2 + θ)) / ((d : ℝ) / 2 + θ)) := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (d : ℝ) / 2 + θ := ⟨_, rfl⟩
  rw [← hp]
  have hp0 : 0 < p := by
    have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    rw [hp]
    linarith
  have er : (-(d : ℝ) / 2 - 1 - θ) = -p - 1 := by rw [hp]; ring
  rw [er] at hGA
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ε * Real.exp (2 * ε * (1 + Λ * α) / (1 - Λ * α)) := ⟨_, rfl⟩
  rw [← hM]
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg hε0.le (Real.exp_pos _).le
  have hκ : 0 < 2 * ε := by linarith
  have h4 : 0 ≤ 4 / ε := div_nonneg (by norm_num) hε0.le
  -- the rate
  have hrate : ∀ τ, s < τ → ∫ x, energyRate Λ ε W G (remainderWeight α y) τ x ≤
      2 * M * B * ((τ / s) ^ (2 * ε) / τ) + 4 / ε * A * τ ^ (-p - 1) := by
    intro τ hτ
    have hτ0 : 0 < τ := lt_trans hs hτ
    obtain ⟨-, h1, h2, -, -⟩ := hE τ hτ
    have hI1 : ∫ x, W τ x ^ 2 * energyBracket Λ ε (remainderWeight α y) τ x ≤
        M / τ * ∫ x, W τ x ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono h1 ((hW τ hτ).const_mul _) fun x => ?_
      have hb := energyBracket_remainderWeight_le hΛ hα hε0 hε y hτ0 x
      rw [← hM] at hb
      calc W τ x ^ 2 * energyBracket Λ ε (remainderWeight α y) τ x ≤ W τ x ^ 2 * (M / τ) :=
            mul_le_mul_of_nonneg_left hb (sq_nonneg _)
        _ = M / τ * W τ x ^ 2 := by ring
    have hMτ : 0 ≤ M / τ := div_nonneg hM0 hτ0.le
    have hI1' := mul_le_mul_of_nonneg_left (hρ τ hτ) hMτ
    have hI2 := mul_le_mul_of_nonneg_left (hGA τ hτ) h4
    have e : ∫ x, energyRate Λ ε W G (remainderWeight α y) τ x =
        2 * (∫ x, W τ x ^ 2 * energyBracket Λ ε (remainderWeight α y) τ x) +
          4 / ε * ∫ x, remainderWeight α y τ x ^ 2 * G τ x := by
      simp only [energyRate]
      rw [integral_add (h1.const_mul 2) (h2.const_mul _), integral_const_mul,
        integral_const_mul]
    have e2 : 2 * (M / τ * (B * (τ / s) ^ (2 * ε))) = 2 * M * B * ((τ / s) ^ (2 * ε) / τ) := by
      ring
    have e3 : 4 / ε * (A * τ ^ (-p - 1)) = 4 / ε * A * τ ^ (-p - 1) := by ring
    rw [e]
    linarith
  obtain ⟨-, -, -, hII, hle⟩ := hE t hst
  have hI1 : IntervalIntegrable (fun τ => 2 * M * B * ((τ / s) ^ (2 * ε) / τ)) volume s t :=
    (intervalIntegrable_div_rpow_l825 hs hst.le hκ.le).const_mul _
  have hI2 : IntervalIntegrable (fun τ => 4 / ε * A * τ ^ (-p - 1)) volume s t :=
    (intervalIntegrable_rpow_l825 hs hst.le).const_mul _
  have h1 : ∫ τ in s..t, ∫ x, energyRate Λ ε W G (remainderWeight α y) τ x ≤
      ∫ τ in s..t, (2 * M * B * ((τ / s) ^ (2 * ε) / τ) + 4 / ε * A * τ ^ (-p - 1)) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hst.le hII (hI1.add hI2)
      fun τ hτ => hrate τ hτ.1
  rw [intervalIntegral.integral_add hI1 hI2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h1
  have h2 := mul_le_mul_of_nonneg_left (integral_div_rpow_div_le hs hst.le hκ)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM0) hB)
  have h3 := mul_le_mul_of_nonneg_left (integral_rpow_neg_sub_one_le hs hst.le hp0)
    (mul_nonneg h4 hA)
  linarith

/-! ## (8.87) from the integrated (8.88) and (8.84) -/

private theorem eLpNorm_le_ofReal_of_integral_sq_le_l825 {f : Vec d → ℝ} (hf : MemLp f 2 volume)
    {B : ℝ} (hB : 0 ≤ B) (h : ∫ x, f x ^ 2 ≤ B ^ 2) : eLpNorm f 2 volume ≤ ENNReal.ofReal B := by
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), h2]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have h0 : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun x => sq_nonneg _
  calc (∫ x, f x ^ 2) ^ (2 : ℝ)⁻¹ ≤ (B ^ 2) ^ (2 : ℝ)⁻¹ :=
        Real.rpow_le_rpow h0 h (by norm_num)
    _ = B := by rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hB]

/-- **(8.87) from the integrated (8.88)** (Steps 2 and 3 of Lemma 8.25, with the monotonicity in
`ε` of ruling E9). For `Λ > 0`, `α ∈ [0, Λ⁻¹)`, `ε > 0`, `θ > 0` and `A ≥ 0` there is `C` such
that, for `W`, `G ≥ 0` with `∫ ψ_α²G(τ) ≤ A τ^{-d/2-1-θ}` for `τ > s`, `τ ↦ ∫ W(τ)²` continuous
on `(s, ∞)`, and the integrated (8.88) for every `ε' ∈ (0, 1/2)` with `ψ = 1` and `ψ = ψ_α`:
`‖W(t) ψ_α(t)‖_{L²} ≤ C s^{-d/4-θ/2} (t/s)^ε` for `t > s`.

Filled gap (ruling E9): Steps 2 and 3 are applied with `ε₁ = min ε ((1 - Λα)/4)`, and
`(t/s)^{ε₁} ≤ (t/s)^ε` for `t > s`. -/
theorem remainder_bound_of_energy {Λ α ε θ A : ℝ} (hΛ : 0 < Λ) (hα0 : 0 ≤ α) (hαΛ : α < Λ⁻¹)
    (hε0 : 0 < ε) (hθ : 0 < θ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (W G : ℝ → Vec d → ℝ) (y : Vec d) (s : ℝ), 0 < s →
      (∀ τ, s < τ → ∀ x, 0 ≤ G τ x) →
      (∀ τ, s < τ →
        ∫ x, remainderWeight α y τ x ^ 2 * G τ x ≤ A * τ ^ (-(d : ℝ) / 2 - 1 - θ)) →
      ContinuousOn (fun τ => ∫ x, W τ x ^ 2) (Ioi s) →
      (∀ t, s < t → IntervalIntegrable (fun τ => ∫ x, W τ x ^ 2) volume s t) →
      (∀ ε', 0 < ε' → ε' < 1 / 2 →
        IsIntegratedRemainderEnergy Λ ε' W G (remainderWeight 0 y) s ∧
          IsIntegratedRemainderEnergy Λ ε' W G (remainderWeight α y) s) →
      ∀ t, s < t → MemLp (fun x => W t x * remainderWeight α y t x) 2 volume ∧
        eLpNorm (fun x => W t x * remainderWeight α y t x) 2 volume ≤
          ENNReal.ofReal (C * s ^ (-(d : ℝ) / 4 - θ / 2) * (t / s) ^ ε) := by
  have hΛα : Λ * α < 1 := by
    have := mul_lt_mul_of_pos_left hαΛ hΛ
    rwa [mul_inv_cancel₀ hΛ.ne'] at this
  have hΛα0 : 0 ≤ Λ * α := mul_nonneg hΛ.le hα0
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = min ε ((1 - Λ * α) / 4) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by
    rw [hε₁]
    exact lt_min hε0 (by linarith)
  have hε₁ε : ε₁ ≤ ε := by
    rw [hε₁]
    exact min_le_left _ _
  have hε₁e : ε₁ ≤ (1 - Λ * α) / 4 := by
    rw [hε₁]
    exact min_le_right _ _
  have hε₁h : ε₁ < 1 / 2 := by linarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (d : ℝ) / 2 + θ := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    have : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    rw [hp]
    linarith
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ε₁ * Real.exp (2 * ε₁ * (1 + Λ * α) / (1 - Λ * α)) :=
    ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact mul_nonneg hε₁0.le (Real.exp_pos _).le
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = 4 / ε₁ * A / p := ⟨_, rfl⟩
  have hB₀0 : 0 ≤ B₀ := by
    rw [hB₀]
    exact div_nonneg (mul_nonneg (div_nonneg (by norm_num) hε₁0.le) hA) hp0.le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = B₀ * (M / ε₁ + 1) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    exact mul_nonneg hB₀0 (by have := div_nonneg hM0 hε₁0.le; linarith)
  refine ⟨Real.sqrt K + 1, by positivity, ?_⟩
  intro W G y s hs hG hGA hρc hρi hE t hst
  obtain ⟨hE0, hEα⟩ := hE ε₁ hε₁0 hε₁h
  have hW : ∀ τ, s < τ → Integrable (fun x => W τ x ^ 2) := fun τ hτ =>
    integrable_sq_of_energy_zero hE0 hτ
  -- (8.84) without the weight: `ψ_α ≥ 1`
  have hG0 : ∀ τ, s < τ → ∫ x, G τ x ≤ A * τ ^ (-(d : ℝ) / 2 - 1 - θ) := by
    intro τ hτ
    have hτ0 : 0 < τ := lt_trans hs hτ
    have hint0 : Integrable (fun x => G τ x) := by
      simpa [remainderWeight_zero] using (hE0 τ hτ).2.2.1
    refine le_trans (integral_mono hint0 (hEα τ hτ).2.2.1 fun x => ?_) (hGA τ hτ)
    have h1 : 1 ≤ remainderWeight α y τ x ^ 2 := by
      refine one_le_pow₀ (Real.one_le_exp ?_)
      exact div_nonneg (mul_nonneg hα0 (EnergyE4.euclideanSq_nonneg' _)) (by linarith)
    exact le_mul_of_one_le_left (hG τ hτ x) h1
  -- Step 2
  have hρ : ∀ τ, s < τ → ∫ x, W τ x ^ 2 ≤ B₀ * s ^ (-p) * (τ / s) ^ (2 * ε₁) := by
    intro τ hτ
    have h := remainder_sq_integral_le (Λ := Λ) hε₁0 hθ hA hs hG0 hρc hρi hE0 hτ
    rw [← hp] at h
    have e : 4 / ε₁ * A * (s ^ (-p) / p) = B₀ * s ^ (-p) := by
      rw [hB₀]
      ring
    rwa [e] at h
  -- Step 3
  have hS : 0 ≤ s ^ (-p) := Real.rpow_nonneg hs.le _
  have h3 := remainder_weighted_sq_integral_le hΛ.le hα0 hε₁0 hε₁e hθ hA
    (mul_nonneg hB₀0 hS) hs hW hρ hGA hEα hst
  rw [← hp, ← hM] at h3
  have hts : 1 ≤ t / s := (one_le_div hs).2 hst.le
  have hT : 1 ≤ (t / s) ^ (2 * ε₁) := Real.one_le_rpow hts (by linarith)
  have hbound : ∫ x, (W t x * remainderWeight α y t x) ^ 2 ≤
      K * s ^ (-p) * (t / s) ^ (2 * ε₁) := by
    have e : 2 * M * (B₀ * s ^ (-p)) * ((t / s) ^ (2 * ε₁) / (2 * ε₁)) +
        4 / ε₁ * A * (s ^ (-p) / p) =
          M * B₀ * s ^ (-p) * (t / s) ^ (2 * ε₁) / ε₁ + B₀ * s ^ (-p) := by
      rw [hB₀]
      ring
    have h5 := mul_le_mul_of_nonneg_left hT (mul_nonneg hB₀0 hS)
    have e2 : K * s ^ (-p) * (t / s) ^ (2 * ε₁) =
        M * B₀ * s ^ (-p) * (t / s) ^ (2 * ε₁) / ε₁ + B₀ * s ^ (-p) * (t / s) ^ (2 * ε₁) := by
      rw [hK]
      ring
    linarith
  refine ⟨(hEα t hst).1, ?_⟩
  set C : ℝ := Real.sqrt K + 1 with hC
  have hC0 : 0 ≤ C := by
    rw [hC]
    positivity
  have hKC : K ≤ C ^ 2 := by
    have h := Real.sq_sqrt hK0
    have hs0 := Real.sqrt_nonneg K
    rw [hC]
    nlinarith
  have hts0 : 0 < t / s := lt_of_lt_of_le one_pos hts
  have hTT : (t / s) ^ (2 * ε₁) ≤ (t / s) ^ (2 * ε) :=
    Real.rpow_le_rpow_of_exponent_le hts (by linarith)
  have hsq1 : (s ^ (-(d : ℝ) / 4 - θ / 2)) ^ 2 = s ^ (-p) := by
    rw [sq, ← Real.rpow_add hs, hp]
    congr 1
    ring
  have hsq2 : ((t / s) ^ ε) ^ 2 = (t / s) ^ (2 * ε) := by
    rw [sq, ← Real.rpow_add hts0]
    congr 1
    ring
  refine eLpNorm_le_ofReal_of_integral_sq_le_l825 (hEα t hst).1
    (mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hs.le _)) (Real.rpow_nonneg hts0.le _)) ?_
  rw [mul_pow, mul_pow, hsq1, hsq2]
  refine hbound.trans ?_
  have hT0 : 0 ≤ (t / s) ^ (2 * ε₁) := Real.rpow_nonneg hts0.le _
  exact mul_le_mul (mul_le_mul_of_nonneg_right hKC hS) hTT hT0
    (mul_nonneg (sq_nonneg _) hS)

/-! ## The specialization to `w = H - Q - v` -/

/-- `G = |F|² + t|f|²`, the source term of (8.88), with `F`, `f` of Lemma 8.24. -/
def greenSourceEnergy {Λ : ℝ} (a : CoefficientField d Λ) (aBar : Mat d)
    (φ : Vec d → Vec d → ℝ) (S : Vec d → Vec d → Mat d) (y : Vec d) (t : ℝ) (x : Vec d) : ℝ :=
  euclideanSq (greenExpansionFlux a aBar φ S t x y) + t * greenExpansionSource aBar φ t x y ^ 2

theorem greenSourceEnergy_nonneg {Λ : ℝ} (a : CoefficientField d Λ) (aBar : Mat d)
    (φ : Vec d → Vec d → ℝ) (S : Vec d → Vec d → Mat d) (y : Vec d) {t : ℝ} (ht : 0 ≤ t)
    (x : Vec d) : 0 ≤ greenSourceEnergy a aBar φ S y t x :=
  add_nonneg (EnergyE4.euclideanSq_nonneg' _) (mul_nonneg ht (sq_nonneg _))

private theorem sq_mul_add_le_l825 {w S t f : ℝ} (hS : 0 ≤ S) (ht : 0 ≤ t) :
    w ^ 2 * (S + t * f ^ 2) ≤ ((Real.sqrt S + Real.sqrt t * |f|) * w) ^ 2 := by
  have h2 : t * f ^ 2 = (Real.sqrt t * |f|) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht, sq_abs]
  have h3 : 0 ≤ Real.sqrt S * (Real.sqrt t * |f|) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  have h4 : Real.sqrt S ^ 2 * w ^ 2 = S * w ^ 2 := by rw [Real.sq_sqrt hS]
  rw [h2]
  nlinarith [mul_nonneg h3 (sq_nonneg w)]

/-- **(8.84) as used in Steps 2 and 3**: `ψ_α² (|F|² + t|f|²) ≤ ((|F| + t^{1/2}|f|) ψ_α)²`, so the
`L²` bound of (8.84) bounds `∫ ψ_α²G`. -/
theorem integral_weight_sq_mul_greenSourceEnergy_le {Λ : ℝ} {a : CoefficientField d Λ}
    {aBar : Mat d} {φ : Vec d → Vec d → ℝ} {S : Vec d → Vec d → Mat d} {y : Vec d} {α t c : ℝ}
    (ht : 0 < t) (hc : 0 ≤ c)
    (hint : Integrable (fun x => remainderWeight α y t x ^ 2 * greenSourceEnergy a aBar φ S y t x))
    (hm : MemLp (fun x => (euclideanNorm (greenExpansionFlux a aBar φ S t x y) +
        Real.sqrt t * |greenExpansionSource aBar φ t x y|) *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume)
    (hb : eLpNorm (fun x => (euclideanNorm (greenExpansionFlux a aBar φ S t x y) +
        Real.sqrt t * |greenExpansionSource aBar φ t x y|) *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ^ 2 ≤ ENNReal.ofReal c) :
    ∫ x, remainderWeight α y t x ^ 2 * greenSourceEnergy a aBar φ S y t x ≤ c := by
  set g : Vec d → ℝ := fun x => (euclideanNorm (greenExpansionFlux a aBar φ S t x y) +
    Real.sqrt t * |greenExpansionSource aBar φ t x y|) *
      Real.exp (α * euclideanSq (x - y) / (4 * t)) with hg
  have hI : ∫ x, g x ^ 2 ≤ c := by
    have e : eLpNorm g 2 volume = ENNReal.ofReal (Real.sqrt (∫ x, g x ^ 2)) := by
      rw [hm.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
      congr 1
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
      rw [Real.sqrt_eq_rpow, one_div]
    have h0 : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun x => sq_nonneg _
    rw [e, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h0,
      ENNReal.ofReal_le_ofReal_iff hc] at hb
    exact hb
  refine le_trans (integral_mono hint hm.integrable_sq fun x => ?_) hI
  simp only [hg, remainderWeight, greenSourceEnergy]
  exact sq_mul_add_le_l825 (EnergyE4.euclideanSq_nonneg' _) ht.le

/-- **Lemma 8.25, (8.87), from (8.84) and the integrated (8.88)** (AKM 20973–21117). For
`θ > 0`, `α ∈ [0, Λ⁻¹)`, `ε > 0` and the constant `C₈₄ > 0` of (8.84) there is `C` such that,
for `a`, `aBar`, `cd`, `P`, `y`, a scale `X ≥ 1` above which (8.84) holds with `C₈₄` (the second
part of `lemma_8_24_statement`), `s ≥ X²`, if `w = greenExpansionRemainder` satisfies the
integrated (8.88) on `(s, ∞) × ℝ^d` (`ψ = 1` and `ψ = exp(α|· - y|²/(4t))`, every
`ε' ∈ (0, 1/2)`) and `t ↦ ‖w(t)‖²_{L²}` is continuous on `(s, ∞)`, then for `t > s`
`‖w(t, ·, s, y) exp(α|· - y|²/(4t))‖_{L²} ≤ C s^{-d/4-θ/2} (t/s)^ε`.

The hypotheses on `w` are the next step (module `Lemma825Energy`: the weak equation (8.86) and the
energy inequality (8.88) on `ℝ^d`); (8.84) is task G7. -/
theorem lemma_8_25_of_energy {Λ θ α ε C₈₄ : ℝ} (hθ : 0 < θ) (hα0 : 0 ≤ α) (hαΛ : α < Λ⁻¹)
    (hε0 : 0 < ε) (hC₈₄ : 0 < C₈₄) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d) (cd : CorrectorData a aBar)
      (P : ℝ → Vec d → Vec d → ℝ) (y : Vec d) (X : ℝ), 1 ≤ X →
      (∀ t : ℝ, X ^ 2 ≤ t →
        MemLp (fun x => (euclideanNorm (greenExpansionFlux a aBar cd.φ cd.S t x y) +
            Real.sqrt t * |greenExpansionSource aBar cd.φ t x y|) *
              Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ∧
        eLpNorm (fun x => (euclideanNorm (greenExpansionFlux a aBar cd.φ cd.S t x y) +
            Real.sqrt t * |greenExpansionSource aBar cd.φ t x y|) *
              Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ^ 2 ≤
          ENNReal.ofReal (C₈₄ * t ^ (-(d : ℝ) / 2 - 1 - θ))) →
      ∀ s : ℝ, X ^ 2 ≤ s →
      ContinuousOn (fun τ => ∫ x, greenExpansionRemainder aBar cd.φ P τ x s y ^ 2) (Ioi s) →
      (∀ t, s < t → IntervalIntegrable
        (fun τ => ∫ x, greenExpansionRemainder aBar cd.φ P τ x s y ^ 2) volume s t) →
      (∀ ε', 0 < ε' → ε' < 1 / 2 →
        IsIntegratedRemainderEnergy Λ ε' (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
            (greenSourceEnergy a aBar cd.φ cd.S y) (remainderWeight 0 y) s ∧
          IsIntegratedRemainderEnergy Λ ε'
            (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
            (greenSourceEnergy a aBar cd.φ cd.S y) (remainderWeight α y) s) →
      ∀ t : ℝ, s < t →
        MemLp (fun x => greenExpansionRemainder aBar cd.φ P t x s y *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ∧
        eLpNorm (fun x => greenExpansionRemainder aBar cd.φ P t x s y *
            Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ≤
          ENNReal.ofReal (C * s ^ (-(d : ℝ) / 4 - θ / 2) * (t / s) ^ ε) := by
  have hΛ : 0 < Λ := inv_pos.1 (lt_of_le_of_lt hα0 hαΛ)
  obtain ⟨C, hC0, hC⟩ := remainder_bound_of_energy (d := d) hΛ hα0 hαΛ hε0 hθ hC₈₄.le
  refine ⟨C, hC0, ?_⟩
  intro a aBar cd P y X hX h84 s hXs hρc hρi hE t hst
  have hs : 0 < s := lt_of_lt_of_le (pow_pos (by linarith) 2) hXs
  refine hC (fun τ x => greenExpansionRemainder aBar cd.φ P τ x s y)
    (greenSourceEnergy a aBar cd.φ cd.S y) y s hs
    (fun τ hτ x => greenSourceEnergy_nonneg a aBar cd.φ cd.S y (lt_trans hs hτ).le x)
    (fun τ hτ => ?_) hρc hρi hE t hst
  have hτ0 : 0 < τ := lt_trans hs hτ
  obtain ⟨hm, hb⟩ := h84 τ (le_of_lt (lt_of_le_of_lt hXs hτ))
  exact integral_weight_sq_mul_greenSourceEnergy_le hτ0
    (mul_nonneg hC₈₄.le (Real.rpow_nonneg hτ0.le _))
    ((hE (1 / 4) (by norm_num) (by norm_num)).2 τ hτ).2.2.1 hm hb

/-! ## The first conjuncts of `lemma_8_25_statement` -/

private theorem euclideanNorm_unitVector_l825 (k : Fin d) :
    euclideanNorm (unitVector k) = 1 := by
  have h : euclideanSq (unitVector k : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [euclideanNorm, h, Real.sqrt_one]

/-- **The heat averages and the integrands of `Q` and `v`** (the first two conjuncts of
`lemma_8_25_statement`): `φ_{e_k}` has heat averages at `y` at the times `s` and `t` ((8.82),
`hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le`), the integrand of `Q` is integrable
(`integrable_homogenizedHeatKernel_mul_green`) and so is the integrand of `v` (Lemma 8.23). -/
theorem lemma_8_25_heatAverage_integrable {Λ θ α K : ℝ} {CA : ℝ → ℝ} (hd : 2 ≤ d) (hθ0 : 0 < θ)
    (hθ1 : θ ≤ 1) (hα0 : 0 ≤ α) (hαΛ : α < Λ⁻¹) {a : CoefficientField d Λ} {aBar : Mat d}
    (hsymm : aBar.transpose = aBar)
    (haBar : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (cd : CorrectorData a aBar) {P : ℝ → Vec d → Vec d → ℝ} {DP DyP : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DP DyP) (hsg : HasGreenSemigroupProperty P)
    (hNA : IsNashAronsonBounded Λ P CA) {y : Vec d} {X : ℝ} (hX : 1 ≤ X)
    (hosc : CorrectorOscillationAbove cd.φ y X θ K) {s t : ℝ} (hXs : X ^ 2 ≤ s) (hst : s < t) :
    (∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) s y ∧
        HasHeatAverage (cd.φ (unitVector k)) t y) ∧
      ∀ x : Vec d, Integrable (fun z => homogenizedHeatKernel aBar s (z - y) * P (t - s) x z) ∧
        ∀ k : Fin d, Integrable (fun z =>
          (cd.φ (unitVector k) z - heatKernelConvolution s (cd.φ (unitVector k)) y) *
            coordinateDerivative k (homogenizedHeatKernel aBar s) (z - y) * P (t - s) x z) := by
  have hs : 0 < s := lt_of_lt_of_le (pow_pos (by linarith) 2) hXs
  have ht : 0 < t := lt_trans hs hst
  have hsqrt : ∀ r : ℝ, X ^ 2 ≤ r → X ≤ Real.sqrt r := fun r hr => by
    have := Real.sqrt_le_sqrt hr
    rwa [Real.sqrt_sq (by linarith)] at this
  have hfam : IsCoordinateCorrectorFamily a cd.φ cd.Dφ := fun k =>
    ⟨cd.corrector_h1 _ (euclideanNorm_unitVector_l825 k),
      cd.corrector_divergence _ (euclideanNorm_unitVector_l825 k)⟩
  obtain ⟨C, -, h823⟩ := lemma_8_23 d Λ hd θ hθ0 hθ1 α hα0 hαΛ CA K
  refine ⟨fun k => ⟨(hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ0.le hosc hs
      (hsqrt s hXs) k).1, (hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ0.le hosc ht
      (hsqrt t (hXs.trans hst.le)) k).1⟩, fun x => ⟨?_, fun k => ?_⟩⟩
  · exact integrable_homogenizedHeatKernel_mul_green hsymm haBar hP hs (sub_pos.2 hst) x y
  · exact ((h823 a aBar hsymm haBar P DP DyP hP hsg hNA cd.φ cd.Dφ hfam y X hX hosc x s t hXs
      hst).1 k).2

end QSH
