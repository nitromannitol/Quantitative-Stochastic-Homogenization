import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# An iteration lemma for the Gehring estimate

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix C, Lemma C.6: if `A, ξ ≥ 0` and `ρ : [1/2, 1) → [0, ∞)` satisfies
`sup_{t ∈ [1/2, 1)} (1 - t)^ξ ρ(t) < ∞` and `ρ(s) ≤ ρ(t)/2 + (t - s)^{-ξ} A` for all
`1/2 ≤ s < t < 1`, then `ρ(1/2) ≤ C A` for a constant `C(ξ)`.

The proof follows the printed proof: with `M := sup_{t ∈ [1/2, 1)} (1 - t)^ξ ρ(t)`,
`δ := 1 - (2/3)^{1/ξ}` and `t := 1 - (1 - δ)(1 - s)`, multiplying (C.11) by `(1 - s)^ξ` gives
`(1 - s)^ξ ρ(s) ≤ (3/4) M + δ^{-ξ} A`, hence `M ≤ 4 δ^{-ξ} A` and `ρ(1/2) ≤ 2^ξ M`. At `ξ = 0` the
printed `δ` is undefined and `δ := 1/2` is taken (erratum E-C.6, see `lemma_C_6`).
-/

namespace QSH

/-- The iteration of Lemma C.6 for a given ratio `θ ∈ (0, 1)` with `θ^ξ ≥ 2/3`:
`ρ(1/2) ≤ 2^ξ · 4 (1 - θ)^{-ξ} A`. -/
theorem iteration_core {ξ θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθξ : 2 / 3 ≤ θ ^ ξ)
    (A : ℝ) (ρ : ℝ → ℝ) (hρ : ∀ t ∈ Set.Ico (1 / 2 : ℝ) 1, 0 ≤ ρ t)
    (hbdd : BddAbove ((fun t => (1 - t) ^ ξ * ρ t) '' Set.Ico (1 / 2 : ℝ) 1))
    (h : ∀ s t : ℝ, 1 / 2 ≤ s → s < t → t < 1 → ρ s ≤ 1 / 2 * ρ t + (t - s) ^ (-ξ) * A) :
    ρ (1 / 2) ≤ 2 ^ ξ * (4 * (1 - θ) ^ (-ξ)) * A := by
  have hθneg : θ ^ (-ξ) ≤ 3 / 2 := by
    rw [Real.rpow_neg hθ0.le]
    calc (θ ^ ξ)⁻¹ ≤ (2 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hθξ
      _ = 3 / 2 := by norm_num
  have hce : θ ^ ξ * θ ^ (-ξ) = 1 := by
    rw [← Real.rpow_add hθ0, add_neg_cancel, Real.rpow_zero]
  set K : ℝ := (1 - θ) ^ (-ξ) with hK
  set S := (fun t => (1 - t) ^ ξ * ρ t) '' Set.Ico (1 / 2 : ℝ) 1 with hS
  set M := sSup S with hM
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hSne : S.Nonempty := ⟨_, Set.mem_image_of_mem _ hhalf⟩
  have hle : ∀ t ∈ Set.Ico (1 / 2 : ℝ) 1, (1 - t) ^ ξ * ρ t ≤ M :=
    fun t ht => le_csSup hbdd (Set.mem_image_of_mem _ ht)
  have hM0 : 0 ≤ M :=
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hρ _ hhalf)).trans (hle _ hhalf)
  have key : ∀ s ∈ Set.Ico (1 / 2 : ℝ) 1, (1 - s) ^ ξ * ρ s ≤ 3 / 4 * M + K * A := by
    intro s ⟨hs1, hs2⟩
    set t : ℝ := 1 - θ * (1 - s) with htdef
    have h1s : 0 < 1 - s := by linarith
    have ht1 : 1 - t = θ * (1 - s) := by rw [htdef]; ring
    have hts : t - s = (1 - θ) * (1 - s) := by rw [htdef]; ring
    have hst : s < t := by nlinarith
    have ht : t < 1 := by nlinarith
    have hρst := h s t hs1 hst ht
    have hMt := hle t ⟨hs1.trans hst.le, ht⟩
    have hρt : 0 ≤ ρ t := hρ t ⟨hs1.trans hst.le, ht⟩
    have e1 : (1 - t) ^ ξ = θ ^ ξ * (1 - s) ^ ξ := by
      rw [ht1, Real.mul_rpow hθ0.le h1s.le]
    have e2 : (t - s) ^ (-ξ) = K * (1 - s) ^ (-ξ) := by
      rw [hts, Real.mul_rpow (by linarith) h1s.le]
    have hab : (1 - s) ^ ξ * (1 - s) ^ (-ξ) = 1 := by
      rw [← Real.rpow_add h1s, add_neg_cancel, Real.rpow_zero]
    have heq : (1 - s) ^ ξ * (1 / 2 * ρ t + (t - s) ^ (-ξ) * A) =
        1 / 2 * (θ ^ (-ξ) * ((1 - t) ^ ξ * ρ t)) + K * A := by
      rw [e1, e2]
      linear_combination (-(1 / 2) * (1 - s) ^ ξ * ρ t) * hce + (K * A) * hab
    have hX0 : 0 ≤ (1 - t) ^ ξ * ρ t := mul_nonneg (Real.rpow_nonneg (by linarith) _) hρt
    calc (1 - s) ^ ξ * ρ s ≤ (1 - s) ^ ξ * (1 / 2 * ρ t + (t - s) ^ (-ξ) * A) :=
          mul_le_mul_of_nonneg_left hρst (Real.rpow_nonneg h1s.le _)
      _ = 1 / 2 * (θ ^ (-ξ) * ((1 - t) ^ ξ * ρ t)) + K * A := heq
      _ ≤ 1 / 2 * (3 / 2 * M) + K * A := by
          have := mul_le_mul hθneg hMt hX0 (by norm_num)
          linarith
      _ = 3 / 4 * M + K * A := by ring
  have hMle : M ≤ 3 / 4 * M + K * A := csSup_le hSne (by
    rintro y ⟨s, hs, rfl⟩
    exact key s hs)
  have hM4 : M ≤ 4 * K * A := by linarith
  have hρhalf : (1 - 1 / 2 : ℝ) ^ ξ * ρ (1 / 2) ≤ M := hle _ hhalf
  have h2 : (2 : ℝ) ^ ξ * (1 - 1 / 2 : ℝ) ^ ξ = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h2pos : 0 ≤ (2 : ℝ) ^ ξ := Real.rpow_nonneg (by norm_num) _
  calc ρ (1 / 2) = (2 : ℝ) ^ ξ * ((1 - 1 / 2 : ℝ) ^ ξ * ρ (1 / 2)) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ 2 ^ ξ * M := mul_le_mul_of_nonneg_left hρhalf h2pos
    _ ≤ 2 ^ ξ * (4 * K * A) := mul_le_mul_of_nonneg_left hM4 h2pos
    _ = 2 ^ ξ * (4 * K) * A := by ring


/-- The `δ` of the printed proof: `1 - (2/3)^{1/ξ}` for `ξ > 0`, and `1/2` otherwise
(erratum E-C.6 at `ξ = 0`). -/
private noncomputable def iterationDelta (ξ : ℝ) : ℝ :=
  if 0 < ξ then 1 - (2 / 3 : ℝ) ^ (1 / ξ) else 1 / 2

private theorem iterationDelta_pos (ξ : ℝ) : 0 < iterationDelta ξ := by
  unfold iterationDelta
  split_ifs with h
  · have := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) (one_div_pos.2 h)
    linarith
  · norm_num

private theorem iterationDelta_lt_one (ξ : ℝ) : iterationDelta ξ < 1 := by
  unfold iterationDelta
  split_ifs with h
  · have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3) (1 / ξ)
    linarith
  · norm_num

/-- `(1 - δ)^ξ ≥ 2/3`, with equality for `ξ > 0`: the printed `½ ((1 - s)/(1 - t))^ξ = 3/4`. -/
private theorem two_thirds_le_one_sub_iterationDelta_rpow (ξ : ℝ) :
    2 / 3 ≤ (1 - iterationDelta ξ) ^ ξ := by
  unfold iterationDelta
  split_ifs with h
  · rw [sub_sub_cancel, ← Real.rpow_mul (by norm_num), one_div_mul_cancel h.ne', Real.rpow_one]
  · have : (1 : ℝ) ≤ (1 - 1 / 2) ^ ξ :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by norm_num) (by norm_num) (not_lt.1 h)
    linarith

/-- Departure from the printed proof (erratum E-C.6): the printed `δ := 1 - (2/3)^{1/ξ}` (proof of Lemma C.6) is
undefined at `ξ = 0`, which the statement allows (`A, ξ ⩾ 0`); there `δ := 1/2` is taken (then
`½ (1 - δ)^{-ξ} = ½ ≤ ¾` and `δ^{-ξ} = 1`). For `ξ > 0` the printed `δ` is used.

**Lemma C.6.** For `ξ ≥ 0` there is `C(ξ) < ∞` such that, if `A ≥ 0` and
`ρ : [1/2, 1) → [0, ∞)` has `sup_{t ∈ [1/2, 1)} (1 - t)^ξ ρ(t) < ∞` and
`ρ(s) ≤ ρ(t)/2 + (t - s)^{-ξ} A` for all `1/2 ≤ s < t < 1`, then `ρ(1/2) ≤ C A`. The book
assumes `ξ ≥ 0`; the proof below does not use it (for `ξ < 0` it also takes `δ = 1/2`). -/
theorem lemma_C_6 (ξ : ℝ) :
    ∃ C : ℝ, ∀ (A : ℝ), 0 ≤ A → ∀ ρ : ℝ → ℝ, (∀ t ∈ Set.Ico (1 / 2 : ℝ) 1, 0 ≤ ρ t) →
      BddAbove ((fun t => (1 - t) ^ ξ * ρ t) '' Set.Ico (1 / 2 : ℝ) 1) →
      (∀ s t : ℝ, 1 / 2 ≤ s → s < t → t < 1 → ρ s ≤ 1 / 2 * ρ t + (t - s) ^ (-ξ) * A) →
      ρ (1 / 2) ≤ C * A := by
  have hθ0 : 0 < 1 - iterationDelta ξ := by linarith [iterationDelta_lt_one ξ]
  have hθ1 : 1 - iterationDelta ξ < 1 := by linarith [iterationDelta_pos ξ]
  exact ⟨_, fun A _ ρ hρ hbdd h => iteration_core hθ0 hθ1
    (two_thirds_le_one_sub_iterationDelta_rpow ξ) A ρ hρ hbdd h⟩

/-- **Lemma C.6 with a constant uniform in `ξ ∈ [0, ξ₀]`**, as used in the proof of Lemma C.4,
where `ξ` depends on the integrability exponent. With the printed `δ` (and `δ = 1/2` at `ξ = 0`,
erratum E-C.6), `δ ≥ δ₀ := 1 - (2/3)^{1/ξ₀}` and `δ^{-ξ} ≤ δ₀^{-ξ₀}`. -/
theorem lemma_C_6_uniform (ξ₀ : ℝ) :
    ∃ C : ℝ, ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ξ₀ → ∀ (A : ℝ), 0 ≤ A → ∀ ρ : ℝ → ℝ,
      (∀ t ∈ Set.Ico (1 / 2 : ℝ) 1, 0 ≤ ρ t) →
      BddAbove ((fun t => (1 - t) ^ ξ * ρ t) '' Set.Ico (1 / 2 : ℝ) 1) →
      (∀ s t : ℝ, 1 / 2 ≤ s → s < t → t < 1 → ρ s ≤ 1 / 2 * ρ t + (t - s) ^ (-ξ) * A) →
      ρ (1 / 2) ≤ C * A := by
  set δ₀ : ℝ := 1 - (2 / 3 : ℝ) ^ (1 / ξ₀)
  refine ⟨2 ^ ξ₀ * (4 * δ₀ ^ (-ξ₀)), fun ξ hξ hξξ₀ A hA ρ hρ hbdd h => ?_⟩
  set δ := iterationDelta ξ
  have hδ0 : 0 < δ := iterationDelta_pos ξ
  have hθ0 : 0 < 1 - δ := by linarith [iterationDelta_lt_one ξ]
  have hθ1 : 1 - δ < 1 := by linarith
  have hc := iteration_core hθ0 hθ1 (two_thirds_le_one_sub_iterationDelta_rpow ξ) A ρ hρ hbdd h
  rw [sub_sub_cancel] at hc
  have h2 : (2 : ℝ) ^ ξ ≤ 2 ^ ξ₀ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hξξ₀
  have h3 : δ ^ (-ξ) ≤ δ₀ ^ (-ξ₀) := by
    rcases hξ.lt_or_eq with hξ | rfl
    · have hξ₀ : 0 < ξ₀ := hξ.trans_le hξξ₀
      have hδ₀1 : δ₀ < 1 := by
        have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3) (1 / ξ₀)
        simp only [δ₀]
        linarith
      have hδ₀0 : 0 < δ₀ := by
        have := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num) (one_div_pos.2 hξ₀)
        simp only [δ₀]
        linarith
      have hδδ₀ : δ₀ ≤ δ := by
        simp only [δ, δ₀, iterationDelta, hξ, ↓reduceIte]
        have : (2 / 3 : ℝ) ^ (1 / ξ) ≤ (2 / 3) ^ (1 / ξ₀) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
            (one_div_le_one_div_of_le hξ hξξ₀)
        linarith
      calc δ ^ (-ξ) ≤ δ₀ ^ (-ξ) :=
            Real.rpow_le_rpow_of_nonpos hδ₀0 hδδ₀ (by linarith)
        _ ≤ δ₀ ^ (-ξ₀) :=
            Real.rpow_le_rpow_of_exponent_ge hδ₀0 hδ₀1.le (by linarith)
    · rw [neg_zero, Real.rpow_zero]
      by_cases hξ₀ : ξ₀ = 0
      · rw [hξ₀, neg_zero, Real.rpow_zero]
      · have hξ₀' : 0 < ξ₀ := lt_of_le_of_ne hξξ₀ (Ne.symm hξ₀)
        have hδ₀0 : 0 < δ₀ := by
          have := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num)
            (one_div_pos.2 hξ₀')
          simp only [δ₀]
          linarith
        have hδ₀1 : δ₀ ≤ 1 := by
          have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2 / 3) (1 / ξ₀)
          simp only [δ₀]
          linarith
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ₀0 hδ₀1 (by linarith)
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ hA)
  exact mul_le_mul h2 (by linarith) (mul_nonneg (by norm_num) (Real.rpow_nonneg hδ0.le _))
    (Real.rpow_nonneg (by norm_num) _)

end QSH
