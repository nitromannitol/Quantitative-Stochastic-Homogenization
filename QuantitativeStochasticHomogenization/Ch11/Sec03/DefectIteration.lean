import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The iteration in the proof of Proposition 11.8

Armstrong–Kuusi–Mourrat, Chapter 11, Section 11.3, proof of Proposition 11.8, Steps 2–3: the
iteration turning the estimate (11.55), the estimate (11.57) and Lemma 11.7 into exponential
decay.  The proof is a statement of pure real analysis.

* `exists_le_mul_three_rpow_of_le_weighted_sum`: if `Fₙ ≥ 0` is controlled by
  `C (A 3^{-κn} + Σ_{m ≤ n} 3^{-κ(n-m)} Tₘ)` with `Tₙ ≤ Fₙ - Fₙ₊₁` and `F₀ ≤ C A`, then
  `Fₙ ≤ C' A 3^{-nα}` for constants `α ∈ (0, 1/2]` and `C'` depending only on `κ` and `C`.

The argument follows the book with the weighted sum `F̃ₙ = Σ_{m ≤ n} q^{n-m} Fₘ`, where
`q = 3^{-κ/2}`.  The weighted sum satisfies `F̃ₙ ≤ C (1-q)⁻¹ (A qⁿ + Σ_{m ≤ n} q^{n-m} Tₘ)` and
`F̃ₙ - F̃ₙ₊₁ ≥ Σ_{m ≤ n} q^{n-m} Tₘ - q^{n+1} F₀`.  Estimating `F̃ₙ` rather than `F̃ₙ₊₁` makes
the monotonicity `Fₘ₊₁ ≤ Fₘ` unnecessary and prevents `Tₙ₊₁` from entering the one-step
recursion `F̃ₙ₊₁ ≤ θ F̃ₙ + b qⁿ` with `θ < 1`.
-/

namespace QSH

open Finset

private lemma sum_range_pow_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (N : ℕ) :
    ∑ k ∈ range N, q ^ k ≤ (1 - q)⁻¹ := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) h0 h1
  rw [range_eq_Ico]
  simpa [div_eq_mul_inv] using this

private lemma sum_sum_le {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (n : ℕ) :
    ∑ m ∈ range (n + 1), q ^ (n - m) * ∑ j ∈ range (m + 1), q ^ (2 * (m - j)) * T j ≤
      (1 - q)⁻¹ * ∑ j ∈ range (n + 1), q ^ (n - j) * T j := by
  calc ∑ m ∈ range (n + 1), q ^ (n - m) * ∑ j ∈ range (m + 1), q ^ (2 * (m - j)) * T j
      = ∑ m ∈ Ico 0 (n + 1), ∑ j ∈ Ico 0 (m + 1), q ^ (n - m) * (q ^ (2 * (m - j)) * T j) := by
        simp only [range_eq_Ico, mul_sum]
    _ = ∑ j ∈ Ico 0 (n + 1), ∑ m ∈ Ico j (n + 1), q ^ (n - m) * (q ^ (2 * (m - j)) * T j) :=
        (sum_Ico_Ico_comm 0 (n + 1) fun j m => q ^ (n - m) * (q ^ (2 * (m - j)) * T j)).symm
    _ ≤ ∑ j ∈ Ico 0 (n + 1), (1 - q)⁻¹ * (q ^ (n - j) * T j) := by
        refine sum_le_sum fun j hj => ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_Ico.mp hj).2
        calc ∑ m ∈ Ico j (n + 1), q ^ (n - m) * (q ^ (2 * (m - j)) * T j)
            = (q ^ (n - j) * ∑ k ∈ range (n + 1 - j), q ^ k) * T j := by
              rw [sum_Ico_eq_sum_range, mul_sum, sum_mul]
              refine sum_congr rfl fun k hk => ?_
              have hk' : k < n + 1 - j := mem_range.mp hk
              rw [← mul_assoc, ← pow_add, ← pow_add]
              congr 2
              omega
          _ ≤ ((q ^ (n - j) * (1 - q)⁻¹)) * T j := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (sum_range_pow_le h0.le h1 _) (by positivity)) (hT j)
          _ = (1 - q)⁻¹ * (q ^ (n - j) * T j) := by ring
    _ = (1 - q)⁻¹ * ∑ j ∈ range (n + 1), q ^ (n - j) * T j := by
        rw [range_eq_Ico, mul_sum]


private lemma weighted_le {q C A : ℝ} (h0 : 0 < q) (h1 : q < 1) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (F T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n)
    (hF : ∀ n, F n ≤ C * (A * q ^ (2 * n) + ∑ m ∈ range (n + 1), q ^ (2 * (n - m)) * T m))
    (n : ℕ) :
    ∑ m ∈ range (n + 1), q ^ (n - m) * F m ≤
      C * (1 - q)⁻¹ * (A * q ^ n + ∑ m ∈ range (n + 1), q ^ (n - m) * T m) := by
  have hA' : ∑ m ∈ range (n + 1), q ^ (n - m) * q ^ (2 * m) ≤ q ^ n * (1 - q)⁻¹ := by
    calc _ = q ^ n * ∑ m ∈ range (n + 1), q ^ m := by
          rw [mul_sum]
          refine sum_congr rfl fun m hm => ?_
          have : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
          rw [← pow_add, ← pow_add]
          congr 1
          omega
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_range_pow_le h0.le h1 _) (by positivity)
  calc ∑ m ∈ range (n + 1), q ^ (n - m) * F m
      ≤ ∑ m ∈ range (n + 1), q ^ (n - m) * (C * (A * q ^ (2 * m) +
          ∑ j ∈ range (m + 1), q ^ (2 * (m - j)) * T j)) :=
        sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hF m) (by positivity)
    _ = C * (A * ∑ m ∈ range (n + 1), q ^ (n - m) * q ^ (2 * m) +
          ∑ m ∈ range (n + 1), q ^ (n - m) * ∑ j ∈ range (m + 1), q ^ (2 * (m - j)) * T j) := by
        symm
        rw [mul_sum _ _ A, ← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun m _ => by ring
    _ ≤ C * (A * (q ^ n * (1 - q)⁻¹) + (1 - q)⁻¹ * ∑ j ∈ range (n + 1), q ^ (n - j) * T j) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hA' hA) (sum_sum_le h0 h1 T hT n)) hC
    _ = _ := by ring

private lemma weighted_sub_le {q : ℝ} (h0 : 0 < q) (F T : ℕ → ℝ)
    (hFT : ∀ n, T n ≤ F n - F (n + 1)) (n : ℕ) :
    ∑ m ∈ range (n + 1), q ^ (n - m) * T m - q ^ (n + 1) * F 0 ≤
      ∑ m ∈ range (n + 1), q ^ (n - m) * F m - ∑ m ∈ range (n + 2), q ^ (n + 1 - m) * F m := by
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.add_sub_add_right, Nat.sub_zero]
  have : ∑ m ∈ range (n + 1), q ^ (n - m) * T m ≤
      ∑ m ∈ range (n + 1), (q ^ (n - m) * F m - q ^ (n - m) * F (m + 1)) :=
    sum_le_sum fun m _ => by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hFT m) (by positivity)
  rw [sum_sub_distrib] at this
  linarith

private lemma step_bound {q C A : ℝ} (h0 : 0 < q) (h1 : q < 1) (hC : 1 ≤ C) (hA : 0 ≤ A)
    (F T : ℕ → ℝ) (hT : ∀ n, 0 ≤ T n) (hFT : ∀ n, T n ≤ F n - F (n + 1)) (hF0 : F 0 ≤ C * A)
    (hF : ∀ n, F n ≤ C * (A * q ^ (2 * n) + ∑ m ∈ range (n + 1), q ^ (2 * (n - m)) * T m))
    (n : ℕ) :
    ∑ m ∈ range (n + 2), q ^ (n + 1 - m) * F m ≤
      (1 - (C * (1 - q)⁻¹)⁻¹) * ∑ m ∈ range (n + 1), q ^ (n - m) * F m +
        (1 + C) * A * q ^ n := by
  have h2 := weighted_le h0 h1 (by linarith) hA F T hT hF n
  have h3 := weighted_sub_le h0 F T hFT n
  have hK : 0 < C * (1 - q)⁻¹ := by
    have : 0 < 1 - q := by linarith
    positivity
  have h4 : q ^ (n + 1) * F 0 ≤ q ^ n * (C * A) := by
    have hX : 0 ≤ q ^ n * (C * A) := by positivity
    calc q ^ (n + 1) * F 0 ≤ q ^ (n + 1) * (C * A) :=
          mul_le_mul_of_nonneg_left hF0 (by positivity)
      _ ≤ q ^ n * (C * A) := by
          rw [pow_succ]
          nlinarith [mul_nonneg (sub_nonneg.2 h1.le) hX]
  set K := C * (1 - q)⁻¹ with hKdef
  set S := ∑ m ∈ range (n + 1), q ^ (n - m) * F m
  set S' := ∑ m ∈ range (n + 2), q ^ (n + 1 - m) * F m
  set U := ∑ m ∈ range (n + 1), q ^ (n - m) * T m
  have h5 : K * U ≤ K * (S - S' + q ^ n * (C * A)) :=
    mul_le_mul_of_nonneg_left (by linarith) hK.le
  have h6 : K * S' ≤ (K - 1) * S + K * ((1 + C) * A * q ^ n) := by nlinarith
  rw [← sub_nonneg]
  have : (1 - K⁻¹) * S + (1 + C) * A * q ^ n - S' =
      K⁻¹ * ((K - 1) * S + K * ((1 + C) * A * q ^ n) - K * S') := by
    field_simp
  rw [this]
  exact mul_nonneg (inv_nonneg.2 hK.le) (by linarith)

private lemma iterate_bound {θ q ρ a0 b : ℝ} (a : ℕ → ℝ) (hθ0 : 0 ≤ θ) (hq0 : 0 ≤ q)
    (hθρ : θ ≤ ρ) (hqρ : q ≤ ρ) (hρ : 0 < ρ) (hb : 0 ≤ b) (ha0 : a 0 ≤ a0) (ha0' : 0 ≤ a0)
    (ha : ∀ n, a (n + 1) ≤ θ * a n + b * q ^ n) (n : ℕ) :
    a n ≤ (a0 + n * b / ρ) * ρ ^ n := by
  induction n with
  | zero => simpa using ha0
  | succ n ih =>
    have hB : 0 ≤ (a0 + n * b / ρ) * ρ ^ n := by positivity
    calc a (n + 1) ≤ θ * a n + b * q ^ n := ha n
      _ ≤ ρ * ((a0 + n * b / ρ) * ρ ^ n) + b * ρ ^ n :=
          add_le_add
            ((mul_le_mul_of_nonneg_left ih hθ0).trans (mul_le_mul_of_nonneg_right hθρ hB))
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hqρ n) hb)
      _ = (a0 + ((n + 1 : ℕ) : ℝ) * b / ρ) * ρ ^ (n + 1) := by
          push_cast
          field_simp
          ring

private lemma exists_mul_pow_le {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, (n : ℝ) * σ ^ n ≤ M := by
  obtain ⟨M, hM⟩ := (tendsto_self_mul_const_pow_of_lt_one h0 h1).bddAbove_range
  exact ⟨max M 0, le_max_right _ _, fun n => le_max_of_le_left (hM (Set.mem_range_self n))⟩


private lemma exists_le_mul_pow_of_le_weighted_sum {q C : ℝ} (h0 : 0 < q) (h1 : q < 1)
    (hC : 1 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ (A : ℝ) (F T : ℕ → ℝ), 0 ≤ A → (∀ n, 0 ≤ F n) → (∀ n, 0 ≤ T n) →
        (∀ n, T n ≤ F n - F (n + 1)) → F 0 ≤ C * A →
        (∀ n, F n ≤ C * (A * q ^ (2 * n) + ∑ m ∈ range (n + 1), q ^ (2 * (n - m)) * T m)) →
        ∀ n : ℕ, F n ≤ (C + n * ((1 + C) / ρ)) * A * ρ ^ n := by
  have hc : 1 ≤ (1 - q)⁻¹ := one_le_inv_iff₀.2 ⟨by linarith, by linarith⟩
  have hK1 : 1 ≤ C * (1 - q)⁻¹ := by nlinarith
  have hK : 0 < C * (1 - q)⁻¹ := by linarith
  have hθ0 : 0 ≤ 1 - (C * (1 - q)⁻¹)⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hK1)
  have hθ1 : 1 - (C * (1 - q)⁻¹)⁻¹ < 1 := sub_lt_self _ (inv_pos.2 hK)
  refine ⟨max (1 - (C * (1 - q)⁻¹)⁻¹) q, lt_max_of_lt_right h0, max_lt hθ1 h1, ?_⟩
  intro A F T hA hF hT hFT hF0 hFS n
  have key := iterate_bound (fun n => ∑ m ∈ range (n + 1), q ^ (n - m) * F m) hθ0 h0.le
    (le_max_left _ _) (le_max_right _ _) (lt_max_of_lt_right h0)
    (b := (1 + C) * A) (a0 := C * A) (by positivity) (by simpa using hF0) (by positivity)
    (fun n => step_bound h0 h1 hC hA F T hT hFT hF0 hFS n) n
  have hle : F n ≤ ∑ m ∈ range (n + 1), q ^ (n - m) * F m := by
    have := single_le_sum (f := fun m => q ^ (n - m) * F m)
      (fun m _ => mul_nonneg (pow_nonneg h0.le _) (hF m)) (mem_range.2 (Nat.lt_succ_self n))
    simpa using this
  calc F n ≤ _ := hle
    _ ≤ _ := key
    _ = _ := by ring


/-- Armstrong–Kuusi–Mourrat, proof of Proposition 11.8, Steps 2–3: a nonnegative sequence `F`
with `Tₙ ≤ Fₙ - Fₙ₊₁`, `F₀ ≤ C A`, and
`Fₙ ≤ C (A 3^{-κn} + Σ_{m ≤ n} 3^{-κ(n-m)} Tₘ)` for all `n` decays like `A 3^{-nα}`, with `α`
and the constant `C'` depending only on `κ` and `C`. -/
theorem exists_le_mul_three_rpow_of_le_weighted_sum {κ C : ℝ} (hκ : 0 < κ) (hC : 0 ≤ C) :
    ∃ α C' : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C' ∧
      ∀ (A : ℝ) (F T : ℕ → ℝ), 0 ≤ A → (∀ n, 0 ≤ F n) → (∀ n, 0 ≤ T n) →
        (∀ n, T n ≤ F n - F (n + 1)) → F 0 ≤ C * A →
        (∀ n : ℕ, F n ≤ C * (A * (3 : ℝ) ^ (-(κ * n)) +
          ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * T m)) →
        ∀ n : ℕ, F n ≤ C' * A * (3 : ℝ) ^ (-((n : ℝ) * α)) := by
  set q : ℝ := (3 : ℝ) ^ (-(κ / 2)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨ρ, hρ0, hρ1, hcore⟩ := exists_le_mul_pow_of_le_weighted_sum hq0 hq1
    (C := C + 1) (by linarith)
  set σ : ℝ := Real.sqrt ρ with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hρ0
  have hσ1 : σ < 1 := by
    rw [hσ, Real.sqrt_lt' one_pos]
    simpa using hρ1
  have hσρ : σ ^ 2 = ρ := Real.sq_sqrt hρ0.le
  obtain ⟨M, hM0, hM⟩ := exists_mul_pow_le hσ0.le hσ1
  set α₀ : ℝ := -Real.logb 3 σ with hα₀def
  have hα₀ : 0 < α₀ := neg_pos.2 (Real.logb_neg (by norm_num) hσ0 hσ1)
  have hσα : σ = (3 : ℝ) ^ (-α₀) := by
    rw [hα₀def, neg_neg, Real.rpow_logb (by norm_num) (by norm_num) hσ0]
  have hd : 0 ≤ (1 + (C + 1)) / ρ := by positivity
  refine ⟨min (1 / 2) α₀, (C + 1) + M * ((1 + (C + 1)) / ρ), lt_min (by norm_num) hα₀,
    min_le_left _ _, by positivity, ?_⟩
  intro A F T hA hF hT hFT hF0 h n
  have e1 : ∀ k : ℕ, (3 : ℝ) ^ (-(κ * k)) = q ^ (2 * k) := fun k => by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hF' : ∀ n : ℕ, F n ≤ (C + 1) * (A * q ^ (2 * n) +
      ∑ m ∈ range (n + 1), q ^ (2 * (n - m)) * T m) := fun n => by
    have hs : ∑ m ∈ range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * T m =
        ∑ m ∈ range (n + 1), q ^ (2 * (n - m)) * T m :=
      sum_congr rfl fun m hm => by
        rw [← e1, Nat.cast_sub (Nat.lt_succ_iff.mp (mem_range.mp hm))]
    have := h n
    rw [e1, hs] at this
    refine this.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    exact add_nonneg (mul_nonneg hA (pow_nonneg hq0.le _))
      (sum_nonneg fun m _ => mul_nonneg (pow_nonneg hq0.le _) (hT m))
  have hmain := hcore A F T hA hF hT hFT (by nlinarith) hF' n
  have hx0 : 0 ≤ σ ^ n := pow_nonneg hσ0.le n
  have hx1 : σ ^ n ≤ 1 := pow_le_one₀ hσ0.le hσ1.le
  have hnx : (n : ℝ) * σ ^ n ≤ M := hM n
  have hρn : ρ ^ n = σ ^ n * σ ^ n := by
    rw [← hσρ]
    ring
  have hrpow : σ ^ n ≤ (3 : ℝ) ^ (-((n : ℝ) * min (1 / 2) α₀)) := by
    rw [hσα, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := min_le_right (1 / 2) α₀
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hfin : (C + 1 + n * ((1 + (C + 1)) / ρ)) * ρ ^ n ≤
      (C + 1 + M * ((1 + (C + 1)) / ρ)) * σ ^ n := by
    rw [hρn]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ C + 1) hx0) (sub_nonneg.2 hx1),
      mul_nonneg (mul_nonneg hd hx0) (sub_nonneg.2 hnx)]
  calc F n ≤ (C + 1 + n * ((1 + (C + 1)) / ρ)) * A * ρ ^ n := hmain
    _ = A * ((C + 1 + n * ((1 + (C + 1)) / ρ)) * ρ ^ n) := by ring
    _ ≤ A * ((C + 1 + M * ((1 + (C + 1)) / ρ)) * σ ^ n) :=
        mul_le_mul_of_nonneg_left hfin hA
    _ ≤ A * ((C + 1 + M * ((1 + (C + 1)) / ρ)) * (3 : ℝ) ^ (-((n : ℝ) * min (1 / 2) α₀))) := by
        gcongr
    _ = _ := by ring

end QSH
