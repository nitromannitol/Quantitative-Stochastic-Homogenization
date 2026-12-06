import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1014
import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1012

/-!
# Section 10.3: the decay of `E J(□_n, X, ĀX)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.3, proof of Theorem 10.11: Lemma 10.16 is iterated as in the proof of
Proposition 2.11, which gives `E J(□_n, X, ĀX) ≤ C 3^{-nα}` (`expected_blockJ_decay_of_lemma_10_16`,
the implication `lemma_10_16_statement d → expected_blockJ_decay_statement d Λ`).

## Contents

* A real recursion (`exists_geometric_decay_of_recursion`): if `F_n ≥ 0` satisfies
  `F_n - F_{n+1} ≥ c τ_n`, `F_n ≤ C (ρ^n + Σ_{m ≤ n} ρ^{n-m} τ_m)` with `ρ = r²`, and `F_0 ≤ C`,
  then `F_n ≤ B θ^n` with `θ < 1` depending only on `r, c, C`: the weighted sequence
  `F̃_n = Σ_{m ≤ n} r^{n-m} F_m` satisfies `F̃_{n+1} ≤ θ₀ F̃_n + C r^n`.
* Linear algebra of the quadratic forms `X·A_nX`, `X·B_nX`, `X·Ā_nX` (`A_n = E[A(□_n)]`,
  `B_n = E[A*(□_n)⁻¹]`, `Ā_n = B_n⁻¹`): `Ā_n ≤ Ā ≤ A_n`, the completed square and the trace
  comparison used for (2.59).
* The sequence `F_n = Σ_α ½ e_α·(A_n - Ā_n)e_α` over the basis of `ℝ^{2d}`: it dominates
  `E J(□_n, X, ĀX)` up to the factor `1 + C²` (`integral_blockJ_effective_le_blockExcessSum`), is
  controlled by Lemma 10.16 (`blockExcessSum_le_of_integral_bound`), and satisfies (2.59)
  (`blockExcessSum_defect_le`).
-/

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

/-! ## The frozen statements -/

/-- **Lemma 10.16**, (10.53): there is `κ(d) > 0` such that for every `Λ` there is `C(d, Λ) < ∞`
with, for every law satisfying (0.10)-(0.11), every `n ∈ ℕ` and every `X ∈ B₁`,
`J(□_n, X, Ā_n X)` is integrable and
`E[J(□_n, X, Ā_n X)] ≤ C 3^{-nκ} + C Σ_{m=0}^n 3^{-κ(n-m)} τ_m`, where `Ā_n = Ā_{□_n}`. -/
def lemma_10_16_statement (d : ℕ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ Λ : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P → ∀ n : ℕ,
      ∀ X ∈ blockUnitBall d,
        Integrable (fun a => a.blockJ (triadicCube d n) X
          (_root_.Homogenization.blockMatVecMul
            (averagedBlockMatrix P (triadicCubeDomain d n)) X)) P ∧
        ∫ a, a.blockJ (triadicCube d n) X (_root_.Homogenization.blockMatVecMul
            (averagedBlockMatrix P (triadicCubeDomain d n)) X) ∂P ≤
          C * (3 : ℝ) ^ (-(κ * n)) + C * ∑ m ∈ Finset.range (n + 1),
            (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m

/-- **The decay of `E J(□_n, X, ĀX)`** obtained in the proof of Theorem 10.11 by iterating
Lemma 10.16 as in the proof of Proposition 2.11: there are `α(d, Λ) ∈ (0, ½]` and `C(d, Λ) < ∞`
with `E[J(□_n, X, ĀX)] ≤ C 3^{-nα}` for every law satisfying (0.10)-(0.11), `n ∈ ℕ` and
`X ∈ B₁`. -/
def expected_blockJ_decay_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C ∧
    ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P → ∀ n : ℕ,
      ∀ X ∈ blockUnitBall d,
        Integrable (fun a => a.blockJ (triadicCube d n) X
          (_root_.Homogenization.blockMatVecMul (effectiveBlockMatrix P) X)) P ∧
        ∫ a, a.blockJ (triadicCube d n) X
          (_root_.Homogenization.blockMatVecMul (effectiveBlockMatrix P) X) ∂P ≤
          C * (3 : ℝ) ^ (-((n : ℝ) * α))


/-! ## A real recursion -/

section Recursion

/-- The weighted sum `Σ_{k ≤ n} q^{n-k} x_k`. -/
def geomWeightedSum (q : ℝ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), q ^ (n - k) * x k

theorem geomWeightedSum_zero (q : ℝ) (x : ℕ → ℝ) : geomWeightedSum q x 0 = x 0 := by
  simp [geomWeightedSum]

theorem geomWeightedSum_succ (q : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    geomWeightedSum q x (n + 1) = q * geomWeightedSum q x n + x (n + 1) := by
  unfold geomWeightedSum
  rw [Finset.sum_range_succ _ (n + 1), Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ]
    ring
  · simp

theorem geomWeightedSum_nonneg {q : ℝ} (hq : 0 ≤ q) {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (n : ℕ) :
    0 ≤ geomWeightedSum q x n :=
  Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hq _) (hx k)

theorem le_geomWeightedSum {q : ℝ} (hq : 0 ≤ q) {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) (n : ℕ) :
    x n ≤ geomWeightedSum q x n := by
  unfold geomWeightedSum
  have := Finset.single_le_sum (f := fun k => q ^ (n - k) * x k)
    (fun k _ => mul_nonneg (pow_nonneg hq _) (hx k)) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  simpa using this

theorem geomWeightedSum_const_mul_add (q C : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    geomWeightedSum q (fun m => C * (f m + g m)) n =
      C * (geomWeightedSum q f n + geomWeightedSum q g n) := by
  simp only [geomWeightedSum]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The iteration of Proposition 2.11, abstractly**: a nonnegative sequence `F` with
`F_n - F_{n+1} ≥ c τ_n`, `F_n ≤ C₂ (ρ^n + Σ_{m ≤ n} ρ^{n-m} τ_m)` (`ρ = r²`) and `F_0 ≤ C₃` decays
geometrically, with a rate and a constant depending only on `r, c, C₂, C₃`. -/
theorem exists_geometric_decay_of_recursion {r c C₂ C₃ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hc : 0 < c) (hC₂ : 0 < C₂) (hC₃ : 0 ≤ C₃) :
    ∃ θ B : ℝ, 0 < θ ∧ θ < 1 ∧ 0 ≤ B ∧ ∀ F τ : ℕ → ℝ, (∀ n, 0 ≤ F n) → (∀ n, 0 ≤ τ n) →
      (∀ n, c * τ n ≤ F n - F (n + 1)) →
      (∀ n, F n ≤ C₂ * ((r ^ 2) ^ n + geomWeightedSum (r ^ 2) τ n)) → F 0 ≤ C₃ →
      ∀ n, F n ≤ B * θ ^ n := by
  have hr1' : 0 < 1 - r := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (1 - r) * c / C₂ := ⟨_, rfl⟩
  have hL : 0 < L := by rw [hLdef]; exact div_pos (mul_pos hr1' hc) hC₂
  have hC₂ne : C₂ ≠ 0 := hC₂.ne'
  have hCL : C₂ * L = (1 - r) * c := by rw [hLdef]; field_simp
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, θ₀ = max (1 - L) r := ⟨_, rfl⟩
  have hLθ₀ : 1 - L ≤ θ₀ := by rw [hθ₀]; exact le_max_left _ _
  have hrθ₀ : r ≤ θ₀ := by rw [hθ₀]; exact le_max_right _ _
  have hθ₀1 : θ₀ < 1 := by rw [hθ₀]; exact max_lt (by linarith) hr1
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (1 + θ₀) / 2 := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθ1 : θ < 1 := by rw [hθ]; linarith
  have hθθ₀ : θ₀ < θ := by rw [hθ]; linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max C₃ ((c + C₃) / (θ - θ₀)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hBdef]; exact hC₃.trans (le_max_left _ _)
  have hB3 : C₃ ≤ B := by rw [hBdef]; exact le_max_left _ _
  have hBθ : c + C₃ ≤ B * (θ - θ₀) := by
    have h := le_max_right C₃ ((c + C₃) / (θ - θ₀))
    rw [← hBdef] at h
    exact (div_le_iff₀ (sub_pos.2 hθθ₀)).1 h
  refine ⟨θ, B, hθ0, hθ1, hB0, fun F τ hF hτ h1 h2 h3 => ?_⟩
  obtain ⟨Ft, hFt⟩ : ∃ Ft : ℕ → ℝ, ∀ n, Ft n = geomWeightedSum r F n := ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, ∀ n, W n = geomWeightedSum r τ n := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℝ, ∀ n, Y n = geomWeightedSum (r ^ 2) τ n := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℝ, ∀ n, R n = geomWeightedSum r (fun m => (r ^ 2) ^ m) n :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, ∀ n, S n = geomWeightedSum r Y n := ⟨_, fun _ => rfl⟩
  have hFt0 : Ft 0 = F 0 := by rw [hFt, geomWeightedSum_zero]
  have hFts : ∀ n, Ft (n + 1) = r * Ft n + F (n + 1) := fun n => by
    rw [hFt, hFt, geomWeightedSum_succ]
  have hW0 : W 0 = τ 0 := by rw [hW, geomWeightedSum_zero]
  have hWs : ∀ n, W (n + 1) = r * W n + τ (n + 1) := fun n => by
    rw [hW, hW, geomWeightedSum_succ]
  have hY0 : Y 0 = τ 0 := by rw [hY, geomWeightedSum_zero]
  have hYs : ∀ n, Y (n + 1) = r ^ 2 * Y n + τ (n + 1) := fun n => by
    rw [hY, hY, geomWeightedSum_succ]
  have hR0 : R 0 = 1 := by rw [hR, geomWeightedSum_zero]; simp
  have hRs : ∀ n, R (n + 1) = r * R n + (r ^ 2) ^ (n + 1) := fun n => by
    rw [hR, hR, geomWeightedSum_succ]
  have hS0 : S 0 = Y 0 := by rw [hS, geomWeightedSum_zero]
  have hSs : ∀ n, S (n + 1) = r * S n + Y (n + 1) := fun n => by
    rw [hS, hS, geomWeightedSum_succ]
  have hFt_nonneg : ∀ n, 0 ≤ Ft n := fun n => by
    rw [hFt]; exact geomWeightedSum_nonneg hr0.le hF n
  have hY_nonneg : ∀ n, 0 ≤ Y n := fun n => by
    rw [hY]; exact geomWeightedSum_nonneg (sq_nonneg r) hτ n
  -- the decrease of the weighted sequence
  have hA : ∀ n, c * W n - r ^ (n + 1) * F 0 ≤ Ft n - Ft (n + 1) := by
    intro n
    induction n with
    | zero =>
        have h := h1 0
        rw [hW0, hFts 0, hFt0]
        have hp : r ^ (0 + 1) = r := by norm_num
        rw [hp]
        linarith
    | succ n ih =>
        have e : Ft (n + 1) - Ft (n + 1 + 1) = r * (Ft n - Ft (n + 1)) + (F (n + 1) - F (n + 1 + 1)) := by
          rw [hFts (n + 1), hFts n]; ring
        have hp : r ^ (n + 1 + 1) * F 0 = r * (r ^ (n + 1) * F 0) := by ring
        rw [e, hWs]
        have h := h1 (n + 1)
        have h' := mul_le_mul_of_nonneg_left ih hr0.le
        nlinarith [h, h', hp]
  have hSid : ∀ n, (1 - r) * S n = W n - r * Y n := by
    intro n
    induction n with
    | zero => rw [hS0, hW0, hY0]; ring
    | succ n ih =>
        rw [hSs, hWs, hYs]
        linear_combination r * ih
  have hRid : ∀ n, (1 - r) * R n = r ^ n - r * (r ^ 2) ^ n := by
    intro n
    induction n with
    | zero => rw [hR0]; ring
    | succ n ih =>
        rw [hRs]
        linear_combination r * ih
  have h2' : ∀ m, F m ≤ C₂ * ((r ^ 2) ^ m + Y m) := fun m => by rw [hY]; exact h2 m
  have hFt_le : ∀ n, Ft n ≤ C₂ * (R n + S n) := by
    intro n
    have hmono : geomWeightedSum r F n ≤ geomWeightedSum r (fun m => C₂ * ((r ^ 2) ^ m + Y m)) n := by
      unfold geomWeightedSum
      exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h2' m) (pow_nonneg hr0.le _)
    rw [geomWeightedSum_const_mul_add] at hmono
    rw [hFt, hR, hS]
    exact hmono
  have hkey : ∀ n, L * Ft n ≤ c * (r ^ n + W n) := by
    intro n
    have h1' := hFt_le n
    have e1 := hRid n
    have e2 := hSid n
    have p1 : 0 ≤ r * (r ^ 2) ^ n := mul_nonneg hr0.le (pow_nonneg (sq_nonneg r) n)
    have p2 : 0 ≤ r * Y n := mul_nonneg hr0.le (hY_nonneg n)
    have hb : (1 - r) * Ft n ≤ C₂ * (r ^ n + W n) := by
      calc (1 - r) * Ft n ≤ (1 - r) * (C₂ * (R n + S n)) :=
            mul_le_mul_of_nonneg_left h1' hr1'.le
        _ = C₂ * ((1 - r) * R n + (1 - r) * S n) := by ring
        _ = C₂ * (r ^ n - r * (r ^ 2) ^ n + (W n - r * Y n)) := by rw [e1, e2]
        _ ≤ C₂ * (r ^ n + W n) := mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have hmul : C₂ * (L * Ft n) ≤ C₂ * (c * (r ^ n + W n)) := by
      calc C₂ * (L * Ft n) = (C₂ * L) * Ft n := by ring
        _ = c * ((1 - r) * Ft n) := by rw [hCL]; ring
        _ ≤ c * (C₂ * (r ^ n + W n)) := mul_le_mul_of_nonneg_left hb hc.le
        _ = C₂ * (c * (r ^ n + W n)) := by ring
    exact le_of_mul_le_mul_left hmul hC₂
  have hrec : ∀ n, Ft (n + 1) ≤ θ₀ * Ft n + (c + C₃) * r ^ n := by
    intro n
    have hAn := hA n
    have hk := hkey n
    have f1 : (1 - L) * Ft n ≤ θ₀ * Ft n := mul_le_mul_of_nonneg_right hLθ₀ (hFt_nonneg n)
    have f2 : r ^ (n + 1) * F 0 ≤ r ^ n * C₃ := by
      have hF0 := hF 0
      calc r ^ (n + 1) * F 0 ≤ r ^ n * F 0 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_succ n)) hF0
        _ ≤ r ^ n * C₃ := mul_le_mul_of_nonneg_left h3 (pow_nonneg hr0.le n)
    nlinarith [hAn, hk, f1, f2]
  have hdec : ∀ n, Ft n ≤ B * θ ^ n := by
    intro n
    induction n with
    | zero => rw [hFt0]; simpa using h3.trans hB3
    | succ n ih =>
        have hθ₀0 : 0 ≤ θ₀ := (hr0.trans_le hrθ₀).le
        have hrn : r ^ n ≤ θ ^ n := pow_le_pow_left₀ hr0.le (hrθ₀.trans hθθ₀.le) n
        have step : θ₀ * Ft n + (c + C₃) * r ^ n ≤ (θ₀ * B + (c + C₃)) * θ ^ n := by
          have a1 := mul_le_mul_of_nonneg_left ih hθ₀0
          have a2 := mul_le_mul_of_nonneg_left hrn (by linarith : 0 ≤ c + C₃)
          nlinarith [a1, a2]
        have h5 : (θ₀ * B + (c + C₃)) * θ ^ n ≤ B * θ ^ (n + 1) := by
          have : θ₀ * B + (c + C₃) ≤ B * θ := by nlinarith [hBθ]
          calc (θ₀ * B + (c + C₃)) * θ ^ n ≤ (B * θ) * θ ^ n :=
                mul_le_mul_of_nonneg_right this (pow_nonneg hθ0.le n)
            _ = B * θ ^ (n + 1) := by ring
        exact (hrec n).trans (step.trans h5)
  intro n
  have hle : F n ≤ Ft n := by rw [hFt]; exact le_geomWeightedSum hr0.le hF n
  exact hle.trans (hdec n)

/-- A geometric decay `θ^n` with `θ < 1` is dominated by `3^{-nα}` for some `α ∈ (0, ½]`. -/
theorem exists_rpow_decay_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ n : ℕ, θ ^ n ≤ (3 : ℝ) ^ (-((n : ℝ) * α)) := by
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = Real.logb 3 θ⁻¹ := ⟨_, rfl⟩
  have hα₀pos : 0 < α₀ := by
    rw [hα₀]; exact Real.logb_pos (by norm_num) ((one_lt_inv₀ hθ0).2 hθ1)
  refine ⟨min α₀ (1 / 2), lt_min hα₀pos (by norm_num), min_le_right _ _, fun n => ?_⟩
  have h3 : (3 : ℝ) ^ (-α₀) = θ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), hα₀,
      Real.rpow_logb (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≠ 1) (inv_pos.2 hθ0), inv_inv]
  calc θ ^ n = ((3 : ℝ) ^ (-α₀)) ^ n := by rw [h3]
    _ = (3 : ℝ) ^ (-((n : ℝ) * α₀)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1
        ring
    _ ≤ (3 : ℝ) ^ (-((n : ℝ) * min α₀ (1 / 2))) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
        have := mul_le_mul_of_nonneg_left (min_le_left α₀ (1 / 2)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
        linarith

/-- The sum of Lemma 10.16 as a weighted sum with ratio `3^{-κ}`. -/
theorem rpow_sum_eq_geomWeightedSum (κ C₁ : ℝ) (τ : ℕ → ℝ) (n : ℕ) :
    C₁ * (3 : ℝ) ^ (-(κ * n)) + C₁ * ∑ m ∈ Finset.range (n + 1),
        (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * τ m =
      C₁ * (((3 : ℝ) ^ (-κ)) ^ n + geomWeightedSum ((3 : ℝ) ^ (-κ)) τ n) := by
  have e1 : (3 : ℝ) ^ (-(κ * n)) = ((3 : ℝ) ^ (-κ)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have e2 : ∀ m ∈ Finset.range (n + 1),
      (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * τ m = ((3 : ℝ) ^ (-κ)) ^ (n - m) * τ m := fun m hm => by
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Nat.cast_sub hmn]
    congr 1
    ring
  rw [Finset.sum_congr rfl e2, e1]
  unfold geomWeightedSum
  ring

end Recursion

/-! ## Linear algebra of block quadratic forms -/

section BlockAlgebra

open _root_.Homogenization

variable {d : ℕ}

/-- A symmetric block matrix with `0 ≤ X·NX ≤ c|X|²` satisfies `|NX|² ≤ c X·NX`. -/
theorem blockNormSq_le_mul_quad {N : BlockMat d} (hN : IsSymmetricBlockMat N) {c : ℝ}
    (hc : 0 ≤ c) (h0 : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul N X))
    (h1 : ∀ X : BlockVec d, blockVecDot X (blockMatVecMul N X) ≤ c * blockVecDot X X)
    (v : BlockVec d) :
    blockVecDot (blockMatVecMul N v) (blockMatVecMul N v) ≤
      c * blockVecDot v (blockMatVecMul N v) := by
  have hcs := sq_blockVecDot_blockMatVecMul_le hN h0 v (blockMatVecMul N v)
  have h2 := h1 (blockMatVecMul N v)
  have h5 := h0 v
  have hS : 0 ≤ blockVecDot (blockMatVecMul N v) (blockMatVecMul N v) := blockVecDot_nonneg _
  have h6 : blockVecDot (blockMatVecMul N v) (blockMatVecMul N v) ^ 2 ≤
      c * blockVecDot (blockMatVecMul N v) (blockMatVecMul N v) *
        blockVecDot v (blockMatVecMul N v) := by
    calc blockVecDot (blockMatVecMul N v) (blockMatVecMul N v) ^ 2
        ≤ blockVecDot (blockMatVecMul N v) (blockMatVecMul N (blockMatVecMul N v)) *
            blockVecDot v (blockMatVecMul N v) := hcs
      _ ≤ (c * blockVecDot (blockMatVecMul N v) (blockMatVecMul N v)) *
            blockVecDot v (blockMatVecMul N v) := mul_le_mul_of_nonneg_right h2 h5
  rcases hS.eq_or_lt with h7 | h7
  · rw [← h7]
    exact mul_nonneg hc h5
  · have h8 : blockVecDot (blockMatVecMul N v) (blockMatVecMul N v) *
        blockVecDot (blockMatVecMul N v) (blockMatVecMul N v) ≤
        blockVecDot (blockMatVecMul N v) (blockMatVecMul N v) *
          (c * blockVecDot v (blockMatVecMul N v)) := by nlinarith [h6]
    exact le_of_mul_le_mul_left h8 h7

/-- **Monotonicity of the inverse**: if `B' ≤ B` are symmetric with `B'` positive semidefinite,
`B v = X` and `B' u = X`, then `X·v ≤ X·u`. -/
theorem blockVecDot_le_of_loewner_inv {B B' : BlockMat d} (hB'sym : IsSymmetricBlockMat B')
    (hpsd : ∀ Y : BlockVec d, 0 ≤ blockVecDot Y (blockMatVecMul B' Y))
    (hle : ∀ Y : BlockVec d,
      blockVecDot Y (blockMatVecMul B' Y) ≤ blockVecDot Y (blockMatVecMul B Y))
    {X v u : BlockVec d} (hv : blockMatVecMul B v = X) (hu : blockMatVecMul B' u = X) :
    blockVecDot X v ≤ blockVecDot X u := by
  have h1 := hpsd (v - u)
  have hc := blockVecDot_blockMatVecMul_comm_of_isSymmetricBlockMat hB'sym v u
  simp only [blockMatVecMul_sub_blockVec, blockVecDot_sub_left_blockVec, blockVecDot_sub_right,
    hu] at h1
  rw [hu] at hc
  have h2 := hle v
  rw [hv] at h2
  have e1 := blockVecDot_comm X v
  have e2 := blockVecDot_comm X u
  linarith

/-- The conjugated matrix `G D G`. -/
def conjBlockMat (G D : BlockMat d) : BlockMat d :=
  ofFullBlockMat (toFullBlockMat G * toFullBlockMat D * toFullBlockMat G)

theorem blockMatVecMul_conjBlockMat (G D : BlockMat d) (X : BlockVec d) :
    blockMatVecMul (conjBlockMat G D) X =
      blockMatVecMul G (blockMatVecMul D (blockMatVecMul G X)) := by
  have h : toFullBlockVec (blockMatVecMul (conjBlockMat G D) X) =
      toFullBlockVec (blockMatVecMul G (blockMatVecMul D (blockMatVecMul G X))) := by
    simp only [conjBlockMat, toFullBlockVec_blockMatVecMul, toFullBlockMat_ofFullBlockMat,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h' := congrArg ofFullBlockVec h
  rwa [ofFullBlockVec_toFullBlockVec, ofFullBlockVec_toFullBlockVec] at h'

theorem blockVecDot_conjBlockMat {G D : BlockMat d} (hG : IsSymmetricBlockMat G)
    (X Y : BlockVec d) :
    blockVecDot X (blockMatVecMul (conjBlockMat G D) Y) =
      blockVecDot (blockMatVecMul G X) (blockMatVecMul D (blockMatVecMul G Y)) := by
  rw [blockMatVecMul_conjBlockMat, blockVecDot_blockMatVecMul_comm_of_isSymmetricBlockMat hG]
  exact blockVecDot_comm _ _

theorem isSymmetricBlockMat_conjBlockMat {G D : BlockMat d} (hG : IsSymmetricBlockMat G)
    (hD : IsSymmetricBlockMat D) : IsSymmetricBlockMat (conjBlockMat G D) := by
  intro α β
  rw [← blockBasis_pairing, ← blockBasis_pairing, blockVecDot_conjBlockMat hG,
    blockVecDot_conjBlockMat hG]
  exact blockVecDot_blockMatVecMul_comm_of_isSymmetricBlockMat hD _ _

/-- **The trace comparison**: for a symmetric positive semidefinite `D`, a symmetric `G` and a
matrix `Bn` with `G (Bn Y) = Y` and `|Bn Y|² ≤ K² |Y|²`,
`Σ_β e_β·De_β ≤ 2d K² Σ_α (Ge_α)·D(Ge_α)`. -/
theorem sum_basis_quad_le_of_conj {G D Bn : BlockMat d} {K : ℝ} (hG : IsSymmetricBlockMat G)
    (hD : IsSymmetricBlockMat D) (hD0 : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul D X))
    (hGB : ∀ Y : BlockVec d, blockMatVecMul G (blockMatVecMul Bn Y) = Y)
    (hB : ∀ Y : BlockVec d,
      blockVecDot (blockMatVecMul Bn Y) (blockMatVecMul Bn Y) ≤ K ^ 2 * blockVecDot Y Y) :
    ∑ β : BlockCoord d, blockVecDot (blockBasis β) (blockMatVecMul D (blockBasis β)) ≤
      (Fintype.card (BlockCoord d) : ℝ) * K ^ 2 * ∑ α : BlockCoord d,
        blockVecDot (blockMatVecMul G (blockBasis α))
          (blockMatVecMul D (blockMatVecMul G (blockBasis α))) := by
  have hM : IsSymmetricBlockMat (conjBlockMat G D) := isSymmetricBlockMat_conjBlockMat hG hD
  have hM0 : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul (conjBlockMat G D) X) :=
    fun X => by rw [blockVecDot_conjBlockMat hG]; exact hD0 _
  have htr : ∑ α : BlockCoord d,
        blockVecDot (blockBasis α) (blockMatVecMul (conjBlockMat G D) (blockBasis α)) =
      ∑ α : BlockCoord d, blockVecDot (blockMatVecMul G (blockBasis α))
        (blockMatVecMul D (blockMatVecMul G (blockBasis α))) :=
    Finset.sum_congr rfl fun α _ => blockVecDot_conjBlockMat hG _ _
  have htr0 : 0 ≤ ∑ α : BlockCoord d,
      blockVecDot (blockBasis α) (blockMatVecMul (conjBlockMat G D) (blockBasis α)) :=
    Finset.sum_nonneg fun α _ => hM0 _
  have each : ∀ β : BlockCoord d,
      blockVecDot (blockBasis β) (blockMatVecMul D (blockBasis β)) ≤
        K ^ 2 * ∑ α : BlockCoord d,
          blockVecDot (blockBasis α) (blockMatVecMul (conjBlockMat G D) (blockBasis α)) := fun β => by
    have h1 := quad_le_sum_basis hM hM0 (blockMatVecMul Bn (blockBasis β))
    have e : blockVecDot (blockMatVecMul Bn (blockBasis β))
        (blockMatVecMul (conjBlockMat G D) (blockMatVecMul Bn (blockBasis β))) =
        blockVecDot (blockBasis β) (blockMatVecMul D (blockBasis β)) := by
      rw [blockVecDot_conjBlockMat hG, hGB]
    have hx := hB (blockBasis β)
    rw [blockVecDot_blockBasis_self, mul_one] at hx
    rw [← e]
    exact h1.trans (mul_le_mul_of_nonneg_right hx htr0)
  calc ∑ β : BlockCoord d, blockVecDot (blockBasis β) (blockMatVecMul D (blockBasis β))
      ≤ ∑ _β : BlockCoord d, K ^ 2 * ∑ α : BlockCoord d,
          blockVecDot (blockBasis α) (blockMatVecMul (conjBlockMat G D) (blockBasis α)) :=
        Finset.sum_le_sum fun β _ => each β
    _ = (Fintype.card (BlockCoord d) : ℝ) * K ^ 2 * ∑ α : BlockCoord d,
          blockVecDot (blockMatVecMul G (blockBasis α))
            (blockMatVecMul D (blockMatVecMul G (blockBasis α))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, htr]
        ring

/-- One step of (2.59), for a single vector: with `Y = GX`,
`½ X·(A' - G')X + ½ X·(A - A')X + ½ (Y·BY - Y·B'Y) ≤ ½ X·(A - G)X`. -/
theorem half_excess_step {A A' B B' G G' : BlockMat d} (hBsym : IsSymmetricBlockMat B)
    (hB'sym : IsSymmetricBlockMat B')
    (hB'psd : ∀ Y : BlockVec d, 0 ≤ blockVecDot Y (blockMatVecMul B' Y))
    (hGinv : ∀ X : BlockVec d, blockMatVecMul B (blockMatVecMul G X) = X)
    (hG'inv : ∀ X : BlockVec d, blockMatVecMul B' (blockMatVecMul G' X) = X) (X : BlockVec d) :
    (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul A' X) - blockVecDot X (blockMatVecMul G' X)) +
      (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul A X) - blockVecDot X (blockMatVecMul A' X)) +
      (1 / 2 : ℝ) * (blockVecDot (blockMatVecMul G X) (blockMatVecMul B (blockMatVecMul G X)) -
        blockVecDot (blockMatVecMul G X) (blockMatVecMul B' (blockMatVecMul G X))) ≤
    (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul A X) - blockVecDot X (blockMatVecMul G X)) := by
  have h1 := blockQuad_completedSquare (A := A') hB'sym hG'inv X (blockMatVecMul G X)
  have h2 := blockQuad_completedSquare (A := A) hBsym hGinv X (blockMatVecMul G X)
  have h3 := hB'psd (blockMatVecMul G X - blockMatVecMul G' X)
  rw [sub_self, blockVecDot_zero_left] at h2
  linarith

/-- **(2.59)**, abstractly: for matrices `A ≥ A'`, `B ≥ B' ≥ 0`, with `G = B⁻¹`, `G' = B'⁻¹`
(symmetric inverses) and `B` bounded by `K`,
`c Σ_α (½ e_α·(A - A')e_α + ½ e_α·(B - B')e_α) ≤ Σ_α ½ e_α·(A - G)e_α - Σ_α ½ e_α·(A' - G')e_α`
with `c = ((2d + 1) K²)⁻¹`. -/
theorem excess_decrease_ge {A A' B B' G G' : BlockMat d} {K : ℝ} (hK : 1 ≤ K)
    (hBsym : IsSymmetricBlockMat B) (hB'sym : IsSymmetricBlockMat B')
    (hGsym : IsSymmetricBlockMat G)
    (hB'psd : ∀ Y : BlockVec d, 0 ≤ blockVecDot Y (blockMatVecMul B' Y))
    (hBB' : ∀ Y : BlockVec d,
      blockVecDot Y (blockMatVecMul B' Y) ≤ blockVecDot Y (blockMatVecMul B Y))
    (hAA' : ∀ X : BlockVec d,
      blockVecDot X (blockMatVecMul A' X) ≤ blockVecDot X (blockMatVecMul A X))
    (hGinv : ∀ X : BlockVec d, blockMatVecMul B (blockMatVecMul G X) = X)
    (hGB : ∀ X : BlockVec d, blockMatVecMul G (blockMatVecMul B X) = X)
    (hG'inv : ∀ X : BlockVec d, blockMatVecMul B' (blockMatVecMul G' X) = X)
    (hB0 : ∀ Y : BlockVec d, 0 ≤ blockVecDot Y (blockMatVecMul B Y))
    (hB1 : ∀ Y : BlockVec d, blockVecDot Y (blockMatVecMul B Y) ≤ K * blockVecDot Y Y) :
    (((Fintype.card (BlockCoord d) : ℝ) + 1) * K ^ 2)⁻¹ *
        ∑ α : BlockCoord d,
          ((1 / 2 : ℝ) * (blockVecDot (blockBasis α) (blockMatVecMul A (blockBasis α)) -
              blockVecDot (blockBasis α) (blockMatVecMul A' (blockBasis α))) +
            (1 / 2 : ℝ) * (blockVecDot (blockBasis α) (blockMatVecMul B (blockBasis α)) -
              blockVecDot (blockBasis α) (blockMatVecMul B' (blockBasis α)))) ≤
      ∑ α : BlockCoord d, (1 / 2 : ℝ) * (blockVecDot (blockBasis α) (blockMatVecMul A (blockBasis α)) -
          blockVecDot (blockBasis α) (blockMatVecMul G (blockBasis α))) -
        ∑ α : BlockCoord d, (1 / 2 : ℝ) * (blockVecDot (blockBasis α) (blockMatVecMul A' (blockBasis α)) -
          blockVecDot (blockBasis α) (blockMatVecMul G' (blockBasis α))) := by
  have hK0 : 0 < K := by linarith
  have hN0 : (0 : ℝ) ≤ (Fintype.card (BlockCoord d) : ℝ) := Nat.cast_nonneg _
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hden : 0 < ((Fintype.card (BlockCoord d) : ℝ) + 1) * K ^ 2 :=
    mul_pos (by linarith) (by linarith)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (((Fintype.card (BlockCoord d) : ℝ) + 1) * K ^ 2)⁻¹ :=
    ⟨_, rfl⟩
  rw [← hc₀]
  have hc₀0 : 0 < c₀ := by rw [hc₀]; exact inv_pos.2 hden
  have hc₀1 : c₀ ≤ 1 := by
    rw [hc₀]
    apply inv_le_one_of_one_le₀
    nlinarith [mul_nonneg hN0 (by linarith : (0 : ℝ) ≤ K ^ 2)]
  have hc₀ν : c₀ * ((Fintype.card (BlockCoord d) : ℝ) * K ^ 2) ≤ 1 := by
    calc c₀ * ((Fintype.card (BlockCoord d) : ℝ) * K ^ 2)
        ≤ c₀ * (((Fintype.card (BlockCoord d) : ℝ) + 1) * K ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hc₀0.le
      _ = 1 := by rw [hc₀]; exact inv_mul_cancel₀ hden.ne'
  obtain ⟨D, hDsym, hDq⟩ : ∃ D : BlockMat d, IsSymmetricBlockMat D ∧ ∀ X : BlockVec d,
      blockVecDot X (blockMatVecMul D X) =
        blockVecDot X (blockMatVecMul B X) - blockVecDot X (blockMatVecMul B' X) :=
    ⟨ofFullBlockMat (toFullBlockMat B - toFullBlockMat B'),
      isSymmetricBlockMat_ofFullBlockMat_sub hBsym hB'sym,
      fun X => blockVecDot_blockMatVecMul_ofFullBlockMat_sub B B' X⟩
  have hD0 : ∀ X : BlockVec d, 0 ≤ blockVecDot X (blockMatVecMul D X) := fun X => by
    rw [hDq]; linarith [hBB' X]
  have hBnorm : ∀ Y : BlockVec d,
      blockVecDot (blockMatVecMul B Y) (blockMatVecMul B Y) ≤ K ^ 2 * blockVecDot Y Y :=
    fun Y => blockNormSq_blockMatVecMul_le hBsym hB0 hB1 Y
  have htr := sum_basis_quad_le_of_conj hGsym hDsym hD0 hGB hBnorm
  have hSB : ∑ β : BlockCoord d, blockVecDot (blockBasis β) (blockMatVecMul D (blockBasis β)) =
      ∑ β : BlockCoord d, (blockVecDot (blockBasis β) (blockMatVecMul B (blockBasis β)) -
        blockVecDot (blockBasis β) (blockMatVecMul B' (blockBasis β))) :=
    Finset.sum_congr rfl fun β _ => hDq _
  have hSY : ∑ α : BlockCoord d, blockVecDot (blockMatVecMul G (blockBasis α))
        (blockMatVecMul D (blockMatVecMul G (blockBasis α))) =
      ∑ α : BlockCoord d, (blockVecDot (blockMatVecMul G (blockBasis α))
          (blockMatVecMul B (blockMatVecMul G (blockBasis α))) -
        blockVecDot (blockMatVecMul G (blockBasis α))
          (blockMatVecMul B' (blockMatVecMul G (blockBasis α)))) :=
    Finset.sum_congr rfl fun α _ => hDq _
  have hSY0 : 0 ≤ ∑ α : BlockCoord d, blockVecDot (blockMatVecMul G (blockBasis α))
        (blockMatVecMul D (blockMatVecMul G (blockBasis α))) :=
    Finset.sum_nonneg fun α _ => hD0 _
  have hSA0 : 0 ≤ ∑ α : BlockCoord d,
      (blockVecDot (blockBasis α) (blockMatVecMul A (blockBasis α)) -
        blockVecDot (blockBasis α) (blockMatVecMul A' (blockBasis α))) :=
    Finset.sum_nonneg fun α _ => sub_nonneg.2 (hAA' _)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun α _ =>
    half_excess_step (A := A) (A' := A') hBsym hB'sym hB'psd hGinv hG'inv (blockBasis α)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  rw [Finset.sum_add_distrib]
  simp only [← Finset.mul_sum] at hsum ⊢
  rw [hSB, hSY] at htr
  have h5 := mul_le_mul_of_nonneg_left htr hc₀0.le
  have h6 := mul_le_mul_of_nonneg_right hc₀ν hSY0
  have h7 := mul_le_of_le_one_left hSA0 hc₀1
  rw [hSY] at h6 hSY0
  nlinarith [h5, h6, h7, hsum]

end BlockAlgebra

/-! ## The quadratic forms of `A_n`, `B_n`, `Ā_n`, `Ā` -/

section Quadratic

open _root_.Homogenization

variable {d : ℕ} {Λ : ℝ} {P : Measure (GeneralCoefficientField d Λ)}

/-- `C⁻¹|X|² ≤ X·B_nX ≤ C|X|²` for `B_n = E[A*(□_n)⁻¹]`. -/
theorem expectedCoarseStarInv_quad_bounds [IsProbabilityMeasure P] (n : ℕ) (X : BlockVec d) :
    (blockBoundConst Λ)⁻¹ * blockVecDot X X ≤
        blockVecDot X (blockMatVecMul (expectedCoarseStarInv P n) X) ∧
      blockVecDot X (blockMatVecMul (expectedCoarseStarInv P n) X) ≤
        blockBoundConst Λ * blockVecDot X X :=
  expectedBlockMat_coarseStarInv_quad_bounds (triadicCubeDomain d n) X

theorem expectedCoarseMatrix_quad_nonneg [IsProbabilityMeasure P] (n : ℕ) (X : BlockVec d) :
    0 ≤ blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) :=
  (mul_nonneg (inv_nonneg.2 (blockBoundConst_pos Λ).le) (blockVecDot_nonneg X)).trans
    (expectedCoarseMatrix_quad_bounds n X).1

theorem expectedCoarseStarInv_quad_nonneg [IsProbabilityMeasure P] (n : ℕ) (X : BlockVec d) :
    0 ≤ blockVecDot X (blockMatVecMul (expectedCoarseStarInv P n) X) :=
  (mul_nonneg (inv_nonneg.2 (blockBoundConst_pos Λ).le) (blockVecDot_nonneg X)).trans
    (expectedCoarseStarInv_quad_bounds n X).1

/-- The facts on `Ā_n = E[A*(□_n)⁻¹]⁻¹`: `B_n` is invertible, `Ā_n` is symmetric and
`C⁻¹|X|² ≤ X·Ā_nX ≤ C|X|²`. -/
theorem averaged_facts (hP : GeneralLawHypotheses P) (n : ℕ) :
    IsUnit (toFullBlockMat (expectedCoarseStarInv P n)).det ∧
      IsSymmetricBlockMat (averagedBlockMatrix P (triadicCubeDomain d n)) ∧
      ∀ X : BlockVec d,
        (blockBoundConst Λ)⁻¹ * blockVecDot X X ≤
            blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) ∧
          blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) ≤
            blockBoundConst Λ * blockVecDot X X := by
  have : IsProbabilityMeasure P := hP.1
  exact blockMatInv_quad_bounds_of_inv_le (isSymmetricBlockMat_expectedCoarseStarInv (P := P) n)
    (one_le_blockBoundConst Λ) fun X => expectedCoarseStarInv_quad_bounds n X

theorem blockMatVecMul_expectedCoarseStarInv_averaged (hP : GeneralLawHypotheses P) (n : ℕ)
    (X : BlockVec d) :
    blockMatVecMul (expectedCoarseStarInv P n)
        (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) = X :=
  blockMatVecMul_blockMatInv_blockMatVecMul (averaged_facts hP n).1 X

theorem blockMatVecMul_averaged_expectedCoarseStarInv (hP : GeneralLawHypotheses P) (n : ℕ)
    (X : BlockVec d) :
    blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n))
        (blockMatVecMul (expectedCoarseStarInv P n) X) = X :=
  blockMatVecMul_blockMatVecMul_blockMatInv (averaged_facts hP n).1 X

theorem averaged_quad_nonneg (hP : GeneralLawHypotheses P) (n : ℕ) (X : BlockVec d) :
    0 ≤ blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) :=
  (mul_nonneg (inv_nonneg.2 (blockBoundConst_pos Λ).le) (blockVecDot_nonneg X)).trans
    ((averaged_facts hP n).2.2 X).1

/-- `E J(□_n, X, Ā_n X) = ½ X·(A_n - Ā_n)X`. -/
theorem integral_blockJ_averaged (hP : GeneralLawHypotheses P) (n : ℕ) (X : BlockVec d) :
    ∫ a, a.blockJ (triadicCube d n) X
        (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) ∂P =
      (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) -
        blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X)) := by
  have : IsProbabilityMeasure P := hP.1
  rw [integral_blockJ_triadicCube_eq, blockMatVecMul_expectedCoarseStarInv_averaged hP n X]
  have hc := blockVecDot_comm (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) X
  linarith

/-- `Ā_n ≤ A_n`, from `J ≥ 0`. -/
theorem averaged_quad_le (hP : GeneralLawHypotheses P) (n : ℕ) (X : BlockVec d) :
    blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) ≤
      blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) := by
  have h : 0 ≤ ∫ a, a.blockJ (triadicCube d n) X
      (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) ∂P :=
    integral_nonneg fun a => a.blockJ_triadicCube_nonneg n X
      (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X)
  rw [integral_blockJ_averaged hP n X] at h
  linarith

theorem quad_expectedCoarseMatrix_antitone (hP : GeneralLawHypotheses P) (X : BlockVec d) :
    Antitone fun n : ℕ => blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) :=
  antitone_nat_of_succ_le fun n => by
    have := expectedCoarseMatrix_loewner_succ_le hP n X
    show blockVecDot X (blockMatVecMul (expectedCoarseMatrix P (n + 1)) X) ≤
      blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X)
    linarith

theorem quad_expectedCoarseStarInv_succ_le (hP : GeneralLawHypotheses P) (n : ℕ)
    (X : BlockVec d) :
    blockVecDot X (blockMatVecMul (expectedCoarseStarInv P (n + 1)) X) ≤
      blockVecDot X (blockMatVecMul (expectedCoarseStarInv P n) X) := by
  have := expectedCoarseStarInv_loewner_succ_le hP n X
  linarith

theorem quad_expectedCoarseMatrix_succ_le (hP : GeneralLawHypotheses P) (n : ℕ)
    (X : BlockVec d) :
    blockVecDot X (blockMatVecMul (expectedCoarseMatrix P (n + 1)) X) ≤
      blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) := by
  have := expectedCoarseMatrix_loewner_succ_le hP n X
  linarith

/-- `Ā_n ≤ Ā_{n+1}` (the inverse is order reversing). -/
theorem quad_averaged_succ_le (hP : GeneralLawHypotheses P) (n : ℕ) (X : BlockVec d) :
    blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) ≤
      blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d (n + 1))) X) := by
  have : IsProbabilityMeasure P := hP.1
  exact blockVecDot_le_of_loewner_inv (isSymmetricBlockMat_expectedCoarseStarInv (P := P) (n + 1))
    (expectedCoarseStarInv_quad_nonneg (n + 1)) (quad_expectedCoarseStarInv_succ_le hP n)
    (blockMatVecMul_expectedCoarseStarInv_averaged hP n X)
    (blockMatVecMul_expectedCoarseStarInv_averaged hP (n + 1) X)

theorem quad_averaged_monotone (hP : GeneralLawHypotheses P) (X : BlockVec d) :
    Monotone fun n : ℕ =>
      blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) :=
  monotone_nat_of_le_succ fun n => quad_averaged_succ_le hP n X

theorem effective_quad_tendsto (hP : GeneralLawHypotheses P) (X : BlockVec d) :
    Tendsto (fun n : ℕ => blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X)) atTop
      (𝓝 (blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X))) :=
  tendsto_blockVecDot_blockMatVecMul (tendsto_blockMatEntry_effectiveBlockMatrix hP) X

/-- `Ā ≤ A_n`. -/
theorem effective_quad_le (hP : GeneralLawHypotheses P) (n : ℕ) (X : BlockVec d) :
    blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) ≤
      blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) :=
  le_of_tendsto (effective_quad_tendsto hP X)
    (eventually_atTop.2 ⟨n, fun _ hm => quad_expectedCoarseMatrix_antitone hP X hm⟩)

/-- `Ā_n ≤ Ā`. -/
theorem averaged_quad_le_effective (hP : GeneralLawHypotheses P) (n : ℕ) (X : BlockVec d) :
    blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) ≤
      blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) :=
  ge_of_tendsto (effective_quad_tendsto hP X)
    (eventually_atTop.2 ⟨n, fun m hm => (quad_averaged_monotone hP X hm).trans
      (averaged_quad_le hP m X)⟩)

/-- `X·ĀX ≤ C|X|²`. -/
theorem effective_quad_le_const (hP : GeneralLawHypotheses P) (X : BlockVec d) :
    blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) ≤
      blockBoundConst Λ * blockVecDot X X := by
  have : IsProbabilityMeasure P := hP.1
  exact le_of_tendsto (effective_quad_tendsto hP X)
    (Eventually.of_forall fun n => (expectedCoarseMatrix_quad_bounds n X).2)

theorem isSymmetricBlockMat_effective (hP : GeneralLawHypotheses P) :
    IsSymmetricBlockMat (effectiveBlockMatrix P) := by
  obtain ⟨_, _, h⟩ := effectiveBlockMatrix_holds d Λ
  exact (h P hP).2.1

end Quadratic

/-! ## The excess sequence `F_n` -/

section Excess

open _root_.Homogenization

variable {d : ℕ} {Λ : ℝ} {P : Measure (GeneralCoefficientField d Λ)}

/-- **The sequence `F_n`** of the proof of Proposition 2.11, (2.57):
`F_n = Σ_α E J(□_n, e_α, Ā_n e_α) = Σ_α ½ e_α·(E[A(□_n)] - Ā_n)e_α` over the basis of `ℝ^{2d}`. -/
def blockExcessSum (P : Measure (GeneralCoefficientField d Λ)) (n : ℕ) : ℝ :=
  ∑ α : BlockCoord d, (1 / 2 : ℝ) *
    (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P n) (blockBasis α)) -
      blockVecDot (blockBasis α)
        (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) (blockBasis α)))

/-- The contraction constant `((2d + 1) C²)⁻¹` of (2.59). -/
def excessContraction (d : ℕ) (Λ : ℝ) : ℝ :=
  (((Fintype.card (BlockCoord d) : ℝ) + 1) * blockBoundConst Λ ^ 2)⁻¹

theorem excessContraction_pos (d : ℕ) (Λ : ℝ) : 0 < excessContraction d Λ := by
  unfold excessContraction
  have hK := blockBoundConst_pos Λ
  have hN : (0 : ℝ) ≤ (Fintype.card (BlockCoord d) : ℝ) := Nat.cast_nonneg _
  exact inv_pos.2 (mul_pos (by linarith) (pow_pos hK 2))

theorem blockExcessSum_nonneg (hP : GeneralLawHypotheses P) (n : ℕ) : 0 ≤ blockExcessSum P n :=
  Finset.sum_nonneg fun α _ =>
    mul_nonneg (by norm_num) (sub_nonneg.2 (averaged_quad_le hP n _))

theorem blockExcessSum_zero_le (hP : GeneralLawHypotheses P) :
    blockExcessSum P 0 ≤ (Fintype.card (BlockCoord d) : ℝ) * blockBoundConst Λ := by
  have : IsProbabilityMeasure P := hP.1
  have hK := blockBoundConst_pos Λ
  unfold blockExcessSum
  calc ∑ α : BlockCoord d, (1 / 2 : ℝ) *
        (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P 0) (blockBasis α)) -
          blockVecDot (blockBasis α)
            (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d 0)) (blockBasis α)))
      ≤ ∑ _α : BlockCoord d, blockBoundConst Λ := by
        refine Finset.sum_le_sum fun α _ => ?_
        have h1 := (expectedCoarseMatrix_quad_bounds (P := P) 0 (blockBasis α)).2
        rw [blockVecDot_blockBasis_self, mul_one] at h1
        have h2 := averaged_quad_nonneg hP 0 (blockBasis α)
        linarith
    _ = (Fintype.card (BlockCoord d) : ℝ) * blockBoundConst Λ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **(2.59)**: `F_n - F_{n+1} ≥ c τ_n`. -/
theorem blockExcessSum_defect_le (hP : GeneralLawHypotheses P) (n : ℕ) :
    excessContraction d Λ * blockSubadditivityDefect P n ≤
      blockExcessSum P n - blockExcessSum P (n + 1) := by
  have : IsProbabilityMeasure P := hP.1
  have hgen := excess_decrease_ge (A := expectedCoarseMatrix P n)
    (A' := expectedCoarseMatrix P (n + 1)) (B := expectedCoarseStarInv P n)
    (B' := expectedCoarseStarInv P (n + 1))
    (G := averagedBlockMatrix P (triadicCubeDomain d n))
    (G' := averagedBlockMatrix P (triadicCubeDomain d (n + 1))) (K := blockBoundConst Λ)
    (one_le_blockBoundConst Λ) (isSymmetricBlockMat_expectedCoarseStarInv (P := P) n)
    (isSymmetricBlockMat_expectedCoarseStarInv (P := P) (n + 1))
    (averaged_facts hP n).2.1 (expectedCoarseStarInv_quad_nonneg (n + 1))
    (quad_expectedCoarseStarInv_succ_le hP n) (quad_expectedCoarseMatrix_succ_le hP n)
    (blockMatVecMul_expectedCoarseStarInv_averaged hP n)
    (blockMatVecMul_averaged_expectedCoarseStarInv hP n)
    (blockMatVecMul_expectedCoarseStarInv_averaged hP (n + 1))
    (expectedCoarseStarInv_quad_nonneg n) (fun Y => (expectedCoarseStarInv_quad_bounds n Y).2)
  have hτ := blockSubadditivityDefect_le_sum_basis hP n
  have hτ' : blockSubadditivityDefect P n ≤ ∑ α : BlockCoord d,
      ((1 / 2 : ℝ) * (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P n)
            (blockBasis α)) -
          blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P (n + 1))
            (blockBasis α))) +
        (1 / 2 : ℝ) * (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseStarInv P n)
            (blockBasis α)) -
          blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseStarInv P (n + 1))
            (blockBasis α)))) := by
    refine hτ.trans (le_of_eq (Finset.sum_congr rfl fun α _ => ?_))
    rw [integral_blockJ_triadicCube_sub_zero_right, integral_blockJ_triadicCube_sub_zero_left]
  have hc := (excessContraction_pos d Λ).le
  unfold excessContraction at hc ⊢
  exact (mul_le_mul_of_nonneg_left hτ' hc).trans hgen

/-- `E J(□_n, X, ĀX) ≤ ½ (1 + C²) X·(A_n - Ā_n)X`: the completed square in the second variable
and the comparison `Ā_n ≤ Ā ≤ A_n`. -/
theorem integral_blockJ_effective_le (hP : GeneralLawHypotheses P) (n : ℕ) (X : BlockVec d) :
    ∫ a, a.blockJ (triadicCube d n) X (blockMatVecMul (effectiveBlockMatrix P) X) ∂P ≤
      (1 / 2 : ℝ) * (1 + blockBoundConst Λ ^ 2) *
        (blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) -
          blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X)) := by
  have : IsProbabilityMeasure P := hP.1
  have hGsym := (averaged_facts hP n).2.1
  have hBsym := isSymmetricBlockMat_expectedCoarseStarInv (P := P) n
  have hK0 : 0 ≤ blockBoundConst Λ := (blockBoundConst_pos Λ).le
  obtain ⟨N, hNsym, hNq, hNv⟩ : ∃ N : BlockMat d, IsSymmetricBlockMat N ∧
      (∀ Y : BlockVec d, blockVecDot Y (blockMatVecMul N Y) =
        blockVecDot Y (blockMatVecMul (effectiveBlockMatrix P) Y) -
          blockVecDot Y (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Y)) ∧
      (∀ Y : BlockVec d, blockMatVecMul N Y = blockMatVecMul (effectiveBlockMatrix P) Y -
        blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Y) :=
    ⟨ofFullBlockMat (toFullBlockMat (effectiveBlockMatrix P) -
        toFullBlockMat (averagedBlockMatrix P (triadicCubeDomain d n))),
      isSymmetricBlockMat_ofFullBlockMat_sub (isSymmetricBlockMat_effective hP) hGsym,
      fun Y => blockVecDot_blockMatVecMul_ofFullBlockMat_sub _ _ Y,
      fun Y => blockMatVecMul_ofFullBlockMat_sub _ _ Y⟩
  have hN0 : ∀ Y : BlockVec d, 0 ≤ blockVecDot Y (blockMatVecMul N Y) := fun Y => by
    rw [hNq]; linarith [averaged_quad_le_effective hP n Y]
  have hN1 : ∀ Y : BlockVec d,
      blockVecDot Y (blockMatVecMul N Y) ≤ blockBoundConst Λ * blockVecDot Y Y := fun Y => by
    rw [hNq]; linarith [effective_quad_le_const hP Y, averaged_quad_nonneg hP n Y]
  have h1 := blockNormSq_le_mul_quad hNsym hK0 hN0 hN1 X
  have hq := blockQuad_completedSquare (A := expectedCoarseMatrix P n) hBsym
    (blockMatVecMul_expectedCoarseStarInv_averaged hP n) X (blockMatVecMul (effectiveBlockMatrix P) X)
  rw [← hNv X] at hq
  have hB1 := (expectedCoarseStarInv_quad_bounds (P := P) n (blockMatVecMul N X)).2
  have hX3 : blockVecDot X (blockMatVecMul N X) ≤
      blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) -
        blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) := by
    rw [hNq]; linarith [effective_quad_le hP n X]
  rw [integral_blockJ_triadicCube_eq]
  have e1 : blockVecDot (blockMatVecMul N X) (blockMatVecMul (expectedCoarseStarInv P n)
      (blockMatVecMul N X)) ≤ blockBoundConst Λ * (blockBoundConst Λ *
        blockVecDot X (blockMatVecMul N X)) :=
    hB1.trans (mul_le_mul_of_nonneg_left h1 hK0)
  have e2 := mul_le_mul_of_nonneg_left hX3 (mul_nonneg hK0 hK0)
  nlinarith [hq, e1, e2]

/-- `E J(□_n, X, ĀX) ≤ (1 + C²) F_n` for `X ∈ B₁`. -/
theorem integral_blockJ_effective_le_blockExcessSum (hP : GeneralLawHypotheses P) (n : ℕ)
    {X : BlockVec d} (hX : X ∈ blockUnitBall d) :
    ∫ a, a.blockJ (triadicCube d n) X (blockMatVecMul (effectiveBlockMatrix P) X) ∂P ≤
      (1 + blockBoundConst Λ ^ 2) * blockExcessSum P n := by
  have : IsProbabilityMeasure P := hP.1
  have h := integral_blockJ_effective_le hP n X
  have hq := quad_sub_le_sum_basis (isSymmetricBlockMat_expectedCoarseMatrix (P := P) n)
    (averaged_facts hP n).2.1 (fun Y => averaged_quad_le hP n Y) X
  have hX1 : blockVecDot X X ≤ 1 := (mem_blockUnitBall_iff.1 hX).le
  have hS : 0 ≤ ∑ α : BlockCoord d,
      (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P n) (blockBasis α)) -
        blockVecDot (blockBasis α)
          (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) (blockBasis α))) :=
    Finset.sum_nonneg fun α _ => sub_nonneg.2 (averaged_quad_le hP n _)
  have hE := hq.trans (mul_le_of_le_one_left hS hX1)
  have hF : blockExcessSum P n = (1 / 2 : ℝ) * ∑ α : BlockCoord d,
      (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P n) (blockBasis α)) -
        blockVecDot (blockBasis α)
          (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) (blockBasis α))) := by
    unfold blockExcessSum
    rw [Finset.mul_sum]
  rw [hF]
  have hc : 0 ≤ (1 / 2 : ℝ) * (1 + blockBoundConst Λ ^ 2) := by positivity
  calc _ ≤ _ := h
    _ ≤ (1 / 2 : ℝ) * (1 + blockBoundConst Λ ^ 2) * ∑ α : BlockCoord d,
        (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P n) (blockBasis α)) -
          blockVecDot (blockBasis α)
            (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) (blockBasis α))) :=
        mul_le_mul_of_nonneg_left hE hc
    _ = _ := by ring

/-- **Lemma 10.16 controls `F_n`**: if `E J(□_n, ½ e_α, Ā_n (½ e_α)) ≤ R` for every `α`, then
`F_n ≤ 2d · 4R`. -/
theorem blockExcessSum_le_of_integral_bound (hP : GeneralLawHypotheses P) (n : ℕ) {R : ℝ}
    (h : ∀ α : BlockCoord d, ∫ a, a.blockJ (triadicCube d n) ((1 / 2 : ℝ) • blockBasis α)
        (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n))
          ((1 / 2 : ℝ) • blockBasis α)) ∂P ≤ R) :
    blockExcessSum P n ≤ (Fintype.card (BlockCoord d) : ℝ) * (4 * R) := by
  calc blockExcessSum P n ≤ ∑ _α : BlockCoord d, 4 * R := by
        unfold blockExcessSum
        refine Finset.sum_le_sum fun α _ => ?_
        have hα := h α
        rw [integral_blockJ_averaged hP n] at hα
        simp only [blockQuad_smul] at hα
        have e : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
        rw [e] at hα
        linarith
    _ = (Fintype.card (BlockCoord d) : ℝ) * (4 * R) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Excess

/-! ## The iteration -/

section Main

open _root_.Homogenization

/-- **The decay of `E J(□_n, X, ĀX)`**: Lemma 10.16, iterated as in the proof of Proposition 2.11,
gives `E[J(□_n, X, ĀX)] ≤ C 3^{-nα}`. The sequence `F_n` (`blockExcessSum`) satisfies `F_n ≥ 0`,
`F_n - F_{n+1} ≥ c τ_n` (2.59), `F_n ≤ C (3^{-κn} + Σ_m 3^{-κ(n-m)} τ_m)` (Lemma 10.16 on the basis)
and `F_0 ≤ C`, hence decays geometrically (`exists_geometric_decay_of_recursion`), and
`E J(□_n, X, ĀX) ≤ (1 + C²) F_n`. -/
theorem expected_blockJ_decay_of_lemma_10_16 (d : ℕ) (Λ : ℝ) :
    lemma_10_16_statement d → expected_blockJ_decay_statement d Λ := by
  intro h16
  obtain ⟨κ, hκ, hall⟩ := h16
  obtain ⟨C₁, hC₁, h16P⟩ := hall Λ
  have hK1 : 1 ≤ blockBoundConst Λ := one_le_blockBoundConst Λ
  have hN0 : (0 : ℝ) ≤ (Fintype.card (BlockCoord d) : ℝ) := Nat.cast_nonneg _
  have hρ0 : (0 : ℝ) < (3 : ℝ) ^ (-κ) := Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : (3 : ℝ) ^ (-κ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.sqrt ((3 : ℝ) ^ (-κ)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 hρ0
  have hr1 : r < 1 := by
    rw [hr]; exact (Real.sqrt_lt_sqrt hρ0.le hρ1).trans_eq Real.sqrt_one
  have hr2 : r ^ 2 = (3 : ℝ) ^ (-κ) := by rw [hr]; exact Real.sq_sqrt hρ0.le
  have hC₂ : (0 : ℝ) < 4 * ((Fintype.card (BlockCoord d) : ℝ) + 1) * (C₁ + 1) := by positivity
  have hC₃ : (0 : ℝ) ≤ (Fintype.card (BlockCoord d) : ℝ) * blockBoundConst Λ :=
    mul_nonneg hN0 (blockBoundConst_pos Λ).le
  obtain ⟨θ, B, hθ0, hθ1, hB0, hdec⟩ := exists_geometric_decay_of_recursion hr0 hr1
    (excessContraction_pos d Λ) hC₂ hC₃
  obtain ⟨α, hα0, hα2, hθα⟩ := exists_rpow_decay_of_lt_one hθ0 hθ1
  refine ⟨α, (1 + blockBoundConst Λ ^ 2) * B, hα0, hα2, by positivity, ?_⟩
  intro P hP n X hX
  have hprob : IsProbabilityMeasure P := hP.1
  refine ⟨integrable_blockJ (triadicCubeDomain d n) X _, ?_⟩
  have h2 : ∀ m : ℕ, blockExcessSum P m ≤ 4 * ((Fintype.card (BlockCoord d) : ℝ) + 1) * (C₁ + 1) *
      ((r ^ 2) ^ m + geomWeightedSum (r ^ 2) (blockSubadditivityDefect P) m) := by
    intro m
    have hmem : ∀ α : BlockCoord d, (1 / 2 : ℝ) • blockBasis α ∈ blockUnitBall d := fun α => by
      rw [mem_blockUnitBall_iff, blockNormSq_smul, blockVecDot_blockBasis_self]
      norm_num
    have hbd := blockExcessSum_le_of_integral_bound hP m
      (R := C₁ * (3 : ℝ) ^ (-(κ * m)) + C₁ * ∑ k ∈ Finset.range (m + 1),
        (3 : ℝ) ^ (-(κ * ((m : ℝ) - k))) * blockSubadditivityDefect P k)
      fun α => (h16P P hP m _ (hmem α)).2
    rw [rpow_sum_eq_geomWeightedSum, ← hr2] at hbd
    have hnn : 0 ≤ (r ^ 2) ^ m + geomWeightedSum (r ^ 2) (blockSubadditivityDefect P) m :=
      add_nonneg (pow_nonneg (sq_nonneg r) m)
        (geomWeightedSum_nonneg (sq_nonneg r) (blockSubadditivityDefect_nonneg hP) m)
    have hpos : 0 ≤ 4 * ((Fintype.card (BlockCoord d) : ℝ) + C₁ + 1) := by positivity
    nlinarith [mul_nonneg hpos hnn, hbd]
  have hF := hdec (blockExcessSum P) (blockSubadditivityDefect P) (blockExcessSum_nonneg hP)
    (blockSubadditivityDefect_nonneg hP) (blockExcessSum_defect_le hP) h2
    (blockExcessSum_zero_le hP) n
  calc ∫ a, a.blockJ (triadicCube d n) X
        (blockMatVecMul (effectiveBlockMatrix P) X) ∂P
      ≤ (1 + blockBoundConst Λ ^ 2) * blockExcessSum P n :=
        integral_blockJ_effective_le_blockExcessSum hP n hX
    _ ≤ (1 + blockBoundConst Λ ^ 2) * (B * θ ^ n) :=
        mul_le_mul_of_nonneg_left hF (by positivity)
    _ ≤ (1 + blockBoundConst Λ ^ 2) * (B * (3 : ℝ) ^ (-((n : ℝ) * α))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hθα n) hB0) (by positivity)
    _ = (1 + blockBoundConst Λ ^ 2) * B * (3 : ℝ) ^ (-((n : ℝ) * α)) := by ring

end Main

end QSH
