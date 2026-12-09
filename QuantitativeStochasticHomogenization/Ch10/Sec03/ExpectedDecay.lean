import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1014
import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1012
import QuantitativeStochasticHomogenization.Ch10.Sec03.HatNegativeEstimate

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
  `B_n = E[A*(□_n)⁻¹]`, `Ā_n = B_n⁻¹`): the completed square and the trace comparison used for (2.59).
* The sequence `F_n = Σ_α ½ e_α·(A_n - Ā_n)e_α` over the basis of `ℝ^{2d}`: it is controlled by
  Lemma 10.16 (`blockExcessSum_le_of_integral_bound`), satisfies (2.59) (`blockExcessSum_defect_le`)
  and dominates `½ X·(A_n - Ā_n)X` for `|X| ≤ 1` (`half_quad_sub_le_blockExcessSum`).
* The passage to the limit matrix as printed (AKM 4759-4790, transposed): `τ_n ≤ c⁻¹ F_n`
  (`blockSubadditivityDefect_le_blockExcessSum`); (2.44) for `Ā_n` (`blockNormSq_averaged_sub_le`,
  from `blockVecDot_meanVec_sub_le`); the limit `Ã` of `Ā_n` (`exists_blockMat_limit`); (2.63) for `Ã`
  from (2.46) and (2.56) (`integral_blockJ_le_of_blockNormSq_sub_le`); Lemma 10.12 in expectation and
  the identification `Ã = Ā` by (10.47) (`effectiveBlockMatrix_eq_of_integral_blockJ_le`), with the
  field viewed in `Ω(max(Λ, C))` (`relaxEllipticity`) and the trace bound for the supremum over `B₁`
  (`blockJ_effective_le_sum_basis`).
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

/-- `½ X·(A_n - Ā_n)X ≤ F_n` for `|X| ≤ 1` ((2.58)). -/
theorem half_quad_sub_le_blockExcessSum (hP : GeneralLawHypotheses P) (n : ℕ) {X : BlockVec d}
    (hX : blockVecDot X X ≤ 1) :
    (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) -
        blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X)) ≤
      blockExcessSum P n := by
  have : IsProbabilityMeasure P := hP.1
  have hq := quad_sub_le_sum_basis (isSymmetricBlockMat_expectedCoarseMatrix (P := P) n)
    (averaged_facts hP n).2.1 (fun Y => averaged_quad_le hP n Y) X
  have hS : 0 ≤ ∑ α : BlockCoord d,
      (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P n) (blockBasis α)) -
        blockVecDot (blockBasis α)
          (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) (blockBasis α))) :=
    Finset.sum_nonneg fun α _ => sub_nonneg.2 (averaged_quad_le hP n _)
  have hE := hq.trans (mul_le_of_le_one_left hS hX)
  have hF : blockExcessSum P n = (1 / 2 : ℝ) * ∑ α : BlockCoord d,
      (blockVecDot (blockBasis α) (blockMatVecMul (expectedCoarseMatrix P n) (blockBasis α)) -
        blockVecDot (blockBasis α)
          (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) (blockBasis α))) := by
    unfold blockExcessSum
    rw [Finset.mul_sum]
  rw [hF]
  linarith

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

/-! ## Fields with a larger ellipticity constant, and the trace bound -/

section Trace

open _root_.Homogenization

variable {d : ℕ} {Λ : ℝ}

/-- A field of `Ω(Λ)` is a field of `Ω(Λ')` for `Λ ≤ Λ'`: the same coefficients. -/
def GeneralCoefficientField.relaxEllipticity {Λ' : ℝ} (h : Λ ≤ Λ')
    (a : GeneralCoefficientField d Λ) : GeneralCoefficientField d Λ' where
  field := a.field
  aestronglyMeasurable := a.aestronglyMeasurable
  elliptic := fun x ξ => ⟨(a.elliptic x ξ).1,
    (a.elliptic x ξ).2.trans (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))⟩

theorem GeneralCoefficientField.relaxEllipticity_doubleJ {Λ' : ℝ} (h : Λ ≤ Λ')
    (a : GeneralCoefficientField d Λ) (U : Set (Vec d)) (p q qs ps : Vec d) :
    (a.relaxEllipticity h).doubleJ U p q qs ps = a.doubleJ U p q qs ps :=
  rfl

/-- **The trace bound**: for a symmetric `Ā`, the nonnegative quadratic form `X ↦ J(D, X, ĀX)`
satisfies `J(D, X, ĀX) ≤ |X|² Σ_α J(D, e_α, Ā e_α)`. -/
theorem GeneralCoefficientField.blockJ_effective_le_sum_basis (a : GeneralCoefficientField d Λ)
    (D : _root_.Homogenization.Book.Ch02.Domain d) {Ab : BlockMat d} (hAb : IsSymmetricBlockMat Ab) {X : BlockVec d}
    (hX : blockVecDot X X ≤ 1) :
    a.blockJ (D : Set (Vec d)) X (blockMatVecMul Ab X) ≤
      ∑ α, a.blockJ (D : Set (Vec d)) (blockBasis α) (blockMatVecMul Ab (blockBasis α)) := by
  have hA := isSymm_toFullBlockMat_of_isSymmetricBlockMat (a.isSymmetricBlockMat_coarseMatrix D)
  have hB := isSymm_toFullBlockMat_of_isSymmetricBlockMat (a.isSymmetricBlockMat_coarseStarInv D)
  have hC := isSymm_toFullBlockMat_of_isSymmetricBlockMat hAb
  have hCBC :
      (toFullBlockMat Ab * toFullBlockMat (a.coarseStarInv D) * toFullBlockMat Ab).IsSymm := by
    unfold Matrix.IsSymm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hC.eq, hB.eq, Matrix.mul_assoc]
  have hdot : ∀ y w : BlockCoord d → ℝ,
      dotProduct y (Matrix.mulVec (toFullBlockMat Ab) w) =
        dotProduct (Matrix.mulVec (toFullBlockMat Ab) y) w := by
    intro y w
    have h := Matrix.vecMul_transpose (toFullBlockMat Ab) y
    rw [hC.eq] at h
    rw [Matrix.dotProduct_mulVec, h]
  have hquad : ∀ (N : BlockMat d) (Y : BlockVec d), blockVecDot Y (blockMatVecMul N Y) =
      dotProduct (toFullBlockVec Y) (Matrix.mulVec (toFullBlockMat N) (toFullBlockVec Y)) := by
    intro N Y
    rw [← dotProduct_toFullBlockVec, toFullBlockVec_blockMatVecMul]
  obtain ⟨M, hMdef⟩ : ∃ M : BlockMat d, M = ofFullBlockMat ((1 / 2 : ℝ) •
      toFullBlockMat (a.coarseMatrix D) + (1 / 2 : ℝ) • (toFullBlockMat Ab *
        toFullBlockMat (a.coarseStarInv D) * toFullBlockMat Ab) - toFullBlockMat Ab) := ⟨_, rfl⟩
  have hMf : toFullBlockMat M = (1 / 2 : ℝ) • toFullBlockMat (a.coarseMatrix D) +
      (1 / 2 : ℝ) • (toFullBlockMat Ab * toFullBlockMat (a.coarseStarInv D) * toFullBlockMat Ab) -
        toFullBlockMat Ab := by
    rw [hMdef, toFullBlockMat_ofFullBlockMat]
  have hMsym : IsSymmetricBlockMat M := by
    rw [hMdef]
    exact isSymmetricBlockMat_of_isSymm (((hA.smul _).add (hCBC.smul _)).sub hC)
  have hq : ∀ Y : BlockVec d,
      blockVecDot Y (blockMatVecMul M Y) = a.blockJ (D : Set (Vec d)) Y (blockMatVecMul Ab Y) := by
    intro Y
    rw [a.blockJ_eq_blockQuad D, hquad M Y, hquad (a.coarseMatrix D) Y,
      hquad (a.coarseStarInv D) (blockMatVecMul Ab Y),
      ← dotProduct_toFullBlockVec Y (blockMatVecMul Ab Y), toFullBlockVec_blockMatVecMul Ab Y,
      hMf]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec]
    rw [hdot (toFullBlockVec Y)
      (Matrix.mulVec (toFullBlockMat (a.coarseStarInv D))
        (Matrix.mulVec (toFullBlockMat Ab) (toFullBlockVec Y)))]
  have h0 : ∀ Y : BlockVec d, 0 ≤ blockVecDot Y (blockMatVecMul M Y) := fun Y => by
    rw [hq Y]
    exact a.blockJ_nonneg D Y _
  have h := quad_le_sum_basis hMsym h0 X
  simp only [hq] at h
  have hS : 0 ≤ ∑ α, a.blockJ (D : Set (Vec d)) (blockBasis α)
      (blockMatVecMul Ab (blockBasis α)) :=
    Finset.sum_nonneg fun α _ => a.blockJ_nonneg D _ _
  exact h.trans (mul_le_of_le_one_left hS hX)

end Trace

/-! ## The passage to the limit matrix -/

section Limit

open _root_.Homogenization

variable {d : ℕ} {Λ : ℝ} {P : Measure (GeneralCoefficientField d Λ)}

/-- `τ_n ≤ c⁻¹ F_n`, from (2.59) and `F_{n+1} ≥ 0`. -/
theorem blockSubadditivityDefect_le_blockExcessSum (hP : GeneralLawHypotheses P) (n : ℕ) :
    excessContraction d Λ * blockSubadditivityDefect P n ≤ blockExcessSum P n := by
  linarith [blockExcessSum_defect_le hP n, blockExcessSum_nonneg hP (n + 1)]

/-- `|Ā_n Y|² ≤ C² |Y|²`. -/
theorem blockNormSq_averaged_le (hP : GeneralLawHypotheses P) (n : ℕ) (Y : BlockVec d) :
    blockVecDot (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Y)
        (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Y) ≤
      blockBoundConst Λ ^ 2 * blockVecDot Y Y :=
  blockNormSq_blockMatVecMul_le (averaged_facts hP n).2.1 (averaged_quad_nonneg hP n)
    (fun X => ((averaged_facts hP n).2.2 X).2) Y

/-- **(2.44) for `Ā_n`**: for `k ≤ n` and `|X| ≤ 1`,
`|Ā_n X - Ā_k X|² ≤ 8 C⁵ Σ_{j=k}^{n-1} τ_j`, from (2.44) for `Ā_n⁻¹ = E[A*(□_n)⁻¹]`
(`blockVecDot_meanVec_sub_le`) and `Ā_n - Ā_k = Ā_k (Ā_k⁻¹ - Ā_n⁻¹) Ā_n`. -/
theorem blockNormSq_averaged_sub_le (hP : GeneralLawHypotheses P) {k n : ℕ} (hkn : k ≤ n)
    {X : BlockVec d} (hX : blockVecDot X X ≤ 1) :
    blockVecDot (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X -
        blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d k)) X)
      (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X -
        blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d k)) X) ≤
      8 * blockBoundConst Λ ^ 5 * ∑ j ∈ Finset.Ico k n, blockSubadditivityDefect P j := by
  have : IsProbabilityMeasure P := hP.1
  have hK0 : 0 < blockBoundConst Λ := blockBoundConst_pos Λ
  have h2K : (2 * blockBoundConst Λ) ≠ 0 := by positivity
  obtain ⟨W, hW⟩ : ∃ W : BlockVec d,
      W = blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : BlockVec d, Y = (2 * blockBoundConst Λ)⁻¹ • W := ⟨_, rfl⟩
  have hWY : W = (2 * blockBoundConst Λ) • Y := by
    rw [hY, smul_smul, mul_inv_cancel₀ h2K, one_smul]
  have hWW : blockVecDot W W ≤ blockBoundConst Λ ^ 2 := by
    have h1 := blockNormSq_averaged_le hP n X
    rw [← hW] at h1
    exact h1.trans (mul_le_of_le_one_right (sq_nonneg _) hX)
  have hYB : Y ∈ blockUnitBall d := by
    rw [mem_blockUnitBall_iff, hY, blockNormSq_smul]
    have h1 : ((2 * blockBoundConst Λ)⁻¹) ^ 2 * blockVecDot W W ≤
        ((2 * blockBoundConst Λ)⁻¹) ^ 2 * blockBoundConst Λ ^ 2 :=
      mul_le_mul_of_nonneg_left hWW (sq_nonneg _)
    have h2 : (2 * blockBoundConst Λ)⁻¹ * blockBoundConst Λ = 1 / 2 := by
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ hK0.ne', mul_one]
      norm_num
    have h3 : ((2 * blockBoundConst Λ)⁻¹) ^ 2 * blockBoundConst Λ ^ 2 = 1 / 4 := by
      rw [← mul_pow, h2]
      norm_num
    linarith
  -- (2.44) for `E[A*(□_·)⁻¹]` at `Y`
  have h44 := blockVecDot_meanVec_sub_le hP hkn 0 hYB
  have hmv : meanVec P (triadicCubeDomain d k) 0 Y - meanVec P (triadicCubeDomain d n) 0 Y =
      blockMatVecMul (expectedCoarseStarInv P k) Y -
        blockMatVecMul (expectedCoarseStarInv P n) Y := by
    unfold meanVec expectedCoarseStarInv
    simp only [sub_zero]
  rw [hmv] at h44
  -- `Ā_n X - Ā_k X = Ā_k (E[A*(□_k)⁻¹] - E[A*(□_n)⁻¹]) Ā_n X`
  have hdiff : blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X -
      blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d k)) X =
      blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d k))
        ((2 * blockBoundConst Λ) • (blockMatVecMul (expectedCoarseStarInv P k) Y -
          blockMatVecMul (expectedCoarseStarInv P n) Y)) := by
    rw [smul_sub, ← blockMatVecMul_smul, ← blockMatVecMul_smul, ← hWY,
      blockMatVecMul_sub_blockVec, blockMatVecMul_averaged_expectedCoarseStarInv hP k W, hW,
      blockMatVecMul_expectedCoarseStarInv_averaged hP n X]
  rw [hdiff]
  have h1 := blockNormSq_averaged_le hP k ((2 * blockBoundConst Λ) •
    (blockMatVecMul (expectedCoarseStarInv P k) Y - blockMatVecMul (expectedCoarseStarInv P n) Y))
  rw [blockNormSq_smul] at h1
  calc _ ≤ _ := h1
    _ ≤ blockBoundConst Λ ^ 2 * ((2 * blockBoundConst Λ) ^ 2 *
        (2 * blockBoundConst Λ * ∑ j ∈ Finset.Ico k n, blockSubadditivityDefect P j)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h44 (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by ring

/-- `(e_α·V)² ≤ |V|²`. -/
theorem sq_blockVecDot_blockBasis_le (α : BlockCoord d) (V : BlockVec d) :
    blockVecDot (blockBasis α) V ^ 2 ≤ blockVecDot V V := by
  have h1 : ∀ x : Vec d, 0 ≤ vecDot x x := fun x =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : ∀ (x : Vec d) (i : Fin d), x i ^ 2 ≤ vecDot x x := fun x i => by
    rw [sq]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
  cases α with
  | inl i =>
    simp only [blockBasis, blockVecDot, vecDot_single_left, vecDot_zero_left, add_zero]
    linarith [h2 V.1 i, h1 V.2]
  | inr i =>
    simp only [blockBasis, blockVecDot, vecDot_single_left, vecDot_zero_left, zero_add]
    linarith [h2 V.2 i, h1 V.1]

/-- `|AX - Y|²` in terms of the entries of `A`. -/
theorem blockNormSq_blockMatVecMul_sub_eq (A : BlockMat d) (X Y : BlockVec d) :
    blockVecDot (blockMatVecMul A X - Y) (blockMatVecMul A X - Y) =
      ∑ i, (∑ j, blockMatEntry A (Sum.inl i) (Sum.inl j) * X.1 j +
          ∑ j, blockMatEntry A (Sum.inl i) (Sum.inr j) * X.2 j - Y.1 i) ^ 2 +
        ∑ i, (∑ j, blockMatEntry A (Sum.inr i) (Sum.inl j) * X.1 j +
          ∑ j, blockMatEntry A (Sum.inr i) (Sum.inr j) * X.2 j - Y.2 i) ^ 2 := by
  simp only [blockVecDot, vecDot, blockMatVecMul, matVecMul, blockMatEntry, Prod.fst_sub,
    Prod.snd_sub, Pi.sub_apply, Pi.add_apply, sq]

/-- A block matrix from its entries. -/
theorem ofFullBlockMat_of_blockMatEntry (A : BlockMat d) :
    ofFullBlockMat (Matrix.of fun α β => blockMatEntry A α β) = A := by
  have h : (Matrix.of fun α β => blockMatEntry A α β) = toFullBlockMat A := by
    ext α β
    cases α <;> cases β <;> rfl
  rw [h, ofFullBlockMat_toFullBlockMat]

/-- **The limit matrix**: if `|G_m X - G_n X|² ≤ M r^n` for `n ≤ m` and `|X| ≤ 1`, with
`0 ≤ r < 1`, the entries of `G_n` converge to those of a block matrix `G̃`, and
`|G̃X - G_nX|² ≤ M r^n`. -/
theorem exists_blockMat_limit {G : ℕ → BlockMat d} {M r : ℝ} (hM : 0 ≤ M) (hr0 : 0 ≤ r)
    (hr1 : r < 1)
    (h : ∀ n m : ℕ, n ≤ m → ∀ X : BlockVec d, blockVecDot X X ≤ 1 →
      blockVecDot (blockMatVecMul (G m) X - blockMatVecMul (G n) X)
        (blockMatVecMul (G m) X - blockMatVecMul (G n) X) ≤ M * r ^ n) :
    ∃ Gt : BlockMat d, (∀ α β : BlockCoord d,
        Tendsto (fun n => blockMatEntry (G n) α β) atTop (𝓝 (blockMatEntry Gt α β))) ∧
      ∀ (n : ℕ) (X : BlockVec d), blockVecDot X X ≤ 1 →
        blockVecDot (blockMatVecMul Gt X - blockMatVecMul (G n) X)
          (blockMatVecMul Gt X - blockMatVecMul (G n) X) ≤ M * r ^ n := by
  have hsr : Real.sqrt r < 1 := (Real.sqrt_lt_sqrt hr0 hr1).trans_eq Real.sqrt_one
  have hent : ∀ α β : BlockCoord d, ∃ L : ℝ,
      Tendsto (fun n => blockMatEntry (G n) α β) atTop (𝓝 L) := by
    intro α β
    have hd : ∀ n : ℕ, dist (blockMatEntry (G n) α β) (blockMatEntry (G (n + 1)) α β) ≤
        Real.sqrt M * Real.sqrt r ^ n := by
      intro n
      have h1 := h n (n + 1) (Nat.le_succ n) (blockBasis β) (blockVecDot_blockBasis_self β).le
      have h2 : (blockMatEntry (G (n + 1)) α β - blockMatEntry (G n) α β) ^ 2 ≤
          blockVecDot (blockMatVecMul (G (n + 1)) (blockBasis β) -
              blockMatVecMul (G n) (blockBasis β))
            (blockMatVecMul (G (n + 1)) (blockBasis β) - blockMatVecMul (G n) (blockBasis β)) := by
        have h3 := sq_blockVecDot_blockBasis_le α (blockMatVecMul (G (n + 1)) (blockBasis β) -
          blockMatVecMul (G n) (blockBasis β))
        rwa [blockVecDot_sub_right (blockBasis α), blockBasis_pairing, blockBasis_pairing] at h3
      have hrn : Real.sqrt (r ^ n) = Real.sqrt r ^ n := by
        rw [show r ^ n = (Real.sqrt r ^ n) ^ 2 by
            rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hr0],
          Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg r) n)]
      rw [Real.dist_eq, abs_sub_comm, ← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((blockMatEntry (G (n + 1)) α β - blockMatEntry (G n) α β) ^ 2)
          ≤ Real.sqrt (M * r ^ n) := Real.sqrt_le_sqrt (h2.trans h1)
        _ = Real.sqrt M * Real.sqrt r ^ n := by rw [Real.sqrt_mul hM, hrn]
    exact cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hsr hd)
  choose L hL using hent
  have hent' : ∀ α β : BlockCoord d, Tendsto (fun n => blockMatEntry (G n) α β) atTop
      (𝓝 (blockMatEntry (ofFullBlockMat (Matrix.of L)) α β)) := fun α β => by
    rw [blockMatEntry_ofFullBlockMat, Matrix.of_apply]
    exact hL α β
  refine ⟨ofFullBlockMat (Matrix.of L), hent', fun n X hX => ?_⟩
  have hT : Tendsto (fun m => blockVecDot (blockMatVecMul (G m) X - blockMatVecMul (G n) X)
      (blockMatVecMul (G m) X - blockMatVecMul (G n) X)) atTop
      (𝓝 (blockVecDot (blockMatVecMul (ofFullBlockMat (Matrix.of L)) X -
          blockMatVecMul (G n) X)
        (blockMatVecMul (ofFullBlockMat (Matrix.of L)) X - blockMatVecMul (G n) X))) := by
    simp only [blockNormSq_blockMatVecMul_sub_eq _ X (blockMatVecMul (G n) X)]
    refine (tendsto_finsetSum _ fun i _ => ?_).add (tendsto_finsetSum _ fun i _ => ?_) <;>
      exact (((tendsto_finsetSum _ fun j _ => (hent' _ _).mul_const _).add
        (tendsto_finsetSum _ fun j _ => (hent' _ _).mul_const _)).sub_const _).pow 2
  exact le_of_tendsto hT (eventually_atTop.2 ⟨n, fun m hm => h n m hm X hX⟩)

/-- **(2.63) from (2.46) and (2.56)**: if `|ÃX - Ā_nX|² ≤ δ`, then
`E J(□_n, X, ÃX) ≤ ½ X·(A_n - Ā_n)X + ½ C δ` (the completed square in the second variable). -/
theorem integral_blockJ_le_of_blockNormSq_sub_le (hP : GeneralLawHypotheses P) (n : ℕ)
    (X : BlockVec d) (At : BlockMat d) {δ : ℝ}
    (hδ : blockVecDot (blockMatVecMul At X -
        blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X)
      (blockMatVecMul At X - blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) ≤
        δ) :
    ∫ a, a.blockJ (triadicCube d n) X (blockMatVecMul At X) ∂P ≤
      (1 / 2 : ℝ) * (blockVecDot X (blockMatVecMul (expectedCoarseMatrix P n) X) -
        blockVecDot X (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X)) +
      (1 / 2 : ℝ) * (blockBoundConst Λ * δ) := by
  have : IsProbabilityMeasure P := hP.1
  have hq := blockQuad_completedSquare (A := expectedCoarseMatrix P n)
    (isSymmetricBlockMat_expectedCoarseStarInv (P := P) n)
    (blockMatVecMul_expectedCoarseStarInv_averaged hP n) X (blockMatVecMul At X)
  have hB := (expectedCoarseStarInv_quad_bounds (P := P) n (blockMatVecMul At X -
    blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X)).2
  have hKδ := mul_le_mul_of_nonneg_left hδ (blockBoundConst_pos Λ).le
  rw [integral_blockJ_triadicCube_eq, hq]
  linarith

/-- **Lemma 10.12 in expectation, and the identification of the limit** (Definition 1.2 is (10.47)
here): if `Ã` is symmetric, `C⁻¹|X|² ≤ X·ÃX ≤ C|X|²` and `Σ_α E J(□_n, e_α, Ãe_α) ≤ M ρ^{2n}` with
`0 < ρ < 1`, then `|E[A(□_n)] - Ã| ≤ C ρ^n` (Lemma 10.12 at every sample, the trace bound for the
supremum over `B₁`, and `√T ≤ T/(2t) + t/2` at `t = ρ^n`), hence `Ã = Ā`. -/
theorem effectiveBlockMatrix_eq_of_integral_blockJ_le (hP : GeneralLawHypotheses P)
    {At : BlockMat d} (hsym : IsSymmetricBlockMat At)
    (hbd : ∀ X : BlockVec d, (blockBoundConst Λ)⁻¹ * blockVecDot X X ≤
        blockVecDot X (blockMatVecMul At X) ∧
      blockVecDot X (blockMatVecMul At X) ≤ blockBoundConst Λ * blockVecDot X X)
    {M ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hJ : ∀ n : ℕ, ∑ α : BlockCoord d, ∫ a, a.blockJ (triadicCube d n) (blockBasis α)
        (blockMatVecMul At (blockBasis α)) ∂P ≤ M * (ρ ^ n) ^ 2) :
    effectiveBlockMatrix P = At := by
  have : IsProbabilityMeasure P := hP.1
  have hK0 : 0 < blockBoundConst Λ := blockBoundConst_pos Λ
  obtain ⟨C₆, hC₆, h12⟩ := lemma_10_12 (d := d) (Λ := max Λ (blockBoundConst Λ))
  have hell : ∀ Y : BlockVec d,
      (max Λ (blockBoundConst Λ))⁻¹ * (euclideanSq Y.1 + euclideanSq Y.2) ≤
          blockVecDot Y (blockMatVecMul At Y) ∧
        blockVecDot Y (blockMatVecMul At Y) ≤
          max Λ (blockBoundConst Λ) * (euclideanSq Y.1 + euclideanSq Y.2) := fun Y => by
    rw [← blockVecDot_self_eq_euclideanSq]
    have hnn := blockVecDot_nonneg Y
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hK0 (le_max_right _ _)) hnn) (hbd Y).1,
      le_trans (hbd Y).2 (mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)⟩
  have h0 : (0 : BlockVec d) ∈ blockUnitBall d :=
    mem_blockUnitBall_iff.mpr (by rw [blockVecDot_zero_left]; exact one_pos)
  -- Lemma 10.12 at every sample, with the trace bound
  have hsample : ∀ (a : GeneralCoefficientField d Λ) (n : ℕ) (α β : BlockCoord d),
      |blockMatEntry (a.coarseMatrix (triadicCubeDomain d n)) α β - blockMatEntry At α β| ≤
        C₆ * Real.sqrt (∑ γ : BlockCoord d, a.blockJ (triadicCube d n) (blockBasis γ)
          (blockMatVecMul At (blockBasis γ))) := by
    intro a n α β
    have h := (h12 At hsym hell (a.relaxEllipticity (le_max_left Λ (blockBoundConst Λ)))
      (triadicCubeDomain d n)).2
    have hsup : sSup ((fun X : BlockVec d => Real.sqrt
        ((a.relaxEllipticity (le_max_left Λ (blockBoundConst Λ))).doubleJ (triadicCubeDomain d n)
          X.1 X.2 (blockMatVecMul At X).1 (blockMatVecMul At X).2)) '' blockUnitBall d) ≤
        Real.sqrt (∑ γ : BlockCoord d, a.blockJ (triadicCube d n) (blockBasis γ)
          (blockMatVecMul At (blockBasis γ))) := by
      refine csSup_le ⟨_, 0, h0, rfl⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      exact Real.sqrt_le_sqrt (a.blockJ_effective_le_sum_basis (triadicCubeDomain d n) hsym
        (mem_blockUnitBall_iff.1 hX).le)
    have hfro : |blockMatEntry (a.coarseMatrix (triadicCubeDomain d n)) α β -
        blockMatEntry At α β| ≤ blockFrobeniusDist (a.coarseMatrix (triadicCubeDomain d n)) At := by
      unfold blockFrobeniusDist
      refine Real.abs_le_sqrt ?_
      have h1 := Finset.single_le_sum (f := fun β' =>
        (blockMatEntry (a.coarseMatrix (triadicCubeDomain d n)) α β' - blockMatEntry At α β') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ β)
      have h2 := Finset.single_le_sum (f := fun α' => ∑ β',
        (blockMatEntry (a.coarseMatrix (triadicCubeDomain d n)) α' β' -
          blockMatEntry At α' β') ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ α)
      exact h1.trans h2
    calc _ ≤ blockFrobeniusDist (a.coarseMatrix (triadicCubeDomain d n)) At := hfro
      _ ≤ blockFrobeniusDist ((a.relaxEllipticity (le_max_left Λ (blockBoundConst Λ))).coarseMatrix
            (triadicCubeDomain d n)) At +
          blockFrobeniusDist ((a.relaxEllipticity (le_max_left Λ (blockBoundConst Λ))).coarseStar
            (triadicCubeDomain d n)) At := le_add_of_nonneg_right (Real.sqrt_nonneg _)
      _ ≤ _ := h
      _ ≤ _ := mul_le_mul_of_nonneg_left hsup hC₆
  -- in expectation: `|E[A(□_n)] - Ã| ≤ C₆ ((M + 1) / 2) ρ^n`
  have hb : ∀ (n : ℕ) (α β : BlockCoord d),
      |blockMatEntry (expectedCoarseMatrix P n) α β - blockMatEntry At α β| ≤
        C₆ * ((M + 1) / 2) * ρ ^ n := by
    intro n α β
    have ht0 : 0 < ρ ^ n := pow_pos hρ0 n
    have htne : ρ ^ n ≠ 0 := ht0.ne'
    have h2t : 0 < 2 * ρ ^ n := by positivity
    have hf : Integrable (fun a : GeneralCoefficientField d Λ =>
        blockMatEntry (a.coarseMatrix (triadicCubeDomain d n)) α β) P :=
      integrable_blockMatEntry_coarseMatrix _ α β
    have hTi : Integrable (fun a : GeneralCoefficientField d Λ => ∑ γ : BlockCoord d,
        a.blockJ (triadicCube d n) (blockBasis γ) (blockMatVecMul At (blockBasis γ))) P :=
      integrable_finsetSum _ fun γ _ => integrable_blockJ (triadicCubeDomain d n) _ _
    have hg : Integrable (fun a : GeneralCoefficientField d Λ => C₆ * ((2 * ρ ^ n)⁻¹ *
        ∑ γ : BlockCoord d, a.blockJ (triadicCube d n) (blockBasis γ)
          (blockMatVecMul At (blockBasis γ)) + ρ ^ n / 2)) P :=
      ((hTi.const_mul _).add (integrable_const _)).const_mul _
    have hfg : ∀ a : GeneralCoefficientField d Λ,
        |blockMatEntry (a.coarseMatrix (triadicCubeDomain d n)) α β - blockMatEntry At α β| ≤
          C₆ * ((2 * ρ ^ n)⁻¹ * ∑ γ : BlockCoord d, a.blockJ (triadicCube d n) (blockBasis γ)
            (blockMatVecMul At (blockBasis γ)) + ρ ^ n / 2) := by
      intro a
      refine (hsample a n α β).trans (mul_le_mul_of_nonneg_left ?_ hC₆)
      have hT0 : 0 ≤ ∑ γ : BlockCoord d, a.blockJ (triadicCube d n) (blockBasis γ)
          (blockMatVecMul At (blockBasis γ)) :=
        Finset.sum_nonneg fun γ _ => a.blockJ_triadicCube_nonneg n _ _
      have hs := sq_nonneg (Real.sqrt (∑ γ : BlockCoord d, a.blockJ (triadicCube d n)
        (blockBasis γ) (blockMatVecMul At (blockBasis γ))) - ρ ^ n)
      have hsq := Real.sq_sqrt hT0
      have key : 2 * ρ ^ n * Real.sqrt (∑ γ : BlockCoord d, a.blockJ (triadicCube d n)
          (blockBasis γ) (blockMatVecMul At (blockBasis γ))) ≤
          ∑ γ : BlockCoord d, a.blockJ (triadicCube d n) (blockBasis γ)
            (blockMatVecMul At (blockBasis γ)) + (ρ ^ n) ^ 2 := by
        nlinarith [hs, hsq]
      have e1 : (2 * ρ ^ n)⁻¹ * (ρ ^ n) ^ 2 = ρ ^ n / 2 := by
        field_simp
      calc Real.sqrt (∑ γ : BlockCoord d, a.blockJ (triadicCube d n) (blockBasis γ)
            (blockMatVecMul At (blockBasis γ)))
          = (2 * ρ ^ n)⁻¹ * (2 * ρ ^ n * Real.sqrt (∑ γ : BlockCoord d,
              a.blockJ (triadicCube d n) (blockBasis γ) (blockMatVecMul At (blockBasis γ)))) := by
            rw [← mul_assoc, inv_mul_cancel₀ h2t.ne', one_mul]
        _ ≤ (2 * ρ ^ n)⁻¹ * (∑ γ : BlockCoord d, a.blockJ (triadicCube d n) (blockBasis γ)
              (blockMatVecMul At (blockBasis γ)) + (ρ ^ n) ^ 2) :=
            mul_le_mul_of_nonneg_left key (inv_nonneg.2 h2t.le)
        _ = _ := by rw [mul_add, e1]
    have hEf : blockMatEntry (expectedCoarseMatrix P n) α β =
        ∫ a, blockMatEntry (a.coarseMatrix (triadicCubeDomain d n)) α β ∂P := by
      simp only [expectedCoarseMatrix, expectedBlockMat, blockMatEntry_ofFullBlockMat,
        Matrix.of_apply]
    have hc : ∫ _a : GeneralCoefficientField d Λ, blockMatEntry At α β ∂P =
        blockMatEntry At α β := by simp
    have hc2 : ∫ _a : GeneralCoefficientField d Λ, ρ ^ n / 2 ∂P = ρ ^ n / 2 := by simp
    have h1 : ∫ a, blockMatEntry (a.coarseMatrix (triadicCubeDomain d n)) α β ∂P -
        blockMatEntry At α β =
        ∫ a, (blockMatEntry (a.coarseMatrix (triadicCubeDomain d n)) α β -
          blockMatEntry At α β) ∂P := by
      rw [integral_sub hf (integrable_const _), hc]
    have hint := integral_mono_of_nonneg (Eventually.of_forall fun a => abs_nonneg _) hg
      (Eventually.of_forall hfg)
    have hgI : ∫ a, C₆ * ((2 * ρ ^ n)⁻¹ * ∑ γ : BlockCoord d, a.blockJ (triadicCube d n)
        (blockBasis γ) (blockMatVecMul At (blockBasis γ)) + ρ ^ n / 2) ∂P =
        C₆ * ((2 * ρ ^ n)⁻¹ * ∑ γ : BlockCoord d, ∫ a, a.blockJ (triadicCube d n)
          (blockBasis γ) (blockMatVecMul At (blockBasis γ)) ∂P + ρ ^ n / 2) := by
      have hsum : ∫ a, ∑ γ : BlockCoord d, a.blockJ (triadicCube d n) (blockBasis γ)
          (blockMatVecMul At (blockBasis γ)) ∂P = ∑ γ : BlockCoord d, ∫ a,
            a.blockJ (triadicCube d n) (blockBasis γ) (blockMatVecMul At (blockBasis γ)) ∂P :=
        integral_finsetSum _ fun γ _ => integrable_blockJ (triadicCubeDomain d n) _ _
      rw [integral_const_mul, integral_add (hTi.const_mul _) (integrable_const _),
        integral_const_mul, hc2, hsum]
    have hJn := hJ n
    rw [hEf, h1]
    calc _ ≤ _ := abs_integral_le_integral_abs
      _ ≤ _ := hint
      _ = _ := hgI
      _ ≤ C₆ * ((2 * ρ ^ n)⁻¹ * (M * (ρ ^ n) ^ 2) + ρ ^ n / 2) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hJn (inv_nonneg.2 h2t.le)) le_rfl) hC₆
      _ = C₆ * ((M + 1) / 2) * ρ ^ n := by
          field_simp
  -- the limit of `E[A(□_n)]` is `Ã`, and also `Ā` by (10.47)
  have hconv : ∀ α β : BlockCoord d, Tendsto
      (fun n : ℕ => blockMatEntry (expectedCoarseMatrix P n) α β) atTop
      (𝓝 (blockMatEntry At α β)) := by
    intro α β
    have hlim0 : Tendsto (fun n : ℕ => C₆ * ((M + 1) / 2) * ρ ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul
        (C₆ * ((M + 1) / 2))
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => by rw [Real.norm_eq_abs]; exact hb n α β) hlim0)
  have heq : ∀ α β : BlockCoord d,
      blockMatEntry (effectiveBlockMatrix P) α β = blockMatEntry At α β := fun α β =>
    tendsto_nhds_unique (tendsto_blockMatEntry_effectiveBlockMatrix hP α β) (hconv α β)
  calc effectiveBlockMatrix P
      = ofFullBlockMat (Matrix.of fun α β => blockMatEntry (effectiveBlockMatrix P) α β) :=
        (ofFullBlockMat_of_blockMatEntry _).symm
    _ = ofFullBlockMat (Matrix.of fun α β => blockMatEntry At α β) := by simp only [heq]
    _ = At := ofFullBlockMat_of_blockMatEntry At

end Limit

/-! ## The iteration -/

section Main

open _root_.Homogenization

/-- **The decay of `E J(□_n, X, ĀX)`**: Lemma 10.16, iterated as in the proof of Proposition 2.11,
gives `E[J(□_n, X, ĀX)] ≤ C 3^{-nα}`. The sequence `F_n` (`blockExcessSum`) satisfies `F_n ≥ 0`,
`F_n - F_{n+1} ≥ c τ_n` (2.59), `F_n ≤ C (3^{-κn} + Σ_m 3^{-κ(n-m)} τ_m)` (Lemma 10.16 on the basis)
and `F_0 ≤ C`, hence `F_n ≤ C θ^n` (`exists_geometric_decay_of_recursion`). Then, as printed:
`τ_n ≤ C θ^n` by (2.59); by (2.44), `|Ā_m X - Ā_n X|² ≤ C θ^n` for `m ≥ n`, so `Ā_n` converges to a
matrix `Ã` with `|ÃX - Ā_n X|² ≤ C θ^n` (`exists_blockMat_limit`); this, (2.46) and (2.56) give
(2.63) `E J(□_n, X, ÃX) ≤ C θ^n`; Lemma 10.12 then gives `|E[A(□_n)] - Ã| ≤ C θ^{n/2}`, so `Ã = Ā` by
(10.47) (`effectiveBlockMatrix_eq_of_integral_blockJ_le`), and (2.63) is the claim. -/
theorem expected_blockJ_decay_of_lemma_10_16 (d : ℕ) (Λ : ℝ) :
    lemma_10_16_statement d → expected_blockJ_decay_statement d Λ := by
  intro h16
  obtain ⟨κ, hκ, hall⟩ := h16
  obtain ⟨C₁, hC₁, h16P⟩ := hall Λ
  have hK0 : 0 < blockBoundConst Λ := blockBoundConst_pos Λ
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
    mul_nonneg hN0 hK0.le
  obtain ⟨θ, B, hθ0, hθ1, hB0, hdec⟩ := exists_geometric_decay_of_recursion hr0 hr1
    (excessContraction_pos d Λ) hC₂ hC₃
  obtain ⟨α, hα0, hα2, hθα⟩ := exists_rpow_decay_of_lt_one hθ0 hθ1
  have hc0 : 0 < excessContraction d Λ := excessContraction_pos d Λ
  -- the constant of (2.44) along the sequence
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℝ, M₁ = 8 * blockBoundConst Λ ^ 5 *
      ((excessContraction d Λ)⁻¹ * B) / (1 - θ) := ⟨_, rfl⟩
  have hM₁0 : 0 ≤ M₁ := by
    rw [hM₁]
    have : 0 < 1 - θ := by linarith
    positivity
  refine ⟨α, B + blockBoundConst Λ * M₁, hα0, hα2, by positivity, ?_⟩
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
  have hF : ∀ m : ℕ, blockExcessSum P m ≤ B * θ ^ m :=
    hdec (blockExcessSum P) (blockSubadditivityDefect P) (blockExcessSum_nonneg hP)
      (blockSubadditivityDefect_nonneg hP) (blockExcessSum_defect_le hP) h2
      (blockExcessSum_zero_le hP)
  -- `τ_m ≤ c⁻¹ B θ^m`, from (2.56), (2.58) and (2.59)
  have hτ : ∀ j : ℕ, blockSubadditivityDefect P j ≤ (excessContraction d Λ)⁻¹ * B * θ ^ j := by
    intro j
    have h := (blockSubadditivityDefect_le_blockExcessSum hP j).trans (hF j)
    calc blockSubadditivityDefect P j
        = (excessContraction d Λ)⁻¹ * (excessContraction d Λ * blockSubadditivityDefect P j) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
      _ ≤ (excessContraction d Λ)⁻¹ * (B * θ ^ j) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc0.le)
      _ = _ := by ring
  -- (2.44): `|Ā_m Y - Ā_k Y|² ≤ M₁ θ^k` for `k ≤ m`
  have h44 : ∀ k m : ℕ, k ≤ m → ∀ Y : BlockVec d, blockVecDot Y Y ≤ 1 →
      blockVecDot (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d m)) Y -
          blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d k)) Y)
        (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d m)) Y -
          blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d k)) Y) ≤ M₁ * θ ^ k := by
    intro k m hkm Y hY
    refine (blockNormSq_averaged_sub_le hP hkm hY).trans ?_
    have hs : ∑ j ∈ Finset.Ico k m, blockSubadditivityDefect P j ≤
        (excessContraction d Λ)⁻¹ * B * (θ ^ k / (1 - θ)) := by
      refine (Finset.sum_le_sum fun j _ => hτ j).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hθ0.le hθ1)
        (mul_nonneg (inv_nonneg.2 hc0.le) hB0)
    calc _ ≤ 8 * blockBoundConst Λ ^ 5 *
          ((excessContraction d Λ)⁻¹ * B * (θ ^ k / (1 - θ))) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = M₁ * θ ^ k := by
          rw [hM₁]
          ring
  -- the limit `Ã` of `Ā_m`
  obtain ⟨At, hAt, hAtX⟩ := exists_blockMat_limit
    (G := fun m => averagedBlockMatrix P (triadicCubeDomain d m)) hM₁0 hθ0.le hθ1 h44
  -- (2.63) for `Ã`
  have h63 : ∀ (m : ℕ) (Y : BlockVec d), blockVecDot Y Y ≤ 1 →
      ∫ a, a.blockJ (triadicCube d m) Y (blockMatVecMul At Y) ∂P ≤
        (B + blockBoundConst Λ * M₁) * θ ^ m := by
    intro m Y hY
    refine (integral_blockJ_le_of_blockNormSq_sub_le hP m Y At (hAtX m Y hY)).trans ?_
    have h1 := (half_quad_sub_le_blockExcessSum hP m hY).trans (hF m)
    have h3 : (1 / 2 : ℝ) * (blockBoundConst Λ * (M₁ * θ ^ m)) ≤
        blockBoundConst Λ * M₁ * θ ^ m := by
      have : 0 ≤ blockBoundConst Λ * M₁ * θ ^ m := by positivity
      linarith
    nlinarith [h1, h3]
  -- `Ã` is symmetric, with the bounds of `Ā_m`
  have hsymAt : IsSymmetricBlockMat At := fun α β =>
    tendsto_nhds_unique (hAt α β)
      ((hAt β α).congr fun m => ((averaged_facts hP m).2.1 β α))
  have hbdAt : ∀ Y : BlockVec d, (blockBoundConst Λ)⁻¹ * blockVecDot Y Y ≤
        blockVecDot Y (blockMatVecMul At Y) ∧
      blockVecDot Y (blockMatVecMul At Y) ≤ blockBoundConst Λ * blockVecDot Y Y := fun Y => by
    have hq := tendsto_blockVecDot_blockMatVecMul
      (M := fun m => averagedBlockMatrix P (triadicCubeDomain d m)) hAt Y
    exact ⟨ge_of_tendsto hq (Eventually.of_forall fun m => ((averaged_facts hP m).2.2 Y).1),
      le_of_tendsto hq (Eventually.of_forall fun m => ((averaged_facts hP m).2.2 Y).2)⟩
  -- Lemma 10.12 identifies `Ã` with `Ā`
  have hJ : ∀ m : ℕ, ∑ γ : BlockCoord d, ∫ a, a.blockJ (triadicCube d m) (blockBasis γ)
      (blockMatVecMul At (blockBasis γ)) ∂P ≤
      ((Fintype.card (BlockCoord d) : ℝ) * (B + blockBoundConst Λ * M₁)) *
        (Real.sqrt θ ^ m) ^ 2 := by
    intro m
    have hθm : (Real.sqrt θ ^ m) ^ 2 = θ ^ m := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hθ0.le]
    rw [hθm]
    calc ∑ γ : BlockCoord d, ∫ a, a.blockJ (triadicCube d m) (blockBasis γ)
          (blockMatVecMul At (blockBasis γ)) ∂P
        ≤ ∑ _γ : BlockCoord d, (B + blockBoundConst Λ * M₁) * θ ^ m :=
          Finset.sum_le_sum fun γ _ => h63 m _ (blockVecDot_blockBasis_self γ).le
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hsθ0 : 0 < Real.sqrt θ := Real.sqrt_pos.2 hθ0
  have hsθ1 : Real.sqrt θ < 1 := (Real.sqrt_lt_sqrt hθ0.le hθ1).trans_eq Real.sqrt_one
  have hid := effectiveBlockMatrix_eq_of_integral_blockJ_le hP hsymAt hbdAt hsθ0 hsθ1 hJ
  -- (2.63) is the claim
  rw [hid]
  calc ∫ a, a.blockJ (triadicCube d n) X (blockMatVecMul At X) ∂P
      ≤ (B + blockBoundConst Λ * M₁) * θ ^ n := h63 n X (mem_blockUnitBall_iff.1 hX).le
    _ ≤ (B + blockBoundConst Λ * M₁) * (3 : ℝ) ^ (-((n : ℝ) * α)) :=
        mul_le_mul_of_nonneg_left (hθα n) (by positivity)

end Main

end QSH
