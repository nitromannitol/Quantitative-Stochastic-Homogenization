import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# The maximum over geometric scales

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
ingredient of Theorem 11.13: if `0 ≤ X_j ≤ O_s(2^{-j/s} Θ)` for `j ≤ N`, then
`max_{j ≤ N} X_j ≤ O_s(2^{1/s} Θ)`, with a constant independent of `N`
(`QSH.osBound_sup'_range_geometric`).

The proof raises to the power `s`, bounds the maximum by the sum, applies the triangle inequality
for `O_1` and sums the geometric series.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **Maximum over geometric scales**: if `0 ≤ X_j ≤ O_s(2^{-j/s} Θ)` for `j ≤ N`, then
`max_{j ≤ N} X_j ≤ O_s(2^{1/s} Θ)`, uniformly in `N`. -/
theorem osBound_sup'_range_geometric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s Θ : ℝ} (hs : 0 < s) (hΘ : 0 < Θ) (N : ℕ) {X : ℕ → Ω → ℝ} (hX0 : ∀ j ω, 0 ≤ X j ω)
    (hX : ∀ j ≤ N, OsBound P (X j) s (2 ^ (-(j : ℝ) / s) * Θ)) :
    OsBound P (fun ω => (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun j => X j ω)) s (2 ^ (1 / s) * Θ) := by
  have hpow : ∀ j ∈ Finset.range (N + 1),
      OsBound P (fun ω => X j ω ^ s) 1 ((2 ^ (-(j : ℝ) / s) * Θ) ^ s) := by
    intro j hj
    have h := (hX j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).rpow (hX0 j) hs
    rwa [div_self hs.ne'] at h
  have hsum := osBound_finset_sum (P := P) (Finset.range (N + 1)) Finset.nonempty_range_add_one
    le_rfl hpow
  have hscale : ∑ j ∈ Finset.range (N + 1), (2 ^ (-(j : ℝ) / s) * Θ) ^ s ≤ 2 * Θ ^ s := by
    have hterm : ∀ j : ℕ, (2 ^ (-(j : ℝ) / s) * Θ) ^ s = (1 / (2 : ℝ)) ^ j * Θ ^ s := by
      intro j
      rw [Real.mul_rpow (by positivity) hΘ.le, ← Real.rpow_mul (by norm_num),
        div_mul_cancel₀ _ hs.ne', Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div,
        inv_pow]
    simp_rw [hterm, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)
  have hsum' := hsum.mono_scale hscale
  have hmeas : Measurable fun ω => (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun j => X j ω) :=
    by
    have h := Finset.measurable_range_sup' (n := N) fun j hj => (hX j hj).1
    convert h using 1
    funext ω
    exact (Finset.sup'_apply _ _ _).symm
  have hle : ∀ ω, ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun j => X j ω)) ^ s ≤ ∑ j ∈ Finset.range (N + 1), X j ω ^ s := by
    intro ω
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
      (fun j => X j ω)
    rw [hjeq]
    exact Finset.single_le_sum (f := fun j => X j ω ^ s)
      (fun i _ => Real.rpow_nonneg (hX0 i ω) s) hj
  have hmax := hsum'.of_le (hmeas.pow_const s) hle
  have hnn : ∀ ω, 0 ≤ ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun j => X j ω)) ^ s := fun ω =>
    Real.rpow_nonneg ((hX0 0 ω).trans (Finset.le_sup' (fun j => X j ω)
      (Finset.mem_range.mpr (Nat.succ_pos N)))) s
  have h2 := hmax.rpow hnn (one_div_pos.mpr hs)
  rw [one_div_one_div] at h2
  have hnn' : ∀ ω, 0 ≤ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun j => X j ω) := fun ω =>
    (hX0 0 ω).trans (Finset.le_sup' (fun j => X j ω) (Finset.mem_range.mpr (Nat.succ_pos N)))
  have hfun : (fun ω => (((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun j => X j ω)) ^ s) ^ (1 / s)) = fun ω => (Finset.range (N + 1)).sup'
        Finset.nonempty_range_add_one (fun j => X j ω) := by
    funext ω
    rw [one_div, Real.rpow_rpow_inv (hnn' ω) hs.ne']
  have hθ : (2 * Θ ^ s) ^ (1 / s) = 2 ^ (1 / s) * Θ := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hΘ.le s), one_div,
      Real.rpow_rpow_inv hΘ.le hs.ne']
  rwa [hfun, hθ] at h2

end QSH
