import QuantitativeStochasticHomogenization.AppB.TraceScaleSum

/-!
# Overlap of the dyadic distance strips in the trace estimate

If each strip consists of points whose distance from the boundary is comparable to its scale,
each point belongs to a uniformly bounded number of strips. This makes the sum of the
first-order energy integrals over the strips finite under a single energy bound.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- At most `N` of the dyadic intervals `[c t 2⁻ʲ, C t 2⁻ʲ]` contain a given distance,
if their endpoints at indices `j` and `j + N` are separated. -/
theorem tsum_indicator_dyadicDistance_le {c C t : ℝ} {N : ℕ}
    (hC : 0 ≤ C) (ht : 0 < t) (hN : C * (2⁻¹ : ℝ) ^ N < c) (δ : ℝ) :
    (∑' j : ℕ, {j : ℕ | c * (t * (2⁻¹ : ℝ) ^ j) ≤ δ ∧
      δ ≤ C * (t * (2⁻¹ : ℝ) ^ j)}.indicator (fun _ => (1 : ℝ≥0∞)) j) ≤ N := by
  classical
  let S : Set ℕ := {j | c * (t * (2⁻¹ : ℝ) ^ j) ≤ δ ∧ δ ≤ C * (t * (2⁻¹ : ℝ) ^ j)}
  change (∑' j, S.indicator (fun _ => (1 : ℝ≥0∞)) j) ≤ N
  by_cases hS : ∃ j, j ∈ S
  · let j₀ := Nat.find hS
    have hj₀ : j₀ ∈ S := Nat.find_spec hS
    have hsub : ∀ j ∈ S, j ∈ Finset.Ico j₀ (j₀ + N) := by
      intro j hj
      refine Finset.mem_Ico.2 ⟨Nat.find_min' hS hj, ?_⟩
      by_contra! h
      have hpow : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ (j₀ + N) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      have hsmall :
          C * (t * (2⁻¹ : ℝ) ^ (j₀ + N)) < c * (t * (2⁻¹ : ℝ) ^ j₀) := by
        rw [pow_add, ← mul_assoc]
        calc _ = (C * (2⁻¹ : ℝ) ^ N) * (t * (2⁻¹ : ℝ) ^ j₀) := by ring
          _ < _ := mul_lt_mul_of_pos_right hN (by positivity)
      exact (not_lt_of_ge hj₀.1) (hj.2.trans_lt ((by gcongr : C * (t * (2⁻¹ : ℝ) ^ j) ≤
        C * (t * (2⁻¹ : ℝ) ^ (j₀ + N))).trans_lt hsmall))
    rw [tsum_eq_sum fun j hj => indicator_of_notMem (fun h => hj (hsub j h)) _]
    calc ∑ j ∈ Finset.Ico j₀ (j₀ + N), S.indicator (fun _ => (1 : ℝ≥0∞)) j
        ≤ ∑ _j ∈ Finset.Ico j₀ (j₀ + N), (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun j _ => indicator_le_self _ _ j
      _ = N := by simp [Nat.card_Ico]
  · have hz : ∀ j, S.indicator (fun _ => (1 : ℝ≥0∞)) j = 0 :=
      fun j => indicator_of_notMem (fun hj => hS ⟨j, hj⟩) _
    rw [tsum_congr hz, tsum_zero]
    exact bot_le

/-- Integrals over the strips sum to at most `N` times the integral on the original measure
space. The measure can already be restricted to the domain or to one of its charts. -/
theorem tsum_lintegral_dyadicDistance_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {δ : X → ℝ} (hδ : Measurable δ) {g : X → ℝ≥0∞} (hg : Measurable g)
    {c C t : ℝ} {N : ℕ} (hC : 0 ≤ C) (ht : 0 < t)
    (hN : C * (2⁻¹ : ℝ) ^ N < c) :
    (∑' j : ℕ, ∫⁻ x in {x | c * (t * (2⁻¹ : ℝ) ^ j) ≤ δ x ∧
      δ x ≤ C * (t * (2⁻¹ : ℝ) ^ j)}, g x ∂μ) ≤ N * ∫⁻ x, g x ∂μ := by
  let S (j : ℕ) := {x | c * (t * (2⁻¹ : ℝ) ^ j) ≤ δ x ∧ δ x ≤ C * (t * (2⁻¹ : ℝ) ^ j)}
  have hSm (j : ℕ) : MeasurableSet (S j) :=
    (measurableSet_le measurable_const hδ).inter (measurableSet_le hδ measurable_const)
  change (∑' j, ∫⁻ x in S j, g x ∂μ) ≤ _
  rw [tsum_congr fun j => (lintegral_indicator (hSm j) (f := g) (μ := μ)).symm]
  rw [← lintegral_tsum fun j => (hg.indicator (hSm j)).aemeasurable,
    ← lintegral_const_mul'' _ hg.aemeasurable]
  apply lintegral_mono
  intro x
  let A : Set ℕ := {j | x ∈ S j}
  have he (j : ℕ) : (S j).indicator g x = A.indicator (fun _ => (1 : ℝ≥0∞)) j * g x := by
    by_cases hx : x ∈ S j
    · rw [indicator_of_mem hx, indicator_of_mem (show j ∈ A from hx), one_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show j ∉ A from hx), zero_mul]
  change (∑' j, (S j).indicator g x) ≤ (N : ℝ≥0∞) * g x
  rw [tsum_congr he, ENNReal.tsum_mul_right]
  exact mul_le_mul' (tsum_indicator_dyadicDistance_le hC ht hN (δ x)) le_rfl

end QSH
