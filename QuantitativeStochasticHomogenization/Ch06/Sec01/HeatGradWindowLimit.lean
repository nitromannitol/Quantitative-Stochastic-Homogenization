import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatGradientWindow
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The full-time limit of the truncated heat gradient

The natural windows from the heat selection exhaust the positive times.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

private theorem iUnion_heatGradTimeWindow :
    (⋃ n : ℕ, Icc (((n + 1 : ℕ) : ℝ)⁻¹) ((n + 1 : ℕ) : ℝ)) = Ioi 0 := by
  ext t
  constructor
  · intro ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹) hn.1
  · intro ht
    have ht₀ : 0 < t := ht
    obtain ⟨n, hn⟩ := exists_nat_ge (max t t⁻¹)
    have hn₁ : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hn₀ : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have ht₁ := (le_max_left t t⁻¹).trans (hn.trans hn₁)
    have ht₂ := (le_max_right t t⁻¹).trans (hn.trans hn₁)
    have hcell := (inv_le_inv₀ hn₀ (inv_pos.mpr ht₀)).2 ht₂
    exact mem_iUnion.mpr ⟨n, by simpa only [inv_inv] using And.intro hcell ht₁⟩

/-- When the heat gradient is integrable in positive time, the truncated
potential converges to the full time integral. -/
theorem tendsto_heatGradWindow_of_integrableOn {d : ℕ} (i : Fin d) (F : Vec d → ℝ) (x : Vec d)
    (hi : IntegrableOn (fun t => heatGradConv t i F x) (Ioi 0)) :
    Tendsto (fun n : ℕ =>
      heatGradWindow (((n + 1 : ℕ) : ℝ)⁻¹) ((n + 1 : ℕ) : ℝ) i F x) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), heatGradConv t i F x)) := by
  let W : ℕ → Set ℝ := fun n => Icc (((n + 1 : ℕ) : ℝ)⁻¹) ((n + 1 : ℕ) : ℝ)
  have hmono : Monotone W := by
    intro n m hnm t ht
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hnm 1
    exact ⟨((inv_le_inv₀ (by positivity) (by positivity)).2 hcast).trans ht.1,
      ht.2.trans hcast⟩
  have hU : (⋃ n, W n) = Ioi 0 := iUnion_heatGradTimeWindow
  have hwindow : ∀ n, MeasurableSet (W n) := fun _ => measurableSet_Icc
  have hi' : IntegrableOn (fun t => heatGradConv t i F x) (⋃ n, W n) := by rwa [hU]
  have h := tendsto_setIntegral_of_monotone hwindow hmono hi'
  simpa only [heatGradWindow, W, hU] using h

end QSH
