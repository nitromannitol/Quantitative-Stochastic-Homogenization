import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTruncatedBackwardKernel

/-!
# Support of terminally truncated caloric tests

The time truncation keeps a product with a cutoff strictly before the terminal time.
-/

open Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The truncated kernel is supported no later than the end of its time transition. -/
theorem tsupport_truncatedBackwardHeatKernel_subset (x : Vec d) (τ ε : ℝ) (hε : 0 < ε) :
    tsupport (truncatedBackwardHeatKernel x τ ε) ⊆ {z | z.2 ≤ τ - ε / 2} := by
  apply closure_minimal _ (isClosed_le continuous_snd continuous_const)
  intro z hz
  by_contra h
  exact hz (truncatedBackwardHeatKernel_eq_zero x τ ε hε z (le_of_lt (lt_of_not_ge h)))

/-- Multiplication by the truncated kernel moves the support strictly before the terminal time. -/
theorem tsupport_mul_truncatedBackwardHeatKernel_subset
    {U : Set (Vec d)} {t₀ τ ε : ℝ} (x : Vec d) (χ : Vec d × ℝ → ℝ) (hε : 0 < ε)
    (hχ : tsupport χ ⊆ U ×ˢ Ioi t₀) :
    tsupport (fun z => χ z * truncatedBackwardHeatKernel x τ ε z) ⊆
      U ×ˢ interior (Ioc t₀ τ) := by
  intro z hz
  have hleft := hχ (tsupport_mul_subset_left hz)
  have hright := tsupport_truncatedBackwardHeatKernel_subset x τ ε hε
    (tsupport_mul_subset_right hz)
  change z.2 ≤ τ - ε / 2 at hright
  rw [interior_Ioc]
  exact ⟨hleft.1, hleft.2, by linarith⟩

end QSH
