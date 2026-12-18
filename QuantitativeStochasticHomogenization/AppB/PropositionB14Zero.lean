import QuantitativeStochasticHomogenization.AppB.PropositionB14K

/-!
# Proposition B.14 at order zero

Extension by zero is a linear right inverse of restriction in every (L^p).
The (W^{0,p}) norm of Definition B.2 is exactly the corresponding (L^p) norm.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem wkpNorm_zero_eq_eLpNorm (U : Set (Vec d)) (p : ℝ≥0∞)
    (g : List (Fin d) → Vec d → ℝ) :
    wkpNorm U p 0 g = eLpNorm (g []) p (volume.restrict U) := by
  unfold wkpNorm
  rw [zero_add, Finset.sum_range_one]
  simp

/-- **Proposition B.14 at `α = 0`**, with extension constant one. -/
theorem proposition_B_14_zero {U : Set (Vec d)} (hU : MeasurableSet U) (p : ℝ≥0∞) :
    ∃ Ext : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ),
      ∀ (u : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ), IsWkp U p 0 u g →
      ∃ G : List (Fin d) → Vec d → ℝ, IsWkp univ p 0 (Ext u) G ∧
        (∀ᵐ x ∂(volume.restrict U), Ext u x = u x) ∧
        wkpNorm univ p 0 G ≤ wkpNorm U p 0 g := by
  classical
  let Ext : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ) :=
    { toFun := fun u => U.indicator u
      map_add' := fun u v => by
        funext x
        by_cases hx : x ∈ U <;> simp [hx]
      map_smul' := fun c u => by
        funext x
        by_cases hx : x ∈ U <;> simp [hx] }
  refine ⟨Ext, fun u g hu => ?_⟩
  have huLp : MemLp u p (volume.restrict U) := hu.nil ▸ hu.memLp [] (by simp)
  have hExt : MemLp (Ext u) p volume := (memLp_indicator_iff_restrict hU).2 huLp
  refine ⟨fun _ => Ext u, ⟨rfl, fun _ _ => by simpa using hExt,
    fun l _ hl => (Nat.not_lt_zero l.length hl).elim⟩, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hU] with x hx
    exact indicator_of_mem hx _
  · rw [wkpNorm_zero_eq_eLpNorm, wkpNorm_zero_eq_eLpNorm, hu.nil, Measure.restrict_univ]
    exact (eLpNorm_indicator_eq_eLpNorm_restrict hU).le

end QSH
