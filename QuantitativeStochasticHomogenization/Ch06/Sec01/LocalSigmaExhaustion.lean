import QuantitativeStochasticHomogenization.Ch05.Sec04.BlockEstimates
import Mathlib.MeasureTheory.PiSystem

/-!
# Exhaustion of the coefficient sigma algebra

The local sigma algebras on expanding balls generate the sigma algebra of coefficient fields.
Their measurable sets form a generating pi-system.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem iSup_localSigma_ball :
    (⨆ n : ℕ, localSigma (Λ := Λ) (Metric.ball (0 : Vec d) (n + 1 : ℝ))) =
      (inferInstance : MeasurableSpace (CoefficientField d Λ)) := by
  apply le_antisymm
  · exact iSup_le fun n => localSigma_le _
  · change (⨆ u : SmoothCompactTest d, ⨆ i : Fin d, ⨆ j : Fin d,
      MeasurableSpace.comap (fun a : CoefficientField d Λ => testIntegral a u i j)
        inferInstance) ≤ _
    refine iSup_le fun u => ?_
    obtain ⟨r, hr⟩ := u.compact.isBounded.subset_ball (0 : Vec d)
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have hu : tsupport u.toFun ⊆ Metric.ball (0 : Vec d) (n + 1 : ℝ) :=
      hr.trans (Metric.ball_subset_ball (by linarith))
    exact le_iSup_of_le n (le_iSup_of_le ⟨u, hu⟩ le_rfl)

theorem isPiSystem_iUnion_localSigma_ball :
    IsPiSystem (⋃ n : ℕ, {s : Set (CoefficientField d Λ) |
      MeasurableSet[localSigma (Metric.ball (0 : Vec d) (n + 1 : ℝ))] s}) := by
  apply isPiSystem_iUnion_of_monotone
  · intro n
    exact @MeasurableSpace.isPiSystem_measurableSet _
      (localSigma (Metric.ball (0 : Vec d) (n + 1 : ℝ)))
  · intro n m hnm s hs
    have hballs : Metric.ball (0 : Vec d) (n + 1 : ℝ) ⊆
        Metric.ball (0 : Vec d) (m + 1 : ℝ) := by
      apply Metric.ball_subset_ball
      exact_mod_cast Nat.add_le_add_right hnm 1
    exact localSigma_mono hballs s hs

theorem generateFrom_iUnion_localSigma_ball :
    MeasurableSpace.generateFrom (⋃ n : ℕ, {s : Set (CoefficientField d Λ) |
      MeasurableSet[localSigma (Metric.ball (0 : Vec d) (n + 1 : ℝ))] s}) =
        (inferInstance : MeasurableSpace (CoefficientField d Λ)) := by
  exact (MeasurableSpace.generateFrom_iUnion_measurableSet
    (fun n : ℕ => localSigma (Λ := Λ) (Metric.ball (0 : Vec d) (n + 1 : ℝ)))).trans
      iSup_localSigma_ball

end QSH
