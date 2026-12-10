import QuantitativeStochasticHomogenization.Ch09.Sec02.MeasurableCorrectors
import QuantitativeStochasticHomogenization.Ch03.Sec04.ContinuousCorrectors
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData

/-!
# First-order correctors with jointly measurable, a.s. continuous potentials (b19, proved)

`measurableCorrectors : 2 ≤ d → 1 ≤ Λ → measurableCorrectors_statement d Λ`, the form the
consumer `theorem_9_12_of` takes (`hcorr`; check coord-check-b19-d1: no `2 ≤ d` in the definition,
the theorem carries `2 ≤ d` and `1 ≤ Λ`).

* `1 < Λ`: the coordinate correctors of the homogenization data with continuous, jointly
  measurable potentials (`homogenizationDataExists_continuous_unitVector`, Section 3.4 library
  FILL: the potential as a limit of line integrals of mollified gradients).
* `Λ = 1`: every coefficient field is the identity (`coefficientField_one_eq`), so `φ_e = 0` is a
  corrector in every direction (`zeroCorrectorOne`): the field `e` is constant, hence
  divergence-free.
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

open Lemma918Bridges

variable {d : ℕ}

/-- **The zero corrector for `Λ = 1`**: every coefficient field is the identity, so `x ↦ e·x` is
`a`-harmonic and `φ_e = 0` is a corrector. -/
def zeroCorrectorOne (P : Measure (CoefficientField d 1)) (e : Vec d) : Corrector P e where
  potential _ _ := 0
  grad _ _ := 0
  measurable_grad := measurable_const
  weak_gradient := Eventually.of_forall fun _ => hasWeakGradient_const 0
  locally_square_integrable := Eventually.of_forall fun _ _ _ =>
    ⟨(MemLp.zero : MemLp (0 : Vec d → ℝ) 2 _), (MemLp.zero : MemLp (0 : Vec d → Vec d) 2 _)⟩
  stationary := fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl
  harmonic := Eventually.of_forall fun a => by
    have h : (fun x => (a x).mulVec (e + (fun _ _ => (0 : Vec d)) a x)) = fun _ => e := by
      funext x
      rw [show a x = (1 : Mat d) from coefficientField_one_eq a x, add_zero, Matrix.one_mulVec]
    rw [h]
    exact hasWeakDivergence_const_field e
  sublinear := Eventually.of_forall fun _ => by
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, average_zero,
      Real.sqrt_zero, mul_zero]
    exact tendsto_const_nhds

/-- **b19 proved**: for `d ≥ 2` and `Λ ≥ 1`, every law has correctors in the coordinate directions
whose potentials are jointly measurable and almost surely continuous. -/
theorem measurableCorrectors (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    measurableCorrectors_statement d Λ := by
  intro P hP
  rcases hΛ.lt_or_eq with h1 | rfl
  · obtain ⟨H, hm, hc⟩ := homogenizationDataExists_continuous_unitVector d hd Λ h1 P hP
    exact ⟨fun k => H.corrector (unitVector k), fun k => ⟨hm k, hc k⟩⟩
  · exact ⟨fun k => zeroCorrectorOne P (unitVector k),
      fun k => ⟨measurable_const, Eventually.of_forall fun _ => continuous_const⟩⟩

end QSH
