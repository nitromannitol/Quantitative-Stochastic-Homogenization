import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination

/-!
# Common weak data for linearized correctors

The weak gradient, local square integrability, and corrected flux equation of the linearized
correctors hold simultaneously for every direction on a single almost-sure event.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

/-- The linearized correctors have their weak data on one event for all directions. -/
theorem HomogenizationData.linearize_weak_data {d : ℕ} {Λ : ℝ}
    {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) :
    ∀ᵐ a ∂P, ∀ e : Vec d,
      HasWeakGradient Set.univ ((S.linearize.corrector e).potential a)
        ((S.linearize.corrector e).grad a) ∧
      (∀ R : ℝ, 0 < R →
        MemLp ((S.linearize.corrector e).potential a) 2 (volume.restrict (ball 0 R)) ∧
        MemLp ((S.linearize.corrector e).grad a) 2 (volume.restrict (ball 0 R))) ∧
      HasWeakDivergence Set.univ
        (fun x => (a x).mulVec (e + (S.linearize.corrector e).grad a x)) (fun _ => 0) := by
  filter_upwards [ae_all_iff.mpr (fun i : Fin d =>
    (S.corrector (unitVector i)).weak_gradient),
    ae_all_iff.mpr (fun i : Fin d =>
      (S.corrector (unitVector i)).locally_square_integrable),
    ae_all_iff.mpr (fun i : Fin d => (S.corrector (unitVector i)).harmonic)] with a hw hl hh
  intro e
  refine ⟨?_, ?_, ?_⟩
  · exact HasWeakGradient.finsetSum (Finset.univ : Finset (Fin d)) (fun i => e i) fun i _ => hw i
  · intro R hR
    exact ⟨memLp_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
        ((hl i R hR).1.const_mul (e i)),
      memLp_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
        ((hl i R hR).2.const_smul (e i))⟩
  · have heq : (fun x => (a x).mulVec (e + (S.linearize.corrector e).grad a x)) =
        fun x => ∑ i : Fin d, e i • (a x).mulVec
          (unitVector i + (S.corrector (unitVector i)).grad a x) := by
      funext x
      calc
        (a x).mulVec (e + (S.linearize.corrector e).grad a x) =
            (a x).mulVec ((∑ i : Fin d, e i • unitVector i) +
              ∑ i : Fin d, e i • (S.corrector (unitVector i)).grad a x) := by
          rw [sum_smul_unitVector_eq, HomogenizationData.linearize_grad]
        _ = ∑ i : Fin d, e i • (a x).mulVec
            (unitVector i + (S.corrector (unitVector i)).grad a x) := by
          rw [← Finset.sum_add_distrib, Matrix.mulVec_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [← smul_add, Matrix.mulVec_smul]
    rw [heq]
    exact HasWeakDivergence.finsetSum_zero _ (fun i => e i) fun i _ => hh i

end QSH
