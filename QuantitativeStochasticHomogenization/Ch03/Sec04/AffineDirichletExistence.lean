import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy

/-!
# Weak solutions with affine Dirichlet data

The variational Dirichlet minimizer supplies the solution with affine boundary
data used in the proof of Lemma 3.17.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The flux of a Dirichlet minimizer has zero weak divergence. -/
theorem IsDirichletMinimizer.hasWeakDivergence {a : CoefficientField d Λ}
    {U : Set (Vec d)} {e : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (h : IsDirichletMinimizer a U e v g) (hUt : volume U ≠ ⊤) :
    HasWeakDivergence U (fun x => (a x).mulVec (e + g x)) (fun _ => 0) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hG : MemLp (fun x => e + g x) 2 (volume.restrict U) :=
    (memLp_const e).add h.1.2.1
  exact hasWeakDivergence_of_setIntegral_dot_eq_zero a hUt hG
    (fun _ _ hw => h.integral_dot_eq_zero hUt hw)

/-- A bounded set of positive measure admits a weak solution with affine boundary data. -/
theorem exists_affineDirichlet_solution [NeZero d] (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hU : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (e : Vec d) :
    ∃ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H01 U (fun x => u x - dot e x) (fun x => g x - e) ∧
      HasWeakDivergence U (fun x => (a x).mulVec (g x)) (fun _ => 0) := by
  obtain ⟨v, g, hv⟩ := exists_isDirichletMinimizer a hU hU0 e
  refine ⟨fun x => dot e x + v x, fun x => e + g x, ?_, hv.hasWeakDivergence hU.measure_lt_top.ne⟩
  simpa only [add_sub_cancel_left] using hv.1

end QSH
