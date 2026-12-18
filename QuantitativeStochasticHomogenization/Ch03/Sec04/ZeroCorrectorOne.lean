import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitEllipticity

/-!
# The zero corrector at unit ellipticity

The coefficient field is the identity. The zero potential is a corrector for every law and
slope because the resulting flux is the constant vector given by the slope.
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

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
      rw [a.eq_one_of_unit_ellipticity x, add_zero, Matrix.one_mulVec]
    rw [h]
    exact hasWeakDivergence_const_field e
  sublinear := Eventually.of_forall fun _ => by
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, average_zero,
      Real.sqrt_zero, mul_zero]
    exact tendsto_const_nhds

end QSH
