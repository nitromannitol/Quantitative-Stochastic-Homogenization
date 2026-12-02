import QuantitativeStochasticHomogenization.AppB.ZeroBoundaryDualRepresentation
import QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization

/-!
# Local norms of zero-boundary Sobolev duals

The normalized local test norm of a zero-boundary dual agrees with the norm
of any square-integrable distributional representation.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {U V : Set (Vec d)}

/-- A test supported in a subset is a test on the ambient domain. -/
def spatialTestOnSuperset (hVU : V ⊆ U) (ψ : {ψ : Vec d → ℝ // IsSpatialTest V ψ}) :
    PDE.WeakTestFunction U :=
  ⟨ψ.1, ψ.2.1, ψ.2.2.1, ψ.2.2.2.trans hVU⟩

/-- The normalized local negative Sobolev norm of an ambient dual element. -/
def zeroBoundaryDualLocalNorm (hU : IsOpen U) (hVU : V ⊆ U)
    (L : PDE.H10Graph hU →L[ℝ] ℝ) : ℝ≥0∞ :=
  ⨆ ψ : {ψ : Vec d → ℝ // IsSpatialTest V ψ ∧ sobolevOneTestNorm 2 V ψ ≤ 1},
    ENNReal.ofReal |(volume.real V)⁻¹ *
      L (PDE.smoothCompactlySupportedH1GraphToH10Graph hU
        (spatialTestOnSuperset hVU ⟨ψ.1, ψ.2.1⟩))|

/-- Restriction of the distributional pairing to the support of the test. -/
theorem integral_pairing_eq_of_subset (hVU : V ⊆ U) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest V ψ) (f : Vec d → ℝ) (F : Vec d → Vec d) :
    (∫ x in U, (f x * ψ x - dot (F x) (gradient ψ x))) =
      ∫ x in V, (f x * ψ x - dot (F x) (gradient ψ x)) := by
  have hz : ∀ x, x ∉ V → f x * ψ x - dot (F x) (gradient ψ x) = 0 := by
    intro x hx
    have hzero : ψ x = 0 := by
      by_contra hzero
      exact hx (hψ.2.2 (subset_tsupport ψ hzero))
    have hgrad : gradient ψ x = 0 := by
      funext i
      have hi := (isSpatialTest_coordinateDerivative hψ i).2.2
      have : coordinateDerivative i ψ x = 0 := by
        by_contra hzero
        exact hx (hi (subset_tsupport (coordinateDerivative i ψ) hzero))
      exact this
    simp [hzero, hgrad, dot]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (fun hv => hx (hVU hv))),
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]

/-- Every representing pair gives the same normalized local norm of the dual. -/
theorem zeroBoundaryDualLocalNorm_eq (hU : IsOpen U) (hVU : V ⊆ U)
    (L : PDE.H10Graph hU →L[ℝ] ℝ) (f : Vec d → ℝ) (F : Vec d → Vec d)
    (hrep : ∀ φ : PDE.WeakTestFunction U,
      L (PDE.smoothCompactlySupportedH1GraphToH10Graph hU φ) =
        ∫ x in U, (f x * φ.toFun x - dot (F x) (gradient φ.toFun x))) :
    zeroBoundaryDualLocalNorm hU hVU L = negativeSobolevOneNorm 2 V f F := by
  unfold zeroBoundaryDualLocalNorm negativeSobolevOneNorm
  have hq : ENNReal.ofReal ((2 : ℝ) / (2 - 1)) = 2 := by norm_num
  rw [hq]
  refine iSup_congr fun ψ => ?_
  rw [hrep]
  change ENNReal.ofReal |(volume.real V)⁻¹ *
    (∫ x in U, (f x * ψ.1 x - dot (F x) (gradient ψ.1 x)))| = _
  rw [integral_pairing_eq_of_subset hVU ψ.2.1, distributionPairing, setAverage_eq]
  rfl

end QSH
