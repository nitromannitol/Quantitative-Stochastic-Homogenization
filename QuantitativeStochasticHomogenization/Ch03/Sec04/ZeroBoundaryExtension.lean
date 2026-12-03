import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoli
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallDirichlet
import PDEFoundation.Sobolev.H1.ZeroExtension

/-!
# Zero extension of zero-boundary Sobolev data

Zero-boundary Sobolev data extend by zero along an inclusion of open sets.
The extended function and its weak gradient are the literal indicators.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

/-- Extend an `H¹₀` function and its weak gradient by zero to a bounded open superset. -/
theorem H01.zero_extend {d : ℕ} {U V : Set (Vec d)} {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : H01 U u g) (hU : IsOpen U) (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (hUV : U ⊆ V) :
    H01 V (U.indicator u) (U.indicator g) := by
  exact H01_of_h10Function hVb.measure_lt_top.ne
    (hu.toH10Function.zeroExtend hV hU hUV)

end QSH
