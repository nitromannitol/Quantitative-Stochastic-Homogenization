import QuantitativeStochasticHomogenization.AppB.DirichletUpper
import QuantitativeStochasticHomogenization.AppB.TraceKernelUpgrade
import QuantitativeStochasticHomogenization.AppB.KadlecInequalitySmoothConvex

/-!
# The zero-boundary estimate for the full exponent interval

At the higher exponent membership of the zero-trace kernel follows by
compatibility with the trace at exponent two. The adjoint argument gives
all exponents strictly between 3/2 and 2.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QSH.Dirichlet

variable {n : ℕ} {U : Set (Vec (n+1))} {p : ℝ}

theorem vectorEstimate_above_two (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hp : 2 ≤ p) (hp3 : p < 3) : VectorEstimate U p := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  apply vectorEstimate_of_upgrade hU hb hp hp3
  intro u g hu w
  have hv : IsW01p U (ENNReal.ofReal 2) u g := by simpa using hu.isW01p_two
  exact mem_w10pGraph_of_mem_w10qGraph hU hb (by norm_num : (1:ℝ) < 2) hp
    (u := w.toW1pFunction) (v := hv.1.toW1pFunction) (Filter.EventuallyEq.rfl)
    (Filter.EventuallyEq.rfl) (zeroGraph hU.1 hv).property

theorem vectorEstimate (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hp : 3 / 2 < p) (hp3 : p < 3) : VectorEstimate U p := by
  rcases lt_or_ge p 2 with h|h
  · have h1 : 0 < p - 1 := by linarith
    exact vectorEstimate_below_two (Nat.succ_pos _) hU hb hp h
      (vectorEstimate_above_two hU hb ((le_div_iff₀ h1).mpr (by linarith))
        ((div_lt_iff₀ h1).mpr (by linarith)))
  exact vectorEstimate_above_two hU hb h hp3

end QSH.Dirichlet
