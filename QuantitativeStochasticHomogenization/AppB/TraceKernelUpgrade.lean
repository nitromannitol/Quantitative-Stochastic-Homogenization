import QuantitativeStochasticHomogenization.AppB.TraceExponentComparison
import QuantitativeStochasticHomogenization.AppB.TraceKernelLipschitz

/-!
# Consistency of the zero-boundary Sobolev graphs

The trace of a higher-exponent Sobolev representative is zero whenever
its lower-exponent representative belongs to the zero-boundary graph.
-/

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace QSH
variable {n : ℕ}

/-- Higher integrability of an existing zero-boundary Sobolev function
preserves membership of the closed zero-boundary graph. -/
theorem mem_w10pGraph_of_mem_w10qGraph {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    {q p : ℝ} (hq : 1 < q) (hqp : q ≤ p)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    {u : PDE.W1pFunction U (ENNReal.ofReal p)}
    {v : PDE.W1pFunction U (ENNReal.ofReal q)}
    (he : u.toFun =ᵐ[volume.restrict U] v.toFun)
    (hG : u.grad =ᵐ[volume.restrict U] v.grad)
    (hv : v.toW1pGraph ∈ (PDE.w10pGraphClosedSubmodule
      (p := ENNReal.ofReal q) hU.1).toSubmodule) :
    u.toW1pGraph ∈ (PDE.w10pGraphClosedSubmodule
      (p := ENNReal.ofReal p) hU.1).toSubmodule := by
  have hp : 1 < p := hq.trans_le hqp
  have hz := (mem_w10pGraph_iff_isTraceOf_zero hU hUb hq v).1 hv
  obtain ⟨C,hC⟩ := trace_inequality_of_isLipschitzDomain hU hUb hp
  obtain ⟨g,hg⟩ := (hC u).1
  obtain ⟨D,hD⟩ := trace_inequality_of_isLipschitzDomain hU hUb hq
  have hgq := isTraceOf_of_exponent_le hU hUb (by linarith : 0 < q) hqp hg he hG
  have heq := (hD v).2.1 _ _ hgq hz
  exact (mem_w10pGraph_iff_isTraceOf_zero hU hUb hp u).2 (isTraceOf_congr_boundary hg heq)

end QSH
