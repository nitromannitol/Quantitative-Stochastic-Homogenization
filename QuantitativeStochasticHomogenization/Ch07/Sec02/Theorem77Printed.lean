import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryScaleApplication
import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryScaleComponents
import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryCutoff
import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryLipschitzScaleEndpoint
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326UniformFinal

namespace QSH

/-- Theorem 7.7 given the boundary Lipschitz scale on connected domains.
The finite-component construction gives a common scale for both domains. -/
theorem theorem_7_7_of_boundaryLipschitzScale (h : boundaryLipschitzScale_exists_statement) :
    theorem_7_7_statement := by
  intro d Λ s γ U hd hΛ hs hs2 hγ hγ1 hU hUb V hV
  obtain ⟨CX, CL, hCX, hCL, hscale⟩ :=
    exists_boundaryLipschitzScale_pair h hd hΛ hs hs2 hγ hγ1 hU hUb hV
  exact ⟨CX, CL, hCX, hCL, hscale,
    theorem_7_7_estimate_of_maximal theorem_7_7_maximal
      (by omega) hΛ.le hCL hγ hγ1 hU hUb hV⟩

/-- The common-scale construction and maximal estimate including Λ=1. -/
theorem theorem_7_7_of_one_le : theorem_7_7_statement_of_one_le := by
  intro d Λ s γ U hd hΛ hs hs2 hγ hγ1 hU hUb V hV
  obtain ⟨CX, CL, hCX, hCL, hscale⟩ := exists_boundaryLipschitzScale_pair_of_one_le
    (boundaryLipschitzScale_exists_of_uniform_of_one_le theorem_3_26_uniform)
      hd hΛ hs hs2 hγ hγ1 hU hUb hV
  exact ⟨CX, CL, hCX, hCL, hscale,
    theorem_7_7_estimate_of_maximal theorem_7_7_maximal
      (by omega) hΛ hCL hγ hγ1 hU hUb hV⟩

/-- Theorem 7.7 in the original statement. -/
theorem theorem_7_7 : theorem_7_7_statement :=
  fun d Λ s γ U hd hΛ => theorem_7_7_of_one_le d Λ s γ U hd hΛ.le

end QSH
