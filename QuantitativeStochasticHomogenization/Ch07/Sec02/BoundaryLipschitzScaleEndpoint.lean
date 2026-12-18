import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryLipschitzScale
import QuantitativeStochasticHomogenization.Ch07.Sec01.LipschitzScaleEndpoint

/-! The common boundary scale with equality allowed in the ellipticity bound. -/

namespace QSH

/-- The same boundary net construction, using the interior scale including Λ=1. -/
theorem boundaryLipschitzScale_exists_of_uniform_of_one_le (h : theorem_3_26_uniform_statement) :
    boundaryLipschitzScale_exists_statement_of_one_le :=
  fun d Λ s γ U hd hΛ hs hsd hγ hγ1 hU hUb =>
    boundaryLipschitzScaleAt_of_theorem326UniformAt_of_interiorScale hd (h d Λ hd hΛ)
      (fun t ht htd => lipschitzScale_exists_of_one_le d Λ t hd hΛ ht htd)
      s γ U hs hsd hγ hγ1 hU hUb

end QSH
