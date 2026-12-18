import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113Domain
import QuantitativeStochasticHomogenization.Ch11.Sec02.Subadditivity

/-!
# Lemma 1.13 on the domain of Proposition 11.14

The quantitative version in Chapter 1 also supplies the existence form used here.
-/

open MeasureTheory
open scoped ENNReal

namespace QSH

variable {d : ℕ}

/-- **`L²` from `Ĥ⁻¹` for `H¹₀` functions** (used in Proposition 11.14): for an open `U ⊆ □₀` of
positive measure there is `C` such that every `w ∈ H¹₀(U)` with weak gradient `g` satisfies
`‖w‖_{L̲²(U)} ≤ C ‖g‖_{Ĥ⁻¹(U)}`; extend `w` by zero to `□₀` and apply Lemma 1.13. -/
theorem exists_scalarRms_le_vectorHat_of_H01 [NeZero d] {U : Set (Vec d)} (hUo : IsOpen U)
    (hU : U ⊆ triadicCube d 0) (hU0 : volume U ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Vec d → ℝ) (g : Vec d → Vec d), H01 U w g →
      ENNReal.ofReal (scalarRms volume U w) ≤
        ENNReal.ofReal C * vectorHatNegativeSobolevNorm U g := by
  exact ⟨_, lemma113DomainConstant_nonneg d ENNReal.toReal_nonneg,
    fun _ _ h => scalarRms_le_of_H01_of_subset_triadicCube_zero hUo hU hU0 h⟩

end QSH
