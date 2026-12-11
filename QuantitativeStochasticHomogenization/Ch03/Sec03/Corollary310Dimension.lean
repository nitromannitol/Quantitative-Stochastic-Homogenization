import QuantitativeStochasticHomogenization.Ch03.Sec03.Corollary310
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38DimensionInduction

/-!
# Corollary 3.10, (3.80): the direction of `A_k[p]`

AKM 6774-6777: "In particular, P-almost surely, we have, for every k ∈ N and p ∈ P_k,
dim(A_k[p]) = dim(A_k) = (d+k−1 choose k) + (d+k−2 choose k−1)." (3.80)

`A_k[p]` (`solutionGrowthSpaceSource`) is an affine space with direction `A_k`
(`corollary_3_10_affine`, by linearity). Its dimension is that of its direction, the span of its
differences (`vectorSpan`); modulo almost-everywhere equality, as `A_k` is measured in (3.76) and
(3.42) (`classSpan`, `equation_3_42`), this direction is `classSpan A_k`
(`vectorSpan_mkQ_solutionGrowthSpaceSource`) as soon as `A_k[p]` is nonempty. With `(ii)_k` of
`corollary_3_10` (nonemptiness) and `equation_3_42` (`dim A_k` and its count) this gives (3.80).
-/

open MeasureTheory Module

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The direction of the affine space `A_k[p]` is `A_k`: for `v ∈ A_k[p]`, the span of the
differences `A_k[p] - A_k[p]` is the subspace `A_k`. -/
theorem vectorSpan_solutionGrowthSpaceSource {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {p v : Vec d → ℝ} (hv : v ∈ solutionGrowthSpaceSource a A k p) :
    vectorSpan ℝ (solutionGrowthSpaceSource a A k p) = solutionGrowthSubmodule a k := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ hv]
  have hS : (· -ᵥ v) '' solutionGrowthSpaceSource a A k p = solutionGrowthSpace a k := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact sub_mem_solutionGrowthSpace_of_source hu hv
    · intro hw
      refine ⟨fun x => v x + w x, add_mem_solutionGrowthSpaceSource hv hw, ?_⟩
      funext x
      simp
  rw [hS]
  exact Submodule.span_eq (solutionGrowthSubmodule a k)

/-- Modulo almost-everywhere equality, the direction of `A_k[p]` is `A_k`. -/
theorem vectorSpan_mkQ_solutionGrowthSpaceSource {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {p v : Vec d → ℝ} (hv : v ∈ solutionGrowthSpaceSource a A k p) :
    vectorSpan ℝ ((aeNullSubmodule d).mkQ '' solutionGrowthSpaceSource a A k p) =
      classSpan (solutionGrowthSpace a k) := by
  set f := (aeNullSubmodule d).mkQ
  rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem f hv), Set.image_image]
  have e : (fun u => f u -ᵥ f v) = f ∘ (· -ᵥ v) := funext fun u => by simp [vsub_eq_sub]
  rw [e, Set.image_comp, Submodule.span_image, ← vectorSpan_eq_span_vsub_set_right ℝ hv,
    vectorSpan_solutionGrowthSpaceSource hv, classSpan]
  show _ = Submodule.map _ (Submodule.span ℝ (solutionGrowthSubmodule a k : Set (Vec d → ℝ)))
  rw [Submodule.span_eq]

end QSH
