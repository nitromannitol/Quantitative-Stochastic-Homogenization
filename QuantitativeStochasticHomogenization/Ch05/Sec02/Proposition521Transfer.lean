import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Laws of families of real random variables, and the transfer of almost sure properties

Used by Proposition 5.21 (`W^{-α,∞}_{pot,loc}` clause) and its version on a given probability
space: two families of real random variables whose finite-dimensional laws agree have the same
law on `ι → ℝ` (uniqueness of projective limits: the measurable cylinders are a π-system
generating the product σ-algebra). Hence a property of the whole family that is measurable on
`ι → ℝ` (for instance a bound on a countable supremum) holds almost surely for one family if and
only if it does for the other.
-/

open MeasureTheory Set

noncomputable section

namespace QSH.WhiteNoise

variable {ι Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
  {μ' : Measure Ω'} {X : ι → Ω → ℝ} {X' : ι → Ω' → ℝ}

/-- The law of `(X_k)_{k ∈ J}` is the image of the law of `(X_{e j})_{j < n}` for an enumeration `e`
of the finite set `J`. -/
private theorem map_finset_eq_map_enum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ι → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (J : Finset ι) :
    μ.map (fun o (k : J) => X k o) =
      (μ.map fun o (j : Fin J.card) => X (J.equivFin.symm j) o).map
        fun y (k : J) => y (J.equivFin k) := by
  rw [Measure.map_map (measurable_pi_iff.2 fun k => measurable_pi_apply _)
    (measurable_pi_iff.2 fun j => hX _)]
  congr 1
  funext o k
  simp

/-- **Equal finite-dimensional laws give equal laws on `ι → ℝ`**: if for every finite list
`e : Fin n → ι` of indices the vectors `(X_{e j})_j` and `(X'_{e j})_j` have the same law, then so do
the families `(X_k)_k` and `(X'_k)_k`. -/
theorem map_pi_eq_of_map_fin_eq [IsFiniteMeasure μ] (hX : ∀ k, Measurable (X k))
    (hX' : ∀ k, Measurable (X' k))
    (h : ∀ (n : ℕ) (e : Fin n → ι),
      μ.map (fun o j => X (e j) o) = μ'.map fun o j => X' (e j) o) :
    μ.map (fun o k => X k o) = μ'.map fun o k => X' k o := by
  set P : ∀ J : Finset ι, Measure (∀ _ : J, ℝ) := fun J => μ.map fun o (k : J) => X k o
  have hP : ∀ J, IsFiniteMeasure (P J) := fun J => inferInstance
  have hlim : IsProjectiveLimit (μ.map fun o k => X k o) P := by
    intro J
    exact Measure.map_map (Finset.measurable_restrict J) (measurable_pi_iff.2 hX)
  have hlim' : IsProjectiveLimit (μ'.map fun o k => X' k o) P := by
    intro J
    rw [Measure.map_map (Finset.measurable_restrict J) (measurable_pi_iff.2 hX')]
    change μ'.map (fun o (k : J) => X' k o) = P J
    simp only [P]
    rw [map_finset_eq_map_enum hX' J, map_finset_eq_map_enum hX J,
      h J.card fun j => (J.equivFin.symm j : ι)]
  exact hlim.unique hlim'

/-- **Transfer of an almost sure property of a family**: with equal finite-dimensional laws, a
property of the whole family given by a measurable set of `ι → ℝ` that holds almost surely for
`(X_k)` holds almost surely for `(X'_k)`. -/
theorem ae_pi_mem_of_map_fin_eq [IsFiniteMeasure μ] (hX : ∀ k, Measurable (X k))
    (hX' : ∀ k, Measurable (X' k))
    (h : ∀ (n : ℕ) (e : Fin n → ι),
      μ.map (fun o j => X (e j) o) = μ'.map fun o j => X' (e j) o)
    {S : Set (ι → ℝ)} (hS : MeasurableSet S) (hae : ∀ᵐ o ∂μ, (fun k => X k o) ∈ S) :
    ∀ᵐ o ∂μ', (fun k => X' k o) ∈ S := by
  have h1 : ∀ᵐ y ∂μ.map (fun o k => X k o), y ∈ S :=
    (ae_map_iff (measurable_pi_iff.2 hX).aemeasurable hS).2 hae
  rw [map_pi_eq_of_map_fin_eq hX hX' h] at h1
  exact (ae_map_iff (measurable_pi_iff.2 hX').aemeasurable hS).1 h1

end QSH.WhiteNoise
