import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimatesCorrected

/-!
# Bounded overlap of the patches `z + □` of the partition of unity

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10, Steps 5–8.

At most `3 ^ d` points `n ∈ ℤᵈ` satisfy `|xᵢ - ρ nᵢ| ≤ ρ` for every `i`, that is, a point of `ℝᵈ`
lies in at most `3 ^ d` of the cubes `ρ n + [-ρ, ρ]ᵈ`. A sum of fields of which at most `N` are
nonzero at each point has `L²` norm squared at most `N` times the sum of the squared `L²` norms.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Bounded overlap of the lattice cubes**: at most `3^d` points `n ∈ ℤᵈ` satisfy
`|xᵢ - ρ nᵢ| ≤ ρ` for every `i`. -/
theorem card_filter_abs_sub_le_le {ρ : ℝ} (hρ : 0 < ρ) (x : Vec d) (S : Finset (Fin d → ℤ)) :
    (S.filter (fun n => ∀ i, |x i - ρ * n i| ≤ ρ)).card ≤ 3 ^ d := by
  classical
  have key : ∀ n : Fin d → ℤ, (∀ i, |x i - ρ * n i| ≤ ρ) →
      ∀ i, 0 ≤ n i - ⌈x i / ρ - 1⌉ ∧ n i - ⌈x i / ρ - 1⌉ ≤ 2 := by
    intro n hn i
    obtain ⟨h1, h2⟩ := abs_le.mp (hn i)
    have a1 : x i / ρ - 1 ≤ (n i : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hρ]; nlinarith
    have a2 : (n i : ℝ) ≤ x i / ρ + 1 := by
      have : (n i : ℝ) - 1 ≤ x i / ρ := by
        rw [le_div_iff₀ hρ]; nlinarith
      linarith
    have b1 : ⌈x i / ρ - 1⌉ ≤ n i := Int.ceil_le.mpr a1
    have b2 : x i / ρ - 1 ≤ (⌈x i / ρ - 1⌉ : ℝ) := Int.le_ceil _
    have b3 : (n i : ℝ) - ⌈x i / ρ - 1⌉ ≤ 2 := by linarith
    exact ⟨by omega, by exact_mod_cast b3⟩
  refine (Finset.card_le_card_of_injOn
    (fun n i => (n i - ⌈x i / ρ - 1⌉).toNat)
    (t := Fintype.piFinset fun _ : Fin d => Finset.range 3) ?_ ?_).trans ?_
  · intro n hn
    have hn' := key n (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    beta_reduce
    have := hn' i
    omega
  · intro n hn m hm hnm
    have hn' := key n (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).2
    have hm' := key m (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).2
    funext i
    have := congrFun hnm i
    have := hn' i
    have := hm' i
    simp only at *
    omega
  · simp [Fintype.card_piFinset]

/-- **Sums with bounded overlap in `L²`**: if at each point at most `N` of the fields `Fₙ`,
`n ∈ S`, are nonzero, then `∫_U |Σₙ Fₙ|² ≤ N Σₙ ∫_U |Fₙ|²`. -/
theorem integral_euclideanSq_finsetSum_le {ι : Type*} (S : Finset ι) {U : Set (Vec d)}
    {F : ι → Vec d → Vec d} {N : ℕ} (hN : ∀ x, (S.filter (fun n => F n x ≠ 0)).card ≤ N)
    (hF : ∀ n ∈ S, MemLp (F n) 2 (volume.restrict U)) :
    ∫ x in U, euclideanSq (∑ n ∈ S, F n x) ≤ N * ∑ n ∈ S, ∫ x in U, euclideanSq (F n x) := by
  classical
  have hint : ∀ n ∈ S, Integrable (fun x => euclideanSq (F n x)) (volume.restrict U) :=
    fun n hn => integrable_euclideanSq_of_memLp (hF n hn)
  have hsum : MemLp (fun x => ∑ n ∈ S, F n x) 2 (volume.restrict U) := by
    have := memLp_finsetSum' S hF
    simpa [Finset.sum_fn] using this
  have hpt : ∀ x, euclideanSq (∑ n ∈ S, F n x) ≤ N * ∑ n ∈ S, euclideanSq (F n x) := by
    intro x
    rw [← Finset.sum_filter_ne_zero (s := S) (f := fun n => F n x)]
    refine (euclideanSq_sum_le _ _).trans ?_
    have hsub : ∑ n ∈ S.filter (fun n => F n x ≠ 0), euclideanSq (F n x) ≤
        ∑ n ∈ S, euclideanSq (F n x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ => euclideanSq_nonneg _)
    have hnn : 0 ≤ ∑ n ∈ S.filter (fun n => F n x ≠ 0), euclideanSq (F n x) :=
      Finset.sum_nonneg fun n _ => euclideanSq_nonneg _
    calc ((S.filter (fun n => F n x ≠ 0)).card : ℝ) *
          ∑ n ∈ S.filter (fun n => F n x ≠ 0), euclideanSq (F n x)
        ≤ N * ∑ n ∈ S.filter (fun n => F n x ≠ 0), euclideanSq (F n x) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hN x) hnn
      _ ≤ N * ∑ n ∈ S, euclideanSq (F n x) :=
          mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg N)
  calc ∫ x in U, euclideanSq (∑ n ∈ S, F n x)
      ≤ ∫ x in U, (N : ℝ) * ∑ n ∈ S, euclideanSq (F n x) :=
        integral_mono (integrable_euclideanSq_of_memLp hsum)
          ((integrable_finsetSum S hint).const_mul _) hpt
    _ = N * ∑ n ∈ S, ∫ x in U, euclideanSq (F n x) := by
        rw [integral_const_mul, integral_finsetSum S hint]

end QSH
