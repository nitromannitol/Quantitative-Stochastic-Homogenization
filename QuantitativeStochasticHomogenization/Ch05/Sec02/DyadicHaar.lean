import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicProjection

/-!
# Dyadic Haar functions

The signs of the children of a dyadic cell form a finite Walsh system.
-/

open MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace

noncomputable section

namespace QSH.WhiteNoise

/-- The one-dimensional Haar sign indexed by a mask and a child. -/
def haarSign (m η : Fin 2) : ℝ := if m = 1 ∧ η = 1 then -1 else 1

/-- The product sign on a child of a `d`-dimensional dyadic cell. -/
def haarChildSign {d : ℕ} (m η : Fin d → Fin 2) : ℝ :=
  ∏ i, haarSign (m i) (η i)

private theorem sum_haarSign_mul (a b : Fin 2) :
    (∑ η : Fin 2, haarSign a η * haarSign b η) = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_two, haarSign]

/-- Walsh orthogonality on the finite family of children of a dyadic cell. -/
theorem sum_haarChildSign_mul {d : ℕ} (m k : Fin d → Fin 2) :
    (∑ η : Fin d → Fin 2, haarChildSign m η * haarChildSign k η) =
      if m = k then (2 : ℝ) ^ d else 0 := by
  classical
  simp only [haarChildSign, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (η : Fin 2) => haarSign (m i) η * haarSign (k i) η)]
  simp only [sum_haarSign_mul]
  by_cases h : m = k
  · subst k
    simp
  · have hi : ∃ i, m i ≠ k i := Function.ne_iff.mp h
    obtain ⟨i, hi⟩ := hi
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end QSH.WhiteNoise
