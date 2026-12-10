import QuantitativeStochasticHomogenization.Front.Notation

/-!
# The nearest lattice point

`latticeRound z = ⌊z + 1/2⌋ ∈ ℤ^d`, with `|z − latticeRound z| ≤ √d`. Used to reduce translations
by `z ∈ ℝ^d` to lattice translations (Theorem 3.8, Proposition 3.21).
-/

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanNorm_le_sqrt_mul_of_abs_le' {v : Vec d} {M : ℝ}
    (h : ∀ l, |v l| ≤ M) : euclideanNorm v ≤ Real.sqrt d * M := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp [euclideanNorm, euclideanSq, dot]
  have hM : 0 ≤ M := (abs_nonneg _).trans (h ⟨0, hd⟩)
  have hsq : euclideanSq v ≤ d * M ^ 2 := by
    unfold euclideanSq dot
    calc ∑ l, v l * v l ≤ ∑ _l : Fin d, M ^ 2 := Finset.sum_le_sum fun l _ => by
          have := h l
          nlinarith [abs_nonneg (v l), sq_abs (v l)]
      _ = d * M ^ 2 := by simp
  calc euclideanNorm v ≤ Real.sqrt (d * M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * M := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hM]

/-- The lattice point `⌊z + 1/2⌋` nearest to `z`. -/
def latticeRound (z : Vec d) : LatticeIndex d := fun i => ⌊z i + 1 / 2⌋

theorem measurable_latticeRound : Measurable (latticeRound (d := d)) :=
  measurable_pi_iff.mpr fun i => Int.measurable_floor.comp ((measurable_pi_apply i).add_const _)

theorem euclideanNorm_sub_latticeRound_le (z : Vec d) :
    euclideanNorm (z - latticeShift (latticeRound z)) ≤ Real.sqrt d := by
  have h : ∀ i, |(z - latticeShift (latticeRound z)) i| ≤ 1 := by
    intro i
    simp only [Pi.sub_apply, latticeShift, latticeRound]
    have h1 := Int.floor_le (z i + 1 / 2)
    have h2 := Int.lt_floor_add_one (z i + 1 / 2)
    rw [abs_le]
    constructor <;> linarith
  have := euclideanNorm_le_sqrt_mul_of_abs_le' h
  rwa [mul_one] at this

end QSH
