import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicCells

/-!
# Dyadic ancestors

Every dyadic cell is contained in a unique cell at each coarser integer scale.
-/

open Set

namespace QSH.WhiteNoise

/-- The index of the parent of a dyadic cell, using Euclidean integer division. -/
def dyadicParent {d : ℕ} (w : Fin d → ℤ) : Fin d → ℤ :=
  fun i => w i / 2

/-- The remainder bit identifying a cell among its parent's children. -/
def dyadicChildBit {d : ℕ} (w : Fin d → ℤ) : Fin d → Fin 2 :=
  fun i => if w i % 2 = 0 then 0 else 1

theorem dyadicChildBit_eq_emod {d : ℕ} (w : Fin d → ℤ) (i : Fin d) :
    ((dyadicChildBit w i : ℕ) : ℤ) = w i % 2 := by
  have hmod : 0 ≤ w i % 2 ∧ w i % 2 < 2 :=
    ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
  by_cases h : w i % 2 = 0
  · simp [dyadicChildBit, h]
  · simp only [dyadicChildBit, h, ↓reduceIte, Fin.val_one, Nat.cast_one]
    omega

theorem dyadicParent_childBit {d : ℕ} (w : Fin d → ℤ) :
    (fun i => 2 * dyadicParent w i + (dyadicChildBit w i : ℕ)) = w := by
  funext i
  change 2 * (w i / 2) + ((dyadicChildBit w i : ℕ) : ℤ) = w i
  rw [dyadicChildBit_eq_emod, add_comm]
  exact Int.emod_add_mul_ediv (w i) 2

theorem dyadicCell_subset_parent {d : ℕ} (n : ℤ) (w : Fin d → ℤ) :
    dyadicCell (n + 1) w ⊆ dyadicCell n (dyadicParent w) := by
  intro x hx
  rw [dyadicCell_eq_iUnion_children]
  apply Set.mem_iUnion.mpr
  refine ⟨dyadicChildBit w, ?_⟩
  rw [dyadicParent_childBit]
  exact hx

theorem exists_dyadicCell_ancestor {d : ℕ} (n : ℤ) (k : ℕ) (w : Fin d → ℤ) :
    ∃ z, dyadicCell (n + (k : ℤ)) w ⊆ dyadicCell n z := by
  induction k generalizing w with
  | zero => exact ⟨w, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih (dyadicParent w)
    refine ⟨z, ?_⟩
    apply Set.Subset.trans ?_ hz
    simpa only [Nat.cast_succ, add_assoc] using dyadicCell_subset_parent (n + (k : ℤ)) w

theorem dyadicCell_nonempty {d : ℕ} (n : ℤ) (w : Fin d → ℤ) :
    (dyadicCell n w).Nonempty := by
  refine ⟨fun i => (2 : ℝ) ^ (-n) * (w i : ℝ), ?_⟩
  rw [mem_dyadicCell_iff]
  intro i
  have h : (0 : ℝ) < (2 : ℝ) ^ (-n) := by positivity
  constructor
  · exact le_rfl
  · nlinarith

theorem existsUnique_dyadicCell_ancestor {d : ℕ} (n : ℤ) (k : ℕ) (w : Fin d → ℤ) :
    ∃! z, dyadicCell (n + (k : ℤ)) w ⊆ dyadicCell n z := by
  obtain ⟨z, hz⟩ := exists_dyadicCell_ancestor n k w
  refine ⟨z, hz, ?_⟩
  intro z' hz'
  by_contra hne
  obtain ⟨x, hx⟩ := dyadicCell_nonempty (n + (k : ℤ)) w
  exact (Set.disjoint_left.mp (pairwise_disjoint_dyadicCell n hne)) (hz' hx) (hz hx)

end QSH.WhiteNoise
