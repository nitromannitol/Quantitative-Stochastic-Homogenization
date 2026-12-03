import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricHeatKernelTimeIteration
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOrderedHeatKernelTime
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOffDiagonalHeatKernel

/-!
# Mixed heat kernel derivative bounds

Mixed time and ordered spatial derivatives of the heat kernel vanish to arbitrary
order in time uniformly away from the origin. They are also uniformly bounded
when time is separated from zero.
-/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem abs_list_sum_le_of_bound {α : Type*} (W : List α) (f C : α → ℝ)
    (q : ℝ) (h : ∀ w, |f w| ≤ C w * q) :
    |(W.map f).sum| ≤ (W.map C).sum * q := by
  induction W with
  | nil => simp
  | cons w W ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h w) ih)

private theorem list_sum_nonneg_of_nonneg {α : Type*} (W : List α) (C : α → ℝ)
    (hC : ∀ w, 0 ≤ C w) : 0 ≤ (W.map C).sum := by
  induction W with
  | nil => simp
  | cons w W ih => simpa only [List.map_cons, List.sum_cons] using add_nonneg (hC w) ih

private theorem exists_iteratedDeriv_bound (F : List (Fin d) → ℝ → Vec d → ℝ)
    (hF : ∀ l t, 0 < t → ∀ z,
      HasDerivAt (fun s => F l s z) (∑ i, F (l ++ [i, i]) t z) t)
    (P : ℝ → Vec d → Prop) (q : ℝ → ℝ)
    (hP : ∀ t z, P t z → 0 < t)
    (hbound : ∀ l, ∃ C : ℝ, 0 ≤ C ∧ ∀ t z, P t z → |F l t z| ≤ C * q t)
    (n : ℕ) (l : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t z, P t z →
      |iteratedDeriv n (fun s => F l s z) t| ≤ C * q t := by
  classical
  choose C hC hbound using hbound
  obtain ⟨W, _, hW⟩ := exists_iteratedDeriv_eq_sum F hF n l
  refine ⟨(W.map C).sum, list_sum_nonneg_of_nonneg W C hC, ?_⟩
  intro t z hp
  rw [hW t (hP t z hp) z]
  exact abs_list_sum_le_of_bound W (fun w => F w t z) C (q t)
    (fun w => hbound w t z hp)

/-- Mixed derivatives decay to arbitrary order at positive distance from the pole. -/
theorem abs_iteratedDeriv_heatKernelDeriv_le_pow_of_norm_ge
    (n : ℕ) (l : List (Fin d)) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : Vec d,
      δ ≤ euclideanNorm z →
      |iteratedDeriv n (fun s => heatKernelDeriv s l z) t| ≤ C * t ^ m := by
  have hspatial : ∀ w : List (Fin d), ∃ C : ℝ, 0 ≤ C ∧
      ∀ t z, (0 < t ∧ t ≤ 1 ∧ δ ≤ euclideanNorm z) →
        |heatKernelDeriv t w z| ≤ C * t ^ m := by
    intro w
    obtain ⟨C, hC, hbound⟩ :=
      abs_multiIndexDerivative_euclideanHeatKernel_le_pow_of_norm_ge (countIndex w.get) m hδ
    refine ⟨C, hC, ?_⟩
    intro t z ⟨ht, ht1, hz⟩
    rw [← List.ofFn_get w, heatKernelDeriv_ofFn_eq]
    exact hbound t ht ht1 z hz
  obtain ⟨C, hC, hbound⟩ := exists_iteratedDeriv_bound
    (fun w t z => heatKernelDeriv t w z)
    (fun w t ht z => hasDerivAt_heatKernelDeriv_time ht w z)
    (fun t z => 0 < t ∧ t ≤ 1 ∧ δ ≤ euclideanNorm z) (fun t => t ^ m)
    (fun _ _ h => h.1) hspatial n l
  exact ⟨C, hC, fun t ht ht1 z hz => hbound t z ⟨ht, ht1, hz⟩⟩

/-- Mixed derivatives are uniformly bounded when time is bounded away from zero. -/
theorem abs_iteratedDeriv_heatKernelDeriv_le_of_pos_le
    (n : ℕ) (l : List (Fin d)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, η ≤ t → t ≤ 1 → ∀ z : Vec d,
      |iteratedDeriv n (fun s => heatKernelDeriv s l z) t| ≤ C := by
  have hspatial : ∀ w : List (Fin d), ∃ C : ℝ, 0 ≤ C ∧
      ∀ t z, (η ≤ t ∧ t ≤ 1) → |heatKernelDeriv t w z| ≤ C * 1 := by
    intro w
    obtain ⟨C, hC, hbound⟩ :=
      abs_multiIndexDerivative_euclideanHeatKernel_le_of_pos_le (countIndex w.get) hη
    refine ⟨C, hC, ?_⟩
    intro t z ⟨ht, ht1⟩
    rw [← List.ofFn_get w, heatKernelDeriv_ofFn_eq, mul_one]
    exact hbound t ht ht1 z
  obtain ⟨C, hC, hbound⟩ := exists_iteratedDeriv_bound
    (fun w t z => heatKernelDeriv t w z)
    (fun w t ht z => hasDerivAt_heatKernelDeriv_time ht w z)
    (fun t _ => η ≤ t ∧ t ≤ 1) (fun _ => 1)
    (fun _ _ h => lt_of_lt_of_le hη h.1) hspatial n l
  refine ⟨C, hC, ?_⟩
  intro t ht ht1 z
  simpa only [mul_one] using hbound t z ⟨ht, ht1⟩

/-- Mixed derivatives are uniformly bounded for times between one half and one. -/
theorem abs_iteratedDeriv_heatKernelDeriv_le_of_half_le
    (n : ℕ) (l : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (1 : ℝ) / 2 ≤ t → t ≤ 1 → ∀ z : Vec d,
      |iteratedDeriv n (fun s => heatKernelDeriv s l z) t| ≤ C :=
  abs_iteratedDeriv_heatKernelDeriv_le_of_pos_le n l (η := (1 : ℝ) / 2) (by norm_num)

end QSH
