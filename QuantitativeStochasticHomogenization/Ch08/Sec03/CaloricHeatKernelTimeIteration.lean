import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Fintype.Basic

/-!
# Iterated time derivatives for a caloric family

Repeated time differentiation expands into a finite list of ordered spatial labels,
with one pair of equal coordinates appended at each step.
-/

open Filter
open scoped Topology BigOperators

noncomputable section

namespace QSH

variable {d : ℕ}

private def extendCaloricLabels (W : List (List (Fin d))) : List (List (Fin d)) :=
  W.flatMap fun w => (List.finRange d).map fun i => w ++ [i, i]

private theorem hasDerivAt_list_sum (F : List (Fin d) → ℝ → ℝ)
    (hF : ∀ l t, 0 < t → HasDerivAt (F l) (∑ i, F (l ++ [i, i]) t) t)
    (W : List (List (Fin d))) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => (W.map fun w => F w s).sum)
      ((W.map fun w => ∑ i, F (w ++ [i, i]) t).sum) t := by
  induction W with
  | nil => simpa using (hasDerivAt_const t (0 : ℝ))
  | cons w W ih =>
    have h := (hF w t ht).add ih
    have heq : F w + (fun s => (W.map fun v => F v s).sum) =
        (fun s => F w s + (W.map fun v => F v s).sum) := by
      funext s
      rw [Pi.add_apply]
    rw [heq] at h
    simpa only [List.map_cons, List.sum_cons] using h

private theorem sum_extendCaloricLabels (F : List (Fin d) → ℝ → ℝ)
    (W : List (List (Fin d))) (t : ℝ) :
    ((extendCaloricLabels W).map fun w => F w t).sum =
      (W.map fun w => ∑ i, F (w ++ [i, i]) t).sum := by
  induction W with
  | nil => simp [extendCaloricLabels]
  | cons w W ih =>
    simp only [extendCaloricLabels, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Function.comp_def, ← List.sum_toFinset _ (List.nodup_finRange _),
      List.toFinset_finRange]

/-- Iterated time derivatives expand into a list of ordered spatial derivatives,
counting repeated labels with their multiplicity. -/
theorem exists_iteratedDeriv_eq_sum {Z : Type*} (F : List (Fin d) → ℝ → Z → ℝ)
    (hF : ∀ l t, 0 < t → ∀ z,
      HasDerivAt (fun s => F l s z) (∑ i, F (l ++ [i, i]) t z) t)
    (n : ℕ) (l : List (Fin d)) :
    ∃ W : List (List (Fin d)),
      (∀ w ∈ W, w.length = l.length + 2 * n) ∧
      ∀ t, 0 < t → ∀ z, iteratedDeriv n (fun s => F l s z) t = (W.map fun w => F w t z).sum := by
  induction n with
  | zero =>
    refine ⟨[l], ?_, ?_⟩
    · simp
    · intro t ht z
      simp only [iteratedDeriv_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
  | succ n ih =>
    obtain ⟨W, hW, hderiv⟩ := ih
    refine ⟨extendCaloricLabels W, ?_, ?_⟩
    · intro w hw
      obtain ⟨v, hv, i, _, rfl⟩ := by
        simpa only [extendCaloricLabels, List.mem_flatMap, List.mem_map] using hw
      simp only [List.length_append, List.length_cons, List.length_nil]
      rw [hW v hv]
      omega
    · intro t ht z
      let Fz : List (Fin d) → ℝ → ℝ := fun w s => F w s z
      have hev : iteratedDeriv n (Fz l) =ᶠ[𝓝 t] (fun s => (W.map fun w => Fz w s).sum) := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
        exact hderiv s hs z
      change iteratedDeriv (n + 1) (Fz l) t = ((extendCaloricLabels W).map fun w => Fz w t).sum
      rw [iteratedDeriv_succ, sum_extendCaloricLabels Fz W t]
      exact ((hasDerivAt_list_sum Fz (fun w s hs => hF w s hs z) W ht).congr_of_eventuallyEq hev).deriv

end QSH
