import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma322
import QuantitativeStochasticHomogenization.AppB.SobolevSpacesK
import QuantitativeStochasticHomogenization.AppB.W2pBasic
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceCutoff
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceMollify

/-!
# Lemma 3.22 for `ψ ∈ W^{k,p'}_loc`: lemmas independent of the statement

Armstrong–Kuusi–Mourrat, Lemma 3.22 in the printed class `ψ ∈ W^{k,p'}_loc(ℝ^d)` (main's
`lemma_3_22` has `ψ` smooth). The ingredients of the printed proof that do not depend on the
wording of the statement:

* the Leibniz rule for `u χ`, `u ∈ W^{k,q}_loc(U)` with its list-indexed weak derivatives and `χ`
  smooth with compact support in `U`: `∂_l (u χ) = Σ_{(a, b)} ∂_a u ∂_b χ` over the splittings of
  `l` into complementary subsequences (`listSplits`, `leibnizFamily`, `IsWkpLoc.isWkp_mul`).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### The Leibniz rule -/

/-- The splittings `(a, b)` of a list `l` of coordinates into two complementary subsequences, the
terms of the Leibniz rule `∂_l (u χ) = Σ_{(a, b)} ∂_a u ∂_b χ`. -/
def listSplits : List (Fin d) → List (List (Fin d) × List (Fin d))
  | [] => [([], [])]
  | i :: l => (listSplits l).map (fun s => (i :: s.1, s.2)) ++
      (listSplits l).map (fun s => (s.1, i :: s.2))

/-- The first part of a splitting of `l` is no longer than `l`. -/
theorem length_le_of_mem_listSplits :
    ∀ {l : List (Fin d)} {s : List (Fin d) × List (Fin d)}, s ∈ listSplits l →
      s.1.length ≤ l.length
  | [], s, hs => by simp [listSplits] at hs; simp [hs]
  | i :: l, s, hs => by
    simp only [listSplits, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · simpa using length_le_of_mem_listSplits ht
    · exact (length_le_of_mem_listSplits ht).trans (by simp)

/-- The weak derivatives `∂_l (u χ) = Σ_{(a, b)} ∂_a u ∂_b χ` of `u χ`, `g` the weak derivatives of
`u` and `∂_b χ` the classical ones (`listDerivative`). -/
def leibnizFamily (g : List (Fin d) → Vec d → ℝ) (χ : Vec d → ℝ) (l : List (Fin d)) (x : Vec d) :
    ℝ :=
  ((listSplits l).map fun s => g s.1 x * listDerivative s.2 χ x).sum

theorem leibnizFamily_nil (g : List (Fin d) → Vec d → ℝ) (χ : Vec d → ℝ) (x : Vec d) :
    leibnizFamily g χ [] x = g [] x * χ x := by
  simp [leibnizFamily, listSplits, listDerivative]

theorem leibnizFamily_cons (g : List (Fin d) → Vec d → ℝ) (χ : Vec d → ℝ) (i : Fin d)
    (l : List (Fin d)) (x : Vec d) :
    leibnizFamily g χ (i :: l) x = ((listSplits l).map fun s =>
      g (i :: s.1) x * listDerivative s.2 χ x +
        g s.1 x * coordinateDerivative i (listDerivative s.2 χ) x).sum := by
  simp only [leibnizFamily, listSplits, List.map_append, List.map_map, List.sum_append,
    List.sum_map_add]
  rfl

/-- The classical derivatives of a smooth compactly supported `χ` are smooth, compactly
supported, and supported in `tsupport χ`. -/
theorem listDerivative_smooth {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (l : List (Fin d)) :
    ContDiff ℝ (⊤ : ℕ∞) (listDerivative l χ) ∧ HasCompactSupport (listDerivative l χ) ∧
      tsupport (listDerivative l χ) ⊆ tsupport χ := by
  induction l with
  | nil => exact ⟨hχ, hχc, subset_rfl⟩
  | cons i l ih =>
    exact ⟨contDiff_top_coordinateDerivative ih.1 i,
      HasCompactSupport.coordinateDerivative ih.2.1 i,
      (tsupport_fderiv_apply_subset ℝ (unitVector i)).trans ih.2.2⟩

private theorem hasWeakPartialDerivative_list_sum {U : Set (Vec d)} {i : Fin d} {α : Type*}
    (L : List α) {F G : α → Vec d → ℝ} (h : ∀ a ∈ L, HasWeakPartialDerivative U i (F a) (G a)) :
    HasWeakPartialDerivative U i (fun x => (L.map fun a => F a x).sum)
      (fun x => (L.map fun a => G a x).sum) := by
  induction L with
  | nil => simpa using hasWeakPartialDerivative_zero U i
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact hasWeakPartialDerivative_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

private theorem memLp_list_sum {μ : Measure (Vec d)} {q : ℝ≥0∞} {α : Type*} (L : List α)
    {F : α → Vec d → ℝ} (h : ∀ a ∈ L, MemLp (F a) q μ) :
    MemLp (fun x => (L.map fun a => F a x).sum) q μ := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (ih fun b hb => h b (by simp [hb]))

/-- **Leibniz rule.** If `u ∈ W^{k,q}_loc(U)` with weak derivatives `g` and `χ` is smooth with
compact support in `U`, then `u χ ∈ W^{k,q}(U)` with weak derivatives `leibnizFamily g χ`. -/
theorem IsWkpLoc.isWkp_mul {U : Set (Vec d)} {q : ℝ≥0∞} {k : ℕ} {u χ : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hu : IsWkpLoc U q k u g) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    IsWkp U q k (fun x => u x * χ x) (leibnizFamily g χ) where
  nil := by funext x; rw [leibnizFamily_nil, hu.1]
  memLp l hl := by
    refine memLp_list_sum _ fun s hs => ?_
    obtain ⟨hs1, hs2, hs3⟩ := listDerivative_smooth hχ hχc s.2
    obtain ⟨M, hM⟩ := hs1.continuous.bounded_above_of_compact_support hs2
    have hK : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
    have hgK := hu.2.2 _ hχU hχc (s.1) ((length_le_of_mem_listSplits hs).trans hl)
    have heq : (tsupport χ).indicator (fun x => g s.1 x * listDerivative s.2 χ x) =
        fun x => g s.1 x * listDerivative s.2 χ x := by
      refine indicator_eq_self.2 fun x hx => hs3 (subset_tsupport _ ?_)
      exact right_ne_zero_of_mul hx
    rw [← heq]
    exact ((memLp_indicator_iff_restrict hK).2
      (memLp_mul_of_forall_norm_le' hgK hs1.continuous hM)).restrict U
  weak l i hl := by
    have e : leibnizFamily g χ (i :: l) = fun x => ((listSplits l).map fun s =>
        g (i :: s.1) x * listDerivative s.2 χ x +
          g s.1 x * coordinateDerivative i (listDerivative s.2 χ) x).sum :=
      funext (leibnizFamily_cons g χ i l)
    rw [e]
    refine hasWeakPartialDerivative_list_sum _ fun s hs => ?_
    obtain ⟨hs1, hs2, -⟩ := listDerivative_smooth hχ hχc s.2
    have hw := (hu.2.1 s.1 ((length_le_of_mem_listSplits hs).trans_lt hl) i).smooth_mul hs1 hs2
    convert hw using 1
    · funext x; ring
    · funext x; ring

end QSH
