import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryLipschitzScale
import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Common Lipschitz scales for a finite family of domains

Theorem 7.7 needs the same random scale on U and on the auxiliary open set of
Lemma 7.15. Take a maximum of the scales of U and each of the finitely many
components of the auxiliary set. The Lipschitz bound remains 2. All constants
are chosen before the law and the scale is jointly measurable for each ε.
-/

open MeasureTheory
open scoped NNReal

namespace QSH

variable {d : ℕ} {Λ s CX CY CL CM : ℝ} {U V : Set (Vec d)}
  {P : Measure (CoefficientField d Λ)}
  {X Y : ℝ → CoefficientField d Λ → Vec d → ℝ}

/-- Pass both deterministic estimates to a larger threshold and a larger constant. -/
theorem IsBoundaryLipschitzScale.enlarge (hX : IsBoundaryLipschitzScale P U s CX CL X)
    (hY : IsBoundaryLipschitzScale P V s CY CM Y)
    (hXY : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ a x, X ε a x ≤ Y ε a x)
    (hC : CL ≤ CM) : IsBoundaryLipschitzScale P U s CY CM Y := by
  refine ⟨hY.1, fun ε hε hε2 => ?_⟩
  filter_upwards [hX.2 ε hε hε2] with a ha
  have hr (x : Vec d) : ε * X ε a (ε⁻¹ • x) ≤ ε * Y ε a (ε⁻¹ • x) :=
    mul_le_mul_of_nonneg_left (hXY ε hε hε2 a _) hε.le
  refine ⟨ha.1.mono hr hC, fun z hz => ?_⟩
  exact BoundaryLipschitzEstimateAt.mono (ha.2 z hz) (hr z) hC

/-- The maximum of two scales is admissible for the first domain. -/
theorem IsBoundaryLipschitzScale.max_left (hX : IsBoundaryLipschitzScale P U s CX CL X)
    (hY : IsBoundaryLipschitzScale P V s CY CM Y) :
    IsBoundaryLipschitzScale P U s ((2 : ℝ) ^ s⁻¹ * max CX CY) (max CL CM)
      (fun ε a x => max (X ε a x) (Y ε a x)) := by
  constructor
  · intro ε hε hε2
    obtain ⟨hm, hb, ho, hl⟩ := hX.1 ε hε hε2
    obtain ⟨hm', hb', _, hl'⟩ := hY.1 ε hε hε2
    refine ⟨hm.max hm', fun x => osBound_max (hb x) (hb' x),
      fun a x => (ho a x).trans (le_max_left _ _), fun a x y => ?_⟩
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hl a x y) (hl' a x y))
  · intro ε hε hε2
    filter_upwards [hX.2 ε hε hε2] with a ha
    have hr (x : Vec d) : ε * X ε a (ε⁻¹ • x) ≤
        ε * max (X ε a (ε⁻¹ • x)) (Y ε a (ε⁻¹ • x)) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hε.le
    refine ⟨ha.1.mono hr (le_max_left _ _), fun z hz => ?_⟩
    exact BoundaryLipschitzEstimateAt.mono (ha.2 z hz) (hr z) (le_max_left _ _)

/-- A single scale works for U and all members of the finite family S. -/
theorem exists_boundaryLipschitzScale_finite (h : boundaryLipschitzScaleAt d Λ)
    (hs : 0 < s) (hsd : s < d) {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hU : IsCkAlphaDomain 1 γ U) (hb : Bornology.IsBounded U) {S : Set (Set (Vec d))}
    (hS : S.Finite) (hD : ∀ W ∈ S, IsCkAlphaDomain 1 γ W ∧ Bornology.IsBounded W) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
        IsBoundaryLipschitzScale P U s A C X ∧ ∀ W ∈ S, IsBoundaryLipschitzScale P W s A C X := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    obtain ⟨A, C, hA, hC, hu⟩ := h s γ U hs hsd hγ hγ1 hU hb
    refine ⟨A, C, hA, hC, fun P hP => ?_⟩
    obtain ⟨X, hx⟩ := hu P hP
    exact ⟨X, hx, fun W hw => (Set.notMem_empty W hw).elim⟩
  | @insert W S _ _ ih =>
    obtain ⟨hw, hwb⟩ := hD W (Set.mem_insert W S)
    obtain ⟨A, C, hA, hC, hu⟩ := ih (fun Z hz => hD Z (Set.mem_insert_of_mem _ hz))
    obtain ⟨B, D, hB, hD', hw'⟩ := h s γ W hs hsd hγ hγ1 hw hwb
    refine ⟨(2 : ℝ) ^ s⁻¹ * max A B, max C D, by positivity, lt_max_of_lt_left hC, fun P hP => ?_⟩
    obtain ⟨X, hx, hall⟩ := hu P hP
    obtain ⟨Y, hy⟩ := hw' P hP
    have hmax := hx.max_left hy
    refine ⟨_, hmax, fun Z hz => ?_⟩
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hy.enlarge hmax (fun _ _ _ _ _ => le_max_right _ _) (le_max_right _ _)
    exact (hall Z hz).max_left hy

end QSH
