import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Nonnegative scales in Lemma A.11

The notation (A.12) is defined for positive scales. For the nonnegative scales of (A.13),
a term with zero scale vanishes almost surely. Removing these terms leaves both the sum
almost surely and the sum of the squared scales unchanged.
-/

open MeasureTheory ProbabilityTheory

namespace QSH

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype ι] {X : ι → Ω → ℝ} {θ : ι → ℝ} {s : ℝ}

private theorem sum_positive_scales_eq (θ f : ι → ℝ)
    (h : ∀ i, ¬0 < θ i → f i = 0) :
    ∑ i : {i // 0 < θ i}, f i = ∑ i, f i := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < θ i) f
  have hz : ∑ i : {i // ¬0 < θ i}, f i = 0 :=
    Finset.sum_eq_zero fun i _ => h i i.property
  rwa [hz, add_zero] at he

/-- Lemma A.11 with nonnegative scales, including the all-zero case. The two alternatives
express the centered bound of (A.12) and its degenerate case respectively. -/
theorem centeredOsBound_sum_nonnegative_scales (hind : iIndepFun X P)
    (hX : ∀ i, CenteredOsBound P (X i) s (θ i) ∨
      (θ i = 0 ∧ Measurable (X i) ∧ X i =ᵐ[P] 0)) :
    CenteredOsBound P (fun ω => ∑ i, X i ω) s (Real.sqrt 2 * Real.sqrt (∑ i, θ i ^ 2)) ∨
      ((∑ i, θ i ^ 2) = 0 ∧ Measurable (fun ω => ∑ i, X i ω) ∧
        (fun ω => ∑ i, X i ω) =ᵐ[P] 0) := by
  have hm : Measurable (fun ω => ∑ i, X i ω) :=
    Finset.measurable_sum _ fun i _ => (hX i).elim (fun h => h.1) (fun h => h.2.1)
  have hz (i : ι) (hi : ¬0 < θ i) : θ i = 0 ∧ X i =ᵐ[P] 0 := by
    rcases hX i with h | ⟨h, _, he⟩
    · exact (hi h.2.2.2.1).elim
    · exact ⟨h, he⟩
  have hsq := sum_positive_scales_eq θ (fun i => θ i ^ 2) fun i hi => by
    simp [(hz i hi).1]
  have he : (fun ω => ∑ i : {i // 0 < θ i}, X i ω) =ᵐ[P] fun ω => ∑ i, X i ω := by
    have ha : ∀ᵐ ω ∂P, ∀ i, ¬0 < θ i → X i ω = 0 := by
      refine ae_all_iff.2 fun i => ?_
      by_cases hi : 0 < θ i
      · exact ae_of_all _ fun _ h => (h hi).elim
      filter_upwards [(hz i hi).2] with ω hω
      exact fun _ => hω
    exact ha.mono fun ω hω => sum_positive_scales_eq θ (fun i => X i ω) hω
  cases isEmpty_or_nonempty {i // 0 < θ i} with
  | inl h =>
    right
    exact ⟨by simpa using hsq.symm, hm, by simpa using! he.symm⟩
  | inr h =>
    left
    rw [← hsq]
    refine (centeredOsBound_sum (X := fun i : {i // 0 < θ i} => X i)
      (θ := fun i => θ i) (hind.precomp Subtype.val_injective) ?_).congr_ae hm he
    intro i
    exact (hX i).resolve_right fun hz => i.property.ne' hz.1

/-- The equal-scale clause of (A.13), including the zero scale. -/
theorem centeredOsBound_sum_equal_nonnegative_scale [Nonempty ι]
    (hind : iIndepFun X P) {a : ℝ}
    (hX : ∀ i, CenteredOsBound P (X i) s a ∨
      (a = 0 ∧ Measurable (X i) ∧ X i =ᵐ[P] 0)) :
    CenteredOsBound P (fun ω => ∑ i, X i ω) s (Real.sqrt (Fintype.card ι) * a) ∨
      (a = 0 ∧ Measurable (fun ω => ∑ i, X i ω) ∧
        (fun ω => ∑ i, X i ω) =ᵐ[P] 0) := by
  by_cases ha : a = 0
  · have hz (i : ι) := (hX i).resolve_left fun h => h.2.2.2.1.ne' ha
    refine Or.inr ⟨ha, Finset.measurable_sum _ fun i _ => (hz i).2.1, ?_⟩
    have he : ∀ᵐ ω ∂P, ∀ i, X i ω = 0 := ae_all_iff.2 fun i => (hz i).2.2
    exact he.mono fun ω hω => Finset.sum_eq_zero fun i _ => hω i
  · exact Or.inl (centeredOsBound_sum_of_eq_scale hind
      fun i => (hX i).resolve_right fun h => ha h.1)

end QSH
