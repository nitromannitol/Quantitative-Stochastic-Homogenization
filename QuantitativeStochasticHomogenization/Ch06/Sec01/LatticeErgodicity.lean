import QuantitativeStochasticHomogenization.Ch06.Sec01.LocalSigmaExhaustion
import QuantitativeStochasticHomogenization.Ch06.Sec01.LocalSigmaTranslation
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-!
# Ergodicity of laws with unit range of dependence

A law that is invariant under lattice translations and has unit range of dependence is ergodic:
events invariant up to null sets are trivial, and invariant real random variables are almost
surely constant.
-/

open MeasureTheory
open scoped symmDiff ENNReal

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The events local to some centered ball of integer radius. -/
def localEvents (d : ℕ) (Λ : ℝ) : Set (Set (CoefficientField d Λ)) :=
  ⋃ n : ℕ, {s : Set (CoefficientField d Λ) |
    MeasurableSet[localSigma (Metric.ball (0 : Vec d) (n + 1 : ℝ))] s}

theorem isSetRing_localEvents : MeasureTheory.IsSetRing (localEvents d Λ) := by
  have hmono : ∀ {n m : ℕ} {s : Set (CoefficientField d Λ)}, n ≤ m →
      MeasurableSet[localSigma (Metric.ball (0 : Vec d) (n + 1 : ℝ))] s →
      MeasurableSet[localSigma (Metric.ball (0 : Vec d) (m + 1 : ℝ))] s := by
    intro n m s hnm hs
    refine localSigma_mono ?_ s hs
    apply Metric.ball_subset_ball
    exact_mod_cast Nat.add_le_add_right hnm 1
  refine ⟨?_, ?_, ?_⟩
  · exact Set.mem_iUnion.2 ⟨0, @MeasurableSet.empty _ (localSigma _)⟩
  · intro s t hs ht
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ht
    refine Set.mem_iUnion.2 ⟨max n m, ?_⟩
    exact @MeasurableSet.union _ (localSigma _) _ _ (hmono (le_max_left n m) hn)
      (hmono (le_max_right n m) hm)
  · intro s t hs ht
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 ht
    refine Set.mem_iUnion.2 ⟨max n m, ?_⟩
    exact @MeasurableSet.diff _ (localSigma _) _ _ (hmono (le_max_left n m) hn)
      (hmono (le_max_right n m) hm)

theorem abs_toReal_sub_le_symmDiff {α : Type*} {m : MeasurableSpace α} (P : Measure α)
    [IsFiniteMeasure P] (X Y : Set α) :
    |(P X).toReal - (P Y).toReal| ≤ (P (X ∆ Y)).toReal := by
  have h1 : ∀ X Y : Set α, (P X).toReal ≤ (P Y).toReal + (P (X ∆ Y)).toReal := by
    intro X Y
    have hsub : X ⊆ Y ∪ (X ∆ Y) := by
      intro x hx
      by_cases hy : x ∈ Y
      · exact Or.inl hy
      · exact Or.inr (Or.inl ⟨hx, hy⟩)
    have := (measure_mono (μ := P) hsub).trans (measure_union_le (μ := P) Y (X ∆ Y))
    have h2 := ENNReal.toReal_mono (by finiteness) this
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness)] at h2
  have h2 := h1 Y X
  rw [symmDiff_comm] at h2
  rw [abs_le]
  constructor <;> linarith [h1 X Y]

/-- Events invariant under every lattice translation, up to null sets, are trivial. -/
theorem LawHypotheses.measure_eq_zero_or_one_of_ae_lattice_invariant {d : ℕ} [NeZero d] {Λ : ℝ}
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    {A : Set (CoefficientField d Λ)} (hA : MeasurableSet A)
    (hinv : ∀ z : LatticeIndex d, translate (latticeShift z) ⁻¹' A =ᵐ[P] A) :
    P A = 0 ∨ P A = 1 := by
  have : IsProbabilityMeasure P := hP.1
  have hring := isSetRing_localEvents (d := d) (Λ := Λ)
  have hcover : ∃ D : Set (Set (CoefficientField d Λ)), D.Countable ∧ D ⊆ localEvents d Λ ∧
      P (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact Set.mem_iUnion.2 ⟨0, @MeasurableSet.univ _ (localSigma _)⟩
  have hgen : (inferInstance : MeasurableSpace (CoefficientField d Λ)) =
      MeasurableSpace.generateFrom (localEvents d Λ) :=
    generateFrom_iUnion_localSigma_ball.symm
  have key : ∀ ε : ℝ, 0 < ε → (P A).toReal - (P A).toReal ^ 2 ≤ 4 * ε := by
    intro ε hε
    obtain ⟨B, hBC, hB⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := P) hring hcover hgen hA (ε := ENNReal.ofReal ε) (by simpa using hε)
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hBC
    have hBm : MeasurableSet B := localSigma_le _ B hn
    set m : ℕ := 2 * n + 4 with hm
    set z : LatticeIndex d := Pi.single (0 : Fin d) (m : ℤ) with hz
    have hgap : ((n : ℝ) + 1) + ((n : ℝ) + 1) + 1 < latticeShift z 0 := by
      have : latticeShift z 0 = (m : ℝ) := by simp [latticeShift, hz]
      rw [this, hm]
      push_cast
      linarith
    have hmix := measure_inter_preimage_translate_of_coordinate_gap hP z 0
      ((n : ℝ) + 1) ((n : ℝ) + 1) hgap (A := B) (B := B) hn hn
    set τ := translate (latticeShift z) with hτ
    have hτm : Measurable τ := measurable_translateCoefficient (latticeShift z)
    have hpres : ∀ X : Set (CoefficientField d Λ), MeasurableSet X → P (τ ⁻¹' X) = P X :=
      fun X hX => Measure.measure_preimage_of_map_eq_self (hP.2.1 z)
        hτm.aemeasurable hX.nullMeasurableSet
    have hAA : P (A ∩ τ ⁻¹' A) = P A := by
      have h1 : A ∩ τ ⁻¹' A =ᵐ[P] A ∩ A := ae_eq_set_inter (Filter.EventuallyEq.refl _ A) (hinv z)
      rw [Set.inter_self] at h1
      exact measure_congr h1
    have hsd : (A ∩ τ ⁻¹' A) ∆ (B ∩ τ ⁻¹' B) ⊆ (A ∆ B) ∪ τ ⁻¹' (A ∆ B) := by
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union] at hx ⊢
      tauto
    set δ : ℝ := (P (A ∆ B)).toReal with hδ
    have hδε : δ < ε := by
      rw [symmDiff_comm] at hB
      have := (ENNReal.toReal_lt_toReal (by finiteness) (by simp)).2 hB
      rwa [ENNReal.toReal_ofReal hε.le] at this
    have hδ0 : 0 ≤ δ := ENNReal.toReal_nonneg
    have hτsd : (P (τ ⁻¹' (A ∆ B))).toReal = δ := by
      rw [hpres _ (hA.symmDiff hBm)]
    have hI : |(P (A ∩ τ ⁻¹' A)).toReal - (P (B ∩ τ ⁻¹' B)).toReal| ≤ 2 * δ := by
      refine (abs_toReal_sub_le_symmDiff P _ _).trans ?_
      have := ENNReal.toReal_mono (by finiteness) ((measure_mono (μ := P) hsd).trans
        (measure_union_le (μ := P) (A ∆ B) (τ ⁻¹' (A ∆ B))))
      rw [ENNReal.toReal_add (by finiteness) (by finiteness), hτsd] at this
      linarith
    have hAB : |(P A).toReal - (P B).toReal| ≤ δ := abs_toReal_sub_le_symmDiff P A B
    rw [hAA, hmix, ENNReal.toReal_mul] at hI
    have ha0 : 0 ≤ (P A).toReal := ENNReal.toReal_nonneg
    have hb0 : 0 ≤ (P B).toReal := ENNReal.toReal_nonneg
    have ha1 : (P A).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (by simp) (prob_le_one (μ := P) (s := A))
    have hb1 : (P B).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (by simp) (prob_le_one (μ := P) (s := B))
    rw [abs_le] at hI hAB
    obtain ⟨hI1, hI2⟩ := hI
    obtain ⟨hAB1, hAB2⟩ := hAB
    nlinarith [mul_nonneg ha0 hb0]
  have hle : (P A).toReal - (P A).toReal ^ 2 ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / 4) (by linarith)
    linarith
  have ha0 : 0 ≤ (P A).toReal := ENNReal.toReal_nonneg
  have ha1 : (P A).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp) (prob_le_one (μ := P) (s := A))
  have hcases : (P A).toReal = 0 ∨ (P A).toReal = 1 := by
    by_cases h0 : (P A).toReal = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < (P A).toReal := lt_of_le_of_ne ha0 (Ne.symm h0)
      nlinarith
  rcases hcases with h | h
  · left
    exact (ENNReal.toReal_eq_zero_iff _).1 h |>.resolve_right (by finiteness)
  · right
    have := (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by simp)).1
      (h.trans ENNReal.toReal_one.symm)
    exact this

/-- Real random variables invariant under every lattice translation are almost surely constant. -/
theorem LawHypotheses.ae_eq_const_of_lattice_invariant {d : ℕ} [NeZero d] {Λ : ℝ}
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    {c : CoefficientField d Λ → ℝ} (hc : Measurable c)
    (hinv : ∀ z : LatticeIndex d, (fun a => c (translate (latticeShift z) a)) =ᵐ[P] c) :
    ∃ c₀ : ℝ, c =ᵐ[P] fun _ => c₀ := by
  have : IsProbabilityMeasure P := hP.1
  have h01 : ∀ q : ℝ, P {a | c a ≤ q} = 0 ∨ P {a | c a ≤ q} = 1 := by
    intro q
    refine hP.measure_eq_zero_or_one_of_ae_lattice_invariant (hc measurableSet_Iic) fun z => ?_
    filter_upwards [hinv z] with a ha
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ha]
  have hone : ∀ q : ℝ, P {a | c a ≤ q} = 1 → ∀ᵐ a ∂P, c a ≤ q := by
    intro q hq
    rw [ae_iff]
    have := (prob_compl_eq_zero_iff (μ := P) (hc measurableSet_Iic)).2 hq
    exact this
  have hzero : ∀ q : ℝ, P {a | c a ≤ q} = 0 → ∀ᵐ a ∂P, q < c a := by
    intro q hq
    rw [ae_iff]
    simpa [not_lt] using hq
  have hmono : ∀ {q r : ℝ}, q ≤ r → P {a | c a ≤ q} ≤ P {a | c a ≤ r} := fun hqr =>
    measure_mono fun a ha => le_trans ha hqr
  set S : Set ℝ := {q | P {a | c a ≤ q} = 1} with hS
  -- nonempty
  have hne : S.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    have hall : ∀ n : ℕ, P {a | c a ≤ (n : ℝ)} = 0 := fun n =>
      (h01 n).resolve_right fun h => by
        have : (n : ℝ) ∈ S := h
        simp [hcon] at this
    have : ∀ᵐ a ∂P, ∀ n : ℕ, (n : ℝ) < c a := ae_all_iff.2 fun n => hzero n (hall n)
    obtain ⟨a, ha⟩ := this.exists
    obtain ⟨n, hn⟩ := exists_nat_gt (c a)
    exact absurd (ha n) (not_lt.2 hn.le)
  -- bounded below
  have hbdd : BddBelow S := by
    by_contra hcon
    have hall : ∀ n : ℕ, P {a | c a ≤ -(n : ℝ)} = 1 := by
      intro n
      by_contra hn
      apply hcon
      refine ⟨-(n : ℝ), fun q hq => ?_⟩
      by_contra hlt
      push Not at hlt
      have h1 : P {a | c a ≤ q} ≤ P {a | c a ≤ -(n : ℝ)} := hmono hlt.le
      have h0 : P {a | c a ≤ -(n : ℝ)} = 0 := (h01 _).resolve_right hn
      have : P {a | c a ≤ q} = 1 := hq
      rw [h0] at h1
      simp [this] at h1
    have : ∀ᵐ a ∂P, ∀ n : ℕ, c a ≤ -(n : ℝ) := ae_all_iff.2 fun n => hone _ (hall n)
    obtain ⟨a, ha⟩ := this.exists
    obtain ⟨n, hn⟩ := exists_nat_gt (-c a)
    have := ha n
    linarith
  refine ⟨sInf S, ?_⟩
  have hup : ∀ q ∈ S, ∀ r, q ≤ r → r ∈ S := by
    intro q hq r hqr
    have h1 := hmono hqr
    have : P {a | c a ≤ q} = 1 := hq
    rw [this] at h1
    exact le_antisymm prob_le_one h1
  have hupper : ∀ᵐ a ∂P, c a ≤ sInf S := by
    have : ∀ᵐ a ∂P, ∀ n : ℕ, c a ≤ sInf S + 1 / ((n : ℝ) + 1) := by
      refine ae_all_iff.2 fun n => hone _ ?_
      obtain ⟨s, hs, hslt⟩ := exists_lt_of_csInf_lt hne
        (show sInf S < sInf S + 1 / ((n : ℝ) + 1) by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith)
      exact hup s hs _ hslt.le
    filter_upwards [this] with a ha
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (ha n).trans (by linarith)
  have hlower : ∀ᵐ a ∂P, sInf S ≤ c a := by
    have : ∀ᵐ a ∂P, ∀ n : ℕ, sInf S - 1 / ((n : ℝ) + 1) < c a := by
      refine ae_all_iff.2 fun n => hzero _ ?_
      refine (h01 _).resolve_right fun h => ?_
      have hmem : sInf S - 1 / ((n : ℝ) + 1) ∈ S := h
      have := csInf_le hbdd hmem
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    filter_upwards [this] with a ha
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have := ha n
    linarith
  filter_upwards [hupper, hlower] with a h1 h2
  exact le_antisymm h1 h2

end QSH
