import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarOrthogonality
import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarLevelSpan

/-!
# The dyadic Haar orthonormal family

Level-zero indicators and nonconstant Haar functions at all earlier levels form
an orthonormal family in real `L²`.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace QSH.WhiteNoise

/-- Indices for level-zero indicators and nonconstant Haar functions below level `n`. -/
def DyadicHaarFamilyIndex (d n : ℕ) :=
  (Fin d → ℤ) ⊕ (Fin n × (Fin d → ℤ) × {m : Fin d → Fin 2 // m ≠ 0})

/-- The family of level-zero indicators and nonconstant Haar functions below level `n`. -/
def dyadicHaarFamily (d n : ℕ) : DyadicHaarFamilyIndex d n →
    Lp ℝ 2 (volume : Measure (Fin d → ℝ))
  | .inl z => dyadicCellIndicator 0 z
  | .inr (k, z, m) => dyadicHaar (k : ℤ) z m

/-- The dyadic Haar family is orthonormal. -/
theorem orthonormal_dyadicHaarFamily (d n : ℕ) :
    Orthonormal ℝ (dyadicHaarFamily d n) := by
  classical
  constructor
  · intro i
    cases i with
    | inl z =>
      rw [dyadicHaarFamily, ← dyadicHaar_zero_eq_dyadicCellIndicator]
      exact (orthonormal_dyadicHaar 0 z).norm_eq_one 0
    | inr i =>
      obtain ⟨k, z, m⟩ := i
      exact (orthonormal_dyadicHaar (k : ℤ) z).norm_eq_one m
  · intro i j hij
    cases i with
    | inl z =>
      cases j with
      | inl w =>
        have hzw : z ≠ w := by
          intro h
          subst w
          exact hij rfl
        change inner ℝ (dyadicCellIndicator 0 z) (dyadicCellIndicator 0 w) = 0
        rw [← dyadicHaar_zero_eq_dyadicCellIndicator, ← dyadicHaar_zero_eq_dyadicCellIndicator]
        exact inner_dyadicHaar_eq_zero_of_ne 0 hzw 0 0
      | inr j =>
        obtain ⟨k, w, m⟩ := j
        change inner ℝ (dyadicCellIndicator 0 z) (dyadicHaar (k : ℤ) w m) = 0
        rw [real_inner_comm, ← dyadicHaar_zero_eq_dyadicCellIndicator]
        by_cases hk : k.val = 0
        · have heq : (k : ℤ) = 0 := by exact_mod_cast hk
          rw [heq]
          by_cases hzw : w = z
          · subst w
            exact (orthonormal_dyadicHaar 0 z).inner_eq_zero m.property
          · exact inner_dyadicHaar_eq_zero_of_ne 0 hzw m 0
        · exact inner_dyadicHaar_eq_zero_of_lt (by exact_mod_cast (Nat.pos_of_ne_zero hk)) z w m.property 0
    | inr i =>
      obtain ⟨k, z, m⟩ := i
      cases j with
      | inl w =>
        change inner ℝ (dyadicHaar (k : ℤ) z m) (dyadicCellIndicator 0 w) = 0
        rw [← dyadicHaar_zero_eq_dyadicCellIndicator]
        by_cases hk : k.val = 0
        · have heq : (k : ℤ) = 0 := by exact_mod_cast hk
          rw [heq]
          by_cases hzw : z = w
          · subst z
            exact (orthonormal_dyadicHaar 0 w).inner_eq_zero m.property
          · exact inner_dyadicHaar_eq_zero_of_ne 0 hzw m 0
        · exact inner_dyadicHaar_eq_zero_of_lt (by exact_mod_cast (Nat.pos_of_ne_zero hk)) w z m.property 0
      | inr j =>
        obtain ⟨l, w, a⟩ := j
        change inner ℝ (dyadicHaar (k : ℤ) z m) (dyadicHaar (l : ℤ) w a) = 0
        rcases lt_trichotomy k.val l.val with hkl | hkl | hkl
        · rw [real_inner_comm]
          exact inner_dyadicHaar_eq_zero_of_lt (by exact_mod_cast hkl) z w a.property m
        · have h : k = l := Fin.ext hkl
          subst l
          by_cases hzw : z = w
          · subst w
            have hma : (m : Fin d → Fin 2) ≠ a := by
              intro h
              have : m = a := Subtype.ext h
              subst a
              exact hij rfl
            exact (orthonormal_dyadicHaar (k : ℤ) z).inner_eq_zero hma
          · exact inner_dyadicHaar_eq_zero_of_ne (k : ℤ) hzw m a
        · exact inner_dyadicHaar_eq_zero_of_lt (by exact_mod_cast hkl) w z m.property a

/-- The family spans the normalized indicators at level `n`. -/
theorem span_dyadicHaarFamily (d n : ℕ) :
    Submodule.span ℝ (Set.range (dyadicHaarFamily d n)) = dyadicIndicatorSpan d (n : ℤ) := by
  classical
  rw [dyadicIndicatorSpan_eq_zero_sup_details]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    cases i with
    | inl z =>
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨z, rfl⟩)
    | inr i =>
      obtain ⟨k, z, m⟩ := i
      apply Submodule.mem_sup_right
      apply (Finset.le_sup (f := fun (j : ℕ) => dyadicDetailSpan d (j : ℤ))
        (Finset.mem_range.mpr k.isLt))
      exact Submodule.subset_span ⟨z, m, m.property, rfl⟩
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨z, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl z, rfl⟩
    · apply Finset.sup_le
      intro k hk
      apply Submodule.span_le.mpr
      rintro _ ⟨z, m, hm, rfl⟩
      exact Submodule.subset_span ⟨Sum.inr (⟨k, Finset.mem_range.mp hk⟩, z, ⟨m, hm⟩), rfl⟩

end QSH.WhiteNoise
