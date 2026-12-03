import QuantitativeStochasticHomogenization.Front.Assumptions

/-!
# Unit ellipticity

A symmetric coefficient field with ellipticity constant one is the identity at every point.
-/

namespace QSH

variable {d : ℕ}

/-- At unit ellipticity the quadratic form is exactly the squared Euclidean norm. -/
theorem CoefficientField.dot_mulVec_eq_euclideanSq_of_one
    (a : CoefficientField d 1) (x ξ : Vec d) :
    dot ξ ((a x).mulVec ξ) = euclideanSq ξ := by
  apply le_antisymm
  · simpa only [one_mul] using (a.elliptic x ξ).2
  · exact (a.elliptic x ξ).1

/-- A coefficient field with unit ellipticity is pointwise the identity matrix. -/
theorem CoefficientField.eq_one_of_unit_ellipticity
    (a : CoefficientField d 1) (x : Vec d) : a x = 1 := by
  classical
  have hdiag (i : Fin d) : a x i i = 1 := by
    have h := a.dot_mulVec_eq_euclideanSq_of_one x (unitVector i)
    change dotProduct (unitVector i) ((a x).mulVec (unitVector i)) =
      dotProduct (unitVector i) (unitVector i) at h
    simpa [unitVector, single_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply] using h
  have hoff (i j : Fin d) (hij : i ≠ j) : a x i j = 0 := by
    have hji : j ≠ i := Ne.symm hij
    have hs : a x j i = a x i j := by
      have h := congrFun (congrFun (a.symmetric x) i) j
      simpa only [Matrix.transpose_apply] using h
    have h := a.dot_mulVec_eq_euclideanSq_of_one x (unitVector i + unitVector j)
    change dotProduct (unitVector i + unitVector j)
        ((a x).mulVec (unitVector i + unitVector j)) =
      dotProduct (unitVector i + unitVector j) (unitVector i + unitVector j) at h
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, unitVector,
      single_dotProduct, Matrix.mulVec_single_one, Matrix.col_apply, one_mul] at h
    simp [hij, hji, hdiag, hs] at h
    linarith
  ext i j
  by_cases hij : i = j
  · subst j
    simpa using hdiag i
  · simpa [Matrix.one_apply, hij] using hoff i j hij

end QSH
