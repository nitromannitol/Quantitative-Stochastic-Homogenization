import QuantitativeStochasticHomogenization.Ch05.Sec03.UniformEnergyEstimate
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientGram

/-!
# The homogenized matrix is determined by the law

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
(1.22). Two homogenization data have the same matrix (`HomogenizationData.homogenized_eq`). This
is used by Lemma 4.13 (`Lemma413Sup`), by (4.70) (`Remark418Printed`) and by Proposition 4.10.
It is stated here, below the proof of Proposition 4.10, so that the printed route imports it
without importing `Proposition410Uniform`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-- **The homogenized matrix is determined by the law**: two homogenization data have the same
matrix, since both quadratic forms are the limit (1.22) and the matrices are symmetric. -/
theorem HomogenizationData.homogenized_eq {P : Measure (CoefficientField d Λ)}
    (S S' : HomogenizationData P) : S.homogenized = S'.homogenized := by
  have hq : ∀ e : Vec d, dot e (S.homogenized.mulVec e) = dot e (S'.homogenized.mulVec e) := by
    intro e
    have h := tendsto_nhds_unique (S.variational_limit e) (S'.variational_limit e)
    linarith
  have hpol : ∀ (M : Mat d) (i j : Fin d),
      dot (unitVector i + unitVector j) (M.mulVec (unitVector i + unitVector j)) =
        M i i + M i j + M j i + M j j := by
    intro M i j
    have e : dot (unitVector i + unitVector j) (M.mulVec (unitVector i + unitVector j)) =
        dot (unitVector i) (M.mulVec (unitVector i)) +
          dot (unitVector i) (M.mulVec (unitVector j)) +
          dot (unitVector j) (M.mulVec (unitVector i)) +
          dot (unitVector j) (M.mulVec (unitVector j)) := by
      simp only [dot_eq_dotProduct, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
      ring
    rw [e, dot_unitVector_mulVec, dot_unitVector_mulVec, dot_unitVector_mulVec,
      dot_unitVector_mulVec]
  ext i j
  have h1 := hq (unitVector i + unitVector j)
  rw [hpol, hpol] at h1
  have h2 := hq (unitVector i)
  have h3 := hq (unitVector j)
  rw [dot_unitVector_mulVec, dot_unitVector_mulVec] at h2 h3
  have hs : S.homogenized j i = S.homogenized i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun S.symmetric i) j
  have hs' : S'.homogenized j i = S'.homogenized i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun S'.symmetric i) j
  linarith

end QSH
