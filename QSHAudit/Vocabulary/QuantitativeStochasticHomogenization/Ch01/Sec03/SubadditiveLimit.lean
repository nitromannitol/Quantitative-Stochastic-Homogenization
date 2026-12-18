import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.ParallelogramQuadratic
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit`

The declarations of the module `QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit`
that the challenge statements use, copied from the library source with their context. This file
imports only Mathlib and other vocabulary files.
-/

open MeasureTheory Filter Set

open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem mem_triadicCube_iff {n : ℕ} {x : Vec d} :
    x ∈ triadicCube d n ↔ ∀ i, |x i| < (3 : ℝ) ^ n / 2 := by
  simp only [triadicCube, mem_univ_pi, mem_Ioo, abs_lt]
  constructor
  · intro h i
    exact ⟨by linarith [(h i).1], (h i).2⟩
  · intro h i
    exact ⟨by linarith [(h i).1], (h i).2⟩

theorem isOpen_triadicCube (n : ℕ) : IsOpen (triadicCube d n) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

/-- The expectation `E μ(□_n, e)`. -/
def expectedDirichletEnergy (P : Measure (CoefficientField d Λ)) (n : ℕ) (e : Vec d) : ℝ :=
  ∫ a, dirichletEnergy a (triadicCube d n) e ∂P

/-- The limit `μ̄(e) = lim E μ(□_n, e)` of (1.22). -/
def limitDirichletEnergy (P : Measure (CoefficientField d Λ)) (e : Vec d) : ℝ :=
  ⨅ n, expectedDirichletEnergy P n e

end QSH
