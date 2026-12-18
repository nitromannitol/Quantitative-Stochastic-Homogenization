import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch11.Sec01.Lagrangian
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch11.Sec02.Quantities
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch11.Sec03.EffectiveLagrangian`

The declarations of the module `QuantitativeStochasticHomogenization.Ch11.Sec03.EffectiveLagrangian`
that the challenge statements use, copied from the library source with their context. This file
imports only Mathlib and other vocabulary files.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- **The effective Lagrangian `L̄`**, (11.39): `L̄(p) = lim_{n → ∞} E[μ(□_n, p)]`.  The sequence
`n ↦ E[μ(□_n, p)]` is nonincreasing (subadditivity (11.21) and stationarity) and bounded below by
(11.11), hence convergent; `limUnder atTop` is then the book's limit, with no junk
value. -/
def effLagrangian (P : Measure (Lagrangian d Λ K)) (p : Vec d) : ℝ :=
  limUnder atTop fun n : ℕ => ∫ L, L.mu (triadicCube d n) p ∂P

/-- **The convex dual `L̄*` of `L̄`**, (11.40): `L̄*(q) = sup_{p ∈ ℝᵈ} (p·q - L̄(p))`.  The
supremum is a real `⨆`, finite since `L̄` is uniformly convex (the lower midpoint bound
`¼|p₁ - p₂|²` of (11.19) passes to the limit, so `L̄(p) ≥ L̄(0) + D L̄(0)·p + ¼|p|²`). -/
def effLagrangianDual (P : Measure (Lagrangian d Λ K)) (q : Vec d) : ℝ :=
  ⨆ p : Vec d, dot p q - effLagrangian P p

end QSH
