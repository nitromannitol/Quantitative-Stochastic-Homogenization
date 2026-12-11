import QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QuantitativeStochasticHomogenization.Front.Assumptions

/-!
# First-order correctors with jointly measurable, a.s. continuous potentials

Library statement, batch b19.

Armstrong–Kuusi–Mourrat, Lemma 3.16 (AKM.txt 6929-6937) and Definition 3.14 (AKM.txt 6900-6905):
"Lemma 3.16 There exists a family {∇φ_e : e ∈ R^d} ⊆ L²_pot such that ∇A₁ := {∇u : u ∈ A₁} =
{e + ∇φ_e : e ∈ R^d} and lim sup_{r→∞} (1/r) ‖φ_e − (φ_e)_{B_r}‖_{L²(B_r)} = 0 P-a.s."
"An S-valued Z^d-stationary random field is a B × F-measurable mapping F : R^d × Ω → S ..."

The book treats `φ_e(x)` as a random variable at fixed `x` throughout Chapter 9 (for instance
Lemma 9.15, AKM.txt 23293-23312, bounds `φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t, ·))(y)` by `O_σ`), which
presupposes a version of the potential `φ_e` measurable in `(a, x)`; the library's `Corrector`
asks the measurability of the gradient only (`measurable_grad`). Theorem 9.12 has no corrector in
its statement while its proof (through `S(T, C, σ, α)`, (9.59)) uses one. This named statement
supplies correctors in the coordinate directions with jointly measurable potentials; it is a
hypothesis of `theorem_9_12_of`, proved as `measurableCorrectors` (`MeasurableCorrectorsProof.lean`)
and supplied in `theorem_9_12_of_inputs` (library FILL, not a numbered result).
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **First-order correctors with jointly measurable potentials** (batch b19; library FILL behind
Lemma 3.16 and Definition 3.14, AKM.txt 6900-6937, as Chapter 9 uses them): for every law
satisfying (0.10)-(0.11) there are correctors `φ_{e_k}`, `k = 1, …, d`, in the sense of `Corrector`
(Definitions 3.14-3.15, Lemma 3.16), whose potentials `(a, x) ↦ φ_{e_k}(a, x)` are measurable for
the product of the σ-algebra (0.8) and the Borel σ-algebra, and almost surely continuous in `x`:
the book's `φ_{e_k}` is the continuous version (scalar case, De Giorgi–Nash; Remark 3.19), which
Lemmas 9.15, 9.17, 9.18 and (9.73) evaluate at points. Statement repair b19-cont, a completion
(check coord-check-b19-d1, ruling lc-coord2 10 Dec 02:19Z/02:24Z). -/
def measurableCorrectors_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ φ : (k : Fin d) → Corrector P (unitVector k), ∀ k : Fin d,
      Measurable (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2) ∧
        ∀ᵐ a ∂P, Continuous ((φ k).potential a)

end QSH
