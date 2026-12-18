import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Theorem 3.3

Armstrong–Kuusi–Mourrat, Theorem 3.3, as stated in the library by `QSH.theorem_3_3`. The statement
is copied from the library. The definitions it uses are copied into the vocabulary files imported
above, which import only Mathlib. The proof is left as `sorry`. `Solution.lean` proves the same
statement from the library, and the comparator checks that the two statements agree, definitions
included.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ}

section Theorem33

/-- **Theorem 3.3** (quenched `C^{0,1}`-type estimate), for `d ≥ 2` and `Λ > 1`. Fix `s ∈ (0, d)`.
There is `C(s, d, Λ)` such that, for every law `P` satisfying the assumptions, there is a random
variable `X_s ≥ 1` with `X_s ≤ O_s(C)`, (3.15), such that for almost every coefficient field `a`,
every `R ≥ X_s` and every weak solution `u ∈ H¹(B_R)` of `-∇·(a∇u) = 0` in `B_R`, (3.16), we have
for every `r ∈ [X_s, R]` the estimates (3.17)
`r⁻¹ ‖u - (u)_{B_r}‖_{L̲²(B_r)} ≤ C R⁻¹ ‖u - (u)_{B_R}‖_{L̲²(B_R)}` and (3.18)
`‖u‖_{L̲²(B_r)} ≤ C ‖u‖_{L̲²(B_R)}`.

Departures from the book, as in Proposition 3.2: the estimates hold for almost every coefficient
field (the book's `X_s` takes the value `∞` on the exceptional set); `X_s` is real valued; `Λ > 1`,
the hypothesis of Proposition 3.2; the solution `u ∈ H¹(B_R)` is given with its weak gradient `g`
(`u, g ∈ L²(B_R)`). -/
theorem _root_.QSHAudit.Theorem3_3.theorem_3_3 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ R : ℝ, X a ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        MemLp u 2 (volume.restrict (ball 0 R)) →
        (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) →
        HasWeakGradient (ball 0 R) u g →
        HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
        ∀ r : ℝ, X a ≤ r → r ≤ R →
          1 / r * scalarRms volume (ball 0 r) (fun x => u x - ⨍ y in ball 0 r, u y) ≤
            C / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) ∧
          scalarRms volume (ball 0 r) u ≤ C * scalarRms volume (ball 0 R) u :=
  sorry

end Theorem33
end QSH
end
