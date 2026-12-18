import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch11.Sec01.Lagrangian
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Theorem 11.13

Armstrong–Kuusi–Mourrat, Theorem 11.13, as stated in the library by `QSH.theorem_11_13`. The
statement is copied from the library. The definitions it uses are copied into the vocabulary files
imported above, which import only Mathlib. The proof is left as `sorry`. `Solution.lean` proves the
same statement from the library, and the comparator checks that the two statements agree,
definitions included.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Theorem 11.13** (quenched `C^{0,1}`-type estimate), (11.98)-(11.100).  Fix `s ∈ (0, d)`.
There is `C(s, d, Λ) < ∞` such that, for every `K ∈ [1, ∞)`, every law `P` satisfying the standing
assumptions and every `M ∈ [1, ∞)`, there is a random variable `X_s : Ω → [1, ∞)` with
`X_s = O_s(C (K^{1/s} + M^{1/s}))` such that, for almost every `L`, every `R ≥ X_s` and weak
solution
`u ∈ H¹(B_R)` of `-∇·D_p L(∇u, ·) = 0` in `B_R` with `(1/R) ‖u - (u)_{B_R}‖_{L̲²(B_R)} ≤ M`, we
have, for every `r ∈ [X_s, R]`,
`‖∇u‖_{L̲²(B_r)} ≤ C ((1/R) ‖u - (u)_{B_R}‖_{L̲²(B_R)} + K)`.

Departures and interpretations (as `theorem_3_3` and `proposition_3_2`):
* `X_s` is real valued (the book: `[1, ∞]`) and the estimate holds for almost every `L`; `2 ≤ d`
  is the standing assumption; no `1 < Λ`.
* `X_s = O_s(θ)` is `OsBound P X_s s θ`; it is equivalent to `X_s ≤ O_s(θ)` since `X_s ≥ 1`.
* The scale in (11.98) is OCR-garbled (`Os C K s + M s`, each `s` an exponent `1/s`): read
  `θ = C (K^{1/s} + M^{1/s})`, which is equivalent up to a constant depending on `s` to the
  `(C (K + M))^{1/s}` produced by the proof of Proposition 11.14.
* "Weak solution `u ∈ H¹(B_R)`" is `H1 (ball 0 R) u g ∧ L.IsSolution (ball 0 R) u g`.

Range of `r`.  The book prints (11.100) for every `r ∈ [X_s, R]`.  For `r` close to `R` this
cannot hold: with `P = δ_{L₀}`, `L₀ = ½|p|²` (`K = Λ = 1`), `R = r` and `u` a homogeneous harmonic
polynomial of degree `k` with `(1/R)‖u‖_{L̲²(B_R)} = 1`, `‖∇u‖_{L̲²(B_R)}² = k(2k + d)` is unbounded
in `k`.  The proof of the book controls `(1/t)‖u - (u)_{B_t}‖_{L̲²(B_t)}` for `t ∈ [X_s, R]` (the
analogue of (3.17)), and (11.100) follows by the Caccioppoli inequality on `B_r` with `2r ≤ R`;
the statement is given for `r ∈ [X_s, R/2]`. -/
theorem _root_.QSHAudit.Theorem11_13.theorem_11_13 (hd : 2 ≤ d) {Λ : ℝ} {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M →
      ∃ X : Lagrangian d Λ K → ℝ,
        OsBound P X s (C * (K ^ (1 / s) + M ^ (1 / s))) ∧ (∀ L, 1 ≤ X L) ∧ ∀ᵐ L ∂P,
        ∀ R : ℝ, X L ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H1 (ball 0 R) u g → L.IsSolution (ball 0 R) u g →
        1 / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) ≤ M →
        ∀ r : ℝ, X L ≤ r → 2 * r ≤ R →
          vectorRms volume (ball 0 r) g ≤
            C * (1 / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) +
              K) :=
  sorry

end QSH
end
