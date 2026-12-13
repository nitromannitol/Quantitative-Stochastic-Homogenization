import QuantitativeStochasticHomogenization.AppB.W2p
import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev

/-!
# Lemma B.17 (interior `H²` estimate)

Armstrong–Kuusi–Mourrat, Appendix B, Lemma B.17 (AKM.txt 28560-28571), statement
`lemma_B_17_statement` (approved, qa-b17).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-- **Lemma B.17 (interior `H²` estimate)**, (B.12). For `d ≥ 2` there is `C(d)` such that if
`f ∈ L²(B_1)` and `u ∈ H¹(B_1)` (weak gradient `Du`) solve `-Δu = f` weakly in `B_1`, then
`u ∈ H²_loc(B_1)` (`u ∈ H²(V)` for every `V` with `closure V ⊆ B_1`) and
`‖u‖_{H²(B_{1/2})} ≤ C (‖u‖_{L²(B_1)} + ‖f‖_{L²(B_1)})`.

AKM.txt 28560-28569: "There exists C(d) < ∞ such that if f ∈ L²(B_1) and u ∈ H¹(B_1) satisfy the
Poisson equation −Δu = f in B_1, then u ∈ H²_loc(B_1) and
‖u‖_{H²(B_{1/2})} ⩽ C (‖u‖_{L²(B_1)} + ‖f‖_{L²(B_1)})."

Reading: `-Δu = f` is weak, `∇·∇u = -f` against `C^∞_c(B_1)` tests; `u ∈ H²_loc(B_1)` is
`u ∈ H²(V)` for every `V` with `closure V ⊆ B_1` (second derivatives per `V`, unique a.e. on `V`);
the `H²` norm is `w2pNorm` (within a factor `2` of (B.1)); `C` is chosen before `f`, `u`, `Du`.

`2 ≤ d`: the printed Lemma B.17 carries no hypothesis on d (it also holds for d = 1); `2 ≤ d` is
the library's standing convention, as in `proposition_B_18_statement` (lc-chk qa-b17 NOTE 1,
option (a)). -/
def lemma_B_17_statement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (f u : Vec d → ℝ) (Du : Vec d → Vec d), MemLp f 2 (volume.restrict (ball 0 1)) →
      H1 (ball 0 1) u Du → HasWeakDivergence (ball 0 1) Du (fun x => -f x) →
      (∀ V : Set (Vec d), closure V ⊆ ball 0 1 →
        ∃ D2u : Fin d → Vec d → Vec d, IsW2p V 2 u Du D2u) ∧
      ∃ D2u : Fin d → Vec d → Vec d, IsW2p (ball 0 (1 / 2)) 2 u Du D2u ∧
        w2pNorm (ball 0 (1 / 2)) 2 u Du D2u ≤
          ENNReal.ofReal C * (eLpNorm u 2 (volume.restrict (ball 0 1)) +
            eLpNorm f 2 (volume.restrict (ball 0 1)))

end QSH
