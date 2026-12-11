import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329to332Statements

/-!
# Lemma 3.29, Step 4 in the flat coordinates: the statement

Armstrong–Kuusi–Mourrat, proof of Lemma 3.29, Step 4 (AKM 7637-7642): "Since `w̃ = 0` on `∂E⁰_r`,
we may use Lemma 3.30 to obtain
  `inf_{p∈L_g} ‖w̃ − p‖_{L̲²(E_{θr})} ⩽ Cθ² inf_{p∈L_g} ‖w̃ − p‖_{L̲²(E_r)}`."

In the flat coordinates `g̃(0) = 0` and `∇g̃(0) = 0`, so `L_g = {q·y : q ∈ ℝ^d}`. The half ball is
`E_r = B_r ∩ {y_i > 0}` (the chart's normal coordinate is `y_i`), the coefficient is a constant
symmetric `ā` with `HomogenizedMatrixBounds ā Λ` (in the proof `ā = Q A Qᵀ`), and `w̃ = 0` on the
flat part `E⁰_r` is `VanishesOnFrontierWithin (ball 0 r) {y | 0 < y i} w̃ ∇w̃` (the zero extension
of `w̃` to `B_r` has the zero extension of `∇w̃` as weak gradient; this is the boundary hypothesis
of `lemma_3_30`). The decay holds for every `t ∈ (0, 1]`, with `C = C(d, Λ)`.

`FlatDecayStatement d Λ` is the shared text: it is used as a hypothesis by the assembly of
Lemma 3.29 and proved separately.
-/

open MeasureTheory

noncomputable section

namespace QSH

namespace Lemma329

/-- **Step 4 of Lemma 3.29 in the flat coordinates** (AKM 7637-7642): for a constant symmetric
`ā` with `HomogenizedMatrixBounds ā Λ`, every `ā`-harmonic `w ∈ H¹(E_r)` with `w = 0` on the flat
part of `∂E_r`, and every `t ∈ (0, 1]`,
`inf_q ‖w − q·y‖_{L̲²(E_{tr})} ⩽ C t² inf_q ‖w − q·y‖_{L̲²(E_r)}`, `E_s = B_s ∩ {y_i > 0}`. -/
def FlatDecayStatement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ (i : Fin d) (r : ℝ), 0 < r → ∀ (w : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 r ∩ {y | 0 < y i}) w G →
      HasWeakDivergence (ball 0 r ∩ {y | 0 < y i}) (fun y => A.mulVec (G y)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 r) {y | 0 < y i} w G →
      ∀ t : ℝ, 0 < t → t ≤ 1 →
        ⨅ q : Vec d, scalarRms volume (ball 0 (t * r) ∩ {y | 0 < y i}) (fun y => w y - dot q y) ≤
          C * t ^ 2 *
            ⨅ q : Vec d, scalarRms volume (ball 0 r ∩ {y | 0 < y i}) (fun y => w y - dot q y)

end Lemma329

end QSH
