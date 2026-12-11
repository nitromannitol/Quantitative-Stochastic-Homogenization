import QuantitativeStochasticHomogenization.AppB.W2p

/-!
# Lemma B.19: the statement

Armstrong–Kuusi–Mourrat, Appendix B, Lemma B.19 (Neumann problem in a cube, the `H²` estimate
(B.16)), as the approved statement `LemmaB19Statement` (qa-363). The proof is `lemma_B_19`.
-/

open MeasureTheory
open scoped ENNReal

namespace QSH

/-- **Lemma B.19** (AKM 28591-28601), (B.15)-(B.16):

"There exists C(d) < ∞ such that if □ ⊆ R^d is a cube, f ∈ L²(□) is such that ∫_□ f = 0 and
w ∈ H¹(□) solves the Neumann problem
    −Δw = f in □,   ∂_ν w = 0 on ∂□,                                   (B.15)
then w ∈ H²(□) and
    ‖∇²w‖_{L²(□)} ⩽ C ‖f‖_{L²(□)}."                                      (B.16)

Reading: the cube is the axis-parallel cube `cube z R = {x | ∀ i, |x i - z i| < R / 2}` (open,
centre `z`, side `R > 0`; every centre and side). `w ∈ H¹(□)` with weak gradient `Dw` is
`IsW1p (cube z R) 2 w Dw`. (B.15) is in the weak sense: `∫_□ ∇w·∇φ = ∫_□ f φ` for every
`φ ∈ H¹(□)` (weak gradient `Dφ`); this is the meaning of the Neumann condition for `w ∈ H¹(□)`.
`w ∈ H²(□)` is `IsW2p (cube z R) 2 w Dw D2w` with `D2w k = ∇(∂_k w)`, and `‖∇²w‖_{L²(□)}` is the
`L²(□)` norm of the Frobenius norm `(∑_k ∑_j (∂_j ∂_k w)²)^{1/2}`. The constant depends on `d`
only (it comes before `z`, `R`, `f`, `w`). -/
def LemmaB19Statement (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (z : Vec d) (R : ℝ), 0 < R →
    ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict (cube z R)) →
      ∫ x in cube z R, f x = 0 →
    ∀ (w : Vec d → ℝ) (Dw : Vec d → Vec d), IsW1p (cube z R) 2 w Dw →
      (∀ (φ : Vec d → ℝ) (Dφ : Vec d → Vec d), IsW1p (cube z R) 2 φ Dφ →
        ∫ x in cube z R, dot (Dw x) (Dφ x) = ∫ x in cube z R, f x * φ x) →
    ∃ D2w : Fin d → Vec d → Vec d, IsW2p (cube z R) 2 w Dw D2w ∧
      eLpNorm (fun x => Real.sqrt (∑ k : Fin d, ∑ j : Fin d, D2w k x j ^ 2)) 2
          (volume.restrict (cube z R)) ≤
        ENNReal.ofReal C * eLpNorm f 2 (volume.restrict (cube z R))

end QSH
