import QuantitativeStochasticHomogenization.AppB.SobolevSpaces

/-!
# The space `W^{2,p}(U)`

Armstrong–Kuusi–Mourrat, Appendix B, Definition B.2 and the norm (B.1) for `k = 2`.

* `IsW2p U p u Du D2u`: `u ∈ W^{2,p}(U)` with weak gradient `Du` and weak second derivatives
  `D2u k = ∇(∂_k u)`.
* `w2pNorm U p u Du D2u`: the norm (B.1) for `k = 2`, with every second derivative `∂_j ∂_k u`
  counted for each ordered pair `(j, k)`, so mixed derivatives are counted twice and the norm is
  within a factor `2` of (B.1).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **`u ∈ W^{2,p}(U)`** (Definition B.2, `k = 2`) with weak gradient `Du` and weak second
derivatives `D2u`: `u ∈ W^{1,p}(U)` with weak gradient `Du`, and for every `k` the derivative
`∂_k u = Du · k` is in `W^{1,p}(U)` with weak gradient `D2u k`. -/
def IsW2p (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ) (Du : Vec d → Vec d)
    (D2u : Fin d → Vec d → Vec d) : Prop :=
  IsW1p U p u Du ∧ ∀ k : Fin d, IsW1p U p (fun x => Du x k) (D2u k)

/-- **The norm (B.1) of `W^{2,p}(U)`**: `‖u‖_{L^p(U)} + ∑_k ‖∂_k u‖_{L^p(U)} +
∑_k ∑_j ‖∂_j ∂_k u‖_{L^p(U)}`. Each mixed derivative appears twice (for `(j, k)` and `(k, j)`),
while (B.1) sums over multi-indices; the two norms are within a factor `2`. -/
def w2pNorm (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ) (Du : Vec d → Vec d)
    (D2u : Fin d → Vec d → Vec d) : ℝ≥0∞ :=
  eLpNorm u p (volume.restrict U) + ∑ k : Fin d, eLpNorm (fun x => Du x k) p (volume.restrict U) +
    ∑ k : Fin d, ∑ j : Fin d, eLpNorm (fun x => D2u k x j) p (volume.restrict U)

end QSH
