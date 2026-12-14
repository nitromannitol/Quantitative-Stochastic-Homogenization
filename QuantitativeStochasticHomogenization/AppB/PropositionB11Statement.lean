import QuantitativeStochasticHomogenization.AppB.PropositionB11
import QuantitativeStochasticHomogenization.AppB.C11Lipschitz
import QuantitativeStochasticHomogenization.AppB.LipschitzSobolevPoincare
import QuantitativeStochasticHomogenization.AppB.H2Statements
import QuantitativeStochasticHomogenization.Ch06.Sec02.FracPoincare

/-!
# Proposition B.11 and Remark B.12: statements

Armstrong–Kuusi–Mourrat, AKM 28452-28469 (verbatim, up to the extraction of the formulas):

"Proposition B.11 (Sobolev–Poincaré–Wirtinger inequality) Fix a bounded Lipschitz domain
U ⊆ ℝ^d, α ∈ (0, 1], p ∈ [1, d/α), and let
  p* = p*(α, p) := dp / (d − αp).
Suppose also that α = 1 or else that U is a cube. Then there exists C(α, p, U, d) < ∞ such that,
for every u ∈ W^{α,p}(U),
  ‖u − (u)_U‖_{L^{p*}(U)} ⩽ C [u]_{W^{α,p}(U)}.

Remark B.12 In the case when U is either a ball or a cube, for which the above inequality is
mainly applied in this book, the constant C above has the form
  C = C(d, p) / (d − αp)^{1−1/p}."

Reading choices (one per line):
* R1. Split as printed: (i) `α = 1`, bounded Lipschitz `U` (`proposition_B_11_one_statement`);
  (ii) `α ∈ (0, 1)`, `U` a cube (`proposition_B_11_cube_statement`); the printed proposition is
  their conjunction (`proposition_B_11_statement`).
* R2. `[u]_{W^{1,p}(U)} = ‖∇u‖_{L^p(U)}` (the `α = 1` value of the library's `sobolevSeminorm`;
  the print's normalization (1 − α) in (B.2) is chosen so that `[u]_{W^{α,p}} → c(U)‖∇u‖` as
  `α → 1`, AKM 28309-28311), with `u ∈ W^{1,p}(U)` as `IsW1p U p u Du`: the form of the proved
  `proposition_B_11_convex`.
* R3. For `α < 1`: `u ∈ W^{α,p}(U)` is `u ∈ L^p(U)` with `[u]_{W^{α,p}(U)} < ∞`
  (`fractionalSeminormOn`, Definition B.3 with `k = 0`, see qa-b3d-defs R3).
* R4. A cube is `cube z s = {x : ∀ i, |x i − z i| < s/2}`, `s > 0` (open, as in the library);
  the hypothesis "bounded Lipschitz domain" is not repeated for cubes (a cube is one).
* R5. Norms are unnormalized (`eLpNorm` on `volume.restrict U`), `(u)_U = ⨍_U u`,
  `p* = dp/(d − αp)` as `ENNReal.ofReal (d * p / (d - α * p))`.
* R6. `d` is not restricted (`p < d/α` with `p ≥ 1` forces `d ≥ 2` when `α = 1`).
* R7. Remark B.12: one constant `C(d, p)` for every `α ∈ (0, 1]` with `p < d/α`, every ball (with
  `α = 1`, the only case of B.11 on balls) and every cube; `C = C(d, p)/(d − αp)^{1−1/p}`.
  CHECKER NOTE: "has the form" is read as uniform in `α`, the centre and the size (the inequality
  is invariant under translation and dilation, so the size is free).

## Comparison with main
* `proposition_B_11_convex` (AppB/PropositionB11.lean): (i) on bounded open convex `U`, same
  form. (i) ⇒ it (the `example` below, through `isLipschitzDomain_of_isConvexOrC11Domain`;
  `U = ∅` separately, both sides `0`); it does not give (i).
* `exists_sobolevPoincare_H1_of_isLipschitzDomain` (AppB/LipschitzSobolevPoincare.lean):
  `u ∈ H¹(U)`, `p ∈ [1, 2)`, `p < d`, normalized norms, `‖∇u‖_{L̲²(U)}` on the right. (i) ⇒ it:
  `H¹(U) ⊆ W^{1,p}(U)` and Hölder `‖∇u‖_{L^p(U)} ≤ |U|^{1/p−1/2}‖∇u‖_{L²(U)}` on bounded `U`;
  not conversely.
* `eLpNorm_sub_setAverage_cube_le_fractional_of_ne_top` (Ch06/Sec02/FracPoincare.lean, the `L^p`
  form): `‖u − (u)_Q‖_{L^p(Q)} ≤ K(d, α, p) s^α [u]_{W^{α,p}(Q)}` on `Q = cube z s`, `α ∈ (0, 1)`,
  `p ∈ [1, ∞)`. (ii) ⇒ it on each cube up to the constant (Hölder `L^{p*} → L^p` on `Q`); the
  explicit `s^α` then follows by dilation. It does not give (ii) (`p* > p`). It holds for every
  `p ≥ 1`, also `p ≥ d/α`, where (ii) is not stated.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- **Proposition B.11 (i)**, `α = 1`: for a bounded Lipschitz domain `U ⊆ ℝ^d` and
`p ∈ [1, d)` there is `C(p, U, d)` with `‖u − (u)_U‖_{L^{dp/(d−p)}(U)} ≤ C ‖∇u‖_{L^p(U)}` for
every `u ∈ W^{1,p}(U)`. -/
def proposition_B_11_one_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), Bornology.IsBounded U → IsLipschitzDomain U →
  ∀ p : ℝ, 1 ≤ p → p < d →
  ∃ C : ℝ, 0 < C ∧ ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), IsW1p U (ENNReal.ofReal p) u Du →
    eLpNorm (fun x => u x - ⨍ y in U, u y) (ENNReal.ofReal (d * p / (d - p)))
        (volume.restrict U) ≤
      ENNReal.ofReal C *
        eLpNorm (fun x => euclideanNorm (Du x)) (ENNReal.ofReal p) (volume.restrict U)

/-- **Proposition B.11 (ii)**, `α ∈ (0, 1)` on a cube: for `Q = cube z s` and `p ∈ [1, d/α)`
there is `C(α, p, Q, d)` with `‖u − (u)_Q‖_{L^{dp/(d−αp)}(Q)} ≤ C [u]_{W^{α,p}(Q)}` for every
`u ∈ W^{α,p}(Q)`. -/
def proposition_B_11_cube_statement : Prop :=
  ∀ (d : ℕ) (z : Vec d) (s : ℝ), 0 < s →
  ∀ α p : ℝ, 0 < α → α < 1 → 1 ≤ p → p < d / α →
  ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict (cube z s)) →
    fractionalSeminormOn α (ENNReal.ofReal p) (cube z s) u < ⊤ →
    eLpNorm (fun x => u x - ⨍ y in cube z s, u y) (ENNReal.ofReal (d * p / (d - α * p)))
        (volume.restrict (cube z s)) ≤
      ENNReal.ofReal C * fractionalSeminormOn α (ENNReal.ofReal p) (cube z s) u

/-- **Proposition B.11** as printed: (i) and (ii). -/
def proposition_B_11_statement : Prop :=
  proposition_B_11_one_statement ∧ proposition_B_11_cube_statement

/-- **Remark B.12**: on balls (`α = 1`) and cubes (`α ∈ (0, 1]`), the constant of Proposition
B.11 is `C(d, p)/(d − αp)^{1−1/p}`. "Has the form" is read as one constant `C₀ = C(d, p)`,
uniform in `α`, in the centre and in the size of the ball or cube (the inequality is invariant
under translation and dilation, so the size is free; statement check qa-b3d). -/
def remark_B_12_statement : Prop :=
  ∀ (d : ℕ) (p : ℝ), 1 ≤ p → ∃ C₀ : ℝ, 0 < C₀ ∧
    (∀ U : Set (Vec d), ((∃ x r, 0 < r ∧ U = ball x r) ∨ (∃ z s, 0 < s ∧ U = cube z s)) →
      p < d → ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), IsW1p U (ENNReal.ofReal p) u Du →
      eLpNorm (fun x => u x - ⨍ y in U, u y) (ENNReal.ofReal (d * p / (d - p)))
          (volume.restrict U) ≤
        ENNReal.ofReal (C₀ / (d - p) ^ (1 - 1 / p)) *
          eLpNorm (fun x => euclideanNorm (Du x)) (ENNReal.ofReal p) (volume.restrict U)) ∧
    (∀ (z : Vec d) (s : ℝ), 0 < s → ∀ α : ℝ, 0 < α → α < 1 → p < d / α →
      ∀ u : Vec d → ℝ, MemLp u (ENNReal.ofReal p) (volume.restrict (cube z s)) →
      fractionalSeminormOn α (ENNReal.ofReal p) (cube z s) u < ⊤ →
      eLpNorm (fun x => u x - ⨍ y in cube z s, u y) (ENNReal.ofReal (d * p / (d - α * p)))
          (volume.restrict (cube z s)) ≤
        ENNReal.ofReal (C₀ / (d - α * p) ^ (1 - 1 / p)) *
          fractionalSeminormOn α (ENNReal.ofReal p) (cube z s) u)

/-- (i) gives `proposition_B_11_convex` (the comparison above, checked). -/
example (h : proposition_B_11_one_statement) {d : ℕ} {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (p : ℝ) (hp : 1 ≤ p) (hpd : p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      IsW1p U (ENNReal.ofReal p) u g →
        eLpNorm (fun x => u x - ⨍ y in U, u y) (ENNReal.ofReal (d * p / (d - p)))
            (volume.restrict U) ≤
          ENNReal.ofReal C *
            eLpNorm (fun x => euclideanNorm (g x)) (ENNReal.ofReal p) (volume.restrict U) := by
  rcases U.eq_empty_or_nonempty with hU | hne
  · exact ⟨1, one_pos, fun u g _ => by simp [hU]⟩
  exact h d U hUb (isLipschitzDomain_of_isConvexOrC11Domain hUb (Or.inl ⟨hUo, hne, hUc⟩)) p hp hpd

end QSH
