import QuantitativeStochasticHomogenization.AppE.Statements

/-!
# Appendix E: the Cauchy–Dirichlet problem on a ball (statement)

Library statement (no numbered result of the book), the existence input behind AKM.txt 30656-30667,
Step 1 of the proof of Lemma E.8:

"Proof Step 1. We first show the existence of a nonnegative solution to (E.27). For each
δ ∈ (0, ½], let u_δ solve the equation (∂t − ∇ · a∇) u_δ = 0 in (0, ∞) × B1/δ(y),
u_δ = 0 on (0, ∞) × ∂B1/δ(y), u_δ(0, ·) = γδ(· − y), (E.34) where γδ is a smooth function with
unit mass supported in Bδ such that 0 ⩽ γδ ⩽ 2|Bδ|⁻¹. Extend u_δ to be zero on
(0, ∞) × (Rd \ B1/δ(y))."

The book takes the solvability of (E.34) for granted. `cauchyDirichletBall_existence_statement` is
that solvability, in the form Lemma E.7 (`lemmaE7_statement`), the maximum principle
(`QSH.MaximumPrinciple.parabolic_maximum_principle`) and the ball case of Proposition E.3
(`propositionE3_balls_statement`, after restriction to `(t₀, t₁)`) take it. Its proof is the
Cauchy–Dirichlet construction of `AppE/CauchyDirichlet*.lean` (Lions' projection theorem on the
tests of the ball).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

/-- **The Cauchy–Dirichlet problem on a ball is solvable** (library statement behind (E.34),
AKM.txt 30656-30667; not a numbered result). For every coefficient field `a`, radius `R > 0` and
datum `γ ∈ L²(B_R)` there is `u ∈ H¹_par([0, ∞) × B_R)` with
* `(∂ₜ - ∇·a∇)u = 0` in `(0, ∞) × B_R` (tested in the interior, `IsParabolicSolution`);
* `u = 0` on `(0, ∞) × ∂B_R`: `u(·, t) ∈ H¹₀(B_R)` for almost every `t > 0`;
* `u(0, ·) = γ` almost everywhere in `B_R`, where `u(0, ·)` is the value at `t = 0` of the
  every-time representative, which is weakly continuous on `[0, ∞)` (the initial trace of
  `PDE.ParH1Function`);
* `u` is extended by zero outside `B_R` ("Extend u_δ to be zero on (0, ∞) × (Rd \ B1/δ(y))").

The ball is centred at `0`, as in `lemmaE7_statement`; the ball `B_{1/δ}(y)` of (E.34) is reached
by the translation `x ↦ x - y` of the coefficient field and of the solution
(`QSH.parH1SpaceShift`). The datum is only in `L²(B_R)`, the weakest form in which the Lions
construction gives the trace; the smooth `γ_δ` of (E.34) is a special case.

`1 ≤ d` is assumed (b15a; lc-chk 2026-12-09T21:00Z). At `d = 0`, `Vec 0` is a point, the ball is
everything and the equation says `∂ₜu = 0`, so `u` is constant in time; membership in `L²` of
`B_R × [0, ∞)` (`PDE.ParH1Function`) then forces `u = 0`, and the initial condition fails for
`γ = 1`. For `d ≥ 1`, the `L²` membership on `[0, ∞)` holds by the Poincaré decay of the
`H¹₀(B_R)` slices. Lemma E.8 is proved separately at `d = 0`. -/
def cauchyDirichletBall_existence_statement (d : ℕ) (Λ : ℝ) : Prop :=
  1 ≤ d → ∀ (a : CoefficientField d Λ) (R : ℝ), 0 < R → ∀ γ : Vec d → ℝ,
    MemLp γ 2 (volume.restrict (ball (0 : Vec d) R)) →
    ∃ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ici 0),
      IsParabolicSolution a (ball (0 : Vec d) R) (Ici 0) u (fun _ => 0) ∧
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) ∧
      (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), u.toFun (x, 0) = γ x) ∧
      ∀ z : Vec d × ℝ, z.1 ∉ ball (0 : Vec d) R → u.toFun z = 0 ∧ u.grad z = 0

end QSH
