import QuantitativeStochasticHomogenization.AppE.Statements

/-!
# Appendix E: Proposition E.3 in the case used (balls, data vanishing near the lateral boundary)

Armstrong–Kuusi–Mourrat, Proposition E.3, AKM.txt 30267-30300. This is the named hypothesis of
lc-coord's ruling (9 Dec): Proposition E.3 has no printed proof (the book cites Nash and Moser), so
Lemma E.8, Proposition E.1 and Chapter 9 are proved from the one case of E.3 they use. Their rows
are conditional on it.

The uses (all in the proof of Lemma E.8, AKM.txt 30603-30720). Proposition E.1 (30754-30815) and
Chapter 9 use Lemma E.8 and (E.7), not E.3 directly.
1. Step 1, 30667: "by Proposition E.3, u_δ is continuous on [0, ∞) × ℝ^d", with u_δ solving (E.34)
   in `(0, ∞) × B_{1/δ}(y)`, `u_δ = 0` on the lateral boundary and `u_δ(0, ·) = γ_δ(· - y)`, where
   `γ_δ` is smooth and supported in `B_δ`. Used at every point, with `δ` fixed.
2. Step 1, 30672: "by Lemma E.4 and Proposition E.3 the norm of u_δ in the spaces indicated in
   (E.28) is uniformly bounded in δ". Away from `(0, y)`, uniformly as the radius `1/δ → ∞`.
3. Step 2, 30694: "the L^∞–L² estimate provided by Proposition E.3 implies (E.30)". This is the
   bound at interior points, on cylinders of radius `~ (εt)^{1/2}`, uniformly in `δ`.
The data is `ψ(t, x) = η(t) γ_δ(x - y)`, with `η` a smooth cutoff equal to `1` at the initial time.
It is smooth and vanishes near the lateral boundary. In uses 2-3, `ψ = 0` on the cylinders `Q_{2r}`,
so the `ψ` term vanishes there. Uses 2-3 need a constant that is the same for every ball.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Proposition E.3 on balls** (named hypothesis; AKM.txt 30267-30300, in the case used by the
proof of Lemma E.8, AKM.txt 30665-30694). The printed statement:

"Proposition E.3 There exist γ(d, Λ) > 0 and, for each bounded open connected interval I ⊆ R and
Lipschitz domain U ⊆ Rd , a constant C(U, d, Λ) < ∞ such that the following holds. Let β ∈ (0, 1],
ψ ∈ H¹par(I × U) ∩ C^{0,β}par(I × U) and u ∈ H¹par(I × U) be such that (∂t − ∇ · a∇) u = 0 in I × U,
u = ψ on ∂⊔(I × U). (E.12) Then we have, for every (t, x) ∈ I × U and r > 0,
‖u‖_{L∞(Qr(t,x)∩(I×U))} + r^{γ∧β} [u]_{C^{0,γ∧β}par(Qr(t,x)∩(I×U))}
⩽ C (‖u‖_{L̲²(Q2r(t,x)∩(I×U))} + ‖ψ‖_{C^{0,β}(Q2r(t,x)∩(I×U))})."

The case: `U = B_R(y)` and `I = (t₀, t₁)`. `ψ` is smooth on space-time and vanishes for `x` outside
a compact subset of `B_R(y)`, so `u = 0` near the lateral boundary and `u = ψ` at time `t₀`
(`u - ψ ∈ H¹_par,⊔`, `IsParabolicDirichletZero`). `r` ranges over `(0, 2R ∧ |I|^{1/2}]`, the range
of erratum E3-r, since `diam B_R = 2R`. The constant is `C(d, Λ)`, the same for every ball, and the
Hölder seminorm of `ψ` is scaled by `R^β`. This is what the parabolic scaling
`(x, t) ↦ (y + Rx, R²t)` gives from the corrected E.3 on `B_1`, since the seminorm of
`ψ(y + R·, R²·)` is `R^β [ψ]_{C^{0,β}_par}` (batch b6). -/
def propositionE3_balls_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∀ (y : Vec d) (R : ℝ), 0 < R → ∀ t₀ t₁ : ℝ, t₀ < t₁ →
    ∀ β ∈ Ioc (0 : ℝ) 1, ∀ (a : CoefficientField d Λ) (ψ : Vec d × ℝ → ℝ), ContDiff ℝ ∞ ψ →
    (∃ K : Set (Vec d), IsCompact K ∧ K ⊆ ball y R ∧ ∀ z : Vec d × ℝ, z.1 ∉ K → ψ z = 0) →
    ∀ u : PDE.ParH1Function (ball y R) (Ioo t₀ t₁),
      IsParabolicSolution a (ball y R) (Ioo t₀ t₁) u (fun _ => 0) →
      IsParabolicDirichletZero (ball y R) t₀ t₁ (fun z => u.toFun z - ψ z)
        (fun z => u.grad z - gradient (fun x' => ψ (x', z.2)) z.1) →
      ∀ x ∈ ball y R, ∀ t ∈ Ioo t₀ t₁, ∀ r : ℝ, 0 < r → r ≤ min (2 * R) (Real.sqrt (t₁ - t₀)) →
        essSupNorm (backwardCylinder x t r ∩ ball y R ×ˢ Ioo t₀ t₁) u.toFun +
            ENNReal.ofReal (r ^ min γ β) *
              essParabolicHolderSeminorm (min γ β) (backwardCylinder x t r ∩ ball y R ×ˢ Ioo t₀ t₁)
                u.toFun ≤
          ENNReal.ofReal C *
            (spaceTimeMeanLpNorm (backwardCylinder x t (2 * r) ∩ ball y R ×ˢ Ioo t₀ t₁) 2 u.toFun +
              ((⨆ z ∈ backwardCylinder x t (2 * r) ∩ ball y R ×ˢ Ioo t₀ t₁, ENNReal.ofReal |ψ z|) +
                ENNReal.ofReal (R ^ β) * parabolicHolderSeminorm β
                  (backwardCylinder x t (2 * r) ∩ ball y R ×ˢ Ioo t₀ t₁) ψ))

end QSH
