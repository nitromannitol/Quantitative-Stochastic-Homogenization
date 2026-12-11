import QuantitativeStochasticHomogenization.AppE.Statements

/-!
# Appendix E: interior Hölder gain of the parabolic Green function (named input b24)

A library statement, not a numbered result of the book. It is the interior `L^∞`–Hölder part of
Proposition E.3 applied to the Green function `P(·, x, ·)` on a backward cylinder about `(y, s)`.
The proof of Lemma 9.3 uses it in Step 1, after (9.16), for `s ∈ (t/2, t)` (AKM.txt 21749-21791;
erratum 9.16-t, row 9.16-t2): the printed computation there takes the bound
`C s^{-d-2} exp(…)` for every `s ∈ (0, t]`, which fails near `s = t` once (9.16) carries `t − s`.
The book uses the same interior bound inside the proof of Lemma E.8 (AKM.txt 30672-30694,
"by Lemma E.4 and Proposition E.3 the norm of `u_δ` in the spaces indicated in (E.28) is uniformly
bounded", on interior cylinders where `ψ = 0`).
-/

open MeasureTheory Set

namespace QSH

variable {d : ℕ}

/-- **Interior Hölder gain of the parabolic Green function** (named input b24; ruling lc-coord2
10 Dec 2026 04:55Z; check coord-check-L93-gap, lc-chk3). There is an exponent `γ(d, Λ) > 0` and,
for each `α ∈ (0, Λ⁻¹)`, a constant `C(α, d, Λ)` such that, for every coefficient field `a`, every
parabolic Green function `P` of `a`, every `s > 0`, `x, y ∈ ℝ^d` and `ρ ∈ (0, √s/2]`,
`osc_{Q_ρ(s, y)} P(·, x, ·) ⩽ C (ρ/√s)^γ s^{-d/2} exp(−α|x − y|²/(4s))`, with
`Q_ρ(s, y) = B_ρ(y) × (s − ρ², s)` (`backwardCylinder`), the oscillation written as the difference
of the values at two points of the cylinder.

It is uniform in `a` (so it applies to the localized fields `a_{x', r}` of Lemma 9.3), `γ` is
chosen before `α`, and `C` before `a`. `P` is evaluated at points: `IsParabolicGreenFunction`
includes continuity on `(0, ∞) × ℝ^d × ℝ^d`, and `Q_ρ(s, y) ⊆ ℝ^d × [3s/4, s)`.
It is true: De Giorgi–Nash–Moser interior Hölder continuity on `Q_{√s/2}(s, y)` for the solution
`P(·, x, ·)` of (E.2), with the supremum there bounded by (E.7) at a larger `α′ ∈ (α, Λ⁻¹)`. -/
def greenHolderGain_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ → ℝ, ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
    (DxP DyP : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a P DxP DyP →
    ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ s : ℝ, 0 < s → ∀ x y : Vec d, ∀ ρ ∈ Ioc (0 : ℝ) (Real.sqrt s / 2),
      ∀ z ∈ backwardCylinder y s ρ, ∀ w ∈ backwardCylinder y s ρ,
        |P z.2 x z.1 - P w.2 x w.1| ≤
          C α * (ρ / Real.sqrt s) ^ γ * s ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * s))

end QSH
