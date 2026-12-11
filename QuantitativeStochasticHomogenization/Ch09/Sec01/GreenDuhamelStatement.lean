import QuantitativeStochasticHomogenization.AppE.Statements

/-!
# The Duhamel identity for the Green functions of two coefficient fields (library statement)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.3, Step 1, (9.16) (AKM.txt 21733-21748). The book takes
it for granted: "This can be seen by computing the equation satisfied by
`P(t, x, ·) − P_{x',r}(t, x, ·)` and applying the Duhamel formula." The library has the duality
of two solutions for one coefficient field (`PDE.Ch5NashCauchyDualityProof.result`) but not this
two-field identity, so it is a named
statement here (batch b17), used as a hypothesis by the proof of Lemma 9.3 until it is proved.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The integrand of (9.16): `∇_z P(t − s, y, z) · (b(z) − a(z)) ∇_z Q(s, x, z)` at `p = (s, z)`. -/
def greenDuhamelIntegrand {Λ : ℝ} (a b : CoefficientField d Λ) (DyP DyQ : ℝ → Vec d → Vec d → Vec d)
    (t : ℝ) (x y : Vec d) (p : ℝ × Vec d) : ℝ :=
  dot (DyP (t - p.1) y p.2) ((b.field p.2 - a.field p.2).mulVec (DyQ p.1 x p.2))

/-- **The Duhamel identity (9.16) for two coefficient fields** (library FILL behind AKM.txt
21739-21748, batch b17), in limit form. For the parabolic Green functions `P` of `a` and `Q` of
`b`, every `t > 0` and `x, y ∈ ℝ^d`: for every `ε ∈ (0, t/2)` the integrand
`∇_z P(t − s, y, z) · (b(z) − a(z)) ∇_z Q(s, x, z)` is integrable on `(ε, t − ε) × ℝ^d`, and
`P(t, x, y) − Q(t, x, y)
  = lim_{ε → 0+} ∫_ε^{t−ε} ∫_{ℝ^d} ∇_z P(t − s, y, z) · (b(z) − a(z)) ∇_z Q(s, x, z) dz ds`.

With `b = a_{x',r}` this is (9.16). The book prints `∇_z P(s, y, z)` in the integrand; the time
argument is `t − s` (ROUTE DEVIATION (erratum 9.16-t), approved by lc-coord2
2026-12-09T21:18Z): `w(s, ·) = P(s, x, ·) − Q(s, x, ·)` solves
`(∂_s − ∇·a∇) w = ∇·((a − b)∇Q(s, x, ·))` with `w(0, ·) = 0`, and Duhamel's formula with the
kernel `P(t − s, ·, y)` of `a`, (E.3) and an integration by parts in `z` give the display.

Limit form, not one integral over `(0, t) × ℝ^d`: on `(ε, t − ε)` both times are at least `ε` and
the truncated integral converges absolutely (Cauchy–Schwarz with the energy of both gradients),
but near `s = 0` and `s = t` the bounds (E.8) alone give `O(1)` for each dyadic layer of `s` (resp.
`t − s`), so absolute integrability on `(0, t) × ℝ^d` would need the interior Hölder regularity of
the Green functions, which is not assumed here.

`DyP (t − s) y z = ∇_z P(t − s, y, z)` and `DyQ s x z = ∇_z Q(s, x, z)` are the gradients of the
solutions (E.2) of `IsParabolicGreenFunction`. -/
def greenDuhamel_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∀ (a b : CoefficientField d Λ) (P Q : ℝ → Vec d → Vec d → ℝ)
    (DxP DyP DxQ DyQ : ℝ → Vec d → Vec d → Vec d),
    IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenFunction b Q DxQ DyQ →
    ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
      (∀ ε ∈ Ioo 0 (t / 2),
        IntegrableOn (greenDuhamelIntegrand a b DyP DyQ t x y) (Ioo ε (t - ε) ×ˢ univ)) ∧
      Tendsto (fun ε => ∫ p in Ioo ε (t - ε) ×ˢ univ, greenDuhamelIntegrand a b DyP DyQ t x y p)
        (𝓝[>] 0) (𝓝 (P t x y - Q t x y))

end QSH
