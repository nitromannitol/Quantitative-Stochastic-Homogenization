import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma322
import QuantitativeStochasticHomogenization.AppB.SobolevSpacesK

/-!
# Lemma 3.22 for `ψ ∈ W^{k,p'}_loc`: the statement

Armstrong–Kuusi–Mourrat, Lemma 3.22 (AKM 7207-7221) in the printed class
`ψ ∈ W^{k,p'}_loc(ℝ^d)`, as the approved statement `Lemma322SobolevStatement` (main's `lemma_3_22`
is the form with `ψ` smooth). The proof is `lemma_3_22_sobolev`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology Pointwise

noncomputable section

namespace QSH

/-- ROUTE DEVIATION (erratum E-3.22-C): the printed C(d) (AKM 7207-7221) depends also on k and
beta (Leibniz step and dyadic sum); the constant is C(d,k,beta).

**Lemma 3.22** (AKM 7207-7221): "Fix r > 0, k ∈ N ∪ {0}, p ∈ [1, ∞], A > 0 and β > 0. Suppose
that ψ ∈ W^{k,p/(p−1)}_loc(R^d) satisfies
  ‖ψ‖_{W^{k,p/(p−1)}(B_1)} + sup_{t>1} t^{β+k} ‖ψ‖_{W^{k,p/(p−1)}(B_{2t} \ B_t)} ⩽ A.   (3.104)
Then there exists C(d) < ∞ such that
  |∫_{R^d} f(x) r^{−d} ψ(x/r) dx| ⩽ C A r^{−k} ∫_1^∞ t^{d−β−k} ‖f‖_{W^{−k,p}(B_{tr})} dt/t."

`ψ ∈ W^{k,p'}_loc(ℝ^d)` is `IsWkpLoc univ p' k ψ g` (Definition B.2, AKM 28241-28262) with its
weak derivatives `g l` along lists of coordinates; the norms of (3.104) are the rescaled norms of
Definition B.2 (`wkpNormRescaled`, summed over lists, equivalent up to `C(k, d)`).

Difference with the print. Added hypothesis (not printed; reading of the unprinted class of `f`):
`f ∈ L^p_loc(ℝ^d)`, so that the Lebesgue pairing `∫ f φ` is the printed pairing of (B.4) extended
to compactly supported `W^{k,p'}` pieces (Remark B.5, AKM 28341-28348); forced by the Lebesgue
pairing (the print has `f` a distribution with finite `W^{-k,p}` norms). The consumer
Proposition 3.21 has `f = ∇φ_e ∈ L²_loc`. The integral `∫ f ψ(·/r)` is assumed to exist, as in
`lemma_3_22`. -/
def Lemma322SobolevStatement (d : ℕ) : Prop :=
  1 ≤ d → ∀ (k : ℕ) {β : ℝ}, 0 < β →
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (r A : ℝ), 0 < r → 0 < A →
      ∀ (ψ f : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsWkpLoc univ p.conjExponent k ψ g →
      wkpNormRescaled (ball 0 1) p.conjExponent k g +
          (⨆ t ∈ Ioi (1 : ℝ), ENNReal.ofReal (t ^ (β + k)) *
            wkpNormRescaled (ball 0 (2 * t) \ ball 0 t) p.conjExponent k g) ≤
        ENNReal.ofReal A →
      (∀ R : ℝ, MemLp f p (volume.restrict (ball 0 R))) →
      Integrable (fun x => f x * ψ (r⁻¹ • x)) →
      ENNReal.ofReal |∫ x, f x * (r ^ (-(d : ℝ)) * ψ (r⁻¹ • x))| ≤
        ENNReal.ofReal (C * A * r ^ (-(k : ℝ))) *
          ∫⁻ t in Ioi (1 : ℝ),
            ENNReal.ofReal (t ^ ((d : ℝ) - β - k) / t) *
              negativeSobolevNormK k p (ball 0 (t * r)) f

end QSH
