import QuantitativeStochasticHomogenization.AppB.W2p
import QuantitativeStochasticHomogenization.Ch06.Sec04.Proposition619
import QuantitativeStochasticHomogenization.AppB.C11Lipschitz

/-!
# Propositions B.18 (global `H²` estimate) and B.14 (extension theorem): statements

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.14 (extension theorem) and Proposition B.18 (global `H²` estimate), in
the cases used by the regularity (6.77)-(6.78) of the dual problem in the proof of Proposition 6.19
(`DualRegularity`).

The space `W^{2,p}(U)` (`IsW2p`, `w2pNorm`) is in `AppB/W2p.lean`.
* `proposition_B_18_statement`: Proposition B.18 as printed, for the Laplacian.
* `proposition_B_18_matrix_statement`: the same for `-∇·A∇` with a constant symmetric `A` of
  ellipticity `[1, Λ]`, with one constant for all such `A` (the form used in (6.77)).
* `proposition_B_14_H2_statement`: Proposition B.14 for `W^{2,2} = H²` on bounded convex or
  `C^{1,1}` domains, with a linear extension operator whose values vanish outside a fixed ball.
* `proposition_B_14_H2_lipschitz_statement`: the same on bounded Lipschitz domains (the printed
  class of domains).
* `proposition_B_14_onePlus_statement`: Proposition B.14 for `W^{1+α,p}`, `α ∈ (0, 1)`,
  `p ∈ (1, ∞)`, on bounded Lipschitz domains (the case of Remarks 6.6 and 6.12).
* `proposition_B_18_of_matrix`, `proposition_B_14_H2_of_lipschitz`: the matrix form implies the
  printed form (`A = 1`), and the Lipschitz form of the `H²` extension implies the convex or
  `C^{1,1}` form.
* `dual_regularity_convexOrC11_statement`: the regularity (6.78) on bounded convex or `C^{1,1}`
  domains, which is what turns `proposition_6_19_of_dual_regularity` and
  `theorem_6_17_of_dual_regularity` into `proposition_6_19_statement` and `theorem_6_17_statement`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Proposition B.18 -/

/-- **Proposition B.18 (global `H²` estimate)**, (B.13)-(B.14). For `d ≥ 2` and a bounded domain
`U` which is convex or `C^{1,1}` there is `C(U, d)` such that every `u ∈ H¹₀(U)` (weak gradient
`Du`) solving `-Δu = f` in `U` with `f ∈ L²(U)` has weak second derivatives `D2u` with
`u ∈ H²(U)` and `‖u‖_{H²(U)} ≤ C ‖f‖_{L²(U)}`.

Differences with the print: the print takes `u ∈ H¹(U)` with `u = 0` on `∂U`; here `u ∈ H¹₀(U)`
(`H01`), the closure of `C^∞_c(U)`, which is the meaning of the boundary condition on a Lipschitz
domain; the equation is in the weak sense `∇·∇u = -f` against `C^∞_c(U)` tests
(`HasWeakDivergence`); `d ≥ 2` (the standing assumption of the book; the proofs also work for
`d = 1`); "convex" is `IsConvexOrC11Domain` (open, nonempty, convex; or `C^{1,1}` in the sense of
Definition B.1), with boundedness a separate hypothesis; the `H²` norm is `w2pNorm` (equivalent to
(B.1) with constant `2`). -/
def proposition_B_18_statement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ U : Set (Vec d), Bornology.IsBounded U → IsConvexOrC11Domain U →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict U) →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), H01 U u Du →
      HasWeakDivergence U Du (fun x => -f x) →
      ∃ D2u : Fin d → Vec d → Vec d, IsW2p U 2 u Du D2u ∧
        w2pNorm U 2 u Du D2u ≤ ENNReal.ofReal C * eLpNorm f 2 (volume.restrict U)

/-- **Proposition B.18 for `-∇·A∇`**, the form used in (6.77). For `d ≥ 2`, `Λ` and a bounded
domain `U` which is convex or `C^{1,1}` there is `C(U, d, Λ)` such that for every constant
symmetric matrix `A` with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²`, every `ψ ∈ H¹₀(U)` (weak gradient `Dψ`) solving
`-∇·(A∇ψ) = h` in `U` with `h ∈ L²(U)` has weak second derivatives `D2ψ` with `ψ ∈ H²(U)` and
`‖ψ‖_{H²(U)} ≤ C ‖h‖_{L²(U)}`.

Differences with the print: the print states B.18 for the Laplacian only, and (6.77) applies it to
`-∇·ā∇` (print issue P7 of Section 6.4). The constant is uniform in `A`, which `DualRegularity`
needs. It follows from the Laplacian case on the domains `A^{-1/2} U` (convex, resp. `C^{1,1}`) by
the change of variables `x ↦ A^{-1/2} x` (`HasWeakGradient.comp_linearImage`) if the constant of
the Laplacian case is uniform over these domains: for convex domains it depends only on `d` and
the diameter (the proof gives `‖∇²u‖_{L²} ≤ ‖Δu‖_{L²}`), and `diam (A^{-1/2} U) ≤ diam U`; for
`C^{1,1}` domains the difference-quotient proof is written for `-∇·A∇` directly (the flattened
operator has Lipschitz coefficients in any case), with constants depending on `Λ` and the chart
data. The other differences are those of
`proposition_B_18_statement`. -/
def proposition_B_18_matrix_statement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (Λ : ℝ) (U : Set (Vec d)), Bornology.IsBounded U →
    IsConvexOrC11Domain U →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ h : Vec d → ℝ, MemLp h 2 (volume.restrict U) →
    ∀ (ψ : Vec d → ℝ) (Dψ : Vec d → Vec d), H01 U ψ Dψ →
      HasWeakDivergence U (fun x => A.mulVec (Dψ x)) (fun x => -h x) →
      ∃ D2ψ : Fin d → Vec d → Vec d, IsW2p U 2 ψ Dψ D2ψ ∧
        w2pNorm U 2 ψ Dψ D2ψ ≤ ENNReal.ofReal C * eLpNorm h 2 (volume.restrict U)

/-! ## Proposition B.14 -/

/-- **Proposition B.14 (extension theorem), the case `W^{2,2} = H²` on bounded convex or `C^{1,1}`
domains.** For `d ≥ 2` and a bounded domain `U` which is convex or `C^{1,1}` there are `R` and
`C(U, d)` and a linear map `Ext` on functions such that for every `u ∈ H²(U)` (weak gradient `Du`,
weak second derivatives `D2u`), `Ext u ∈ H²(ℝ^d)` with weak derivatives `DΨ`, `D2Ψ` equal to those
of `u` almost everywhere in `U`, `Ext u = u` almost everywhere in `U`, `Ext u`, `DΨ` and `D2Ψ` vanish
outside the ball `B_R`, and `‖Ext u‖_{H²(ℝ^d)} ≤ C ‖u‖_{H²(U)}`.

Differences with the print: the print is for every `α ∈ [0, ∞)`, `p ∈ (1, ∞)` and every bounded
Lipschitz domain; this is the case `α = 2`, `p = 2` on bounded convex or `C^{1,1}` domains, the case
used by (6.78). `Ext` is linear on all functions `Vec d → ℝ` (the print: a bounded linear operator
`W^{2,2}(U) → W^{2,2}(ℝ^d)`; the values of `Ext` off `H²(U)` play no role). The vanishing outside
`B_R` (of `Ext u` and of its weak derivatives) is not printed; it holds for the construction (a cutoff equal to `1` near `Ū`) and is what
the fractional embedding of the proof of Proposition 6.19 consumes. The equality of the
derivatives in `U` is a consequence of `Ext u = u` in `U`, stated for the consumer. -/
def proposition_B_14_H2_statement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ U : Set (Vec d), Bornology.IsBounded U → IsConvexOrC11Domain U →
  ∃ (R C : ℝ) (Ext : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)), 0 ≤ C ∧
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d), IsW2p U 2 u Du D2u →
    ∃ (DΨ : Vec d → Vec d) (D2Ψ : Fin d → Vec d → Vec d),
      IsW2p Set.univ 2 (Ext u) DΨ D2Ψ ∧
      (∀ᵐ x ∂(volume.restrict U), Ext u x = u x ∧ DΨ x = Du x ∧ ∀ k, D2Ψ k x = D2u k x) ∧
      (∀ x, x ∉ originBall d R → Ext u x = 0 ∧ DΨ x = 0 ∧ ∀ k, D2Ψ k x = 0) ∧
      w2pNorm Set.univ 2 (Ext u) DΨ D2Ψ ≤ ENNReal.ofReal C * w2pNorm U 2 u Du D2u

/-- **Proposition B.14, the case `W^{2,2} = H²` on bounded Lipschitz domains** (the printed class
of domains). It implies `proposition_B_14_H2_statement`, since bounded convex and `C^{1,1}` domains
are Lipschitz (`isLipschitzDomain_of_isConvexOrC11Domain`). The other differences with the print
are those of `proposition_B_14_H2_statement`. -/
def proposition_B_14_H2_lipschitz_statement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ U : Set (Vec d), Bornology.IsBounded U → IsLipschitzDomain U →
  ∃ (R C : ℝ) (Ext : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)), 0 ≤ C ∧
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d), IsW2p U 2 u Du D2u →
    ∃ (DΨ : Vec d → Vec d) (D2Ψ : Fin d → Vec d → Vec d),
      IsW2p Set.univ 2 (Ext u) DΨ D2Ψ ∧
      (∀ᵐ x ∂(volume.restrict U), Ext u x = u x ∧ DΨ x = Du x ∧ ∀ k, D2Ψ k x = D2u k x) ∧
      (∀ x, x ∉ originBall d R → Ext u x = 0 ∧ DΨ x = 0 ∧ ∀ k, D2Ψ k x = 0) ∧
      w2pNorm Set.univ 2 (Ext u) DΨ D2Ψ ≤ ENNReal.ofReal C * w2pNorm U 2 u Du D2u

/-- **Proposition B.14, the case `W^{1+α,p}`**, `α ∈ (0, 1)`, `p ∈ (1, ∞)`, on bounded Lipschitz
domains: the case of Remarks 6.6 and 6.12. The norm on `U` is (B.3),
`‖u‖_{W^{1,p}(U)} + ∑_k [∂_k u]_{W^{α,p}(U)}` (`w1pNorm`, `fractionalSeminormOn`); the norm on
`ℝ^d` is `sobolevOnePlusNorm`. Not needed by the proofs of the book's numbered results (the
remarks only explain the hypothesis `u ∈ W^{1+α,p}(ℝ^d)`); stated to show that this case can be
written with the library's definitions. The differences with the print are those of
`proposition_B_14_H2_statement`, without the vanishing outside a ball. -/
def proposition_B_14_onePlus_statement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (α : ℝ) (p : ℝ≥0∞), 0 < α → α < 1 → 1 < p → p ≠ ⊤ →
  ∀ U : Set (Vec d), Bornology.IsBounded U → IsLipschitzDomain U →
  ∃ (C : ℝ) (Ext : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)), 0 ≤ C ∧
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), IsW1p U p u Du →
    ∃ DΨ : Vec d → Vec d, IsW1p Set.univ p (Ext u) DΨ ∧
      (∀ᵐ x ∂(volume.restrict U), Ext u x = u x ∧ DΨ x = Du x) ∧
      sobolevOnePlusNorm α p (Ext u) DΨ (fun _ _ => 0) ≤
        ENNReal.ofReal C * (w1pNorm U p u Du +
          ∑ k : Fin d, fractionalSeminormOn α p U (fun x => Du x k))

/-! ## Reductions between the statements -/

/-- The matrix form of Proposition B.18 at `A = 1`, `Λ = 1` is the printed form. -/
theorem proposition_B_18_of_matrix (h : proposition_B_18_matrix_statement) :
    proposition_B_18_statement := by
  intro d hd U hb hU
  obtain ⟨C, hC, hA⟩ := h d hd 1 U hb hU
  refine ⟨C, hC, fun f hf u Du hu hdiv => hA 1 Matrix.transpose_one (fun ξ => ?_) f hf u Du hu ?_⟩
  · have e : dot ξ ((1 : Mat d).mulVec ξ) = euclideanSq ξ := by
      rw [Matrix.one_mulVec]
      rfl
    rw [e, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · simpa only [Matrix.one_mulVec] using hdiv

/-- The `H²` extension on bounded Lipschitz domains gives it on bounded convex or `C^{1,1}`
domains. -/
theorem proposition_B_14_H2_of_lipschitz (h : proposition_B_14_H2_lipschitz_statement) :
    proposition_B_14_H2_statement :=
  fun d hd U hb hU => h d hd U hb (isLipschitzDomain_of_isConvexOrC11Domain hb hU)

/-! ## The consumer -/

/-- **The regularity (6.78) of the dual problem on bounded convex or `C^{1,1}` domains**: the
hypothesis of `proposition_6_19_of_dual_regularity` and `theorem_6_17_of_dual_regularity`. It
follows from `proposition_B_18_matrix_statement`, `proposition_B_14_H2_statement` (whose `Ext ψ` and
its weak derivatives vanish outside a ball) and the fractional embedding `H¹ ⊆ W^{3/4, p₁}` for
functions vanishing outside a ball, applied to `Ext ψ` and to each `∂_k Ext ψ`. It is stated for
`d ≥ 2`, so it is used through those two theorems (with `isLipschitzDomain_of_isConvexOrC11Domain`),
not through their `_convexOrC11` corollaries, whose hypothesis has no `2 ≤ d`. -/
def dual_regularity_convexOrC11_statement : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (Λ : ℝ) (U : Set (Vec d)), Bornology.IsBounded U →
    IsConvexOrC11Domain U → ∃ C₀ : ℝ, DualRegularity U Λ C₀

end QSH
