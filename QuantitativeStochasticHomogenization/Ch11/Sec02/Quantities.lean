import QuantitativeStochasticHomogenization.Ch11.Sec01.Lagrangian
import QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev

/-!
# The subadditive quantities `μ` and `μ*` of Chapter 11

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.2, (11.16)–(11.18). For a Lagrangian `L ∈ Ω`, a set `U ⊆ ℝᵈ` and `p, q ∈ ℝᵈ`:

* `Lagrangian.mu L U p = μ(U, p)`, the infimum (11.16) of `⨍_U L(∇u, ·)` over `u ∈ ℓ_p + H¹₀(U)`,
  where `ℓ_p(x) = p·x`; a competitor is `u = ℓ_p + u₀` with `u₀ ∈ H¹₀(U)` of weak gradient `g`,
  so that `∇u = p + g`.
* `Lagrangian.muStar L U q = μ*(U, q)`, the supremum (11.17) of `⨍_U (-L(∇u, ·) + q·∇u)` over
  `u ∈ H¹(U)`.
* `Lagrangian.IsMinimizer L U p v g`: `v = v(·, U, p)`, a minimizing element of `ℓ_p + H¹₀(U)` in
  (11.16), with weak gradient `g`.
* `Lagrangian.IsMaximizer L U q u g`: `u = u(·, U, q)`, a maximizing element of `H¹(U)` in
  (11.17), with weak gradient `g`.
* `Lagrangian.dualityDefect L U p q = J(U, p, q) = μ(U, p) + μ*(U, q) - p·q`.

The book takes `U` a bounded Lipschitz domain; the definitions are meaningful for bounded `U` of
positive measure, where the averages are averages of integrable functions and the infimum and the
supremum are taken over nonempty sets bounded below and above, by (11.11).
-/

open MeasureTheory

noncomputable section

namespace QSH

namespace Lagrangian

variable {d : ℕ} {Λ K : ℝ}

/-- **The subadditive quantity `μ(U, p)`**, (11.16): the infimum of `⨍_U L(∇u, ·)` over
`u ∈ ℓ_p + H¹₀(U)`, written `u = ℓ_p + u₀` with `u₀ ∈ H¹₀(U)` of weak gradient `g`. -/
def mu (L : Lagrangian d Λ K) (U : Set (Vec d)) (p : Vec d) : ℝ :=
  sInf {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g ∧
    E = ⨍ x in U, L.toFun (p + g x) x ∂volume}

/-- **The dual subadditive quantity `μ*(U, q)`**, (11.17): the supremum of
`⨍_U (-L(∇u, ·) + q·∇u)` over `u ∈ H¹(U)`. -/
def muStar (L : Lagrangian d Λ K) (U : Set (Vec d)) (q : Vec d) : ℝ :=
  sSup {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 U u g ∧
    E = ⨍ x in U, (-L.toFun (g x) x + dot q (g x)) ∂volume}

/-- `v = v(·, U, p)`: `v ∈ ℓ_p + H¹₀(U)`, with weak gradient `g`, attains the infimum (11.16). -/
def IsMinimizer (L : Lagrangian d Λ K) (U : Set (Vec d)) (p : Vec d) (v : Vec d → ℝ)
    (g : Vec d → Vec d) : Prop :=
  H01 U (fun x => v x - dot p x) (fun x => g x - p) ∧
    ⨍ x in U, L.toFun (g x) x ∂volume = L.mu U p

/-- `u = u(·, U, q)`: `u ∈ H¹(U)`, with weak gradient `g`, attains the supremum (11.17). -/
def IsMaximizer (L : Lagrangian d Λ K) (U : Set (Vec d)) (q : Vec d) (u : Vec d → ℝ)
    (g : Vec d → Vec d) : Prop :=
  H1 U u g ∧ ⨍ x in U, (-L.toFun (g x) x + dot q (g x)) ∂volume = L.muStar U q

/-- **The quantity `J(U, p, q) = μ(U, p) + μ*(U, q) - p·q`** of Section 11.2, nonnegative by
(11.18). -/
def dualityDefect (L : Lagrangian d Λ K) (U : Set (Vec d)) (p q : Vec d) : ℝ :=
  L.mu U p + L.muStar U q - dot p q

end Lagrangian

end QSH
