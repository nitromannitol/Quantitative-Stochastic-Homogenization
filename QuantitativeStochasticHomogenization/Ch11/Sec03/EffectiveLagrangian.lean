import QuantitativeStochasticHomogenization.Ch11.Sec02.Quantities

/-!
# The effective Lagrangian of Chapter 11

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, the definitions (11.32), (11.39), (11.40) and (11.42) used in Section 11.3. For a law
`P` on the Lagrangians:

* `tau P n p = τₙ(p) = E[μ(□ₙ, p)] - E[μ(□ₙ₊₁, p)]` and `tauStar P n q = τₙ*(q)`, (11.42);
* `coarseLagrangian P U = L̄_U`, the Legendre–Fenchel transform of `q ↦ E[μ*(U, q)]`, (11.32);
* `effLagrangian P = L̄`, the limit of `E[μ(□ₙ, ·)]`, (11.39);
* `effLagrangianDual P = L̄*`, the convex dual of `L̄`, (11.40).

Expectations are `∫ L, … ∂P`; the integrands are measurable by `measurable_mu` and its dual
analogue.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- **The increment `τ_n(p)`**, (11.42): `E[μ(□_n, p)] - E[μ(□_{n+1}, p)]`.  It is nonnegative by
subadditivity and stationarity. -/
def tau (P : Measure (Lagrangian d Λ K)) (n : ℕ) (p : Vec d) : ℝ :=
  ∫ L, L.mu (triadicCube d n) p ∂P - ∫ L, L.mu (triadicCube d (n + 1)) p ∂P

/-- **The increment `τ*_n(q)`**, (11.42): `E[μ*(□_n, q)] - E[μ*(□_{n+1}, q)]`. -/
def tauStar (P : Measure (Lagrangian d Λ K)) (n : ℕ) (q : Vec d) : ℝ :=
  ∫ L, L.muStar (triadicCube d n) q ∂P - ∫ L, L.muStar (triadicCube d (n + 1)) q ∂P

/-- **The coarsened Lagrangian `L̄_U`**, (11.32): the Legendre–Fenchel transform
`p ↦ sup_{q ∈ ℝᵈ} (p·q - E[μ*(U, q)])` of the deterministic function `q ↦ E[μ*(U, q)]`.  The
supremum is a real `⨆`; the function `q ↦ p·q - E[μ*(U, q)]` is bounded above, by the uniform
convexity (11.20), so no junk value `sSup ∅` or `sSup` of an unbounded set occurs. -/
def coarseLagrangian (P : Measure (Lagrangian d Λ K)) (U : Set (Vec d)) (p : Vec d) : ℝ :=
  ⨆ q : Vec d, dot p q - ∫ L, L.muStar U q ∂P

/-- **The effective Lagrangian `L̄`**, (11.39): `L̄(p) = lim_{n → ∞} E[μ(□_n, p)]`.  The sequence
`n ↦ E[μ(□_n, p)]` is nonincreasing (subadditivity (11.21) and stationarity) and bounded below by
(11.11), hence convergent; `limUnder atTop` is then the book's limit, with no junk
value. -/
def effLagrangian (P : Measure (Lagrangian d Λ K)) (p : Vec d) : ℝ :=
  limUnder atTop fun n : ℕ => ∫ L, L.mu (triadicCube d n) p ∂P

/-- **The convex dual `L̄*` of `L̄`**, (11.40): `L̄*(q) = sup_{p ∈ ℝᵈ} (p·q - L̄(p))`.  The
supremum is a real `⨆`, finite since `L̄` is uniformly convex (the lower midpoint bound `¼|p₁ - p₂|²` of
(11.19) passes to the limit, so `L̄(p) ≥ L̄(0) + D L̄(0)·p + ¼|p|²`). -/
def effLagrangianDual (P : Measure (Lagrangian d Λ K)) (q : Vec d) : ℝ :=
  ⨆ p : Vec d, dot p q - effLagrangian P p

end QSH
