import QuantitativeStochasticHomogenization.AppB.SobolevSpacesK
import QuantitativeStochasticHomogenization.AppB.H2Statements

/-!
# Definition B.3: the fractional Sobolev spaces `W^{k+α,p}(U)`

Armstrong–Kuusi–Mourrat, Definition B.3, AKM 28266-28283 and 28320-28324 (verbatim, up to the
extraction of the formulas):

"Definition B.3 (Sobolev space W^{α,p}(U)) Let α ∈ (0, 1) and p ∈ [1, ∞]. The fractional Sobolev
W^{α,p}(U) seminorm is defined, for p < ∞, as
  [v]^p_{W^{α,p}(U)} := (1 − α) ∫_U ∫_U |v(x) − v(y)|^p / |x − y|^{d+αp} dx dy   (B.2)
and, for p = ∞,
  [v]_{W^{α,∞}(U)} := ess sup_{x,y∈U} |v(x) − v(y)| / |x − y|^α.
For each k ∈ ℕ, we define the Sobolev space W^{k+α,p}(U) by
  W^{k+α,p}(U) := { v ∈ W^{k,p}(U) : ‖∇^k v‖_{W^{α,p}(U)} < ∞ },
with the norm
  ‖v‖_{W^{k+α,p}(U)} := ‖v‖_{W^{k,p}(U)} + Σ_{|β|=k} [∂^β v]_{W^{α,p}(U)}.   (B.3)
For |U| < ∞, we also define the rescaled norm
  ‖v‖_{W̲^{k+α,p}(U)} := Σ_{0⩽|β|⩽k} |U|^{(|β|−k−α)/d} ‖∂^β v‖_{L̲^p(U)}
                        + Σ_{|β|=k} |U|^{−1/p} [∂^β v]_{W^{α,p}(U)}.
[...]
We denote by W^{α,p}_0(U) the closure of C_c^∞(U) with respect to ‖·‖_{W^{α,p}(U)}.
We denote by W^{α,p}_loc(U) the vector space of measurable functions on U which belong to
W^{α,p}(V) for every bounded open set V with V̄ ⊆ U."

Reading choices (one per line):
* R1. The seminorm (B.2) and its `p = ∞` form are the library's `fractionalSeminormOn α p U`
  (Ch06/Sec02/Statements.lean), unchanged (the factor `1 − α` only for `p < ∞`, as printed).
* R2. As in Definition B.2 (`IsWkp`, `wkpNorm`), a function is given with its weak derivatives
  `g l` along lists `l` of coordinates, and the sums over multi-indices `β` are sums over lists
  (each `β` counted `|β|!/β!` times: an equivalent norm up to `C(k, d)`).
* R3. `k ∈ ℕ₀` (the book's ℕ starts at 1, AKM 927): `k = 0` gives `W^{α,p}(U)` itself, with
  `W^{0,p}(U) = L^p(U)`; Proposition B.11 (ii) and B.13 use `W^{α,p}(U)`, `α ∈ (0, 1)`.
* R4. "‖∇^k v‖_{W^{α,p}(U)} < ∞" is read as `[∂^β v]_{W^{α,p}(U)} < ∞` for every `|β| = k`
  (the `L^p` part is already in `v ∈ W^{k,p}(U)`).
* R5. Rescaled norm: `‖·‖_{L̲^p(U)}` is the normalized norm `PDE.eLpMeanNormOn` (as in
  `wkpNormRescaled`); the seminorm term keeps the unnormalized `[·]` with the printed factor
  `|U|^{−1/p}`, `−1/p` computed as `−1/p.toReal` (so the factor is `1` at `p = ∞`).
* R6. `W^{α,p}_0(U)` is written for every order `k + α` (the print writes `α`, after "for every
  α ∈ (0, ∞)" two lines above), as `IsW0kp` with the norm (B.3).
* R7. `W^{α,p}_loc(U)`: the family `g` is in `W^{k+α,p}(V)` for every bounded open `V` with
  `closure V ⊆ U`, as printed (Definition B.2's `IsWkpLoc` uses compact `V` instead, as printed
  there).
* R8. `α` is not restricted in the definitions (the print fixes `α ∈ (0, 1)`); the statements that
  use them assume it.

Checked readings (statement check qa-b3d):
* R5's normalization is forced by the print: `|U|^{(|β|−k−α)/d} ‖∂^β v‖_{L̲^p}` and
  `|U|^{−1/p}[∂^β v]_{W^{α,p}}` both scale like `length^{−α} · v` only with the normalized `L̲^p`
  and the unnormalized seminorm.
* R7 and Definition B.2's `IsWkpLoc` keep the two printed localizations as printed; for open `U`
  they give the same space in the integer case.
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The norm (B.3) of `W^{k+α,p}(U)`**: `‖v‖_{W^{k,p}(U)} + Σ_{|l| = k} [g l]_{W^{α,p}(U)}`
for `v = g []` given with its weak derivatives `g l` along lists of coordinates. -/
def fractionalSobolevNormOn (k : ℕ) (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d))
    (g : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  wkpNorm U p k g + ∑ w : Fin k → Fin d, fractionalSeminormOn α p U (g (List.ofFn w))

/-- **The rescaled norm of `W^{k+α,p}(U)`**, `|U| < ∞`:
`Σ_{|l| ≤ k} |U|^{(|l|−k−α)/d} ‖g l‖_{L̲^p(U)} + Σ_{|l| = k} |U|^{−1/p} [g l]_{W^{α,p}(U)}`. -/
def fractionalSobolevNormOnRescaled (k : ℕ) (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d))
    (g : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d,
      volume U ^ (((j : ℝ) - k - α) / d) * PDE.eLpMeanNormOn U p (g (List.ofFn w))) +
    ∑ w : Fin k → Fin d, volume U ^ (-1 / p.toReal) * fractionalSeminormOn α p U (g (List.ofFn w))

/-- `v ∈ W^{k+α,p}(U)` with its weak derivatives `g l`, `|l| ≤ k`: `v ∈ W^{k,p}(U)` and
`[g l]_{W^{α,p}(U)} < ∞` for `|l| = k`. -/
def IsWkαp (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ) (α : ℝ) (v : Vec d → ℝ)
    (g : List (Fin d) → Vec d → ℝ) : Prop :=
  IsWkp U p k v g ∧ ∀ w : Fin k → Fin d, fractionalSeminormOn α p U (g (List.ofFn w)) < ⊤

/-- `v ∈ W^{k+α,p}_0(U)`: the closure of `C_c^∞(U)` in the norm (B.3). -/
def IsW0αp (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ) (α : ℝ) (v : Vec d → ℝ)
    (g : List (Fin d) → Vec d → ℝ) : Prop :=
  IsWkαp U p k α v g ∧ ∃ φ : ℕ → Vec d → ℝ, (∀ n, IsSpatialTest U (φ n)) ∧
    Tendsto (fun n => fractionalSobolevNormOn k α p U
      (fun l x => listDerivative l (φ n) x - g l x)) atTop (𝓝 0)

/-- `v ∈ W^{k+α,p}_loc(U)`: `v ∈ W^{k+α,p}(V)` for every bounded open `V` with `V̄ ⊆ U`. -/
def IsWαpLoc (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ) (α : ℝ) (v : Vec d → ℝ)
    (g : List (Fin d) → Vec d → ℝ) : Prop :=
  ∀ V : Set (Vec d), IsOpen V → Bornology.IsBounded V → closure V ⊆ U → IsWkαp V p k α v g

/-! ## The norm of `proposition_B_14_onePlus_statement`

`fractionalSobolevNormOn 1 α p U` is the hand-written norm of `proposition_B_14_onePlus_statement`
(AppB/H2Statements.lean), `w1pNorm U p u Du + ∑ k, fractionalSeminormOn α p U (fun x => Du x k)`,
for the family `g [] = u`, `g [i] = (Du · i)`. The exact Lean goal, proved here: -/

/-- The family of `u` and its weak gradient `Du`, as lists of coordinates. -/
def gradFamily (u : Vec d → ℝ) (Du : Vec d → Vec d) : List (Fin d) → Vec d → ℝ
  | [] => u
  | [i] => fun x => Du x i
  | _ => 0

example (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d)) (u : Vec d → ℝ) (Du : Vec d → Vec d) :
    fractionalSobolevNormOn 1 α p U (gradFamily u Du) =
      w1pNorm U p u Du + ∑ k : Fin d, fractionalSeminormOn α p U (fun x => Du x k) := by
  rw [fractionalSobolevNormOn, wkpNorm_one]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun w => by
    simp [List.ofFn_succ, gradFamily]

end QSH
