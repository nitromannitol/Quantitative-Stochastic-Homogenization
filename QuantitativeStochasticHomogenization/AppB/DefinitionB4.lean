import QuantitativeStochasticHomogenization.AppB.DefinitionB3
import PDEFoundation.Sobolev.W1p.ZeroBoundary

/-!
# Definition B.4: the negative Sobolev spaces `W^{-α,p}(U)`

Armstrong–Kuusi–Mourrat, Definition B.4, pp. 466–467 (verbatim, up to the extraction of the
formulas):

"Definition B.4 (Sobolev space W^{-α,p}(U)) Let α > 0, p ∈ [1, ∞], and let p' be the conjugate
exponent of p, that is, p' = p/(p−1) ∈ [1, ∞]. For every distribution u, we define
  ‖u‖_{W^{-α,p}(U)} := sup { ∫_U u v : v ∈ C_c^∞(U), ‖v‖_{W^{α,p'}(U)} ⩽ 1 },   (B.4)
where we abuse the notation slightly and denote by (u, v) ↦ ∫_U uv the canonical duality
pairing. The Sobolev space W^{-α,p}(U) is the space of distributions for which this norm is
finite. Equipped with this norm, it is a Banach space."

Reading choices (one per line; the notes file repeats them with reasons):
* R1. `‖v‖_{W^{α,p'}(U)}` is the frozen norm of Definition B.3 for every `α > 0`: (B.1) as
  `wkpNorm` when `α ∈ ℕ`, (B.3) as `fractionalSobolevNormOn ⌊α⌋ (α − ⌊α⌋)` otherwise
  (`sobolevTestNormOn`), of the family `l ↦ ∂_l v` of classical derivatives along lists.
* R2. `p' = p.conjExponent` (`ENNReal.conjExponent`, `1 + (p − 1)⁻¹`): `1' = ∞`, `∞' = 1`.
* R3. A distribution is a linear functional on the tests of `U` (`PDE.WeakTestFunction U`), as
  in Theorem C.7; no continuity is required (the norm itself decides membership).
* R4. "sup ∫_U uv" is read as the supremum of `|⟨u, v⟩|` (the test set is symmetric).
* R5. Unnormalized, as printed in (B.4): the pairing `∫_U`, not `⨍_U`, and the norm (B.3), not
  the rescaled norm; the normalized norm of (0.29) is not defined here.
* R6. The function form `negativeSobolevNormOnFun` pairs by `∫ x in U, u x * v x`; it is meant
  for `u ∈ L¹_loc(U)`, where it is the norm of the functional of `u`
  (`negativeSobolevNormOn_eq_fun_statement`).
* R7. "Banach space" is not stated in this piece.

This file holds the definitions and the statements that need no further import (the pairing
functional, the agreement of the two forms, the scaling law from `B₁` to `B_R`); the agreement
statements with the variants of Appendices C-D and Chapter 3 are in
`AppB/DefinitionB4Agreement.lean`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Part 1: the definition -/

/-- **The norm of `W^{α,q}(U)` of a test function, every order `α`** (Definition B.3, frozen):
(B.1) `wkpNorm U q α` if `α ∈ ℕ`, and (B.3) `fractionalSobolevNormOn ⌊α⌋ (α − ⌊α⌋) q U`
otherwise, of the family `l ↦ ∂_l g` of classical derivatives along lists of coordinates. -/
def sobolevTestNormOn (α : ℝ) (q : ℝ≥0∞) (U : Set (Vec d)) (g : Vec d → ℝ) : ℝ≥0∞ :=
  if α = (⌊α⌋₊ : ℝ) then wkpNorm U q ⌊α⌋₊ (fun l => listDerivative l g)
  else fractionalSobolevNormOn ⌊α⌋₊ (α - ⌊α⌋₊) q U (fun l => listDerivative l g)

/-- **The norm (B.4) of `W^{-α,p}(U)`** (p. 467) of a distribution `h` on `U`: the supremum
of `|h g|` over the tests `g` of `U` with `‖g‖_{W^{α,p'}(U)} ≤ 1`, `p' = p.conjExponent`. -/
def negativeSobolevNormOn (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d))
    (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ) : ℝ≥0∞ :=
  ⨆ g : {g : PDE.WeakTestFunction U // sobolevTestNormOn α p.conjExponent U g.toFun ≤ 1},
    ENNReal.ofReal |h g.1|

/-- `h ∈ W^{-α,p}(U)`: the norm (B.4) is finite (p. 467). -/
def IsWnegαp (U : Set (Vec d)) (p : ℝ≥0∞) (α : ℝ) (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ) :
    Prop :=
  negativeSobolevNormOn α p U h < ⊤

/-- **The norm (B.4) of a function `u`** (for `u ∈ L¹_loc(U)`): the supremum of `|∫_U u g|`
over `g ∈ C_c^∞(U)` with `‖g‖_{W^{α,p'}(U)} ≤ 1`, `p' = p.conjExponent`. -/
def negativeSobolevNormOnFun (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d)) (u : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ g : {g : Vec d → ℝ // IsSpatialTest U g ∧ sobolevTestNormOn α p.conjExponent U g ≤ 1},
    ENNReal.ofReal |∫ x in U, u x * g.1 x|

/-! ## Statements needing no further import (no proofs) -/

/-- The functional of `u ∈ L¹_loc(U)`, `g ↦ ∫_U u g`, exists on an open `U`. -/
def pairingFunctional_exists_statement (d : ℕ) : Prop :=
  ∀ (U : Set (Vec d)), IsOpen U → ∀ u : Vec d → ℝ, LocallyIntegrableOn u U volume →
    ∃ h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ,
      ∀ g : PDE.WeakTestFunction U, h g = ∫ x in U, u x * g.toFun x

/-- The functional form and the function form agree when `h` is the pairing with `u`. -/
def negativeSobolevNormOn_eq_fun_statement (d : ℕ) : Prop :=
  ∀ (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d)) (u : Vec d → ℝ)
    (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ),
    (∀ g : PDE.WeakTestFunction U, h g = ∫ x in U, u x * g.toFun x) →
      negativeSobolevNormOn α p U h = negativeSobolevNormOnFun α p U u

/-- **Scaling from `B₁` to `B_R`**, `R ≥ 1`, for `u_R = u(R ·)`:
`R^{d/p} ‖u_R‖_{W^{-α,p}(B₁)} ≤ ‖u‖_{W^{-α,p}(B_R)} ≤ R^{α + d/p} ‖u_R‖_{W^{-α,p}(B₁)}`
(`d/p = 0` at `p = ∞`). The norm (B.3) is not homogeneous, hence two powers.
The statement only: proved as `negativeSobolevNormOnFun_scaling` in
`AppB/DefinitionB4Scaling.lean`. -/
def negativeSobolevNormOnFun_scaling_statement (d : ℕ) : Prop :=
  ∀ (α : ℝ), 0 < α → ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (R : ℝ), 1 ≤ R → ∀ u : Vec d → ℝ,
    ENNReal.ofReal (R ^ ((d : ℝ) / p.toReal)) *
        negativeSobolevNormOnFun α p (originBall d 1) (fun y => u (R • y)) ≤
      negativeSobolevNormOnFun α p (originBall d R) u ∧
    negativeSobolevNormOnFun α p (originBall d R) u ≤
      ENNReal.ofReal (R ^ (α + (d : ℝ) / p.toReal)) *
        negativeSobolevNormOnFun α p (originBall d 1) (fun y => u (R • y))

/-! ## Proofs -/

/-- `u g` is integrable on `U` for `u ∈ L¹_loc(U)` and a test `g` of `U`. -/
theorem integrableOn_mul_weakTestFunction {U : Set (Vec d)} {u : Vec d → ℝ}
    (hu : LocallyIntegrableOn u U volume) (g : PDE.WeakTestFunction U) :
    IntegrableOn (fun x => u x * g.toFun x) U volume := by
  have hK : IntegrableOn (fun x => u x * g.toFun x) (tsupport g.toFun) volume :=
    (hu.integrableOn_compact_subset g.tsupport_subset g.hasCompactSupport).mul_continuousOn
      g.contDiff.continuous.continuousOn g.hasCompactSupport
  refine ((integrableOn_iff_integrable_of_support_subset ?_).1 hK).integrableOn
  exact (Function.support_mul_subset_right _ _).trans (subset_tsupport _)

/-- The functional `g ↦ ∫_U u g` of `u ∈ L¹_loc(U)`. -/
theorem pairingFunctional_exists : pairingFunctional_exists_statement d := by
  intro U _ u hu
  refine ⟨{ toFun := fun g => ∫ x in U, u x * g.toFun x
            map_add' := fun g g' => ?_
            map_smul' := fun c g => ?_ }, fun g => rfl⟩
  · simp only [PDE.WeakTestFunction.add_toFun, mul_add]
    exact integral_add (integrableOn_mul_weakTestFunction hu g)
      (integrableOn_mul_weakTestFunction hu g')
  · simp only [PDE.WeakTestFunction.smul_toFun, RingHom.id_apply, smul_eq_mul,
      mul_left_comm _ c]
    exact integral_const_mul c _

/-- The functional form and the function form of the norm (B.4) agree. -/
theorem negativeSobolevNormOn_eq_fun : negativeSobolevNormOn_eq_fun_statement d := by
  intro α p U u h hh
  apply le_antisymm
  · refine iSup_le fun g => ?_
    rw [hh]
    exact le_iSup_of_le (⟨g.1.toFun, ⟨g.1.contDiff, g.1.hasCompactSupport,
      g.1.tsupport_subset⟩, g.2⟩ : {g : Vec d → ℝ // IsSpatialTest U g ∧
        sobolevTestNormOn α p.conjExponent U g ≤ 1}) le_rfl
  · refine iSup_le fun g => ?_
    let g' : PDE.WeakTestFunction U := ⟨g.1, g.2.1.1, g.2.1.2.1, g.2.1.2.2⟩
    refine le_iSup_of_le (⟨g', g.2.2⟩ : {g : PDE.WeakTestFunction U //
      sobolevTestNormOn α p.conjExponent U g.toFun ≤ 1}) ?_
    rw [hh]

end QSH
