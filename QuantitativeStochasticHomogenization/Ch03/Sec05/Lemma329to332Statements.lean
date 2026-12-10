import QuantitativeStochasticHomogenization.Ch07.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch11.Sec04.EffectiveFlux
import QuantitativeStochasticHomogenization.Ch04.Sec01.BaseExponent
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext

/-!
# Statements of Lemmas 3.29, 3.31, 3.32 (proof of Theorem 3.26)

Consistent with the approved `theorem_3_26_statement` (qa-272, with `Bornology.IsBounded U`,
E-3.26-bounded) and the approved `lemma_3_30` (qa-257: constant `A` with
`HomogenizedMatrixBounds A Λ`, boundary data through the zero extension).
Common conventions (as in `theorem_3_26_statement`): `U` a bounded `IsCkAlphaDomain 1 γ U` with
`0 ∈ frontier U`; `u ∈ H¹(B ∩ U)` with its gradient (`H1`); the equation as `HasWeakDivergence`;
`u = g on B ∩ ∂U` as `VanishesOnFrontierWithin B U (u - g) (G - ∇g)`; `g : ℝ^d → ℝ` of class `C¹`
(an extension of the boundary data); `L̲²` norms are `scalarRms`; the `g`-seminorms are
`ℝ≥0∞`-valued (`holderSeminorm`, the sup of `|∇g|`), so the inequalities are in `ℝ≥0∞`.
Errata (approved 23:36Z): E1 = E-3.29-gnorm, E2 = E-3.31-bc; E3 readings only.

## Lemma 3.29 (AKM 7437-7456)
  "Lemma 3.29 Let γ ∈ (0, 1] and R > 0. Suppose that U is a C^{1,γ}-domain with 0 ∈ ∂U and
   g ∈ C^{1,γ}(∂B_R ∩ U). Let u solve
     −∇·(a∇u) = 0 in B_R ∩ U, u = g on B_R ∩ ∂U.                                          (3.118)
   Then there exists a constant C(γ, U, d, Λ) < ∞ such that, for every θ ∈ (0, 1/8],
     inf_{p∈L_g} ‖u − p‖_{L̲²(B_{θR}∩U)} ⩽ Cθ² inf_{p∈L_g} ‖u − p‖_{L̲²(B_R∩U)}
        + Cθ^{−d/2} R^γ (‖u − g‖_{L̲²(B_R∩U)} + R [∇g]_{C^{0,γ}(∂B_R∩U)}),                 (3.119)
   where
     ĝ(x) := g(0) + ∇_T g(0)·x and L_g := {ĝ(x) + q·x : q ∈ ℝ^d}.                         (3.120)
   Above ∇_T g(0) stands for the tangential gradient of g."
Reading choices:
1. `a` is a constant matrix `A` (the classical estimate (3.117) is for "a-harmonic" functions;
   the proof applies Lemma 3.30 to w̃ solving (3.130) with `a`, and (3.126) compares the variable
   `b` with `a`): `HomogenizedMatrixBounds A Λ` and `Aᵀ = A` (symmetric as ā; the flattened
   coefficient b is then symmetric; users take A = ā = `homogenizedMatrix P`).
2. `L_g = {g(0) + q·x : q ∈ ℝ^d}`: since q ranges over ℝ^d, adding ∇_T g(0)·x does not change
   the set; the infimum is `⨅ q : Vec d` of `‖u − (g(0) + q·x)‖`. ∇_T g(0) does not appear.
3. "g ∈ C^{1,γ}(∂B_R ∩ U)" and "[∇g]_{C^{0,γ}(∂B_R∩U)}": read as on `B_R ∩ U` (E1); g is `C¹`
   on ℝ^d (as Theorem 3.26).
4. `C = C(γ, U, d, Λ)` before `A`, `R`, `θ` and the data; `R > 0` arbitrary as printed;
   θ ∈ (0, 1/8].
5. Scope: the factor `Cθ^{−d/2} R^γ` multiplies the bracket `(‖u − g‖ + R[∇g])` only.

## Lemma 3.31 (AKM 7650-7671)
  "Lemma 3.31 (Harmonic approximation, boundary version) Fix s ∈ (0, d). Suppose γ ∈ (0, 1]
   and U is a C^{1,γ} domain with 0 ∈ ∂U. There exist constants α(d, Λ) > 0,
   C(s, γ, U, d, Λ) < ∞, and a random variable X_s : Ω → [1, ∞] satisfying
     X_s = O_s(C)                                                                          (3.134)
   such that the following holds: for every ε ∈ (0, 1), R ⩾ X_s and u ∈ H¹(B_{εR} ∩ U)
   satisfying
     −∇·(a(x/ε)∇u) = 0 in B_{εR} ∩ U,                                                      (3.135)
   there exists a solution ū ∈ H¹(B_{εR/2} ∩ U) satisfying −∇·(ā∇ū) = 0 in B_{εR/2} ∩ U,
   ū = u on B_{εR/2} ∩ ∂U, and
     ‖u − ū‖_{L̲²(B_{εR/2}∩U)}
        ⩽ C R^{−α(d−s)} (‖u − g(0)‖_{L̲²(B_{εR}∩U)} + εR ‖∇g‖_{L^∞(B_{εR}∩∂U)})."          (3.136)
Reading choices:
1. (3.136) uses `g`, which (3.135) does not introduce: the hypothesis `u = g on B_{εR} ∩ ∂U` is
   added (E2), as in (3.113) of Theorem 3.26 and (3.137) of Lemma 3.32, which this lemma feeds.
2. The second operator is `ā = homogenizedMatrix P` (overbar lost: "−∇·(a∇u)").
3. `α = α(d, Λ)` is chosen before `s, γ, U` (as `proposition_3_2`); `C = C(s, γ, U, d, Λ)` before
   `P`; `X` real, `≥ 1`, the conclusion for P-a.e. `a` (as `theorem_3_3`); `Λ > 1`; ε ∈ (0, 1)
   open as printed.
4. `ū = u on B_{εR/2} ∩ ∂U`: `VanishesOnFrontierWithin (ball 0 (εR/2)) U (ū − u) (Ḡ − G)`;
   nothing on ∂B_{εR/2} ∩ U.
5. `‖∇g‖_{L^∞(B_{εR}∩∂U)}` as printed: the sup of `|∇g|` over `B_{εR} ∩ frontier U`.
6. Scope: `C R^{−α(d−s)}` multiplies the whole bracket.

## Lemma 3.32 (AKM 7690-7711)
  "Lemma 3.32 Fix α ∈ (0, 1], K ⩾ 1 and X ⩾ 1. Suppose that γ > 0 and U is a C^{1,γ} domain
   with 0 ∈ ∂U. Also fix g ∈ C^{1,γ}(U). Let ε ∈ (0, 1), R ⩾ 2εX and u ∈ L²(B_R) have the
   property that, for every r ∈ [Xε, R/2], there exists w ∈ H¹(B_r) which is a weak solution of
     −∇·(a∇w_r) = 0 in B_r ∩ U, w_r = g on B_r ∩ ∂U,                                       (3.137)
   satisfying
     ‖u − w_r‖_{L̲²(B_{r/2}∩U)}
        ⩽ K (ε/r)^α (‖u − g(0)‖_{L̲²(B_r∩U)} + r ‖∇g‖_{L^∞(B_r∩∂U)}).                      (3.138)
   Then there exists C(α, K, U, d, Λ) < ∞ such that, for every r ∈ [εX, R],
     (1/r)‖u − g(0)‖_{L̲²(B_r∩U)} ⩽ (C/R)‖u − g(0)‖_{L̲²(B_R∩U)}
        + C R^γ [∇g]_{C^{0,γ}(∂B_R∩U)} + C ‖∇g‖_{L^∞(∂B_R∩U)}."                           (3.139)
Reading choices:
1. `a` is a constant symmetric `A` with `HomogenizedMatrixBounds A Λ` (the w_r are the
   ā-harmonic approximations of Lemma 3.31; the proof applies (3.119) to w_r), as reading 1 of
   Lemma 3.29.
2. `w ∈ H¹(B_r)` read as `w_r ∈ H¹(B_r ∩ U)` (the equation and (3.138) live in `B_r ∩ U`);
   `u ∈ L²(B_R)` as `u ∈ L²(B_R ∩ U)` (only `B_r ∩ U` norms of `u` appear).
3. `γ ∈ (0, 1]` (printed "γ > 0"; Theorem 3.26 and Lemma 3.29 have γ ∈ (0, 1]); g `C¹` on ℝ^d.
4. (3.139)'s seminorms on `∂B_R ∩ U` read as on `B_R ∩ U`, as (3.114) which this lemma proves
   (E1).
5. `C = C(α, K, U, d, Λ)` before `A`, `X`, `ε`, `R`, `g`, `u` (printed "Fix α, K, X": C may not
   depend on X); γ enters through U.
6. Scope: (3.138)'s factor `K(ε/r)^α` multiplies the whole bracket; (3.139) has three terms each
   with its own `C`.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace QSH

/-- **Lemma 3.29** (3.119).

ROUTE DEVIATION (erratum E-3.29-gnorm, approved 2026-12-09T23:36Z): the print takes the norms of
`g` on `∂B_R ∩ U`; (3.119) fails there, so they are taken on `B_R ∩ U`, as in (3.114). -/
def lemma_3_29_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 ≤ Λ → 0 < γ → γ ≤ 1 →
    IsCkAlphaDomain 1 γ U → Bornology.IsBounded U → (0 : Vec d) ∈ frontier U →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ R : ℝ, 0 < R → ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
      H1 (ball 0 R ∩ U) u G →
      HasWeakDivergence (ball 0 R ∩ U) (fun x => A.mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x) (fun x => G x - gradient g x) →
      ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 8 →
        ENNReal.ofReal (⨅ q : Vec d,
            scalarRms volume (ball 0 (θ * R) ∩ U) (fun x => u x - (g 0 + dot q x))) ≤
          ENNReal.ofReal (C * θ ^ 2 * ⨅ q : Vec d,
            scalarRms volume (ball 0 R ∩ U) (fun x => u x - (g 0 + dot q x))) +
          ENNReal.ofReal (C * θ ^ (-(d : ℝ) / 2) * R ^ (γ : ℝ)) *
            (ENNReal.ofReal (scalarRms volume (ball 0 R ∩ U) (fun x => u x - g x)) +
              ENNReal.ofReal R * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g))

/-- **Lemma 3.31** (3.134)-(3.136).

ROUTE DEVIATION (erratum E-3.31-bc, approved 2026-12-09T23:36Z): the print omits the hypothesis
`u = g on B_{εR} ∩ ∂U`, which (3.136) and its Caccioppoli step use; it is added.

ROUTE DEVIATION (erratum E3-31-large, approved 2026-12-10T03:07Z): the print allows every `εR`;
for `U` with disconnected boundary (3.136) fails as `εR → ∞`, so a scale `T(U) > 0` is chosen
with `C` and the conclusion is stated for `εR ≤ T`. -/
def lemma_3_31_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ α : ℝ, 0 < α ∧
  ∀ (s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 0 < s → s < d → 0 < γ → γ ≤ 1 →
    IsCkAlphaDomain 1 γ U → Bornology.IsBounded U → (0 : Vec d) ∈ frontier U →
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R : ℝ, X a ≤ R → ε * R ≤ T →
      ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 (ε * R) ∩ U) u G →
        HasWeakDivergence (ball 0 (ε * R) ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 (ε * R)) U (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∃ (ubar : Vec d → ℝ) (Gbar : Vec d → Vec d),
          H1 (ball 0 (ε * R / 2) ∩ U) ubar Gbar ∧
          HasWeakDivergence (ball 0 (ε * R / 2) ∩ U)
            (fun x => (homogenizedMatrix P).mulVec (Gbar x)) (fun _ => 0) ∧
          VanishesOnFrontierWithin (ball 0 (ε * R / 2)) U (fun x => ubar x - u x)
            (fun x => Gbar x - G x) ∧
          ENNReal.ofReal (scalarRms volume (ball 0 (ε * R / 2) ∩ U) (fun x => u x - ubar x)) ≤
            ENNReal.ofReal (C * R ^ (-(α * (d - s)))) *
              (ENNReal.ofReal (scalarRms volume (ball 0 (ε * R) ∩ U) (fun x => u x - g 0)) +
                ENNReal.ofReal (ε * R) *
                  ⨆ x ∈ ball (0 : Vec d) (ε * R) ∩ frontier U,
                    ENNReal.ofReal (euclideanNorm (gradient g x)))

/-- **Lemma 3.32** (3.137)-(3.139).

ROUTE DEVIATION (erratum E-3.29-gnorm, approved 2026-12-09T23:36Z): the seminorms of `∇g` in
(3.139) are taken on `B_R ∩ U`, as in (3.114), not on `∂B_R ∩ U`.

ROUTE DEVIATION (erratum E3-32-ball, approved 2026-12-10T03:10Z): the print asks for `w_r` on
`B_r ∩ U`, but Lemma 3.31 gives it on `B_{r/2} ∩ U` only; (3.137) is asked on `B_{r/2} ∩ U`, which
is all the proof uses. -/
def lemma_3_32_statement : Prop :=
  ∀ (d : ℕ) (Λ α K : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 ≤ Λ → 0 < α → α ≤ 1 → 1 ≤ K →
    0 < γ → γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U → (0 : Vec d) ∈ frontier U →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ X ε R : ℝ, 1 ≤ X → 0 < ε → ε < 1 → 2 * ε * X ≤ R →
    ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
    ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ U)) →
    (∀ r : ℝ, X * ε ≤ r → r ≤ R / 2 → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ U) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ U) (fun x => A.mulVec (W x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) U (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        ENNReal.ofReal (scalarRms volume (ball 0 (r / 2) ∩ U) (fun x => u x - w x)) ≤
          ENNReal.ofReal (K * (ε / r) ^ α) *
            (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) +
              ENNReal.ofReal r *
                ⨆ x ∈ ball (0 : Vec d) r ∩ frontier U,
                  ENNReal.ofReal (euclideanNorm (gradient g x)))) →
    ∀ r : ℝ, ε * X ≤ r → r ≤ R →
      ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) ≤
        ENNReal.ofReal (C / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) +
        ENNReal.ofReal (C * R ^ (γ : ℝ)) * holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) +
        ENNReal.ofReal C *
          ⨆ x ∈ ball (0 : Vec d) R ∩ U, ENNReal.ofReal (euclideanNorm (gradient g x))

end QSH
