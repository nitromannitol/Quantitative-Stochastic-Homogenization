import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329to332Statements
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38DimensionInduction

/-!
# Statements of Lemma 3.35, Lemma 3.37 and Theorem 3.38 (higher regularity in half spaces)

Statement batch qa-358 (Section 3.5, AKM 7787-7968), approved by lc-coord2 2026-12-11 (checks lc-chk
MATCH, lc-chk2 drafts/coord-check-qa-358.md). Λ restored where AKM.txt lost it; overbars
restored where the object is the homogenized one (`ā`, `Ā_k`). Conventions as in the approved
`lemma_3_29_statement`-`lemma_3_32_statement` (Lemma329to332Statements.lean), `lemma_3_30`
(Lemma330.lean) and `theorem_3_8_uniform` (Theorem38UniformScale.lean):
* `H_e = halfSpace e = {x : x·e > 0}` for a Euclidean unit vector `e`, `E_r = ball 0 r ∩ H_e`
  (`ball` = Euclidean ball); `B_r ∩ ∂H_e` is `ball 0 r ∩ frontier (halfSpace e)`.
* `u ∈ H¹(E_r)` is `H1 (E_r) u G` with its weak gradient `G`; the equation is `HasWeakDivergence`;
  "`u = g` on `B_r ∩ ∂H_e`" is `VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (u - g) (G - ∇g)`.
* `L̲²` norms are `scalarRms`; the `g`-seminorms are `ℝ≥0∞`-valued, so estimates containing them are
  in `ℝ≥0∞` (as Lemmas 3.29-3.32).
* `Ā_k = harmonicPolys A k` (`A`-harmonic polynomials of degree at most `k`).

## The definitions of `Ā_k(H_e)` and `A_k(H_e)` (AKM 7819, 7918-7922)
  "Ā_k(H_e) := {u ∈ Ā(ℝ^d) : limsup_{r→∞} r^{−(k+1)} ‖u‖_{L̲²(E_r)} = 0, u|_{∂H_e} = p ∈ P_k(ℝ^d)}"
  "A_k(H_e) := {u ∈ A(H_e) : limsup_{r→∞} r^{−(k+1)} ‖u‖_{L̲²(B_r∩H_e)} = 0,
                 u|_{∂H_e} = p ∈ P_k(ℝ^d)}"
Reading choices:
D1. The first display prints `u ∈ A(ℝ^d)`; with that reading (3.143) ("Ā_k(H_e) = {u|_{H_e} : u ∈
  Ā_k}")
   would have functions on `ℝ^d` on the left and restrictions on the right, and Exercise 3.34
   reflects a solution in `H_e`: it is read as `u ∈ Ā(H_e)` (ā-harmonic in `H_e`), as the
   second display. QUESTION Q4 of the plan.
D2. `u ∈ A(H_e)`: for every `R > 0`, `u ∈ H¹(E_R)` and `−∇·(a∇u) = 0` in `E_R` (local `H¹` up to the
   flat boundary, as `solutionGrowthSpace` is local `H¹` on balls); the trace is one polynomial `p`
   of degree at most `k` (an `MvPolynomial` of total degree `≤ k`), the same for every `R`.
D3. `limsup r^{−(k+1)} ‖u‖ = 0` is the limit `→ 0` (the quantity is nonnegative), as in
   `solutionGrowthSpace`.
D4. Functions are `Vec d → ℝ`; values outside `H_e` are irrelevant. In (3.150) the dimension is
   that of the span of the restrictions `1_{H_e} u` modulo almost-everywhere equality
   (`classSpan`, as `equation_3_42`).

## Lemma 3.35 (AKM 7839-7846)
  "Lemma 3.35 Fix k ∈ ℕ, e ∈ ∂B_1, γ ∈ (0, 1], r > 0 and g ∈ C^{k,γ}(B_r ∩ ∂H_e). Let u be an
   ā-harmonic function u ∈ H¹(E_r) satisfying u = g on B_r ∩ ∂H_e. Then there exist C(k, d, Λ) < ∞
   and p ∈ Ā_k such that, for every s ∈ (0, r],
     ‖u − p‖_{L̲²(E_s)} ⩽ C (s/r)^{k+1} ‖u‖_{L̲²(E_r)} + C (r/s)^{d/2} r^{k+γ} [∇^k
       g]_{C^{0,γ}(B_r∩∂H_e)}."
                                                                                        (3.144)
Reading choices:
L1. `ā` is a constant matrix `A` with `HomogenizedMatrixBounds A Λ` (the proof uses Lemma 3.30,
   approved in that form; no symmetry, as `lemma_3_30`); `p ∈ Ā_k = harmonicPolys A k`.
L2. `k ≥ 1`: the book's `ℕ` starts at 1 (AKM 927); the proof needs `∇ Ext(g)` with
   `‖∇Ext(g)‖ ≤ C r^{k−1+γ}[∇^k g]`, i.e. `k ≥ 1`.
L3. `g ∈ C^{k,γ}(B_r ∩ ∂H_e)`: `g : ℝ^d → ℝ` of class `C^k` on `ℝ^d` (an extension of the boundary
   data, as Theorem 3.26/Lemma 3.29 take `g` `C¹` on `ℝ^d`); `[∇^k g]_{C^{0,γ}(S)}` is
   `iteratedHolderSeminorm k γ S g`, the Hölder seminorm on `S` of the array of `k`-th coordinate
   derivatives in the Euclidean (Frobenius) norm, as `lemma_3_30` measures `∇^k v`. The derivatives
   are the full ones of the extension; since every boundary datum has the extension `g ∘ π_e`
   (`π_e` the orthogonal projection onto `∂H_e`), whose full derivatives are the tangential ones,
   the statement for all extensions is equivalent to the one with tangential derivatives.
L4. `C = C(k, d, Λ)` is chosen before `A`, `e`, `γ`, `r`, `g`, `u` (printed "Fix k, e, γ, r, g ...
   Then there exist C(k, d, Λ)"); `p` after `u`; the estimate for every `s ∈ (0, r]`.
L5. Scope: two terms; `C (s/r)^{k+1}` multiplies `‖u‖_{L̲²(E_r)}`; `C (r/s)^{d/2} r^{k+γ}`
  multiplies
   the seminorm.

## Lemma 3.37 (AKM 7884-7902)
  "Lemma 3.37 Fix α ∈ [0, 1], K ⩾ 1 and X ⩾ 1. Let R ⩾ 2X and u ∈ L²(B_R) have the property that,
   for every r ∈ [X, R], there exists w_r ∈ H¹(B_{r/2}) which is a weak solution of
     −∇·(ā∇w_r) = 0 in E_r,  w_r = g on B_r ∩ ∂H_e,
   satisfying
     ‖u − w_r‖_{L̲²(E_{r/2})} ⩽ K r^{−α} (‖u − g(0)‖_{L̲²(E_r)} + r ‖∇_{e⊥} g‖_{L^∞(E_r∩∂H_e)}). 
       (3.145)
   Then, for every k ∈ ℕ, there exists θ(α, k, d, Λ) ∈ (0, 1/2) and C(α, k, d, Λ) < ∞ such that,
   for every r ∈ [X, R],
     inf_{p∈Ā_k} ‖u − p‖_{L̲²(E_{θr})} ⩽ (1/4) θ^{k+1−α/2} inf_{p∈Ā_k} ‖u − p‖_{L̲²(E_r)}
        + C r^{k+γ} [∇^k g]_{C^{0,γ}(B_r∩∂H_e)}
        + C K r^{−α} (‖u − g(0)‖_{L̲²(E_r)} + r ‖∇_{e⊥} g‖_{L^∞(E_r∩∂H_e)})."                 
          (3.146)
Reading choices:
M1. `ā` as L1 (`w_r` are the ā-harmonic approximations of Lemma 3.31, and the proof applies
   Lemma 3.35 to `w_r`).
M2. `w_r ∈ H¹(B_{r/2})`, a solution "in E_r" with `w_r = g on B_r ∩ ∂H_e`, and (3.145) on `E_{r/2}`:
   read as `w_r ∈ H¹(E_{r/2})` solving in `E_{r/2}` with `w_r = g` on `B_{r/2} ∩ ∂H_e` (all the
     proof
   uses: Lemma 3.35 at radius `r/2`; Lemma 3.31 gives `ū` on `B_{εR/2} ∩ U` only). Same choice as
   the approved erratum E3-32-ball for (3.137). The hypothesis is weaker, so the statement is
   stronger than the other reading.
M3. `u ∈ L²(B_R)` read as `u ∈ L²(E_R)` (only `E_r` norms of `u` appear), as reading 2 of
   Lemma 3.32.
M4. `γ` and `g` are not introduced in the print: `γ ∈ (0, 1]` and `g` of class `C^k` on `ℝ^d`
   (as L3), fixed with `α, K, X`; `k ≥ 1` (L2). `E_r ∩ ∂H_e = ∅` (`E_r ⊆ H_e` open): the sup is
   over `B_r ∩ ∂H_e`. `∇_{e⊥} g = ∇g − (∇g·e) e` (tangential gradient).
M5. `θ = θ(α, k, d, Λ) ∈ (0, 1/2)` and `C = C(α, k, d, Λ)` are chosen before `K`, `X`, `A`, `e`,
   `γ`, `R`, `g`, `u` (printed "Fix α, K and X ... Then, for every k, there exists θ(α, k, d, Λ)
   and C(α, k, d, Λ)"). `α = 0` is allowed as printed (then (3.146) holds trivially with
   `C ≥ θ^{−d/2}`, taking the constant `g(0)`; the printed `θ = (C2^{2+d/2})^{−2/α}` is for `α >
     0`).
M6. Infima over `Ā_k` are `⨅ p : harmonicPolys A k` (as `harmonicFlatness`); scope: three terms,
   the factor `C K r^{−α}` multiplies the whole bracket.

## Theorem 3.38 (AKM 7931-7960)
  "Theorem 3.38 (Higher regularity theory in half spaces) Fix s ∈ (0, d) and e ∈ ∂B_1. There
   exist an exponent δ(s, d, Λ) ∈ (0, 1/2] and a random variable X_s satisfying the estimate
     X_s ⩽ O_s(C(s, d, Λ))                                                               (3.147)
   such that the following statements hold, for every k ∈ ℕ:
   (i)_k There exists C(k, d, Λ) < ∞ such that, for every u ∈ A_k(H_e), there exists
     p ∈ Ā_k(H_e) such that, for every R ⩾ X_s,
       ‖u − p‖_{L̲²(B_R∩H_e)} ⩽ C R^{−δ} ‖p‖_{L̲²(B_R∩H_e)}.                                 (3.148)
   (ii)_k For every p ∈ Ā_k(H_e), there exists u ∈ A_k(H_e) satisfying (3.40) for every R ⩾ X_s.
   (iii)_k Fix γ ∈ (0, 1]. There exists C(k, γ, d, Λ) < ∞ such that, for every R ⩾ X_s and
     u ∈ A(B_R ∩ H_e) satisfying u = g ∈ C^{k,γ}(B_R ∩ ∂H_e) on B_R ∩ ∂H_e, there exists
     φ ∈ A_k(H_e) such that, for every r ∈ [X_s, R], we have the estimate
       ‖u − φ‖_{L̲²(B_r∩H_e)} ⩽ C (r/R)^{k+1} ‖u‖_{L̲²(B_R∩H_e)} + C R^{k+γ} [∇^k
         g]_{C^{0,γ}(B_R∩∂H_e)}.
                                                                                        (3.149)
   In particular, P-almost surely, we have, for every k ∈ ℕ,
     dim(A_k(H_e)) = dim(Ā_k(H_e)) = (d+k−1 choose k) + (d+k−2 choose k−1)."               (3.150)
Reading choices:
T1. Form of the approved `theorem_3_8_uniform`: one exponent `δ ∈ (0, 1/2]`, constants for every
   `k` and `CX` chosen before the law, one random scale `X ≥ 1` with `OsBound P X s CX`, the
   statements for `P`-a.e. `a` and every `k`. The print's δ range "(0, 1/2]" is read from the
   overbar-damaged "0, 21" as in Theorem 3.8.
T2. `δ`, the constants and `CX` are chosen after `s` and before `e` (printed `δ(s, d, Λ)`,
   `C(s, d, Λ)`: no dependence on `e`); `X` after `e` and `P`. The constants of (i)-(iii) depend on
   `s` (`C(s, k, d, Λ)`, `C(s, k, γ, d, Λ)`) as in `theorem_3_8_uniform` (E-T38c-enlarge: the
   printed proof of Theorem 3.8 gives them through `H(s, k, d, Λ)`); `Cγ k γ` for (iii)_k.
T3. In (i)_k, `p ∈ Ā_k(H_e)` (overbar lost; `A_k(H_e)` would make (i)_k trivial with `p = u`).
T4. In (ii)_k, "(3.40)" (Theorem 3.8's display) is read as (3.148).
T5. (iii)_k for `k ≥ 1` (L2: `g ∈ C^{k,γ}` with `k ≥ 1`); `u ∈ A(B_R ∩ H_e)`: `u ∈ H¹(E_R)` with
   `−∇·(a∇u) = 0` in `E_R`; `g` as L3; scope: two terms, the second not multiplied by `(r/R)^{k+1}`.
   (i)_k, (ii)_k and (3.150) for every `k ≥ 0` (the case `k = 0` is stronger than printed, value 1,
   as `equation_3_42`).
T6. (3.150): `FiniteDimensional` of both spans and the two `finrank` equalities, with the printed
   count for `k ≥ 1` and `1` for `k = 0`.

## Lemma 3.31 at `U = H_e` (auxiliary statement, needed by Exercise 3.39)
The printed Lemma 3.31 (AKM 7650-7671) is for any `C^{1,γ}` domain `U` with `0 ∈ ∂U`, which
includes `H_e`. The approved `lemma_3_31_statement` assumes `U` bounded (E-3.26-bounded) and
`εR ≤ T(U)` (E3-31-large), so it does not apply to `H_e`. `lemma_3_31_half_space_statement` is the
printed Lemma 3.31 at `U = H_e`, in the frozen form (E-3.31-bc: `u = g` on `B_{εR} ∩ ∂H_e` added),
without `T`: `H_e` is a cone with connected boundary, invariant under `x ↦ tx`, so the
example of E3-31-large does not apply. Constants as the frozen form: `α(d, Λ)` before `s`;
`C(s, d, Λ)` (no `γ`, no `U`: the domain is fixed up to rotation) before `e` and `P`. Approved (Q5).
-/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The open half space `H_e = {x ∈ ℝ^d : x · e > 0}` (AKM 7815). -/
def halfSpace (e : Vec d) : Set (Vec d) := {x | 0 < dot x e}

/-- `[∇^k g]_{C^{0,γ}(S)}`: the Hölder seminorm on `S` of the `k`-th derivatives of `g`, the array
`(∂_{ι₁} ⋯ ∂_{ι_k} g)_{ι}` measured in the Euclidean (Frobenius) norm, as in `lemma_3_30`. -/
def iteratedHolderSeminorm (k : ℕ) (γ : ℝ) (S : Set (Vec d)) (g : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ (x ∈ S) (y ∈ S) (_ : x ≠ y),
    ENNReal.ofReal (Real.sqrt (∑ ι : Fin k → Fin d,
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) /
      euclideanNorm (x - y) ^ γ)

/-- `‖∇_{e⊥} g‖_{L^∞(S)}`: the supremum over `S` of the tangential gradient `∇g − (∇g · e) e`. -/
def tangentialGradientSup (e : Vec d) (S : Set (Vec d)) (g : Vec d → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ S, ENNReal.ofReal (euclideanNorm (gradient g x - dot (gradient g x) e • e))

/-- `Ā_k(H_e)` (AKM 7819, reading D1-D3): `A`-harmonic functions in `H_e`, locally `H¹` up
to the flat boundary, whose trace on `∂H_e` is a polynomial of degree at most `k`, with
`r^{−(k+1)} ‖u‖_{L̲²(E_r)} → 0`. -/
def halfSpaceHarmonicSpace (A : Mat d) (e : Vec d) (k : ℕ) : Set (Vec d → ℝ) :=
  {u | (∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧ ∀ R : ℝ, 0 < R →
      ∃ G : Vec d → Vec d, H1 (ball 0 R ∩ halfSpace e) u G ∧
        HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => A.mulVec (G x)) (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 R) (halfSpace e)
          (fun x => u x - MvPolynomial.eval x P)
          (fun x => G x - gradient (fun y => MvPolynomial.eval y P) x)) ∧
    Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) u)
      atTop (𝓝 0)}

/-- `A_k(H_e)` (AKM 7918-7922, reading D2-D3): `a`-harmonic functions in `H_e`, locally `H¹` up
to the flat boundary, whose trace on `∂H_e` is a polynomial of degree at most `k`, with
`r^{−(k+1)} ‖u‖_{L̲²(E_r)} → 0`. -/
def halfSpaceGrowthSpace {Λ : ℝ} (a : CoefficientField d Λ) (e : Vec d) (k : ℕ) :
    Set (Vec d → ℝ) :=
  {u | (∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧ ∀ R : ℝ, 0 < R →
      ∃ G : Vec d → Vec d, H1 (ball 0 R ∩ halfSpace e) u G ∧
        HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x))
          (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 R) (halfSpace e)
          (fun x => u x - MvPolynomial.eval x P)
          (fun x => G x - gradient (fun y => MvPolynomial.eval y P) x)) ∧
    Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) u)
      atTop (𝓝 0)}

/-- The statement of **Lemma 3.35** (3.144), AKM 7839-7848. -/
def Lemma335Statement (d : ℕ) : Prop :=
  2 ≤ d → ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ k : ℕ, 1 ≤ k →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, HomogenizedMatrixBounds A Λ →
      ∀ e : Vec d, euclideanNorm e = 1 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ r : ℝ, 0 < r →
      ∀ g : Vec d → ℝ, ContDiff ℝ k g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 r ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∃ p ∈ harmonicPolys A k, ∀ s : ℝ, 0 < s → s ≤ r →
          ENNReal.ofReal (scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => u x - p x)) ≤
            ENNReal.ofReal (C * (s / r) ^ (k + 1) *
                scalarRms volume (ball 0 r ∩ halfSpace e) u) +
              ENNReal.ofReal (C * (r / s) ^ ((d : ℝ) / 2) * r ^ ((k : ℝ) + γ)) *
                iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g

/-- The statement of **Lemma 3.37** (3.145)-(3.146), AKM 7884-7900. -/
def Lemma337Statement (d : ℕ) : Prop :=
  2 ≤ d → ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ α : ℝ, 0 ≤ α → α ≤ 1 → ∀ k : ℕ, 1 ≤ k →
    ∃ θ C : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 ≤ C ∧
    ∀ K X : ℝ, 1 ≤ K → 1 ≤ X → ∀ A : Mat d, HomogenizedMatrixBounds A Λ →
    ∀ e : Vec d, euclideanNorm e = 1 → ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
    ∀ R : ℝ, 2 * X ≤ R → ∀ g : Vec d → ℝ, ContDiff ℝ k g →
    ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (ball 0 R ∩ halfSpace e)) →
    (∀ r : ℝ, X ≤ r → r ≤ R → ∃ (w : Vec d → ℝ) (W : Vec d → Vec d),
        H1 (ball 0 (r / 2) ∩ halfSpace e) w W ∧
        HasWeakDivergence (ball 0 (r / 2) ∩ halfSpace e) (fun x => A.mulVec (W x))
          (fun _ => 0) ∧
        VanishesOnFrontierWithin (ball 0 (r / 2)) (halfSpace e) (fun x => w x - g x)
          (fun x => W x - gradient g x) ∧
        ENNReal.ofReal (scalarRms volume (ball 0 (r / 2) ∩ halfSpace e) (fun x => u x - w x)) ≤
          ENNReal.ofReal (K * r ^ (-α)) *
            (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - g 0)) +
              ENNReal.ofReal r *
                tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) g)) →
    ∀ r : ℝ, X ≤ r → r ≤ R →
      ENNReal.ofReal (⨅ p : harmonicPolys A k,
          scalarRms volume (ball 0 (θ * r) ∩ halfSpace e) (fun x => u x - (p : Vec d → ℝ) x)) ≤
        ENNReal.ofReal (1 / 4 * θ ^ ((k : ℝ) + 1 - α / 2) * ⨅ p : harmonicPolys A k,
          scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - (p : Vec d → ℝ) x)) +
        ENNReal.ofReal (C * r ^ ((k : ℝ) + γ)) *
          iteratedHolderSeminorm k γ (ball 0 r ∩ frontier (halfSpace e)) g +
        ENNReal.ofReal (C * K * r ^ (-α)) *
          (ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - g 0)) +
            ENNReal.ofReal r * tangentialGradientSup e (ball 0 r ∩ frontier (halfSpace e)) g)

/-- The statement of **Theorem 3.38** (3.147)-(3.150), AKM 7932-7962.

ROUTE DEVIATION (erratum E-T38c-enlarge, extended to Theorem 3.38): the constants `C k`,
`Cγ k γ` depend on `s` as well (`C(s, k, d, Λ)`), as in Theorem 3.8 and Theorem 8.12: the proof
"follows closely that of Theorem 3.8" (AKM 7962-7963), whose enlargement step from `X_s` to a
deterministic `H` gives factors depending on `s`. -/
def Theorem338Statement (d : ℕ) : Prop :=
  2 ≤ d → ∀ {Λ : ℝ}, 1 < Λ → ∀ {s : ℝ}, 0 < s → s < d →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (Cγ : ℕ → ℝ → ℝ) (CX : ℝ),
      (∀ k, 0 ≤ C k) ∧ (∀ k γ, 0 ≤ Cγ k γ) ∧ 0 < CX ∧
    ∀ e : Vec d, euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ k : ℕ,
      -- (i)_k, (3.148)
      (∀ u ∈ halfSpaceGrowthSpace a e k,
        ∃ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e k, ∀ R : ℝ, X a ≤ R →
          scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
            C k * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p) ∧
      -- (ii)_k
      (∀ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e k,
        ∃ u ∈ halfSpaceGrowthSpace a e k, ∀ R : ℝ, X a ≤ R →
          scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
            C k * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p) ∧
      -- (iii)_k, (3.149)
      (1 ≤ k → ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ R : ℝ, X a ≤ R →
        ∀ g : Vec d → ℝ, ContDiff ℝ k g →
        ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
          H1 (ball 0 R ∩ halfSpace e) u G →
          HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x))
            (fun _ => 0) →
          VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - g x)
            (fun x => G x - gradient g x) →
          ∃ φ ∈ halfSpaceGrowthSpace a e k, ∀ r : ℝ, X a ≤ r → r ≤ R →
            ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ x)) ≤
              ENNReal.ofReal (Cγ k γ * (r / R) ^ (k + 1) *
                  scalarRms volume (ball 0 R ∩ halfSpace e) u) +
                ENNReal.ofReal (Cγ k γ * R ^ ((k : ℝ) + γ)) *
                  iteratedHolderSeminorm k γ (ball 0 R ∩ frontier (halfSpace e)) g) ∧
      -- (3.150)
      (FiniteDimensional ℝ
          (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k)) ∧
        FiniteDimensional ℝ
          (classSpan ((halfSpace e).indicator ''
            halfSpaceHarmonicSpace (homogenizedMatrix P) e k)) ∧
        Module.finrank ℝ (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k)) =
          Module.finrank ℝ (classSpan ((halfSpace e).indicator ''
            halfSpaceHarmonicSpace (homogenizedMatrix P) e k)) ∧
        Module.finrank ℝ (classSpan ((halfSpace e).indicator ''
            halfSpaceHarmonicSpace (homogenizedMatrix P) e k)) =
          if k = 0 then 1 else (d + k - 1).choose k + (d + k - 2).choose (k - 1))

/-- **Lemma 3.31 at `U = H_e`** (auxiliary statement for Exercise 3.39): the printed Lemma 3.31
(3.134)-(3.136) for the half space, in the form of the frozen `lemma_3_31_statement` (E-3.31-bc)
without the bound `εR ≤ T` of E3-31-large and without boundedness of `U`. -/
def lemma_3_31_half_space_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ α : ℝ, 0 < α ∧
  ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
  ∀ e : Vec d, euclideanNorm e = 1 →
  ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R : ℝ, X a ≤ R →
      ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 (ε * R) ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 (ε * R) ∩ halfSpace e)
          (fun x => (a.field (ε⁻¹ • x)).mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 (ε * R)) (halfSpace e) (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∃ (ubar : Vec d → ℝ) (Gbar : Vec d → Vec d),
          H1 (ball 0 (ε * R / 2) ∩ halfSpace e) ubar Gbar ∧
          HasWeakDivergence (ball 0 (ε * R / 2) ∩ halfSpace e)
            (fun x => (homogenizedMatrix P).mulVec (Gbar x)) (fun _ => 0) ∧
          VanishesOnFrontierWithin (ball 0 (ε * R / 2)) (halfSpace e) (fun x => ubar x - u x)
            (fun x => Gbar x - G x) ∧
          ENNReal.ofReal
              (scalarRms volume (ball 0 (ε * R / 2) ∩ halfSpace e) (fun x => u x - ubar x)) ≤
            ENNReal.ofReal (C * R ^ (-(α * (d - s)))) *
              (ENNReal.ofReal
                  (scalarRms volume (ball 0 (ε * R) ∩ halfSpace e) (fun x => u x - g 0)) +
                ENNReal.ofReal (ε * R) *
                  ⨆ x ∈ ball (0 : Vec d) (ε * R) ∩ frontier (halfSpace e),
                    ENNReal.ofReal (euclideanNorm (gradient g x)))

end QSH
