import QuantitativeStochasticHomogenization.Ch04.Opening.Theorem41
import QuantitativeStochasticHomogenization.AppD.LemmaD3

/-!
# Remark 4.28, (4.169): other kernels than the heat kernel in (4.6)–(4.7) (named input b23b)

ERRATUM (E-4.28-f): the printed `f ∈ H²(R²)` is too weak for the printed proof (`‖∇f‖_{L¹}` at
AKM.txt 12130; the decay of `f` behind the exercise estimate at 12145, which is false for
polynomially decaying `f`); hypotheses `∇f ∈ L¹` and `∫ |z||f| < ∞` added (form (A), ruling E-4.28-f, lc-coord2,
on lc-chk2's check `coord-check-b23b-erratum`). The exercise estimate is used in its `L¹` form; the
closing paragraph ("by density, we only require that f ∈ W^{1,1}") is not formalized.

Quantifier order (ruling D5-unif, lc-coord2, bounded-class form): the constant is `C(M, s, Λ)`,
chosen before `f` and before the law, uniform over the `f` with `∫ f = 1`, (A1), (A2) and
`‖f‖_{H²} + ‖∇f‖_{L¹} + ∫ |z||f(z)| dz ≤ M`; the printed `C(f, s, Λ)` read through the quantities on
which the printed proof makes it depend (`‖∇f‖_{L¹}` at AKM.txt 12130, `∫ |z||f|` through the `L¹`
form of the exercise estimate at 12145). Lemma 9.14 for `d = 2` uses (4.169) with `f = P̄(1, ·)`,
which depends on the law through `ā`. Stronger than printed (uniform `C` over a bounded class):
the printed proof gives it; Lemma 9.14 for `d = 2` needs it.
The class bound is `(∑ᵢ ∫ |g [i]|) + ∫ |z||f| ≤ …` with the sum bracketed (an unbracketed `∫` binder
would take the `+ ∫ |z||f|` into its body).

Armstrong–Kuusi–Mourrat, Section 4.6, AKM.txt 12097–12104, verbatim (text extraction):

"Remark 4.28 The choice of the heat kernel in the statement ´of the estimates (4.6)
and (4.7) in Theorem 4.1 is not crucial. Let f ∈ H 2 (R2 ) with R2 f = 1 and define,
for every r ⩾ 1, fr (x) := r −2 f (x/r ). The claim is that, for every s ∈ (0, 2), there
exists C( f, s, ) < ∞ such that

                        |(φe ∗ r ) (x) − (φe ∗ fr ) (x)| ⩽ Os (C) .                (4.169)

To prove (4.169), we argue as in the proof of Proposition 4.27. We use the identity"

The extraction loses the integral sign (`∫_{R²} f = 1`), the `Φ` of `Φ_r` and the `Λ` of
`C(f, s, Λ)`; restored: `f ∈ H²(ℝ²)`, `∫_{ℝ²} f = 1`, `f_r(x) := r^{−2} f(x/r)`,
`|(φ_e ∗ Φ_r)(x) − (φ_e ∗ f_r)(x)| ⩽ O_s(C)`.

Its use in Chapter 9, AKM.txt 23207–23213, verbatim (proof of Lemma 9.14, `d = 2`):

"Once we prove (9.69), we may apply (4.7) and Remark 4.28 obtain that, in dimension
d = 2, for every x ∈ Rd and s ⩾ s ⩾ 1,
                          ˆ 1+s
                                                           1     s
                                  u e (t, x) dt = Oσ C log 2 2 +      .
                           1+s                                   s
"

(restored: `s' ⩾ s ⩾ 1`, `∫_{1+s'}^{1+s} u_e(t, x) dt = O_σ(C log^{1/2}(2 + s'/s))`). There the
kernel is `f = P̄(1, ·)`, the heat kernel of `ā`, and `P̄(r², ·) = f_r`.

Reading choices (one line each):
1. The setting of the print: Section 4.6 in `d = 2` (`CoefficientField 2 Λ`, `Vec 2`), the setting
   of (4.7) and of Proposition 4.27.
2. `f ∈ H²(R²)`: `IsSobolevFamily 2 f g` for every family `g` of weak derivatives of `f`
   (AppD/LemmaD3, "`u ∈ H^α(ℝ^d)`"; `∀ g` so that the erratum hypothesis can name
   `g [i] = ∂_i f`); `∫_{R²} f = 1`: `∫ x, f x = 1` (this forces `f ∈ L¹`). Erratum E-4.28-f:
   (A1) `∀ i, Integrable (g [i])` (`∇f ∈ L¹`) and (A2) `Integrable (fun z => euclideanNorm z * f z)`
   (`∫ |z||f(z)| dz < ∞`).
3. `C(f, s, Λ)`: one `C > 0` chosen after `M`, `s`, `Λ` and before `f`, `g` and the law `P` (and
   `S`, `e`, `r`, `x`), uniform over the class `‖f‖_{H²} + ‖∇f‖_{L¹} + ∫ |z||f| ≤ M` (ruling
   D5-unif). `‖f‖_{H²}`: the sum of the `L²` norms of the family entries of length `≤ 2`,
   `‖g []‖₂ + ∑ᵢ ‖g [i]‖₂ + ∑ᵢⱼ ‖g [i, j]‖₂` (the library has no `H²(ℝ^d)` norm of a Sobolev family;
   this sum is equivalent to the usual norm); `‖∇f‖_{L¹}`: `∑ᵢ ∫ |g [i]|`; `∫ |z||f(z)| dz`:
   `∫ z, euclideanNorm z * |f z|`.
4. `Λ`: the standing `1 ≤ Λ`; the law: `LawHypotheses P`; the corrector `φ_e`:
   `(S.corrector e).potential` for `S : HomogenizationData P`. The difference in (4.169) does not
   see the additive constant of `φ_e` (both kernels have mass one).
5. `e`: the `e ∈ B₁` of Theorem 4.1 (AKM.txt 8250), read as `euclideanNorm e < 1`.
6. `(φ_e ∗ Φ_r)(x) = ∫ Φ(r², x − z) φ_e(z) dz`: `∫ z, heatKernel x r z * φ_e(z)` (`heatKernel x r z
   = Φ(r², z − x)`, the mask of (4.1), even in `z − x`);
   `(φ_e ∗ f_r)(x) = ∫ r^{−2} f((x − z)/r) φ_e(z) dz`.
7. "for every r ⩾ 1" and every `x ∈ R²` (`x` is free in (4.169)): `∀ r, 1 ≤ r → ∀ x`.
8. `⩽ O_s(C)` for an a.s. defined random variable: `AEOsBound` (Remark 5.17 convention).
9. The two convolutions are a.s. integrals of integrable functions: stated as a first conjunct, as in
   `theorem_4_1_oscillation_log` (the print takes this for granted). Nothing a.e. is evaluated at a
   point (`φ_e` and `f` are only integrated), so no continuity clause.

Refute-first notes:
* Trivial instances: `Λ = 1` (the field is the identity, `φ_e` is constant) and `f = Φ(1, ·)`
  (difference `0`) are consistent with the claim; no instance found that contradicts it at `f`
  with Gaussian tails.
* The first conjunct: under `H²` alone `f` may have tails like `|z|^{−2} log^{−6/5}|z|` and
  `∫ |f_r(x − z)||φ_e(z)| dz` can be `+∞`; (A2) excludes this (erratum E-4.28-f). `P̄(1, ·)`
  satisfies (A1) and (A2) (`Lemma914.homogenizedHeatKernel_one_remark428_hyps`, c64d).
* `C` does not depend on `x`, `r`, `e`: as printed (stationarity in `x`, Theorem 4.1's uniformity).
* `e ∈ B₁` open: a use at `|e| = 1` (e.g. `e = Λ⁻¹e_k` at `Λ = 1`) needs linearity of `φ_e` in `e`.

Open input (b23b): a hypothesis of Lemma 9.14 for `d = 2` ((9.65), AKM.txt 23207–23213), with
`f = P̄(1, ·)`; team A's chapter (proof as in AKM.txt 12104 ff., "we argue as in the proof of
Proposition 4.27"); statement approved and frozen at d1cbc781 (lc-coord2 2026-12-11; erratum
E-4.28-f, bounded-class form).
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- ERRATUM (E-4.28-f): the printed `f ∈ H²(R²)` is too weak for the printed proof; hypotheses
(A1) `∇f ∈ L¹` and (A2) `∫ |z||f| < ∞` added.

**Remark 4.28, (4.169)** (`d = 2`), AKM.txt 12097–12104: for `M` and `s ∈ (0, 2)` there is
`C(M, s, Λ)` such that for every `f ∈ H²(ℝ²)` with `∫ f = 1`, (A1), (A2) and
`‖f‖_{H²} + ‖∇f‖_{L¹} + ∫ |z||f(z)| dz ≤ M`, with `f_r(x) = r^{−2} f(x/r)`, for every `e ∈ B₁`,
`r ≥ 1` and `x`, `|(φ_e ∗ Φ_r)(x) − (φ_e ∗ f_r)(x)| ≤ O_s(C)`. The printed `C(f, s, Λ)` in the
bounded-class form (ruling D5-unif): `C` is chosen before `f` and before the law. Stronger than
printed (uniform `C` over a bounded class): the printed proof gives it; Lemma 9.14 for `d = 2`
needs it.

Open input (b23b); statement approved and frozen at d1cbc781 (lc-coord2 2026-12-11; erratum
E-4.28-f, bounded-class form). -/
def remark_4_28_statement : Prop :=
  ∀ Λ : ℝ, 1 ≤ Λ → ∀ M : ℝ, ∀ s : ℝ, 0 < s → s < 2 →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec 2 → ℝ) (g : List (Fin 2) → Vec 2 → ℝ), IsSobolevFamily 2 f g →
    ∫ x, f x = 1 →
    (∀ i : Fin 2, Integrable (g [i]) volume) →
    Integrable (fun z => euclideanNorm z * f z) volume →
    (eLpNorm (g []) 2 volume).toReal + ∑ i : Fin 2, (eLpNorm (g [i]) 2 volume).toReal +
        ∑ i : Fin 2, ∑ j : Fin 2, (eLpNorm (g [i, j]) 2 volume).toReal +
        (∑ i : Fin 2, ∫ z, |g [i] z|) + ∫ z, euclideanNorm z * |f z| ≤ M →
    ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
      ∀ r : ℝ, 1 ≤ r → ∀ x : Vec 2,
        (∀ᵐ a ∂P, Integrable (fun z => heatKernel x r z * (S.corrector e).potential a z) volume ∧
          Integrable (fun z => r ^ (-2 : ℝ) * f (r⁻¹ • (x - z)) * (S.corrector e).potential a z)
            volume) ∧
        AEOsBound P (fun a => |(∫ z, heatKernel x r z * (S.corrector e).potential a z) -
            ∫ z, r ^ (-2 : ℝ) * f (r⁻¹ • (x - z)) * (S.corrector e).potential a z|) s C

end QSH
