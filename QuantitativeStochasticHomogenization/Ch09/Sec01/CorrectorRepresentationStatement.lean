import QuantitativeStochasticHomogenization.Ch09.Sec02.Statements

/-!
# The representation (9.3) of the first-order corrector by the parabolic semigroup (named input b23)

Armstrong–Kuusi–Mourrat, Chapter 9, opening, AKM.txt 21580–21601, and its use in the proof of
(9.69), AKM.txt 23239–23256 (Lemma 9.14, the case `d = 2` of (9.65)).

The book writes (9.3) "formally" and does not prove it; the proof of (9.69) uses it once, in the
step "By sending T → ∞ and using (9.3), we obtain that (9.69)" (AKM.txt 23256), on the convolution
of `φ_e` with a difference of two heat kernels `P̄(s', ·) − P̄(s, ·)`. The statement below is that
use, in limit form, the limit taken in probability (restatement b23r; see the docstring of
`correctorRepresentation_9_3_statement`).
Conventions are those of `Ch09/Sec01/Statements.lean` and `Ch09/Sec02/Statements.lean`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

/-- **The representation (9.3) of the corrector**, AKM.txt 21580–21601, in the form used at
AKM.txt 23256:

"Indeed, by the Duhamel formula, the first-order corrector φe can be written formally as the
integral φe(x) = ∫_0^∞ u_e(t, x) dt, (9.3) where u_e(t, x) is the solution of the parabolic
initial-value problem ∂t u_e − ∇ · (a∇u_e) = 0 in (0, ∞) × Rd, u(0, ·) = ∇ · (a(·)e) on Rd. (9.4)
The integral in (9.3) may not converge, which is related to the fact that the correctors are only
defined up to constants and may not exist as stationary objects themselves."

and AKM.txt 23239–23256 ("for every x ∈ Rd, s, s' ∈ (0, ∞) and T > s ∨ s',
∫_1^T (u_e(t, ·) ∗ (P(s', ·) − P(s, ·)))(x) dt = … By sending T → ∞ and using (9.3), we obtain
that (9.69).", with `P` the heat kernel `P̄` of `ā`, the bar lost in the text extraction).

* `u_e` is the solution (9.2) of (9.4): `semigroupSolution` with the datum `g = a(·)e`, i.e.
  `u_e(t, x) = -∫ (a(y)e) · ∇_yP(t, x, y) dy`, the formal `∫ ∇·(a e)(y) P(t, x, y) dy`.
* `φ_e` is a first-order corrector of the law in the direction `e` (`Corrector P e`,
  Definitions 3.14–3.15); any one: its additive constant cancels, since `P̄(s', ·)` and `P̄(s, ·)`
  both have mass one.
* Limit form: the integral `∫_0^∞` of (9.3) is only formal (AKM.txt 21593: "may not converge"),
  and a Lean integral of a non-integrable function is `0`. So the statement is the convergence, as
  `T → ∞`, of the genuine integrals `∫_0^T (u_e(t, ·) ∗ (P̄(s', ·) − P̄(s, ·)))(x) dt` (each one
  `IntervalIntegrable`, stated) to `(φ_e ∗ P̄(s', ·) − φ_e ∗ P̄(s, ·))(x)` (a genuine integral,
  `Integrable` stated), which is what "sending T → ∞ and using (9.3)" uses.
* Convergence in probability (restatement b23r): the limit `T → ∞` is stated in probability under
  the law `P` (`TendstoInMeasure P`), for every `x` and `s, s' > 0`. The almost sure limit of the
  first version (562e716a) is not reached by the printed tools: under the Duhamel identity it
  amounts to the decay at unit scale of the oscillation of `P(T)φ_e`, which Proposition E.1 does
  not give (cf. erratum L92-grad: the `L∞` gradient bounds fail for measurable `a`). The only
  use, (9.69) (AKM.txt 23239–23256), is a bound `O_σ(C)` for each `x, s, s'`, and such bounds
  pass to limits in probability (Fatou along an almost surely convergent subsequence), so the
  convergence in probability is what "sending T → ∞ and using (9.3)" needs there.
* The integrability conjuncts hold almost surely in `a`, for every `x` and `s, s' > 0`: `φ_e`
  enters only integrated against the smooth `P̄`, and `u_e(t, y)` is the pointwise formula (9.2),
  so no value of an a.e.-class is evaluated at a point.
* Standing assumptions `2 ≤ d` (AKM.txt 523) and `1 ≤ Λ`, as in b25 (lc-chk NOTE, coord-check-b23).

Open input (b23): a hypothesis of Lemma 9.14 for d = 2 ((9.65), AKM.txt 23239-23256); proof card c80
(a filled gap: the identity is only stated "formally" in the print). -/
def correctorRepresentation_9_3_statement (d : ℕ) (Λ : ℝ) : Prop :=
  2 ≤ d → 1 ≤ Λ → ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
    IsGreenFunctionData P G DxG DyG → ∀ (e : Vec d) (φ : Corrector P e),
      (∀ᵐ a ∂P, ∀ x : Vec d, ∀ s s' : ℝ, 0 < s → 0 < s' →
        Integrable (fun y => φ.potential a y *
          (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
            homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) ∧
        (∀ T : ℝ, 0 < T → IntervalIntegrable (fun t =>
          ∫ y, semigroupSolution (fun a y => (a y).mulVec e) DyG a t y *
            (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
              homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) volume 0 T)) ∧
      ∀ x : Vec d, ∀ s s' : ℝ, 0 < s → 0 < s' →
        TendstoInMeasure P (fun (T : ℝ) a => ∫ t in (0 : ℝ)..T,
            ∫ y, semigroupSolution (fun a y => (a y).mulVec e) DyG a t y *
              (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
                homogenizedHeatKernel (homogenizedMatrix P) s (x - y)))
          atTop
          (fun a => ∫ y, φ.potential a y *
            (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
              homogenizedHeatKernel (homogenizedMatrix P) s (x - y)))

end QSH
