import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec03.Lemma89

/-!
# Section 8.3: statements of Theorem 8.7 and Remark 8.8

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.3 (A Parabolic `C^{0,1}`-Type Estimate). Book lines are those of the text
extraction of AKM.

Conventions of Sections 8.1–8.2 (`Ch08/Sec01/ParabolicSolutions.lean`,
`Ch08/Sec02/Statements.lean`) and of the proved Lemma 8.9 (`Ch08/Sec03/Lemma89.lean`):
space-time points `(x, t)`, space first; `Q_r = B_r × (-r², 0]` is `parabolicCylinder d r`;
`H¹_par(Q_r)` is `PDE.ParH1Function (ball 0 r) (Ioc (-(r ^ 2)) 0)`; a weak solution of
`∂ₜu - ∇·(a∇u) = 0` in `Q_r` is `IsParabolicSolution a (ball 0 r) (Ioc (-(r ^ 2)) 0) u 0`; the
normalized norms are `scalarRms`/`vectorRms`; the random form follows `theorem_3_3` (an a.e.
statement in the coefficient field, a real-valued scale `X ≥ 1` with `X ≤ O_s(C)`).

In Theorem 8.7 and in the two tools of its proof (the caloric approximation and the interior
Meyers estimate) the solution `u` is taken on the open time interval `(-R², 0)`,
`PDE.ParH1Function (ball 0 R) (Ioo (-(R ^ 2)) 0)`. This is stronger than the print (an element of
`H¹_par(Q_R)` restricts to the open interval), it matches the Section 8.5 use of (8.24) on the
backward cylinders, and the restriction of such a `u` to every smaller `Q_r` is again of this
form, so the proof needs no weak continuity of `u` at the final time.

Statements (as `Prop`s):

* `theorem_8_7_statement`: Theorem 8.7, (8.22)–(8.24);
* `remark_8_8_statement`: Remark 8.8, (8.24) and (8.25) under the one random scale of Theorem 8.7;
* `remark_8_8_of_estimate_statement`: the deterministic step of Remark 8.8, (8.24) at the scales
  `[X, R]` implies (8.25);
* `equation_8_26_statement`, `equation_8_27_statement`: the two auxiliary bounds (8.26) and (8.27)
  of Remark 8.8;
* `section_8_3_caloric_approximation_statement`: the parabolic form of Proposition 3.2 (caloric
  approximation), the input of Lemma 8.9 in the proof of Theorem 8.7. The book gives no proof of
  Theorem 8.7 and does not state this step;
* `interior_parabolic_meyers_statement` and `cauchy_dirichlet_existence_statement`: the two tools of
  that step that are missing from the library (interior Meyers estimate for `∂ₜ - ∇·a∇`, and existence
  for the Cauchy–Dirichlet problem with a constant matrix).

Lemma 8.9 is `lemma_8_9` (and `lemma_8_9_halfCylinder`), proved; Lemma 8.11 for `k = 1` is
`lemma_8_11_one`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

/-- **Theorem 8.7** (parabolic `C^{0,1}`-type estimate), (8.22)–(8.24), AKM 19483-19498: "Fix
`s ∈ (0, d)`. There exist a constant `C(s, d, Λ) < ∞` and a random variable `X_s : Ω → [1, ∞]`
satisfying `X_s = O_s(C)` (8.22) such that the following holds: for every `R ⩾ X_s` and weak solution
`u ∈ H¹_par(Q_R)` of `∂_t u − ∇·(a∇u) = 0` in `Q_R` (8.23), we have, for every `r ∈ [X_s, R]`, the
estimate `r⁻¹ ‖u − (u)_{Q_r}‖_{L̲²(Q_r)} ⩽ C R⁻¹ ‖u − (u)_{Q_R}‖_{L̲²(Q_R)}` (8.24)."

No printed proof; the proof of Theorem 3.3 transposed, as the book indicates ("The proof of
Theorem 8.7 requires the following parabolic version of Lemma 3.4", AKM 19589): the caloric
approximation `section_8_3_caloric_approximation_statement` (from Theorem 8.3, in place of
Proposition 3.2) and `lemma_8_9_halfCylinder` (in place of Lemma 3.4).

Differences with the print, as in `theorem_3_3`: the estimate holds for almost every coefficient
field (the print's `X_s` takes the value `∞` on the exceptional set) and `X_s` is real valued;
`Λ > 1` (the hypothesis of the library's corrector bounds, as `theorem_2_18`, `theorem_3_3` and
`theorem_8_3_random_statement`); `d ≥ 2` (book-wide). The solution `u` is taken on the open time
interval `(-R², 0)` (stronger than the print, see the module docstring). The coefficient field does
not depend on time, as in (8.1). The statement is at the origin; the later use at the cylinders
`Q_r(t, x)` (Theorem 8.15) goes through time translation (free, `a` does not depend on `t`) and the
lattice translations of the stationarity assumption, as `LipschitzEstimateAt.of_translate` does for
Theorem 3.3. -/
def theorem_8_7_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∀ s : ℝ, 0 < s → s < d →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
    ∀ R : ℝ, X a ≤ R →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioo (-(R ^ 2)) 0) u (fun _ => 0) →
      ∀ r : ℝ, X a ≤ r → r ≤ R →
        1 / r * scalarRms volume (parabolicCylinder d r)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d r, u.toFun y) ≤
          C / R * scalarRms volume (parabolicCylinder d R)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y)

/-- **Remark 8.8**, (8.24) and (8.25), AKM 19502-19513: "We can combine (8.24) with the parabolic
version of the Caccioppoli inequality (Lemma 8.1), the time slice lemma (Lemma 8.2) and the Poincaré
inequality to deduce the following estimate: for every `R ⩾ X_s`, weak solution `u ∈ H¹_par(Q_R)` of
(8.23) and `r ∈ [X_s, ½R]`, `sup_{t ∈ (−¼r², 0)} ‖∇u(t, ·)‖_{L̲²(B_{r/2})} ⩽ C ‖∇u‖_{L̲²(Q_R)}`
(8.25)."

The `X_s` of (8.25) is that of Theorem 8.7, so the statement gives one random scale `X ≥ 1` with
`X ≤ O_s(C)` above which both (8.24) (for every weak solution on `B_R × (-R², 0)`, as in
`theorem_8_7_statement`) and (8.25) (for every weak solution `u ∈ H¹_par(Q_R)`) hold. Its proof is
Theorem 8.7 followed by the deterministic step `remark_8_8_of_estimate_statement`, which is the
book's argument (AKM 19517-19588).

Differences with the print: those of `theorem_8_7_statement`; the supremum over `t` is an
essential supremum (an estimate for almost every `t`), since `∇u` is defined up to null sets of
`Q_R`, as in `lemma_8_2`. -/
def remark_8_8_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∀ s : ℝ, 0 < s → s < d →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
    ∀ R : ℝ, X a ≤ R →
    (∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioo (-(R ^ 2)) 0) u (fun _ => 0) →
      ∀ r : ℝ, X a ≤ r → r ≤ R →
        1 / r * scalarRms volume (parabolicCylinder d r)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d r, u.toFun y) ≤
          C / R * scalarRms volume (parabolicCylinder d R)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y)) ∧
    (∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioc (-(R ^ 2)) 0) u (fun _ => 0) →
      ∀ r : ℝ, X a ≤ r → r ≤ R / 2 →
        ∀ᵐ t ∂(volume.restrict (Ioo (-(r ^ 2) / 4) (0 : ℝ))),
          vectorRms volume (ball (0 : Vec d) (r / 2)) (fun x => u.grad (x, t)) ≤
            C * vectorRms volume (parabolicCylinder d R) u.grad)

/-- **The deterministic step of Remark 8.8**, AKM 19517-19528: "To see this, we first use Lemmas 8.1
and 8.2 to get `sup_{t ∈ (−¼r², 0)} ‖∇u(t, ·)‖_{L̲²(B_{r/2})} ⩽ C ‖∇u‖_{L̲²(Q_r)} ⩽
C r⁻¹ ‖u − (u)_{Q_{2r}}‖_{L̲²(Q_{2r})}`. Thus the left-hand side of (8.25) can be estimated by the
left-hand side of (8.24) (up to replacing `r` by `2r`). It remains to show that the right-hand side
of (8.24) can be estimated by the right-hand side of (8.25), and for this it suffices by the Poincaré
inequality in `B_R` to show that …"

Not a printed statement: the deterministic content of the remark's proof. For `d ≥ 1`, `Λ ≥ 1`
and `C₀ > 0` there is `C(C₀, d, Λ)` such that, for every coefficient field `a`, `1 ≤ X ≤ R` and
weak solution `u ∈ H¹_par(Q_R)` of `∂ₜu - ∇·(a∇u) = 0` satisfying (8.24) with the constant `C₀` at
every scale `r ∈ [X, R]`, the bound (8.25) holds at every scale `r ∈ [X, R/2]`. The book's proof:
Lemmas 8.2 and 8.1 on `Q_r ⊆ Q_{2r}`, (8.24) at `2r`, and the parabolic Poincaré inequality on `Q_R`
(spatial Poincaré and (8.26)). -/
def remark_8_8_of_estimate_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 0 < d → 1 ≤ Λ → ∀ C₀ : ℝ, 0 < C₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (X R : ℝ), 1 ≤ X → X ≤ R →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioc (-(R ^ 2)) 0) u (fun _ => 0) →
      (∀ r : ℝ, X ≤ r → r ≤ R →
        1 / r * scalarRms volume (parabolicCylinder d r)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d r, u.toFun y) ≤
          C₀ / R * scalarRms volume (parabolicCylinder d R)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y)) →
      ∀ r : ℝ, X ≤ r → r ≤ R / 2 →
        ∀ᵐ t ∂(volume.restrict (Ioo (-(r ^ 2) / 4) (0 : ℝ))),
          vectorRms volume (ball (0 : Vec d) (r / 2)) (fun x => u.grad (x, t)) ≤
            C * vectorRms volume (parabolicCylinder d R) u.grad

/-- **(8.26)**, AKM 19533-19536: "By the triangle inequality, this reduces simply to the statement
that `R⁻² ∫_{−R²}^0 |(u(t, ·))_{B_R} − (u)_{Q_R}|² dt ⩽ C R² ‖∇u‖²_{L̲²(Q_R)}` (8.26)."

For `d ≥ 1` and `Λ ≥ 1` there is `C(d, Λ)` such that, for every coefficient field `a`, `R > 0` and
weak solution `u ∈ H¹_par(Q_R)` of `∂ₜu - ∇·(a∇u) = 0` in `Q_R`, the bound (8.26) holds. The time
slices are those of the weakly continuous representative (`u.toFun`); `R⁻² ∫_{-R²}^0` is the average
over `(-R², 0]`. -/
def equation_8_26_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 0 < d → 1 ≤ Λ →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (R : ℝ), 0 < R →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioc (-(R ^ 2)) 0) u (fun _ => 0) →
      ⨍ t in Ioc (-(R ^ 2)) (0 : ℝ),
          ((⨍ x in ball (0 : Vec d) R, u.toFun (x, t)) -
            ⨍ z in parabolicCylinder d R, u.toFun z) ^ 2 ≤
        C * R ^ 2 * vectorRms volume (parabolicCylinder d R) u.grad ^ 2

/-- **(8.27)**, AKM 19540-19560: "To prove (8.26), select `ϕ ∈ C_c^∞(B_R)` with `∫_{B_R} ϕ = 1` and
`‖∇ϕ‖_{L^∞(B_R)} ⩽ C R^{−(d+1)}`. … In particular,
`sup_{t₁, t₂ ∈ (−R², 0)} R⁻¹ |∫_{B_R} ϕ u(t₁, ·) − ∫_{B_R} ϕ u(t₂, ·) dx| ⩽ C ‖∇u‖_{L²(Q_R)}` (8.27)."

For `d ≥ 1` and `Λ ≥ 1` there is `C(d, Λ)` such that, for every coefficient field `a`, `R > 0`,
`K ≥ 0`, `ϕ ∈ C¹_c(B_R)` with `|∇ϕ| ≤ K R^{-(d+1)}`, and weak solution `u ∈ H¹_par(Q_R)` of
`∂ₜu - ∇·(a∇u) = 0`, for all `t₁, t₂ ∈ (-R², 0)`,
`R⁻¹ |∫_{B_R} ϕ u(t₁, ·) - ∫_{B_R} ϕ u(t₂, ·)| ≤ C K ‖∇u‖_{L̲²(Q_R)}`.

Differences with the print: the bound is stated for every such `ϕ`, with the constant `K` of
`‖∇ϕ‖_{L^∞} ≤ K R^{-(d+1)}` explicit (the print selects one `ϕ` with `∫ ϕ = 1`, which (8.27) does
not use); `C¹` instead of `C^∞`; the time slices are those of the weakly continuous representative.
The print's right side `C ‖∇u‖_{L²(Q_R)}` is read with the normalized norm, which is what its proof
gives (`∫_{Q_R} |∇u| ≤ |Q_R| ‖∇u‖_{L̲²(Q_R)}` and `|Q_R| R^{-(d+1)} = c_d R`). -/
def equation_8_27_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 0 < d → 1 ≤ Λ →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (R K : ℝ), 0 < R → 0 ≤ K →
    ∀ ϕ : Vec d → ℝ, ContDiff ℝ 1 ϕ → HasCompactSupport ϕ → tsupport ϕ ⊆ ball (0 : Vec d) R →
      (∀ x, euclideanNorm (gradient ϕ x) ≤ K * R ^ (-((d : ℝ) + 1))) →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioc (-(R ^ 2)) 0) u (fun _ => 0) →
      ∀ t₁ ∈ Ioo (-(R ^ 2)) (0 : ℝ), ∀ t₂ ∈ Ioo (-(R ^ 2)) (0 : ℝ),
        1 / R * |(∫ x in ball (0 : Vec d) R, ϕ x * u.toFun (x, t₁)) -
            ∫ x in ball (0 : Vec d) R, ϕ x * u.toFun (x, t₂)| ≤
          C * K * vectorRms volume (parabolicCylinder d R) u.grad

/-- **Caloric approximation**, the parabolic form of Proposition 3.2 (not printed). The book, AKM
19589: "The proof of Theorem 8.7 requires the following parabolic version of Lemma 3.4." The proof of
Theorem 8.7 is omitted in the book; this is the input of Lemma 8.9 in the route of Theorem 3.3, the
parabolic form of Proposition 3.2 (AKM 5415-5432).

For `d ≥ 2` and `Λ > 1` there is `α(d, Λ) > 0` such that, for `s ∈ (0, d)`, there is `C(s, d, Λ)`
such that, for every law `P` satisfying the assumptions, there is `X_s ≥ 1` with `X_s ≤ O_s(C)`
such that, for almost every `a`, every `R ≥ X_s` and every weak solution `u` of
`∂ₜu - ∇·(a∇u) = 0` on `B_R × (-R², 0)`, there is a weak solution `w ∈ H¹_par(Q_{R/2})` of
`∂ₜw - ∇·(ā∇w) = 0` in `Q_{R/2}` with `‖u - w‖_{L̲²(Q_{R/2})} ≤ C R^{-α(d-s)} ‖u - (u)_{Q_R}‖_{L̲²(Q_R)}`.

This is the hypothesis of `lemma_8_9_halfCylinder` at the scale `R`, with `ā = homogenizedMatrix P`;
the restriction of `u` to every `B_r × (-r², 0)`, `r ≤ R`, is again of the form taken here.
Proof route (that of `proposition_3_2` from `theorem_2_18`): the interior parabolic Meyers estimate
(`interior_parabolic_meyers_statement`, in the form (3.14)) puts `f = u - (u)_{Q_R}` in
`W^{1,2+δ}_par(Q_{R/2})` with norm `≤ C ‖u - (u)_{Q_R}‖_{L̲²(Q_R)}` (also the `L^{2+δ}` norm of `f`
itself); `w` is the solution of the Cauchy–Dirichlet problem for `ā` on `Q_{R/2}` with data `f`
(`cauchy_dirichlet_existence_statement`); then `theorem_8_3_random_statement` after the parabolic
dilation `(x, t) ↦ (x/R, t/R²)` (`ε = 1/R`, `U = B_{1/2} ⊆ □₀`, `I = (-1/4, 0)`), with `u` itself the
heterogeneous solution (`u - f` is constant). -/
def section_8_3_caloric_approximation_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ →
  ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → s < d →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
    ∀ R : ℝ, X a ≤ R →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioo (-(R ^ 2)) 0) u (fun _ => 0) →
      ∃ w : PDE.ParH1Function (ball (0 : Vec d) (R / 2)) (Ioc (-((R / 2) ^ 2)) 0),
        PDE.IsParabolicWeakSolution (fun _ => homogenizedMatrix P) (ball (0 : Vec d) (R / 2))
          (Ioc (-((R / 2) ^ 2)) 0) w ∧
        scalarRms volume (parabolicCylinder d (R / 2)) (fun z => u.toFun z - w.toFun z) ≤
          C * R ^ (-(α * ((d : ℝ) - s))) * scalarRms volume (parabolicCylinder d R)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y)

/-- **Interior parabolic Meyers estimate** (missing tool, not in the book). The elliptic model is
(3.14), AKM 5434-5440, in the proof of Proposition 3.2: "We first apply the interior Meyers estimate
(Theorem C.1), which states that there exist `δ(d, Λ) > 0` and `C(d, Λ) > 0` such that, for every
`u ∈ H¹(B_R)` satisfying (3.12), we have that `∇u ∈ L^{2+δ}(B_{R/2})` and
`‖∇u‖_{L^{2+δ}(B_{R/2})} ⩽ C R⁻¹ ‖u − (u)_{B_R}‖_{L²(B_R)}` (3.14)."

The parabolic form: for `d ≥ 2` and `Λ ≥ 1` there are `δ(d, Λ) > 0` and `C(d, Λ)` such that, for
every coefficient field `a`, `R > 0` and weak solution `u` of `∂ₜu - ∇·(a∇u) = 0` on
`B_R × (-R², 0)`, `‖∇u‖_{L̲^{2+δ}(Q_{R/2})} ≤ C R⁻¹ ‖u - (u)_{Q_R}‖_{L̲²(Q_R)}`. -/
def interior_parabolic_meyers_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ →
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (a : CoefficientField d Λ) (R : ℝ), 0 < R →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioo (-(R ^ 2)) 0) u (fun _ => 0) →
      spaceTimeMeanLpNorm (parabolicCylinder d (R / 2)) (ENNReal.ofReal (2 + δ))
          (fun z => euclideanNorm (u.grad z)) ≤
        ENNReal.ofReal (C / R * scalarRms volume (parabolicCylinder d R)
          (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y))

/-- **Existence for the Cauchy–Dirichlet problem** with a constant matrix (missing tool, not
printed). Theorem 8.3 (AKM 19061-19066) and its use for Theorem 8.7 presuppose the homogenized
solution "`u ∈ f + H¹_par,⊔(I × U)`" of the Cauchy–Dirichlet problem. For a bounded open `U`,
`t₀ < t₁`, a symmetric `A` with `1 ≤ A ≤ Λ` and data `f ∈ W^{1,2}_par(I × U)` with `∂ₜf = ∇·G`
(`IsParabolicW1pData` with `p = 2`), there is `u ∈ H¹_par(I × U)` with `u - f ∈ H¹_par,⊔(I × U)`
solving `∂ₜu - ∇·(A∇u) = 0` in `I × U` (Lions' theorem for `z = u - f`:
`∂ₜz - ∇·A∇z = ∇·(A∇f - G)` with `z(t₀) = 0`). -/
def cauchy_dirichlet_existence_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 1 ≤ Λ →
  ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U →
  ∀ t₀ t₁ : ℝ, t₀ < t₁ →
  ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
  ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) 2 f G →
    ∃ u : PDE.ParH1Function U (Ioo t₀ t₁),
      IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
        (fun z => u.grad z - f.grad z) ∧
      IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => A.mulVec (u.grad z))

end QSH
