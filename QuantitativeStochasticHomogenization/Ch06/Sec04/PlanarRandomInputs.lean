import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationLog
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrector

/-!
# Section 6.4, `d = 2`: the two inputs of the random forms, as printed

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*.
In `d = 2`, the bound (6.25) of Remark 6.5, `X_{ε,p} ≤ O_s(C |log ε|^{1/2})`, which the random
forms of Theorem 6.17 and Proposition 6.19 use, is obtained "By Theorem 4.1, Proposition 6.2 and
Lemma A.4" (AKM 15715-15726). Its `d = 2` part rests on two printed estimates, stated here as
propositions:

* `theorem_4_1_oscillation_sqrtLog_statement`: (4.7) of Theorem 4.1 (AKM 8249-8292), with the
  printed factor `log^{1/2}`. The library proves it with `log` in place of `log^{1/2}`
  (`theorem_4_1_oscillation_log`); the printed form rests on Proposition 4.27.
* `proposition_6_2_oscillation_sqrtLog_statement`: (6.16) of Proposition 6.2 (AKM 15582-15616).

Through these, (4.7) bounds the corrector `φ^ε = φ(·/ε) − (φ ∗ Φ_{1/ε})(0)` on each cube
`z + 2ε□₀`, `z ∈ B₁`, by `O_s(C log^{1/2}(1/ε))` (comparing the Gaussian averages at `z/ε` and scale
`1` with the one at `0` and scale `1/ε`), and (6.16) does the same for the flux corrector.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **Theorem 4.1, (4.7)**, as printed (`d = 2`). AKM 8249-8250 and 8285-8292: "Theorem 4.1
Fix `s < 2`. There exists `C(s, d, Λ) < ∞` such that, for every `r ⩾ 1`, `x ∈ ℝ^d` and
`e ∈ B₁`, [...]
In dimension `d = 2`, there exists `C(s, d, Λ) < ∞` such that, for every `r ∈ [2, ∞)`, `R ∈ [r, ∞)`
and `x, y ∈ ℝ^d`, we have [...]
`|(φ_e ∗ Φ_r)(x) − (φ_e ∗ Φ_R)(y)| ⩽ O_s(C log^{1/2}(2 + (R + |x − y|)/r))`. (4.7)"

For `s ∈ (0, 2)` and `Λ ≥ 1` there is `C` such that for every law satisfying (0.10)-(0.11), every
choice of correctors, every `e ∈ B₁`, `2 ≤ r ≤ R` and `x, y ∈ ℝ²`, the two heat averages exist
almost surely and their difference is `O_s(C log^{1/2}(2 + (R + |x − y|)/r))`. -/
def theorem_4_1_oscillation_sqrtLog_statement : Prop :=
  ∀ (Λ s : ℝ), 1 ≤ Λ → 0 < s → s < 2 →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
    ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
    ∀ (r R : ℝ), 2 ≤ r → r ≤ R → ∀ x y : Vec 2,
      (∀ᵐ a ∂P, Integrable (fun z => heatKernel x r z * (S.corrector e).potential a z) volume ∧
        Integrable (fun z => heatKernel y R z * (S.corrector e).potential a z) volume) ∧
      AEOsBound P (fun a => |(∫ z, heatKernel x r z * (S.corrector e).potential a z) -
          ∫ z, heatKernel y R z * (S.corrector e).potential a z|)
        s (C * Real.sqrt (Real.log (2 + (R + euclideanNorm (x - y)) / r)))

/-- **Proposition 6.2, (6.16)**, as printed (`d = 2`). AKM 15600-15609: "In dimension `d = 2`, for
each `s ∈ (0, 2)`, there exists `C(s, d, Λ) < ∞` such that, for every `e ∈ ∂B₁`, `1 ⩽ r < R/√2`
and `x ∈ ℝ^d`, [(6.15)] and
`|(S_e ∗ Φ_r)(x) − (S_e ∗ Φ_R)(y)| ⩽ O_s(C log^{1/2}(2 + (R + |x − y|)/r))`. (6.16)"

The print quantifies `x` only; `y ∈ ℝ²` is quantified as in (4.7). For `Λ ≥ 1` and `s ∈ (0, 2)`
there is `C` such that for every law satisfying (0.10)-(0.11), every unit slope `e`, corrector `φ`
and flux corrector `S` of `φ`, `1 ≤ r < R/√2` and `x, y ∈ ℝ²`, the heat averages of the entries of
`S` exist almost surely and the difference of the two averaged matrices is
`O_s(C log^{1/2}(2 + (R + |x − y|)/r))` (Frobenius norm). -/
def proposition_6_2_oscillation_sqrtLog_statement : Prop :=
  ∀ (Λ s : ℝ), 1 ≤ Λ → 0 < s → s < 2 →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
    ∀ e : Vec 2, euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ),
    ∀ r R : ℝ, 1 ≤ r → r < R / Real.sqrt 2 → ∀ x y : Vec 2,
      (∀ᵐ a ∂P, ∀ j k : Fin 2,
        Integrable (fun z => heatKernel x r z * S.potential a z j k) volume ∧
          Integrable (fun z => heatKernel y R z * S.potential a z j k) volume) ∧
      AEOsBound P (fun a => frobeniusNorm (Matrix.of fun j k =>
          (∫ z, heatKernel x r z * S.potential a z j k) -
            ∫ z, heatKernel y R z * S.potential a z j k))
        s (C * Real.sqrt (Real.log (2 + (R + euclideanNorm (x - y)) / r)))

end QSH
