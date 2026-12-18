import QuantitativeStochasticHomogenization.Ch04.Sec02.Theorem46Corner2

/-!
# Proposition 4.11 (Localization estimates), in the range of its proof

Armstrong–Kuusi–Mourrat, Proposition 4.11 (pp. 132–133): "For every s ∈ (0, ∞), α ∈ (0, d/s)
and δ, η > 0, Fluc(s, α) ⟹ Loc(s, δ, (α(1 + δ) + δ) ∧ d/s − η)."

The printed proof (Section 4.4) fixes (4.84) (p. 155), "s ∈ (0, 2), α ∈ (0, d/2]", on
top of Section 4.3's (4.32). The corrected theorem covers `s ∈ (0, 2)` and `α ∈ (0, d/s)`
(erratum E-4.11-range).

* `uniformLocalizationEstimates_proofRange`: Proposition 4.11 with the localization by measurable
  fields and the local σ-algebras of (0.9), constants chosen before the law, for
  `s ∈ (0, 2)`, `α ∈ (0, d/2]`. By the printed route: Lemmas 4.21-4.22 on the classes `FlucLaw`
  (`flucApproximationEstimates_holds`) give the localized energies
  (`pilotLocalizationEstimatesAll_of_flucApproximation`), and one localized family gives the
  localized field (`locFieldEstimateAt_of_localizedFamily`, as in
  `uniformLocalizationEstimates_of_pilot`).
* `uniformLocalizationEstimates_sLtTwo`: the full corrected exponent range, using the
  extended fluctuation approximation estimates.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **Proposition 4.11 (Localization estimates)** (pp. 132–133), with the localization by
measurable fields and the local σ-algebras of (0.9) and constants chosen before the law: for
`s ∈ (0, 2)`, `α ∈ (0, d/2]`, `δ, η > 0` and every constant `C` of `Fluc(s, α)` there is `D` such
that `Fluc(s, α)` with constant `C` gives `Loc(s, δ, (α(1+δ) + δ) ∧ d/s - η)` with constant `D`,
for every bounded jointly measurable version of `J₁` under every law satisfying the assumptions.

This is the range of (4.84) and (4.32) used in the printed proof. The larger range
`α ∈ (d/2, d/s)` is covered by `uniformLocalizationEstimates_sLtTwo` below. In the
excluded regime `s ≥ 2` of E-4.11-range, the proof of (4.64) would require a minimal
scale with `t ≥ sd/2 ≥ d`. -/
theorem uniformLocalizationEstimates_proofRange {d : ℕ} {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {s α δ η C : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2)
    (hδ : 0 < δ) (hη : 0 < η) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α C →
        LocFieldEstimateAt P localSigma J s δ (min (α * (1 + δ) + δ) ((d : ℝ) / s) - η) D := by
  obtain ⟨αc, σ, θ, C₀, D, hσ, hθ, hC₀, hD, hloc⟩ :=
    pilotLocalizationEstimatesAll_of_flucApproximation hΛ (flucApproximationEstimates_holds hd hΛ)
      s α δ η C hs0 hs2 hα0 hα hδ hη hC
  obtain ⟨W⟩ := nonempty_localizedFamily d Λ δ (min (α * (1 + δ) + δ) ((d : ℝ) / s) - η) αc hσ hθ
    hC₀.le
  refine ⟨max D ((|Λ| + 1) * 2 ^ |min (α * (1 + δ) + δ) ((d : ℝ) / s) - η| /
    Real.log 2 ^ s⁻¹), lt_max_of_lt_left hD, fun P hP J hJ hF => ?_⟩
  have := hP.1
  exact locFieldEstimateAt_of_localizedFamily (by linarith) hs0 hσ hθ hC₀ hD hJ W
    (hloc P hP J hJ hF W)

/-- **Proposition 4.11 (Localization estimates)** (pp. 132–133), as corrected by erratum
E-4.11-range (only `s ⩾ 2` is excluded): with the localization by measurable fields and the local
σ-algebras of (0.9) and constants chosen before the law, for `s ∈ (0, 2)`, `α ∈ (0, d/s)`,
`δ, η > 0` and every constant `C` of `Fluc(s, α)` there is `D` such that `Fluc(s, α)` with
constant `C` gives `Loc(s, δ, (α(1+δ) + δ) ∧ d/s - η)` with constant `D`.
The printed route re-run at `α ∈ (d/2, d/s)` (`flucApproximationEstimatesExt_holds`): Lemma 4.13
with (4.43) at the rate `r^{-max(d, α)}`, Lemmas 4.16-4.17 with the minimal scale `Y_t`,
`t = s·max(α, d/2)` (Filled gap, Lemma 4.17), Lemma 4.21 with the `m` of `exponents_421_ext`. It
contains `uniformLocalizationEstimates_proofRange` (`α ≤ d/2`). -/
theorem uniformLocalizationEstimates_sLtTwo {d : ℕ} {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {s α δ η C : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hαs : α < (d : ℝ) / s)
    (hδ : 0 < δ) (hη : 0 < η) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α C →
        LocFieldEstimateAt P localSigma J s δ (min (α * (1 + δ) + δ) ((d : ℝ) / s) - η) D := by
  obtain ⟨αc, σ, θ, C₀, D, hσ, hθ, hC₀, hD, hloc⟩ :=
    localizationEstimates_of_flucApproximationExt hΛ (flucApproximationEstimatesExt_holds hd hΛ)
      hs0 hs2 hα0 hαs hδ hη hC
  obtain ⟨W⟩ := nonempty_localizedFamily d Λ δ (min (α * (1 + δ) + δ) ((d : ℝ) / s) - η) αc hσ hθ
    hC₀.le
  refine ⟨max D ((|Λ| + 1) * 2 ^ |min (α * (1 + δ) + δ) ((d : ℝ) / s) - η| /
    Real.log 2 ^ s⁻¹), lt_max_of_lt_left hD, fun P hP J hJ hF => ?_⟩
  have := hP.1
  exact locFieldEstimateAt_of_localizedFamily (by linarith) hs0 hσ hθ hC₀ hD hJ W
    (hloc P hP J hJ hF W)

end QSH
