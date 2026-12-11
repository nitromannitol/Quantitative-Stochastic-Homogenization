import QuantitativeStochasticHomogenization.Ch04.Sec02.Theorem46Uniform
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizedFamilyMeasurability

/-!
# Theorem 4.6 (iv) in the book's ranges, except one corner: the statement

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 4.6 (iv), with constants chosen before the law.

`UniformLocalizationJ1` is the statement with the hypothesis `¬ (s ≤ 1 ∧ d ≤ γ)`; it is proved in
`Ch04/Sec02/Theorem46Corner2.lean` (`uniformLocalizationJ1_holds`) from the statement without that
hypothesis (`uniformLocalizationJ1Full_holds`). This module keeps the tools used there:
`AEOsBound.mono_exponent` (`O_s ⟹ O_{s'}` for `s' ≤ s`) and the bound of `J₁` on the unit ball
(`aeOsBound_abs_J1Heat_sub_zero`), with which the localization `0` works below `r = 2`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **A smaller exponent for almost surely measurable variables.** If `X ≤ O_s(θ)` and
`0 < s' ≤ s`, then `X ≤ O_{s'}((2e - 1)^(1/s') θ)`. -/
theorem AEOsBound.mono_exponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {s s' θ : ℝ} (h : AEOsBound P X s θ) (hs' : 0 < s')
    (hss : s' ≤ s) : AEOsBound P X s' ((2 * Real.exp 1 - 1) ^ s'⁻¹ * θ) := by
  obtain ⟨Y, hXY, hY⟩ := h.exists_osBound
  exact (hY.mono_exponent hs' hss).aeOsBound_of_ae_eq hXY

/-- `J₁(Φ_{z,r}, p, q)` is `O_s(C)` for `p, q` in the open unit ball, with `C = (|Λ| + 1) /
(log 2)^{1/s}`. -/
theorem aeOsBound_abs_J1Heat_sub_zero (hd : 0 < d) (hΛ : 0 ≤ Λ) {s : ℝ} (hs : 0 < s)
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (z : Vec d) {r : ℝ}
    (hr : 0 < r) {p q : Vec d} (hp : euclideanNorm p < 1) (hq : euclideanNorm q < 1) :
    AEOsBound P (fun a => |J1Heat a z r p q - 0|) s ((|Λ| + 1) / Real.log 2 ^ s⁻¹) := by
  have hc : 0 < |Λ| + 1 := by positivity
  have hb : AEOsBound P (fun _ => |Λ| + 1) s ((|Λ| + 1) / Real.log 2 ^ s⁻¹) :=
    (osBound_of_le_const measurable_const hs hc
      (Filter.Eventually.of_forall fun _ => le_rfl)).aeOsBound_of_ae_eq Filter.EventuallyEq.rfl
  refine AEOsBound.of_le
    ((aestronglyMeasurable_J1Heat hΛ P z r hr p q).aemeasurable.sub measurable_const.aemeasurable
      |>.abs) hb (Filter.Eventually.of_forall fun a => ?_)
  simpa using abs_J1Heat_le_of_norm_lt_one hd a z r hp hq

/-- **Theorem 4.6 (iv)** in the book's ranges of `s ∈ (0, 2)`, `δ > 0` and
`ε > 0`, with constants chosen before the law, except for one corner. Put
`γ := d/s ∧ (d/2 (1 + δ) + δ) - ε`. There are `C(δ, ε, s, d, Λ)` and a function `J₁^{(δ)}` of the
coefficient field, which does not depend on the law, such that for every law satisfying the
assumptions, every `z`, `r ≥ 1` and `p, q` in the open unit ball `B₁`, `J₁^{(δ)}(z, r, p, q)` is
`F(B_{r^{1+δ}}(z))`-measurable and
`|J₁(Φ_{z,r}, p, q) - J₁^{(δ)}(z, r, p, q)| ≤ O_s(C r^{-γ})`, the difference being almost surely
measurable (Remark 5.17).

**The corner** `s ≤ 1` and `d ≤ γ` is excluded by the hypothesis `¬ (s ≤ 1 ∧ d ≤ γ)`; the
statement without it is `UniformLocalizationJ1Full` (`Ch04/Sec02/Theorem46Corner2.lean`). -/
def UniformLocalizationJ1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s δ ε : ℝ, 1 < Λ → 0 < s → s < 2 → 0 < δ → 0 < ε →
    ¬ (s ≤ 1 ∧ (d : ℝ) ≤ min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε) →
    ∃ C : ℝ, 0 < C ∧ ∃ Jδ : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ,
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
          euclideanNorm p < 1 → euclideanNorm q < 1 →
          @Measurable (CoefficientField d Λ) ℝ (localSigma (ball z (r ^ (1 + δ))))
            inferInstance (fun a => Jδ a z r p q) ∧
          AEOsBound P (fun a => |J1Heat a z r p q - Jδ a z r p q|) s
            (C * r ^ (-(min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε)))

end QSH
