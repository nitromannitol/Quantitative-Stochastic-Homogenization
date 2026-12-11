import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved
import QuantitativeStochasticHomogenization.Ch04.Sec06.UniformCorrectorEstimates
import QuantitativeStochasticHomogenization.Frozen.NegativeSobolevCorrector
import QuantitativeStochasticHomogenization.Ch04.Sec06.UniformCommutatorLinear

/-!
# (4.126) at every stochastic exponent `s ∈ (0, 2)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 4.24, Stage A, (4.126) with `p = 2` and an integer `m > d/2`.

`negativeSobolevCorrectorAt_holds`: for `s ∈ [1, 2)` the statement is
`negativeSobolevCorrector_of_commutator_linearAt` at `t = s`, with the commutator and linear
estimates at `(s, d/2)` with constants chosen before the law
(`exists_uniform_commutator_linear_half_dim`); for `s ∈ (0, 1)` it is the case `t = 1` and
`OsBound.mono_exponent`, which multiplies the constant by `(2e - 1)^{1/s}`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **(4.126) at every `s ∈ (0, 2)`**: the frozen statement `Frozen.negativeSobolevCorrector`
with `OsBound P Z 1` replaced by `OsBound P Z s`; the datum `S` is chosen after the constant and
the law, as in the frozen statement. -/
def NegativeSobolevCorrectorAt : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 < Λ → 0 < s → s < 2 → ∀ m : ℕ, (d : ℝ) / 2 < m →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P,
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) ≤
            ENNReal.ofReal (Z a)

/-- The frozen statement E7 is the case `s = 1`. -/
theorem frozen_negativeSobolevCorrector_of_at (h : NegativeSobolevCorrectorAt) :
    QSH.Frozen.negativeSobolevCorrector :=
  fun d hd Λ hΛ m hm => h d hd Λ 1 hΛ one_pos one_lt_two m hm

/-- **(4.126) at every `s ∈ (0, 2)`**, with constants chosen before the law. -/
theorem negativeSobolevCorrectorAt_holds : NegativeSobolevCorrectorAt := by
  have hOs : ∀ t : ℝ, 1 ≤ t → t < 2 → NegativeSobolevCorrectorOs t := fun t ht ht2 =>
    negativeSobolevCorrector_of_commutator_linearAt ht ht2 fun d hd Λ hΛ => by
      obtain ⟨Cc, Cl, hCc, hCl, hP⟩ := exists_uniform_commutator_linear_half_dim hd hΛ
        (uniformGaussianInputs_holds hd hΛ) (uniformImprovementOfAdditivity_holds hd hΛ)
        (uniformLocalizationEstimates_holds hd hΛ) (by linarith) ht2
      exact ⟨Cc, Cl, hCc, hCl, hP⟩
  intro d hd Λ s hΛ hs0 hs2 m hm
  by_cases hs1 : 1 ≤ s
  · exact hOs s hs1 hs2 d hd Λ hΛ m hm
  · replace hs1 := not_le.mp hs1
    obtain ⟨C, hC, hP⟩ := hOs 1 le_rfl one_lt_two d hd Λ hΛ m hm
    have hκ : 0 < (2 * Real.exp 1 - 1) ^ s⁻¹ := by
      have : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact Real.rpow_pos_of_pos (by linarith) _
    refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * C, mul_pos hκ hC, fun P hPl => ?_⟩
    have := hPl.1
    obtain ⟨S, hS⟩ := hP P hPl
    refine ⟨S, fun e he ε hε hε2 => ?_⟩
    obtain ⟨Z, hZm, hZ, hae⟩ := hS e he ε hε hε2
    exact ⟨Z, hZm, by rw [mul_assoc]; exact hZ.mono_exponent hs0 hs1.le, hae⟩

end QSH
