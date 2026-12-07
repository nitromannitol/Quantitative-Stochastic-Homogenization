import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved
import QuantitativeStochasticHomogenization.Ch05.Sec03.UniformEnergyEstimate

/-!
# Theorem 4.6 (ii) with the constant chosen before the law

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.2, Theorem 4.6 (ii): `|E[J₁(Φ_{z,r}, p, q)] − (½ p·āp + ½ q·ā⁻¹q − p·q)| ≤ C r^{-d}`.

The proof composes results proved elsewhere, as in the book: `Fluc(s, d/2)` with one constant for
every law (`exists_uniform_flucEstimateAt_half_dim`, from Propositions 4.10–4.12 at the exponents of
the bootstrap), and the expectation estimate (4.70) at the exponent `α = d/2`
(`uniformExpectationEstimates_holds`), which gives the rate `r^{-2α} = r^{-d}`. The module lies in
Chapter 5 because those inputs are assembled in `Ch05/Sec04/FrozenProved.lean`.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **Theorem 4.6 (ii) with the constant chosen before the law**: for `d ≥ 2` and `Λ > 1` there
is `C(d, Λ) > 0` such that for every law satisfying the assumptions, every homogenization datum `S`,
`z`, `r ≥ 1` and `p, q` in the open unit ball, `J₁(Φ_{z,r}, p, q)` is integrable and
`|E[J₁(Φ_{z,r}, p, q)] − (½ p·āp + ½ q·ā⁻¹q − p·q)| ≤ C r^{-d}`. -/
def UniformExpectationJ1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
    ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
      euclideanNorm p < 1 → euclideanNorm q < 1 →
      Integrable (fun a => J1Heat a z r p q) P ∧
      |(∫ a, J1Heat a z r p q ∂P) - homogenizedJ1 S.homogenized p q| ≤ C * r ^ (-(d : ℝ))

/-- **Theorem 4.6 (ii)** holds. -/
theorem uniformExpectationJ1_holds : UniformExpectationJ1 := by
  intro d hd Λ hΛ
  have hG := uniformGaussianInputs_holds hd hΛ
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb2 : 0 < (d : ℝ) / 2 := by linarith
  obtain ⟨CF, hCF, hF⟩ := exists_uniform_flucEstimateAt_half_dim hd
    (hG.uniformBaseFluctuation hd hΛ) (uniformImprovementOfAdditivity_holds hd hΛ)
    (uniformLocalizationEstimates_holds hd hΛ) one_pos one_lt_two
  obtain ⟨D, hD, hE⟩ := uniformExpectationEstimates_holds hd hΛ 1 ((d : ℝ) / 2) CF one_pos
    one_lt_two hb2 le_rfl hCF
  refine ⟨D, hD, fun P hP S z r hr p q hp hq => ?_⟩
  have := hP.1
  obtain ⟨J, hJ⟩ := (hG.hasJointHeatVersion hd hΛ P hP).exists_isBoundedJointVersion (by omega)
  have he : (fun a => J a z r p q) =ᵐ[P] fun a => J1Heat a z r p q :=
    hJ.2.2.mono fun a ha => ha z r p q
  obtain ⟨hI, -⟩ := hF P hP J hJ z r hr p q hp hq
  refine ⟨(integrable_congr he).1 hI, ?_⟩
  have h1 := hE P hP S J hJ (hF P hP J hJ) z r hr p q hp hq
  rw [show 2 * ((d : ℝ) / 2) = d by ring] at h1
  exact h1

end QSH

end
