import QuantitativeStochasticHomogenization.Ch04.Sec03.Proposition410Interpolation
import QuantitativeStochasticHomogenization.Ch04.Sec03.Proposition410Base

/-!
# Proposition 4.10 by the printed route, with constants chosen before the law

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Proposition 4.10 and its proof (pp. 147–149).

From the Gaussian inputs with constants chosen before the law, `Fluc(s, α)` gives `Add(s/2, 2α)`
by Lemma 4.17, (4.66) and (4.67) (`addEstimateAt_half_of_lemma_4_17`), and `Add(s, α + η)` with
`η = ½ min(β, (2 − s)/4)` by the interpolation (4.68)-(4.69) with Proposition 4.3 at the exponent
`t = d(2 + s)/4` and Lemma A.3 (i) (`addEstimateAt_improved_of_lemma_4_17`); here `β` is the rate
`μ(t)` of the Gaussian inputs. The result is the statement `UniformImprovementOfAdditivity`
(`uniformImprovementOfAdditivity_of_gaussianInputs_printed`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Proposition 4.10 with constants chosen before the law, by the printed route**: the
Gaussian inputs give `Fluc(s, α) ⟹ Add(s, α + η) ∧ Add(s/2, 2α)` with
`η = ½ min(μ(t), (2 − s)/4)`, `t = d(2 + s)/4`. -/
theorem uniformImprovementOfAdditivity_of_gaussianInputs_printed (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hG : UniformGaussianInputs d Λ) : UniformImprovementOfAdditivity d Λ := by
  intro s hs0 hs2
  obtain ⟨C, μ, CE, Ck, hCE, hCμ, hG⟩ := hG
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set t : ℝ := (d : ℝ) * (2 + s) / 4 with ht
  have ht0 : 0 < t := by rw [ht]; nlinarith
  have htd : t < d := by rw [ht]; nlinarith
  obtain ⟨hCt, hμt⟩ := hCμ t ht0 htd
  refine ⟨min (μ t) ((2 - s) / 4) / 2, by
    have := lt_min hμt (by linarith : (0 : ℝ) < (2 - s) / 4)
    linarith, fun α CF hα0 hα hCF => ?_⟩
  obtain ⟨D₁, hD₁, h1⟩ := addEstimateAt_improved_of_lemma_4_17 hd hΛ hs0 hs2 hα0 hα hCF hCt hμt
  obtain ⟨D₂, hD₂, h2⟩ := addEstimateAt_half_of_lemma_4_17 hd hΛ hs0 hs2 hα0 hα hCF
  refine ⟨max D₁ D₂, lt_max_of_lt_left hD₁, fun P hP J hJ hF => ?_⟩
  have := hP.1
  obtain ⟨S, -, -, hr⟩ := hG P hP
  have hA := S.homogenizedMatrixBounds (by linarith : (0 : ℝ) ≤ Λ)
  have hspan := ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S
  exact ⟨(h1 P hP S hA hspan (hr t ht0 htd) J hJ hF).mono_const (le_max_left _ _),
    (h2 P hP S hspan J hJ hF).mono_const (le_max_right _ _)⟩

end QSH
