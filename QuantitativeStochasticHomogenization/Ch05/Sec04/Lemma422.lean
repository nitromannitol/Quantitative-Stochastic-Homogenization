import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421Bridge
import QuantitativeStochasticHomogenization.Ch04.Sec04.PilotLocalization

/-!
# Lemma 4.22

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, Lemma 4.22 (AKM 10496-10500): under `Fluc(s, α)` the localized quantity `J₁^{(δ)}`
approximates `J₁` with error `O_s(C r^{-γ})`.

`lemma_4_22_of_flucApproximation` derives the statement, with the body of the frozen statement
`lemma_4_22_statement_l270`, from Lemma 4.21 on the classes `FlucLaw s α CF` (the hypothesis
`FlucApproximationEstimates d Λ`), by the perturbation of the supremum over `V_r^δ`
(`localizationEstimateOn_of_approximationOn`), as printed (AKM 10501-10552). `lemma_4_22` is the
frozen statement, with `FlucApproximationEstimates d Λ` from (4.91)
(`flucApproximationEstimates_holds`, `Ch04/Sec04/Lemma421Bridge.lean`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Lemma 4.22** (AKM 10496-10500) from Lemma 4.21 on the classes `FlucLaw s α CF`
(`FlucApproximationEstimates d Λ`): under `Fluc(s, α)`, `s ∈ (0, 2)`, `α ∈ (0, d/2]`, `δ > 0`,
`γ ∈ (0, (α(1+δ)+δ) ∧ d/s)`, for every localized family with the chosen constants, `r ≥ 2` and
`p, q ∈ B₁`, `|J₁(Φ_r, p, q) − J₁^{(δ)}(0, r, p, q)| ≤ O_s(C r^{-γ})`; the proof is the
perturbation of the supremum over `V_r^δ` (AKM 10501-10552,
`localizationEstimateOn_of_approximationOn`). -/
theorem lemma_4_22_of_flucApproximation (hΛ : 1 < Λ) (h : FlucApproximationEstimates d Λ)
    {s α δ γ : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (hα : 0 < α) (hαd : α ≤ (d : ℝ) / 2) (hδ : 0 < δ)
    (hγ : 0 < γ) (hαγ : γ < α * (1 + δ) + δ) (hγs : s * γ < d) :
    ∃ σ θ C₀ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < C₀ ∧
      ∀ CF : ℝ, 0 < CF → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, ∀ (z : Vec d) (r : ℝ) (hr : 2 ≤ r) (p q : Vec d),
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        AEOsBound P (fun a => |J1Heat a z r p q - localizedJ1 (W a z r hr) r p q|) s
          (C * r ^ (-γ)) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hγd : γ < (d : ℝ) / s := by rw [lt_div_iff₀ hs0]; linarith
  obtain ⟨σ, θ, C₀, hσ, hσ2, hθ, hθ2, hC₀, happ⟩ := h δ s α γ hδ hs0 hs2 hα hαd hγ hαγ hγd
  refine ⟨σ, θ, C₀, hσ, hσ2, hθ, hθ2, hC₀, fun CF hCF => ?_⟩
  obtain ⟨C, hC, happ⟩ := happ CF hCF
  exact ⟨C, hC, fun P hP J hJ hF => localizationEstimateOn_of_approximationOn hΛ0
    (fun P hP => hP.1) hσ hθ hC₀ happ P ⟨hP, J, hJ, hF⟩⟩

/-- **Lemma 4.22** (as printed, AKM 10496-10552; construction exponent equal to the Fluc
exponent): under `Fluc(s, α)`, `s ∈ (0, 2)`, `α ∈ (0, d/2]`, `δ > 0`,
`γ ∈ (0, (α(1+δ)+δ) ∧ d/s)`, for every localized family with the chosen constants, `r ≥ 2` and
`p, q ∈ B₁`, `|J₁(Φ_{z,r}, p, q) − J₁^{(δ)}(z, r, p, q)| ≤ O_s(C r^{-γ})`; from Lemma 4.21 as
printed ((4.91), `flucApproximationEstimates_holds`) and the perturbation of the supremum over
`V_r^δ` (`lemma_4_22_of_flucApproximation`). -/
theorem lemma_4_22 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s α δ γ : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) (hα : 0 < α) (hαd : α ≤ (d : ℝ) / 2) (hδ : 0 < δ) (hγ : 0 < γ)
    (hαγ : γ < α * (1 + δ) + δ) (hγs : s * γ < d) :
    ∃ σ θ C₀ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < C₀ ∧
      ∀ CF : ℝ, 0 < CF → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, ∀ (z : Vec d) (r : ℝ) (hr : 2 ≤ r) (p q : Vec d),
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        AEOsBound P (fun a => |J1Heat a z r p q - localizedJ1 (W a z r hr) r p q|) s
          (C * r ^ (-γ)) :=
  lemma_4_22_of_flucApproximation hΛ (flucApproximationEstimates_holds hd hΛ) hs0 hs2 hα hαd hδ
    hγ hαγ hγs

end QSH

end
