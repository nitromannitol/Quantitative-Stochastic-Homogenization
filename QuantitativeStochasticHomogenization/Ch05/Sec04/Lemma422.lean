import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved
import QuantitativeStochasticHomogenization.Ch04.Sec04.PilotLocalization

/-!
# Lemma 4.22: a case with constants chosen before the law

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, Lemma 4.22: under `Fluc(s, α)` the localized quantity `J₁^{(δ)}` approximates `J₁` with
error `O_s(C r^{-γ})`. Proved here in the case where the construction exponent `α` lies strictly
below the exponent `β` of `Fluc(s, β)`, `β ≤ d/2`, `s ∈ (1, 2)` and `r ≥ 2`, for every localized
family with the chosen constants: the linear estimate from the fluctuations
(`exists_uniform_commutator_linear_of_fluctuations`), the single-slope estimates of Lemma 4.21
(`uniformLinearSlopeEstimates_holds`) and the localization from the single-slope estimate
(`localizationEstimateOn_of_slopeOn`). The book's statement (`α = β` and the book's range of `s`) is
not covered by `lemma_4_22`.

`lemma_4_22_of_flucApproximation` is the book's statement (construction exponent equal to the Fluc
exponent, `s ∈ (0, 2)`), with the body of the frozen statement `lemma_4_22_statement_l270`, from
Lemma 4.21 on the classes `FlucLaw s α CF` (the hypothesis `FlucApproximationEstimates d Λ`), by the
perturbation of the supremum over `V_r^δ` (`localizationEstimateOn_of_approximationOn`), as printed
(AKM 10501-10552).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Lemma 4.22** with the construction exponent `α` strictly below the Fluc exponent `β` (the
slack of Proposition 4.11), `s ∈ (1, 2)`, `β ≤ d/2`, `r ≥ 2`: `Fluc(s, β)` (constant `CF`, bounded
jointly measurable version) gives the
localization error `O_s(C r^{-γ})` for every localized family with construction exponent `α < β`. -/
theorem lemma_4_22 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s β α δ γ CF : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ (d : ℝ) / 2) (hδ : 0 < δ) (hγ : 0 < γ)
    (hαγ : γ < α * (1 + δ) + δ) (hγs : s * γ < d) (hCF : 0 < CF) :
    ∃ σ θ C₀ C : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < C₀ ∧ 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s β CF →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, ∀ (z : Vec d) (r : ℝ) (hr : 2 ≤ r) (p q : Vec d),
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        AEOsBound P (fun a => |J1Heat a z r p q - localizedJ1 (W a z r hr) r p q|) s
          (C * r ^ (-γ)) := by
  have hs0 : 0 < s := by linarith
  have hβ0 : 0 < β := hα.trans hαβ
  obtain ⟨Cc, Cl, hCc, hCl, hlin⟩ :=
    exists_uniform_commutator_linear_of_fluctuations hd hΛ hs0 hs2 hβ0 hβ hCF
  obtain ⟨σ, θ, C₀, hσ, hσ2, hθ, hθ2, hC₀, hslope⟩ :=
    uniformLinearSlopeEstimates_holds d hd Λ hΛ s β α δ γ Cl hs1 hs2 hα hαβ hβ hδ hγ hαγ hγs hCl
  obtain ⟨C, hC, hloc⟩ := localizationEstimateOn_of_slopeOn hd hΛ (L := LinearLaw s β Cl)
    (fun P hP => hP.1) hs1.le hδ hα hαγ hγ hγs hσ hθ hC₀ hslope
  refine ⟨σ, θ, C₀, C, hσ, hσ2, hθ, hθ2, hC₀, hC, fun P hP J hJ hF W z r hr p q hp hq => ?_⟩
  obtain ⟨S, hS⟩ := hlin P hP
  exact hloc P ⟨hP, S, (hS J hJ hF).2⟩ W z r hr p q hp hq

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

end QSH

end
