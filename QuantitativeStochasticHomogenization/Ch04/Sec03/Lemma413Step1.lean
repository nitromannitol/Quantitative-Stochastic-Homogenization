import QuantitativeStochasticHomogenization.Ch04.Sec01.BaseExponent

/-!
# Lemma 4.13, Step 1: the expectation of `J₁` above the deterministic scale `r₀`

Armstrong–Kuusi–Mourrat, Section 4.1, (4.28), used in Step 1 of the proof of Lemma 4.13: by
Proposition 4.3 there is `r₀(d, Λ)` above which the quadratic function `(p, q) ↦ E[J₁(Φ_{x,r}, p, q)]`
is close to `½ p·āp + ½ q·ā⁻¹q - p·q`. Proposition 4.3 (`proposition43`) gives this pathwise above a
random scale `X = O_τ(C)`. The expectation splits into the good event `{X ≤ r}` and its
complement, where `0 ≤ J₁ ≤ Λ|p|² + |q|²` (`J1Heat_nonneg_le`).

* `abs_integral_sub_le_of_good`: `|E[Y] - h| ≤ ε + M P(Gᶜ)` when `|Y - h| ≤ ε` on `G` and
  `|Y - h| ≤ M` everywhere. This is the splitting used for (4.28) and (4.36).
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **Splitting an expectation on a good event**: if `|Y - h| ≤ ε` almost surely on `G` and
`|Y - h| ≤ M` everywhere, then `|E[Y] - h| ≤ ε + M P(Gᶜ)`. -/
theorem abs_integral_sub_le_of_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {G : Set Ω} {h ε M : ℝ} (hY : Integrable Y P)
    (hG : MeasurableSet G) (hε : 0 ≤ ε) (hgood : ∀ᵐ ω ∂P, ω ∈ G → |Y ω - h| ≤ ε)
    (hbad : ∀ ω, |Y ω - h| ≤ M) :
    |∫ ω, Y ω ∂P - h| ≤ ε + M * P.real Gᶜ := by
  have hYh : Integrable (fun ω => Y ω - h) P := hY.sub (integrable_const h)
  have e : ∫ ω, Y ω ∂P - h = ∫ ω, (Y ω - h) ∂P := by
    rw [integral_sub hY (integrable_const h)]
    simp
  set g : Ω → ℝ := fun ω => G.indicator (fun _ => ε) ω + Gᶜ.indicator (fun _ => M) ω
  have hgi : Integrable g P :=
    ((integrable_const ε).indicator hG).add ((integrable_const M).indicator hG.compl)
  have hle : ∀ᵐ ω ∂P, |Y ω - h| ≤ g ω := by
    filter_upwards [hgood] with ω hω
    by_cases hm : ω ∈ G
    · simp [g, hm, hω hm]
    · simp [g, hm, hbad ω]
  have hint : ∫ ω, g ω ∂P = ε * P.real G + M * P.real Gᶜ := by
    simp only [g]
    rw [integral_add ((integrable_const ε).indicator hG)
      ((integrable_const M).indicator hG.compl), integral_indicator_const _ hG,
      integral_indicator_const _ hG.compl, smul_eq_mul, smul_eq_mul]
    ring
  have hPG : P.real G ≤ 1 := measureReal_le_one
  rw [e]
  calc |∫ ω, (Y ω - h) ∂P| ≤ ∫ ω, |Y ω - h| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, g ω ∂P := integral_mono_ae hYh.abs hgi hle
    _ = ε * P.real G + M * P.real Gᶜ := hint
    _ ≤ ε + M * P.real Gᶜ := by nlinarith

end QSH
