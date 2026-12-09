import QuantitativeStochasticHomogenization.Ch04.Sec01.BaseExponent
import QuantitativeStochasticHomogenization.Ch04.Sec02.Theorem46Uniform

/-!
# Lemma 4.13, Step 1: the expectation of `J₁` above the deterministic scale `r₀`

Armstrong–Kuusi–Mourrat, Section 4.1, (4.28), used in Step 1 of the proof of Lemma 4.13: by
Proposition 4.3 there is `r₀(d, Λ)` above which the quadratic function `(p, q) ↦ E[J₁(Φ_{x,r}, p, q)]`
is close to `½ p·āp + ½ q·ā⁻¹q - p·q`. Proposition 4.3 (`proposition43`) gives this pathwise above a
random scale `X = O_τ(C)`. The expectation splits into the good event `{X ≤ r}` and its
complement, where `0 ≤ J₁ ≤ Λ|p|² + |q|²` (`J1Heat_nonneg_le`).

* `abs_integral_sub_le_of_good`: `|E[Y] - h| ≤ ε + M P(Gᶜ)` when `|Y - h| ≤ ε` on `G` and
  `|Y - h| ≤ M` everywhere. This is the splitting used for (4.28) and (4.36).
* `abs_integral_J_sub_homogenizedJ1_le`: for a bounded jointly measurable version `J` of `J₁`,
  `|E[J(·, z, r, p, q)] - (½ p·Ap + ½ q·A⁻¹q - p·q)| ≤ ε + (|Λ| + 1 + K) P(r < X)` when Proposition
  4.3 gives the error `ε` above the random scale `X`.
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

/-- **The expectation of `J₁` near the homogenized energy** (the source of (4.28) and (4.36)):
for `|p|, |q| < 1`, if almost surely `|J₁(Φ_{z,r}, p, q) - (½ p·Ap + ½ q·A⁻¹q - p·q)| ≤ ε` once
`X ≤ r` (Proposition 4.3, `proposition43`), then the expectation is within
`ε + (|Λ| + 1 + K) P(r < X)` of the homogenized energy, `K` bounding the latter. -/
theorem abs_integral_J_sub_homogenizedJ1_le {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] {J : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ}
    (hJ : IsBoundedJointVersion P J) {A : Mat d} {X : CoefficientField d Λ → ℝ}
    (hXm : Measurable X) {z : Vec d} {r ε K : ℝ} {p q : Vec d} (hp : euclideanNorm p < 1)
    (hq : euclideanNorm q < 1) (hε : 0 ≤ ε) (hK : |homogenizedJ1 A p q| ≤ K)
    (hgood : ∀ᵐ a ∂P, X a ≤ r → |J1Heat a z r p q - homogenizedJ1 A p q| ≤ ε) :
    |∫ a, J a z r p q ∂P - homogenizedJ1 A p q| ≤
      ε + (|Λ| + 1 + K) * P.real {a | r < X a} := by
  have hg : Measurable fun a : CoefficientField d Λ =>
      ((a, (z, r, p, q)) : CoefficientField d Λ × HeatObservationIndex d) :=
    measurable_id.prodMk measurable_const
  have hm : Measurable fun a => J a z r p q := hJ.1.comp hg
  have hb : ∀ a, |J a z r p q| ≤ |Λ| + 1 := fun a => hJ.2.1 a z r p q hp hq
  have hY : Integrable (fun a => J a z r p q) P :=
    Integrable.of_bound hm.aestronglyMeasurable (|Λ| + 1)
      (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hb a)
  have hc : {a : CoefficientField d Λ | X a ≤ r}ᶜ = {a | r < X a} := by
    ext a
    simp
  rw [← hc]
  refine abs_integral_sub_le_of_good hY (measurableSet_le hXm measurable_const) hε ?_ fun a => ?_
  · filter_upwards [hgood, hJ.2.2] with a ha hJa hmem
    rw [hJa]
    exact ha hmem
  · calc |J a z r p q - homogenizedJ1 A p q| ≤ |J a z r p q| + |homogenizedJ1 A p q| :=
          abs_sub _ _
      _ ≤ |Λ| + 1 + K := add_le_add (hb a) hK

end QSH
