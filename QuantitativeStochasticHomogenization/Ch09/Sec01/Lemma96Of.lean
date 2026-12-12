import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma95Of
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma917Of
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.Ch08.Sec06.Statements
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSquareFunction

/-!
# Lemma 9.6 from Theorem 8.20

`lemma_9_6_of`: printed step proved, with the hypotheses Theorem 8.20, E.1, c62 continuity and the
heat kernel for Λ = 1, all proved in the library and supplied in `lemma_9_6`
(`Ch09/Sec02/Theorem820Supplied.lean`). The proof follows AKM.txt 22045–22075.

## ROUTE TABLE

Each row: book step (AKM.txt) — Lean — status.

* `θ := d(σ + 2)/4 ∈ (0, d)` and `Y_θ(y)` the field of Theorem 8.20 (22045–22048) — `θb`, the
  field `Y` of `theorem_8_20_statement` at the exponent `θb`, for the homogenization data with
  continuous potentials (`hcont`), the Green family of the data (`green`, `sliceGradX`), the
  semigroup property (`Lemma918Bridges.green_semigroup_integrable`) and the Nash–Aronson bound
  with the constant of Proposition E.1 (`Lemma918Bridges.green_gaussian_bound`) — as printed.
* `|P(s, x, y) − P̄(s, x − y)| 1{Y_θ(y) ≤ √s} ≤ C s^{−δ(d−θ)} s^{−d/2} exp(−|x − y|²/(Cs))`
  (22048–22053) — the second summand of (8.70) at `α = Λ⁻¹/2` (the clause `Y y a ≤ √s`) — as
  printed, with a typo reading: AKM 22051 prints `δ(d−σ)`; Theorem 8.20 at the exponent `θ` gives
  `δ(d−θ) = δ·d(2−σ)/4` (`σ` for `θ`).
* `∫ u(t, y)(P − P̄) 1{Y_θ(y) ≤ √s} dy = O_σ(C s^{−δ(d−θ)} K t^{−1/2−d/4})` from (9.26) and
  Lemma A.4 (22055–22058) — `osBound_integral_lemmaA4` applied to
  `y ↦ C s^{−δ(d−θ)} Γ(y) |u(t, y)|`, `Γ(y) = s^{−d/2} exp(−α|x − y|²/(4s))` — as printed
  (`δ(d−θ)` for the printed `δ(d−σ)`, the typo reading above).
* `|P − P̄| 1{Y_θ(y) > √s} ≤ C (Y_θ(y)/√s)^{θ/σ} s^{−d/2} exp(−|x − y|²/(Cs))` by the
  Nash–Aronson bound (E.7) and the Gaussian bound of `P̄` (22060–22066) — `|P| ≤ C_A Γ`
  (`IsNashAronsonBounded`), `P̄ ≤ (4π)^{−d/2} Γ` (`Lemma917.homogenizedHeatKernel_le_gauss`),
  and `1{Y > √s} ≤ (Y/√s)^{θ/σ}` with `Y_θ = O_θ(C)` (`OsBound.indicator_le_of`, giving
  `O_σ(C^{θ/σ} s^{−θ/(2σ)})`) — as printed.
* `s^{−θ/(2σ)} = s^{−d/4 − d(2−σ)/(8σ)}`, the deterministic half of (9.26) and Lemma A.4
  (22066–22070) — `osBound_integral_lemmaA4` applied to `y ↦ K t^{−1/2} C Γ(y) 1{√s ≤ Y_θ(y)}`
  — as printed.
* the two halves summed (22070) — `aeOsBound_add_two_mul` — as printed. The exponent is
  `δ_{9.6} := min(δ_{8.20} d/4, d/16)`: `δ_{8.20}(d − θ) = δ_{8.20} d(2 − σ)/4` for the good part
  and `d(2 − σ)/(8σ) ≥ d(2 − σ)/16` for the bad part.

Not in the book (FILL): the measurability of `a ↦ ∫ u(t, y)(P(s, x, y) − P̄(s, x − y)) dy`, which
`O_σ` requires: by the semigroup identity (Proposition E.1, `semigroupSolution_semigroup`) the
first half is `u(t + s, x)`, measurable by `measurable_semigroupSolution_coefficient`; the second
is measurable by the joint measurability of `(a, y) ↦ u(a, t, y)`. The "∀ x, a.s." deterministic
bound of (9.26) becomes "a.s., for a.e. y" by the same joint measurability (`ae_ae_comm`).

FILL (Theorem 8.20 is stated for `Λ > 1`): the case `Λ = 1`: every coefficient field is the
identity, `ā = Id`, and, by `heatKernelIsGreen_statement` and the uniqueness of the Green function,
`P(s, x, y) = P̄(s, x − y)`, so the integrand is `0`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **c62 deliverable, open**: for every law satisfying (0.10)–(0.11) with `d ≥ 2`, `Λ > 1` there
are homogenization data whose corrector potentials are almost surely continuous (the hypothesis
of Theorem 8.20 on `S`). -/
def homogenizationDataContinuous_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ S : HomogenizationData P, ∀ e, ∀ᵐ a ∂P, Continuous ((S.corrector e).potential a)

namespace Lemma96

/-- The solution (9.2) at a fixed time is jointly measurable in the coefficient field and the
point. -/
theorem measurable_semigroupSolution_joint {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) (t : ℝ) :
    Measurable (fun p : CoefficientField d Λ × Vec d => semigroupSolution g DyG p.1 t p.2) := by
  have hg : Measurable (fun p : CoefficientField d Λ × Vec d => g p.1 p.2) := hD.stationary.1
  have hg' : Measurable (fun q : (CoefficientField d Λ × Vec d) × Vec d => g q.1.1 q.2) :=
    hg.comp (measurable_fst.fst.prodMk measurable_snd)
  have hDy : Measurable (fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      DyG q.1.1 t q.1.2 q.2) := by
    have h1 : Measurable (fun q : (CoefficientField d Λ × Vec d) × Vec d =>
        ((q.1.1, t, q.1.2, q.2) : CoefficientField d Λ × ℝ × Vec d × Vec d)) :=
      measurable_fst.fst.prodMk (measurable_const.prodMk (measurable_fst.snd.prodMk measurable_snd))
    exact hD.measurable_gradY.comp h1
  have hdot : Measurable (fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      dot (g q.1.1 q.2) (DyG q.1.1 t q.1.2 q.2)) := by
    simp only [dot]
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hg').mul ((measurable_pi_apply i).comp hDy)
  show Measurable (fun p : CoefficientField d Λ × Vec d => -∫ y, dot (g p.1 y) (DyG p.1 t p.2 y))
  exact (hdot.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

theorem continuous_gaussianDecay (α s : ℝ) (x : Vec d) :
    Continuous (fun y : Vec d => gaussianDecay α s (x - y)) := by
  unfold gaussianDecay euclideanSq dot
  fun_prop

theorem gaussianDecay_pos {α s : ℝ} (hs : 0 < s) (v : Vec d) : 0 < gaussianDecay α s v := by
  unfold gaussianDecay
  exact mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _)

/-- `∫ s^{-d/2} exp(-α|x - y|²/(4s)) dy = (4π/α)^{d/2}`, and the integrand is integrable. -/
theorem integral_gaussianDecay {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (x : Vec d) :
    Integrable (fun y : Vec d => gaussianDecay α s (x - y)) ∧
      ∫ y : Vec d, gaussianDecay α s (x - y) = (4 * Real.pi / α) ^ ((d : ℝ) / 2) := by
  obtain ⟨hi, he⟩ := Lemma917.integral_exp_neg_euclideanSq_sub (d := d) hα hs x
  have hpt : ∀ y : Vec d, gaussianDecay α s (x - y) =
      s ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (y - x) / (4 * s)) := by
    intro y
    unfold gaussianDecay
    have hc : euclideanSq (x - y) = euclideanSq (y - x) := by
      simp only [euclideanSq, dot]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [hc, neg_mul]
  simp_rw [hpt]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he, show 4 * Real.pi * (s / α) = 4 * Real.pi / α * s by ring,
    Real.mul_rpow (by positivity) hs.le, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg hs.le]
  have : 0 < s ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hs _
  field_simp

/-- `X ≡ 0` satisfies every bound `O_s(θ)`. -/
theorem aeOsBound_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) : AEOsBound P (fun _ => 0) s θ := by
  refine ⟨aemeasurable_const, hs, hθ, ?_⟩
  simp only [max_self, mul_zero, Real.zero_rpow hs.ne', Real.exp_zero, ENNReal.ofReal_one,
    lintegral_const, measure_univ, mul_one]
  norm_num

/-- The pointwise inequality of the proof of Lemma 9.6, split at `Y_θ(y) ≤ √s`: on the good set
(8.70) (`hgood`), on the bad set the Nash–Aronson bound of `P` (`hG`), the Gaussian bound of `P̄`
(`hP`) and the deterministic half of (9.26) (`hu`). -/
theorem abs_mul_sub_le_split {u G Pv H Γ Y r Cgs CA CP Kt : ℝ} (hu : |u| ≤ Kt) (hΓ : 0 ≤ Γ)
    (hgood : Y ≤ r → |H - G| + |G - Pv| ≤ Cgs * Γ) (hG : |G| ≤ CA * Γ) (hP : |Pv| ≤ CP * Γ)
    (hCgs : 0 ≤ Cgs) (hKt : 0 ≤ Kt) :
    |u * (G - Pv)| ≤ Cgs * Γ * |u| + Kt * (max CA 0 + CP) * Γ * (if r ≤ Y then 1 else 0) := by
  have hCA : CA * Γ ≤ max CA 0 * Γ := mul_le_mul_of_nonneg_right (le_max_left _ _) hΓ
  have hm0 : 0 ≤ max CA 0 * Γ := mul_nonneg (le_max_right _ _) hΓ
  have hCP : 0 ≤ CP * Γ := (abs_nonneg _).trans hP
  rw [abs_mul]
  by_cases hY : Y ≤ r
  · have h1 : |G - Pv| ≤ Cgs * Γ := le_trans (le_add_of_nonneg_left (abs_nonneg _)) (hgood hY)
    have hb : 0 ≤ Kt * (max CA 0 + CP) * Γ := by
      rw [mul_assoc, add_mul]
      exact mul_nonneg hKt (add_nonneg hm0 hCP)
    have h2 : 0 ≤ Kt * (max CA 0 + CP) * Γ * (if r ≤ Y then 1 else 0) := by
      split_ifs
      · rwa [mul_one]
      · rw [mul_zero]
    nlinarith [abs_nonneg u, abs_nonneg (G - Pv)]
  · have hY' : r ≤ Y := (not_le.mp hY).le
    simp only [hY', ↓reduceIte, mul_one]
    have h1 : |G - Pv| ≤ (max CA 0 + CP) * Γ := by
      refine (abs_sub _ _).trans ?_
      rw [add_mul]
      linarith
    have h2 : 0 ≤ Cgs * Γ * |u| := by positivity
    have h3 : |u| * |G - Pv| ≤ Kt * ((max CA 0 + CP) * Γ) :=
      mul_le_mul hu h1 (abs_nonneg _) hKt
    nlinarith

/-- **Measurability of the left side of (9.27)** (not discussed in the book): almost surely,
`∫ u(t, y)(P(s, x, y) − P̄(s, x − y)) dy = u(t + s, x) − ∫ u(t, y) P̄(s, x − y) dy` by the semigroup
identity (Proposition E.1), and both terms are measurable in the coefficient field. -/
theorem aemeasurable_abs_integral_green_sub {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hE1 : propositionE1_statement d Λ) (hD : IsSemigroupDecayData P g G DxG DyG)
    (hsymm : (homogenizedMatrix P).transpose = homogenizedMatrix P)
    (hAb : HomogenizedMatrixBounds (homogenizedMatrix P) Λ) {t s K : ℝ} (ht0 : 0 < t)
    (hs0 : 0 < s) (x : Vec d) (hGi : ∀ a, Integrable (fun y => G a s x y))
    (hdetU : ∀ᵐ a ∂P, ∀ᵐ y ∂(volume : Measure (Vec d)),
      |semigroupSolution g DyG a t y| ≤ K * t ^ (-(1 / 2 : ℝ))) :
    AEMeasurable (fun a => |∫ y, semigroupSolution g DyG a t y *
      (G a s x y - homogenizedHeatKernel (homogenizedMatrix P) s (x - y))|) P := by
  have hu := measurable_semigroupSolution_joint hD t
  have hc : Continuous (fun y : Vec d => homogenizedHeatKernel (homogenizedMatrix P) s (x - y)) :=
    ((contDiff_homogenizedHeatKernel (homogenizedMatrix P) s).continuous).comp
      (continuous_const.sub continuous_id)
  have hJ : Measurable (fun a => ∫ y, semigroupSolution g DyG a t y *
      homogenizedHeatKernel (homogenizedMatrix P) s (x - y)) := by
    have hm : Measurable (fun p : CoefficientField d Λ × Vec d =>
        semigroupSolution g DyG p.1 t p.2 *
          homogenizedHeatKernel (homogenizedMatrix P) s (x - p.2)) :=
      hu.mul (hc.measurable.comp measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  refine ((measurable_semigroupSolution_coefficient hD (t + s) x).sub hJ).abs.aemeasurable.congr
    ?_
  filter_upwards [hdetU] with a hda
  have hum : AEStronglyMeasurable (fun y => semigroupSolution g DyG a t y) volume :=
    (hu.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hPi : Integrable (fun y => homogenizedHeatKernel (homogenizedMatrix P) s (x - y)) :=
    (integrable_homogenizedHeatKernel hsymm hAb hs0).comp_sub_left x
  have hda' : ∀ᵐ y ∂(volume : Measure (Vec d)),
      ‖semigroupSolution g DyG a t y‖ ≤ K * t ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [hda] with y hy
    rwa [Real.norm_eq_abs]
  have hid := SemigroupRegularity.semigroupSolution_semigroup hE1 hD a ht0
    (by linarith : t < t + s) x
  rw [show t + s - t = s by ring] at hid
  show |semigroupSolution g DyG a (t + s) x - _| = _
  simp_rw [mul_sub]
  rw [integral_sub ((hGi a).bdd_mul hum hda') (hPi.bdd_mul hum hda'), hid]
  congr 2
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- **The exponents of Lemma 9.6**: `δ_{8.20}(d − θ) ≥ δ(2 − σ)` for the good part, and
`(C/√s)^{θ/σ} = C^{θ/σ} s^{−θ/(2σ)}` with `θ/(2σ) = d/4 + d(2 − σ)/(8σ) ≥ d/4 + δ(2 − σ)` and
`t^{−1/2} s^{−d/4} ≤ t^{−1/2−d/4}` for the bad part, where `δ = min(δ_{8.20} d/4, d/16)`. -/
theorem scale_le {d σ δ₈ δ θb ρ e q s t K C₀ Cg Cb Bb L M c2 : ℝ} (hd : 0 < d) (hσ0 : 0 < σ)
    (hσ2 : σ < 2) (hδ : δ = min (δ₈ * d / 4) (d / 16))
    (hθb : θb = d * (σ + 2) / 4) (hρ : ρ = -δ₈ * (d - θb)) (he : e = -(1 / 2 : ℝ) - d / 4)
    (hq : q = θb / σ) (hBb : Bb = K * t ^ (-(1 / 2 : ℝ)) * Cb) (ht : 1 ≤ t) (hts : t ≤ s)
    (hK : 0 ≤ K) (hC₀ : 0 < C₀) (hCg : 0 ≤ Cg) (hCb : 0 ≤ Cb) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hc2 : 0 ≤ c2) :
    c2 * (L * (Cg * s ^ ρ * M * (K * t ^ e)) + L * (Bb * M * (C₀ / Real.sqrt s) ^ q)) ≤
      c2 * (L * M * (Cg + Cb * C₀ ^ q)) * s ^ (-(δ * (2 - σ))) * K * t ^ e := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hδ1 : δ ≤ δ₈ * d / 4 := hδ ▸ min_le_left _ _
  have hδ2 : δ ≤ d / 16 := hδ ▸ min_le_right _ _
  have hρle : s ^ ρ ≤ s ^ (-(δ * (2 - σ))) := by
    refine Real.rpow_le_rpow_of_exponent_le hs1 ?_
    rw [hρ, hθb]
    nlinarith
  have hsq : (C₀ / Real.sqrt s) ^ q = C₀ ^ q * s ^ (-(θb / (2 * σ))) := by
    rw [Real.div_rpow hC₀.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le,
      div_eq_mul_inv, Real.rpow_neg hs0.le]
    congr 2
    rw [hq]
    field_simp
  have hbe : t ^ (-(1 / 2 : ℝ)) * s ^ (-(θb / (2 * σ))) ≤ s ^ (-(δ * (2 - σ))) * t ^ e := by
    have h1 : s ^ (-(θb / (2 * σ))) ≤ s ^ (-(d / 4)) * s ^ (-(δ * (2 - σ))) := by
      rw [← Real.rpow_add hs0]
      refine Real.rpow_le_rpow_of_exponent_le hs1 ?_
      have h3 : θb / (2 * σ) = d / 4 + d * (2 - σ) / (8 * σ) := by
        rw [hθb]; field_simp; ring
      have h4 : δ * (2 - σ) ≤ d * (2 - σ) / (8 * σ) := by
        rw [le_div_iff₀ (by positivity)]
        have : δ * 8 * σ ≤ d := by nlinarith
        nlinarith
      linarith
    have h2 : s ^ (-(d / 4)) ≤ t ^ (-(d / 4)) :=
      Real.rpow_le_rpow_of_nonpos ht0 hts (by linarith)
    have h3 : t ^ e = t ^ (-(1 / 2 : ℝ)) * t ^ (-(d / 4)) := by
      rw [← Real.rpow_add ht0, he]; ring_nf
    have h5 : 0 ≤ t ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ht0.le _
    have h6 : 0 ≤ s ^ (-(δ * (2 - σ))) := Real.rpow_nonneg hs0.le _
    rw [h3]
    calc t ^ (-(1 / 2 : ℝ)) * s ^ (-(θb / (2 * σ)))
        ≤ t ^ (-(1 / 2 : ℝ)) * (s ^ (-(d / 4)) * s ^ (-(δ * (2 - σ)))) :=
          mul_le_mul_of_nonneg_left h1 h5
      _ ≤ t ^ (-(1 / 2 : ℝ)) * (t ^ (-(d / 4)) * s ^ (-(δ * (2 - σ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 h6) h5
      _ = _ := by ring
  have hte : 0 ≤ t ^ e := Real.rpow_nonneg ht0.le _
  have hC₀q : 0 ≤ C₀ ^ q := Real.rpow_nonneg hC₀.le _
  have hA : 0 ≤ c2 * L * M * K := by positivity
  rw [hsq, hBb]
  calc c2 * (L * (Cg * s ^ ρ * M * (K * t ^ e)) +
        L * (K * t ^ (-(1 / 2 : ℝ)) * Cb * M * (C₀ ^ q * s ^ (-(θb / (2 * σ))))))
      = c2 * L * M * K * (Cg * (s ^ ρ * t ^ e) +
          Cb * C₀ ^ q * (t ^ (-(1 / 2 : ℝ)) * s ^ (-(θb / (2 * σ))))) := by ring
    _ ≤ c2 * L * M * K * (Cg * (s ^ (-(δ * (2 - σ))) * t ^ e) +
          Cb * C₀ ^ q * (s ^ (-(δ * (2 - σ))) * t ^ e)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hA
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρle hte) hCg
        · exact mul_le_mul_of_nonneg_left hbe (mul_nonneg hCb hC₀q)
    _ = c2 * (L * M * (Cg + Cb * C₀ ^ q)) * s ^ (-(δ * (2 - σ))) * K * t ^ e := by ring

end Lemma96

open Lemma96 in
/-- **Lemma 9.6 from Theorem 8.20**, AKM.txt 22029–22042 and 22045–22075: printed step proved;
hypotheses 8.20, E.1, c62 continuity, heat kernel Λ = 1 (all supplied in `lemma_9_6`). See the
ROUTE TABLE of the module docstring. -/
theorem lemma_9_6_of (h820 : theorem_8_20_statement)
    (hE1 : ∀ d Λ, propositionE1_statement d Λ)
    (hcont : homogenizationDataContinuous_statement)
    (hheat : ∀ d, Lemma918Bridges.heatKernelIsGreen_statement d) : lemma_9_6_statement := by
  intro d hd Λ hΛ
  rcases hΛ.lt_or_eq with hΛ1 | rfl
  swap
  · -- `Λ = 1`: the integrand vanishes
    refine ⟨1, one_pos, fun σ hσ => ⟨1, ?_⟩⟩
    intro P g G DxG DyG hD K t hK ht _ s hts x
    have : IsProbabilityMeasure P := hD.law.1
    have hs : 0 < s := by linarith
    have hzero : (fun a => |∫ y, semigroupSolution g DyG a t y *
        (G a s x y - homogenizedHeatKernel (homogenizedMatrix P) s (x - y))|) = fun _ => 0 := by
      funext a
      obtain ⟨DxP, DyP, hheat'⟩ := hheat d a
      have hG : ∀ y, G a s x y = homogenizedHeatKernel (homogenizedMatrix P) s (x - y) := by
        intro y
        rw [parabolicGreenFunction_unique d 1 a (G a) _ (DxG a) (DyG a) DxP DyP
          (hD.green a) hheat' s hs x y, Lemma918Bridges.homogenizedMatrix_eq_one hD.law,
          Lemma918Bridges.homogenizedHeatKernel_one]
      simp [hG]
    rw [hzero]
    exact aeOsBound_zero hσ.1 (by positivity)
  -- `Λ > 1`: Theorem 8.20 at `θ = d(σ + 2)/4`
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨δ₈, hδ₈, h8⟩ := h820 d Λ hd hΛ1
  refine ⟨min (δ₈ * d / 4) (d / 16), lt_min (by positivity) (by positivity), ?_⟩
  rintro σ ⟨hσ0, hσ2⟩
  set δ := min (δ₈ * d / 4) (d / 16) with hδdef
  set θb : ℝ := d * (σ + 2) / 4 with hθbdef
  have hθb0 : 0 < θb := by positivity
  have hθbd : θb < d := by rw [hθbdef]; nlinarith
  obtain ⟨C₀, θL, hC₀, -, h8'⟩ := h8 θb hθb0 hθbd
  obtain ⟨CA, hCA⟩ := Lemma918Bridges.green_gaussian_bound (hE1 d Λ)
  obtain ⟨Cf, hCf, h8''⟩ := h8' CA
  set α : ℝ := Λ⁻¹ / 2 with hαdef
  have hα : 0 < α := by positivity
  have hαΛ : α < Λ⁻¹ := by rw [hαdef]; linarith [inv_pos.mpr hΛ0]
  set q : ℝ := θb / σ with hqdef
  have hq : 0 < q := div_pos hθb0 hσ0
  have hθq : θb / q = σ := by rw [hqdef]; field_simp
  set CP : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) with hCPdef
  have hCP : 0 < CP := Real.rpow_pos_of_pos (by positivity) _
  set Cb : ℝ := max (CA α) 0 + CP
  have hCb : 0 < Cb := by positivity
  set Cg : ℝ := Cf α
  have hCg : 0 < Cg := hCf α
  set L : ℝ := lemmaA4Const σ
  have hL : 0 < L := lt_of_lt_of_le one_pos (one_le_lemmaA4Const hσ0)
  set M : ℝ := (4 * Real.pi / α) ^ ((d : ℝ) / 2)
  have hM : 0 < M := Real.rpow_pos_of_pos (by positivity) _
  set c2 : ℝ := 2 * (2 : ℝ) ^ σ⁻¹
  have hc2 : 0 < c2 := by positivity
  refine ⟨c2 * (L * M * (Cg + Cb * C₀ ^ q)), ?_⟩
  intro P g G DxG DyG hD K t hK ht h26 s hts x
  have : IsProbabilityMeasure P := hD.law.1
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  set e : ℝ := -(1 / 2 : ℝ) - (d : ℝ) / 4 with hedef
  set ρ : ℝ := -δ₈ * ((d : ℝ) - θb) with hρdef
  set Pb : Vec d → ℝ := fun v => homogenizedHeatKernel (homogenizedMatrix P) s v
  set u : CoefficientField d Λ → Vec d → ℝ := fun a y => semigroupSolution g DyG a t y
  set Γ : Vec d → ℝ := fun y => gaussianDecay α s (x - y) with hΓdef
  have hΓpos : ∀ y, 0 < Γ y := fun y => gaussianDecay_pos hs0 _
  have hΓc : Continuous Γ := continuous_gaussianDecay α s x
  obtain ⟨hΓi, hΓint⟩ := integral_gaussianDecay (d := d) hα hs0 x
  -- the homogenized matrix and the bound of `P̄`
  have hsymm : (homogenizedMatrix P).transpose = homogenizedMatrix P :=
    homogenizedMatrix_transpose hD.law hΛ0.le
  have hAb : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hD.law hΛ0.le ξ,
      (homogenizedMatrix_dot_bounds hD.law hΛ0.le ξ).2⟩
  have hdet : 0 ≤ (homogenizedMatrix P).det := by
    obtain ⟨Q, lam, -, hlam, hdet, -⟩ := exists_inverse_eigenframe hsymm hAb
    linarith [one_le_det_of_frame hlam hdet]
  have hPb : ∀ y, |Pb (x - y)| ≤ CP * Γ y := by
    intro y
    rw [abs_of_nonneg (homogenizedHeatKernel_nonneg hdet hs0 _)]
    refine (Lemma917.homogenizedHeatKernel_le_gauss hsymm hAb hΛ0 hs0 (x - y)).trans ?_
    simp only [hΓdef, gaussianDecay, hCPdef, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (Real.rpow_nonneg hs0.le _)) hCP.le
    have hsq : 0 ≤ euclideanSq (x - y) := by
      unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hαΛ.le hsq) (by positivity)
  -- the inputs of Theorem 8.20
  obtain ⟨S, hS⟩ := hcont d hd Λ hΛ1 P hD.law
  have hNA : ∀ a, IsNashAronsonBounded Λ (G a) CA := fun a α' hα0 hα1 τ hτ y z =>
    hCA a (G a) (DxG a) (DyG a) (hD.green a) α' hα0 hα1 τ hτ y z
  obtain ⟨Y, hYm, -, hYos, hY1, -, hmain⟩ := h8'' P hD.law S G DxG DyG hS hD.green
    hD.sliceGradX (fun a => Lemma918Bridges.green_semigroup_integrable (by omega) a (hD.green a))
    hNA
  -- joint measurability of `u` and the deterministic half of (9.26) for a.e. `y`
  have hu : Measurable (fun p : CoefficientField d Λ × Vec d => u p.1 p.2) :=
    measurable_semigroupSolution_joint hD t
  have hdetU : ∀ᵐ a ∂P, ∀ᵐ y ∂(volume : Measure (Vec d)), |u a y| ≤ K * t ^ (-(1 / 2 : ℝ)) := by
    have hset : MeasurableSet {p : CoefficientField d Λ × Vec d |
        |u p.1 p.2| ≤ K * t ^ (-(1 / 2 : ℝ))} := measurableSet_le hu.abs measurable_const
    exact (Measure.ae_ae_comm (μ := P) (ν := (volume : Measure (Vec d)))
      (p := fun a y => |u a y| ≤ K * t ^ (-(1 / 2 : ℝ))) hset).2
      (Eventually.of_forall fun y => (h26 y).1)
  -- the good part: Lemma A.4 for `y ↦ C s^{-δ(d-θ)} Γ(y) |u(t, y)|`
  set Xg : Vec d → CoefficientField d Λ → ℝ := fun y a => (Cg * s ^ ρ * Γ y) * |u a y|
  have hXgm : Measurable (Function.uncurry Xg) :=
    (measurable_const.mul hΓc.measurable).comp measurable_fst |>.mul (hu.comp measurable_swap).abs
  have hgA4 := osBound_integral_lemmaA4 (P := P) (μ := (volume : Measure (Vec d)))
    (X := Xg) (θ := fun y => (Cg * s ^ ρ * Γ y) * (K * t ^ e)) (s := σ) hXgm
    (fun y a => mul_nonneg (by positivity [hΓpos y]) (abs_nonneg _))
    ((measurable_const.mul hΓc.measurable).mul measurable_const)
    ((hΓi.const_mul (Cg * s ^ ρ)).mul_const _)
    (by
      rw [integral_mul_const, integral_const_mul, hΓint]
      positivity)
    (fun y => by
      have hm : Measurable (fun a => |u a y|) :=
        (hu.comp (measurable_id.prodMk measurable_const)).abs
      exact OsBound.const_mul ⟨hm, (h26 y).2.2⟩ (by positivity [hΓpos y]))
  obtain ⟨hgi, hgos⟩ := hgA4
  rw [integral_mul_const, integral_const_mul, hΓint] at hgos
  -- the bad part: Lemma A.4 for `y ↦ K t^{-1/2} C Γ(y) 1{√s ≤ Y_θ(y)}`
  set Bb : ℝ := K * t ^ (-(1 / 2 : ℝ)) * Cb with hBbdef
  have hBb : 0 < Bb := by positivity
  set Xb : Vec d → CoefficientField d Λ → ℝ :=
    fun y a => (Bb * Γ y) * (if Real.sqrt s ≤ Y y a then 1 else 0)
  have hXbm : Measurable (Function.uncurry Xb) :=
    ((measurable_const.mul hΓc.measurable).comp measurable_fst).mul
      (Measurable.ite (measurableSet_le measurable_const hYm) measurable_const measurable_const)
  have hbA4 := osBound_integral_lemmaA4 (P := P) (μ := (volume : Measure (Vec d)))
    (X := Xb) (θ := fun y => (Bb * Γ y) * (C₀ / Real.sqrt s) ^ q) (s := σ) hXbm
    (fun y a => mul_nonneg (by positivity [hΓpos y]) (by split_ifs <;> norm_num))
    ((measurable_const.mul hΓc.measurable).mul measurable_const)
    ((hΓi.const_mul Bb).mul_const _)
    (by
      rw [integral_mul_const, integral_const_mul, hΓint]
      have : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
      positivity)
    (fun y => by
      have hind := (hYos y).indicator_le_of (fun a => by linarith [hY1 y a])
        (Real.sqrt_pos.2 hs0) hq
      rw [hθq] at hind
      have hm : Measurable (fun a => if Real.sqrt s ≤ Y y a then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_le measurable_const (hYos y).1) measurable_const
          measurable_const
      refine OsBound.const_mul (hind.of_le hm fun a => ?_) (by positivity [hΓpos y])
      by_cases h : Real.sqrt s ≤ Y y a
      · rw [Set.indicator_of_mem (show a ∈ {ω | Real.sqrt s ≤ Y y ω} from h)]
        simp only [h, ↓reduceIte, le_refl]
      · rw [Set.indicator_of_notMem (show a ∉ {ω | Real.sqrt s ≤ Y y ω} from h)]
        simp only [h, ↓reduceIte, le_refl])
  obtain ⟨hbi, hbos⟩ := hbA4
  rw [integral_mul_const, integral_const_mul, hΓint] at hbos
  -- the pointwise bound, almost surely
  have hpt : ∀ᵐ a ∂P, |∫ y, u a y * (G a s x y - Pb (x - y))| ≤
      (∫ y, Xg y a) + ∫ y, Xb y a := by
    filter_upwards [hmain α hα hαΛ, hdetU, hgi, hbi] with a hA hda hga hba
    rw [← integral_add hga hba]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun y => abs_nonneg _) (hga.add hba) ?_)
    filter_upwards [hda] with y hy
    exact abs_mul_sub_le_split hy (hΓpos y).le (hA x y s hs0).2.1
      (hNA a α hα hαΛ s hs0 x y) (hPb y) (by positivity) (by positivity)
  -- the measurability of the left side (not in the book): the semigroup identity
  have hmeasI := aemeasurable_abs_integral_green_sub (hE1 d Λ) hD hsymm hAb ht0 hs0 x
    (fun a => (hΓi.const_mul (CA α)).mono' (Lemma918Bridges.green_continuous_snd (hD.green a)
      hs0 x).aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact hNA a α hα hαΛ s hs0 x y)) hdetU
  -- the sum of the two halves, and the exponents
  have hsum := aeOsBound_add_two_mul (hgos.aeOsBound_of_ae_eq (EventuallyEq.refl _ _))
    (hbos.aeOsBound_of_ae_eq (EventuallyEq.refl _ _))
  refine (hsum.of_le_ae hmeasI hpt).mono_scale (le_trans (le_of_eq ?_)
    (scale_le hd0 hσ0 hσ2 hδdef hθbdef hρdef hedef hqdef hBbdef ht hts (by linarith) hC₀
      hCg.le hCb.le hL.le hM.le hc2.le))
  ring

end QSH
