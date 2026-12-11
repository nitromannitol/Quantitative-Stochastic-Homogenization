import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Of
import QuantitativeStochasticHomogenization.Ch09.Sec02.DuhamelStatement
import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBoundRpow

/-!
# The induction step (9.73) from Lemmas 9.15, 9.17, 9.18, 9.19 and the Duhamel formula (9.74)

Armstrong–Kuusi–Mourrat, proof of Theorem 9.12, AKM.txt 24103–24196: printed step proved; inputs
open (the Duhamel formula (9.74), `duhamel_9_74_statement`; Lemmas 9.15, 9.17, 9.18 and 9.19).

ROUTE TABLE (book step | Lean):
- "Fix T, C ∈ [1, ∞), σ, α and suppose that S(T, C, σ, α) holds" (24109–24110) | `hS` in
  `induction_9_73_core`.
- "apply the formula (9.74) to a fixed t ∈ [η⁻¹T, T] and with s := (η − 1)t, where η ∈ [2, ∞)"
  (24111–24114) | `t := t'/η`, `s := t' − t` for a target time `t' ∈ (T, 2T]`, so that
  `t + s = t'`, `s = (η − 1)t` and `t ∈ (η⁻¹T, T]`. FILL: the book covers `[T, 2T]` through
  `ηt`, `t ∈ [η⁻¹T, T]`; for `t' ⩽ T` the hypothesis `S(T)` is used.
- (9.103) | `hb20` at `(t, s, x, y)`, almost surely.
- the split (9.75) of the first term into three integrals (24124–24132) | `abs_integral_split`.
  FILL: the integrability of `(P − K)(t, ·, y)` and of `(K − Q)(t, ·, y)P̄(s, x − ·)`, needed to
  split the integral, by Lemma A.4 (`lemmaA4`) from `S(T, C, σ, α)` and Lemma 9.15.
- "We use Lemmas 9.18, 9.17 and 9.15, respectively" (24133–24134) | `h18`, `h17`, and `h15` with
  Lemma A.4 and the Gaussian convolution `Lemma918.gauss_prod` for the third integral (the book
  writes "already treated", FILL: the integration against `P̄(s, x − ·)` of the bound of
  Lemma 9.15).
- "η − 1 is larger than the constant M in Lemma 9.17" (24134–24136) | `η := max 2 (M + 2)`.
- "T ⩾ C₀ with C₀ large enough that t ⩾ η⁻¹C₀ and s ⩾ ηt imply C (s/t)^{1/2} s^{−δ} ⩽ 1/4"
  (24137–24142) | `C₀ ⩾ η r^{−1/δ}` and `hsδ`, with `1/4` replaced by the parameter `ε` of the
  closing rule (`ε = 1/4` for `σ ⩾ 1`, as printed). The printed "s ⩾ ηt" is read with the book's
  later "t ⩽ s ⩽ Ct" (24148), here `s ≤ ηt`: the proof uses `s ≤ ηt` (`hsη`).
- the second term, Lemma 9.19, "since s ⩽ Ct" (24150–24160) | `h19` and `rpow_split`
  (`t^{−1/2} = η^{1/2}(t + s)^{−1/2}`).
- "Comparing the previous two displays with (9.103) ... if C ⩾ C₀ ... C̄ ⩽ ½C" (24161–24184) |
  the closing rule `hclose` of `induction_9_73_core`, with `C₀ ⩾ K(a₃ + a₄)`. For `σ ∈ [1, 2)` it
  is the triangle inequality of `O_σ` (`closing_of_one_le`, `ε = 1/4`, `K = 2`), as printed. For
  `σ ∈ (0, 1)`: ROUTE DEVIATION (erratum E-9.73-sum), `closing_of_lt_one` (`AEOsBound.add_rpow`,
  `ε = ((1 − 4^{−σ})/2)^{1/σ}`, `K = (4/(1 − 4^{−σ}))^{1/σ}`).
- "S(ηT, C, σ, α) is valid. Since η ⩾ 2, we have proved the implication (9.73)" (24185–24196) |
  the conclusion `S(2T, C, σ, α)`.

d = 2: "an additional factor log^{1/2}(t + s) should be inserted inside each of the Oσ(·)"
(24106–24108): carried by `dimLog`; the terms of Lemmas 9.17 and 9.15 carry `dimLog d (1 + t)`,
at most `dimLog d (1 + t')`; the term of Lemma 9.18 carries none, and `log^{1/2} 2 ⩽ dimLog d (1 + t')`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Induction973

open Lemma917 Lemma918

/-- `dimLog d` is monotone on `[1, ∞)`. -/
theorem dimLog_mono {r r' : ℝ} (hr : 1 ≤ r) (hrr : r ≤ r') : dimLog d r ≤ dimLog d r' := by
  unfold dimLog
  split_ifs
  · exact le_rfl
  · exact Real.rpow_le_rpow (Real.log_nonneg hr) (Real.log_le_log (by linarith) hrr) (by norm_num)

/-- `0 < dimLog d (1 + t)` for `t ⩾ 1`. -/
theorem dimLog_pos {t : ℝ} (ht : 1 ≤ t) : 0 < dimLog d (1 + t) :=
  Theorem912.log_two_rpow_pos.trans_le (Theorem912.log_two_rpow_le_dimLog ht)

/-- `t^{−1/2} u^{−d/2} = η^{1/2} u^{−1/2−d/2}` for `u = ηt`. -/
theorem rpow_split {t u η : ℝ} (ht : 0 < t) (hη : 0 < η) (hu : u = η * t) :
    t ^ (-(1 / 2 : ℝ)) * u ^ (-(d : ℝ) / 2) =
      η ^ (1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) := by
  have hu0 : 0 < u := by rw [hu]; positivity
  have ht' : t = u / η := by rw [hu]; field_simp
  have e : -(1 / 2 : ℝ) - (d : ℝ) / 2 = -(1 / 2 : ℝ) + -(d : ℝ) / 2 := by ring
  rw [e, Real.rpow_add hu0, ht', Real.div_rpow hu0.le hη.le, Real.rpow_neg hη.le (1 / 2 : ℝ),
    div_inv_eq_mul]
  ring

/-- The scale of the third integral: `t^{−1/2−d/2}(4π)^{−d/2}s^{−d/2}(4π ts/((t + s)α))^{d/2} =
α^{−d/2} t^{−1/2}(t + s)^{−d/2}`. -/
theorem conv_scale {t s α : ℝ} (ht : 0 < t) (hs : 0 < s) (hα : 0 < α) :
    t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2)) *
        (4 * Real.pi * (t * s / (t + s) / α)) ^ ((d : ℝ) / 2) =
      α ^ (-(d : ℝ) / 2) * (t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2)) := by
  have hts : 0 < t + s := add_pos ht hs
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  have hk : ∀ x : ℝ, 0 < x → x ^ (-(d : ℝ) / 2) = (x ^ ((d : ℝ) / 2))⁻¹ := fun x hx => by
    rw [neg_div, Real.rpow_neg hx.le]
  have hq : t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) = t ^ (-(1 / 2 : ℝ)) * (t ^ ((d : ℝ) / 2))⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg ht.le ((d : ℝ) / 2)]
  have hp : (4 * Real.pi * (t * s / (t + s) / α)) ^ ((d : ℝ) / 2) =
      (4 * Real.pi) ^ ((d : ℝ) / 2) * (t ^ ((d : ℝ) / 2) * s ^ ((d : ℝ) / 2)) /
        ((t + s) ^ ((d : ℝ) / 2) * α ^ ((d : ℝ) / 2)) := by
    rw [Real.mul_rpow h4.le (by positivity), Real.div_rpow (by positivity) hα.le,
      Real.div_rpow (by positivity) hts.le, Real.mul_rpow ht.le hs.le]
    ring
  have a1 : 0 < (4 * Real.pi) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos h4 _
  have a2 : 0 < t ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  have a3 : 0 < s ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hs _
  have a4 : 0 < (t + s) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hts _
  have a5 : 0 < α ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hα _
  rw [hq, hk _ h4, hk _ hs, hk _ hα, hk _ hts, hp]
  field_simp

/-- A nonnegative `X ⩽ O_σ(θ)` times a constant `c ⩽ c'` is `O_σ(θc')`. -/
theorem aeOsBound_mul_const_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {σ θ c c' : ℝ} (h : AEOsBound P X σ θ) (hX0 : ∀ ω, 0 ≤ X ω) (hcc : c ≤ c')
    (hc' : 0 < c') : AEOsBound P (fun ω => X ω * c) σ (θ * c') := by
  have h1 := (h.const_mul hc').of_le_ae (h.1.mul_const c)
    (Eventually.of_forall fun ω => by
      rw [mul_comm c' (X ω)]
      exact mul_le_mul_of_nonneg_left hcc (hX0 ω))
  exact h1.mono_scale (le_of_eq (mul_comm _ _))

/-- `|a − b| ⩽ |a| + |b|`. -/
theorem abs_sub_le_abs_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  calc |a - b| = |a + -b| := by rw [sub_eq_add_neg]
    _ ≤ |a| + |-b| := abs_add_le _ _
    _ = |a| + |b| := by rw [abs_neg]

/-- **Lemma A.4** with the constant `c_A` of `osBound_integral` (`σ ⩾ 1`) and
`osBound_integral_of_lt_one` (`σ < 1`), for almost surely measurable bounds, keeping the almost sure
integrability. -/
theorem lemmaA4 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure E} [SFinite μ] {X : E → Ω → ℝ} {θ : E → ℝ} {σ : ℝ}
    (hXm : Measurable (fun w : Ω × E => X w.2 w.1)) (hX0 : ∀ z ω, 0 ≤ X z ω)
    (hθm : Measurable θ) (hθi : Integrable θ μ) (hθpos : 0 < ∫ z, θ z ∂μ)
    (hX : ∀ z, AEOsBound P (X z) σ (θ z)) :
    (∀ᵐ ω ∂P, Integrable (fun z => X z ω) μ) ∧
      AEOsBound P (fun ω => ∫ z, X z ω ∂μ) σ
        ((if σ < 1 then (1 + (1 - σ) / (σ * Real.log 2)) ^ σ⁻¹ else 1) * ∫ z, θ z ∂μ) := by
  have hXu : Measurable (Function.uncurry X) := hXm.comp measurable_swap
  have hXz : ∀ z, OsBound P (X z) σ (θ z) := fun z =>
    (hX z).osBound_of_measurable (hXm.comp (measurable_id.prodMk measurable_const))
  have hA4 : (∀ᵐ ω ∂P, Integrable (fun z => X z ω) μ) ∧
      OsBound P (fun ω => ∫ z, X z ω ∂μ) σ
        ((if σ < 1 then (1 + (1 - σ) / (σ * Real.log 2)) ^ σ⁻¹ else 1) * ∫ z, θ z ∂μ) := by
    split_ifs with h
    · exact osBound_integral_of_lt_one h hXu hX0 hθm hθi hθpos hXz
    · rw [one_mul]; exact osBound_integral (not_lt.1 h) hXu hX0 hθm hθi hθpos hXz
  exact ⟨hA4.1, hA4.2.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)⟩

/-- **The split (9.75)** of the first term of (9.103), for one coefficient field:
`|∫(P − K)P(s, x, ·)| ⩽ ∫|P − K||P(s, x, ·) − P̄| + |∫(P − Q)P̄| + ∫|K − Q|P̄`. If `(P − K)P(s, x, ·)`
is not integrable its integral is `0` (the convention of the Bochner integral). -/
theorem abs_integral_split {p k q gs pb : Vec d → ℝ} {c : ℝ}
    (hf : Integrable (fun z => p z - k z)) (hkq : Integrable (fun z => (k z - q z) * pb z))
    (hpbm : AEStronglyMeasurable pb) (hpb0 : ∀ z, 0 ≤ pb z) (hpbc : ∀ z, pb z ≤ c) :
    |∫ z, (p z - k z) * gs z| ≤
      (∫ z, |p z - k z| * |gs z - pb z|) + |∫ z, (p z - q z) * pb z| + ∫ z, |k z - q z| * pb z := by
  have hR1 : 0 ≤ ∫ z, |p z - k z| * |gs z - pb z| :=
    integral_nonneg fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR3 : 0 ≤ ∫ z, |k z - q z| * pb z :=
    integral_nonneg fun z => mul_nonneg (abs_nonneg _) (hpb0 z)
  by_cases hI : Integrable (fun z => (p z - k z) * gs z)
  · have h1 : Integrable (fun z => (p z - k z) * pb z) :=
      hf.mul_bdd hpbm (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hpb0 z)]; exact hpbc z)
    have h2 : Integrable (fun z => (p z - q z) * pb z) :=
      (h1.add hkq).congr (Eventually.of_forall fun z => by simp only [Pi.add_apply]; ring)
    have h3 : Integrable (fun z => (p z - k z) * (gs z - pb z)) :=
      (hI.sub h1).congr (Eventually.of_forall fun z => by simp only [Pi.sub_apply]; ring)
    have h32 : Integrable (fun z => (p z - k z) * (gs z - pb z) + (p z - q z) * pb z) :=
      h3.add h2
    have e : ∫ z, (p z - k z) * gs z = (∫ z, (p z - k z) * (gs z - pb z)) +
        (∫ z, (p z - q z) * pb z) - ∫ z, (k z - q z) * pb z := by
      rw [← integral_add h3 h2, ← integral_sub h32 hkq]
      congr 1
      funext z
      ring
    rw [e]
    have b1 : |∫ z, (p z - k z) * (gs z - pb z)| ≤ ∫ z, |p z - k z| * |gs z - pb z| := by
      refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
      congr 1
      funext z
      exact abs_mul _ _
    have b3 : |∫ z, (k z - q z) * pb z| ≤ ∫ z, |k z - q z| * pb z := by
      refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
      congr 1
      funext z
      rw [abs_mul, abs_of_nonneg (hpb0 z)]
    calc |(∫ z, (p z - k z) * (gs z - pb z)) + (∫ z, (p z - q z) * pb z) -
          ∫ z, (k z - q z) * pb z|
        ≤ |(∫ z, (p z - k z) * (gs z - pb z)) + (∫ z, (p z - q z) * pb z)| +
            |∫ z, (k z - q z) * pb z| := abs_sub_le_abs_add _ _
      _ ≤ |∫ z, (p z - k z) * (gs z - pb z)| + |∫ z, (p z - q z) * pb z| +
            |∫ z, (k z - q z) * pb z| := by
          have := abs_add_le (∫ z, (p z - k z) * (gs z - pb z)) (∫ z, (p z - q z) * pb z)
          linarith
      _ ≤ _ := by gcongr
  · rw [integral_undef hI, abs_zero]
    positivity

/-- **The closing step for `σ ∈ [1, 2)`** (AKM.txt 24161–24184), by the triangle inequality of
`O_σ` (`AEOsBound.add`): the four bounds `¼Cg`, `¼Cg`, `a₃g`, `a₄g` with `2(a₃ + a₄) ⩽ C` sum to
`O_σ(Cg)`. -/
theorem closing_of_one_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {σ : ℝ}
    (hσ1 : 1 ≤ σ) {X₁ X₂ X₃ X₄ : Ω → ℝ} {Cs a₃ a₄ g : ℝ} (hg : 0 < g)
    (h₁ : AEOsBound P X₁ σ (1 / 4 * Cs * g)) (h₂ : AEOsBound P X₂ σ (1 / 4 * Cs * g))
    (h₃ : AEOsBound P X₃ σ (a₃ * g)) (h₄ : AEOsBound P X₄ σ (a₄ * g))
    (hC : 2 * (a₃ + a₄) ≤ Cs) :
    AEOsBound P (fun ω => X₁ ω + X₂ ω + X₃ ω + X₄ ω) σ (Cs * g) :=
  (((h₁.add h₂ hσ1).add h₃ hσ1).add h₄ hσ1).mono_scale (by nlinarith)

/-- **The closing step for `σ ∈ (0, 1)`**, ROUTE DEVIATION (erratum E-9.73-sum): AKM.txt
24149–24184 sums the `O_σ` bounds with the exact triangle inequality, which is false for `σ < 1`;
replaced by the `σ`-triangle inequality `AEOsBound.add_rpow` and, for the term of Lemma 9.18,
`ε := ((1 − 4^{−σ})/2)^{1/σ}` in place of `1/4`. With `K := (4/(1 − 4^{−σ}))^{1/σ}` and
`K(a₃ + a₄) ⩽ C`:
`(εCg)^σ + (¼Cg)^σ + (a₃g)^σ + (a₄g)^σ ⩽ ((1 − 4^{−σ})/2 + 4^{−σ} + (1 − 4^{−σ})/2)(Cg)^σ = (Cg)^σ`. -/
theorem closing_of_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) {X₁ X₂ X₃ X₄ : Ω → ℝ} {Cs a₃ a₄ g : ℝ} (hg : 0 < g)
    (ha₃ : 0 < a₃) (ha₄ : 0 < a₄)
    (h₁ : AEOsBound P X₁ σ (((1 - (4 : ℝ) ^ (-σ)) / 2) ^ σ⁻¹ * Cs * g))
    (h₂ : AEOsBound P X₂ σ (1 / 4 * Cs * g))
    (h₃ : AEOsBound P X₃ σ (a₃ * g)) (h₄ : AEOsBound P X₄ σ (a₄ * g))
    (hC : (4 / (1 - (4 : ℝ) ^ (-σ))) ^ σ⁻¹ * (a₃ + a₄) ≤ Cs) :
    AEOsBound P (fun ω => X₁ ω + X₂ ω + X₃ ω + X₄ ω) σ (Cs * g) := by
  have hσ0' : σ ≠ 0 := hσ0.ne'
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (4 : ℝ) ^ (-σ) := ⟨_, rfl⟩
  rw [← hu] at h₁ hC
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u < 1 := by rw [hu]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = (1 - u) / 2 := ⟨_, rfl⟩
  rw [← hw] at h₁
  have hw0 : 0 < w := by rw [hw]; linarith
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 4 / (1 - u) := ⟨_, rfl⟩
  rw [← hk] at hC
  have hk0 : 0 < k := by rw [hk]; exact div_pos (by norm_num) (by linarith)
  have hK0 : 0 < k ^ σ⁻¹ := Real.rpow_pos_of_pos hk0 _
  have hCs : 0 < Cs := lt_of_lt_of_le (by positivity) hC
  have hc : 0 < Cs * g := mul_pos hCs hg
  have e1 : (w ^ σ⁻¹ * Cs * g) ^ σ = w * (Cs * g) ^ σ := by
    rw [mul_assoc, Real.mul_rpow (by positivity) hc.le, Real.rpow_inv_rpow hw0.le hσ0']
  have e2 : (1 / 4 * Cs * g) ^ σ = u * (Cs * g) ^ σ := by
    rw [mul_assoc, Real.mul_rpow (by norm_num) hc.le, hu, one_div,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4)]
  have e34 : (a₃ * g) ^ σ + (a₄ * g) ^ σ ≤ w * (Cs * g) ^ σ := by
    have hb : (a₃ + a₄) * g ≤ Cs * g / k ^ σ⁻¹ := by
      rw [le_div_iff₀ hK0]
      calc (a₃ + a₄) * g * k ^ σ⁻¹ = (k ^ σ⁻¹ * (a₃ + a₄)) * g := by ring
        _ ≤ Cs * g := mul_le_mul_of_nonneg_right hC hg.le
    have h3' : (a₃ * g) ^ σ ≤ ((a₃ + a₄) * g) ^ σ :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) hσ0.le
    have h4' : (a₄ * g) ^ σ ≤ ((a₃ + a₄) * g) ^ σ :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) hσ0.le
    have hb' : ((a₃ + a₄) * g) ^ σ ≤ (Cs * g / k ^ σ⁻¹) ^ σ :=
      Real.rpow_le_rpow (by positivity) hb hσ0.le
    have hK : (Cs * g / k ^ σ⁻¹) ^ σ = (Cs * g) ^ σ * ((1 - u) / 4) := by
      rw [Real.div_rpow hc.le hK0.le, Real.rpow_inv_rpow hk0.le hσ0', hk]
      have : (1 : ℝ) - u ≠ 0 := by linarith
      field_simp
    have hw' : w * (Cs * g) ^ σ = 2 * ((Cs * g) ^ σ * ((1 - u) / 4)) := by rw [hw]; ring
    linarith
  have s12 := AEOsBound.add_rpow h₁ h₂ hσ1.le
  have s123 := AEOsBound.add_rpow s12 h₃ hσ1.le
  rw [Real.rpow_inv_rpow (by positivity :
    (0 : ℝ) ≤ (w ^ σ⁻¹ * Cs * g) ^ σ + (1 / 4 * Cs * g) ^ σ) hσ0'] at s123
  have s := AEOsBound.add_rpow s123 h₄ hσ1.le
  rw [Real.rpow_inv_rpow (by positivity :
    (0 : ℝ) ≤ (w ^ σ⁻¹ * Cs * g) ^ σ + (1 / 4 * Cs * g) ^ σ + (a₃ * g) ^ σ) hσ0'] at s
  refine AEOsBound.mono_scale s ?_
  rw [e1, e2]
  have hsum : w * (Cs * g) ^ σ + u * (Cs * g) ^ σ + (a₃ * g) ^ σ + (a₄ * g) ^ σ ≤
      (Cs * g) ^ σ := by
    have : w * (Cs * g) ^ σ + u * (Cs * g) ^ σ + w * (Cs * g) ^ σ = (Cs * g) ^ σ := by
      rw [hw]; ring
    linarith
  calc (w * (Cs * g) ^ σ + u * (Cs * g) ^ σ + (a₃ * g) ^ σ + (a₄ * g) ^ σ) ^ σ⁻¹
      ≤ ((Cs * g) ^ σ) ^ σ⁻¹ := Real.rpow_le_rpow (by positivity) hsum (inv_nonneg.2 hσ0.le)
    _ = Cs * g := Real.rpow_rpow_inv hc.le hσ0'

/-- **The choice of `C₀` for Lemma 9.18** (AKM.txt 24137–24142): if `s ⩽ ηt`, `s ⩾ r^{−1/δ}` and
`c₁₈η^{1/2}r = ε log^{1/2} 2`, then `C₁₈(s/t)^{1/2}s^{−δ} ⩽ εL` for `L ⩾ log^{1/2} 2`. -/
theorem scale_9_18 {C₁₈ c18 η r δ ε s t l2 L : ℝ} (hC18 : C₁₈ ≤ c18) (hc18p : 0 < c18)
    (hη0 : 0 < η) (hrp : 0 < r) (hδ : 0 < δ) (ht0 : 0 < t) (hs0 : 0 < s) (hsη : s ≤ η * t)
    (hrs : r ^ (-δ⁻¹) ≤ s) (hr' : c18 * η ^ (1 / 2 : ℝ) * r = ε * l2) (hε : 0 < ε)
    (hl2L : l2 ≤ L) :
    C₁₈ * (s / t) ^ (1 / 2 : ℝ) * s ^ (-δ) ≤ ε * L := by
  have hst : (s / t) ^ (1 / 2 : ℝ) ≤ η ^ (1 / 2 : ℝ) := by
    refine Real.rpow_le_rpow (div_nonneg hs0.le ht0.le) ?_ (by norm_num)
    rw [div_le_iff₀ ht0]
    exact hsη
  have hsδr : s ^ (-δ) ≤ r := by
    have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hrp _) hrs (neg_nonpos.2 hδ.le)
    rwa [← Real.rpow_mul hrp.le, neg_mul_neg, inv_mul_cancel₀ hδ.ne', Real.rpow_one] at h
  have hA : 0 ≤ (s / t) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (div_nonneg hs0.le ht0.le) _
  have hB : 0 ≤ s ^ (-δ) := Real.rpow_nonneg hs0.le _
  have hX0 : 0 ≤ (s / t) ^ (1 / 2 : ℝ) * s ^ (-δ) := mul_nonneg hA hB
  calc C₁₈ * (s / t) ^ (1 / 2 : ℝ) * s ^ (-δ) = C₁₈ * ((s / t) ^ (1 / 2 : ℝ) * s ^ (-δ)) := by ring
    _ ≤ c18 * ((s / t) ^ (1 / 2 : ℝ) * s ^ (-δ)) := mul_le_mul_of_nonneg_right hC18 hX0
    _ ≤ c18 * (η ^ (1 / 2 : ℝ) * r) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hst hsδr hB ?_) hc18p.le
        exact Real.rpow_nonneg hη0.le _
    _ = ε * l2 := by rw [← hr']; ring
    _ ≤ ε * L := mul_le_mul_of_nonneg_left hl2L hε.le

section Pieces

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {φ : (k : Fin d) → Corrector P (unitVector k)}

/-- FILL: the almost sure integrability of `(P − K)(t, ·, y)`, by Lemma A.4 from the bound of
`S(T, C, σ, α)` at every `z` (needed to split the integral (9.75)). -/
theorem integrable_P_K [IsProbabilityMeasure P]
    (hG : Measurable
      (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hφ : ∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2))
    {σ α Cs t : ℝ} (y : Vec d) (hα0 : 0 < α) (ht0 : 0 < t)
    (hK : 0 < Cs * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2))
    (hS : ∀ z, AEOsBound P (fun a => |G a t z y -
        twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y|) σ
      (Cs * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (z - y) / (4 * t)))) :
    ∀ᵐ a ∂P, Integrable (fun z => |G a t z y -
      twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y|) := by
  obtain ⟨hGm, -, hKm⟩ := measurable_green_Q_K (homogenizedMatrix P) hG hφ t y
  obtain ⟨hgi, hgint⟩ := integral_exp_neg_euclideanSq_sub (d := d) hα0 ht0 y
  have hθpos : 0 < ∫ z, Cs * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
      Real.exp (-α * euclideanSq (z - y) / (4 * t)) := by
    rw [integral_const_mul, hgint]
    exact mul_pos hK (Real.rpow_pos_of_pos (by positivity) _)
  have hθm : Measurable (fun z : Vec d => Cs * dimLog d (1 + t) *
      t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Real.exp (-α * euclideanSq (z - y) / (4 * t))) :=
    Continuous.measurable (by unfold euclideanSq dot; fun_prop)
  exact (lemmaA4 (X := fun z a => |G a t z y -
      twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y|)
    (θ := fun z => Cs * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
      Real.exp (-α * euclideanSq (z - y) / (4 * t)))
    ((hGm.sub hKm).abs) (fun _ _ => abs_nonneg _) hθm (hgi.const_mul _) hθpos hS).1

/-- **The third integral of (9.75)**, "already treated in Lemma 9.15": FILL, the bound of
Lemma 9.15 at every `z`, times `P̄(s, x − z) ⩽ (4πs)^{−d/2}exp(−α|x − z|²/(4s))`, integrated by
Lemma A.4 and the Gaussian convolution (`gauss_prod`, `conv_scale`); with the almost sure
integrability of `(K − Q)(t, ·, y)P̄(s, x − ·)`. -/
theorem third_term [IsProbabilityMeasure P] (hsymm : (homogenizedMatrix P).transpose =
      homogenizedMatrix P) (hAb : HomogenizedMatrixBounds (homogenizedMatrix P) Λ)
    (hdet : 0 ≤ (homogenizedMatrix P).det) (hΛ0 : 0 < Λ)
    (hG : Measurable
      (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hφ : ∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2))
    {σ α c15 t s : ℝ} (x y : Vec d) (hα0 : 0 < α) (hαΛ : α ≤ Λ⁻¹) (ht0 : 0 < t)
    (hs0 : 0 < s) (hc15 : 0 < c15) (hLt0 : 0 < dimLog d (1 + t))
    (h15 : ∀ z, AEOsBound P (fun a =>
        |twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y -
          firstMomentHeatKernel (homogenizedMatrix P) (G a) t z y|) σ
      (c15 * (dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (z - y) / (4 * t))))) :
    (∀ᵐ a ∂P, Integrable (fun z =>
      (twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y -
        firstMomentHeatKernel (homogenizedMatrix P) (G a) t z y) *
        homogenizedHeatKernel (homogenizedMatrix P) s (x - z))) ∧
    AEOsBound P (fun a => ∫ z,
        |twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y -
          firstMomentHeatKernel (homogenizedMatrix P) (G a) t z y| *
        homogenizedHeatKernel (homogenizedMatrix P) s (x - z)) σ
      ((if σ < 1 then (1 + (1 - σ) / (σ * Real.log 2)) ^ σ⁻¹ else 1) * c15 * dimLog d (1 + t) *
        (α ^ (-(d : ℝ) / 2) * (t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2))) *
        Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) := by
  obtain ⟨-, hQm, hKm⟩ := measurable_green_Q_K (homogenizedMatrix P) hG hφ t y
  have hPbc : Continuous (fun z : Vec d => homogenizedHeatKernel (homogenizedMatrix P) s (x - z)) :=
    (contDiff_homogenizedHeatKernel _ s).continuous.comp (continuous_const.sub continuous_id)
  have hPb0 : ∀ z, 0 ≤ homogenizedHeatKernel (homogenizedMatrix P) s (x - z) := fun z =>
    homogenizedHeatKernel_nonneg hdet hs0 _
  have h4s : 0 < (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by positivity
  have hPbg : ∀ z, homogenizedHeatKernel (homogenizedMatrix P) s (x - z) ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (x - z) / (4 * s)) := by
    intro z
    refine (homogenizedHeatKernel_le_gauss hsymm hAb hΛ0 hs0 (x - z)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h4s.le
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have he := eSq_nonneg (x - z)
    have := mul_le_mul_of_nonneg_right hαΛ he
    linarith
  obtain ⟨κ, hκ⟩ : ∃ k : ℝ, k = c15 * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
      ((4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2)) := ⟨_, rfl⟩
  have hκp : 0 < κ := by rw [hκ]; positivity
  obtain ⟨hgpi, hgpint⟩ := gauss_prod (d := d) hα0 ht0 hs0 x y
  have hθ3m : Measurable (fun z : Vec d => κ * (Real.exp (-α * euclideanSq (z - y) / (4 * t)) *
      Real.exp (-α * euclideanSq (x - z) / (4 * s)))) :=
    Continuous.measurable (by unfold euclideanSq dot; fun_prop)
  have hθ3pos : 0 < ∫ z, κ * (Real.exp (-α * euclideanSq (z - y) / (4 * t)) *
      Real.exp (-α * euclideanSq (x - z) / (4 * s))) := by
    rw [integral_const_mul, hgpint]; positivity
  have hX3 : ∀ z, AEOsBound P (fun a =>
      |twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y -
        firstMomentHeatKernel (homogenizedMatrix P) (G a) t z y| *
        homogenizedHeatKernel (homogenizedMatrix P) s (x - z)) σ
      (κ * (Real.exp (-α * euclideanSq (z - y) / (4 * t)) *
        Real.exp (-α * euclideanSq (x - z) / (4 * s)))) := by
    intro z
    refine (aeOsBound_mul_const_le (h15 z) (fun _ => abs_nonneg _) (hPbg z)
      (by positivity)).mono_scale (le_of_eq ?_)
    rw [hκ]
    ring
  have h3 := lemmaA4 (X := fun z a =>
        |twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y -
          firstMomentHeatKernel (homogenizedMatrix P) (G a) t z y| *
        homogenizedHeatKernel (homogenizedMatrix P) s (x - z))
      (θ := fun z => κ * (Real.exp (-α * euclideanSq (z - y) / (4 * t)) *
        Real.exp (-α * euclideanSq (x - z) / (4 * s))))
      (((hKm.sub hQm).abs).mul (hPbc.measurable.comp measurable_snd))
      (fun z _ => mul_nonneg (abs_nonneg _) (hPb0 z)) hθ3m (hgpi.const_mul _) hθ3pos hX3
  refine ⟨?_, h3.2.mono_scale (le_of_eq ?_)⟩
  · filter_upwards [h3.1] with a ha
    refine ha.mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact (((hKm.sub hQm).comp (measurable_const.prodMk measurable_id)).mul
        hPbc.measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hPb0 z)]
  · rw [integral_const_mul, hgpint, ← conv_scale (d := d) ht0 hs0 hα0, hκ]
    ring

end Pieces

end Induction973

open Lemma917 Lemma918 Induction973

/-- **The induction step (9.73) for a given closing rule** (AKM.txt 24103–24196): printed step
proved; inputs open (the Duhamel formula (9.74), Lemmas 9.15, 9.17, 9.18, 9.19). The closing rule
`hclose` sums the four `O_σ` bounds of the proof: the term of Lemma 9.18 at `εCg` (the book's
`ε = 1/4`), the term of Lemma 9.17 at `¼Cg`, and the terms of Lemmas 9.15 and 9.19 at `a₃g`, `a₄g`,
for `C ⩾ K(a₃ + a₄)`. For `σ ∈ [1, 2)` it is `closing_of_one_le` (the printed triangle inequality);
for `σ ∈ (0, 1)` it is `closing_of_lt_one` (erratum E-9.73-sum). -/
theorem induction_9_73_core (hb20 : duhamel_9_74_statement) (h915 : lemma_9_15_statement)
    (h917 : lemma_9_17_statement) (h918 : lemma_9_18_statement) (h919 : lemma_9_19_statement)
    {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) {ε K : ℝ} (hε : 0 < ε)
    (hclose : ∀ (P : Measure (CoefficientField d Λ)) (X₁ X₂ X₃ X₄ : CoefficientField d Λ → ℝ)
      (Cs a₃ a₄ g : ℝ), 0 < g → 0 < a₃ → 0 < a₄ →
      AEOsBound P X₁ σ (ε * Cs * g) → AEOsBound P X₂ σ (1 / 4 * Cs * g) →
      AEOsBound P X₃ σ (a₃ * g) → AEOsBound P X₄ σ (a₄ * g) → K * (a₃ + a₄) ≤ Cs →
      AEOsBound P (fun ω => X₁ ω + X₂ ω + X₃ ω + X₄ ω) σ (Cs * g)) :
    ∃ C₀ : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ T Cs : ℝ, C₀ ≤ T → C₀ ≤ Cs →
        greenExpansionBound P G φ (ENNReal.ofReal T) Cs σ α →
          greenExpansionBound P G φ (ENNReal.ofReal (2 * T)) Cs σ α := by
  -- the constants, in the book's order
  obtain ⟨C₁₅, h15⟩ := h915 d hd Λ hΛ σ hσ α hα
  obtain ⟨M, h17⟩ := h917 d hd Λ hΛ σ hσ α hα
  obtain ⟨δ, hδ, h18'⟩ := h918 d hd Λ hΛ σ hσ
  obtain ⟨C₁₈, h18⟩ := h18' α hα
  obtain ⟨C₁₉, h19⟩ := h919 d hd Λ hΛ σ hσ α hα
  have hα0 : 0 < α := hα.1
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨c15, hc15⟩ : ∃ c : ℝ, c = max C₁₅ 1 := ⟨_, rfl⟩
  obtain ⟨c18, hc18⟩ : ∃ c : ℝ, c = max C₁₈ 1 := ⟨_, rfl⟩
  obtain ⟨c19, hc19⟩ : ∃ c : ℝ, c = max C₁₉ 1 := ⟨_, rfl⟩
  have hC15 : C₁₅ ≤ c15 := by rw [hc15]; exact le_max_left _ _
  have hC18 : C₁₈ ≤ c18 := by rw [hc18]; exact le_max_left _ _
  have hC19 : C₁₉ ≤ c19 := by rw [hc19]; exact le_max_left _ _
  have hc15p : 0 < c15 := by rw [hc15]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc18p : 0 < c18 := by rw [hc18]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc19p : 0 < c19 := by rw [hc19]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨η, hηdef⟩ : ∃ e : ℝ, e = max 2 (M + 2) := ⟨_, rfl⟩
  have hη2 : 2 ≤ η := by rw [hηdef]; exact le_max_left _ _
  have hηM : M + 2 ≤ η := by rw [hηdef]; exact le_max_right _ _
  have hη0 : 0 < η := by linarith
  have hηh : 0 < η ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hη0 _
  obtain ⟨l2, hl2⟩ : ∃ l : ℝ, l = Real.log 2 ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hl2p : 0 < l2 := by rw [hl2]; exact Theorem912.log_two_rpow_pos
  obtain ⟨cA, hcA⟩ : ∃ c : ℝ, c = if σ < 1 then (1 + (1 - σ) / (σ * Real.log 2)) ^ σ⁻¹ else 1 :=
    ⟨_, rfl⟩
  have hcAp : 0 < cA := by rw [hcA]; exact cA_pos hσ.1
  have hαd : 0 < α ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hα0 _
  obtain ⟨a₃, ha₃⟩ : ∃ a : ℝ, a = cA * c15 * α ^ (-(d : ℝ) / 2) * η ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  obtain ⟨a₄, ha₄⟩ : ∃ a : ℝ, a = c19 * η ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have ha₃p : 0 < a₃ := by rw [ha₃]; positivity
  have ha₄p : 0 < a₄ := by rw [ha₄]; positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ε * l2 / (c18 * η ^ (1 / 2 : ℝ)) := ⟨_, rfl⟩
  have hrp : 0 < r := by rw [hr]; positivity
  have hr' : c18 * η ^ (1 / 2 : ℝ) * r = ε * l2 := by
    rw [hr]
    have : c18 * η ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨max (max η (η * r ^ (-δ⁻¹))) (K * (a₃ + a₄)), ?_⟩
  intro P G DxG DyG φ hdata hφ hcont T Cs hT hCs hS
  have : IsProbabilityMeasure P := hdata.law.1
  obtain ⟨hsymm, hAb⟩ := homogenizedMatrix_symmetric_elliptic hΛ hdata.law
  have hdet : 0 ≤ (homogenizedMatrix P).det := by
    obtain ⟨_, lam, _, hlam, hdetA, _⟩ := exists_inverse_eigenframe hsymm hAb
    linarith [one_le_det_of_frame hlam hdetA]
  have hTη : η ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTr : η * r ^ (-δ⁻¹) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hCK : K * (a₃ + a₄) ≤ Cs := le_trans (le_max_right _ _) hCs
  have hT1 : 1 ≤ T := by linarith
  have hCs1 : 1 ≤ Cs := by
    have : η ≤ Cs := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCs
    linarith
  have hCs0 : 0 < Cs := by linarith
  intro t' ht'1 ht'T x y
  by_cases hle : t' ≤ T
  · exact hS t' ht'1 (ENNReal.ofReal_le_ofReal hle) x y
  replace hle : T < t' := not_le.1 hle
  have ht'2T : t' ≤ 2 * T := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 ht'T
  -- the times `t = t'/η` and `s = t' − t` (AKM.txt 24111–24114)
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = t' / η := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = t' - t := ⟨_, rfl⟩
  have hts' : t + s = t' := by rw [hsdef]; ring
  have htη : t' = η * t := by rw [htdef]; field_simp
  have ht1 : 1 < t := by
    rw [htdef, lt_div_iff₀ hη0]
    linarith
  have ht0 : 0 < t := by linarith
  have htT : t ≤ T := by
    rw [htdef, div_le_iff₀ hη0]
    have : T * 2 ≤ T * η := mul_le_mul_of_nonneg_left hη2 (by linarith)
    linarith
  have hs_eq : s = (η - 1) * t := by rw [hsdef, htη]; ring
  have hts : t ≤ s := by rw [hs_eq]; exact le_mul_of_one_le_left ht0.le (by linarith)
  have hs0 : 0 < s := by linarith
  have hMs : M * t ≤ s := by
    rw [hs_eq]; exact mul_le_mul_of_nonneg_right (by linarith) ht0.le
  have hsη : s ≤ η * t := by rw [hs_eq]; linarith
  have hu : t + s = η * t := by rw [hts', htη]
  have hrt : r ^ (-δ⁻¹) ≤ t := by
    rw [htdef, le_div_iff₀ hη0, mul_comm]
    linarith
  subst hts'
  -- the profile `g` of `S(2T)` at `t + s`
  obtain ⟨L, hL⟩ : ∃ l : ℝ, l = dimLog d (1 + (t + s)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ w : ℝ, w = (t + s) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ e : ℝ, e = Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) := ⟨_, rfl⟩
  have hLp : 0 < L := by rw [hL]; exact dimLog_pos (by linarith)
  have hWp : 0 < W := by rw [hW]; exact Real.rpow_pos_of_pos (by linarith) _
  have hEp : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hLt : dimLog d (1 + t) ≤ L := by rw [hL]; exact dimLog_mono (by linarith) (by linarith)
  have hLt0 : 0 < dimLog d (1 + t) := dimLog_pos ht1.le
  have hl2L : l2 ≤ L := by rw [hl2, hL]; exact Theorem912.log_two_rpow_le_dimLog (by linarith)
  have hsδ : C₁₈ * (s / t) ^ (1 / 2 : ℝ) * s ^ (-δ) ≤ ε * L :=
    scale_9_18 hC18 hc18p hη0 hrp hδ ht0 hs0 hsη (hrt.trans hts) hr' hε hl2L
  -- almost sure integrability (FILL) and the third integral (Lemma 9.15 with Lemma A.4)
  have hPK := integrable_P_K hdata.family.measurable_green hφ (σ := σ) y hα0 ht0
    (by positivity) (fun z => hS t ht1.le (ENNReal.ofReal_le_ofReal htT) z y)
  have hT3 := third_term hsymm hAb hdet hΛ0 hdata.family.measurable_green hφ x y (σ := σ) hα0
    hα.2.le ht0 hs0 hc15p hLt0 (fun z => (h15 P G DxG DyG φ hdata hφ hcont z y t ht1.le).mono_scale
      (by
        have hm : 0 ≤ dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (z - y) / (4 * t)) := by positivity
        calc C₁₅ * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
              Real.exp (-α * euclideanSq (z - y) / (4 * t))
            = C₁₅ * (dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
              Real.exp (-α * euclideanSq (z - y) / (4 * t))) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hC15 hm))
  rw [← hcA] at hT3
  -- the four bounds
  have b18 := h18 P G DxG DyG φ hdata hφ hcont Cs T hCs1 hT1 hS x y t ⟨ht1, htT⟩ s hts
  have b17 := h17 P G DxG DyG φ hdata hφ hcont Cs T hCs1 hT1 hS x y t ⟨ht1, htT⟩ s hMs
  have b19 := h19 P G DxG DyG φ hdata hφ x y t ht1.le s hts
  have hsp := rpow_split (d := d) ht0 hη0 hu
  have B1 := b18.mono_scale (θ' := ε * Cs * (L * W * E)) (by
    have hCWE : 0 ≤ Cs * W * E := by positivity
    calc C₁₈ * Cs * (s / t) ^ (1 / 2 : ℝ) * s ^ (-δ) * (t + s) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))
        = Cs * W * E * (C₁₈ * (s / t) ^ (1 / 2 : ℝ) * s ^ (-δ)) := by rw [hW, hE]; ring
      _ ≤ Cs * W * E * (ε * L) := mul_le_mul_of_nonneg_left hsδ hCWE
      _ = ε * Cs * (L * W * E) := by ring)
  have B2 := b17.mono_scale (θ' := 1 / 4 * Cs * (L * W * E)) (by
    have hCWE : 0 ≤ 1 / 4 * Cs * W * E := by positivity
    calc 1 / 4 * Cs * dimLog d (1 + t) * (t + s) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))
        = 1 / 4 * Cs * W * E * dimLog d (1 + t) := by rw [hW, hE]; ring
      _ ≤ 1 / 4 * Cs * W * E * L := mul_le_mul_of_nonneg_left hLt hCWE
      _ = 1 / 4 * Cs * (L * W * E) := by ring)
  have B3 := hT3.2.mono_scale (θ' := a₃ * (L * W * E)) (by
    have hm : 0 ≤ cA * c15 * α ^ (-(d : ℝ) / 2) * η ^ (1 / 2 : ℝ) * W * E := by positivity
    calc cA * c15 * dimLog d (1 + t) *
          (α ^ (-(d : ℝ) / 2) * (t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2))) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))
        = cA * c15 * α ^ (-(d : ℝ) / 2) * η ^ (1 / 2 : ℝ) * W * E * dimLog d (1 + t) := by
          rw [hsp, hW, hE]; ring
      _ ≤ cA * c15 * α ^ (-(d : ℝ) / 2) * η ^ (1 / 2 : ℝ) * W * E * L :=
          mul_le_mul_of_nonneg_left hLt hm
      _ = a₃ * (L * W * E) := by rw [ha₃]; ring)
  have B4 := b19.mono_scale (θ' := a₄ * (L * W * E)) (by
    have e1 : 1 + t + s = 1 + (t + s) := by ring
    have hm : 0 ≤ L * E * (η ^ (1 / 2 : ℝ) * W) := by positivity
    calc C₁₉ * dimLog d (1 + t + s) * t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))
        = C₁₉ * (L * E * (t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2))) := by
          rw [e1, hL, hE]; ring
      _ = C₁₉ * (L * E * (η ^ (1 / 2 : ℝ) * W)) := by rw [hsp, hW]
      _ ≤ c19 * (L * E * (η ^ (1 / 2 : ℝ) * W)) := mul_le_mul_of_nonneg_right hC19 hm
      _ = a₄ * (L * W * E) := by rw [ha₄]; ring)
  have hsum := hclose P _ _ _ _ Cs a₃ a₄ (L * W * E) (by positivity) ha₃p ha₄p B1 B2 B3 B4 hCK
  -- the pointwise bound, from (9.103) and (9.75)
  obtain ⟨hGm, -, hKm⟩ :=
    measurable_green_Q_K (homogenizedMatrix P) hdata.family.measurable_green hφ t y
  obtain ⟨hGm', -, hKm'⟩ :=
    measurable_green_Q_K (homogenizedMatrix P) hdata.family.measurable_green hφ (t + s) y
  have hmeas : AEMeasurable (fun a => |G a (t + s) x y - twoScaleFirstMoment (homogenizedMatrix P)
      (G a) (fun k => (φ k).potential a) (t + s) x y|) P :=
    ((hGm'.sub hKm').comp (measurable_id.prodMk measurable_const)).abs.aemeasurable
  have hPbc : Continuous (fun z : Vec d => homogenizedHeatKernel (homogenizedMatrix P) s (x - z)) :=
    (contDiff_homogenizedHeatKernel _ s).continuous.comp (continuous_const.sub continuous_id)
  have hPb0 : ∀ z, 0 ≤ homogenizedHeatKernel (homogenizedMatrix P) s (x - z) := fun z =>
    homogenizedHeatKernel_nonneg hdet hs0 _
  have hPbb : ∀ z, homogenizedHeatKernel (homogenizedMatrix P) s (x - z) ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by
    intro z
    refine (homogenizedHeatKernel_le_gauss hsymm hAb hΛ0 hs0 (x - z)).trans ?_
    have h4s : 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) := by positivity
    have : Real.exp (-(Λ⁻¹) * euclideanSq (x - z) / (4 * s)) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have he := eSq_nonneg (x - z)
      have : 0 ≤ Λ⁻¹ * euclideanSq (x - z) / (4 * s) := by positivity
      have e : -(Λ⁻¹) * euclideanSq (x - z) / (4 * s) = -(Λ⁻¹ * euclideanSq (x - z) / (4 * s)) := by
        ring
      linarith
    calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
          Real.exp (-(Λ⁻¹) * euclideanSq (x - z) / (4 * s))
        ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left this h4s
      _ = _ := mul_one _
  have hb := hb20 d hd Λ hΛ P G DxG DyG φ hdata
  have hcont' : ∀ᵐ a ∂P, ∀ k : Fin d, Continuous ((φ k).potential a) := ae_all_iff.2 hcont
  refine (hsum.of_le_ae hmeas ?_).mono_scale (le_of_eq (by rw [hL, hW, hE]; ring))
  filter_upwards [hb, hcont', hPK, hT3.1] with a hba hca hPKa hKQa
  obtain ⟨-, hid⟩ := hba hca t s ht0 hs0 x y
  have hf : Integrable (fun z => G a t z y -
      twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y) := by
    refine (integrable_norm_iff ?_).1 ?_
    · exact ((hGm.sub hKm).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs] using hPKa
  have hsplit := abs_integral_split (p := fun z => G a t z y)
    (k := fun z => twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
      t z y)
    (q := fun z => firstMomentHeatKernel (homogenizedMatrix P) (G a) t z y)
    (gs := fun z => G a s x z) (pb := fun z => homogenizedHeatKernel (homogenizedMatrix P) s (x - z))
    hf hKQa hPbc.aestronglyMeasurable hPb0 hPbb
  beta_reduce at hsplit ⊢
  rw [hid]
  refine (abs_sub_le_abs_add _ _).trans ?_
  linarith [hsplit]

/-- **The induction step (9.73)** (AKM.txt 23337–23340, proved at 24103–24196): printed step
proved; inputs open (the Duhamel formula (9.74), `duhamel_9_74_statement`; Lemmas 9.15, 9.17,
9.18, 9.19). For `σ ∈ [1, 2)` as printed (`closing_of_one_le`). For `σ ∈ (0, 1)`: ROUTE DEVIATION
(erratum E-9.73-sum): AKM.txt 24149–24184 sums the `O_σ` bounds of Lemmas 9.18, 9.17, 9.15 and
9.19 with the exact triangle inequality `X + Y ⩽ O_σ(θ₁ + θ₂)`, which is false for `σ < 1`; replaced
by the `σ`-triangle inequality `X + Y ⩽ O_σ((θ₁^σ + θ₂^σ)^{1/σ})` (`AEOsBound.add_rpow`) and, for
the term of Lemma 9.18, `C₀` chosen so that its factor is at most `ε = ((1 − 4^{−σ})/2)^{1/σ}` in
place of `1/4` (`closing_of_lt_one`). -/
theorem induction_9_73_of (hb20 : duhamel_9_74_statement) (h915 : lemma_9_15_statement)
    (h917 : lemma_9_17_statement) (h918 : lemma_9_18_statement) (h919 : lemma_9_19_statement) :
    induction_9_73_statement := by
  intro d hd Λ hΛ σ hσ α hα
  rcases lt_or_ge σ 1 with h | h
  · have hu1 : (4 : ℝ) ^ (-σ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [hσ.1])
    have hε : 0 < ((1 - (4 : ℝ) ^ (-σ)) / 2) ^ σ⁻¹ :=
      Real.rpow_pos_of_pos (by linarith) _
    exact induction_9_73_core hb20 h915 h917 h918 h919 hd hΛ hσ hα hε
      (fun _ _ _ _ _ _ _ _ _ hg h₃ h₄ h₁ h₂ h₃' h₄' hC =>
        closing_of_lt_one hσ.1 h hg h₃ h₄ h₁ h₂ h₃' h₄' hC)
  · exact induction_9_73_core hb20 h915 h917 h918 h919 hd hΛ hσ hα (ε := 1 / 4) (K := 2)
      (by norm_num) (fun _ _ _ _ _ _ _ _ _ hg _ _ h₁ h₂ h₃ h₄ hC =>
        closing_of_one_le h hg h₁ h₂ h₃ h₄ hC)

/-- **The induction step (9.73) with Lemma 9.17 from Lemma 9.15** (`lemma_9_17_of`): inputs open
(the Duhamel formula (9.74), Lemmas 9.15, 9.18, 9.19). -/
theorem induction_9_73_of_lemma_9_15 (hb20 : duhamel_9_74_statement)
    (h915 : lemma_9_15_statement) (h918 : lemma_9_18_statement)
    (h919 : lemma_9_19_statement) : induction_9_73_statement :=
  induction_9_73_of hb20 h915 (lemma_9_17_of h915) h918 h919

end QSH
