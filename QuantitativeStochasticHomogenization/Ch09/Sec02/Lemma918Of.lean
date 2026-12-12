import QuantitativeStochasticHomogenization.Ch09.Sec02.Theorem912Of

/-!
# Lemma 9.18 from (8.76), Lemma 9.15, (9.70) and the Nash–Aronson estimate (E.7)

Armstrong–Kuusi–Mourrat, Lemma 9.18 (AKM.txt 23508-23632): printed step proved; inputs open.

`lemma_9_18_of` proves `lemma_9_18_statement` from
* `greenScale_8_76`: the bound (8.76) of Theorem 8.20 above the random scale `Y_τ` of Theorem 8.20
  and Remark 8.14, in the form it takes for the data of Section 9.2 (a hypothesis of this file;
  by the ruling of lc-team-c, 9 Dec, it is to be derived from `theorem_8_20_statement` in a later
  card, see its docstring);
* `lemma_9_15_statement` (with `(σ + 2)/2` in place of `σ`), `estimate_9_70_statement` (the bound of
  `Q`), and the Nash–Aronson estimate (E.7) (`propositionE1_statement` with
  `parabolicGreenFunction_unique_statement`, as in `Theorem912Of.lean`).

## Route table (AKM.txt 23520-23632)

* `τ := d(2 + σ)/4 < d`, `Y_τ(y) ⩽ O_τ(C)` (9.78), continuity (Remark 8.14): `greenScale_8_76`
  at `τ`.
* (9.79): on `{Y_τ(z) ⩽ √s}`, Theorem 8.20, `S(T, C, σ, α)` and Lemma A.4: the first term of the
  sum; (8.76) at `(s, x, z)`.
* `1{Y_τ(z) ⩾ √s} ⩽ (Y_τ(z)²/s)^{τ/(2σ)} ⩽ O_σ(C s^{−1/2−δ})`, `δ = (2 − σ)/(4σ)`:
  `one_le_rpow_of_sqrt_lt`, `OsBound.rpow` with the exponent `p = τ/σ`.
* (9.80): Nash–Aronson, (9.63) (through (9.70)) and Lemma A.4 for `P − Q`: the second term.
* Lemma 9.15 with `(σ + 2)/2`, `1{Y_τ ⩾ √s} ⩽ O_q(C s^{−τ/(2q)})`, Lemma A.3, `q` large: the third
  term; `OsBound.mul` with `q = τ/m`, `m = τ(2 − σ)/(σ(σ + 2))` (so that the exponent is `σ`).
* (9.81) triangle inequality, then (9.79) + (9.81) give (9.77): `pointwise_9_18`, one application
  of Lemma A.4 to the sum (`core_A4`), `final_scale`, `scale_J`.

FILL (not written in the book): the Gaussian integral `∫ e_t(z − y) e_s(x − z) dz` (`gauss_prod`),
the absorption of `log^{1/2}(1 + t)` (d = 2) into `s^{−δ}` by halving `δ` (`dimLog_le_rpow`), the
measurability in `(a, z)` of the integrands (`measurable_green_Q_K`), and `Y_τ` replaced by its
positive part (the `O_τ` bound concerns it only).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **(8.76) for the data of Section 9.2** (AKM.txt 20707-20713, with the random scale of
Theorem 8.20 and Remark 8.14): the form (8.76) takes for Section 9.2 data; derived from
`theorem_8_20_statement` by `greenScale_8_76_of` (`Ch09/Sec02/GreenScale876Of.lean`), together
with Proposition E.1 and uniqueness (the Nash–Aronson constant `CA` of 8.20 is fixed as the E.1
constant), the existence of homogenization data with a.s. continuous corrector potentials, and, for
`Λ = 1` (8.20 assumes `1 < Λ`), a separate argument (`a = Id`)
(ruling lc-team-c, 9 Dec; not a named input). For every `τ ∈ (0, d)` there
is a random field `Y` with `Y(y) ⩽ O_τ(C₀)`, jointly measurable and continuous in `y`, such that,
for `√t ⩾ Y(x) ∧ Y(y)`,
`|P(t, x, y) − P̄(t, x − y)| ⩽ C t^{−δ(d−τ)} t^{−d/2} exp(−α|x − y|²/(4t))`. -/
def greenScale_8_76 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Ioo (0 : ℝ) d,
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ C : ℝ → ℝ, (∀ α, 0 < C α) ∧
    ∀ (P : Measure (CoefficientField d Λ)) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∃ Y : Vec d → CoefficientField d Λ → ℝ,
        Measurable (fun p : Vec d × CoefficientField d Λ => Y p.1 p.2) ∧
        (∀ a, Continuous (fun y => Y y a)) ∧ (∀ y, OsBound P (Y y) τ C₀) ∧
        ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ᵐ a ∂P, ∀ (x y : Vec d) (t : ℝ), 0 < t →
          min (Y x a) (Y y a) ≤ Real.sqrt t →
          |G a t x y - homogenizedHeatKernel (homogenizedMatrix P) t (x - y)| ≤
            C α * t ^ (-δ * ((d : ℝ) - τ)) * t ^ (-(d : ℝ) / 2) *
              Real.exp (-α * euclideanSq (x - y) / (4 * t))

namespace Lemma918

open Lemma917

/-- `|z − y|²/t + |x − z|²/s = |x − y|²/(t + s) + |z − c|²/(ts/(t + s))`,
`c = (sy + tx)/(t + s)`. -/
theorem gauss_exponent_identity {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y z : Vec d) :
    euclideanSq (z - y) / t + euclideanSq (x - z) / s =
      euclideanSq (x - y) / (t + s) +
        euclideanSq (z - (t + s)⁻¹ • (s • y + t • x)) / (t * s / (t + s)) := by
  have hts : 0 < t + s := add_pos ht hs
  simp only [euclideanSq, dot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  ring

/-- FILL: `∫ e_t(z − y) e_s(x − z) dz = e_{t+s}(x − y) (4π(ts/(t + s))/α)^{d/2}`. -/
theorem gauss_prod {α t s : ℝ} (hα : 0 < α) (ht : 0 < t) (hs : 0 < s) (x y : Vec d) :
    Integrable (fun z : Vec d => Real.exp (-α * euclideanSq (z - y) / (4 * t)) *
        Real.exp (-α * euclideanSq (x - z) / (4 * s))) ∧
      ∫ z : Vec d, Real.exp (-α * euclideanSq (z - y) / (4 * t)) *
          Real.exp (-α * euclideanSq (x - z) / (4 * s)) =
        Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) *
          (4 * Real.pi * (t * s / (t + s) / α)) ^ ((d : ℝ) / 2) := by
  have hts : 0 < t + s := add_pos ht hs
  have hr : 0 < t * s / (t + s) := by positivity
  have hpt : ∀ z : Vec d, Real.exp (-α * euclideanSq (z - y) / (4 * t)) *
      Real.exp (-α * euclideanSq (x - z) / (4 * s)) =
      Real.exp (-α * euclideanSq (x - y) / (4 * (t + s))) *
        Real.exp (-α * euclideanSq (z - (t + s)⁻¹ • (s • y + t • x)) /
          (4 * (t * s / (t + s)))) := by
    intro z
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have h := gauss_exponent_identity ht hs x y z
    calc -α * euclideanSq (z - y) / (4 * t) + -α * euclideanSq (x - z) / (4 * s)
        = -(α / 4) * (euclideanSq (z - y) / t + euclideanSq (x - z) / s) := by ring
      _ = -(α / 4) * (euclideanSq (x - y) / (t + s) +
          euclideanSq (z - (t + s)⁻¹ • (s • y + t • x)) / (t * s / (t + s))) := by rw [h]
      _ = _ := by field_simp; ring
  obtain ⟨hi, hint⟩ :=
    integral_exp_neg_euclideanSq_sub (d := d) hα hr ((t + s)⁻¹ • (s • y + t • x))
  refine ⟨(hi.const_mul _).congr (Eventually.of_forall fun z => (hpt z).symm), ?_⟩
  simp_rw [hpt]
  rw [integral_const_mul, hint]

/-- The positive part keeps the bound `O_s(θ)` (which concerns the positive part only). -/
theorem osBound_max_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {s θ : ℝ}
    (h : OsBound P Y s θ) : OsBound P (fun ω => max (Y ω) 0) s θ := by
  obtain ⟨hm, hs, hθ, hint⟩ := h
  refine ⟨hm.max measurable_const, hs, hθ, ?_⟩
  simpa only [max_assoc, max_self] using hint

/-- `1{Y ⩾ √s} ⩽ (Y₊²/s)^{p/2}`, in the form used: if `√s < Y` then `1 ⩽ s^{−p/2} Y₊^p`. -/
theorem one_le_rpow_of_sqrt_lt {Y s p : ℝ} (hs : 0 < s) (hp : 0 < p) (h : Real.sqrt s < Y) :
    1 ≤ s ^ (-(p / 2)) * max Y 0 ^ p := by
  have hY0 : 0 < Y := lt_of_le_of_lt (Real.sqrt_nonneg s) h
  rw [max_eq_left hY0.le]
  have h1 : s ^ (p / 2) ≤ Y ^ p := by
    have e : s ^ (p / 2) = Real.sqrt s ^ p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le]
      congr 1
      ring
    rw [e]
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _) h.le hp.le
  have h2 : s ^ (-(p / 2)) * s ^ (p / 2) = 1 := by
    rw [← Real.rpow_add hs]
    simp
  calc (1 : ℝ) = s ^ (-(p / 2)) * s ^ (p / 2) := h2.symm
    _ ≤ s ^ (-(p / 2)) * Y ^ p := by gcongr

/-- FILL: `log^{1/2}(1 + t) ⩽ C s^{ε/2}` for `1 ⩽ t ⩽ s` (the absorption of the logarithm of
`d = 2` into the power of `s`). -/
theorem dimLog_le_rpow {ε t s : ℝ} (hε : 0 < ε) (ht : 1 ≤ t) (hts : t ≤ s) :
    dimLog d (1 + t) ≤ max 1 ((2 ^ ε / ε) ^ (1 / 2 : ℝ)) * s ^ (ε / 2) := by
  have hs1 : 1 ≤ s := ht.trans hts
  have hs0 : 0 < s := by linarith
  have hsε : 1 ≤ s ^ (ε / 2) := Real.one_le_rpow hs1 (by positivity)
  have hmax : (1 : ℝ) ≤ max 1 ((2 ^ ε / ε) ^ (1 / 2 : ℝ)) := le_max_left _ _
  unfold dimLog
  split_ifs
  · calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul hmax hsε zero_le_one (by linarith)
  · have hlog : Real.log (1 + t) ≤ 2 ^ ε / ε * s ^ ε := by
      calc Real.log (1 + t) ≤ Real.log (2 * s) := Real.log_le_log (by linarith) (by linarith)
        _ ≤ (2 * s) ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
        _ = 2 ^ ε / ε * s ^ ε := by rw [Real.mul_rpow (by norm_num) hs0.le]; ring
    have hl0 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    calc Real.log (1 + t) ^ (1 / 2 : ℝ) ≤ (2 ^ ε / ε * s ^ ε) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hl0 hlog (by norm_num)
      _ = (2 ^ ε / ε) ^ (1 / 2 : ℝ) * s ^ (ε / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hs0.le]
          congr 2
          ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The bound of the three coefficients of the proof (after the Gaussian integral) by
`C 𝒞 L t^{−1/2} s^{−ε}`: `s^{−ε₁} ⩽ s^{−ε}`, `s^{−p/2} ⩽ s^{−1/2−ε} ⩽ t^{−1/2}s^{−ε}`,
`s^{−m/2} ⩽ s^{−ε}`, `1 ⩽ 𝒞` and `1 ⩽ L / log^{1/2} 2`. -/
theorem scale_J {s t L Cs c8 g2 n3 ε₁ p m ε cS l2 : ℝ} (ht : 1 ≤ t) (hts : t ≤ s)
    (hl2 : 0 < l2) (hL : l2 ≤ L) (hCs : 1 ≤ Cs) (hc8 : 0 ≤ c8) (hg2 : 0 ≤ g2) (hcS : 0 ≤ cS)
    (hε1 : ε ≤ ε₁) (hεp : 1 / 2 + ε ≤ p / 2) (hεm : ε ≤ m / 2) :
    cS * (cS * (c8 * s ^ (-ε₁) * Cs * L * t ^ (-(1 / 2 : ℝ)) + g2 * s ^ (-(p / 2))) +
        n3 * s ^ (-(m / 2)) * L * t ^ (-(1 / 2 : ℝ))) ≤
      cS * (cS * (c8 + g2 / l2) + |n3|) * Cs * (L * t ^ (-(1 / 2 : ℝ)) * s ^ (-ε)) := by
  have hs1 : 1 ≤ s := ht.trans hts
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hL0 : 0 < L := hl2.trans_le hL
  have hCs0 : 0 ≤ Cs - 1 := by linarith
  have e1 : s ^ (-ε₁) ≤ s ^ (-ε) := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have e2 : s ^ (-(p / 2)) ≤ t ^ (-(1 / 2 : ℝ)) * s ^ (-ε) := by
    calc s ^ (-(p / 2)) ≤ s ^ (-(1 / 2 : ℝ) + -ε) :=
          Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
      _ = s ^ (-(1 / 2 : ℝ)) * s ^ (-ε) := Real.rpow_add hs0 _ _
      _ ≤ t ^ (-(1 / 2 : ℝ)) * s ^ (-ε) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht0 hts (by norm_num))
            (by positivity)
  have e3 : s ^ (-(m / 2)) ≤ s ^ (-ε) := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have hP : 0 ≤ L * t ^ (-(1 / 2 : ℝ)) * s ^ (-ε) := by positivity
  have T1 : c8 * s ^ (-ε₁) * Cs * L * t ^ (-(1 / 2 : ℝ)) ≤
      c8 * Cs * (L * t ^ (-(1 / 2 : ℝ)) * s ^ (-ε)) := by
    have h0 : 0 ≤ c8 * Cs * L * t ^ (-(1 / 2 : ℝ)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left e1 h0]
  have T2 : g2 * s ^ (-(p / 2)) ≤ g2 / l2 * Cs * (L * t ^ (-(1 / 2 : ℝ)) * s ^ (-ε)) := by
    have hq : 1 ≤ L / l2 * Cs := by
      have : 1 ≤ L / l2 := (one_le_div hl2).2 hL
      nlinarith
    have h0 : 0 ≤ t ^ (-(1 / 2 : ℝ)) * s ^ (-ε) := by positivity
    calc g2 * s ^ (-(p / 2)) ≤ g2 * (t ^ (-(1 / 2 : ℝ)) * s ^ (-ε)) := by gcongr
      _ ≤ g2 * (L / l2 * Cs * (t ^ (-(1 / 2 : ℝ)) * s ^ (-ε))) := by
          apply mul_le_mul_of_nonneg_left _ hg2
          nlinarith [mul_le_mul_of_nonneg_right hq h0]
      _ = g2 / l2 * Cs * (L * t ^ (-(1 / 2 : ℝ)) * s ^ (-ε)) := by
          field_simp
  have T3 : n3 * s ^ (-(m / 2)) * L * t ^ (-(1 / 2 : ℝ)) ≤
      |n3| * Cs * (L * t ^ (-(1 / 2 : ℝ)) * s ^ (-ε)) := by
    have hA : 0 ≤ L * t ^ (-(1 / 2 : ℝ)) := by positivity
    have hX : 0 ≤ s ^ (-(m / 2)) * (L * t ^ (-(1 / 2 : ℝ))) := by positivity
    have h1 : n3 * (s ^ (-(m / 2)) * (L * t ^ (-(1 / 2 : ℝ)))) ≤
        |n3| * (s ^ (-(m / 2)) * (L * t ^ (-(1 / 2 : ℝ)))) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hX
    have h2 : |n3| * (s ^ (-(m / 2)) * (L * t ^ (-(1 / 2 : ℝ)))) ≤
        |n3| * (s ^ (-ε) * (L * t ^ (-(1 / 2 : ℝ)))) := by gcongr
    have h3 : |n3| * (s ^ (-ε) * (L * t ^ (-(1 / 2 : ℝ)))) ≤
        |n3| * Cs * (L * t ^ (-(1 / 2 : ℝ)) * s ^ (-ε)) := by
      have h0 : 0 ≤ |n3| * (s ^ (-ε) * (L * t ^ (-(1 / 2 : ℝ)))) := by positivity
      nlinarith [mul_nonneg hCs0 h0]
    calc n3 * s ^ (-(m / 2)) * L * t ^ (-(1 / 2 : ℝ)) =
          n3 * (s ^ (-(m / 2)) * (L * t ^ (-(1 / 2 : ℝ)))) := by ring
      _ ≤ _ := h1.trans (h2.trans h3)
  calc cS * (cS * (c8 * s ^ (-ε₁) * Cs * L * t ^ (-(1 / 2 : ℝ)) + g2 * s ^ (-(p / 2))) +
        n3 * s ^ (-(m / 2)) * L * t ^ (-(1 / 2 : ℝ)))
      ≤ cS * (cS * (c8 * Cs * (L * t ^ (-(1 / 2 : ℝ)) * s ^ (-ε)) +
          g2 / l2 * Cs * (L * t ^ (-(1 / 2 : ℝ)) * s ^ (-ε))) +
          |n3| * Cs * (L * t ^ (-(1 / 2 : ℝ)) * s ^ (-ε))) := by
        apply mul_le_mul_of_nonneg_left _ hcS
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add T1 T2) hcS) T3
    _ = _ := by ring

/-- The pointwise inequality of the proof, (9.79)-(9.81) before integration: on `{Y(z) ⩽ √s}` the
bound (8.76), on `{Y(z) > √s}` the triangle inequality `|P − K| ⩽ |P − Q| + |Q − K|`, the
Nash–Aronson bounds and `1 ⩽ s^{−p/2}Y₊^p`, `1 ⩽ s^{−m/2}Y₊^m`. -/
theorem pointwise_9_18 {g k q h W N B Ip Im Yz s : ℝ} (hW : 0 ≤ W) (hN : 0 ≤ N)
    (hA : Yz ≤ Real.sqrt s → |h| ≤ W) (hhN : |h| ≤ N) (hgq : |g - q| ≤ B)
    (hI : Real.sqrt s < Yz → 1 ≤ Ip ∧ 1 ≤ Im) (hB : 0 ≤ B) (hIp : 0 ≤ Ip) (hIm : 0 ≤ Im) :
    |g - k| * |h| ≤ W * |g - k| + B * N * Ip + N * Im * |k - q| := by
  have h0 : 0 ≤ B * N * Ip := by positivity
  have h1 : 0 ≤ N * Im * |k - q| := by positivity
  rcases le_or_gt Yz (Real.sqrt s) with hY | hY
  · have := mul_le_mul_of_nonneg_left (hA hY) (abs_nonneg (g - k))
    nlinarith
  · obtain ⟨hp, hm⟩ := hI hY
    have hgk : |g - k| ≤ |g - q| + |k - q| := by
      calc |g - k| = |(g - q) - (k - q)| := by ring_nf
        _ ≤ |g - q| + |k - q| := abs_sub _ _
    have e1 : |g - k| * |h| ≤ (|g - q| + |k - q|) * N :=
      mul_le_mul hgk hhN (abs_nonneg _) (by positivity)
    have e2 : |g - q| * N ≤ B * N * Ip := by
      have : |g - q| * N ≤ B * N := mul_le_mul_of_nonneg_right hgq hN
      have : B * N ≤ B * N * Ip := le_mul_of_one_le_right (by positivity) hp
      linarith
    have e3 : |k - q| * N ≤ N * Im * |k - q| := by
      have h0 : 0 ≤ N * |k - q| := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hm h0]
    have : 0 ≤ W * |g - k| := by positivity
    nlinarith

/-- The three bounds at a point `z`, summed (the input of Lemma A.4): `S(T, C, σ, α)` for `U`,
(9.78) with the exponent `p` (`τ/p = σ`), and Lemma 9.15 for `W` times (9.78) with the exponent `m`
by Lemma A.3 (`σ'(τ/m)/(σ' + τ/m) = σ`). -/
theorem osBound_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U W Yv : Ω → ℝ}
    {σ σ' τ p m θ1 θ15 C₀ c1 c2 c3 : ℝ} (hU : AEOsBound P U σ θ1) (hW : AEOsBound P W σ' θ15)
    (hWm : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω) (hY : OsBound P Yv τ C₀) (hp : 0 < p) (hm : 0 < m)
    (hpσ : τ / p = σ) (hmσ : σ' * (τ / m) / (σ' + τ / m) = σ) (hc1 : 0 < c1) (hc2 : 0 < c2)
    (hc3 : 0 < c3)
    (hXm : Measurable (fun ω => c1 * U ω + c2 * max (Yv ω) 0 ^ p +
      c3 * (W ω * max (Yv ω) 0 ^ m))) :
    OsBound P (fun ω => c1 * U ω + c2 * max (Yv ω) 0 ^ p + c3 * (W ω * max (Yv ω) 0 ^ m)) σ
      (2 * 2 ^ σ⁻¹ * (2 * 2 ^ σ⁻¹ * (c1 * θ1 + c2 * C₀ ^ p) + c3 * (θ15 * C₀ ^ m))) := by
  have hYp : ∀ r : ℝ, 0 < r → OsBound P (fun ω => max (Yv ω) 0 ^ r) (τ / r) (C₀ ^ r) :=
    fun r hr => (osBound_max_zero hY).rpow (fun _ => le_max_right _ _) hr
  have h1 := hU.const_mul hc1
  have h2 : AEOsBound P (fun ω => c2 * max (Yv ω) 0 ^ p) σ (c2 * C₀ ^ p) := by
    have h := (hYp p hp).const_mul hc2
    rw [hpσ] at h
    exact h.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)
  have h3 : AEOsBound P (fun ω => c3 * (W ω * max (Yv ω) 0 ^ m)) σ (c3 * (θ15 * C₀ ^ m)) := by
    have h := ((hW.osBound_of_measurable hWm).mul (hYp m hm) hW0
      (fun _ => Real.rpow_nonneg (le_max_right _ _) _)).const_mul hc3
    rw [hmσ] at h
    exact h.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)
  exact ((h1.add_le_sum h2).add_le_sum h3).osBound_of_measurable hXm

/-- `|P̄(s, w)| ⩽ s^{−d/2} exp(−α|w|²/(4s))` for `α < Λ⁻¹`. -/
theorem abs_kernel_le {Λ α : ℝ} {A : Mat d} (hsymm : A.transpose = A)
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ) (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) {s : ℝ}
    (hs : 0 < s) (w : Vec d) :
    |homogenizedHeatKernel A s w| ≤
      s ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq w / (4 * s)) := by
  obtain ⟨Q, lam, hQ', hlam, hdet, _⟩ := exists_inverse_eigenframe hsymm hA
  rw [abs_of_nonneg (homogenizedHeatKernel_nonneg
    (by linarith [one_le_det_of_frame hlam hdet]) hs _)]
  refine (homogenizedHeatKernel_le_gauss hsymm hA hΛ hs _).trans ?_
  have hpi : (4 * Real.pi) ^ (-(d : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.pi_gt_three])
      (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have he : Real.exp (-(Λ⁻¹) * euclideanSq w / (4 * s)) ≤
      Real.exp (-α * euclideanSq w / (4 * s)) := by
    apply Real.exp_le_exp.2
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := mul_le_mul_of_nonneg_right hα.2.le (eSq_nonneg w)
    linarith
  have h0 : 0 ≤ s ^ (-(d : ℝ) / 2) := by positivity
  calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
        Real.exp (-(Λ⁻¹) * euclideanSq w / (4 * s))
      ≤ 1 * s ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq w / (4 * s)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpi h0) he (by positivity) (by positivity)
    _ = _ := by ring

/-- `|u − v| ⩽ (|a| + |b| + 1) W` from `|u| ⩽ aW`, `|v| ⩽ bW`. -/
theorem abs_sub_le_of_le {u v a b W : ℝ} (hu : |u| ≤ a * W) (hv : |v| ≤ b * W) (hW : 0 ≤ W) :
    |u - v| ≤ (|a| + |b| + 1) * W := by
  have h1 := mul_le_mul_of_nonneg_right (le_abs_self a) hW
  have h2 := mul_le_mul_of_nonneg_right (le_abs_self b) hW
  have h3 := abs_sub u v
  nlinarith

/-- The final computation of the scale: the Gaussian integral `(4π(ts/(t + s))/α)^{d/2}`, then
`scale_J`, the absorption of `L` into `s^{ε/2}` and `t^{−1/2} ⩽ √2 (s/t)^{1/2}(t + s)^{−1/2}`
(`s ⩾ t`). -/
theorem final_scale {α t s Cs L cL ε ε₁ p m cA cS l2 C8 Gq Nc C₀ C15 E : ℝ} (hα : 0 < α)
    (ht : 1 ≤ t) (hts : t ≤ s) (hCs : 1 ≤ Cs) (hl2 : 0 < l2) (hL : l2 ≤ L)
    (hLs : L ≤ cL * s ^ (ε / 2)) (hcL : 0 < cL) (hcA : 0 ≤ cA) (hcS : 0 < cS) (hC8 : 0 ≤ C8)
    (hGq : 0 < Gq) (hNc : 0 < Nc) (hC₀ : 0 < C₀) (hE : 0 ≤ E) (hε1 : ε ≤ ε₁)
    (hεp : 1 / 2 + ε ≤ p / 2) (hεm : ε ≤ m / 2) :
    cA * ((cS * (cS * (C8 * s ^ (-ε₁) * s ^ (-(d : ℝ) / 2) *
        (Cs * L * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2)) +
        Gq * Nc * t ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * s ^ (-(p / 2)) * C₀ ^ p) +
        Nc * s ^ (-(d : ℝ) / 2) * s ^ (-(m / 2)) *
          (C15 * L * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * C₀ ^ m))) *
        (E * (4 * Real.pi * (t * s / (t + s) / α)) ^ ((d : ℝ) / 2))) ≤
      cA * (4 * Real.pi / α) ^ ((d : ℝ) / 2) *
        (cS * (cS * (C8 + Gq * Nc * C₀ ^ p / l2) + |Nc * C15 * C₀ ^ m|)) * cL * Real.sqrt 2 *
        Cs * (s / t) ^ (1 / 2 : ℝ) * s ^ (-(ε / 2)) * (t + s) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        E := by
  have hs1 : 1 ≤ s := ht.trans hts
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hts0 : 0 < t + s := by linarith
  have hD : (4 * Real.pi * (t * s / (t + s) / α)) ^ ((d : ℝ) / 2) =
      (4 * Real.pi / α) ^ ((d : ℝ) / 2) * (t ^ ((d : ℝ) / 2) * s ^ ((d : ℝ) / 2)) *
        (t + s) ^ (-(d : ℝ) / 2) := by
    have e1 : 4 * Real.pi * (t * s / (t + s) / α) = 4 * Real.pi / α * (t * s) * (t + s)⁻¹ := by
      ring
    have hab : 0 ≤ 4 * Real.pi / α := by positivity
    rw [e1, Real.mul_rpow (mul_nonneg hab (mul_nonneg ht0.le hs0.le)) (inv_nonneg.2 hts0.le),
      Real.mul_rpow hab (mul_nonneg ht0.le hs0.le), Real.mul_rpow ht0.le hs0.le,
      Real.inv_rpow hts0.le, ← Real.rpow_neg hts0.le]
    congr 2
    ring
  set Kθ := cS * (cS * (C8 * s ^ (-ε₁) * s ^ (-(d : ℝ) / 2) *
        (Cs * L * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2)) +
        Gq * Nc * t ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * s ^ (-(p / 2)) * C₀ ^ p) +
        Nc * s ^ (-(d : ℝ) / 2) * s ^ (-(m / 2)) *
          (C15 * L * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * C₀ ^ m)) with hKθ
  have hJ : Kθ * (t ^ ((d : ℝ) / 2) * s ^ ((d : ℝ) / 2)) =
      cS * (cS * (C8 * s ^ (-ε₁) * Cs * L * t ^ (-(1 / 2 : ℝ)) +
        Gq * Nc * C₀ ^ p * s ^ (-(p / 2))) +
        Nc * C15 * C₀ ^ m * s ^ (-(m / 2)) * L * t ^ (-(1 / 2 : ℝ))) := by
    have et1 : t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * t ^ ((d : ℝ) / 2) = t ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    have et2 : t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add ht0, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    have es2 : s ^ (-(d : ℝ) / 2) * s ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hs0, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    rw [hKθ]
    calc _ = cS * (cS * (C8 * s ^ (-ε₁) * Cs * L *
            (t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * t ^ ((d : ℝ) / 2)) *
            (s ^ (-(d : ℝ) / 2) * s ^ ((d : ℝ) / 2)) +
          Gq * Nc * C₀ ^ p * s ^ (-(p / 2)) * (t ^ (-(d : ℝ) / 2) * t ^ ((d : ℝ) / 2)) *
            (s ^ (-(d : ℝ) / 2) * s ^ ((d : ℝ) / 2))) +
          Nc * C15 * C₀ ^ m * s ^ (-(m / 2)) * L *
            (t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * t ^ ((d : ℝ) / 2)) *
            (s ^ (-(d : ℝ) / 2) * s ^ ((d : ℝ) / 2))) := by ring
      _ = _ := by rw [et1, et2, es2]; ring
  have hJle : Kθ * (t ^ ((d : ℝ) / 2) * s ^ ((d : ℝ) / 2)) ≤
      cS * (cS * (C8 + Gq * Nc * C₀ ^ p / l2) + |Nc * C15 * C₀ ^ m|) * Cs *
        (L * t ^ (-(1 / 2 : ℝ)) * s ^ (-ε)) := by
    rw [hJ]
    exact scale_J ht hts hl2 hL hCs hC8 (by positivity) hcS.le hε1 hεp hεm
  have hLe : L * s ^ (-ε) ≤ cL * s ^ (-(ε / 2)) := by
    calc L * s ^ (-ε) ≤ cL * s ^ (ε / 2) * s ^ (-ε) :=
          mul_le_mul_of_nonneg_right hLs (by positivity)
      _ = cL * s ^ (-(ε / 2)) := by
          rw [mul_assoc, ← Real.rpow_add hs0]; congr 2; ring
  have htk : t ^ (-(1 / 2 : ℝ)) ≤
      Real.sqrt 2 * (s / t) ^ (1 / 2 : ℝ) * (t + s) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg ht0.le, Real.rpow_neg hts0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, Real.sqrt_div hs0.le]
    have h1 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have h2 : 0 < Real.sqrt (t + s) := Real.sqrt_pos.2 hts0
    have h3 : Real.sqrt (t + s) ≤ Real.sqrt 2 * Real.sqrt s := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h1' := h1.ne'
    have h2' := h2.ne'
    calc (Real.sqrt t)⁻¹ = Real.sqrt (t + s) / (Real.sqrt t * Real.sqrt (t + s)) := by
          field_simp
      _ ≤ Real.sqrt 2 * Real.sqrt s / (Real.sqrt t * Real.sqrt (t + s)) := by gcongr
      _ = _ := by field_simp
  have hq' : (t + s) ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) =
      (t + s) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) := by
    rw [← Real.rpow_add hts0]; congr 1; ring
  have hB0 : 0 ≤ cS * (cS * (C8 + Gq * Nc * C₀ ^ p / l2) + |Nc * C15 * C₀ ^ m|) := by
    positivity
  rw [hD]
  set F := cA * (4 * Real.pi / α) ^ ((d : ℝ) / 2) * ((t + s) ^ (-(d : ℝ) / 2) * E) with hF
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  calc _ = Kθ * (t ^ ((d : ℝ) / 2) * s ^ ((d : ℝ) / 2)) * F := by rw [hF]; ring
    _ ≤ cS * (cS * (C8 + Gq * Nc * C₀ ^ p / l2) + |Nc * C15 * C₀ ^ m|) * Cs *
          (L * t ^ (-(1 / 2 : ℝ)) * s ^ (-ε)) * F := mul_le_mul_of_nonneg_right hJle hF0
    _ = cS * (cS * (C8 + Gq * Nc * C₀ ^ p / l2) + |Nc * C15 * C₀ ^ m|) * Cs *
          ((L * s ^ (-ε)) * t ^ (-(1 / 2 : ℝ))) * F := by ring
    _ ≤ cS * (cS * (C8 + Gq * Nc * C₀ ^ p / l2) + |Nc * C15 * C₀ ^ m|) * Cs *
          ((cL * s ^ (-(ε / 2))) *
            (Real.sqrt 2 * (s / t) ^ (1 / 2 : ℝ) * (t + s) ^ (-(1 / 2 : ℝ)))) * F := by
        apply mul_le_mul_of_nonneg_right _ hF0
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hLe htk (by positivity) (by positivity)
    _ = _ := by rw [hF, ← hq']; ring

/-- The constant of Lemma A.4 (`osBound_integral`, `osBound_integral_of_lt_one`). -/
theorem cA_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < (if σ < 1 then (1 + (1 - σ) / (σ * Real.log 2)) ^ σ⁻¹ else 1) := by
  split_ifs with h
  · apply Real.rpow_pos_of_pos
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ (1 - σ) / (σ * Real.log 2) := div_nonneg (by linarith) (by positivity)
    linarith
  · norm_num

/-- **The application of Lemma A.4** in the proof, for abstract random fields: if, almost surely,
`F(z) ⩽ c₁(z)U(z) + c₂(z)Y₊(z)^p + c₃(z)W(z)Y₊(z)^m` for every `z`, with `U(z) ⩽ O_σ(θ₁(z))`,
`W(z) ⩽ O_{σ'}(θ₁₅(z))`, `Y(z) ⩽ O_τ(C₀)` and the summed scale `K g(z)` (`osBound_three`), then
`∫ F ⩽ O_σ(c_A K ∫ g)`. -/
theorem core_A4 {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure E} [SFinite μ]
    {F U W Yv : E → Ω → ℝ} {θ1 θ15 c1 c2 c3 g : E → ℝ} {σ σ' τ p m C₀ K : ℝ}
    (hU : ∀ z, AEOsBound P (U z) σ (θ1 z)) (hW : ∀ z, AEOsBound P (W z) σ' (θ15 z))
    (hY : ∀ z, OsBound P (Yv z) τ C₀)
    (hUm : Measurable (fun w : Ω × E => U w.2 w.1)) (hWm : Measurable (fun w : Ω × E => W w.2 w.1))
    (hYm : Measurable (fun w : Ω × E => Yv w.2 w.1))
    (hU0 : ∀ z ω, 0 ≤ U z ω) (hW0 : ∀ z ω, 0 ≤ W z ω)
    (hc1m : Measurable c1) (hc2m : Measurable c2) (hc3m : Measurable c3)
    (hc1 : ∀ z, 0 < c1 z) (hc2 : ∀ z, 0 < c2 z) (hc3 : ∀ z, 0 < c3 z)
    (hp : 0 < p) (hm : 0 < m) (hpσ : τ / p = σ) (hmσ : σ' * (τ / m) / (σ' + τ / m) = σ)
    (hθ : ∀ z, 2 * 2 ^ σ⁻¹ * (2 * 2 ^ σ⁻¹ * (c1 z * θ1 z + c2 z * C₀ ^ p) +
      c3 z * (θ15 z * C₀ ^ m)) = K * g z)
    (hK : 0 < K) (hgm : Measurable g) (hgi : Integrable g μ) (hgpos : 0 < ∫ z, g z ∂μ)
    (hFm : AEMeasurable (fun ω => ∫ z, F z ω ∂μ) P) (hF0 : ∀ z ω, 0 ≤ F z ω)
    (hpt : ∀ᵐ ω ∂P, ∀ z, F z ω ≤ c1 z * U z ω + c2 z * max (Yv z ω) 0 ^ p +
      c3 z * (W z ω * max (Yv z ω) 0 ^ m)) :
    AEOsBound P (fun ω => ∫ z, F z ω ∂μ) σ
      ((if σ < 1 then (1 + (1 - σ) / (σ * Real.log 2)) ^ σ⁻¹ else 1) * (K * ∫ z, g z ∂μ)) := by
  have hUm' : Measurable (fun w : E × Ω => U w.1 w.2) := hUm.comp measurable_swap
  have hWm' : Measurable (fun w : E × Ω => W w.1 w.2) := hWm.comp measurable_swap
  have hYm' : Measurable (fun w : E × Ω => Yv w.1 w.2) := hYm.comp measurable_swap
  set X : E → Ω → ℝ := fun z ω => c1 z * U z ω + c2 z * max (Yv z ω) 0 ^ p +
    c3 z * (W z ω * max (Yv z ω) 0 ^ m) with hX
  have hXm : Measurable (Function.uncurry X) :=
    (((hc1m.comp measurable_fst).mul hUm').add
      ((hc2m.comp measurable_fst).mul ((hYm'.max measurable_const).pow_const p))).add
      ((hc3m.comp measurable_fst).mul (hWm'.mul ((hYm'.max measurable_const).pow_const m)))
  have hsec : ∀ {f : E × Ω → ℝ}, Measurable f → ∀ z, Measurable (fun ω => f (z, ω)) :=
    fun hf z => hf.comp (measurable_const.prodMk measurable_id)
  have hX0 : ∀ z ω, 0 ≤ X z ω := fun z ω => by
    have := hc1 z; have := hc2 z; have := hc3 z; have := hU0 z ω; have := hW0 z ω
    simp only [hX]
    positivity
  have hXz : ∀ z, OsBound P (X z) σ (K * g z) := fun z => by
    have h := osBound_three (hU z) (hW z) (hsec hWm' z) (hW0 z) (hY z) hp hm hpσ hmσ (hc1 z)
      (hc2 z) (hc3 z) (hsec hXm z)
    rw [hθ z] at h
    exact h
  have hθm : Measurable (fun z => K * g z) := hgm.const_mul K
  have hθi : Integrable (fun z => K * g z) μ := hgi.const_mul K
  have hθint : ∫ z, K * g z ∂μ = K * ∫ z, g z ∂μ := integral_const_mul _ _
  have hθpos : 0 < ∫ z, K * g z ∂μ := by rw [hθint]; exact mul_pos hK hgpos
  have hA4 : (∀ᵐ ω ∂P, Integrable (fun z => X z ω) μ) ∧
      OsBound P (fun ω => ∫ z, X z ω ∂μ) σ
        ((if σ < 1 then (1 + (1 - σ) / (σ * Real.log 2)) ^ σ⁻¹ else 1) * ∫ z, K * g z ∂μ) := by
    split_ifs with h
    · exact osBound_integral_of_lt_one h hXm hX0 hθm hθi hθpos hXz
    · rw [one_mul]; exact osBound_integral (not_lt.1 h) hXm hX0 hθm hθi hθpos hXz
  rw [hθint] at hA4
  refine (hA4.2.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)).of_le_ae hFm ?_
  filter_upwards [hA4.1, hpt] with ω hXi hω
  exact integral_mono_of_nonneg (Eventually.of_forall fun z => hF0 z ω) hXi
    (Eventually.of_forall fun z => hω z)

end Lemma918

open Lemma917 Lemma918 Theorem912

/-- **Lemma 9.18** (AKM.txt 23508-23632): printed step proved; hypotheses: (8.76) of Theorem 8.20
for the data of Section 9.2 (`greenScale_8_76`, derived from Theorem 8.20 by `greenScale_8_76_of`;
Theorem 8.20 proved, `theorem_8_20`), Lemma 9.15, (9.70) (open), Proposition E.1 and the
uniqueness of the parabolic Green function (proved). -/
theorem lemma_9_18_of (h876 : greenScale_8_76) (h915 : lemma_9_15_statement)
    (h970 : estimate_9_70_statement)
    (hE1 : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ)
    (huniq : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → parabolicGreenFunction_unique_statement d Λ) :
    lemma_9_18_statement := by
  intro d hd Λ hΛ σ hσ
  obtain ⟨δ₀, hδ₀, h876'⟩ := h876 d hd Λ hΛ
  have hσ0 : 0 < σ := hσ.1
  have hσ2 : σ < 2 := hσ.2
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- `τ := d(2 + σ)/4 < d` (AKM.txt 23522)
  set τ : ℝ := (d : ℝ) * (2 + σ) / 4 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτd : τ < d := by
    rw [hτ]; nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 - σ) (by linarith : (0 : ℝ) < d)]
  obtain ⟨C₀, hC₀, C8, hC8, h876''⟩ := h876' τ ⟨hτ0, hτd⟩
  set p : ℝ := τ / σ with hp
  set m : ℝ := τ * (2 - σ) / (σ * (σ + 2)) with hm
  have hp0 : 0 < p := by positivity
  have hm0 : 0 < m := by rw [hm]; exact div_pos (mul_pos hτ0 (by linarith)) (by positivity)
  have hτne : τ ≠ 0 := hτ0.ne'
  have hσne : σ ≠ 0 := hσ0.ne'
  have hσ2ne : σ + 2 ≠ 0 := by linarith
  have hpσ : τ / p = σ := by rw [hp]; field_simp
  have hmσ : (σ + 2) / 2 * (τ / m) / ((σ + 2) / 2 + τ / m) = σ := by
    have h2σ : (2 - σ) ≠ 0 := by linarith
    have e : τ / m = σ * (σ + 2) / (2 - σ) := by
      rw [hm]
      field_simp
    have hpos : 0 < (σ + 2) / 2 + τ / m := by positivity
    rw [div_eq_iff hpos.ne', e]
    field_simp
    ring
  set ε₁ : ℝ := δ₀ * ((d : ℝ) - τ) with hε₁
  have hexp : -δ₀ * ((d : ℝ) - τ) = -ε₁ := by rw [hε₁]; ring
  set ε : ℝ := min ε₁ (min ((2 - σ) / (4 * σ)) (m / 2)) with hε
  have hε0 : 0 < ε := lt_min (mul_pos hδ₀ (by linarith))
    (lt_min (div_pos (by linarith) (by positivity)) (by positivity))
  have hεε₁ : ε ≤ ε₁ := min_le_left _ _
  have hεm : ε ≤ m / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hεp : 1 / 2 + ε ≤ p / 2 := by
    have h1 : ε ≤ (2 - σ) / (4 * σ) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : p / 2 - (1 / 2 + (2 - σ) / (4 * σ)) = ((d : ℝ) - 2) * (2 + σ) / (8 * σ) := by
      rw [hp, hτ]
      field_simp
      ring
    have h3 : 0 ≤ ((d : ℝ) - 2) * (2 + σ) / (8 * σ) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  refine ⟨ε / 2, half_pos hε0, ?_⟩
  intro α hα
  have hα0 : 0 < α := hα.1
  obtain ⟨C15, h915'⟩ := h915 d hd Λ hΛ ((σ + 2) / 2) ⟨by positivity, by linarith⟩ α hα
  obtain ⟨C70, h970'⟩ := h970 d hd Λ hΛ α hα
  obtain ⟨CE, hCE⟩ := hE1 d hd Λ hΛ
  set Nc : ℝ := |CE α| + |(1 : ℝ)| + 1 with hNcd
  set Gq : ℝ := |CE α| + |C70| + 1 with hGqd
  set cA : ℝ := if σ < 1 then (1 + (1 - σ) / (σ * Real.log 2)) ^ σ⁻¹ else 1 with hcAdef
  set l2 : ℝ := Real.log 2 ^ (1 / 2 : ℝ) with hl2d
  set cL : ℝ := max 1 ((2 ^ ε / ε) ^ (1 / 2 : ℝ)) with hcLd
  refine ⟨cA * (4 * Real.pi / α) ^ ((d : ℝ) / 2) *
      (2 * 2 ^ σ⁻¹ * (2 * 2 ^ σ⁻¹ * (C8 α + Gq * Nc * C₀ ^ p / l2) + |Nc * C15 * C₀ ^ m|)) *
      cL * Real.sqrt 2, ?_⟩
  intro P G DxG DyG φ hdata hφ hcont Cs T hCs hT hS x y t ht s hs
  have : IsProbabilityMeasure P := hdata.law.1
  obtain ⟨Y, hYm, -, hYos, hY876⟩ := h876'' P G DxG DyG hdata
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨hsymm, hAb⟩ := homogenizedMatrix_symmetric_elliptic hΛ hdata.law
  have ht1 : 1 ≤ t := ht.1.le
  have ht0 : 0 < t := by linarith [ht.1]
  have hs0 : 0 < s := by linarith
  have hNc0 : 0 < Nc := by rw [hNcd]; positivity
  have hGq0 : 0 < Gq := by rw [hGqd]; positivity
  have hcL0 : 0 < cL := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hl20 : 0 < l2 := log_two_rpow_pos
  have hl2L : l2 ≤ dimLog d (1 + t) := log_two_rpow_le_dimLog ht1
  have hLs : dimLog d (1 + t) ≤ cL * s ^ (ε / 2) := dimLog_le_rpow hε0 ht1 hs
  -- the Nash–Aronson estimate (E.7) for `G a`, by uniqueness
  have hG : ∀ a, ∀ r : ℝ, 0 < r → ∀ u v : Vec d,
      |G a r u v| ≤
        CE α * (r ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (u - v) / (4 * r))) := by
    intro a r hr u v
    obtain ⟨Pa, DxPa, DyPa, hPa, ⟨_, _, hb⟩, _⟩ := hCE a
    rw [huniq d hd Λ hΛ a (G a) Pa (DxG a) (DyG a) DxPa DyPa (hdata.family.green a) hPa r hr u v,
      ← mul_assoc]
    exact (hb α hα r hr u v).1
  -- (9.70) for `Q`
  have hQ : ∀ a, ∀ r : ℝ, 0 < r → ∀ u v : Vec d,
      |firstMomentHeatKernel (homogenizedMatrix P) (G a) r u v| ≤
        C70 * (r ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (u - v) / (4 * r))) := by
    intro a r hr u v
    rw [← mul_assoc]
    refine le_trans (le_add_of_nonneg_left ?_) (h970' P G DxG DyG hdata a r hr u v)
    exact add_nonneg (add_nonneg (mul_nonneg hr.le (abs_nonneg _))
      (mul_nonneg hr.le (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  -- `|P(s, x, z) − P̄(s, x − z)| ⩽ N s^{−d/2} e_s(x − z)` and
  -- `|P − Q|(t, z, y) ⩽ G_q t^{−d/2} e_t(z − y)`
  have hN : ∀ a z, |G a s x z - homogenizedHeatKernel (homogenizedMatrix P) s (x - z)| ≤
      Nc * (s ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - z) / (4 * s))) := fun a z =>
    abs_sub_le_of_le (hG a s hs0 x z)
      (by rw [one_mul]; exact abs_kernel_le hsymm hAb hΛ0 hα hs0 _) (by positivity)
  have hGQ : ∀ a z, |G a t z y - firstMomentHeatKernel (homogenizedMatrix P) (G a) t z y| ≤
      Gq * (t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (z - y) / (4 * t))) := fun a z =>
    abs_sub_le_of_le (hG a t ht0 z y) (hQ a t ht0 z y) (by positivity)
  -- measurability in `(a, z)`
  obtain ⟨hGm, hQm, hKm⟩ := measurable_green_Q_K (homogenizedMatrix P)
    hdata.family.measurable_green hφ t y
  have hGsm : Measurable (fun q : CoefficientField d Λ × Vec d => G q.1 s x q.2) :=
    hdata.family.measurable_green.comp
      (measurable_fst.prodMk ((measurable_const (a := s)).prodMk
        ((measurable_const (a := x)).prodMk measurable_snd)))
  have hYm' : Measurable (fun q : CoefficientField d Λ × Vec d => Y q.2 q.1) :=
    hYm.comp measurable_swap
  have hesc : Continuous (fun z : Vec d => Real.exp (-α * euclideanSq (x - z) / (4 * s))) := by
    unfold euclideanSq dot; fun_prop
  have hetc : Continuous (fun z : Vec d => Real.exp (-α * euclideanSq (z - y) / (4 * t))) := by
    unfold euclideanSq dot; fun_prop
  -- Lemma A.4 for the three terms (9.79)-(9.81), `core_A4`
  have hgm : Measurable (fun z : Vec d => Real.exp (-α * euclideanSq (z - y) / (4 * t)) *
      Real.exp (-α * euclideanSq (x - z) / (4 * s))) := (hetc.mul hesc).measurable
  obtain ⟨hgi, hgint⟩ := gauss_prod (d := d) hα0 ht0 hs0 x y
  have hgpos : 0 < ∫ z : Vec d, Real.exp (-α * euclideanSq (z - y) / (4 * t)) *
      Real.exp (-α * euclideanSq (x - z) / (4 * s)) := by rw [hgint]; positivity
  have hcS0 : 0 < 2 * (2 : ℝ) ^ σ⁻¹ := by positivity
  have hC80 := hC8 α
  have hUm : Measurable (fun w : CoefficientField d Λ × Vec d =>
      |G w.1 t w.2 y - twoScaleFirstMoment (homogenizedMatrix P) (G w.1)
        (fun k => (φ k).potential w.1) t w.2 y|) := by fun_prop
  have hWm : Measurable (fun w : CoefficientField d Λ × Vec d =>
      |twoScaleFirstMoment (homogenizedMatrix P) (G w.1) (fun k => (φ k).potential w.1) t w.2 y -
        firstMomentHeatKernel (homogenizedMatrix P) (G w.1) t w.2 y|) := by fun_prop
  have hKpos : 0 < 2 * 2 ^ σ⁻¹ * (2 * 2 ^ σ⁻¹ * (C8 α * s ^ (-ε₁) * s ^ (-(d : ℝ) / 2) *
        (Cs * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2)) +
        Gq * Nc * t ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * s ^ (-(p / 2)) * C₀ ^ p) +
        Nc * s ^ (-(d : ℝ) / 2) * s ^ (-(m / 2)) *
          (|C15| * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * C₀ ^ m)) := by
    have := hl20.trans_le hl2L
    positivity
  have hC15 : 0 < C15 := by
    have h := (h915' P G DxG DyG φ hdata hφ hcont y y t ht1).2.2.1
    have h' : 0 < dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (y - y) / (4 * t)) := by
      have := hl20.trans_le hl2L
      positivity
    have e : C15 * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (y - y) / (4 * t)) = C15 * (dimLog d (1 + t) *
        t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Real.exp (-α * euclideanSq (y - y) / (4 * t))) := by
      ring
    rw [e] at h
    exact (pos_iff_pos_of_mul_pos h).2 h'
  have hPb : Measurable (fun w : CoefficientField d Λ × Vec d =>
      homogenizedHeatKernel (homogenizedMatrix P) s (x - w.2)) :=
    (contDiff_homogenizedHeatKernel (homogenizedMatrix P) s).continuous.measurable.comp
      (measurable_const.sub measurable_snd)
  have hint : Measurable (fun w : CoefficientField d Λ × Vec d =>
      |G w.1 t w.2 y - twoScaleFirstMoment (homogenizedMatrix P) (G w.1)
        (fun k => (φ k).potential w.1) t w.2 y| *
        |G w.1 s x w.2 - homogenizedHeatKernel (homogenizedMatrix P) s (x - w.2)|) := by
    fun_prop
  have hLm : Measurable (fun a => ∫ z, |G a t z y - twoScaleFirstMoment (homogenizedMatrix P) (G a)
        (fun k => (φ k).potential a) t z y| *
        |G a s x z - homogenizedHeatKernel (homogenizedMatrix P) s (x - z)|) :=
    (hint.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable
  -- the pointwise bound (9.79)-(9.81), almost surely
  have hpt : ∀ᵐ a ∂P, ∀ z : Vec d,
      |G a t z y - twoScaleFirstMoment (homogenizedMatrix P) (G a)
          (fun k => (φ k).potential a) t z y| *
        |G a s x z - homogenizedHeatKernel (homogenizedMatrix P) s (x - z)| ≤
      C8 α * s ^ (-ε₁) * s ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - z) / (4 * s)) *
          |G a t z y - twoScaleFirstMoment (homogenizedMatrix P) (G a)
            (fun k => (φ k).potential a) t z y| +
        Gq * Nc * t ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * s ^ (-(p / 2)) *
          Real.exp (-α * euclideanSq (z - y) / (4 * t)) *
          Real.exp (-α * euclideanSq (x - z) / (4 * s)) * max (Y z a) 0 ^ p +
        Nc * s ^ (-(d : ℝ) / 2) * s ^ (-(m / 2)) * Real.exp (-α * euclideanSq (x - z) / (4 * s)) *
          (|twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y -
            firstMomentHeatKernel (homogenizedMatrix P) (G a) t z y| * max (Y z a) 0 ^ m) := by
    filter_upwards [hY876 α hα] with a hYa
    intro z
    have hpw := pointwise_9_18
      (g := G a t z y)
      (k := twoScaleFirstMoment (homogenizedMatrix P) (G a) (fun k => (φ k).potential a) t z y)
      (q := firstMomentHeatKernel (homogenizedMatrix P) (G a) t z y)
      (h := G a s x z - homogenizedHeatKernel (homogenizedMatrix P) s (x - z))
      (W := C8 α * s ^ (-ε₁) * s ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - z) / (4 * s)))
      (N := Nc * (s ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - z) / (4 * s))))
      (B := Gq * (t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (z - y) / (4 * t))))
      (Ip := s ^ (-(p / 2)) * max (Y z a) 0 ^ p) (Im := s ^ (-(m / 2)) * max (Y z a) 0 ^ m)
      (Yz := Y z a) (s := s) (by positivity) (by positivity)
      (fun hY => by
        have h := hYa x z s hs0 ((min_le_right _ _).trans hY)
        rw [hexp] at h
        exact h)
      (hN a z) (hGQ a z)
      (fun hY => ⟨one_le_rpow_of_sqrt_lt hs0 hp0 hY, one_le_rpow_of_sqrt_lt hs0 hm0 hY⟩)
      (by positivity) (by positivity) (by positivity)
    refine hpw.trans (le_of_eq ?_)
    ring

  have hcore := core_A4 (P := P) (μ := (volume : Measure (Vec d)))
    (F := fun z a => |G a t z y - twoScaleFirstMoment (homogenizedMatrix P) (G a)
        (fun k => (φ k).potential a) t z y| *
        |G a s x z - homogenizedHeatKernel (homogenizedMatrix P) s (x - z)|)
    (U := fun z a => |G a t z y - twoScaleFirstMoment (homogenizedMatrix P) (G a)
        (fun k => (φ k).potential a) t z y|)
    (W := fun z a => |twoScaleFirstMoment (homogenizedMatrix P) (G a)
        (fun k => (φ k).potential a) t z y -
          firstMomentHeatKernel (homogenizedMatrix P) (G a) t z y|)
    (Yv := Y)
    (θ1 := fun z => Cs * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (z - y) / (4 * t)))
    (θ15 := fun z => C15 * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (z - y) / (4 * t)))
    (c1 := fun z => C8 α * s ^ (-ε₁) * s ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (x - z) / (4 * s)))
    (c2 := fun z => Gq * Nc * t ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * s ^ (-(p / 2)) *
        Real.exp (-α * euclideanSq (z - y) / (4 * t)) *
          Real.exp (-α * euclideanSq (x - z) / (4 * s)))
    (c3 := fun z => Nc * s ^ (-(d : ℝ) / 2) * s ^ (-(m / 2)) *
        Real.exp (-α * euclideanSq (x - z) / (4 * s)))
    (g := fun z => Real.exp (-α * euclideanSq (z - y) / (4 * t)) *
        Real.exp (-α * euclideanSq (x - z) / (4 * s)))
    (σ' := (σ + 2) / 2) (C₀ := C₀)
    (K := 2 * 2 ^ σ⁻¹ * (2 * 2 ^ σ⁻¹ * (C8 α * s ^ (-ε₁) * s ^ (-(d : ℝ) / 2) *
        (Cs * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2)) +
        Gq * Nc * t ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) * s ^ (-(p / 2)) * C₀ ^ p) +
        Nc * s ^ (-(d : ℝ) / 2) * s ^ (-(m / 2)) *
          (C15 * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * C₀ ^ m)))
    (fun z => hS t ht1 (ENNReal.ofReal_le_ofReal ht.2) z y)
    (fun z => h915' P G DxG DyG φ hdata hφ hcont z y t ht1) hYos hUm hWm hYm'
    (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
    (continuous_const.mul hesc).measurable ((continuous_const.mul hetc).mul hesc).measurable
    (continuous_const.mul hesc).measurable
    (fun z => by positivity) (fun z => by positivity)
    (fun z => by positivity) hp0 hm0 hpσ hmσ (fun z => by ring)
    (by rw [abs_of_pos hC15] at hKpos; exact hKpos) hgm hgi hgpos hLm.aemeasurable
    (fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) hpt
  refine hcore.mono_scale ?_
  rw [hgint]
  have h := final_scale (d := d) (C15 := C15) hα0 ht1 hs hCs hl20 hl2L hLs hcL0 (cA_pos hσ0).le
    hcS0 hC80.le hGq0 hNc0 hC₀ (Real.exp_pos (-α * euclideanSq (x - y) / (4 * (t + s)))).le
    hεε₁ hεp hεm
  simpa only [hcAdef] using h

end QSH
