import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSquareFunction
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatScaleSummation

/-!
# Section 4.6: the time integrals of the proof of Theorem 4.24, split at `ε²`

Armstrong–Kuusi–Mourrat, proof of Theorem 4.24 (AKM 11463-11600), for `p ∈ [2, ∞)` and every
real `α > 0`; abstract pieces (card A3 of the plan qa-152), stated for the time integrals
themselves, so that they need nothing from the local Remark D.6 for `p ≠ 2`.

* **The printed time integrals.** With `τ = ε²`:
  `∫_0^τ t^{a-1} dt = τ^a/a` (`integral_Ioc_zero_rpow_sub_one`), and
  `∫_τ^1 t^{a-1} (τ/t)^b dt = (τ^b - τ^a)/(a - b)` for `a ≠ b`
  (`integral_Ioc_rpow_sub_one_mul_div_rpow_eq`), so it is at most `τ^a/(b - a)` if `a < b`
  (`..._le_of_lt`), at most `τ^b/(a - b)` if `b < a` (`..._le_of_gt`), and it is
  `τ^a log(1/τ)` if `a = b` (`..._self_eq`). In (D.26), `a = α` and `b = d/2`
  (`|(f_ε ∗ Φ(t))(x)|² ≤ O_{s/2}(C (ε²/t)^{d/2})` by (4.142)); in (D.27), `a = pα/2`, `b = pd/4`.
  The three ranges `α < d/2`, `α = d/2`, `α > d/2` of the book are these three cases.
* **Lemma A.4 for the large times of (D.27)** (`exists_osBound_lintegral_weighted_rpow`): if
  `|X(x, t)| ≤ O_σ(K(t))` for every `x` and `t ∈ T`, then
  `∫ Ψ(x) ∫_T w(t) |X(x, t)|^q dt dx ≤ O_{σ/q}(C ∫ Ψ ∫_T w K^q)`, `Ψ(x) = exp(-|x|)`. With
  `w(t) = t^{pα/2-1}`, `q = p`, `K(t) = C (ε²/t)^{d/4}` this is the book's display
  `∫_{ε²}^1 t^{pα/2} ‖f_ε ∗ Φ(t)‖^p_{L^p(Ψ)} dt/t`
  `⩽ O_{s/p}(C ε^{pd/2} ∫_{ε²}^1 t^{p(α-d/2)/2-1} dt)`.
* **The small times of (D.27)** (`osBound_integral_small_times`): if
  `‖f_ε ∗ Φ(t)‖^p_{L^p(Ψ)} ≤ O_σ(B)` for every `t ∈ (0, ε²]` ((4.143), `σ = (2+δ)/p`), then
  `∫_0^{ε²} t^{pα/2-1} ‖f_ε ∗ Φ(t)‖^p_{L^p(Ψ)} dt ≤ O_σ(C B ε^{pα})` by Lemma A.4 in time.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The printed time integrals -/

/-- `∫_0^τ t^{a-1} dt = τ^a/a` for `a > 0`. -/
theorem integral_Ioc_zero_rpow_sub_one {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) :
    ∫ t in Ioc (0 : ℝ) τ, t ^ (a - 1) = τ ^ a / a := by
  rw [← intervalIntegral.integral_of_le hτ, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]

/-- `t^{a-1} (τ/t)^b = τ^b t^{a-1-b}`. -/
private theorem rpow_sub_one_mul_div_rpow {a b τ t : ℝ} (hτ : 0 < τ) (ht : 0 < t) :
    t ^ (a - 1) * (τ / t) ^ b = τ ^ b * t ^ (a - 1 - b) := by
  rw [Real.div_rpow hτ.le ht.le, Real.rpow_sub ht (a - 1)]
  field_simp

/-- **The time integral of the large scales**, `a ≠ b`:
`∫_τ^1 t^{a-1} (τ/t)^b dt = (τ^b - τ^a)/(a - b)`. -/
theorem integral_Ioc_rpow_sub_one_mul_div_rpow_eq {a b τ : ℝ} (hab : a ≠ b) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) :
    ∫ t in Ioc τ 1, t ^ (a - 1) * (τ / t) ^ b = (τ ^ b - τ ^ a) / (a - b) := by
  have he : ∫ t in Ioc τ 1, t ^ (a - 1) * (τ / t) ^ b =
      ∫ t in Ioc τ 1, τ ^ b * t ^ (a - 1 - b) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      rpow_sub_one_mul_div_rpow hτ (hτ.trans ht.1)
  have hab' : a - b ≠ 0 := sub_ne_zero.2 hab
  have hne : a - 1 - b ≠ -1 := fun h => hab' (by linarith)
  have h0 : (0 : ℝ) ∉ uIcc τ 1 := by
    rw [uIcc_of_le hτ1]
    exact fun h => absurd h.1 (not_le.mpr hτ)
  rw [he, integral_const_mul, ← intervalIntegral.integral_of_le hτ1,
    integral_rpow (Or.inr ⟨hne, h0⟩), Real.one_rpow, show a - 1 - b + 1 = a - b by ring]
  have e : τ ^ b * τ ^ (a - b) = τ ^ a := by
    rw [← Real.rpow_add hτ, add_sub_cancel]
  field_simp
  rw [mul_sub, mul_one, e]

/-- The large scales for `a < b` (in (D.26), `α < d/2`): `∫_τ^1 t^{a-1} (τ/t)^b ≤ τ^a/(b - a)`. -/
theorem integral_Ioc_rpow_sub_one_mul_div_rpow_le_of_lt {a b τ : ℝ} (hab : a < b) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) : ∫ t in Ioc τ 1, t ^ (a - 1) * (τ / t) ^ b ≤ τ ^ a / (b - a) := by
  rw [integral_Ioc_rpow_sub_one_mul_div_rpow_eq hab.ne hτ hτ1,
    show (τ ^ b - τ ^ a) / (a - b) = (τ ^ a - τ ^ b) / (b - a) by
      rw [← neg_sub (τ ^ a), ← neg_sub b, neg_div_neg_eq]]
  gcongr
  linarith [Real.rpow_pos_of_pos hτ b]

/-- The large scales for `b < a` (in (D.26), `α > d/2`): `∫_τ^1 t^{a-1} (τ/t)^b ≤ τ^b/(a - b)`. -/
theorem integral_Ioc_rpow_sub_one_mul_div_rpow_le_of_gt {a b τ : ℝ} (hab : b < a) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) : ∫ t in Ioc τ 1, t ^ (a - 1) * (τ / t) ^ b ≤ τ ^ b / (a - b) := by
  rw [integral_Ioc_rpow_sub_one_mul_div_rpow_eq hab.ne' hτ hτ1]
  gcongr
  linarith [Real.rpow_pos_of_pos hτ a]

/-- The large scales at the critical exponent (in (D.26), `α = d/2`):
`∫_τ^1 t^{a-1} (τ/t)^a dt = τ^a log(1/τ)`. -/
theorem integral_Ioc_rpow_sub_one_mul_div_rpow_self_eq (a : ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) : ∫ t in Ioc τ 1, t ^ (a - 1) * (τ / t) ^ a = τ ^ a * (-Real.log τ) := by
  have he : ∫ t in Ioc τ 1, t ^ (a - 1) * (τ / t) ^ a = ∫ t in Ioc τ 1, τ ^ a * (1 / t) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := hτ.trans ht.1
    rw [rpow_sub_one_mul_div_rpow hτ ht0, show a - 1 - a = -1 by ring, Real.rpow_neg_one,
      one_div]
  rw [he, integral_const_mul, ← intervalIntegral.integral_of_le hτ1,
    integral_one_div_of_pos hτ one_pos, Real.log_div one_ne_zero hτ.ne', Real.log_one, zero_sub]

/-! ## Lemma A.4 for the time integrals -/

section LemmaA4

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma A.4 for a weighted `q`-th power** (the large times of (D.27)): if
`|X(x, t)| ≤ O_σ(K(t))` for every `x` and every `t ∈ T`, and `w > 0` on `T`, then
`∫ exp(-|x|) ∫_T w(t) |X(x, t)|^q dt dx ≤ O_{σ/q}(C_{σ/q} ∫ exp(-|x|) dx ∫_T w K^q)`. -/
theorem exists_osBound_lintegral_weighted_rpow [IsProbabilityMeasure P] {T : Set ℝ}
    (hT : MeasurableSet T) (hTv : 0 < volume T) {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    {X : Ω → Vec d → ℝ → ℝ} (hXm : Measurable (fun p : Ω × (Vec d × ℝ) => X p.1 p.2.1 p.2.2))
    {w K : ℝ → ℝ} (hwm : Measurable w) (hw0 : ∀ t ∈ T, 0 < w t) (hKm : Measurable K)
    (hKi : IntegrableOn (fun t => w t * K t ^ q) T)
    (hX : ∀ x, ∀ t ∈ T, OsBound P (fun a => |X a x t|) σ (K t)) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ a, 0 ≤ Z a) ∧
      OsBound P Z (σ / q)
        (lemmaA4Const (σ / q) * expWeightMass d * ∫ t in T, w t * K t ^ q) ∧
      ∀ᵐ a ∂P, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          ∫⁻ t in T, ENNReal.ofReal (w t * |X a x t| ^ q) ≤ ENNReal.ofReal (Z a) := by
  classical
  set μ : Measure (Vec d × ℝ) := (volume : Measure (Vec d)).prod (volume.restrict T) with hμ
  set Y : Vec d × ℝ → Ω → ℝ := fun p a =>
    if p.2 ∈ T then Real.exp (-euclideanNorm p.1) * (w p.2 * |X a p.1 p.2| ^ q) else 0 with hY
  set v : ℝ → ℝ := fun t => if t ∈ T then w t * K t ^ q else 1 with hv
  set θ : Vec d × ℝ → ℝ := fun p => Real.exp (-euclideanNorm p.1) * v p.2 with hθ
  have hexpm := measurable_expWeight (d := d)
  have hYm : Measurable (Function.uncurry Y) := by
    change Measurable (fun r : (Vec d × ℝ) × Ω => if r.1.2 ∈ T then
      Real.exp (-euclideanNorm r.1.1) * (w r.1.2 * |X r.2 r.1.1 r.1.2| ^ q) else 0)
    refine Measurable.ite ((measurable_snd.comp measurable_fst) hT) ?_ measurable_const
    exact (hexpm.comp (measurable_fst.comp measurable_fst)).mul
      ((hwm.comp (measurable_snd.comp measurable_fst)).mul
        ((hXm.comp (measurable_snd.prodMk measurable_fst)).abs.pow_const q))
  have hY0 : ∀ p a, 0 ≤ Y p a := fun p a => by
    simp only [hY]
    split_ifs with h
    · exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (hw0 _ h).le (Real.rpow_nonneg (abs_nonneg _) q))
    · exact le_rfl
  have hvm : Measurable v :=
    Measurable.ite hT (hwm.mul (hKm.pow_const q)) measurable_const
  have hθm : Measurable θ := (hexpm.comp measurable_fst).mul (hvm.comp measurable_snd)
  have hvi : Integrable v (volume.restrict T) :=
    hKi.congr_fun (fun t ht => by simp only [hv, ht, ↓reduceIte]) hT
  have hθi : Integrable θ μ := integrable_expWeight.mul_prod hvi
  have hvT : ∫ t in T, v t = ∫ t in T, w t * K t ^ q :=
    setIntegral_congr_fun hT fun t ht => by simp only [hv, ht, ↓reduceIte]
  have hθint : ∫ p, θ p ∂μ = expWeightMass d * ∫ t in T, w t * K t ^ q := by
    rw [hμ, integral_prod_mul (fun x : Vec d => Real.exp (-euclideanNorm x)) v, hvT]
    rfl
  obtain ⟨x₀⟩ : Nonempty (Vec d) := ⟨0⟩
  have hpos : ∀ t ∈ T, 0 < w t * K t ^ q := fun t ht =>
    mul_pos (hw0 t ht) (Real.rpow_pos_of_pos (hX x₀ t ht).scale_pos q)
  have hIpos : 0 < ∫ t in T, w t * K t ^ q := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hKi).2 ?_
    · filter_upwards [ae_restrict_mem hT] with t ht using (hpos t ht).le
    · have hsub : T ⊆ Function.support (fun t => w t * K t ^ q) ∩ T :=
        fun t ht => ⟨(hpos t ht).ne', ht⟩
      exact hTv.trans_le (measure_mono hsub)
  have hθpos : 0 < ∫ p, θ p ∂μ := by
    rw [hθint]
    exact mul_pos expWeightMass_pos hIpos
  have hYos : ∀ p : Vec d × ℝ, OsBound P (Y p) (σ / q) (θ p) := by
    rintro ⟨x, t⟩
    by_cases ht : t ∈ T
    · have hq' := (hX x t ht).rpow (fun a => abs_nonneg _) hq
      have hc : 0 < Real.exp (-euclideanNorm x) * w t := mul_pos (Real.exp_pos _) (hw0 t ht)
      convert hq'.const_mul hc using 1
      · funext a
        simp only [hY, ht, ↓reduceIte]
        ring
      · simp only [hθ, hv, ht, ↓reduceIte]
        ring
    · have e1 : Y (x, t) = fun _ => 0 := by
        funext a
        simp only [hY, ht, ↓reduceIte]
      rw [e1]
      refine osBound_zero (div_pos hσ hq) ?_
      simp only [hθ, hv, ht, ↓reduceIte, mul_one]
      exact Real.exp_pos _
  obtain ⟨hint, hZ⟩ := osBound_integral_lemmaA4 (P := P) (μ := μ) hYm hY0 hθm hθi hθpos hYos
  refine ⟨fun a => ∫ p, Y p a ∂μ, hZ.1, fun a => integral_nonneg fun p => hY0 p a, ?_, ?_⟩
  · rw [hθint, ← mul_assoc] at hZ
    exact hZ
  · filter_upwards [hint] with a ha
    rw [ofReal_integral_eq_lintegral_ofReal ha (Eventually.of_forall fun p => hY0 p a), hμ,
      lintegral_prod (fun p => ENNReal.ofReal (Y p a))
        (hYm.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal.aemeasurable]
    refine le_of_eq (lintegral_congr fun x => ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hT fun t ht => ?_
    simp only [hY, ht, ↓reduceIte]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **The small times of (D.27)**, (4.143) and Lemma A.4 in time: if `0 ≤ Y(t) ≤ O_σ(B)` for
every `t ∈ (0, τ]` (`Y(t) = ‖f_ε ∗ Φ(t)‖^p_{L^p(Ψ)}`), then
`∫_0^τ t^{a-1} Y(t) dt ≤ O_σ(C_σ B τ^a/a)`; with `τ = ε²`, `a = pα/2` this is `O_σ(C B ε^{pα})`. -/
theorem osBound_integral_small_times [IsProbabilityMeasure P] {τ a σ B : ℝ} (hτ : 0 < τ)
    (ha : 0 < a) {Y : ℝ → Ω → ℝ} (hYm : Measurable (Function.uncurry Y))
    (hY0 : ∀ t ω, 0 ≤ Y t ω) (hY : ∀ t ∈ Ioc 0 τ, OsBound P (Y t) σ B) :
    (∀ᵐ ω ∂P, IntegrableOn (fun t => t ^ (a - 1) * Y t ω) (Ioc 0 τ)) ∧
      OsBound P (fun ω => ∫ t in Ioc 0 τ, t ^ (a - 1) * Y t ω) σ
        (lemmaA4Const σ * (B * (τ ^ a / a))) := by
  classical
  have hσ : 0 < σ := (hY τ ⟨hτ, le_rfl⟩).2.1
  have hB : 0 < B := (hY τ ⟨hτ, le_rfl⟩).scale_pos
  set S := Ioc (0 : ℝ) τ
  set X : ℝ → Ω → ℝ := fun t ω => if t ∈ S then t ^ (a - 1) * Y t ω else 0 with hXdef
  set θ : ℝ → ℝ := fun t => if t ∈ S then B * t ^ (a - 1) else B with hθdef
  have hpowm : Measurable fun t : ℝ => t ^ (a - 1) := measurable_id.pow_const _
  have hXm : Measurable (Function.uncurry X) := by
    change Measurable fun r : ℝ × Ω => if r.1 ∈ S then r.1 ^ (a - 1) * Y r.1 r.2 else 0
    exact Measurable.ite (measurable_fst measurableSet_Ioc)
      ((hpowm.comp measurable_fst).mul hYm) measurable_const
  have hX0 : ∀ t ω, 0 ≤ X t ω := fun t ω => by
    simp only [hXdef]
    split_ifs with h
    · exact mul_nonneg (Real.rpow_nonneg h.1.le _) (hY0 t ω)
    · exact le_rfl
  have hθm : Measurable θ :=
    Measurable.ite measurableSet_Ioc (measurable_const.mul hpowm) measurable_const
  have hpi : IntegrableOn (fun t : ℝ => t ^ (a - 1)) S := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := τ)
      (by linarith : -1 < a - 1)).1
    exact h
  have hθS : ∫ t in S, θ t = B * (τ ^ a / a) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => by simp only [hθdef, ht,
      ↓reduceIte] : EqOn θ (fun t => B * t ^ (a - 1)) S), integral_const_mul,
      integral_Ioc_zero_rpow_sub_one ha hτ.le]
  have hθi : Integrable θ (volume.restrict S) :=
    (show IntegrableOn (fun t => B * t ^ (a - 1)) S volume from hpi.const_mul B).congr_fun
      (fun t ht => by simp only [hθdef, ht, ↓reduceIte]) measurableSet_Ioc
  have hθpos : 0 < ∫ t, θ t ∂(volume.restrict S) := by
    rw [hθS]
    exact mul_pos hB (div_pos (Real.rpow_pos_of_pos hτ a) ha)
  have hXos : ∀ t, OsBound P (X t) σ (θ t) := by
    intro t
    by_cases ht : t ∈ S
    · have hc : 0 < t ^ (a - 1) := Real.rpow_pos_of_pos ht.1 _
      convert (hY t ht).const_mul hc using 1
      · funext ω
        simp only [hXdef, ht, ↓reduceIte]
      · simp only [hθdef, ht, ↓reduceIte]
        ring
    · have e1 : X t = fun _ => 0 := by
        funext ω
        simp only [hXdef, ht, ↓reduceIte]
      rw [e1]
      simp only [hθdef, ht, ↓reduceIte]
      exact osBound_zero hσ hB
  obtain ⟨hint, hZ⟩ :=
    osBound_integral_lemmaA4 (P := P) (μ := volume.restrict S) hXm hX0 hθm hθi hθpos hXos
  have hXS : ∀ ω, ∫ t in S, X t ω = ∫ t in S, t ^ (a - 1) * Y t ω := fun ω =>
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by simp only [hXdef, ht, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · filter_upwards [hint] with ω hω
    exact (show IntegrableOn (fun t => X t ω) S volume from hω).congr_fun
      (fun t ht => by simp only [hXdef, ht, ↓reduceIte]) measurableSet_Ioc
  · have hθS' : ∫ t, θ t ∂(volume.restrict S) = B * (τ ^ a / a) := hθS
    rw [hθS'] at hZ
    simpa only [hXS] using hZ

end LemmaA4

end QSH
