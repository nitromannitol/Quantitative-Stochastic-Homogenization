import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevTimeIntegrals
import QuantitativeStochasticHomogenization.Ch04.Sec06.MeyersGaussianInputs
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatAverageBounds

/-!
# Section 4.6: the right side of (D.27) for a random field, split at `ε²`

Armstrong–Kuusi–Mourrat, proof of Theorem 4.24, (4.125), `α ∉ ℕ` (pp. 179–180), for
`p ∈ [2, ∞)`. Abstract in the random field `f`: the inputs are
the two printed bounds on `f ∗ Φ(t)`, and the output is the right side of (D.27) (Remark D.6,
`remarkD6_D27_statement`),
`(∫_0^1 t^{pα/2} ‖f ∗ Φ(t)‖^p_{L^p(Ψ)} dt/t)^{1/p}`, `Ψ(x) = exp(-|x|)`.

* `heatSmooth_eq_heatAverage`: `Φ(t) ∗ f = A_t(f)`, the two forms of the heat smoothing used in
  (D.2x) and in (4.142)/(4.143).
* **Large times** `t ∈ (ε², 1]` (p. 180): from (4.142) in the form
  `|(f ∗ Φ(t))(x)| ≤ O_σ(K (ε²/t)^{b/2})`, Lemma A.4 over `Ψ(x) dx × t^{pα/2-1} dt`
  (`exists_osBound_lintegral_weighted_rpow`) gives
  `O_{σ/p}(C K^p ∫_{ε²}^1 t^{pα/2-1} (ε²/t)^{pb/2} dt)`.
* **Small times** `t ∈ (0, ε²]` (p. 180): from (4.143) in the form
  `‖f ∗ Φ(t)‖^p_{L^p(Ψ)} ≤ Z^p` for all `t ∈ (0, 1]`, `Z ≤ O_{σ'}(B)`, the time integral is
  `≤ Z^p (ε²)^{pα/2}/(pα/2)`, and `Z^p ≤ O_{σ'/p}(B^p)`.
* `exists_osBound_heatPowerFunction`: the two parts together, the quasi-triangle inequality at
  the exponent `min(σ, σ')/p` and the `p`-th root: the right side of (D.27) is at most `W`,
  `W ≤ O_{min(σ, σ')}(heatPowerScale)`.
* The three ranges of the time integral (p. 180): `heatPowerScale ≤ C ε^{min(α, b)}`
  for `b ≠ α` (`heatPowerScale_le_of_ne`) and `≤ C ε^α |log ε|^{1/2}` for `b = α`
  (`heatPowerScale_le_of_eq`, with the filled gap `rpow_abs_log_le_mul_sqrt`).
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The two forms of the heat smoothing: `(Φ(t) ∗ ψ)(x) = A_t(ψ)(x) = ∫ ψ(y) Φ(t)(y - x) dy`. -/
theorem heatSmooth_eq_heatAverage (t : ℝ) (ψ : Vec d → ℝ) (x : Vec d) :
    heatSmooth t ψ x = heatAverage t ψ x := by
  rw [heatSmooth_eq_integral_kernel_sub, heatAverage]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- `t^a/t · c ‖h‖ₑ^p = c · t^{a-1} |h|^p`: the integrand of (D.27) in the form of Lemma A.4. -/
private theorem ofReal_rpow_div_mul_enorm_rpow {a p t : ℝ} (hp : 0 < p) (ht : 0 < t) (c h : ℝ) :
    ENNReal.ofReal (t ^ a / t) * (ENNReal.ofReal c * ‖h‖ₑ ^ p) =
      ENNReal.ofReal c * ENNReal.ofReal (t ^ (a - 1) * |h| ^ p) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), Real.rpow_sub_one ht.ne']
  ring

/-- **Tonelli** for (D.27): the times outside, as printed, or inside, as in Lemma A.4. -/
private theorem lintegral_heatPower_swap (α : ℝ) {p : ℝ} (hp : 0 < p) {g : Vec d → ℝ}
    (hg : Measurable g) {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ioi 0) :
    ∫⁻ t in T, ENNReal.ofReal (t ^ (p * α / 2) / t) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t g x‖ₑ ^ p =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
        ∫⁻ t in T, ENNReal.ofReal (t ^ (p * α / 2 - 1) * |heatSmooth t g x| ^ p) := by
  have hHm : Measurable fun q : Vec d × ℝ => heatSmooth q.2 g q.1 :=
    (stronglyMeasurable_heatSmooth_uncurry hg).measurable
  have hm : Measurable fun q : Vec d × ℝ => ENNReal.ofReal (Real.exp (-euclideanNorm q.1)) *
      ENNReal.ofReal (q.2 ^ (p * α / 2 - 1) * |heatSmooth q.2 g q.1| ^ p) :=
    (measurable_expWeight.comp measurable_fst).ennreal_ofReal.mul
      (((measurable_snd.pow_const _).mul (hHm.abs.pow_const p)).ennreal_ofReal)
  symm
  calc _ = ∫⁻ x, ∫⁻ t in T, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
        ENNReal.ofReal (t ^ (p * α / 2 - 1) * |heatSmooth t g x| ^ p) :=
        lintegral_congr fun x => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t in T, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
        ENNReal.ofReal (t ^ (p * α / 2 - 1) * |heatSmooth t g x| ^ p) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine setLIntegral_congr_fun hT fun t ht => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [ofReal_rpow_div_mul_enorm_rpow hp (hT0 ht)]

/-- `∫_{(0, τ]} t^a/t dt = τ^a/a` for `a > 0`. -/
private theorem lintegral_Ioc_rpow_div_self_of_pos {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) :
    ∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ a / t) = ENNReal.ofReal (τ ^ a / a) := by
  have he : ∀ t ∈ Ioc (0 : ℝ) τ, t ^ a / t = t ^ (a - 1) := fun t ht =>
    (Real.rpow_sub_one ht.1.ne' a).symm
  have hr : (-1 : ℝ) < a - 1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => t ^ (a - 1)) (Ioc 0 τ) :=
    (intervalIntegral.intervalIntegrable_rpow' hr).1
  rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [he t ht],
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hτ, integral_rpow (Or.inl hr),
    show a - 1 + 1 = a by ring, Real.zero_rpow ha.ne', sub_zero]

/-- The weight of the large times is integrable on `(ε², 1]`. -/
private theorem integrableOn_heatPower_weight {a p τ K c : ℝ} (hp : 0 < p) (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ => t ^ (a - 1) * (K * (τ / t) ^ c) ^ p) (Ioc τ 1) := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ (a - 1) * (K * (τ / t) ^ c) ^ p) (Icc τ 1) :=
    (continuousOn_id.rpow_const fun t ht => Or.inl (hτ.trans_le ht.1).ne').mul
      ((continuousOn_const.mul ((continuousOn_const.div continuousOn_id fun t ht =>
        (hτ.trans_le ht.1).ne').rpow_const fun t ht =>
          Or.inl (div_pos hτ (hτ.trans_le ht.1)).ne')).rpow_const fun _ _ => Or.inr hp.le)
  exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- `∫_τ^1 t^{a-1} (K (τ/t)^{b/2})^p dt = K^p ∫_τ^1 t^{a-1} (τ/t)^{pb/2} dt`. -/
private theorem integral_heatPower_weight {a p τ K b : ℝ} (hτ : 0 < τ) (hK : 0 ≤ K) :
    ∫ t in Ioc τ 1, t ^ (a - 1) * (K * (τ / t) ^ (b / 2)) ^ p =
      K ^ p * ∫ t in Ioc τ 1, t ^ (a - 1) * (τ / t) ^ (p * b / 2) := by
  have h : EqOn (fun t : ℝ => t ^ (a - 1) * (K * (τ / t) ^ (b / 2)) ^ p)
      (fun t : ℝ => K ^ p * (t ^ (a - 1) * (τ / t) ^ (p * b / 2))) (Ioc τ 1) := fun t ht => by
    have h0 : 0 ≤ τ / t := (div_pos hτ (hτ.trans ht.1)).le
    dsimp only
    rw [Real.mul_rpow hK (Real.rpow_nonneg h0 _), ← Real.rpow_mul h0,
      show b / 2 * p = p * b / 2 by ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc h, integral_const_mul]

section Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Lemma A.4 for the large times, in the form of `exists_osBound_lintegral_weighted_rpow`. -/
private theorem exists_osBound_heatPower_large_aux [IsProbabilityMeasure P]
    {f : Ω → Vec d → ℝ} (hfm : Measurable (Function.uncurry f)) {a p τ σ K b : ℝ}
    (hp : 0 < p) (hτ : 0 < τ) (hτ1 : τ < 1) (hσ : 0 < σ)
    (hX : ∀ x : Vec d, ∀ t ∈ Ioc τ (1 : ℝ),
      OsBound P (fun ω => |heatSmooth t (f ω) x|) σ (K * (τ / t) ^ (b / 2))) :
    ∃ Z₁ : Ω → ℝ, Measurable Z₁ ∧ (∀ ω, 0 ≤ Z₁ ω) ∧
      OsBound P Z₁ (σ / p) (lemmaA4Const (σ / p) * expWeightMass d *
        ∫ t in Ioc τ 1, t ^ (a - 1) * (K * (τ / t) ^ (b / 2)) ^ p) ∧
      ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          ∫⁻ t in Ioc τ 1, ENNReal.ofReal (t ^ (a - 1) * |heatSmooth t (f ω) x| ^ p) ≤
        ENNReal.ofReal (Z₁ ω) := by
  have hTv : 0 < volume (Ioc τ (1 : ℝ)) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hXm0 := (measurable_heatSmooth_uncurry hfm).comp (measurable_fst.prodMk
    ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)) :
      Measurable fun q : Ω × (Vec d × ℝ) => (q.1, q.2.2, q.2.1))
  have hXm : Measurable fun q : Ω × (Vec d × ℝ) => heatSmooth q.2.2 (f q.1) q.2.1 := hXm0
  have hwm : Measurable fun t : ℝ => t ^ (a - 1) := measurable_id.pow_const _
  have hKm : Measurable fun t : ℝ => K * (τ / t) ^ (b / 2) :=
    measurable_const.mul ((measurable_const.div measurable_id).pow_const _)
  exact exists_osBound_lintegral_weighted_rpow (P := P)
    (X := fun ω x t => heatSmooth t (f ω) x) (w := fun t => t ^ (a - 1))
    (K := fun t => K * (τ / t) ^ (b / 2)) measurableSet_Ioc hTv hσ hp hXm hwm
    (fun t ht => Real.rpow_pos_of_pos (hτ.trans ht.1) _) hKm
    (integrableOn_heatPower_weight hp hτ) hX

/-- **The large times** (p. 180): (4.142) in the form
`|(f ∗ Φ(t))(x)| ≤ O_σ(K (ε²/t)^{b/2})` and Lemma A.4 over `Ψ(x) dx × t^{pα/2-1} dt` give
`∫_{ε²}^1 t^{pα/2} ‖f ∗ Φ(t)‖^p_{L^p(Ψ)} dt/t ≤ Z₁ ≤ O_{σ/p}(C K^p ∫_{ε²}^1 t^{pα/2-1}
(ε²/t)^{pb/2} dt)`. -/
private theorem exists_osBound_heatPower_large [IsProbabilityMeasure P] {f : Ω → Vec d → ℝ}
    (hfm : Measurable (Function.uncurry f)) (α : ℝ) {p ε σ K b : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hε1 : ε < 1) (hσ : 0 < σ)
    (hlarge : ∀ x : Vec d, ∀ t ∈ Ioc (ε ^ 2) 1,
      OsBound P (fun a => |heatAverage t (f a) x|) σ (K * (ε ^ 2 / t) ^ (b / 2))) :
    ∃ Z₁ : Ω → ℝ, Measurable Z₁ ∧ (∀ a, 0 ≤ Z₁ a) ∧
      OsBound P Z₁ (σ / p) (lemmaA4Const (σ / p) * expWeightMass d *
        (K ^ p * ∫ t in Ioc (ε ^ 2) 1, t ^ (p * α / 2 - 1) * (ε ^ 2 / t) ^ (p * b / 2))) ∧
      ∀ᵐ a ∂P, ∫⁻ t in Ioc (ε ^ 2) 1, ENNReal.ofReal (t ^ (p * α / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t (f a) x‖ₑ ^ p ≤
        ENNReal.ofReal (Z₁ a) := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 < 1 := pow_lt_one₀ hε.le hε1 two_ne_zero
  have hK : 0 < K := by
    have h2 : 0 < (ε ^ 2 / 1) ^ (b / 2) := by positivity
    exact (pos_iff_pos_of_mul_pos (hlarge 0 1 ⟨hε21, le_rfl⟩).scale_pos).2 h2
  have hX : ∀ x : Vec d, ∀ t ∈ Ioc (ε ^ 2) (1 : ℝ), OsBound P
      (fun a => |heatSmooth t (f a) x|) σ (K * (ε ^ 2 / t) ^ (b / 2)) := fun x t ht => by
    simp only [heatSmooth_eq_heatAverage]
    exact hlarge x t ht
  obtain ⟨Z₁, hZm, hZ0, hZ, hZle⟩ :=
    exists_osBound_heatPower_large_aux (a := p * α / 2) hfm hp hε2 hε21 hσ hX
  rw [integral_heatPower_weight hε2 hK.le] at hZ
  refine ⟨Z₁, hZm, hZ0, hZ, hZle.mono fun a ha => ?_⟩
  have hfa : Measurable (f a) := hfm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_heatPower_swap α hp hfa measurableSet_Ioc fun t ht => hε2.trans ht.1]
  exact ha

/-- The scale of the right side of (D.27) in `exists_osBound_heatPowerFunction`: the large
times (Lemma A.4 at `σ/p`), the small times (`(ε²)^{pα/2}/(pα/2) B^p`), both at the exponent
`min(σ, σ')/p` (`OsBound.mono_exponent`), the quasi-triangle inequality and the `p`-th root. -/
def heatPowerScale (d : ℕ) (α p σ σ' K b B ε : ℝ) : ℝ :=
  (quasiTriangleConst (min σ σ' / p) *
    ((2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (lemmaA4Const (σ / p) * expWeightMass d *
        (K ^ p * ∫ t in Ioc (ε ^ 2) 1, t ^ (p * α / 2 - 1) * (ε ^ 2 / t) ^ (p * b / 2))) +
      (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ *
        ((ε ^ 2) ^ (p * α / 2) / (p * α / 2) * B ^ p))) ^ (1 / p)

/-- **The right side of (D.27) for a random field** (proof of Theorem 4.24, `α ∉ ℕ`,
pp. 179–180). Let `f` be a jointly measurable random field and `ε ∈ (0, 1)`, with
* (large times, (4.142)) `|(f ∗ Φ(t))(x)| ≤ O_σ(K (ε²/t)^{b/2})` for every `x` and
  `t ∈ (ε², 1]`;
* (small times, (4.143)) `‖f ∗ Φ(t)‖^p_{L^p(Ψ)} ≤ Z^p` almost surely for every `t ∈ (0, 1]`,
  with `0 ≤ Z ≤ O_{σ'}(B)`.

Then `(∫_0^1 t^{pα/2} ‖f ∗ Φ(t)‖^p_{L^p(Ψ)} dt/t)^{1/p} ≤ W ≤ O_{min(σ, σ')}(heatPowerScale)`.
The time integral is split at `ε²` (p. 179); the large times by Lemma A.4
(`exists_osBound_lintegral_weighted_rpow`, p. 180), the small times pathwise from the
uniform `Z` and `∫_0^{ε²} t^{pα/2-1} dt = (ε²)^{pα/2}/(pα/2)` (p. 180). -/
theorem exists_osBound_heatPowerFunction [IsProbabilityMeasure P] {f : Ω → Vec d → ℝ}
    (hfm : Measurable (Function.uncurry f)) {α p ε σ σ' K b B : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ' : 0 < σ')
    (hlarge : ∀ x : Vec d, ∀ t ∈ Ioc (ε ^ 2) 1,
      OsBound P (fun a => |heatAverage t (f a) x|) σ (K * (ε ^ 2 / t) ^ (b / 2)))
    {Z : Ω → ℝ} (hZ : OsBound P Z σ' B) (hZ0 : ∀ a, 0 ≤ Z a)
    (hsmall : ∀ᵐ a ∂P, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|heatAverage t (f a) x| ^ p) ≤
        ENNReal.ofReal (Z a ^ p)) :
    ∃ W : Ω → ℝ, Measurable W ∧ (∀ a, 0 ≤ W a) ∧
      OsBound P W (min σ σ') (heatPowerScale d α p σ σ' K b B ε) ∧
      ∀ᵐ a ∂P, (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * α / 2) / t) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
            ‖heatSmooth t (f a) x‖ₑ ^ p) ^ (1 / p) ≤ ENNReal.ofReal (W a) := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 < 1 := pow_lt_one₀ hε.le hε1 two_ne_zero
  obtain ⟨Z₁, hZ₁m, hZ₁0, hZ₁, hZ₁le⟩ :=
    exists_osBound_heatPower_large hfm α hp hε hε1 hσ hlarge
  have ha : 0 < p * α / 2 := by positivity
  set c : ℝ := (ε ^ 2) ^ (p * α / 2) / (p * α / 2) with hc
  have hc0 : 0 < c := by positivity
  have hsp : 0 < min σ σ' / p := div_pos (lt_min hσ hσ') hp
  have h1 := hZ₁.mono_exponent hsp (div_le_div_of_nonneg_right (min_le_left _ _) hp.le)
  have h2 := ((hZ.rpow hZ0 hp).const_mul hc0).mono_exponent hsp
    (div_le_div_of_nonneg_right (min_le_right _ _) hp.le)
  have h3 := osBound_add_quasi h1 h2
  have hV0 : ∀ a, 0 ≤ Z₁ a + c * Z a ^ p := fun a =>
    add_nonneg (hZ₁0 a) (mul_nonneg hc0.le (Real.rpow_nonneg (hZ0 a) _))
  have h4 := h3.rpow hV0 (one_div_pos.2 hp)
  rw [show min σ σ' / p / (1 / p) = min σ σ' by field_simp] at h4
  refine ⟨fun a => (Z₁ a + c * Z a ^ p) ^ (1 / p),
    ((hZ₁m.add (measurable_const.mul (hZ.1.pow_const p))).pow_const _),
    fun a => Real.rpow_nonneg (hV0 a) _, h4, ?_⟩
  filter_upwards [hZ₁le, hsmall] with a ha1 ha2
  have hsm : ∫⁻ t in Ioc (0 : ℝ) (ε ^ 2), ENNReal.ofReal (t ^ (p * α / 2) / t) *
      ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t (f a) x‖ₑ ^ p ≤
      ENNReal.ofReal (c * Z a ^ p) := by
    calc _ ≤ ∫⁻ t in Ioc (0 : ℝ) (ε ^ 2), ENNReal.ofReal (t ^ (p * α / 2) / t) *
          ENNReal.ofReal (Z a ^ p) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          gcongr
          refine le_of_eq_of_le (lintegral_congr fun x => ?_) (ha2 t ht.1 (ht.2.trans hε21.le))
          rw [heatSmooth_eq_heatAverage, Real.enorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
          rfl
      _ = ENNReal.ofReal (c * Z a ^ p) := by
          rw [lintegral_mul_const _ (by fun_prop), lintegral_Ioc_rpow_div_self_of_pos ha hε2.le,
            ← ENNReal.ofReal_mul (by positivity)]
  have htot : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p * α / 2) / t) *
      ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t (f a) x‖ₑ ^ p ≤
      ENNReal.ofReal (Z₁ a + c * Z a ^ p) := by
    rw [← Ioc_union_Ioc_eq_Ioc hε2.le hε21.le,
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      ENNReal.ofReal_add (hZ₁0 a) (mul_nonneg hc0.le (Real.rpow_nonneg (hZ0 a) _)), add_comm]
    exact add_le_add ha1 hsm
  calc _ ≤ ENNReal.ofReal (Z₁ a + c * Z a ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow htot (one_div_nonneg.2 hp.le)
    _ = _ := ENNReal.ofReal_rpow_of_nonneg (hV0 a) (one_div_nonneg.2 hp.le)

end Assembly

/-! ## The three ranges of the time integral (p. 180) -/

/-- `(ε²)^{pm/2} = (ε^m)^p`. -/
private theorem sq_rpow_eq_rpow_pow {ε : ℝ} (hε : 0 < ε) (p m : ℝ) :
    (ε ^ 2) ^ (p * m / 2) = (ε ^ m) ^ p := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_mul hε.le]
  congr 1
  push_cast
  ring

/-- The constant of `heatPowerScale_le_of_ne`. -/
def heatPowerConst (d : ℕ) (α p σ σ' K b B : ℝ) : ℝ :=
  (quasiTriangleConst (min σ σ' / p) *
    ((2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (lemmaA4Const (σ / p) * expWeightMass d *
        (K ^ p / (p * |b - α| / 2))) +
      (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (B ^ p / (p * α / 2)))) ^ (1 / p)

/-- **The ranges `α < b` and `α > b`** (p. 180, `b = d/2` for (4.142)): for
`ε ∈ (0, 1)` and `b ≠ α`, `heatPowerScale ≤ C ε^{min(α, b)}`. The time integral of the large
times is `≤ (ε²)^{p min(α,b)/2}/(p|b - α|/2)` (`integral_Ioc_rpow_sub_one_mul_div_rpow_le_of_lt`,
`..._le_of_gt`), that of the small times `≤ (ε²)^{p min(α,b)/2}/(pα/2)`. -/
theorem heatPowerScale_le_of_ne {α p σ σ' K b B ε : ℝ} (hα : 0 < α) (hp : 0 < p) (hb : b ≠ α)
    (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ' : 0 < σ') (hK : 0 ≤ K) (hB : 0 ≤ B) :
    heatPowerScale d α p σ σ' K b B ε ≤ heatPowerConst d α p σ σ' K b B * ε ^ min α b := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have hsp : 0 < min σ σ' / p := div_pos (lt_min hσ hσ') hp
  have hq := two_le_quasiTriangleConst hsp
  have hL := one_le_lemmaA4Const (div_pos hσ hp)
  have hM := expWeightMass_pos (d := d)
  have hκ : 0 ≤ (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ :=
    Real.rpow_nonneg (by linarith [Real.add_one_le_exp 1]) _
  have hKp : 0 ≤ K ^ p := Real.rpow_nonneg hK _
  have hBp : 0 ≤ B ^ p := Real.rpow_nonneg hB _
  have ha : 0 < p * α / 2 := by positivity
  have hab : 0 < p * |b - α| / 2 := by
    have := abs_pos.mpr (sub_ne_zero.mpr hb)
    positivity
  set m := min α b with hm
  set E := (ε ^ m) ^ p with hE
  have hE0 : 0 ≤ E := by positivity
  have hpow : ∀ y, p * m / 2 ≤ y → (ε ^ 2) ^ y ≤ E := fun y hy => by
    rw [hE, ← sq_rpow_eq_rpow_pow hε]
    exact Real.rpow_le_rpow_of_exponent_ge hε2 hε21 hy
  have hI : ∫ t in Ioc (ε ^ 2) 1, t ^ (p * α / 2 - 1) * (ε ^ 2 / t) ^ (p * b / 2) ≤
      E / (p * |b - α| / 2) := by
    rcases lt_or_gt_of_ne hb with h | h
    · have h' : p * b / 2 < p * α / 2 := by nlinarith
      refine (integral_Ioc_rpow_sub_one_mul_div_rpow_le_of_gt h' hε2 hε21).trans ?_
      rw [abs_of_neg (by linarith), show p * α / 2 - p * b / 2 = p * -(b - α) / 2 by ring]
      exact div_le_div_of_nonneg_right (hpow _ (by rw [hm, min_eq_right h.le]))
        (by nlinarith)
    · have h' : p * α / 2 < p * b / 2 := by nlinarith
      refine (integral_Ioc_rpow_sub_one_mul_div_rpow_le_of_lt h' hε2 hε21).trans ?_
      rw [abs_of_pos (by linarith), show p * b / 2 - p * α / 2 = p * (b - α) / 2 by ring]
      exact div_le_div_of_nonneg_right (hpow _ (by rw [hm, min_eq_left h.le]))
        (by nlinarith)
  have hc : (ε ^ 2) ^ (p * α / 2) / (p * α / 2) ≤ E / (p * α / 2) := by
    gcongr
    exact hpow _ (by have := min_le_left α b; nlinarith)
  have hJ0 : 0 ≤ ∫ t in Ioc (ε ^ 2) 1, t ^ (p * α / 2 - 1) * (ε ^ 2 / t) ^ (p * b / 2) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg
      (Real.rpow_nonneg (hε2.trans ht.1).le _)
      (Real.rpow_nonneg (div_pos hε2 (hε2.trans ht.1)).le _)
  have hc0 : 0 ≤ (ε ^ 2) ^ (p * α / 2) / (p * α / 2) := by positivity
  unfold heatPowerScale heatPowerConst
  set J := ∫ t in Ioc (ε ^ 2) 1, t ^ (p * α / 2 - 1) * (ε ^ 2 / t) ^ (p * b / 2) with hJ
  set c := (ε ^ 2) ^ (p * α / 2) / (p * α / 2) with hcdef
  set X := quasiTriangleConst (min σ σ' / p) *
      ((2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (lemmaA4Const (σ / p) * expWeightMass d *
          (K ^ p / (p * |b - α| / 2))) +
        (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (B ^ p / (p * α / 2))) with hX
  have hX0 : 0 ≤ X := by positivity
  have hR : X ^ (1 / p) * ε ^ m = (X * E) ^ (1 / p) := by
    rw [Real.mul_rpow hX0 hE0, hE, ← Real.rpow_mul (Real.rpow_nonneg hε.le _),
      mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [hR]
  refine Real.rpow_le_rpow (by positivity) ?_ (one_div_nonneg.2 hp.le)
  calc _ ≤ quasiTriangleConst (min σ σ' / p) *
        ((2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (lemmaA4Const (σ / p) *
            expWeightMass d * (K ^ p * (E / (p * |b - α| / 2)))) +
          (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (E / (p * α / 2) * B ^ p)) := by
        gcongr
    _ = _ := by rw [hX]; ring

/-- **Filled gap**: on the (D.27) path the `p`-th
root gives `|log ε|^{1/p}`, and `|log ε|^{1/p} ⩽ (log 2)^{1/p−1/2}|log ε|^{1/2}` for `ε < ½`,
`p ⩾ 2`, which gives the printed `|log ε|^{1/2}` (p. 180). -/
theorem rpow_abs_log_le_mul_sqrt {ε p : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hp : 2 ≤ p) :
    |Real.log ε| ^ (1 / p) ≤ Real.log 2 ^ (1 / p - 1 / 2) * |Real.log ε| ^ (1 / 2 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : Real.log 2 ≤ |Real.log ε| := by
    have h := Real.log_nonpos (by positivity : (0 : ℝ) ≤ 2 * ε) (by linarith)
    rw [Real.log_mul two_ne_zero hε.ne'] at h
    rw [abs_of_neg (Real.log_neg hε (by linarith))]
    linarith
  have hL0 : 0 < |Real.log ε| := hl2.trans_le hL
  have he : 1 / p - 1 / 2 ≤ 0 := by
    have : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hp
    linarith
  calc |Real.log ε| ^ (1 / p)
      = |Real.log ε| ^ (1 / p - 1 / 2) * |Real.log ε| ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hL0, sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hl2 hL he)
        (Real.rpow_nonneg hL0.le _)

/-- The constant of `heatPowerScale_le_of_eq`. -/
def heatPowerLogConst (d : ℕ) (α p σ σ' K B : ℝ) : ℝ :=
  (quasiTriangleConst (min σ σ' / p) *
    ((2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (lemmaA4Const (σ / p) * expWeightMass d *
        (K ^ p * 2)) +
      (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (B ^ p / (p * α / 2 * Real.log 2)))) ^ (1 / p) *
    Real.log 2 ^ (1 / p - 1 / 2)

/-- **The critical range `b = α`** (p. 180, `α = d/2`): for `ε ∈ (0, ½]` and `p ≥ 2`,
`heatPowerScale ≤ C ε^α |log ε|^{1/2}`. The time integral of the large times is
`(ε²)^{pα/2} log(1/ε²) = 2 ε^{pα} |log ε|` (`integral_Ioc_rpow_sub_one_mul_div_rpow_self_eq`);
the `p`-th root gives `|log ε|^{1/p}`, and `rpow_abs_log_le_mul_sqrt` the printed
`|log ε|^{1/2}`. -/
theorem heatPowerScale_le_of_eq {α p σ σ' K B ε : ℝ} (hα : 0 < α) (hp : 2 ≤ p) (hε : 0 < ε)
    (hε12 : ε ≤ 1 / 2) (hσ : 0 < σ) (hσ' : 0 < σ') (hK : 0 ≤ K) (hB : 0 ≤ B) :
    heatPowerScale d α p σ σ' K α B ε ≤
      heatPowerLogConst d α p σ σ' K B * ε ^ α * |Real.log ε| ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have hsp : 0 < min σ σ' / p := div_pos (lt_min hσ hσ') hp0
  have hq := two_le_quasiTriangleConst hsp
  have hL := one_le_lemmaA4Const (div_pos hσ hp0)
  have hM := expWeightMass_pos (d := d)
  have hκ : 0 ≤ (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ :=
    Real.rpow_nonneg (by linarith [Real.add_one_le_exp 1]) _
  have hKp : 0 ≤ K ^ p := Real.rpow_nonneg hK _
  have hBp : 0 ≤ B ^ p := Real.rpow_nonneg hB _
  have ha : 0 < p * α / 2 := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log ε < 0 := Real.log_neg hε (by linarith)
  have hLg : Real.log 2 ≤ |Real.log ε| := by
    have h := Real.log_nonpos (by positivity : (0 : ℝ) ≤ 2 * ε) (by linarith)
    rw [Real.log_mul two_ne_zero hε.ne'] at h
    rw [abs_of_neg hlog]
    linarith
  have hLg0 : 0 < |Real.log ε| := hl2.trans_le hLg
  set E := (ε ^ α) ^ p with hE
  have hE0 : 0 ≤ E := by positivity
  have hEq : (ε ^ 2) ^ (p * α / 2) = E := by rw [hE, sq_rpow_eq_rpow_pow hε]
  have hI : ∫ t in Ioc (ε ^ 2) 1, t ^ (p * α / 2 - 1) * (ε ^ 2 / t) ^ (p * α / 2) =
      E * (2 * |Real.log ε|) := by
    rw [integral_Ioc_rpow_sub_one_mul_div_rpow_self_eq _ hε2 hε21, hEq, Real.log_pow,
      abs_of_neg hlog]
    push_cast
    ring
  have hc : E / (p * α / 2) ≤ E * |Real.log ε| / (p * α / 2 * Real.log 2) := by
    rw [div_le_div_iff₀ ha (by positivity)]
    have := mul_le_mul_of_nonneg_left hLg (mul_nonneg hE0 ha.le)
    nlinarith
  unfold heatPowerScale heatPowerLogConst
  rw [hI, hEq]
  set X := quasiTriangleConst (min σ σ' / p) *
      ((2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (lemmaA4Const (σ / p) * expWeightMass d *
          (K ^ p * 2)) +
        (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (B ^ p / (p * α / 2 * Real.log 2))) with hX
  have hX0 : 0 ≤ X := by positivity
  have hp1 : 0 ≤ 1 / p := one_div_nonneg.2 hp0.le
  have hin : quasiTriangleConst (min σ σ' / p) *
      ((2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (lemmaA4Const (σ / p) * expWeightMass d *
          (K ^ p * (E * (2 * |Real.log ε|)))) +
        (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (E / (p * α / 2) * B ^ p)) ≤
      X * (E * |Real.log ε|) := by
    calc _ ≤ quasiTriangleConst (min σ σ' / p) *
          ((2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (lemmaA4Const (σ / p) *
              expWeightMass d * (K ^ p * (E * (2 * |Real.log ε|)))) +
            (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ *
              (E * |Real.log ε| / (p * α / 2 * Real.log 2) * B ^ p)) := by
          gcongr
      _ = _ := by rw [hX]; ring
  have hlog12 := rpow_abs_log_le_mul_sqrt hε hε12 hp
  calc _ ≤ (X * (E * |Real.log ε|)) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) hin hp1
    _ = X ^ (1 / p) * ε ^ α * |Real.log ε| ^ (1 / p) := by
        rw [Real.mul_rpow hX0 (mul_nonneg hE0 hLg0.le), Real.mul_rpow hE0 hLg0.le, hE,
          ← Real.rpow_mul (Real.rpow_nonneg hε.le _), mul_one_div_cancel hp0.ne',
          Real.rpow_one, mul_assoc]
    _ ≤ X ^ (1 / p) * ε ^ α * (Real.log 2 ^ (1 / p - 1 / 2) * |Real.log ε| ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog12 (by positivity)
    _ = _ := by ring

end QSH
