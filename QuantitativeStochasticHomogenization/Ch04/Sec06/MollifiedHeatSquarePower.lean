import QuantitativeStochasticHomogenization.Ch04.Sec06.MollifiedHeatPower
import QuantitativeStochasticHomogenization.Ch04.Sec06.MollifiedHeatSquarePowerA4

/-!
# Section 4.6: the right side of (D.26) for a random field, split at `ε²`

AKM, proof of Theorem 4.24, (4.125), `α = m ∈ ℕ`, `p ≥ 2` (pp. 178–179).
Abstract in `f`: the right side of (D.26) (`remarkD6_D26_statement`)
`(∫ Ψ (∫_0^1 t^m/t |f ∗ Φ(t)|² dt)^{p/2})^{1/p}` is split at `ε²` by
`(A + B)^{p/2} ≤ 2^{p/2-1}(A^{p/2} + B^{p/2})`; large times by (4.142) and `exists_osBound_heatSquarePower`, small times by
Jensen in `t` and (4.143). The three ranges give `C ε^{min(m, b)}` for `b ≠ m` and
`C ε^m |log ε|^{1/2}` for `b = m`.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The weight `Ψ(x) = exp(-|x|)` of (D.26), in `ℝ≥0∞`. -/
local notation "Ψₑ " x:max => ENNReal.ofReal (Real.exp (-euclideanNorm x))

/-- The integrand of (D.26) in the form of Lemma A.4 (`exists_osBound_heatSquarePower`). -/
private theorem ofReal_pow_div_mul_enorm_sq {m : ℕ} {t : ℝ} (ht : 0 < t) (h : ℝ) :
    ENNReal.ofReal (t ^ m / t) * ‖h‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (t ^ m / t * |h| ^ (2 : ℝ)) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) two_pos.le,
    ← ENNReal.ofReal_mul (by positivity)]

/-- `∫_{(0, τ]} t^m/t dt = τ^m/m` for `m ≥ 1`. -/
private theorem lintegral_Ioc_pow_div_self {m : ℕ} (hm : 1 ≤ m) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ m / t) = ENNReal.ofReal (τ ^ m / m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have he : ∀ t ∈ Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ (k + 1) / t) = ENNReal.ofReal (t ^ k) :=
    fun t ht => by rw [pow_succ, mul_div_cancel_right₀ _ ht.1.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioc he,
    ← ofReal_integral_eq_lintegral_ofReal (continuous_pow k).integrableOn_Ioc
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => pow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hτ, integral_pow]
  push_cast
  simp

/-- **Jensen** (Hölder against `1`): `(∫ F dν)^q ≤ ν(univ)^{q-1} ∫ F^q dν` for `q ≥ 1`. -/
private theorem lintegral_rpow_le_measure_mul {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {F : α → ℝ≥0∞} (hF : AEMeasurable F ν) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ a, F a ∂ν) ^ q ≤ ν univ ^ (q - 1) * ∫⁻ a, F a ^ q ∂ν := by
  rcases hq.eq_or_lt with rfl | hq
  · simp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.conjExponent hq) hF
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
  calc (∫⁻ a, F a ∂ν) ^ q
      ≤ ((∫⁻ a, F a ^ q ∂ν) ^ (1 / q) * ν univ ^ (1 / q.conjExponent)) ^ q :=
        ENNReal.rpow_le_rpow h hq0.le
    _ = _ := by
        have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 hq.ne'
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one, mul_comm, Real.conjExponent]
        congr 2
        field_simp

/-- Jensen for `t^m/t dt` on `(0, τ]`, of mass `τ^m/m`. -/
private theorem rpow_lintegral_pow_div_le {m : ℕ} (hm : 1 ≤ m) {p τ : ℝ} (hp : 2 ≤ p)
    (hτ : 0 ≤ τ) {h : ℝ → ℝ} (hh : Measurable h) :
    (∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ m / t) * ‖h t‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
      ENNReal.ofReal (τ ^ m / m) ^ (p / 2 - 1) *
        ∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ m / t) * ENNReal.ofReal (|h t| ^ p) := by
  have hwm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ m / t) :=
    ((measurable_id.pow_const m).div measurable_id).ennreal_ofReal
  have hF : Measurable fun t => ‖h t‖ₑ ^ (2 : ℝ) := hh.enorm.pow_const _
  set ν := (volume.restrict (Ioc (0 : ℝ) τ)).withDensity fun t => ENNReal.ofReal (t ^ m / t) with hν
  have hM : ν univ = ENNReal.ofReal (τ ^ m / m) := by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_Ioc_pow_div_self hm hτ
  have hJ := lintegral_rpow_le_measure_mul ν hF.aemeasurable (q := p / 2) (by linarith)
  rw [hM, hν, lintegral_withDensity_eq_lintegral_mul _ hwm hF,
    lintegral_withDensity_eq_lintegral_mul _ hwm (hF.pow_const _)] at hJ
  refine hJ.trans_eq ?_
  congr 1
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring, Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)]

/-- Tonelli: `∫ Ψ(x) ∫_S w(t) G(t, x) dt dx = ∫_S w(t) ∫ Ψ(x) G(t, x) dx dt`. -/
private theorem lintegral_weight_swap {S : Set ℝ} {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {G : ℝ → Vec d → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    ∫⁻ x, Ψₑ x * ∫⁻ t in S, w t * G t x = ∫⁻ t in S, w t * ∫⁻ x, Ψₑ x * G t x := by
  have hG' : Measurable fun q : Vec d × ℝ => G q.2 q.1 := hG.comp measurable_swap
  have hm : Measurable fun q : Vec d × ℝ => Ψₑ q.1 * (w q.2 * G q.2 q.1) :=
    (measurable_expWeight.comp measurable_fst).ennreal_ofReal.mul ((hw.comp measurable_snd).mul hG')
  calc _ = ∫⁻ x, ∫⁻ t in S, Ψₑ x * (w t * G t x) :=
        lintegral_congr fun x => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t in S, ∫⁻ x, Ψₑ x * (w t * G t x) := lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun t => ?_
        have hGt0 := hG.comp
          (measurable_const.prodMk measurable_id : Measurable fun x : Vec d => (t, x))
        have hGt : Measurable fun x => G t x := hGt0
        have hEG0 := measurable_expWeight.ennreal_ofReal.mul hGt
        have hEG : Measurable fun x => Ψₑ x * G t x := hEG0
        rw [← lintegral_const_mul _ hEG]
        exact lintegral_congr fun x => by ring

/-- **The small times** (p. 179): Jensen in `t`, then the uniform bound `z`:
`∫ Ψ (∫_0^τ t^m/t |g ∗ Φ(t)|² dt)^{p/2} ≤ (τ^m/m)^{p/2} z`. -/
private theorem lintegral_heatSquare_small_le {g : Vec d → ℝ} (hg : Measurable g) {m : ℕ}
    (hm : 1 ≤ m) {p τ z : ℝ} (hp : 2 ≤ p) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hsmall : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|heatAverage t g x| ^ p) ≤
        ENNReal.ofReal z) :
    ∫⁻ x, Ψₑ x * (∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ m / t) * ‖heatSmooth t g x‖ₑ ^
      (2 : ℝ)) ^ (p / 2) ≤ ENNReal.ofReal ((τ ^ m / m) ^ (p / 2) * z) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hM0 : 0 < τ ^ m / m := by positivity
  have hHm0 := (stronglyMeasurable_heatSmooth_uncurry hg).measurable.comp measurable_swap
  have hHm : Measurable fun q : ℝ × Vec d => heatSmooth q.1 g q.2 := hHm0
  have hG0 := (hHm.abs.pow_const p).ennreal_ofReal
  have hG : Measurable (Function.uncurry fun t x => ENNReal.ofReal (|heatSmooth t g x| ^ p)) := hG0
  have hHx : ∀ x, Measurable fun t => heatSmooth t g x := fun x => by
    have h0 := hHm.comp (measurable_id.prodMk measurable_const : Measurable fun t : ℝ => (t, x))
    exact h0
  have hwm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ m / t) :=
    ((measurable_id.pow_const m).div measurable_id).ennreal_ofReal
  have hcne : ENNReal.ofReal (τ ^ m / m) ^ (p / 2 - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  have hsw : ∀ t ∈ Ioc (0 : ℝ) τ, ∫⁻ x, Ψₑ x * ENNReal.ofReal (|heatSmooth t g x| ^ p) ≤
      ENNReal.ofReal z := fun t ht => by
    refine le_of_eq_of_le (lintegral_congr fun x => ?_) (hsmall t ht.1 (ht.2.trans hτ1))
    rw [heatSmooth_eq_heatAverage]
    rfl
  calc _ ≤ ∫⁻ x, Ψₑ x * (ENNReal.ofReal (τ ^ m / m) ^ (p / 2 - 1) * ∫⁻ t in Ioc (0 : ℝ) τ,
          ENNReal.ofReal (t ^ m / t) * ENNReal.ofReal (|heatSmooth t g x| ^ p)) :=
        lintegral_mono fun x => mul_le_mul' le_rfl
          (rpow_lintegral_pow_div_le (h := fun t => heatSmooth t g x) hm hp hτ.le (hHx x))
    _ = ENNReal.ofReal (τ ^ m / m) ^ (p / 2 - 1) * ∫⁻ t in Ioc (0 : ℝ) τ,
        ENNReal.ofReal (t ^ m / t) * ∫⁻ x, Ψₑ x * ENNReal.ofReal (|heatSmooth t g x| ^ p) := by
        rw [← lintegral_weight_swap (G := fun t x => ENNReal.ofReal (|heatSmooth t g x| ^ p)) hwm
          hG, ← lintegral_const_mul' _ _ hcne]
        exact lintegral_congr fun x => by ring
    _ ≤ ENNReal.ofReal (τ ^ m / m) ^ (p / 2 - 1) * ∫⁻ t in Ioc (0 : ℝ) τ,
        ENNReal.ofReal (t ^ m / t) * ENNReal.ofReal z :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun t ht =>
          mul_le_mul' le_rfl (hsw t ht))
    _ = _ := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_Ioc_pow_div_self hm hτ.le,
          ENNReal.ofReal_rpow_of_nonneg hM0.le (by linarith), ← ENNReal.ofReal_mul hM0.le,
          ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_one hM0.ne', ← mul_assoc,
          div_mul_cancel₀ _ hM0.ne']

/-- `∫_τ^1 t^m/t (K (τ/t)^{b/2})² dt = K² ∫_τ^1 t^{m-1} (τ/t)^b dt`. -/
private theorem integral_heatSquare_weight {m : ℕ} {τ K b : ℝ} (hτ : 0 < τ) :
    ∫ t in Ioc τ 1, t ^ m / t * (K * (τ / t) ^ (b / 2)) ^ (2 : ℝ) =
      K ^ 2 * ∫ t in Ioc τ 1, t ^ ((m : ℝ) - 1) * (τ / t) ^ b := by
  have h : EqOn (fun t : ℝ => t ^ m / t * (K * (τ / t) ^ (b / 2)) ^ (2 : ℝ))
      (fun t : ℝ => K ^ 2 * (t ^ ((m : ℝ) - 1) * (τ / t) ^ b)) (Ioc τ 1) := fun t ht => by
    have ht0 : 0 < t := hτ.trans ht.1
    have h0 : 0 ≤ τ / t := (div_pos hτ ht0).le
    dsimp only
    rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast ((τ / t) ^ (b / 2)) 2, ← Real.rpow_mul h0,
      show b / 2 * ((2 : ℕ) : ℝ) = b by push_cast; ring, Real.rpow_sub_one ht0.ne',
      Real.rpow_natCast]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc h, integral_const_mul]

/-- The split of the time integral: `∫ Ψ (A + B)^q ≤ 2^{q-1} (∫ Ψ A^q + ∫ Ψ B^q)`, `q ≥ 1`. -/
private theorem lintegral_mul_rpow_add_le {Ψ A B : Vec d → ℝ≥0∞} {q : ℝ}
    (hA : Measurable fun x => Ψ x * A x ^ q) (hq : 1 ≤ q) :
    ∫⁻ x, Ψ x * (A x + B x) ^ q ≤ 2 ^ (q - 1) * ((∫⁻ x, Ψ x * A x ^ q) + ∫⁻ x, Ψ x * B x ^ q) := by
  have h2ne : (2 : ℝ≥0∞) ^ (q - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top
  rw [← lintegral_add_left hA, ← lintegral_const_mul' _ _ h2ne]
  refine lintegral_mono fun x => ?_
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul' le_rfl (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq)

section Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The large times**: (4.142) and `exists_osBound_heatSquarePower` on `(ε², 1]`. -/
private theorem exists_osBound_heatSquare_large [IsProbabilityMeasure P] {f : Ω → Vec d → ℝ}
    (hfm : Measurable (Function.uncurry f)) (m : ℕ) {p ε σ K b : ℝ} (hp : 0 < p) (hε : 0 < ε)
    (hε1 : ε < 1) (hσ : 0 < σ)
    (hlarge : ∀ x : Vec d, ∀ t ∈ Ioc (ε ^ 2) 1,
      OsBound P (fun a => |heatAverage t (f a) x|) σ (K * (ε ^ 2 / t) ^ (b / 2))) :
    ∃ Z₁ : Ω → ℝ, Measurable Z₁ ∧ (∀ a, 0 ≤ Z₁ a) ∧
      OsBound P Z₁ (σ / p) (lemmaA4Const (σ / p) * expWeightMass d * (lemmaA4Const (σ / 2) *
        ∫ t in Ioc (ε ^ 2) 1, t ^ m / t * (K * (ε ^ 2 / t) ^ (b / 2)) ^ (2 : ℝ)) ^ (p / 2)) ∧
      ∀ᵐ a ∂P, ∫⁻ x, Ψₑ x *
          (∫⁻ t in Ioc (ε ^ 2) 1, ENNReal.ofReal (t ^ m / t) *
            ‖heatSmooth t (f a) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤ ENNReal.ofReal (Z₁ a) := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 < 1 := pow_lt_one₀ hε.le hε1 two_ne_zero
  have hTv : 0 < volume (Ioc (ε ^ 2) (1 : ℝ)) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hXm0 := (measurable_heatSmooth_uncurry hfm).comp (measurable_fst.prodMk
    ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)) :
      Measurable fun q : Ω × (Vec d × ℝ) => (q.1, q.2.2, q.2.1))
  have hXm : Measurable fun q : Ω × (Vec d × ℝ) => heatSmooth q.2.2 (f q.1) q.2.1 := hXm0
  have hwm : Measurable fun t : ℝ => t ^ m / t := (measurable_id.pow_const m).div measurable_id
  have hKm : Measurable fun t : ℝ => K * (ε ^ 2 / t) ^ (b / 2) :=
    measurable_const.mul ((measurable_const.div measurable_id).pow_const _)
  have hKi : IntegrableOn (fun t : ℝ => t ^ m / t * (K * (ε ^ 2 / t) ^ (b / 2)) ^ (2 : ℝ))
      (Ioc (ε ^ 2) 1) := by
    have hcont : ContinuousOn (fun t : ℝ => t ^ m / t * (K * (ε ^ 2 / t) ^ (b / 2)) ^ (2 : ℝ))
        (Icc (ε ^ 2) 1) :=
      ((continuousOn_pow m).div continuousOn_id fun t ht => (hε2.trans_le ht.1).ne').mul
        ((continuousOn_const.mul ((continuousOn_const.div continuousOn_id fun t ht =>
          (hε2.trans_le ht.1).ne').rpow_const fun t ht =>
            Or.inl (div_pos hε2 (hε2.trans_le ht.1)).ne')).rpow_const fun _ _ => Or.inr two_pos.le)
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hX : ∀ x : Vec d, ∀ t ∈ Ioc (ε ^ 2) (1 : ℝ), OsBound P
      (fun a => |heatSmooth t (f a) x|) σ (K * (ε ^ 2 / t) ^ (b / 2)) := fun x t ht => by
    simpa only [heatSmooth_eq_heatAverage] using hlarge x t ht
  obtain ⟨Z₁, hZm, hZ0, hZ, hZle⟩ := exists_osBound_heatSquarePower (P := P)
    (X := fun a x t => heatSmooth t (f a) x) (w := fun t => t ^ m / t)
    (K := fun t => K * (ε ^ 2 / t) ^ (b / 2)) measurableSet_Ioc hTv hσ hp hXm hwm
    (fun t ht => div_pos (pow_pos (hε2.trans ht.1) _) (hε2.trans ht.1)) hKm hKi hX
  refine ⟨Z₁, hZm, hZ0, hZ, hZle.mono fun a ha => le_of_eq_of_le ?_ ha⟩
  refine lintegral_congr fun x => ?_
  have e : ∫⁻ t in Ioc (ε ^ 2) 1, ENNReal.ofReal (t ^ m / t) *
        ‖heatSmooth t (f a) x‖ₑ ^ (2 : ℝ) =
      ∫⁻ t in Ioc (ε ^ 2) 1, ENNReal.ofReal (t ^ m / t * |heatSmooth t (f a) x| ^ (2 : ℝ)) :=
    setLIntegral_congr_fun measurableSet_Ioc fun t ht =>
      ofReal_pow_div_mul_enorm_sq (hε2.trans ht.1) _
  rw [e]

/-- The scale of `exists_osBound_heatSquarePowerFunction`: `L` the weighted large-time integral,
`M` the small-time mass. -/
def heatSquarePowerScale (d : ℕ) (p σ σ' L M B : ℝ) : ℝ :=
  (2 ^ (p / 2 - 1) * (quasiTriangleConst (min σ σ' / p) *
    ((2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (lemmaA4Const (σ / p) * expWeightMass d *
        (lemmaA4Const (σ / 2) * L) ^ (p / 2)) +
      (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (M ^ (p / 2) * B ^ p)))) ^ (1 / p)

/-- **The right side of (D.26) for a random field** (Theorem 4.24, `α = m`, pp. 178–179):
given (4.142) `|(f ∗ Φ(t))(x)| ≤ O_σ(K (ε²/t)^{b/2})` for `t ∈ (ε², 1]` and (4.143)
`‖f ∗ Φ(t)‖^p_{L^p(Ψ)} ≤ Z^p` a.s. for `t ∈ (0, 1]` with `0 ≤ Z ≤ O_{σ'}(B)`, the right side
of (D.26) is `≤ W ≤ O_{min(σ, σ')}(heatSquarePowerScale)`. -/
theorem exists_osBound_heatSquarePowerFunction [IsProbabilityMeasure P] {f : Ω → Vec d → ℝ}
    (hfm : Measurable (Function.uncurry f)) {m : ℕ} (hm : 1 ≤ m) {p ε σ σ' K b B : ℝ}
    (hp : 2 ≤ p) (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ) (hσ' : 0 < σ')
    (hlarge : ∀ x : Vec d, ∀ t ∈ Ioc (ε ^ 2) 1,
      OsBound P (fun a => |heatAverage t (f a) x|) σ (K * (ε ^ 2 / t) ^ (b / 2)))
    {Z : Ω → ℝ} (hZ : OsBound P Z σ' B) (hZ0 : ∀ a, 0 ≤ Z a)
    (hsmall : ∀ᵐ a ∂P, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (expWeight x) * ENNReal.ofReal (|heatAverage t (f a) x| ^ p) ≤
        ENNReal.ofReal (Z a ^ p)) :
    ∃ W : Ω → ℝ, Measurable W ∧ (∀ a, 0 ≤ W a) ∧
      OsBound P W (min σ σ') (heatSquarePowerScale d p σ σ'
        (∫ t in Ioc (ε ^ 2) 1, t ^ m / t * (K * (ε ^ 2 / t) ^ (b / 2)) ^ (2 : ℝ))
        ((ε ^ 2) ^ m / m) B) ∧
      ∀ᵐ a ∂P, (∫⁻ x, Ψₑ x * (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ m / t) *
        ‖heatSmooth t (f a) x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ^ (1 / p) ≤ ENNReal.ofReal (W a) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 ≤ p / 2 := by linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 < 1 := pow_lt_one₀ hε.le hε1 two_ne_zero
  obtain ⟨Z₁, hZ₁m, hZ₁0, hZ₁, hZ₁le⟩ := exists_osBound_heatSquare_large hfm m hp0 hε hε1 hσ hlarge
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set c : ℝ := ((ε ^ 2) ^ m / m) ^ (p / 2) with hc
  have hc0 : 0 < c := by positivity
  have hsp : 0 < min σ σ' / p := div_pos (lt_min hσ hσ') hp0
  have h1 := hZ₁.mono_exponent hsp (div_le_div_of_nonneg_right (min_le_left _ _) hp0.le)
  have h2 := ((hZ.rpow hZ0 hp0).const_mul hc0).mono_exponent hsp
    (div_le_div_of_nonneg_right (min_le_right _ _) hp0.le)
  have h2p : (0 : ℝ) < 2 ^ (p / 2 - 1) := by positivity
  have h3 := (osBound_add_quasi h1 h2).const_mul h2p
  have hV0 : ∀ a, 0 ≤ 2 ^ (p / 2 - 1) * (Z₁ a + c * Z a ^ p) := fun a =>
    mul_nonneg h2p.le (add_nonneg (hZ₁0 a) (mul_nonneg hc0.le (Real.rpow_nonneg (hZ0 a) _)))
  have h4 := h3.rpow hV0 (one_div_pos.2 hp0)
  rw [show min σ σ' / p / (1 / p) = min σ σ' by field_simp] at h4
  refine ⟨fun a => (2 ^ (p / 2 - 1) * (Z₁ a + c * Z a ^ p)) ^ (1 / p),
    (measurable_const.mul (hZ₁m.add (measurable_const.mul (hZ.1.pow_const p)))).pow_const _,
    fun a => Real.rpow_nonneg (hV0 a) _, h4, ?_⟩
  filter_upwards [hZ₁le, hsmall] with a ha1 ha2
  have hfa : Measurable (f a) := hfm.comp (measurable_const.prodMk measurable_id)
  have hsm := lintegral_heatSquare_small_le hfa hm hp hε2 hε21.le ha2
  have hHm : Measurable fun q : Vec d × ℝ => heatSmooth q.2 (f a) q.1 :=
    (stronglyMeasurable_heatSmooth_uncurry hfa).measurable
  have hFm : Measurable fun q : Vec d × ℝ =>
      ENNReal.ofReal (q.2 ^ m / q.2) * ‖heatSmooth q.2 (f a) q.1‖ₑ ^ (2 : ℝ) :=
    ((measurable_snd.pow_const m).div measurable_snd).ennreal_ofReal.mul (hHm.enorm.pow_const _)
  have hIm : ∀ T : Set ℝ, Measurable fun x => Ψₑ x * (∫⁻ t in T, ENNReal.ofReal (t ^ m / t) *
      ‖heatSmooth t (f a) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) := fun T =>
    measurable_expWeight.ennreal_ofReal.mul
      ((hFm.lintegral_prod_right' (ν := volume.restrict T)).pow_const _)
  have htot : ∫⁻ x, Ψₑ x * (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ m / t) *
      ‖heatSmooth t (f a) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
        ENNReal.ofReal (2 ^ (p / 2 - 1) * (Z₁ a + c * Z a ^ p)) := by
    rw [← Ioc_union_Ioc_eq_Ioc hε2.le hε21.le]
    simp only [lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    refine (lintegral_mul_rpow_add_le (hIm _) hq).trans
      (le_of_le_of_eq (mul_le_mul' le_rfl (add_le_add hsm ha1)) ?_)
    rw [← ENNReal.ofReal_add (mul_nonneg hc0.le (Real.rpow_nonneg (hZ0 a) _)) (hZ₁0 a),
      ← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_rpow_of_pos two_pos,
      ← ENNReal.ofReal_mul h2p.le, add_comm]
  calc _ ≤ ENNReal.ofReal (2 ^ (p / 2 - 1) * (Z₁ a + c * Z a ^ p)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow htot (one_div_nonneg.2 hp0.le)
    _ = _ := ENNReal.ofReal_rpow_of_nonneg (hV0 a) (one_div_nonneg.2 hp0.le)

end Assembly

/-! ## The three ranges of the time integral -/

/-- If `L ≤ L' E` and `M ≤ M' E`, then scale `(L, M) ≤ E^{1/2}` scale `(L', M')`. -/
theorem heatSquarePowerScale_le_mul {p σ σ' L M L' M' B E : ℝ} (hp : 0 < p) (hσ : 0 < σ)
    (hσ' : 0 < σ') (hB : 0 ≤ B) (hL : 0 ≤ L) (hM : 0 ≤ M) (hL' : 0 ≤ L') (hM' : 0 ≤ M')
    (hE : 0 ≤ E) (hLE : L ≤ L' * E) (hME : M ≤ M' * E) :
    heatSquarePowerScale d p σ σ' L M B ≤
      heatSquarePowerScale d p σ σ' L' M' B * E ^ (1 / 2 : ℝ) := by
  have hsp : 0 < min σ σ' / p := div_pos (lt_min hσ hσ') hp
  have hQ : 0 ≤ quasiTriangleConst (min σ σ' / p) := by linarith [two_le_quasiTriangleConst hsp]
  have hA : 0 ≤ lemmaA4Const (σ / p) := by linarith [one_le_lemmaA4Const (div_pos hσ hp)]
  have hA2 : 0 ≤ lemmaA4Const (σ / 2) := by linarith [one_le_lemmaA4Const (half_pos hσ)]
  have hW : 0 ≤ expWeightMass d := expWeightMass_pos.le
  have hκ : 0 ≤ (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ :=
    Real.rpow_nonneg (by linarith [Real.add_one_le_exp 1]) _
  have hq2 : 0 ≤ p / 2 := by positivity
  have hBp : 0 ≤ B ^ p := Real.rpow_nonneg hB _
  have h2p : (0 : ℝ) ≤ 2 ^ (p / 2 - 1) := by positivity
  have h1 : (lemmaA4Const (σ / 2) * L) ^ (p / 2) ≤
      (lemmaA4Const (σ / 2) * L') ^ (p / 2) * E ^ (p / 2) := by
    rw [← Real.mul_rpow (mul_nonneg hA2 hL') hE, mul_assoc]
    exact Real.rpow_le_rpow (mul_nonneg hA2 hL) (mul_le_mul_of_nonneg_left hLE hA2) hq2
  have h2 : M ^ (p / 2) ≤ M' ^ (p / 2) * E ^ (p / 2) := by
    rw [← Real.mul_rpow hM' hE]
    exact Real.rpow_le_rpow hM hME hq2
  have hL0 : 0 ≤ (lemmaA4Const (σ / 2) * L) ^ (p / 2) := Real.rpow_nonneg (mul_nonneg hA2 hL) _
  have hL0' : 0 ≤ (lemmaA4Const (σ / 2) * L') ^ (p / 2) := Real.rpow_nonneg (mul_nonneg hA2 hL') _
  have hM0 : 0 ≤ M ^ (p / 2) := Real.rpow_nonneg hM _
  have hM0' : 0 ≤ M' ^ (p / 2) := Real.rpow_nonneg hM' _
  unfold heatSquarePowerScale
  rw [show E ^ (1 / 2 : ℝ) = (E ^ (p / 2)) ^ (1 / p) by
      rw [← Real.rpow_mul hE]; congr 1; field_simp,
    ← Real.mul_rpow (by positivity) (Real.rpow_nonneg hE _)]
  refine Real.rpow_le_rpow (by positivity) ?_ (one_div_nonneg.2 hp.le)
  calc _ ≤ 2 ^ (p / 2 - 1) * (quasiTriangleConst (min σ σ' / p) *
        ((2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (lemmaA4Const (σ / p) * expWeightMass d *
            ((lemmaA4Const (σ / 2) * L') ^ (p / 2) * E ^ (p / 2))) +
          (2 * Real.exp 1 - 1) ^ (min σ σ' / p)⁻¹ * (M' ^ (p / 2) * E ^ (p / 2) * B ^ p))) := by
        gcongr
    _ = _ := by ring

/-- `(ε²)^y = (ε^y)²`. -/
private theorem sq_rpow_eq_rpow_sq {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) :
    (ε ^ 2) ^ y = (ε ^ y) ^ (2 : ℝ) := by
  rw [← Real.rpow_mul hε, mul_comm, Real.rpow_mul hε, Real.rpow_two]

/-- **The ranges `m < b` and `m > b`**: for `ε ∈ (0, 1)` and `b ≠ m`, the scale is
`≤ C ε^{min(m, b)}`, from `K² (ε²)^{min(m,b)}/|b - m|` and `(ε²)^m/m ≤ (ε²)^{min(m,b)}/m`. -/
theorem heatSquarePowerScale_le_of_ne {m : ℕ} (hm : 1 ≤ m) {p σ σ' K b B ε : ℝ} (hp : 0 < p)
    (hσ : 0 < σ) (hσ' : 0 < σ') (hB : 0 ≤ B) (hb : b ≠ m) (hε : 0 < ε) (hε1 : ε < 1) :
    heatSquarePowerScale d p σ σ'
        (∫ t in Ioc (ε ^ 2) 1, t ^ m / t * (K * (ε ^ 2 / t) ^ (b / 2)) ^ (2 : ℝ))
        ((ε ^ 2) ^ m / m) B ≤
      heatSquarePowerScale d p σ σ' (K ^ 2 / |b - m|) (1 / m) B * ε ^ min (m : ℝ) b := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hbm : 0 < |b - m| := abs_pos.2 (sub_ne_zero.2 hb)
  set E := (ε ^ min (m : ℝ) b) ^ (2 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  have hpow : ∀ y, min (m : ℝ) b ≤ y → (ε ^ 2) ^ y ≤ E := fun y hy => by
    rw [hE, ← sq_rpow_eq_rpow_sq hε.le]
    exact Real.rpow_le_rpow_of_exponent_ge hε2 hε21 hy
  have hJ : ∫ t in Ioc (ε ^ 2) 1, t ^ ((m : ℝ) - 1) * (ε ^ 2 / t) ^ b ≤ E / |b - m| := by
    rcases lt_or_gt_of_ne hb with h | h
    · refine (integral_Ioc_rpow_sub_one_mul_div_rpow_le_of_gt h hε2 hε21).trans ?_
      rw [abs_of_neg (by linarith), neg_sub]
      exact div_le_div_of_nonneg_right (hpow _ (min_le_right _ _)) (by linarith)
    · refine (integral_Ioc_rpow_sub_one_mul_div_rpow_le_of_lt h hε2 hε21).trans ?_
      rw [abs_of_pos (by linarith)]
      exact div_le_div_of_nonneg_right (hpow _ (min_le_left _ _)) (by linarith)
  have hJ0 : 0 ≤ ∫ t in Ioc (ε ^ 2) 1, t ^ ((m : ℝ) - 1) * (ε ^ 2 / t) ^ b :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg
      (Real.rpow_nonneg (hε2.trans ht.1).le _)
      (Real.rpow_nonneg (div_pos hε2 (hε2.trans ht.1)).le _)
  have hroot : E ^ (1 / 2 : ℝ) = ε ^ min (m : ℝ) b := by
    rw [hE, ← Real.rpow_mul (Real.rpow_nonneg hε.le _)]
    norm_num
  rw [← hroot, integral_heatSquare_weight hε2]
  refine heatSquarePowerScale_le_mul hp hσ hσ' hB (mul_nonneg (sq_nonneg K) hJ0)
    (by positivity) (div_nonneg (sq_nonneg K) hbm.le) (by positivity) hE0 ?_ ?_
  · exact (mul_le_mul_of_nonneg_left hJ (sq_nonneg K)).trans_eq (by ring)
  · rw [one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hm0.le
    rw [← Real.rpow_natCast]
    exact hpow _ (min_le_left _ _)

/-- **The critical range `b = m`**: for `ε ∈ (0, ½]`, the scale is `≤ C ε^m |log ε|^{1/2}`; the
large-time integral is `2K² ε^{2m} |log ε|` and `(ε²)^m/m ≤ ε^{2m} |log ε|/(m log 2)`. -/
theorem heatSquarePowerScale_le_of_eq {m : ℕ} (hm : 1 ≤ m) {p σ σ' K B ε : ℝ} (hp : 0 < p)
    (hσ : 0 < σ) (hσ' : 0 < σ') (hB : 0 ≤ B) (hε : 0 < ε) (hε12 : ε ≤ 1 / 2) :
    heatSquarePowerScale d p σ σ'
        (∫ t in Ioc (ε ^ 2) 1, t ^ m / t * (K * (ε ^ 2 / t) ^ ((m : ℝ) / 2)) ^ (2 : ℝ))
        ((ε ^ 2) ^ m / m) B ≤
      heatSquarePowerScale d p σ σ' (2 * K ^ 2) (1 / (m * Real.log 2)) B * ε ^ m *
        |Real.log ε| ^ (1 / 2 : ℝ) := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log ε < 0 := Real.log_neg hε (by linarith)
  have hLg : Real.log 2 ≤ |Real.log ε| := by
    have h := Real.log_nonpos (by positivity : (0 : ℝ) ≤ 2 * ε) (by linarith)
    rw [Real.log_mul two_ne_zero hε.ne'] at h
    linarith [abs_of_neg hlog]
  set E := (ε ^ m) ^ (2 : ℝ) * |Real.log ε| with hE
  have hE0 : 0 ≤ E := by positivity
  have hεm : (ε ^ 2) ^ m = (ε ^ m) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
  have hJ : ∫ t in Ioc (ε ^ 2) 1, t ^ ((m : ℝ) - 1) * (ε ^ 2 / t) ^ (m : ℝ) = 2 * E := by
    rw [integral_Ioc_rpow_sub_one_mul_div_rpow_self_eq _ hε2 hε21, Real.rpow_natCast, hεm,
      Real.log_pow, hE, abs_of_neg hlog]
    push_cast
    ring
  have hroot : E ^ (1 / 2 : ℝ) = ε ^ m * |Real.log ε| ^ (1 / 2 : ℝ) := by
    rw [hE, Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_mul (pow_nonneg hε.le _)]
    norm_num
  have hX0 : 0 ≤ (ε ^ m) ^ (2 : ℝ) := Real.rpow_nonneg (pow_nonneg hε.le _) _
  have key := heatSquarePowerScale_le_mul (d := d) hp hσ hσ' hB
    (L' := 2 * K ^ 2) (M' := 1 / (m * Real.log 2)) (L := K ^ 2 * (2 * E))
    (M := (ε ^ 2) ^ m / m) (mul_nonneg (sq_nonneg K) (mul_nonneg two_pos.le hE0))
    (by positivity) (by positivity) (one_div_nonneg.2 (mul_pos hm0 hl2).le) hE0
    (le_of_eq (by ring)) (by
      rw [hεm, hE, show 1 / (m * Real.log 2) * ((ε ^ m) ^ (2 : ℝ) * |Real.log ε|) =
        (ε ^ m) ^ (2 : ℝ) / m * (|Real.log ε| / Real.log 2) by ring]
      exact le_mul_of_one_le_right (div_nonneg hX0 hm0.le) ((one_le_div hl2).2 hLg))
  rwa [← hJ, ← integral_heatSquare_weight hε2, hroot, ← mul_assoc] at key

end QSH
