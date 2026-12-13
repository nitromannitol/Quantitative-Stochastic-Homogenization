import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorStageB
import QuantitativeStochasticHomogenization.AppD.RemarkD6D28

/-!
# (4.126) for non-integer orders: the square function of (D.28)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.24 for `α ∉ ℕ` (AKM.txt 11535-11600), at `p = 2` and without the mollifier
(AKM.txt 11101-11124, 11479-11481), with `α − ⌊α⌋ ≠ 1/2` (statement erratum D6-frac).

By (D.28) (`remarkD6_D28`), `‖u‖_{H^{-α}(B₁)} ≤ C (∫₀¹ t^α ‖Φ(t) ∗ u‖²_{L²(Ψ)} dt/t)^{1/2}`, the
right side being `fracHeatSquare α u`. As printed, the time integral is split at `t = ε²`:
* **small times** (AKM.txt 11543-11558): (4.143) at `p = 2`, i.e. Young's inequality with the
  weight (`lintegral_expWeight_heatSmooth_sq_le_of_measurable`), and `∫₀^{ε²} t^{α-1} dt = ε^{2α}/α`
  (`lintegral_fracHeat_small_le`);
* **large times** (AKM.txt 11562-11576): (4.142) for the rescaled field
  (`osBound_abs_heatSmooth_rescaled`) and Lemma A.4 over `(x, t)`
  (`exists_osBound_lintegral_weighted_sq`, with the weight `t^{α-1}` carried by the field), and
  `∫_{ε²}^1 t^{α-1} (ε²/t)^b dt ≤ ε^{2 min(α, b)}/|b − α|` (`integral_Ioc_rpow_mul_rpow_le`).
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

universe u

namespace QSH

variable {d : ℕ}

/-! ## The time integrals -/

/-- `∫_τ^1 t^{α-1} (τ/t)^b dt = (τ^α − τ^b)/(b − α)` for `b ≠ α`. -/
theorem integral_Ioc_rpow_mul_rpow_eq {α b τ : ℝ} (hb : b ≠ α) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∫ t in Ioc τ 1, t ^ (α - 1) * (τ / t) ^ b = (τ ^ α - τ ^ b) / (b - α) := by
  have he : ∫ t in Ioc τ 1, t ^ (α - 1) * (τ / t) ^ b =
      ∫ t in Ioc τ 1, τ ^ b * t ^ (α - 1 - b) :=
    setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      have ht0 : 0 < t := hτ.trans ht.1
      rw [Real.div_rpow hτ.le ht0.le, Real.rpow_sub ht0 (α - 1) b]
      field_simp
  have hne : α - 1 - b ≠ -1 := by intro h; exact hb (by linarith)
  have h0 : (0 : ℝ) ∉ uIcc τ 1 := by
    rw [uIcc_of_le hτ1]
    exact fun h => absurd h.1 (not_le.mpr hτ)
  rw [he, integral_const_mul, ← intervalIntegral.integral_of_le hτ1,
    integral_rpow (Or.inr ⟨hne, h0⟩), Real.one_rpow, show α - 1 - b + 1 = α - b by ring]
  have hab : α - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  have hpow : τ ^ b * τ ^ (α - b) = τ ^ α := by
    rw [← Real.rpow_add hτ, add_sub_cancel]
  have hba : b - α = -(α - b) := by ring
  rw [hba, mul_div_assoc', mul_sub, mul_one, hpow, div_neg, ← neg_div, neg_sub]

/-- **The time integral of the large times**: `∫_τ^1 t^{α-1} (τ/t)^b dt ≤ τ^{min(α, b)}/|b − α|`
for `b ≠ α` and `τ ∈ (0, 1]`. -/
theorem integral_Ioc_rpow_mul_rpow_le {α b τ : ℝ} (hb : b ≠ α) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∫ t in Ioc τ 1, t ^ (α - 1) * (τ / t) ^ b ≤ τ ^ min α b / |b - α| := by
  rw [integral_Ioc_rpow_mul_rpow_eq hb hτ hτ1]
  have ha := Real.rpow_pos_of_pos hτ α
  have hb' := Real.rpow_pos_of_pos hτ b
  rcases lt_or_gt_of_ne hb with h | h
  · have h1 : 0 < α - b := by linarith
    have key : (τ ^ α - τ ^ b) / (b - α) = (τ ^ b - τ ^ α) / (α - b) := by
      rw [← neg_sub α b, div_neg, ← neg_div, neg_sub]
    rw [min_eq_right h.le, abs_sub_comm, abs_of_pos h1, key]
    exact div_le_div_of_nonneg_right (by linarith) h1.le
  · have h1 : 0 < b - α := by linarith
    rw [min_eq_left h.le, abs_of_pos h1]
    exact div_le_div_of_nonneg_right (by linarith) h1.le

/-- The time integral `∫_τ^1 t^{α-1} (τ/t)^b dt` is nonnegative. -/
theorem integral_Ioc_rpow_mul_rpow_nonneg (α b : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    0 ≤ ∫ t in Ioc τ 1, t ^ (α - 1) * (τ / t) ^ b :=
  setIntegral_nonneg measurableSet_Ioc fun _ ht =>
    mul_nonneg (Real.rpow_nonneg (hτ.trans ht.1).le _)
      (Real.rpow_nonneg (div_nonneg hτ.le (hτ.trans ht.1).le) _)

/-! ## The square function of (D.28) -/

/-- **The right side of (D.28)** before the square root:
`∫₀¹ t^α ∫ exp(-|x|) |Φ(t) ∗ f|²(x) dx dt/t`. -/
def fracHeatSquare (α : ℝ) (f : Vec d → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
    ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t f x‖ₑ ^ (2 : ℝ)

/-- The splitting `(0, 1] = (0, τ] ∪ (τ, 1]` of the times of (D.28) (AKM.txt 11538). -/
theorem fracHeatSquare_eq_add (α : ℝ) (f : Vec d → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    fracHeatSquare α f =
      (∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ α / t) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t f x‖ₑ ^ (2 : ℝ)) +
      ∫⁻ t in Ioc τ 1, ENNReal.ofReal (t ^ α / t) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t f x‖ₑ ^ (2 : ℝ) := by
  rw [fracHeatSquare, ← Ioc_union_Ioc_eq_Ioc hτ hτ1,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]

/-- `∫_{(0, τ]} t^α/t dt = τ^α/α` for `α > 0`. -/
theorem lintegral_Ioc_rpow_div_self {α τ : ℝ} (hα : 0 < α) (hτ : 0 ≤ τ) :
    ∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ α / t) = ENNReal.ofReal (τ ^ α / α) := by
  have he : ∀ t ∈ Ioc (0 : ℝ) τ, t ^ α / t = t ^ (α - 1) := fun t ht =>
    (Real.rpow_sub_one ht.1.ne' α).symm
  have hr : (-1 : ℝ) < α - 1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => t ^ (α - 1)) (Ioc 0 τ) :=
    (intervalIntegral.intervalIntegrable_rpow' hr).1
  rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [he t ht],
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => Real.rpow_nonneg ht.1.le _),
    ← intervalIntegral.integral_of_le hτ, integral_rpow (Or.inl hr),
    show α - 1 + 1 = α by ring, Real.zero_rpow hα.ne', sub_zero]

/-- **The small times** (AKM.txt 11543-11558, (4.143) at `p = 2`): for `τ ∈ (0, 1]`,
`∫₀^τ t^α ∫ exp(-|x|) |Φ(t) ∗ F|² dx dt/t ≤ C τ^α/α ∫ exp(-|y|) F(y)² dy`. -/
theorem lintegral_fracHeat_small_le {α : ℝ} (hα : 0 < α) {τ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1)
    {F : Vec d → ℝ} (hF : Measurable F) :
    ∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ α / t) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t F x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (heatYoungConst d * (τ ^ α / α)) *
        ∫⁻ y, ENNReal.ofReal (Real.exp (-euclideanNorm y)) * ‖F y‖ₑ ^ 2 := by
  set I := ∫⁻ y, ENNReal.ofReal (Real.exp (-euclideanNorm y)) * ‖F y‖ₑ ^ 2 with hI
  have hle : ∀ t ∈ Ioc (0 : ℝ) τ, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
      ‖heatSmooth t F x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (heatYoungConst d) * I := fun t ht => by
    have h := lintegral_expWeight_heatSmooth_sq_le_of_measurable ht.1 (ht.2.trans hτ1) hF
    simp only [expWeight, ofReal_sq_eq_enorm_sq] at h
    simpa only [ENNReal.rpow_two, heatYoungConst, hI] using h
  calc _ ≤ ∫⁻ t in Ioc (0 : ℝ) τ, ENNReal.ofReal (t ^ α / t) *
        (ENNReal.ofReal (heatYoungConst d) * I) :=
        setLIntegral_mono' measurableSet_Ioc fun t ht => by gcongr; exact hle t ht
    _ = ENNReal.ofReal (τ ^ α / α) * (ENNReal.ofReal (heatYoungConst d) * I) := by
        rw [lintegral_mul_const _ (f := fun t : ℝ => ENNReal.ofReal (t ^ α / t)) (by fun_prop),
          lintegral_Ioc_rpow_div_self hα hτ]
    _ = _ := by
        rw [ENNReal.ofReal_mul (heatYoungConst_pos d).le]
        ring

/-- `t^{α-1} |h|² = t^0 (t^{(α-1)/2} h)²`: the weight `t^{α-1}` of (D.28) carried by the field. -/
theorem ofReal_rpow_div_mul_enorm_sq {α t : ℝ} (ht : 0 < t) (h : ℝ) :
    ENNReal.ofReal (t ^ α / t) * ‖h‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (t ^ 0 * (t ^ ((α - 1) / 2) * h) ^ 2) := by
  rw [pow_zero, one_mul, mul_pow, rpow_half_sq_sqfn ht.le, ENNReal.ofReal_mul
    (Real.rpow_nonneg ht.le _), Real.rpow_sub_one ht.ne', ofReal_sq_eq_enorm_sq, ENNReal.rpow_two]

/-- **Tonelli** for (D.28): the times outside, as printed, or inside, as in Lemma A.4 over
`(x, t)` (`exists_osBound_lintegral_weighted_sq`). -/
theorem lintegral_fracHeat_swap (α : ℝ) {f : Vec d → ℝ} (hf : Measurable f) {T : Set ℝ}
    (hT : MeasurableSet T) (hT0 : T ⊆ Ioi 0) :
    ∫⁻ t in T, ENNReal.ofReal (t ^ α / t) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖heatSmooth t f x‖ₑ ^ (2 : ℝ) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
        ∫⁻ t in T, ENNReal.ofReal (t ^ 0 * (t ^ ((α - 1) / 2) * heatSmooth t f x) ^ 2) := by
  have hHm : Measurable fun p : Vec d × ℝ => heatSmooth p.2 f p.1 :=
    (stronglyMeasurable_heatSmooth_uncurry hf).measurable
  have hm : Measurable fun p : Vec d × ℝ => ENNReal.ofReal (Real.exp (-euclideanNorm p.1)) *
      ENNReal.ofReal (p.2 ^ 0 * (p.2 ^ ((α - 1) / 2) * heatSmooth p.2 f p.1) ^ 2) :=
    (measurable_expWeight.comp measurable_fst).ennreal_ofReal.mul
      (((measurable_snd.pow_const 0).mul
        (((measurable_snd.pow_const _).mul hHm).pow_const 2)).ennreal_ofReal)
  symm
  calc _ = ∫⁻ x, ∫⁻ t in T, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
        ENNReal.ofReal (t ^ 0 * (t ^ ((α - 1) / 2) * heatSmooth t f x) ^ 2) :=
        lintegral_congr fun x => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t in T, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
        ENNReal.ofReal (t ^ 0 * (t ^ ((α - 1) / 2) * heatSmooth t f x) ^ 2) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine setLIntegral_congr_fun hT fun t ht => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [← ofReal_rpow_div_mul_enorm_sq (hT0 ht)]
        ring

section Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The large times** (AKM.txt 11562-11576): (4.142) for the rescaled field and Lemma A.4. -/
theorem exists_osBound_fracHeat_large [IsProbabilityMeasure P] {α : ℝ} {F : Ω → Vec d → ℝ}
    (hFm : Measurable (Function.uncurry F)) {ε σ A b : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hσ : 0 < σ)
    (hlarge : ∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
      AEOsBound P (fun a => |∫ y, heatKernel z r y * F a y|) σ (A * r ^ (-b))) :
    ∃ Z : Ω → ℝ, Measurable Z ∧
      OsBound P Z (σ / 2) (lemmaA4Const (σ / 2) * expWeightMass d *
        (A ^ 2 * ∫ t in Ioc (ε ^ 2) 1, t ^ (α - 1) * (ε ^ 2 / t) ^ b)) ∧
      ∀ᵐ a ∂P, ∫⁻ t in Ioc (ε ^ 2) 1, ENNReal.ofReal (t ^ α / t) *
          ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
            ‖heatSmooth t (fun y => F a (ε⁻¹ • y)) x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (Z a) := by
  have hfm : Measurable (Function.uncurry fun a (x : Vec d) => F a (ε⁻¹ • x)) :=
    hFm.comp (measurable_fst.prodMk (measurable_snd.const_smul ε⁻¹))
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 < 1 := by nlinarith
  have hKm : Measurable (fun t : ℝ => t ^ ((α - 1) / 2) * (A * (ε ^ 2 / t) ^ (b / 2))) :=
    (measurable_id.pow_const _).mul
      (measurable_const.mul ((measurable_const.div measurable_id).pow_const _))
  have hK2 : ∀ t ∈ Ioc (ε ^ 2) (1 : ℝ),
      t ^ 0 * (t ^ ((α - 1) / 2) * (A * (ε ^ 2 / t) ^ (b / 2))) ^ 2 =
        A ^ 2 * (t ^ (α - 1) * (ε ^ 2 / t) ^ b) := fun t ht => by
    have ht0 : 0 < t := hε2.trans ht.1
    rw [pow_zero, one_mul, mul_pow, mul_pow, rpow_half_sq_sqfn ht0.le,
      rpow_half_sq_sqfn (div_pos hε2 ht0).le]
    ring
  have hcont : ContinuousOn (fun t : ℝ => t ^ (α - 1) * (ε ^ 2 / t) ^ b) (Icc (ε ^ 2) 1) :=
    (continuousOn_id.rpow_const fun t ht => Or.inl (hε2.trans_le ht.1).ne').mul
      ((continuousOn_const.div continuousOn_id fun t ht =>
        (hε2.trans_le ht.1).ne').rpow_const fun t ht =>
          Or.inl (div_pos hε2 (hε2.trans_le ht.1)).ne')
  have hIi : IntegrableOn (fun t : ℝ => t ^ (α - 1) * (ε ^ 2 / t) ^ b) (Ioc (ε ^ 2) 1) :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hKi : IntegrableOn
      (fun t => t ^ 0 * (t ^ ((α - 1) / 2) * (A * (ε ^ 2 / t) ^ (b / 2))) ^ 2)
      (Ioc (ε ^ 2) 1) :=
    IntegrableOn.congr_fun (hIi.const_mul (A ^ 2)) (fun t ht => (hK2 t ht).symm)
      measurableSet_Ioc
  have hTv : 0 < volume (Ioc (ε ^ 2) (1 : ℝ)) := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hXm0 := (measurable_heatSmooth_uncurry hfm).comp (measurable_fst.prodMk
    ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)) :
      Measurable fun p : Ω × (Vec d × ℝ) => (p.1, p.2.2, p.2.1))
  have hXm : Measurable fun p : Ω × (Vec d × ℝ) =>
      p.2.2 ^ ((α - 1) / 2) * heatSmooth p.2.2 (fun y => F p.1 (ε⁻¹ • y)) p.2.1 :=
    ((measurable_snd.comp measurable_snd).pow_const _).mul hXm0
  have hX : ∀ (x : Vec d), ∀ t ∈ Ioc (ε ^ 2) (1 : ℝ), OsBound P
      (fun a => |t ^ ((α - 1) / 2) * heatSmooth t (fun y => F a (ε⁻¹ • y)) x|) σ
      (t ^ ((α - 1) / 2) * (A * (ε ^ 2 / t) ^ (b / 2))) := fun x t ht => by
    have hc := Real.rpow_pos_of_pos (hε2.trans ht.1) ((α - 1) / 2)
    have h := (osBound_abs_heatSmooth_rescaled hFm hε hlarge x ht).const_mul hc
    have e : (fun a => |t ^ ((α - 1) / 2) * heatSmooth t (fun y => F a (ε⁻¹ • y)) x|) =
        fun a => t ^ ((α - 1) / 2) * |heatSmooth t (fun y => F a (ε⁻¹ • y)) x| :=
      funext fun a => by rw [abs_mul, abs_of_pos hc]
    rw [e]
    exact h
  obtain ⟨Z, hZm, -, hZ, hZle⟩ := exists_osBound_lintegral_weighted_sq (P := P)
    (X := fun a x t => t ^ ((α - 1) / 2) * heatSmooth t (fun y => F a (ε⁻¹ • y)) x)
    (T := Ioc (ε ^ 2) 1) (K := fun t => t ^ ((α - 1) / 2) * (A * (ε ^ 2 / t) ^ (b / 2))) 0
    measurableSet_Ioc (fun t ht => hε2.trans ht.1) hTv hσ hXm hKm hKi hX
  have hIK : ∫ t in Ioc (ε ^ 2) 1,
      t ^ 0 * (t ^ ((α - 1) / 2) * (A * (ε ^ 2 / t) ^ (b / 2))) ^ 2 =
      A ^ 2 * ∫ t in Ioc (ε ^ 2) 1, t ^ (α - 1) * (ε ^ 2 / t) ^ b := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc hK2
  rw [hIK] at hZ
  refine ⟨Z, hZm, hZ, hZle.mono fun a ha => ?_⟩
  have hfa : Measurable (fun y : Vec d => F a (ε⁻¹ • y)) :=
    hfm.comp (measurable_const.prodMk measurable_id)
  rw [lintegral_fracHeat_swap α hfa measurableSet_Ioc fun t ht => hε2.trans ht.1]
  exact ha

/-- The scale of the square function (D.28) of a rescaled field: large times
(`exists_osBound_fracHeat_large`) and small times (`lintegral_fracHeat_small_le`). -/
def fracSquareScale (d : ℕ) (α σ A b B ε : ℝ) : ℝ :=
  quasiTriangleConst (σ / 2) *
    (lemmaA4Const (σ / 2) * expWeightMass d *
        (A ^ 2 * ∫ t in Ioc (ε ^ 2) 1, t ^ (α - 1) * (ε ^ 2 / t) ^ b) +
      heatYoungConst d * ((ε ^ 2) ^ α / α) * B)

/-- **The square function of (D.28) for a rescaled random field** (proof of Theorem 4.24,
`α ∉ ℕ`, AKM.txt 11535-11600, at `p = 2`): (4.142) at the radii `1 ≤ r ≤ ε⁻¹` and the weighted
`L²` bound `W ≤ O_{σ/2}(B)` of (4.143) give `fracHeatSquare α F(·/ε) ≤ Z ≤
O_{σ/2}(fracSquareScale d α σ A b B ε)`. -/
theorem exists_osBound_fracHeatSquare_rescaled [IsProbabilityMeasure P] {α : ℝ} (hα : 0 < α)
    {F : Ω → Vec d → ℝ} (hFm : Measurable (Function.uncurry F)) {ε σ A b B : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hσ : 0 < σ)
    (hlarge : ∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
      AEOsBound P (fun a => |∫ y, heatKernel z r y * F a y|) σ (A * r ^ (-b)))
    {W : Ω → ℝ} (hW : OsBound P W (σ / 2) B)
    (hsmall : ∀ᵐ a ∂P, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
      ‖F a (ε⁻¹ • x)‖ₑ ^ 2 ≤ ENNReal.ofReal (W a)) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ a, 0 ≤ Z a) ∧
      OsBound P Z (σ / 2) (fracSquareScale d α σ A b B ε) ∧
      ∀ᵐ a ∂P, fracHeatSquare α (fun x => F a (ε⁻¹ • x)) ≤ ENNReal.ofReal (Z a) := by
  have hfm : Measurable (Function.uncurry fun a (x : Vec d) => F a (ε⁻¹ • x)) :=
    hFm.comp (measurable_fst.prodMk (measurable_snd.const_smul ε⁻¹))
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 < 1 := by nlinarith
  obtain ⟨Z₁, hZ₁m, hZ₁, hZ₁le⟩ := exists_osBound_fracHeat_large (P := P) (α := α) hFm hε hε1
    hσ hlarge
  set c : ℝ := heatYoungConst d * ((ε ^ 2) ^ α / α) with hc
  have hc0 : 0 < c := mul_pos (heatYoungConst_pos d) (by positivity)
  refine ⟨fun a => max (Z₁ a) 0 + c * max (W a) 0,
    (hZ₁m.max measurable_const).add (measurable_const.mul (hW.1.max measurable_const)),
    fun a => add_nonneg (le_max_right _ _) (mul_nonneg hc0.le (le_max_right _ _)), ?_, ?_⟩
  · refine (osBound_add_quasi hZ₁.max_zero (hW.max_zero.const_mul hc0)).mono_scale
      (le_of_eq ?_)
    rw [fracSquareScale, hc]
  · filter_upwards [hZ₁le, hsmall] with a ha1 ha2
    have hfa : Measurable (fun x : Vec d => F a (ε⁻¹ • x)) :=
      hfm.comp (measurable_const.prodMk measurable_id)
    have hsm := lintegral_fracHeat_small_le hα hε2.le hε21.le hfa
    rw [fracHeatSquare_eq_add α _ hε2.le hε21.le]
    have h1 : ENNReal.ofReal c * ENNReal.ofReal (W a) ≤ ENNReal.ofReal (c * max (W a) 0) := by
      rw [← ENNReal.ofReal_mul hc0.le]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) hc0.le)
    calc _ ≤ ENNReal.ofReal c * ENNReal.ofReal (W a) + ENNReal.ofReal (Z₁ a) :=
          add_le_add (hsm.trans (mul_le_mul_of_nonneg_left ha2 zero_le)) ha1
      _ ≤ ENNReal.ofReal (c * max (W a) 0) + ENNReal.ofReal (max (Z₁ a) 0) :=
          add_le_add h1 (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      _ = _ := by
        rw [add_comm, ← ENNReal.ofReal_add (le_max_right _ _)
          (mul_nonneg hc0.le (le_max_right _ _))]

end Assembly

/-! ## The time scales: `fracSquareScale ≤ κ ε^{2 min(α, b)}` -/

/-- The constant `κ` of `fracSquareScale_le`. -/
def fracScaleConst (d : ℕ) (α σ A b B : ℝ) : ℝ :=
  quasiTriangleConst (σ / 2) *
    (lemmaA4Const (σ / 2) * expWeightMass d * A ^ 2 / |b - α| + heatYoungConst d * B / α)

theorem fracSquareScale_nonneg {α σ A b B ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (hσ : 0 < σ)
    (hB : 0 ≤ B) : 0 ≤ fracSquareScale d α σ A b B ε := by
  have hq := two_le_quasiTriangleConst (half_pos hσ)
  have hL := one_le_lemmaA4Const (half_pos hσ)
  have hI0 := integral_Ioc_rpow_mul_rpow_nonneg α b (pow_pos hε 2)
  have := expWeightMass_pos (d := d)
  have := heatYoungConst_pos d
  unfold fracSquareScale
  have : 0 ≤ (ε ^ 2) ^ α / α := div_nonneg (Real.rpow_nonneg (by positivity) _) hα.le
  positivity

/-- **The two time integrals together** (AKM.txt 11543-11576): for `ε ∈ (0, 1)` and `b ≠ α`,
`fracSquareScale ≤ κ (ε^{min(α, b)})²`. -/
theorem fracSquareScale_le {α σ A b B ε : ℝ} (hα : 0 < α) (hb : b ≠ α) (hε : 0 < ε)
    (hε1 : ε < 1) (hσ : 0 < σ) (hB : 0 ≤ B) :
    fracSquareScale d α σ A b B ε ≤ fracScaleConst d α σ A b B * (ε ^ min α b) ^ 2 := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have hε21 : ε ^ 2 ≤ 1 := by nlinarith
  have hq := two_le_quasiTriangleConst (half_pos hσ)
  have hL := one_le_lemmaA4Const (half_pos hσ)
  have hM := expWeightMass_pos (d := d)
  have hY := heatYoungConst_pos d
  have hab : 0 < |b - α| := abs_pos.mpr (sub_ne_zero.mpr hb)
  have hI := integral_Ioc_rpow_mul_rpow_le hb hε2 hε21
  rw [← Real.rpow_pow_comm hε.le] at hI
  have hmin : (ε ^ 2) ^ α ≤ (ε ^ min α b) ^ 2 := by
    rw [← Real.rpow_pow_comm hε.le]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hε.le _)
      (Real.rpow_le_rpow_of_exponent_ge hε hε1.le (min_le_left _ _)) 2
  have hLM : 0 ≤ lemmaA4Const (σ / 2) * expWeightMass d := by positivity
  calc fracSquareScale d α σ A b B ε
      ≤ quasiTriangleConst (σ / 2) * (lemmaA4Const (σ / 2) * expWeightMass d *
          (A ^ 2 * ((ε ^ min α b) ^ 2 / |b - α|)) +
          heatYoungConst d * ((ε ^ min α b) ^ 2 / α) * B) := by
        unfold fracSquareScale
        gcongr
    _ = fracScaleConst d α σ A b B * (ε ^ min α b) ^ 2 := by
        unfold fracScaleConst
        field_simp

/-! ## The norm (B.4) of a rescaled random vector field -/

/-- The norm (B.4) on `B₁` depends only on the class of the function up to null sets. -/
theorem negativeSobolevNormBall_congr_ae {α p : ℝ} {f g : Vec d → ℝ} (h : f =ᵐ[volume] g) :
    negativeSobolevNormBall α p f = negativeSobolevNormBall α p g := by
  unfold negativeSobolevNormBall
  refine iSup_congr fun ψ => ?_
  have e : (fun x => f x * ψ.1 x) =ᵐ[volume.restrict (originBall d 1)]
      fun x => g x * ψ.1 x :=
    ae_restrict_of_ae (h.mono fun x hx => by simp only [hx])
  rw [integral_congr_ae e]

/-- **The vector form** (D.28) and `exists_osBound_fracHeatSquare_rescaled` for the components:
`∑ⱼ ‖Gⱼ(·/ε)‖_{H^{-α}(B₁)} ≤ Z ≤ O_σ(D (2 c_σ)^{d-1} θ^{1/2})`, `θ = fracSquareScale`, with
`D = D(α, d)` the constant of (D.28). -/
theorem exists_osBound_vectorFrac_rescaled (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (hαh : α - ⌊α⌋ ≠ 1 / 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (G : Ω → Vec d → Vec d), Measurable (fun p : Ω × Vec d => G p.1 p.2) →
      ∀ ε σ A b B : ℝ, 0 < ε → ε < 1 → 0 < σ →
      (∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • G a y)) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • G a y)) σ (A * r ^ (-b))) →
      (∀ j : Fin d, ∃ W : Ω → ℝ, OsBound P W (σ / 2) B ∧ ∀ᵐ a ∂P,
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖G a (ε⁻¹ • x) j‖ₑ ^ 2 ≤
          ENNReal.ofReal (W a)) →
      ∃ Z : Ω → ℝ, Measurable Z ∧
        OsBound P Z σ (D * (2 * quasiTriangleConst σ) ^ (d - 1) *
          fracSquareScale d α σ A b B ε ^ (1 / 2 : ℝ)) ∧
        ∀ᵐ a ∂P, ∑ j : Fin d, negativeSobolevNormBall α 2 (fun x => G a (ε⁻¹ • x) j) ≤
          ENNReal.ofReal (Z a) := by
  obtain ⟨C, hC0, hC⟩ := remarkD6_D28 (d := d) α hα hαh
  refine ⟨C + 1, by linarith, ?_⟩
  intro Ω _ P _ G hGm ε σ A b B hε hε1 hσ hlarge hsmall
  set θ : ℝ := fracSquareScale d α σ A b B ε with hθ
  have hcomp : ∀ j : Fin d, ∃ Zj : Ω → ℝ, (∀ a, 0 ≤ Zj a) ∧ OsBound P Zj (σ / 2) θ ∧
      ∀ᵐ a ∂P, fracHeatSquare α (fun x => G a (ε⁻¹ • x) j) ≤ ENNReal.ofReal (Zj a) ∧
        Integrable (fun x => Real.exp (-euclideanNorm x) * G a (ε⁻¹ • x) j ^ 2) := by
    intro j
    have hFm : Measurable (Function.uncurry fun a y => G a y j) :=
      (measurable_pi_apply j).comp hGm
    have hl : ∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
        AEOsBound P (fun a => |∫ y, heatKernel z r y * G a y j|) σ (A * r ^ (-b)) := by
      intro z r hr1 hr2
      obtain ⟨hint, hos⟩ := hlarge z r hr1 hr2
      have hm : Measurable (fun a => |∫ y, heatKernel z r y * G a y j|) :=
        (StronglyMeasurable.integral_prod_right (f := fun a y => heatKernel z r y * G a y j)
          ((((measurable_heatKernel z r).comp measurable_snd).mul
            hFm).stronglyMeasurable)).measurable.abs
      exact hos.of_le_ae hm.aemeasurable (by
        filter_upwards [hint] with a ha
        have h4 := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin d => ℝ) j) ha
        simp only [ContinuousLinearMap.proj_apply] at h4
        have e : ∫ y, heatKernel z r y * G a y j = (∫ y, heatKernel z r y • G a y) j := by
          rw [← h4]
          rfl
        rw [e]
        exact abs_apply_le_euclideanNorm _ j)
    obtain ⟨W, hW, hWle⟩ := hsmall j
    obtain ⟨Z, -, hZ0, hZ, hZle⟩ := exists_osBound_fracHeatSquare_rescaled (P := P)
      (F := fun a y => G a y j) hα hFm hε hε1 hσ hl hW hWle
    refine ⟨Z, hZ0, hZ, ?_⟩
    filter_upwards [hZle, hWle] with a ha hwa
    exact ⟨ha, integrable_weighted_sq_of_lintegral_le
      (hFm.comp (measurable_const.prodMk (measurable_id.const_smul ε⁻¹))) hwa⟩
  choose Zc hZc0 hZcos hZcle using hcomp
  have hall : ∀ᵐ a ∂P, ∀ j, fracHeatSquare α (fun x => G a (ε⁻¹ • x) j) ≤
      ENNReal.ofReal (Zc j a) ∧
        Integrable (fun x => Real.exp (-euclideanNorm x) * G a (ε⁻¹ • x) j ^ 2) :=
    ae_all_iff.2 hZcle
  have hσ2 : σ / 2 / (1 / 2) = σ := by ring
  have hhalf : ∀ j, OsBound P (fun a => Zc j a ^ (1 / 2 : ℝ)) σ (θ ^ (1 / 2 : ℝ)) := fun j => by
    have h := (hZcos j).rpow (hZc0 j) (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [hσ2] at h
  obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  subst hk
  have hsum := osBound_sum_fin_quasi hhalf
  have hC1 : (0 : ℝ) < C + 1 := by linarith
  refine ⟨fun a => (C + 1) * ∑ j, Zc j a ^ (1 / 2 : ℝ), (hsum.const_mul hC1).1, ?_, ?_⟩
  · refine (hsum.const_mul hC1).mono_scale (le_of_eq ?_)
    rw [Nat.add_sub_cancel]
    ring
  · filter_upwards [hall] with a ha
    rw [ENNReal.ofReal_mul hC1.le,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => Real.rpow_nonneg (hZc0 j a) _), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hFa : Measurable (fun x : Vec (k + 1) => G a (ε⁻¹ • x) j) :=
      ((measurable_pi_apply j).comp hGm).comp
        (measurable_const.prodMk (measurable_id.const_smul ε⁻¹))
    have hint : Integrable (fun x => Real.exp (-euclideanNorm x) * |G a (ε⁻¹ • x) j| ^ (2 : ℝ)) :=
      by simpa only [Real.rpow_two, sq_abs] using (ha j).2
    refine (hC _ hFa.aestronglyMeasurable hint).trans ?_
    gcongr ?_ * ?_
    · exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [← ENNReal.ofReal_rpow_of_nonneg (hZc0 j a) (by norm_num)]
      exact ENNReal.rpow_le_rpow (ha j).1 (by norm_num)

end QSH
