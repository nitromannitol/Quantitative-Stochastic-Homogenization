import QuantitativeStochasticHomogenization.AppB.TraceShells

/-!
# Near pairs for `α < 1` on one chart

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources (no deviation row).

* `tsum_mul_lintegral_tsum_rpow_le`: the discrete Hardy inequality under an integral;
* `exists_lintegral_lintegral_near_chart_le`: on the boundary points `Γ = ∂U ∩ B_{ρ/4}(x₀)` of
  one chart, for `0 < t₀ ≤ ρ/4`, `d ≥ 1`, `q ≥ 1`, `β > 0` and a continuous `f`,
  `∫_Γ ∫_Γ 1_{|x − y| < t₀} |f(x) − f(y)|^q |x − y|^{-(d − 1 + βq)}
    ≤ K ∫_U ∫_U |f(z) − f(w)|^q (5 t₀/|z − w|)^{d + 1 + βq}`
  with `K < ∞` independent of `f`. It combines the dyadic shells, Hardy with `b = 2^{βq}`, the
  one-scale bounds for the increments and the middle terms, and the sum over the scales.

Distances are those of the supremum norm of `Vec d`.
-/

open MeasureTheory Set Function
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Hardy under an integral**:
`∑_k b^k ∫ (∑_{j ≥ k} a_j)^q dσ ≤ C(b, q) ∑_j b^j ∫ a_j^q dσ` for measurable `a_j ≥ 0`. -/
theorem tsum_mul_lintegral_tsum_rpow_le {X : Type*} [MeasurableSpace X] (σ : Measure X)
    {a : X → ℕ → ℝ≥0∞} (ha : ∀ j, Measurable fun x => a x j) {q : ℝ} (hq : 1 ≤ q)
    {b : ℝ≥0∞} (hb : 1 < b) (hbt : b ≠ ⊤) :
    ∑' k, b ^ k * ∫⁻ x, (∑' j, a x (k + j)) ^ q ∂σ ≤
      traceHardyConst b q * ∑' j, b ^ j * ∫⁻ x, a x j ^ q ∂σ := by
  have hS : ∀ k, Measurable fun x => (∑' j, a x (k + j)) ^ q := fun k =>
    (Measurable.tsum fun j => ha (k + j)).pow_const q
  calc ∑' k, b ^ k * ∫⁻ x, (∑' j, a x (k + j)) ^ q ∂σ
      = ∫⁻ x, ∑' k, b ^ k * (∑' j, a x (k + j)) ^ q ∂σ := by
        rw [lintegral_tsum fun k => ((hS k).const_mul _).aemeasurable]
        exact tsum_congr fun k => (lintegral_const_mul _ (hS k)).symm
    _ ≤ ∫⁻ x, traceHardyConst b q * ∑' j, b ^ j * a x j ^ q ∂σ :=
        lintegral_mono fun x => tsum_mul_tsum_shift_rpow_le hq hb hbt (a x)
    _ = _ := by
        rw [lintegral_const_mul _ (Measurable.tsum fun j => ((ha j).pow_const q).const_mul _),
          lintegral_tsum fun j => (((ha j).pow_const q).const_mul _).aemeasurable]
        congr 1
        exact tsum_congr fun j => lintegral_const_mul _ ((ha j).pow_const q)

/-- `(a t₀ 2^{-k})^e = (a t₀)^e (2^{-e})^k`. -/
theorem ofReal_mul_scale_rpow {a t₀ : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀) (e : ℝ) (k : ℕ) :
    ENNReal.ofReal (a * (t₀ * (2⁻¹ : ℝ) ^ k)) ^ e =
      ENNReal.ofReal (a * t₀) ^ e * ((2 : ℝ≥0∞) ^ (-e)) ^ k := by
  rw [← mul_assoc]
  exact ofReal_mul_inv_two_pow_rpow (mul_pos ha ht₀) e k

/-- `|cube (a t₀ 2^{-k})|⁻¹ = (a t₀)^{-d} (2^d)^k`. -/
theorem inv_volume_cube_scale {a t₀ : ℝ} (ha : 0 < a) (ht₀ : 0 < t₀) (k : ℕ) :
    (volume (cube (0 : Vec d) (a * (t₀ * (2⁻¹ : ℝ) ^ k))))⁻¹ =
      ENNReal.ofReal (a * t₀) ^ (-(d : ℝ)) * ((2 : ℝ≥0∞) ^ (-(-(d : ℝ)))) ^ k := by
  rw [volume_cube_eq_ofReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg,
    ofReal_mul_scale_rpow ha ht₀]

/-- **The weighted increments on one chart.** With `b = 2^{βq}`:
`∑_j b^j ∫_Γ (a_j⁺)^q ≤ K ∫_U ∫_U |f(z) − f(w)|^q (5 t₀/|z − w|)^{d + 1 + βq}`, `K < ∞`
independent of `f` (one scale from `lintegral_coneIncrement_rpow_le`, then the sum over the
scales). -/
theorem exists_tsum_lintegral_coneIncrement_le {U : Set (Vec d)} (hUo : IsOpen U)
    {x₀ : Vec d} {ρ : ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀ρ : t₀ ≤ ρ / 4) (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤)
    {C : ℝ} (hC : ∀ (z : Vec d) (r : ℝ), 0 ≤ r →
      μH[(d : ℝ) - 1] (frontier U ∩ cube z r) ≤ ENNReal.ofReal C * ENNReal.ofReal r ^ (d - 1))
    (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : Vec d → ℝ, Continuous f →
      ∑' j, ((2 : ℝ≥0∞) ^ (β * q)) ^ j * ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4),
          coneIncrement Q i L t₀ f x j ^ q ∂μH[(d : ℝ) - 1] ≤
        K * ∫⁻ z in U, ∫⁻ w in U, ‖f z - f w‖ₑ ^ q *
          ENNReal.ofReal (5 * t₀ / dist z w) ^ ((d : ℝ) + 1 + β * q) := by
  set n := d - 1 with hn
  have hnR : (n : ℝ) = (d : ℝ) - 1 := by rw [hn, Nat.cast_sub hd, Nat.cast_one]
  have hq0 : 0 < q := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set r := (d : ℝ) + 1 + β * q with hr
  have hr0 : 0 < r := by have := mul_pos hβ hq0; linarith
  set κ := coneRatio d L with hκ
  have hκ0 : 0 < κ := coneRatio_pos d L
  have h20 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hp : ∀ {x : ℝ} (e : ℝ), 0 < x → ENNReal.ofReal x ^ e ≠ ⊤ := fun e hx =>
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top
  set A₂ : ℝ≥0∞ := ENNReal.ofReal (κ / 2 * t₀) ^ (-(d : ℝ)) *
    (ENNReal.ofReal (κ * t₀) ^ (-(d : ℝ)) *
      (ENNReal.ofReal C * ENNReal.ofReal (2 * t₀) ^ (n : ℝ))) with hA₂
  set G : ℝ≥0∞ := (1 - ((2 : ℝ≥0∞) ^ r)⁻¹)⁻¹ with hG
  have hGt : G ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2
    (ENNReal.inv_lt_one.2 (ENNReal.one_lt_rpow (by norm_num) hr0))).ne'
  refine ⟨A₂ * G, ENNReal.mul_ne_top (ENNReal.mul_ne_top (hp _ (by positivity))
    (ENNReal.mul_ne_top (hp _ (by positivity)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (hp _ (by positivity))))) hGt, fun f hf => ?_⟩
  set g : Vec d × Vec d → ℝ≥0∞ := fun p => ‖f p.1 - f p.2‖ₑ ^ q with hg
  have hgm : Measurable g :=
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).measurable.enorm.pow_const q
  have hgd : ∀ z, g (z, z) = 0 := fun z => by
    simp [hg, ENNReal.zero_rpow_of_pos hq0]
  have hYle : ∀ j, ∫⁻ z in U, ∫⁻ w in U,
      {p : Vec d × Vec d | dist p.1 p.2 ≤ 3 * (t₀ * (2⁻¹ : ℝ) ^ j)}.indicator g (z, w) ≤
      ∫⁻ z in U, ∫⁻ w in U,
        {p : Vec d × Vec d | dist p.1 p.2 ≤ 5 * t₀ * (2⁻¹ : ℝ) ^ j}.indicator g (z, w) :=
    fun j => lintegral_mono fun z => lintegral_mono fun w =>
      indicator_le_indicator_of_subset (fun p hp' => by
        have : 0 < t₀ * (2⁻¹ : ℝ) ^ j := by positivity
        show dist p.1 p.2 ≤ 5 * t₀ * (2⁻¹ : ℝ) ^ j
        have h' : dist p.1 p.2 ≤ 3 * (t₀ * (2⁻¹ : ℝ) ^ j) := hp'
        nlinarith) (fun _ => bot_le) _
  calc _ ≤ ∑' j, A₂ * (((2 : ℝ≥0∞) ^ r) ^ j * ∫⁻ z in U, ∫⁻ w in U,
        {p : Vec d × Vec d | dist p.1 p.2 ≤ 5 * t₀ * (2⁻¹ : ℝ) ^ j}.indicator g (z, w)) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        have h5a := lintegral_coneIncrement_rpow_le hUo hQ hγ hch ht₀ ht₀ρ hfin j
          (M := ENNReal.ofReal C * ENNReal.ofReal (2 * (t₀ * (2⁻¹ : ℝ) ^ j)) ^ n)
          (fun z => hC z _ (by positivity)) hq hf
        calc _ ≤ ((2 : ℝ≥0∞) ^ (β * q)) ^ j *
              ((volume (cube (0 : Vec d) (κ * (t₀ * (2⁻¹ : ℝ) ^ (j + 1)))))⁻¹ *
              ((volume (cube (0 : Vec d) (κ * (t₀ * (2⁻¹ : ℝ) ^ j))))⁻¹ *
                ((ENNReal.ofReal C * ENNReal.ofReal (2 * (t₀ * (2⁻¹ : ℝ) ^ j)) ^ n) *
                  ∫⁻ z in U, ∫⁻ w in U, {p : Vec d × Vec d |
                    dist p.1 p.2 ≤ 3 * (t₀ * (2⁻¹ : ℝ) ^ j)}.indicator g (z, w)))) := by
              gcongr
          _ = A₂ * (((2 : ℝ≥0∞) ^ r) ^ j * ∫⁻ z in U, ∫⁻ w in U, {p : Vec d × Vec d |
                dist p.1 p.2 ≤ 3 * (t₀ * (2⁻¹ : ℝ) ^ j)}.indicator g (z, w)) := by
              rw [show κ * (t₀ * (2⁻¹ : ℝ) ^ (j + 1)) = κ / 2 * (t₀ * (2⁻¹ : ℝ) ^ j) by ring,
                inv_volume_cube_scale (by positivity) ht₀,
                inv_volume_cube_scale hκ0 ht₀,
                ← ENNReal.rpow_natCast (ENNReal.ofReal (2 * (t₀ * (2⁻¹ : ℝ) ^ j))) n,
                ofReal_mul_scale_rpow (by norm_num) ht₀,
                show r = β * q + -(-(d : ℝ)) + -(-(d : ℝ)) + -(n : ℝ) by rw [hr, hnR]; ring,
                ENNReal.rpow_add _ _ h20 h2t, ENNReal.rpow_add _ _ h20 h2t,
                ENNReal.rpow_add _ _ h20 h2t, mul_pow, mul_pow, mul_pow]
              ring
          _ ≤ _ := by gcongr A₂ * (_ * ?_); exact hYle j
    _ ≤ A₂ * (G * ∫⁻ z in U, ∫⁻ w in U, g (z, w) * ENNReal.ofReal (5 * t₀ / dist z w) ^ r) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact tsum_rpow_mul_lintegral_indicator_le (U := U) hgm hgd hr0
          (show 0 < 5 * t₀ by positivity)
    _ = _ := by ring

/-- **The middle terms on one chart.** With `s = d − 1 + βq` and `t_k = t₀ 2^{-k}`:
`∑_k t_{k+1}^{-s} ∫_Γ ∫_Γ 1_{|x − y| ≤ t_k} |(f)_{Q_k⁺(x)} − (f)_{Q_k⁺(y)}|^q
  ≤ K ∫_U ∫_U |f(z) − f(w)|^q (5 t₀/|z − w|)^{d + 1 + βq}`, `K < ∞` independent of `f` (one
scale from `lintegral_lintegral_setAverage_coneCube_sub_rpow_le`, then the sum over the
scales). -/
theorem exists_tsum_lintegral_lintegral_coneMean_sub_le {U : Set (Vec d)} (hUo : IsOpen U)
    {x₀ : Vec d} {ρ : ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀ρ : t₀ ≤ ρ / 4) (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤)
    {C : ℝ} (hC : ∀ (z : Vec d) (r : ℝ), 0 ≤ r →
      μH[(d : ℝ) - 1] (frontier U ∩ cube z r) ≤ ENNReal.ofReal C * ENNReal.ofReal r ^ (d - 1))
    (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : Vec d → ℝ, Continuous f →
      ∑' k, ENNReal.ofReal (t₀ * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-((d : ℝ) - 1 + β * q)) *
        ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), ∫⁻ y in frontier U ∩ Metric.ball x₀ (ρ / 4),
          {p : Vec d × Vec d | dist p.1 p.2 ≤ t₀ * (2⁻¹ : ℝ) ^ k}.indicator
            (fun p => ‖coneMean Q i L t₀ f p.1 k - coneMean Q i L t₀ f p.2 k‖ₑ ^ q) (x, y)
            ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] ≤
        K * ∫⁻ z in U, ∫⁻ w in U, ‖f z - f w‖ₑ ^ q *
          ENNReal.ofReal (5 * t₀ / dist z w) ^ ((d : ℝ) + 1 + β * q) := by
  set Γ := frontier U ∩ Metric.ball x₀ (ρ / 4) with hΓ
  set n := d - 1 with hn
  have hnR : (n : ℝ) = (d : ℝ) - 1 := by rw [hn, Nat.cast_sub hd, Nat.cast_one]
  have hq0 : 0 < q := by linarith
  set s := (d : ℝ) - 1 + β * q with hs
  set r := (d : ℝ) + 1 + β * q with hr
  have hr0 : 0 < r := by have := mul_pos hβ hq0; linarith
  set κ := coneRatio d L with hκ
  have hκ0 : 0 < κ := coneRatio_pos d L
  have h20 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hp : ∀ {x : ℝ} (e : ℝ), 0 < x → ENNReal.ofReal x ^ e ≠ ⊤ := fun e hx =>
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top
  set M₄ : ℝ≥0∞ := ENNReal.ofReal C * ENNReal.ofReal (4 * t₀) ^ (n : ℝ) with hM₄
  set A₃ : ℝ≥0∞ := ENNReal.ofReal (2⁻¹ * t₀) ^ (-s) * (ENNReal.ofReal (κ * t₀) ^ (-(d : ℝ)) *
    (ENNReal.ofReal (κ * t₀) ^ (-(d : ℝ)) * (M₄ * M₄))) with hA₃
  set G : ℝ≥0∞ := (1 - ((2 : ℝ≥0∞) ^ r)⁻¹)⁻¹ with hG
  have hM₄t : M₄ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp _ (by positivity))
  have hGt : G ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2
    (ENNReal.inv_lt_one.2 (ENNReal.one_lt_rpow (by norm_num) hr0))).ne'
  refine ⟨A₃ * G, ENNReal.mul_ne_top (ENNReal.mul_ne_top (hp _ (by positivity))
    (ENNReal.mul_ne_top (hp _ (by positivity)) (ENNReal.mul_ne_top (hp _ (by positivity))
      (ENNReal.mul_ne_top hM₄t hM₄t)))) hGt, fun f hf => ?_⟩
  set g : Vec d × Vec d → ℝ≥0∞ := fun p => ‖f p.1 - f p.2‖ₑ ^ q with hg
  have hgm : Measurable g :=
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).measurable.enorm.pow_const q
  have hgd : ∀ z, g (z, z) = 0 := fun z => by
    simp [hg, ENNReal.zero_rpow_of_pos hq0]
  set Y : ℝ → ℕ → ℝ≥0∞ := fun a j => ∫⁻ z in U, ∫⁻ w in U,
    {p : Vec d × Vec d | dist p.1 p.2 ≤ a * (t₀ * (2⁻¹ : ℝ) ^ j)}.indicator g (z, w) with hY
  have hYle : ∀ a j, a ≤ 5 → Y a j ≤ ∫⁻ z in U, ∫⁻ w in U,
      {p : Vec d × Vec d | dist p.1 p.2 ≤ 5 * t₀ * (2⁻¹ : ℝ) ^ j}.indicator g (z, w) :=
    fun a j ha => lintegral_mono fun z => lintegral_mono fun w =>
      indicator_le_indicator_of_subset (fun p hp' => by
        have : 0 < t₀ * (2⁻¹ : ℝ) ^ j := by positivity
        show dist p.1 p.2 ≤ 5 * t₀ * (2⁻¹ : ℝ) ^ j
        have h' : dist p.1 p.2 ≤ a * (t₀ * (2⁻¹ : ℝ) ^ j) := hp'
        nlinarith) (fun _ => bot_le) _
  have hscale := tsum_rpow_mul_lintegral_indicator_le (U := U) hgm hgd hr0
    (show 0 < 5 * t₀ by positivity)
  calc _ ≤ ∑' k, A₃ * (((2 : ℝ≥0∞) ^ r) ^ k * ∫⁻ z in U, ∫⁻ w in U,
        {p : Vec d × Vec d | dist p.1 p.2 ≤ 5 * t₀ * (2⁻¹ : ℝ) ^ k}.indicator g (z, w)) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have htk : 0 < t₀ * (2⁻¹ : ℝ) ^ k := by positivity
        have htkρ : t₀ * (2⁻¹ : ℝ) ^ k ≤ ρ / 4 := le_trans (mul_le_of_le_one_right ht₀.le
          (pow_le_one₀ (by norm_num) (by norm_num))) ht₀ρ
        have h5b := lintegral_lintegral_setAverage_coneCube_sub_rpow_le hUo hQ hγ hch htk htkρ
          hfin (M := ENNReal.ofReal C * ENNReal.ofReal (4 * (t₀ * (2⁻¹ : ℝ) ^ k)) ^ n)
          (fun z => hC z _ (by positivity)) hq hf
        calc _ ≤ ENNReal.ofReal (t₀ * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-s) *
              ((volume (cube (0 : Vec d) (κ * (t₀ * (2⁻¹ : ℝ) ^ k))))⁻¹ *
              ((volume (cube (0 : Vec d) (κ * (t₀ * (2⁻¹ : ℝ) ^ k))))⁻¹ *
                ((ENNReal.ofReal C * ENNReal.ofReal (4 * (t₀ * (2⁻¹ : ℝ) ^ k)) ^ n) *
                  (ENNReal.ofReal C * ENNReal.ofReal (4 * (t₀ * (2⁻¹ : ℝ) ^ k)) ^ n) *
                  Y 5 k))) := by gcongr; exact h5b
          _ = A₃ * (((2 : ℝ≥0∞) ^ r) ^ k * Y 5 k) := by
              rw [show t₀ * (2⁻¹ : ℝ) ^ (k + 1) = 2⁻¹ * (t₀ * (2⁻¹ : ℝ) ^ k) by ring,
                ofReal_mul_scale_rpow (by norm_num) ht₀, inv_volume_cube_scale hκ0 ht₀,
                ← ENNReal.rpow_natCast (ENNReal.ofReal (4 * (t₀ * (2⁻¹ : ℝ) ^ k))) n,
                ofReal_mul_scale_rpow (by norm_num) ht₀,
                show r = -(-s) + -(-(d : ℝ)) + -(-(d : ℝ)) + -(n : ℝ) + -(n : ℝ) by
                  rw [hr, hs, hnR]; ring,
                ENNReal.rpow_add _ _ h20 h2t, ENNReal.rpow_add _ _ h20 h2t,
                ENNReal.rpow_add _ _ h20 h2t, ENNReal.rpow_add _ _ h20 h2t,
                mul_pow, mul_pow, mul_pow, mul_pow]
              ring
          _ ≤ _ := by gcongr; exact hYle 5 k le_rfl
    _ ≤ A₃ * (G * ∫⁻ z in U, ∫⁻ w in U, g (z, w) * ENNReal.ofReal (5 * t₀ / dist z w) ^ r) := by
        rw [ENNReal.tsum_mul_left]
        gcongr
    _ = _ := by ring

/-- **Near pairs on one chart, generic right side.** Let `P` be a class of admissible functions,
all continuous, and `Y f ∈ [0, ∞]` any quantity. With `b = 2^{βq}` and `s = d − 1 + βq`, assume
the increments and the middle terms are bounded by `Y`:
`∑_j b^j ∫_Γ (a_j⁺)^q ≤ K₂ Y f` and
`∑_k t_{k+1}^{-s} ∫_Γ ∫_Γ 1_{|x − y| ≤ t_k} |(f)_{Q_k⁺(x)} − (f)_{Q_k⁺(y)}|^q ≤ K₃ Y f`.
Then, on `Γ = ∂U ∩ B_{ρ/4}(x₀)`,
`∫_Γ ∫_Γ 1_{|x − y| < t₀} |f(x) − f(y)|^q |x − y|^{-s} ≤ K Y f` with `K < ∞` independent of
`f` (the dyadic shells, then Hardy with `b` for the increments). -/
theorem exists_lintegral_lintegral_near_chart_le_of {U : Set (Vec d)} {x₀ : Vec d} {ρ : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d)
    (L : ℝ≥0) {t₀ : ℝ} (ht₀ : 0 < t₀) (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤)
    {C : ℝ} (hC : ∀ (z : Vec d) (r : ℝ), 0 ≤ r →
      μH[(d : ℝ) - 1] (frontier U ∩ cube z r) ≤ ENNReal.ofReal C * ENNReal.ofReal r ^ (d - 1))
    (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β)
    {X : Type*} (F : X → Vec d → ℝ) {P : X → Prop}
    (hP : ∀ u, P u → Continuous (F u)) (Y : X → ℝ≥0∞)
    {K₂ : ℝ≥0∞} (hK₂ : K₂ ≠ ⊤)
    (hK₂f : ∀ u, P u → ∑' j, ((2 : ℝ≥0∞) ^ (β * q)) ^ j *
      ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), coneIncrement Q i L t₀ (F u) x j ^ q
        ∂μH[(d : ℝ) - 1] ≤ K₂ * Y u)
    {K₃ : ℝ≥0∞} (hK₃ : K₃ ≠ ⊤)
    (hK₃f : ∀ u, P u → ∑' k,
      ENNReal.ofReal (t₀ * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-((d : ℝ) - 1 + β * q)) *
        ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), ∫⁻ y in frontier U ∩ Metric.ball x₀ (ρ / 4),
          {p : Vec d × Vec d | dist p.1 p.2 ≤ t₀ * (2⁻¹ : ℝ) ^ k}.indicator
            (fun p => ‖coneMean Q i L t₀ (F u) p.1 k - coneMean Q i L t₀ (F u) p.2 k‖ₑ ^ q) (x, y)
            ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] ≤ K₃ * Y u) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ u : X, P u →
      ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), ∫⁻ y in frontier U ∩ Metric.ball x₀ (ρ / 4),
          {p : Vec d × Vec d | dist p.1 p.2 < t₀}.indicator (fun p => ‖F u p.1 - F u p.2‖ₑ ^ q *
            ENNReal.ofReal (dist p.1 p.2) ^ (-((d : ℝ) - 1 + β * q))) (x, y)
          ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] ≤ K * Y u := by
  set Γ := frontier U ∩ Metric.ball x₀ (ρ / 4) with hΓ
  have hΓm : MeasurableSet Γ :=
    isClosed_frontier.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hΓfin : μH[(d : ℝ) - 1] Γ ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
  set n := d - 1 with hn
  have hnR : (n : ℝ) = (d : ℝ) - 1 := by rw [hn, Nat.cast_sub hd, Nat.cast_one]
  have hq0 : 0 < q := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set s := (d : ℝ) - 1 + β * q with hs
  have hs0 : 0 ≤ s := by have := mul_pos hβ hq0; linarith
  have hb1 : 1 < (2 : ℝ≥0∞) ^ (β * q) := ENNReal.one_lt_rpow (by norm_num) (mul_pos hβ hq0)
  have hbt : (2 : ℝ≥0∞) ^ (β * q) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (mul_pos hβ hq0).le (by norm_num)
  have h20 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hp : ∀ {x : ℝ} (e : ℝ), 0 < x → ENNReal.ofReal x ^ e ≠ ⊤ := fun e hx =>
    ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.2 hx).ne' ENNReal.ofReal_ne_top
  set M₄ : ℝ≥0∞ := ENNReal.ofReal C * ENNReal.ofReal (4 * t₀) ^ (n : ℝ) with hM₄
  set A₁ : ℝ≥0∞ := ENNReal.ofReal (2⁻¹ * t₀) ^ (-s) * M₄ with hA₁
  set H := traceHardyConst ((2 : ℝ≥0∞) ^ (β * q)) q with hH
  set E : ℝ≥0∞ := 2 ^ (q - 1) * 2 ^ (q - 1) with hE
  have hM₄t : M₄ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hp _ (by positivity))
  have hEt : E ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) h2t)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) h2t)
  refine ⟨E * (2 * (A₁ * (H * K₂)) + K₃), ENNReal.mul_ne_top hEt (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top h2t (ENNReal.mul_ne_top (ENNReal.mul_ne_top (hp _ (by positivity)) hM₄t)
      (ENNReal.mul_ne_top (traceHardyConst_ne_top hb1 hq0) hK₂)), hK₃⟩), fun u hu => ?_⟩
  let f := F u
  have hf : Continuous f := hP u hu
  -- the dyadic shells
  have h0 := lintegral_lintegral_near_le hΓm hΓfin hQ i L ht₀ hs0
    (M' := fun k => ENNReal.ofReal C * ENNReal.ofReal (4 * (t₀ * (2⁻¹ : ℝ) ^ k)) ^ n)
    (fun k z => (measure_mono (inter_subset_inter_left _ inter_subset_left)).trans
      (hC z _ (by positivity))) hq hf
  -- part A: Hardy, then the increments by `hK₂f`
  have hA : ∑' k, ENNReal.ofReal (t₀ * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-s) *
      (ENNReal.ofReal C * ENNReal.ofReal (4 * (t₀ * (2⁻¹ : ℝ) ^ k)) ^ n) *
        ∫⁻ x in Γ, (∑' j, coneIncrement Q i L t₀ f x (k + j)) ^ q ∂μH[(d : ℝ) - 1] ≤
      A₁ * (H * (K₂ * Y u)) := by
    have hc1 : ∀ k, ENNReal.ofReal (t₀ * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-s) *
        (ENNReal.ofReal C * ENNReal.ofReal (4 * (t₀ * (2⁻¹ : ℝ) ^ k)) ^ n) =
          A₁ * ((2 : ℝ≥0∞) ^ (β * q)) ^ k := fun k => by
      rw [show t₀ * (2⁻¹ : ℝ) ^ (k + 1) = 2⁻¹ * (t₀ * (2⁻¹ : ℝ) ^ k) by ring,
        ofReal_mul_scale_rpow (by norm_num) ht₀,
        ← ENNReal.rpow_natCast (ENNReal.ofReal (4 * (t₀ * (2⁻¹ : ℝ) ^ k))) n,
        ofReal_mul_scale_rpow (by norm_num) ht₀,
        show β * q = -(-s) + -(n : ℝ) by rw [hs, hnR]; ring, ENNReal.rpow_add _ _ h20 h2t, mul_pow]
      ring
    calc _ = A₁ * ∑' k, ((2 : ℝ≥0∞) ^ (β * q)) ^ k *
          ∫⁻ x in Γ, (∑' j, coneIncrement Q i L t₀ f x (k + j)) ^ q ∂μH[(d : ℝ) - 1] := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun k => by rw [hc1]; ring
      _ ≤ A₁ * (H * ∑' j, ((2 : ℝ≥0∞) ^ (β * q)) ^ j *
          ∫⁻ x in Γ, coneIncrement Q i L t₀ f x j ^ q ∂μH[(d : ℝ) - 1]) := by
          gcongr
          exact tsum_mul_lintegral_tsum_rpow_le _
            (fun j => measurable_coneIncrement Q i L t₀ hf j) hq hb1 hbt
      _ ≤ A₁ * (H * (K₂ * Y u)) := by
          gcongr A₁ * (H * ?_)
          exact hK₂f u hu
  -- part B: the middle terms, by `hK₃f`
  have hB := hK₃f u hu
  calc _ ≤ _ := h0
    _ = E * (2 * ∑' k, ENNReal.ofReal (t₀ * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-s) *
          (ENNReal.ofReal C * ENNReal.ofReal (4 * (t₀ * (2⁻¹ : ℝ) ^ k)) ^ n) *
          ∫⁻ x in Γ, (∑' j, coneIncrement Q i L t₀ f x (k + j)) ^ q ∂μH[(d : ℝ) - 1] +
        ∑' k, ENNReal.ofReal (t₀ * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-s) *
          ∫⁻ x in Γ, ∫⁻ y in Γ, {p : Vec d × Vec d | dist p.1 p.2 ≤ t₀ * (2⁻¹ : ℝ) ^ k}.indicator
            (fun p => ‖coneMean Q i L t₀ f p.1 k - coneMean Q i L t₀ f p.2 k‖ₑ ^ q) (x, y)
            ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1]) := by
        congr 1
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
        exact tsum_congr fun k => by ring
    _ ≤ E * (2 * (A₁ * (H * (K₂ * Y u))) + K₃ * Y u) := by
        gcongr
    _ = _ := by ring

/-- **Near pairs on one chart, `α < 1`.** See the module docstring. -/
theorem exists_lintegral_lintegral_near_chart_le {U : Set (Vec d)} (hUo : IsOpen U)
    {x₀ : Vec d} {ρ : ℝ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀ρ : t₀ ≤ ρ / 4) (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤)
    {C : ℝ} (hC : ∀ (z : Vec d) (r : ℝ), 0 ≤ r →
      μH[(d : ℝ) - 1] (frontier U ∩ cube z r) ≤ ENNReal.ofReal C * ENNReal.ofReal r ^ (d - 1))
    (hd : 1 ≤ d) {q : ℝ} (hq : 1 ≤ q) {β : ℝ} (hβ : 0 < β) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : Vec d → ℝ, Continuous f →
      ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), ∫⁻ y in frontier U ∩ Metric.ball x₀ (ρ / 4),
          {p : Vec d × Vec d | dist p.1 p.2 < t₀}.indicator (fun p => ‖f p.1 - f p.2‖ₑ ^ q *
            ENNReal.ofReal (dist p.1 p.2) ^ (-((d : ℝ) - 1 + β * q))) (x, y)
          ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] ≤
        K * ∫⁻ z in U, ∫⁻ w in U, ‖f z - f w‖ₑ ^ q *
          ENNReal.ofReal (5 * t₀ / dist z w) ^ ((d : ℝ) + 1 + β * q) := by
  obtain ⟨K₂, hK₂, hK₂f⟩ :=
    exists_tsum_lintegral_coneIncrement_le hUo hQ hγ hch ht₀ ht₀ρ hfin hC hd hq hβ
  obtain ⟨K₃, hK₃, hK₃f⟩ :=
    exists_tsum_lintegral_lintegral_coneMean_sub_le hUo hQ hγ hch ht₀ ht₀ρ hfin hC hd hq hβ
  exact exists_lintegral_lintegral_near_chart_le_of hQ i L ht₀ hfin hC hd hq hβ
    id (P := Continuous) (fun _ hf => hf)
    (fun f => ∫⁻ z in U, ∫⁻ w in U, ‖f z - f w‖ₑ ^ q *
      ENNReal.ofReal (5 * t₀ / dist z w) ^ ((d : ℝ) + 1 + β * q)) hK₂ hK₂f hK₃ hK₃f

end QSH
