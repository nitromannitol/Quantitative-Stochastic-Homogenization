import QuantitativeStochasticHomogenization.AppB.FracNearIncrements
import QuantitativeStochasticHomogenization.Ch06.Sec02.FracPoincare

/-!
# Remark B.12, α-uniform `L^{p*}` part: the two-set lemma

No printed proof: p. 469 (Remark B.12) cites [96, Sect. 10.2.3]. The proof is
reconstructed and not compared with [96]; its Lemma 3 is the two-set lemma.
For `0 ≤ w ≤ 1`: `F = {w = 1}`, `G = {w > 0}`, `θ = αp/d`; the lemma is
`|F| |G|^{−θ} ≤ C_W α(1−α) J(w)`.

* (a) Near part: the ball average `w_ρ ≤ 1/2` on `|B_ρ| = 2|G|`, Jensen, Tonelli, and Lemma 1
  with (1a) (the factor `1 − α`).
* (b) Far part: `Φ_w(h) ≥ |F \ (G − h)|`, Tonelli and Markov for the bad shifts `X`, the bathtub
  step `∫_{B_ρᶜ} k ≤ ∫_{Xᶜ} k`, and Lemma 2 in polar form at `σ = αp` (the factor `α`).
* (c) The combination of (a) and (b), written without division.

Reading choices:
* R3. Lemma 3 assumes `α * p ≤ d` (the route's `θ ∈ (0, 1)`, used only through `θ ≤ 1`).
* R4. `twoSetConst d p = C_W = 2 max(A₁, A₂)`, a function of `(d, p)` only; `A₂` is the constant
  given by Lemma 2 in polar form (`d ω_d ρ^{−σ}/σ`).
* R5. In Lemma 3 (b) the bound `k ≥ ρ^{−d−αp}` on `B_ρ` is used a.e. (it fails at `h = 0`);
  the bathtub lemma takes it a.e.
* R7. Lemma 3 (c) is written without division: `a ≤ A(1−α)J`, `a ≤ AαJ` give `a ≤ 2Aα(1−α)J`.
* R8. `F = {w = 1}`, `G = {w > 0}`, `G − h = {x | x + h ∈ G}`; the ball is `QSH.ball 0 ρ`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Constants -/

/-- `A₁ = 2^{p+1} p ω_d^{−1} max(1, 2/ω_d)` (near part). -/
def twoSetNearConst (d : ℕ) (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (p + 1) * p / unitBallVolume d * max 1 (2 / unitBallVolume d)

/-- `A₂ = 2p (d ω_d)^{−1} max(1, 2/ω_d)` (far part; Lemma 2 in polar form). -/
def twoSetFarConst (d : ℕ) (p : ℝ) : ℝ :=
  2 * p / (d * unitBallVolume d) * max 1 (2 / unitBallVolume d)

/-- `C_W = 2 max(A₁, A₂)`. -/
def twoSetConst (d : ℕ) (p : ℝ) : ℝ := 2 * max (twoSetNearConst d p) (twoSetFarConst d p)

/-! ## Helpers -/

private theorem rpow_le_max_one_fts {x θ : ℝ} (hx : 0 ≤ x) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    x ^ θ ≤ max 1 x := by
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_one hx h hθ).trans (le_max_left _ _)
  · calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h hθ1
      _ = x := Real.rpow_one x
      _ ≤ _ := le_max_right _ _

/-- The last step of (a) and (b): from `a ≤ X J` and `X g^{−θ} ≤ Y`, `a g^{−θ} ≤ Y J`. -/
private theorem mul_rpow_neg_le_fts {a J : ℝ≥0∞} {g θ X Y : ℝ} (hg : 0 < g)
    (ha : a ≤ ENNReal.ofReal X * J) (hXY : X * g ^ (-θ) ≤ Y) :
    a * ENNReal.ofReal g ^ (-θ) ≤ ENNReal.ofReal Y * J := by
  rw [ENNReal.ofReal_rpow_of_pos hg]
  calc a * ENNReal.ofReal (g ^ (-θ)) ≤ ENNReal.ofReal X * J * ENNReal.ofReal (g ^ (-θ)) := by
        gcongr
    _ = ENNReal.ofReal (X * g ^ (-θ)) * J := by
        rw [ENNReal.ofReal_mul' (Real.rpow_nonneg hg.le _)]
        ring
    _ ≤ _ := by gcongr

/-! ## Lemma 3 (a): the near part -/

/-- The radius: `|B_ρ| = 2V`, and `ρ^s = (2V/ω_d)^{s/d}`. -/
theorem exists_radius_volume_ball_eq :
    1 ≤ d → ∀ V : ℝ≥0∞, 0 < V → V ≠ ⊤ → ∃ ρ : ℝ, 0 < ρ ∧
      volume (ball (0 : Vec d) ρ) = 2 * V ∧
      ∀ s : ℝ, ρ ^ s = (2 * V.toReal / unitBallVolume d) ^ (s / d) := by
  intro hd V hV hVt
  have hω : 0 < unitBallVolume d := volume_unitBall_toReal_pos
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set q : ℝ := 2 * V.toReal / unitBallVolume d with hq
  have hq0 : 0 < q := div_pos (mul_pos two_pos (ENNReal.toReal_pos hV.ne' hVt)) hω
  refine ⟨q ^ (1 / (d : ℝ)), Real.rpow_pos_of_pos hq0 _, ?_, fun s => ?_⟩
  · have hρ := Real.rpow_pos_of_pos hq0 (1 / (d : ℝ))
    have hpow : (q ^ (1 / (d : ℝ))) ^ d = q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, one_div_mul_cancel hd0, Real.rpow_one]
    rw [ball_eq_euclideanBall _ hρ, PDE.volume_euclideanBall_eq_unit_mul_of_pos _ hρ,
      ← ball_eq_euclideanBall _ one_pos, volume_ball_zero_one_eq_unitBallVolume, hpow,
      ← ENNReal.ofReal_mul hq0.le, hq, div_mul_cancel₀ _ hω.ne', ENNReal.ofReal_mul two_pos.le,
      ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hVt]
  · rw [← Real.rpow_mul hq0.le, one_div_mul_eq_div]

/-- (a) The ball average is at most `1/2`: `w_ρ(x) ≤ |B_ρ|^{−1}|G| = 1/2`. -/
theorem ballAverage_le_half :
    ∀ w : Vec d → ℝ, Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) → ∀ ρ : ℝ, 0 < ρ →
      volume (ball (0 : Vec d) ρ) = 2 * volume {x | 0 < w x} → ∀ x : Vec d,
        ⨍ h in ball (0 : Vec d) ρ, w (x + h) ≤ 1 / 2 := by
  intro w hw h0 h1 ρ hρ hB x
  set G := {x | 0 < w x} with hGdef
  have hGt : volume G ≠ ⊤ := fun h =>
    volume_ball_ne_top' (0 : Vec d) ρ (by rw [hB, h, ENNReal.mul_top two_ne_zero])
  have hG0 : volume G ≠ 0 := fun h =>
    volume_ball_ne_zero' (0 : Vec d) hρ (by rw [hB, h, mul_zero])
  have hlin : ∫⁻ h in ball (0 : Vec d) ρ, ENNReal.ofReal (w (x + h)) ≤ volume G := by
    calc ∫⁻ h in ball (0 : Vec d) ρ, ENNReal.ofReal (w (x + h))
        ≤ ∫⁻ h, G.indicator 1 (x + h) := by
          refine setLIntegral_le_lintegral _ _ |>.trans (lintegral_mono fun h => ?_)
          by_cases hp : 0 < w (x + h)
          · rw [indicator_of_mem (show x + h ∈ G from hp), Pi.one_apply, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (h1 _)
          · rw [le_antisymm (not_lt.1 hp) (h0 _), ENNReal.ofReal_zero]
            exact zero_le
      _ = volume G := by
          rw [lintegral_add_left_eq_self (fun y => G.indicator 1 y) x,
            lintegral_indicator_one (measurableSet_lt measurable_const hw)]
  have hBr : volume.real (ball (0 : Vec d) ρ) = 2 * (volume G).toReal := by
    rw [measureReal_def, hB, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  have hg : 0 < (volume G).toReal := ENNReal.toReal_pos hG0 hGt
  rw [setAverage_eq, smul_eq_mul, hBr, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun h => h0 _)
    (hw.comp (measurable_const_add x)).aestronglyMeasurable]
  calc (2 * (volume G).toReal)⁻¹ * (∫⁻ h in ball (0 : Vec d) ρ, ENNReal.ofReal (w (x + h))).toReal
      ≤ (2 * (volume G).toReal)⁻¹ * (volume G).toReal := by
        gcongr
    _ = 1 / 2 := by field_simp

/-- (a) Jensen: `|w(x) − w_ρ(x)|^p ≤ |B_ρ|^{−1} ∫_{B_ρ} |Δ_h w(x)|^p dh`. -/
theorem enorm_sub_ballAverage_rpow_le :
    ∀ p : ℝ, 1 ≤ p → ∀ w : Vec d → ℝ, Measurable w → (∀ x, |w x| ≤ 1) → ∀ ρ : ℝ, 0 < ρ →
      ∀ x : Vec d,
        ‖w x - ⨍ h in ball (0 : Vec d) ρ, w (x + h)‖ₑ ^ p ≤
          (volume (ball (0 : Vec d) ρ))⁻¹ * ∫⁻ h in ball (0 : Vec d) ρ, ‖w (x + h) - w x‖ₑ ^ p := by
  intro p hp w hw hb ρ hρ x
  have hp0 : 0 < p := by linarith
  set B := ball (0 : Vec d) ρ
  have : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_ball_lt_top _ _⟩
  have hgm : Measurable fun h => w (x + h) := hw.comp (measurable_const_add x)
  have hint : IntegrableOn (fun h => w (x + h)) B :=
    Integrable.of_bound hgm.aestronglyMeasurable 1
      (ae_of_all _ fun h => by rw [Real.norm_eq_abs]; exact hb _)
  have hpe : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hJ := enorm_sub_setAverage_le (volume_ball_ne_zero' 0 hρ) (volume_ball_ne_top' 0 ρ) hpe
    hint (w x)
  rw [ENNReal.toReal_ofReal hp0.le, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (by simpa using hp0) ENNReal.ofReal_ne_top
    (hgm.const_sub (w x)).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hJ
  calc ‖w x - ⨍ h in B, w (x + h)‖ₑ ^ p
      ≤ ((volume B)⁻¹ ^ (1 / p) * (∫⁻ h in B, ‖w x - w (x + h)‖ₑ ^ p) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hJ hp0.le
    _ = (volume B)⁻¹ * ∫⁻ h in B, ‖w (x + h) - w x‖ₑ ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one]
        simp_rw [enorm_sub_rev (w x)]

/-- (a) Integrated over `F`: `|F| ≤ 2^p |B_ρ|^{−1} ∫_{B_ρ} Φ_w`. -/
theorem volume_le_lintegral_ball_incrementEnergy :
    ∀ p : ℝ, 1 ≤ p → ∀ w : Vec d → ℝ, Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) →
      ∀ ρ : ℝ, 0 < ρ → volume (ball (0 : Vec d) ρ) = 2 * volume {x | 0 < w x} →
        volume {x | w x = 1} ≤
          (2 : ℝ≥0∞) ^ p * (volume (ball (0 : Vec d) ρ))⁻¹ *
            ∫⁻ h in ball (0 : Vec d) ρ, incrementEnergy p w h := by
  intro p hp w hw h0 h1 ρ hρ hB
  have hp0 : 0 ≤ p := by linarith
  set B := ball (0 : Vec d) ρ
  set f : Vec d → Vec d → ℝ≥0∞ := fun x h => ‖w (x + h) - w x‖ₑ ^ p with hf
  have hfm : Measurable (Function.uncurry f) :=
    ((hw.comp (measurable_fst.add measurable_snd)).sub (hw.comp measurable_fst)).enorm.pow_const p
  have hc : (2 : ℝ≥0∞) ^ p * (volume B)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0 ENNReal.ofNat_ne_top)
      (ENNReal.inv_ne_top.2 (volume_ball_ne_zero' 0 hρ))
  have hpt : ∀ x, {x | w x = 1}.indicator 1 x ≤
      (2 : ℝ≥0∞) ^ p * (volume B)⁻¹ * ∫⁻ h in B, f x h := by
    intro x
    by_cases hx : x ∈ {x | w x = 1}
    · rw [indicator_of_mem hx, Pi.one_apply]
      have hx1 : w x = 1 := hx
      have hav := ballAverage_le_half w hw h0 h1 ρ hρ hB x
      have hge : (2 : ℝ≥0∞)⁻¹ ≤ ‖w x - ⨍ h in B, w (x + h)‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos
          two_pos]
        exact ENNReal.ofReal_le_ofReal (by rw [hx1]; exact le_abs.2 (Or.inl (by linarith)))
      calc (1 : ℝ≥0∞) = (2 : ℝ≥0∞) ^ p * (2 : ℝ≥0∞)⁻¹ ^ p := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.mul_inv_cancel two_ne_zero
              ENNReal.ofNat_ne_top, ENNReal.one_rpow]
        _ ≤ (2 : ℝ≥0∞) ^ p * ‖w x - ⨍ h in B, w (x + h)‖ₑ ^ p := by gcongr
        _ ≤ (2 : ℝ≥0∞) ^ p * ((volume B)⁻¹ * ∫⁻ h in B, f x h) := by
            gcongr
            exact enorm_sub_ballAverage_rpow_le p hp w hw
              (fun y => abs_le.2 ⟨by linarith [h0 y], h1 y⟩) ρ hρ x
        _ = _ := by rw [mul_assoc]
    · rw [indicator_of_notMem hx]
      exact zero_le
  calc volume {x | w x = 1} = ∫⁻ x, {x | w x = 1}.indicator 1 x :=
        (lintegral_indicator_one (measurableSet_eq_fun hw measurable_const)).symm
    _ ≤ ∫⁻ x, (2 : ℝ≥0∞) ^ p * (volume B)⁻¹ * ∫⁻ h in B, f x h := lintegral_mono hpt
    _ = (2 : ℝ≥0∞) ^ p * (volume B)⁻¹ * ∫⁻ x, ∫⁻ h in B, f x h := lintegral_const_mul' _ _ hc
    _ = _ := by
        rw [lintegral_lintegral_swap (hfm.aemeasurable)]
        rfl

/-- Common to (a) and (b): `g = |G| > 0`, the radius `ρ` with `|B_ρ| = 2|G|`, and
`ρ^{αp} g^{−θ} = (2/ω_d)^θ ≤ max(1, 2/ω_d)` (`θ ≤ 1`). -/
private theorem twoSet_radius_fts (hd : 1 ≤ d) {α p : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (hαp : α * p ≤ d) {w : Vec d → ℝ} (hF : 0 < volume {x | w x = 1})
    (hGt : volume {x | 0 < w x} ≠ ⊤) : ∃ g ρ : ℝ, 0 < g ∧ 0 < ρ ∧
      volume {x | 0 < w x} = ENNReal.ofReal g ∧
      volume (ball (0 : Vec d) ρ) = 2 * volume {x | 0 < w x} ∧
      ρ ^ (d : ℝ) = 2 * g / unitBallVolume d ∧
      ρ ^ (α * p) * g ^ (-(α * p / d)) ≤ max 1 (2 / unitBallVolume d) := by
  have hω : 0 < unitBallVolume d := volume_unitBall_toReal_pos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hG0 : 0 < volume {x | 0 < w x} := hF.trans_le
    (measure_mono fun x (hx : w x = 1) => show 0 < w x by rw [hx]; exact one_pos)
  have hg : 0 < (volume {x | 0 < w x}).toReal := ENNReal.toReal_pos hG0.ne' hGt
  obtain ⟨ρ, hρ, hB, hρs⟩ := exists_radius_volume_ball_eq hd _ hG0 hGt
  refine ⟨_, ρ, hg, hρ, (ENNReal.ofReal_toReal hGt).symm, hB, ?_, ?_⟩
  · rw [hρs, div_self (by linarith), Real.rpow_one]
  · rw [hρs, ← div_mul_eq_mul_div, Real.mul_rpow (by positivity) hg.le, mul_assoc,
      ← Real.rpow_add hg, add_neg_cancel, Real.rpow_zero, mul_one]
    exact rpow_le_max_one_fts (by positivity) (by positivity) ((div_le_one (by linarith)).2 hαp)

/-- **Lemma 3 (a)** near part: `|F| |G|^{−θ} ≤ A₁ (1 − α) J(w)`. -/
theorem twoSet_near :
    1 ≤ d → ∀ (α p : ℝ), 0 < α → α < 1 → 1 ≤ p → α * p ≤ d →
      ∀ w : Vec d → ℝ, Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) →
        0 < volume {x | w x = 1} → volume {x | 0 < w x} ≠ ⊤ →
          volume {x | w x = 1} * volume {x | 0 < w x} ^ (-(α * p / d)) ≤
            ENNReal.ofReal (twoSetNearConst d p * (1 - α)) * gagliardoIntegral α p univ w := by
  intro hd α p hα hα1 hp hαp w hw h0 h1 hF hGt
  have hp0 : 0 ≤ p := by linarith
  have hω : 0 < unitBallVolume d := volume_unitBall_toReal_pos
  obtain ⟨g, ρ, hg, hρ, hG, hB, hρd, hE⟩ := twoSet_radius_fts hd hα hp hαp hF hGt
  set J := gagliardoIntegral α p univ w
  have hJ : ∫⁻ h in ball (0 : Vec d) ρ, incrementEnergy p w h * incrementKernel d (α * p) h ≤
      J := by
    rw [show J = _ from gagliardoIntegral_univ_eq α p hp0 w hw]
    exact setLIntegral_le_lintegral _ _
  set X : ℝ := 2 ^ p * (2 * g)⁻¹ * (nearIncrementConst p * (1 - α) * ρ ^ ((d : ℝ) + α * p))
  have hX : volume {x | w x = 1} ≤ ENNReal.ofReal X * J := by
    calc volume {x | w x = 1}
        ≤ (2 : ℝ≥0∞) ^ p * (volume (ball (0 : Vec d) ρ))⁻¹ *
            ∫⁻ h in ball (0 : Vec d) ρ, incrementEnergy p w h :=
          volume_le_lintegral_ball_incrementEnergy p hp w hw h0 h1 ρ hρ hB
      _ ≤ (2 : ℝ≥0∞) ^ p * (volume (ball (0 : Vec d) ρ))⁻¹ *
            (ENNReal.ofReal (nearIncrementConst p * (1 - α) * ρ ^ ((d : ℝ) + α * p)) * J) := by
          gcongr
          exact (lintegral_ball_incrementEnergy_le hd α p hα hα1 hp w hw ρ hρ).trans
            (mul_le_mul' le_rfl hJ)
      _ = ENNReal.ofReal X * J := by
          rw [hB, hG, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul two_pos.le,
            ← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos two_pos,
            ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  rw [hG]
  refine mul_rpow_neg_le_fts hg hX ?_
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h1α : 0 ≤ 1 - α := by linarith
  have heq : X * g ^ (-(α * p / d)) = 2 ^ p * (2 * Real.log 2 * p) * (1 - α) /
      unitBallVolume d * (ρ ^ (α * p) * g ^ (-(α * p / d))) := by
    simp only [X, nearIncrementConst]
    rw [Real.rpow_add hρ, hρd]
    field_simp
  rw [heq, twoSetNearConst, Real.rpow_add_one two_ne_zero]
  calc _ ≤ 2 ^ p * (2 * 1 * p) * (1 - α) / unitBallVolume d * max 1 (2 / unitBallVolume d) := by
        gcongr
    _ = _ := by ring

/-! ## Lemma 3 (b): the far part -/

/-- (b) `|F \ (G − h)| ≤ Φ_w(h)`: `w(x + h) = 0` when `x + h ∉ G`. -/
theorem volume_sdiff_preimage_add_le_incrementEnergy :
    ∀ p : ℝ, 0 ≤ p → ∀ w : Vec d → ℝ, Measurable w → (∀ x, 0 ≤ w x) → ∀ h : Vec d,
      volume ({x | w x = 1} \ {x | 0 < w (x + h)}) ≤ incrementEnergy p w h := by
  intro p _ w hw h0 h
  have hS : MeasurableSet ({x | w x = 1} \ {x | 0 < w (x + h)}) :=
    (measurableSet_eq_fun hw measurable_const).diff
      (measurableSet_lt measurable_const (hw.comp (measurable_add_const h)))
  rw [← lintegral_indicator_one hS]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ {x | w x = 1} \ {x | 0 < w (x + h)}
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hx1 : w x = 1 := hx.1
    have hx0 : w (x + h) = 0 := le_antisymm (not_lt.1 hx.2) (h0 _)
    simp [hx1, hx0]
  · rw [indicator_of_notMem hx]
    exact zero_le

/-- (b) Tonelli and Markov in one lemma: `X = {h : |F ∩ (G − h)| > |F|/2}` is measurable and
`|X| ≤ 2|G|` (from `∫ |F ∩ (G − h)| dh = |F| |G|`). -/
theorem volume_badShifts_le :
    ∀ F G : Set (Vec d), MeasurableSet F → MeasurableSet G → volume F ≠ 0 → volume F ≠ ⊤ →
      MeasurableSet {h : Vec d | volume F / 2 < volume (F ∩ {x | x + h ∈ G})} ∧
        volume {h : Vec d | volume F / 2 < volume (F ∩ {x | x + h ∈ G})} ≤ 2 * volume G := by
  intro F G hF hG hF0 hFt
  set m : Vec d → ℝ≥0∞ := fun h => ∫⁻ x in F, G.indicator 1 (x + h) with hmdef
  have hm : ∀ h, volume (F ∩ {x | x + h ∈ G}) = m h := by
    intro h
    have hpre : MeasurableSet {x : Vec d | x + h ∈ G} := measurable_add_const h hG
    have : ∀ x, G.indicator (1 : Vec d → ℝ≥0∞) (x + h) = {x | x + h ∈ G}.indicator 1 x := by
      intro x
      by_cases hx : x + h ∈ G
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x | x + h ∈ G} from hx)]
        rfl
      · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ {x | x + h ∈ G} from hx)]
    simp only [hmdef, this]
    rw [lintegral_indicator_one hpre, Measure.restrict_apply hpre, inter_comm]
  have hfm : Measurable fun z : Vec d × Vec d => G.indicator (1 : Vec d → ℝ≥0∞) (z.1 + z.2) :=
    (measurable_one.indicator hG).comp (measurable_fst.add measurable_snd)
  have hmm : Measurable m := hfm.lintegral_prod_left'
  have hint : ∫⁻ h, m h = volume G * volume F := by
    have hsw : Measurable (Function.uncurry fun h x : Vec d =>
        G.indicator (1 : Vec d → ℝ≥0∞) (x + h)) :=
      (measurable_one.indicator hG).comp (measurable_snd.add measurable_fst)
    simp only [hmdef]
    rw [lintegral_lintegral_swap hsw.aemeasurable]
    calc ∫⁻ x in F, ∫⁻ h, G.indicator 1 (x + h) = ∫⁻ _ in F, volume G := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_add_left_eq_self (fun y => G.indicator (1 : Vec d → ℝ≥0∞) y) x,
            lintegral_indicator_one hG]
      _ = _ := setLIntegral_const _ _
  simp_rw [hm]
  refine ⟨measurableSet_lt measurable_const hmm, ?_⟩
  set a := volume F / 2
  have ha0 : a ≠ 0 := (ENNReal.div_pos_iff.2 ⟨hF0, ENNReal.ofNat_ne_top⟩).ne'
  have hat : a ≠ ⊤ := ENNReal.div_ne_top hFt two_ne_zero
  have hMk : a * volume {h | a < m h} ≤ a * (2 * volume G) := by
    calc a * volume {h | a < m h} ≤ a * volume {h | a ≤ m h} :=
          mul_le_mul' le_rfl (measure_mono fun h (hh : a < m h) => hh.le)
      _ ≤ ∫⁻ h, m h := mul_meas_ge_le_lintegral₀ hmm.aemeasurable a
      _ = a * (2 * volume G) := by
          rw [hint, ← mul_assoc, ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            mul_comm]
  calc volume {h | a < m h} = a⁻¹ * (a * volume {h | a < m h}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]
    _ ≤ a⁻¹ * (a * (2 * volume G)) := mul_le_mul' le_rfl hMk
    _ = 2 * volume G := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul]

/-- (b) Bathtub: if `|X| ≤ |B| < ∞`, `k ≥ c` a.e. on `B` and `k ≤ c` off `B`, then
`∫_{Bᶜ} k ≤ ∫_{Xᶜ} k`. -/
theorem lintegral_compl_le_of_volume_le :
    ∀ (X B : Set (Vec d)), MeasurableSet X → MeasurableSet B → volume X ≤ volume B →
      volume B ≠ ⊤ → ∀ (k : Vec d → ℝ≥0∞) (c : ℝ≥0∞),
        (∀ᵐ x ∂volume, x ∈ B → c ≤ k x) → (∀ x, x ∉ B → k x ≤ c) →
          ∫⁻ x in Bᶜ, k x ≤ ∫⁻ x in Xᶜ, k x := by
  intro X B hX hB hXB hBt k c hkB hkc
  have hvol : volume (X \ B) ≤ volume (B \ X) := by
    have h1 := measure_inter_add_sdiff (μ := volume) X hB
    have h2 := measure_inter_add_sdiff (μ := volume) B hX
    rw [inter_comm] at h2
    have hIt : volume (X ∩ B) ≠ ⊤ := ne_top_of_le_ne_top hBt (measure_mono inter_subset_right)
    rw [← ENNReal.add_le_add_iff_left hIt, h1, h2]
    exact hXB
  have hBX : Bᶜ ∩ X = X \ B := by rw [inter_comm, sdiff_eq]
  have hXB' : Xᶜ ∩ B = B \ X := by rw [inter_comm, sdiff_eq]
  have hcc : Bᶜ \ X = Xᶜ \ B := by rw [sdiff_eq, sdiff_eq, inter_comm]
  have hle : ∫⁻ x in X \ B, k x ≤ ∫⁻ x in B \ X, k x :=
    calc ∫⁻ x in X \ B, k x ≤ ∫⁻ _ in X \ B, c :=
          setLIntegral_mono' (hX.diff hB) fun x hx => hkc x hx.2
      _ = c * volume (X \ B) := setLIntegral_const _ _
      _ ≤ c * volume (B \ X) := mul_le_mul' le_rfl hvol
      _ = ∫⁻ _ in B \ X, c := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in B \ X, k x := by
          refine lintegral_mono_ae ((ae_restrict_iff' (hB.diff hX)).2 ?_)
          filter_upwards [hkB] with x hx hx'
          exact hx hx'.1
  rw [← lintegral_inter_add_sdiff k Bᶜ hX, ← lintegral_inter_add_sdiff k Xᶜ hB, hBX, hXB', hcc]
  gcongr

/-- **Lemma 3 (b)** far part: `|F| |G|^{−θ} ≤ A₂ α J(w)`. -/
theorem twoSet_far :
    1 ≤ d → ∀ (α p : ℝ), 0 < α → α < 1 → 1 ≤ p → α * p ≤ d →
      ∀ w : Vec d → ℝ, Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) →
        0 < volume {x | w x = 1} → volume {x | 0 < w x} ≠ ⊤ →
          volume {x | w x = 1} * volume {x | 0 < w x} ^ (-(α * p / d)) ≤
            ENNReal.ofReal (twoSetFarConst d p * α) * gagliardoIntegral α p univ w := by
  intro hd α p hα _ hp hαp w hw h0 _ hF hGt
  have hp0 : 0 ≤ p := by linarith
  have hσ : 0 < α * p := by positivity
  have hω : 0 < unitBallVolume d := volume_unitBall_toReal_pos
  obtain ⟨g, ρ, hg, hρ, hG, hB, -, hE⟩ := twoSet_radius_fts hd hα hp hαp hF hGt
  set F := {x | w x = 1} with hFdef
  set G := {x | 0 < w x} with hGdef
  have hFt : volume F ≠ ⊤ := ne_top_of_le_ne_top hGt
    (measure_mono fun x (hx : w x = 1) => show 0 < w x by rw [hx]; exact one_pos)
  set k := incrementKernel d (α * p)
  set Xs := {h : Vec d | volume F / 2 < volume (F ∩ {x | x + h ∈ G})}
  obtain ⟨hXm, hXv⟩ := volume_badShifts_le F G (measurableSet_eq_fun hw measurable_const)
    (measurableSet_lt measurable_const hw) hF.ne' hFt
  have ha : volume F / 2 ≠ ⊤ := ENNReal.div_ne_top hFt two_ne_zero
  -- off the bad shifts, `Φ_w(h) ≥ |F|/2`
  have hoff : ∀ h ∈ Xsᶜ, volume F / 2 ≤ incrementEnergy p w h := by
    intro h hh
    have hh' : volume (F ∩ {x | x + h ∈ G}) ≤ volume F / 2 := not_lt.1 hh
    have h1 := measure_inter_add_sdiff (μ := volume) F (measurable_add_const h
      (measurableSet_lt measurable_const hw) : MeasurableSet {x | x + h ∈ G})
    have h2 := volume_sdiff_preimage_add_le_incrementEnergy p hp0 w hw h0 h
    rw [← ENNReal.add_le_add_iff_left ha, ENNReal.add_halves]
    calc volume F = volume (F ∩ {x | x + h ∈ G}) + volume (F \ {x | x + h ∈ G}) := h1.symm
      _ ≤ volume F / 2 + incrementEnergy p w h := add_le_add hh' h2
  -- the bathtub step and Lemma 2
  set c := ENNReal.ofReal (ρ ^ (-((d : ℝ) + α * p)))
  have hcompl : (ball (0 : Vec d) ρ)ᶜ = {z : Vec d | ρ ≤ euclideanNorm z} := by
    ext z
    simp [ball, not_lt]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hae : ∀ᵐ h ∂(volume : Measure (Vec d)), h ∈ ball (0 : Vec d) ρ → c ≤ k h := by
    have h0' : ∀ᵐ h ∂(volume : Measure (Vec d)), h ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [h0'] with h hne hh
    have hpos : 0 < euclideanNorm h := by
      rw [euclideanNorm_eq_norm_toLp, norm_pos_iff]
      exact fun h' => hne ((WithLp.toLp_eq_zero 2).1 h')
    have hlt : euclideanNorm h < ρ := by simpa [ball] using hh
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos hlt.le (by linarith))
  have hoffB : ∀ h, h ∉ ball (0 : Vec d) ρ → k h ≤ c := by
    intro h hh
    have hge : ρ ≤ euclideanNorm h := by simpa [ball] using hh
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hρ hge (by linarith))
  have hbath := lintegral_compl_le_of_volume_le Xs (ball (0 : Vec d) ρ) hXm
    (measurableSet_ball 0 ρ) (by rw [hB]; exact hXv) (volume_ball_ne_top' 0 ρ) k c hae hoffB
  rw [hcompl, lintegral_tail_euclideanNorm_rpow_eq hd ρ (α * p) hρ hσ] at hbath
  set T : ℝ := d * unitBallVolume d * ρ ^ (-(α * p)) / (α * p)
  have hT : 0 < T := by positivity
  have hJ : volume F / 2 * ENNReal.ofReal T ≤ gagliardoIntegral α p univ w := by
    rw [gagliardoIntegral_univ_eq α p hp0 w hw]
    calc volume F / 2 * ENNReal.ofReal T ≤ volume F / 2 * ∫⁻ h in Xsᶜ, k h := by gcongr
      _ = ∫⁻ h in Xsᶜ, volume F / 2 * k h := (lintegral_const_mul' _ _ ha).symm
      _ ≤ ∫⁻ h in Xsᶜ, incrementEnergy p w h * k h :=
          setLIntegral_mono' hXm.compl fun h hh => mul_le_mul' (hoff h hh) le_rfl
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hX : volume F ≤ ENNReal.ofReal (2 / T) * gagliardoIntegral α p univ w := by
    calc volume F = ENNReal.ofReal (2 / T) * (volume F / 2 * ENNReal.ofReal T) := by
          rw [mul_comm (volume F / 2), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            div_mul_cancel₀ _ hT.ne', ENNReal.ofReal_ofNat,
            ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
      _ ≤ _ := by gcongr
  rw [hG]
  refine mul_rpow_neg_le_fts hg hX ?_
  have heq : 2 / T * g ^ (-(α * p / d)) = 2 * p / (d * unitBallVolume d) * α *
      (ρ ^ (α * p) * g ^ (-(α * p / d))) := by
    have := Real.rpow_pos_of_pos hρ (α * p)
    simp only [T]
    rw [Real.rpow_neg hρ.le]
    field_simp
  rw [heq, twoSetFarConst]
  calc _ ≤ 2 * p / (d * unitBallVolume d) * α * max 1 (2 / unitBallVolume d) := by gcongr
    _ = _ := by ring

/-! ## Lemma 3 (c) and the two-set lemma -/

/-- (c) Combination: from `a ≤ A(1−α)J` and `a ≤ Aα J`, `a ≤ 2Aα(1−α)J`. -/
theorem le_two_mul_mul_of_near_far :
    ∀ (a J : ℝ≥0∞) (A α : ℝ), 0 ≤ A → 0 ≤ α → α ≤ 1 →
      a ≤ ENNReal.ofReal (A * (1 - α)) * J → a ≤ ENNReal.ofReal (A * α) * J →
        a ≤ ENNReal.ofReal (2 * A * α * (1 - α)) * J := by
  intro a J A α hA hα hα1 h1 h2
  have h1α : 0 ≤ 1 - α := by linarith
  calc a = (ENNReal.ofReal α + ENNReal.ofReal (1 - α)) * a := by
        rw [← ENNReal.ofReal_add hα h1α, add_sub_cancel, ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal α * a + ENNReal.ofReal (1 - α) * a := add_mul _ _ _
    _ ≤ ENNReal.ofReal α * (ENNReal.ofReal (A * (1 - α)) * J) +
          ENNReal.ofReal (1 - α) * (ENNReal.ofReal (A * α) * J) := by gcongr
    _ = ENNReal.ofReal (α * (A * (1 - α)) + (1 - α) * (A * α)) * J := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hα,
          ENNReal.ofReal_mul h1α]
        ring
    _ = _ := by congr 2; ring

/-- **Lemma 3 (two-set lemma)**: `|F| |G|^{−θ} ≤ C_W α(1−α) J(w)`. -/
theorem twoSet :
    1 ≤ d → ∀ (α p : ℝ), 0 < α → α < 1 → 1 ≤ p → α * p ≤ d →
      ∀ w : Vec d → ℝ, Measurable w → (∀ x, 0 ≤ w x) → (∀ x, w x ≤ 1) →
        0 < volume {x | w x = 1} → volume {x | 0 < w x} ≠ ⊤ →
          volume {x | w x = 1} * volume {x | 0 < w x} ^ (-(α * p / d)) ≤
            ENNReal.ofReal (twoSetConst d p * α * (1 - α)) * gagliardoIntegral α p univ w := by
  intro hd α p hα hα1 hp hαp w hw h0 h1 hF hGt
  have hω : 0 ≤ unitBallVolume d := ENNReal.toReal_nonneg
  have hA1 : 0 ≤ twoSetNearConst d p := by
    unfold twoSetNearConst
    have : 0 ≤ p := by linarith
    positivity
  set A := max (twoSetNearConst d p) (twoSetFarConst d p)
  refine le_two_mul_mul_of_near_far _ _ A α (le_max_of_le_left hA1) hα.le hα1.le ?_ ?_
  · refine (twoSet_near hd α p hα hα1 hp hαp w hw h0 h1 hF hGt).trans ?_
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))) le_rfl
  · refine (twoSet_far hd α p hα hα1 hp hαp w hw h0 h1 hF hGt).trans ?_
    gcongr
    exact le_max_right _ _

end QSH
