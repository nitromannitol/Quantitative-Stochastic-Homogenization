import QuantitativeStochasticHomogenization.Ch08.Sec05.HeatKernelLayerCake
import QuantitativeStochasticHomogenization.Ch04.Sec05.CubeDecomposition
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# Lemma 8.19, Steps 2 and 3: the tools (8.63) and (8.65)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.5, proof of Lemma 8.19 (AKM.txt 20424-20537).

* **Step 2, (8.63)** (AKM.txt 20424-20453): for `0 < α < β`, `s, t > 0` and `x, y, z`, on
  `B_{√s}(z)` and `B_{√t}(z)`,
  `Φ(s/β, y - ·)/Φ(s/α, y - z) + Φ(t/β, x - z)/Φ(t/α, x - ·) ≤ C = 2(β/α)^{d/2} exp(βα/(β - α))`,
  from the two printed chains `|x - z̃|² ≤ (β/α)|x - z|² + (β/(β-α))|z̃ - z|²` and its reverse (the
  second printed chain has `x` for `y`, plan E7). `heatKernel_ratio_le` is (8.63) as printed;
  `heatKernel_div_le_of_mem_ball_left` and `heatKernel_div_le_of_mem_ball_right` are its two terms.
* **Step 3, (8.65)** (AKM.txt 20488-20520), for `q ∈ (0, 2]` (the book's `q = p/(p-1) ∈ [1, 2]`) and
  `R ≥ √s ≥ X(y)`:
  `‖∇_y P(t, x, ·)‖^q_{L̲^q(B_R(y))} ≤ C ⨍_{B_R(y)} ‖∇_y P(t, x, ·)‖^q_{L̲^q(B_{R∧√t}(z))} dz
    ≤ C ⨍_{B_R(y)} ‖∇_y P(t, x, ·)‖^q_{L̲²(B_{R∧√t}(z))} dz
    ≤ C t^{-q/2} t^{-(q-1)d/2} ⨍_{B_R(y)} t^{-d/2} exp(-qα|z - x|²/(4t)) dz`.
  The first inequality ("a triviality") is `lintegral_ball_le_average_balls` (Fubini, and
  `|B_R(y) ∩ B_ρ(w)| ≥ |B_{ρ/2}|` for `w ∈ B_R(y)`, `ρ ≤ R`), the second is Hölder's inequality
  (`normalizedLqNorm_le_two`), the third is `normalizedLqNorm_two_ball_min_le`.

The third inequality of (8.65) uses, at the centres `z ∈ B_R(y)`, (8.52) (Theorem 8.15) when
`R ≤ √t`, and for `√t ≤ R` the bound on `B_{√t}(z)` without a scale. Both enter `lemma819_eq865`
as hypotheses: `H52` is the (8.52) conjunct of `theorem_8_15_statement`, and `Hbig` the bound on
`B_{√t}(z)` at time `t`; `lemma819_eq865_green` (file `Lemma819Near`) discharges them by
`theorem_8_15_first_second` and `green_slice_dy_sqrt`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

private theorem euclideanNorm_sq_l819 (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg x)

private theorem euclideanNorm_nonneg_l819 (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

private theorem euclideanNorm_sub_comm_l819 (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  rw [← neg_sub, euclideanNorm_eq_norm, euclideanNorm_eq_norm, WithLp.toLp_neg, norm_neg]

private theorem continuous_euclideanNorm_l819 : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- `(u + v)² ≤ (1 + ε)u² + (1 + 1/ε)v²` for `ε > 0`. -/
private theorem sq_add_le_l819 (u v : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (u + v) ^ 2 ≤ (1 + ε) * u ^ 2 + (1 + 1 / ε) * v ^ 2 := by
  have key : (1 + ε) * u ^ 2 + (1 + 1 / ε) * v ^ 2 - (u + v) ^ 2 = (ε * u - v) ^ 2 / ε := by
    field_simp
    ring
  have : 0 ≤ (ε * u - v) ^ 2 / ε := by positivity
  linarith

/-- The inequality behind both chains of Step 2: for `0 < α < β`,
`|a - c|² ≤ (β/α)|a - b|² + (β/(β - α))|b - c|²`. -/
theorem euclideanSq_sub_le_div_mul_add {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (a b c : Vec d) :
    euclideanSq (a - c) ≤ β / α * euclideanSq (a - b) + β / (β - α) * euclideanSq (b - c) := by
  have hε : 0 < (β - α) / α := div_pos (by linarith) hα
  have h1 : 1 + (β - α) / α = β / α := by field_simp; ring
  have h2 : 1 + 1 / ((β - α) / α) = β / (β - α) := by
    have : β - α ≠ 0 := by linarith
    field_simp
    ring
  have htri := euclideanNorm_sub_le_add a b c
  have hsq : euclideanNorm (a - c) ^ 2 ≤ (euclideanNorm (a - b) + euclideanNorm (b - c)) ^ 2 :=
    pow_le_pow_left₀ (euclideanNorm_nonneg_l819 _) htri 2
  have := sq_add_le_l819 (euclideanNorm (a - b)) (euclideanNorm (b - c)) hε
  rw [h1, h2, euclideanNorm_sq_l819, euclideanNorm_sq_l819] at this
  rw [euclideanNorm_sq_l819] at hsq
  linarith

/-! ## Step 2, (8.63) -/

theorem euclideanHeatKernel_pos_l819 {t : ℝ} (ht : 0 < t) (v : Vec d) :
    0 < euclideanHeatKernel t v := by
  unfold euclideanHeatKernel
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

/-- The comparison of two Gaussians: if `α|w|² - β|v|² ≤ 4sE`, then
`Φ(s/β, v) ≤ (β/α)^{d/2} e^E Φ(s/α, w)`. -/
theorem euclideanHeatKernel_div_le_mul {α β s E : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s)
    {v w : Vec d} (h : α * euclideanSq w - β * euclideanSq v ≤ 4 * s * E) :
    euclideanHeatKernel (s / β) v ≤
      (β / α) ^ ((d : ℝ) / 2) * Real.exp E * euclideanHeatKernel (s / α) w := by
  unfold euclideanHeatKernel
  have hpre : (4 * Real.pi * (s / β)) ^ (-(d : ℝ) / 2) =
      (β / α) ^ ((d : ℝ) / 2) * (4 * Real.pi * (s / α)) ^ (-(d : ℝ) / 2) := by
    have e : 4 * Real.pi * (s / β) = (α / β) * (4 * Real.pi * (s / α)) := by
      field_simp
    rw [e, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), inv_div]
  have hexp : Real.exp (-euclideanSq v / (4 * (s / β))) ≤
      Real.exp E * Real.exp (-euclideanSq w / (4 * (s / α))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have e1 : -euclideanSq v / (4 * (s / β)) = -(β * euclideanSq v) / (4 * s) := by
      field_simp
    have e2 : -euclideanSq w / (4 * (s / α)) = -(α * euclideanSq w) / (4 * s) := by
      field_simp
    rw [e1, e2]
    have hq : (α * euclideanSq w - β * euclideanSq v) / (4 * s) ≤ E := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc -(β * euclideanSq v) / (4 * s)
        = (α * euclideanSq w - β * euclideanSq v) / (4 * s) + -(α * euclideanSq w) / (4 * s) := by
          ring
      _ ≤ E + -(α * euclideanSq w) / (4 * s) := by linarith
  rw [hpre]
  calc (β / α) ^ ((d : ℝ) / 2) * (4 * Real.pi * (s / α)) ^ (-(d : ℝ) / 2) *
        Real.exp (-euclideanSq v / (4 * (s / β)))
      ≤ (β / α) ^ ((d : ℝ) / 2) * (4 * Real.pi * (s / α)) ^ (-(d : ℝ) / 2) *
        (Real.exp E * Real.exp (-euclideanSq w / (4 * (s / α)))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

/-- The constant `(β/α)^{d/2} exp(βα/(β - α))` of each term of (8.63). -/
def lemma819StepTwoConst (d : ℕ) (α β : ℝ) : ℝ :=
  (β / α) ^ ((d : ℝ) / 2) * Real.exp (β * α / (β - α))

theorem lemma819StepTwoConst_pos {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    0 < lemma819StepTwoConst d α β := by
  unfold lemma819StepTwoConst
  exact mul_pos (Real.rpow_pos_of_pos (div_pos (hα.trans hαβ) hα) _) (Real.exp_pos _)

/-- **(8.63), first term**: for `z̃ ∈ B_{√s}(z)`, `Φ(s/β, y - z̃) ≤ C Φ(s/α, y - z)`, from
`|y - z̃|² ≥ (α/β)|y - z|² - (α/(β - α))|z̃ - z|²` (AKM.txt 20441-20446). -/
theorem heatKernel_div_le_of_mem_ball_left {α β s : ℝ} (hα : 0 < α) (hαβ : α < β) (hs : 0 < s)
    (y z w : Vec d) (hw : w ∈ ball z (Real.sqrt s)) :
    euclideanHeatKernel (s / β) (y - w) ≤
      lemma819StepTwoConst d α β * euclideanHeatKernel (s / α) (y - z) := by
  have hβ : 0 < β := hα.trans hαβ
  have hwz : euclideanSq (w - z) ≤ s := by
    have h : euclideanNorm (w - z) < Real.sqrt s := hw
    rw [← euclideanNorm_sq_l819]
    have := pow_le_pow_left₀ (euclideanNorm_nonneg_l819 _) h.le 2
    rwa [Real.sq_sqrt hs.le] at this
  have key := euclideanSq_sub_le_div_mul_add hα hαβ y w z
  have hba : 0 < β / (β - α) := div_pos hβ (by linarith)
  refine euclideanHeatKernel_div_le_mul hα hβ hs ?_
  have h1 : α * euclideanSq (y - z) ≤
      β * euclideanSq (y - w) + α * (β / (β - α)) * euclideanSq (w - z) := by
    have := mul_le_mul_of_nonneg_left key hα.le
    have e : α * (β / α * euclideanSq (y - w)) = β * euclideanSq (y - w) := by field_simp
    nlinarith [this, e]
  have h2 : α * (β / (β - α)) * euclideanSq (w - z) ≤ 4 * s * (β * α / (β - α)) := by
    have hc : 0 ≤ α * (β / (β - α)) := by positivity
    calc α * (β / (β - α)) * euclideanSq (w - z) ≤ α * (β / (β - α)) * s :=
          mul_le_mul_of_nonneg_left hwz hc
      _ ≤ 4 * s * (β * α / (β - α)) := by
          rw [show α * (β / (β - α)) * s = s * (β * α / (β - α)) by ring]
          have : 0 ≤ s * (β * α / (β - α)) := by positivity
          linarith
  linarith

/-- **(8.63), second term**: for `z̃ ∈ B_{√t}(z)`, `Φ(t/β, x - z) ≤ C Φ(t/α, x - z̃)`, from
`|x - z̃|² ≤ (β/α)|x - z|² + (β/(β - α))|z̃ - z|²` (AKM.txt 20436-20440). -/
theorem heatKernel_div_le_of_mem_ball_right {α β t : ℝ} (hα : 0 < α) (hαβ : α < β) (ht : 0 < t)
    (x z w : Vec d) (hw : w ∈ ball z (Real.sqrt t)) :
    euclideanHeatKernel (t / β) (x - z) ≤
      lemma819StepTwoConst d α β * euclideanHeatKernel (t / α) (x - w) := by
  have hβ : 0 < β := hα.trans hαβ
  have hzw : euclideanSq (z - w) ≤ t := by
    have h : euclideanNorm (w - z) < Real.sqrt t := hw
    rw [← euclideanNorm_sq_l819, euclideanNorm_sub_comm_l819]
    have := pow_le_pow_left₀ (euclideanNorm_nonneg_l819 _) h.le 2
    rwa [Real.sq_sqrt ht.le] at this
  have key := euclideanSq_sub_le_div_mul_add hα hαβ x z w
  refine euclideanHeatKernel_div_le_mul hα hβ ht ?_
  have h1 : α * euclideanSq (x - w) ≤
      β * euclideanSq (x - z) + α * (β / (β - α)) * euclideanSq (z - w) := by
    have := mul_le_mul_of_nonneg_left key hα.le
    have e : α * (β / α * euclideanSq (x - z)) = β * euclideanSq (x - z) := by field_simp
    nlinarith [this, e]
  have h2 : α * (β / (β - α)) * euclideanSq (z - w) ≤ 4 * t * (β * α / (β - α)) := by
    have hc : 0 ≤ α * (β / (β - α)) := by positivity
    calc α * (β / (β - α)) * euclideanSq (z - w) ≤ α * (β / (β - α)) * t :=
          mul_le_mul_of_nonneg_left hzw hc
      _ ≤ 4 * t * (β * α / (β - α)) := by
          rw [show α * (β / (β - α)) * t = t * (β * α / (β - α)) by ring]
          have : 0 ≤ t * (β * α / (β - α)) := by positivity
          linarith
  linarith

/-- **(8.63)** (AKM.txt 20424-20453): for `0 < α < β`, `s, t > 0`, `x, y, z`, `z̃ ∈ B_{√s}(z)` and
`z̃' ∈ B_{√t}(z)`,
`Φ(s/β, y - z̃)/Φ(s/α, y - z) + Φ(t/β, x - z)/Φ(t/α, x - z̃') ≤ 2(β/α)^{d/2} exp(βα/(β - α))`,
the constant of the print. -/
theorem heatKernel_ratio_le {α β s t : ℝ} (hα : 0 < α) (hαβ : α < β) (hs : 0 < s) (ht : 0 < t)
    (x y z w w' : Vec d) (hw : w ∈ ball z (Real.sqrt s)) (hw' : w' ∈ ball z (Real.sqrt t)) :
    euclideanHeatKernel (s / β) (y - w) / euclideanHeatKernel (s / α) (y - z) +
        euclideanHeatKernel (t / β) (x - z) / euclideanHeatKernel (t / α) (x - w') ≤
      2 * ((β / α) ^ ((d : ℝ) / 2) * Real.exp (β * α / (β - α))) := by
  have h1 := heatKernel_div_le_of_mem_ball_left hα hαβ hs y z w hw
  have h2 := heatKernel_div_le_of_mem_ball_right hα hαβ ht x z w' hw'
  have p1 := euclideanHeatKernel_pos_l819 (d := d) (div_pos hs hα) (y - z)
  have p2 := euclideanHeatKernel_pos_l819 (d := d) (div_pos ht hα) (x - w')
  rw [← div_le_iff₀ p1] at h1
  rw [← div_le_iff₀ p2] at h2
  unfold lemma819StepTwoConst at h1 h2
  linarith

/-! ## Step 3: the first inequality of (8.65) -/

private theorem volume_ball_eq_l819 (z : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball z r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) :=
  volume_ball_eq_ofReal_pow_mul z hr

private theorem measurableSet_ball_l819 (z : Vec d) (r : ℝ) : MeasurableSet (ball z r) :=
  measurableSet_lt (continuous_euclideanNorm_l819.comp
    (continuous_id.sub continuous_const)).measurable measurable_const

private theorem volume_unit_ball_ne_zero_l819 : volume (ball (0 : Vec d) 1) ≠ 0 := by
  rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
  exact (PDE.volume_euclideanBall_pos 0 one_pos).ne'

private theorem volume_unit_ball_ne_top_l819 : volume (ball (0 : Vec d) 1) ≠ ⊤ := by
  rw [ball_eq_euclideanBall (0 : Vec d) one_pos]
  exact PDE.volume_euclideanBall_ne_top 0 zero_le_one

theorem volume_ball_ne_zero_l819 (z : Vec d) {r : ℝ} (hr : 0 < r) : volume (ball z r) ≠ 0 := by
  rw [volume_ball_eq_l819 z hr]
  exact mul_ne_zero (by simpa using pow_pos hr d) volume_unit_ball_ne_zero_l819

theorem volume_ball_ne_top_l819 (z : Vec d) {r : ℝ} (hr : 0 < r) : volume (ball z r) ≠ ⊤ := by
  rw [volume_ball_eq_l819 z hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_unit_ball_ne_top_l819

/-- For `w ∈ B_R(y)` and `0 < ρ ≤ R`, the ball `B_{ρ/2}(w + (ρ/(2R))(y - w))` lies in
`B_R(y) ∩ B_ρ(w)`. -/
private theorem ball_half_subset_inter {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) {y w : Vec d}
    (hw : w ∈ ball y R) :
    ball (w + (ρ / (2 * R)) • (y - w)) (ρ / 2) ⊆
      {z | z ∈ ball y R ∧ euclideanNorm (w - z) < ρ} := by
  have hR : 0 < R := hρ.trans_le hρR
  have hwy : euclideanNorm (w - y) < R := hw
  have hc0 : 0 ≤ ρ / (2 * R) := by positivity
  have hc1 : ρ / (2 * R) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  intro z hz
  have hz' : euclideanNorm (z - (w + (ρ / (2 * R)) • (y - w))) < ρ / 2 := hz
  refine ⟨?_, ?_⟩
  · show euclideanNorm (z - y) < R
    have e : w + (ρ / (2 * R)) • (y - w) - y = (1 - ρ / (2 * R)) • (w - y) := by
      rw [sub_smul, one_smul, smul_sub, smul_sub]
      abel
    have h1 := euclideanNorm_sub_le_add z (w + (ρ / (2 * R)) • (y - w)) y
    rw [e, euclideanNorm_smul_abs, abs_of_nonneg (by linarith)] at h1
    have h2 : (1 - ρ / (2 * R)) * euclideanNorm (w - y) ≤ (1 - ρ / (2 * R)) * R :=
      mul_le_mul_of_nonneg_left hwy.le (by linarith)
    have h3 : (1 - ρ / (2 * R)) * R = R - ρ / 2 := by field_simp
    linarith
  · have h1 := euclideanNorm_sub_le_add w (w + (ρ / (2 * R)) • (y - w)) z
    have e : w - (w + (ρ / (2 * R)) • (y - w)) = (ρ / (2 * R)) • (w - y) := by
      rw [smul_sub, smul_sub]
      abel
    rw [e, euclideanNorm_smul_abs, abs_of_nonneg hc0,
      euclideanNorm_sub_comm_l819 (w + (ρ / (2 * R)) • (y - w)) z] at h1
    have h2 : ρ / (2 * R) * euclideanNorm (w - y) ≤ ρ / (2 * R) * R :=
      mul_le_mul_of_nonneg_left hwy.le hc0
    have h3 : ρ / (2 * R) * R = ρ / 2 := by field_simp
    linarith

/-- **The first inequality of (8.65)** ("a triviality", AKM.txt 20510): for `0 < ρ ≤ R` and a
measurable `h ≥ 0`, `⨍_{B_R(y)} h ≤ 2^d ⨍_{z ∈ B_R(y)} ⨍_{B_ρ(z)} h`. -/
theorem lintegral_ball_le_average_balls {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (y : Vec d)
    {h : Vec d → ℝ≥0∞} (hh : AEMeasurable h volume) :
    (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, h w ≤
      2 ^ d * ((volume (ball y R))⁻¹ *
        ∫⁻ z in ball y R, (volume (ball z ρ))⁻¹ * ∫⁻ w in ball z ρ, h w) := by
  set V := volume (ball (0 : Vec d) ρ) with hV
  have hV0 : V ≠ 0 := volume_ball_ne_zero_l819 0 hρ
  have hVt : V ≠ ⊤ := volume_ball_ne_top_l819 0 hρ
  have hVz : ∀ z : Vec d, volume (ball z ρ) = V := fun z => by
    rw [hV, volume_ball_eq_l819 z hρ, volume_ball_eq_l819 0 hρ]
  -- Fubini
  have hS : MeasurableSet {p : Vec d × Vec d | p.1 ∈ ball y R ∧ euclideanNorm (p.2 - p.1) < ρ} :=
    ((measurableSet_ball_l819 y R).preimage measurable_fst).inter
      (measurableSet_lt ((continuous_euclideanNorm_l819.comp
        (continuous_snd.sub continuous_fst)).measurable) measurable_const)
  have hF : AEMeasurable (Function.uncurry fun (z w : Vec d) =>
      {p : Vec d × Vec d | p.1 ∈ ball y R ∧ euclideanNorm (p.2 - p.1) < ρ}.indicator
        (fun p => h p.2) (z, w)) (volume.prod volume) :=
    (hh.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).indicator hS
  have hswap : ∫⁻ z in ball y R, ∫⁻ w in ball z ρ, h w =
      ∫⁻ w, h w * volume {z | z ∈ ball y R ∧ euclideanNorm (w - z) < ρ} := by
    have hin : ∀ z, ∫⁻ w in ball z ρ, h w =
        ∫⁻ w, (ball z ρ).indicator h w := fun z =>
      (lintegral_indicator (measurableSet_ball_l819 z ρ) h).symm
    calc ∫⁻ z in ball y R, ∫⁻ w in ball z ρ, h w
        = ∫⁻ z, ∫⁻ w, {p : Vec d × Vec d | p.1 ∈ ball y R ∧ euclideanNorm (p.2 - p.1) < ρ}.indicator
            (fun p => h p.2) (z, w) := by
          rw [← lintegral_indicator (measurableSet_ball_l819 y R)]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ ball y R
          · rw [indicator_of_mem hz, hin]
            refine lintegral_congr fun w => ?_
            by_cases hwz : euclideanNorm (w - z) < ρ
            · rw [indicator_of_mem (show w ∈ ball z ρ from hwz),
                indicator_of_mem (show (z, w) ∈ {p : Vec d × Vec d |
                  p.1 ∈ ball y R ∧ euclideanNorm (p.2 - p.1) < ρ} from ⟨hz, hwz⟩)]
            · rw [indicator_of_notMem (show w ∉ ball z ρ from hwz),
                indicator_of_notMem (show (z, w) ∉ {p : Vec d × Vec d |
                  p.1 ∈ ball y R ∧ euclideanNorm (p.2 - p.1) < ρ} from fun h' => hwz h'.2)]
          · rw [indicator_of_notMem hz]
            exact ((lintegral_congr fun w => indicator_of_notMem
              (show (z, w) ∉ {p : Vec d × Vec d |
                p.1 ∈ ball y R ∧ euclideanNorm (p.2 - p.1) < ρ} from fun h' => hz h'.1) _).trans
              lintegral_zero).symm
      _ = ∫⁻ w, ∫⁻ z, {p : Vec d × Vec d | p.1 ∈ ball y R ∧ euclideanNorm (p.2 - p.1) < ρ}.indicator
            (fun p => h p.2) (z, w) := lintegral_lintegral_swap hF
      _ = ∫⁻ w, h w * volume {z | z ∈ ball y R ∧ euclideanNorm (w - z) < ρ} := by
          refine lintegral_congr fun w => ?_
          have hmeas : MeasurableSet {z : Vec d | z ∈ ball y R ∧ euclideanNorm (w - z) < ρ} :=
            (measurableSet_ball_l819 y R).inter
              (measurableSet_lt ((continuous_euclideanNorm_l819.comp
                (continuous_const.sub continuous_id)).measurable) measurable_const)
          rw [← lintegral_indicator_const hmeas]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ ball y R ∧ euclideanNorm (w - z) < ρ
          · rw [indicator_of_mem (show (z, w) ∈ {p : Vec d × Vec d |
              p.1 ∈ ball y R ∧ euclideanNorm (p.2 - p.1) < ρ} from hz),
              indicator_of_mem (show z ∈ {z : Vec d | z ∈ ball y R ∧ euclideanNorm (w - z) < ρ}
                from hz)]
          · rw [indicator_of_notMem (show (z, w) ∉ {p : Vec d × Vec d |
              p.1 ∈ ball y R ∧ euclideanNorm (p.2 - p.1) < ρ} from hz),
              indicator_of_notMem (show z ∉ {z : Vec d | z ∈ ball y R ∧ euclideanNorm (w - z) < ρ}
                from hz)]
  -- the lower bound for the volume of the intersection
  have hlow : ∀ w ∈ ball y R,
      2⁻¹ ^ d * V ≤ volume {z | z ∈ ball y R ∧ euclideanNorm (w - z) < ρ} := by
    intro w hw
    refine le_trans (le_of_eq ?_) (measure_mono (ball_half_subset_inter hρ hρR hw))
    rw [volume_ball_eq_l819 _ (half_pos hρ), hV, volume_ball_eq_l819 _ hρ, ← mul_assoc]
    congr 1
    have e : (ρ / 2) ^ d = (2⁻¹ : ℝ) ^ d * ρ ^ d := by
      rw [div_eq_mul_inv, mul_pow, mul_comm (ρ ^ d)]
    rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hint : 2⁻¹ ^ d * V * ∫⁻ w in ball y R, h w ≤
      ∫⁻ z in ball y R, ∫⁻ w in ball z ρ, h w := by
    rw [hswap, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) hVt),
      ← lintegral_indicator (measurableSet_ball_l819 y R)]
    refine lintegral_mono fun w => ?_
    by_cases hw : w ∈ ball y R
    · rw [indicator_of_mem hw, mul_comm]
      exact mul_le_mul' le_rfl (hlow w hw)
    · rw [indicator_of_notMem hw]
      exact bot_le
  have hrhs : ∫⁻ z in ball y R, (volume (ball z ρ))⁻¹ * ∫⁻ w in ball z ρ, h w =
      V⁻¹ * ∫⁻ z in ball y R, ∫⁻ w in ball z ρ, h w := by
    simp_rw [hVz]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hV0)]
  rw [hrhs]
  calc (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, h w
      = (volume (ball y R))⁻¹ * (2 ^ d * V⁻¹ * (2⁻¹ ^ d * V * ∫⁻ w in ball y R, h w)) := by
        have hone : (2 : ℝ≥0∞) ^ d * V⁻¹ * (2⁻¹ ^ d * V) = 1 := by
          rw [show (2 : ℝ≥0∞) ^ d * V⁻¹ * (2⁻¹ ^ d * V) = (2 * 2⁻¹) ^ d * (V⁻¹ * V) by
            rw [mul_pow]; ring, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow,
            one_mul, ENNReal.inv_mul_cancel hV0 hVt]
        rw [show (2 : ℝ≥0∞) ^ d * V⁻¹ * (2⁻¹ ^ d * V * ∫⁻ w in ball y R, h w) =
          (2 ^ d * V⁻¹ * (2⁻¹ ^ d * V)) * ∫⁻ w in ball y R, h w by ring, hone, one_mul]
    _ ≤ (volume (ball y R))⁻¹ * (2 ^ d * V⁻¹ * ∫⁻ z in ball y R, ∫⁻ w in ball z ρ, h w) := by
        gcongr
    _ = 2 ^ d * ((volume (ball y R))⁻¹ * (V⁻¹ * ∫⁻ z in ball y R, ∫⁻ w in ball z ρ, h w)) := by
        ring

/-! ## Step 3: the second inequality of (8.65) (Hölder) -/

/-- The normalized norm as an `L^q` seminorm for the probability measure `|U|⁻¹ 1_U dx`. -/
private theorem normalizedLqNorm_eq_eLpNorm' (U : Set (Vec d)) {q : ℝ} (h : Vec d → ℝ≥0∞) :
    normalizedLqNorm U q h = eLpNorm' h q ((volume U)⁻¹ • volume.restrict U) := by
  unfold normalizedLqNorm eLpNorm'
  rw [lintegral_smul_measure]
  simp only [enorm_eq_self, smul_eq_mul]

/-- **Hölder's inequality on a ball**, the second inequality of (8.65): for `0 < q ≤ 2`,
`‖h‖_{L̲^q(U)} ≤ ‖h‖_{L̲²(U)}` when `0 < |U| < ∞`. -/
theorem normalizedLqNorm_le_two {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 2) {h : Vec d → ℝ≥0∞} (hh : AEMeasurable h volume) :
    normalizedLqNorm U q h ≤ normalizedLqNorm U 2 h := by
  have : IsProbabilityMeasure ((volume U)⁻¹ • volume.restrict U) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hU0 hUt]
  rw [normalizedLqNorm_eq_eLpNorm', normalizedLqNorm_eq_eLpNorm']
  exact eLpNorm'_le_eLpNorm'_of_exponent_le hq hq2 _
    ((hh.restrict.smul_measure _).aestronglyMeasurable)

/-! ## Step 3: the third inequality of (8.65) and (8.65) -/

/-- The normalized `L²` norm of the statements (`setMeanLpNorm`) bounds the `normalizedLqNorm`
(with equality for measurable `f`; the left side is `∞` otherwise). -/
theorem normalizedLqNorm_two_le_setMeanLpNorm (U : Set (Vec d)) {f : Vec d → ℝ}
    (hf : ∀ w, 0 ≤ f w) :
    normalizedLqNorm U 2 (fun w => ENNReal.ofReal (f w)) ≤ setMeanLpNorm volume U 2 f := by
  unfold setMeanLpNorm
  by_cases hm : AEStronglyMeasurable f ((volume U)⁻¹ • volume.restrict U)
  · refine le_of_eq ?_
    unfold normalizedLqNorm
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hm, eLpNorm'_eq_lintegral_enorm,
      lintegral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul]
    congr 2
    exact lintegral_congr fun w => by rw [Real.enorm_eq_ofReal (hf w)]
  · rw [eLpNorm_of_not_aestronglyMeasurable hm]
    exact le_top

/-- `(⨍_U h^q)^{1/q}` to the power `q` is `⨍_U h^q`. -/
theorem normalizedLqNorm_rpow_self (U : Set (Vec d)) {q : ℝ} (hq : 0 < q) (h : Vec d → ℝ≥0∞) :
    normalizedLqNorm U q h ^ q = (volume U)⁻¹ * ∫⁻ w in U, h w ^ q := by
  unfold normalizedLqNorm
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]

/-- On concentric balls `B_r(z) ⊆ B_{r'}(z)` with `r' ≤ 2r`,
`‖h‖_{L̲²(B_r(z))} ≤ 2^{d/2} ‖h‖_{L̲²(B_{r'}(z))}` (the factor `2^{d/2}` of erratum 8.5-e). -/
theorem normalizedLqNorm_two_ball_le_of_le_two_mul (z : Vec d) {r r' : ℝ} (hr : 0 < r)
    (hrr' : r ≤ r') (hr'2 : r' ≤ 2 * r) (h : Vec d → ℝ≥0∞) :
    normalizedLqNorm (ball z r) 2 h ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * normalizedLqNorm (ball z r') 2 h := by
  have hr' : 0 < r' := hr.trans_le hrr'
  have hsub : ball z r ⊆ ball z r' := fun w hw => lt_of_lt_of_le hw hrr'
  have hvol : volume (ball z r') ≤ ENNReal.ofReal (2 ^ d) * volume (ball z r) := by
    rw [volume_ball_eq_l819 z hr', volume_ball_eq_l819 z hr, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [← mul_pow]
    exact pow_le_pow_left₀ hr'.le hr'2 d
  have hsq : (volume (ball z r))⁻¹ * ∫⁻ w in ball z r, h w ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 ^ d) * ((volume (ball z r'))⁻¹ * ∫⁻ w in ball z r', h w ^ (2 : ℝ)) := by
    have hinv : (volume (ball z r))⁻¹ ≤ ENNReal.ofReal (2 ^ d) * (volume (ball z r'))⁻¹ := by
      have hc0 : ENNReal.ofReal (2 ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
      calc (volume (ball z r))⁻¹
          = ENNReal.ofReal (2 ^ d) * (ENNReal.ofReal (2 ^ d))⁻¹ * (volume (ball z r))⁻¹ := by
            rw [ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
        _ = ENNReal.ofReal (2 ^ d) * (ENNReal.ofReal (2 ^ d) * volume (ball z r))⁻¹ := by
            rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
        _ ≤ ENNReal.ofReal (2 ^ d) * (volume (ball z r'))⁻¹ :=
            mul_le_mul' le_rfl (ENNReal.inv_le_inv.2 hvol)
    calc (volume (ball z r))⁻¹ * ∫⁻ w in ball z r, h w ^ (2 : ℝ)
        ≤ ENNReal.ofReal (2 ^ d) * (volume (ball z r'))⁻¹ * ∫⁻ w in ball z r', h w ^ (2 : ℝ) :=
          mul_le_mul' hinv (lintegral_mono_set hsub)
      _ = _ := by ring
  unfold normalizedLqNorm
  have e : ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) = ENNReal.ofReal (2 ^ d) ^ (1 / (2 : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 2
    ring
  rw [e, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  exact ENNReal.rpow_le_rpow hsq (by norm_num)

/-- ROUTE DEVIATION (erratum 8.5-e): the third inequality of (8.65) (AKM.txt 20511-20520) at a
centre `z ∈ B_R(y)` with `R ≥ √s ≥ X(y)`:
`‖∇_y P(t, x, ·)‖_{L̲²(B_{R∧√t}(z))} ≤ 2^{d/2} max(1, C₅₂, C_b) t^{-d/2-1/2} exp(-α|x - z|²/(4t))`.
The print uses, for `R ≤ √t`, (8.52) at `z` on `B_R(z)`, which needs `X(z) ≤ R`; only
`X(z) ≤ X(y) + R ≤ 2R` holds. As approved: if `2R ≤ √t`, (8.52) on `B_{2R}(z)` and the factor
`2^{d/2}`; if `R ≤ √t < 2R`, the bound on `B_{√t}(z)` that serves the case `√t ≤ R`, with the same
factor.

The case `√t ≤ R` is the hypothesis `Hbig` (the bound on `B_{√t}(z)` at time `t`, no scale), line
20513; for the Green function it is `green_slice_dy_sqrt` (file `Lemma819Near`, from (E.8), with
the filled gap there). -/
theorem normalizedLqNorm_two_ball_min_le {α C52 Cb t s R : ℝ} (ht : 0 < t)
    {DyP : ℝ → Vec d → Vec d → Vec d} {X : Vec d → ℝ} (hX1 : ∀ x, 1 ≤ X x)
    (hXlip : ∀ x z, |X x - X z| ≤ euclideanNorm (x - z))
    (H52 : ∀ (x y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t →
      ∀ r : ℝ, X y ≤ r → r ≤ Real.sqrt t →
        MemLp (fun y' => DyP t x y') 2 (volume.restrict (ball y r)) ∧
        setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
          ENNReal.ofReal (C52 * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * t))))
    (Hbig : ∀ (x z : Vec d) (t : ℝ), 0 < t →
      setMeanLpNorm volume (ball z (Real.sqrt t)) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
        ENNReal.ofReal (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) *
          Real.exp (-(α * euclideanSq (x - z)) / (4 * t))))
    (x y : Vec d) (hs : X y ^ 2 ≤ s) (hR : Real.sqrt s ≤ R) {z : Vec d} (hz : z ∈ ball y R) :
    normalizedLqNorm (ball z (min R (Real.sqrt t))) 2
        (fun w => ENNReal.ofReal (euclideanNorm (DyP t x w))) ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * max 1 (max C52 Cb) * t ^ (-(d : ℝ) / 2 - 1 / 2) *
        Real.exp (-(α * euclideanSq (x - z)) / (4 * t))) := by
  set hP : Vec d → ℝ≥0∞ := fun w => ENNReal.ofReal (euclideanNorm (DyP t x w)) with hhP
  set E : ℝ := t ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(α * euclideanSq (x - z)) / (4 * t))
    with hE
  have hE0 : 0 ≤ E := by positivity
  have hXy : X y ≤ Real.sqrt s := by
    rw [← Real.sqrt_sq (zero_le_one.trans (hX1 y))]
    exact Real.sqrt_le_sqrt hs
  have hRpos : 0 < R := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one ((hX1 y).trans hXy)) hR
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have h2d : (1 : ℝ) ≤ 2 ^ ((d : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hconv : ∀ r, normalizedLqNorm (ball z r) 2 hP ≤
      setMeanLpNorm volume (ball z r) 2 (fun y' => euclideanNorm (DyP t x y')) := fun r =>
    normalizedLqNorm_two_le_setMeanLpNorm _ fun w => Real.sqrt_nonneg _
  have hbig : normalizedLqNorm (ball z (Real.sqrt t)) 2 hP ≤ ENNReal.ofReal (Cb * E) := by
    refine (hconv _).trans ?_
    rw [hE, ← mul_assoc]
    exact Hbig x z t ht
  have hfin : ∀ {c : ℝ}, c ≤ max 1 (max C52 Cb) →
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * ENNReal.ofReal (c * E) ≤
        ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * max 1 (max C52 Cb) * t ^ (-(d : ℝ) / 2 - 1 / 2) *
          Real.exp (-(α * euclideanSq (x - z)) / (4 * t))) := by
    intro c hc
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hE]
    have : c * E ≤ max 1 (max C52 Cb) * E := mul_le_mul_of_nonneg_right hc hE0
    calc 2 ^ ((d : ℝ) / 2) * (c * E) ≤ 2 ^ ((d : ℝ) / 2) * (max 1 (max C52 Cb) * E) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by rw [hE]; ring
  rcases le_or_gt (Real.sqrt t) R with htR | htR
  · -- `√t ≤ R`
    rw [min_eq_right htR]
    calc normalizedLqNorm (ball z (Real.sqrt t)) 2 hP ≤ ENNReal.ofReal (Cb * E) := hbig
      _ ≤ ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * ENNReal.ofReal (Cb * E) := by
          conv_lhs => rw [← one_mul (ENNReal.ofReal (Cb * E))]
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal h2d
      _ ≤ _ := hfin ((le_max_right _ _).trans (le_max_right _ _))
  · rw [min_eq_left htR.le]
    rcases le_or_gt (2 * R) (Real.sqrt t) with h2R | h2R
    · -- `2R ≤ √t`: (8.52) on `B_{2R}(z)`
      have hXz : X z ≤ 2 * R := by
        have hzy : euclideanNorm (z - y) < R := hz
        have := hXlip z y
        rw [abs_le] at this
        linarith [this.2]
      have h52 := (H52 x z t ht (hXz.trans h2R) (2 * R) hXz h2R).2
      calc normalizedLqNorm (ball z R) 2 hP
          ≤ ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * normalizedLqNorm (ball z (2 * R)) 2 hP :=
            normalizedLqNorm_two_ball_le_of_le_two_mul z hRpos (by linarith) le_rfl hP
        _ ≤ ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * ENNReal.ofReal (C52 * E) := by
            gcongr
            refine (hconv _).trans ?_
            rw [hE, ← mul_assoc]
            exact h52
        _ ≤ _ := hfin ((le_max_left _ _).trans (le_max_right _ _))
    · -- `R < √t < 2R`: the bound on `B_{√t}(z)`
      calc normalizedLqNorm (ball z R) 2 hP
          ≤ ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * normalizedLqNorm (ball z (Real.sqrt t)) 2 hP :=
            normalizedLqNorm_two_ball_le_of_le_two_mul z hRpos htR.le h2R.le hP
        _ ≤ ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * ENNReal.ofReal (Cb * E) := by gcongr
        _ ≤ _ := hfin ((le_max_right _ _).trans (le_max_right _ _))

private theorem euclideanSq_sub_comm_l819 (x z : Vec d) :
    euclideanSq (x - z) = euclideanSq (z - x) := by
  rw [← euclideanNorm_sq_l819, ← euclideanNorm_sq_l819, euclideanNorm_sub_comm_l819]

/-- The constant of (8.65): `2^d (2^{d/2} max(1, C₅₂, C_b))²`. -/
def lemma819Eq865Const (d : ℕ) (C52 Cb : ℝ) : ℝ :=
  2 ^ d * (2 ^ ((d : ℝ) / 2) * max 1 (max C52 Cb)) ^ 2

/-- **(8.65)** (AKM.txt 20488-20520), for `0 < q ≤ 2` (the print's `q ∈ [1, 2]`), `t > 0`,
`s ≥ X(y)²` and `R ≥ √s`:
`‖∇_y P(t, x, ·)‖^q_{L̲^q(B_R(y))} ≤
  C t^{-q/2} t^{-(q-1)d/2} ⨍_{B_R(y)} t^{-d/2} exp(-qα|z - x|²/(4t)) dz`
with `C = lemma819Eq865Const d C₅₂ C_b`. The three inequalities of the print:
`lintegral_ball_le_average_balls`, `normalizedLqNorm_le_two`, `normalizedLqNorm_two_ball_min_le`
(ROUTE DEVIATION (erratum 8.5-e) there). (8.52) and the bound on `B_{√t}(z)` are the hypotheses
`H52`, `Hbig`; `lemma819_eq865_green` is the form for the Green function. -/
theorem lemma819_eq865 {α C52 Cb t s R q : ℝ} (ht : 0 < t) (hq : 0 < q) (hq2 : q ≤ 2)
    {DyP : ℝ → Vec d → Vec d → Vec d} {X : Vec d → ℝ} (hX1 : ∀ x, 1 ≤ X x)
    (hXlip : ∀ x z, |X x - X z| ≤ euclideanNorm (x - z))
    (H52 : ∀ (x y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t →
      ∀ r : ℝ, X y ≤ r → r ≤ Real.sqrt t →
        MemLp (fun y' => DyP t x y') 2 (volume.restrict (ball y r)) ∧
        setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
          ENNReal.ofReal (C52 * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * t))))
    (Hbig : ∀ (x z : Vec d) (t : ℝ), 0 < t →
      setMeanLpNorm volume (ball z (Real.sqrt t)) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
        ENNReal.ofReal (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) *
          Real.exp (-(α * euclideanSq (x - z)) / (4 * t))))
    (x y : Vec d) (hmeas : AEMeasurable (fun w => DyP t x w) volume)
    (hs : X y ^ 2 ≤ s) (hR : Real.sqrt s ≤ R) :
    normalizedLqNorm (ball y R) q (fun w => ENNReal.ofReal (euclideanNorm (DyP t x w))) ^ q ≤
      ENNReal.ofReal (lemma819Eq865Const d C52 Cb * t ^ (-q / 2) * t ^ (-(q - 1) * d / 2)) *
        ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R,
          ENNReal.ofReal (t ^ (-(d : ℝ) / 2) *
            Real.exp (-(q * α * euclideanSq (z - x)) / (4 * t)))) := by
  set hP : Vec d → ℝ≥0∞ := fun w => ENNReal.ofReal (euclideanNorm (DyP t x w)) with hhP
  set K : ℝ := 2 ^ ((d : ℝ) / 2) * max 1 (max C52 Cb) with hK
  set ρ : ℝ := min R (Real.sqrt t) with hρ
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
      (le_max_left _ _)
  have hXy : X y ≤ Real.sqrt s := by
    rw [← Real.sqrt_sq (zero_le_one.trans (hX1 y))]
    exact Real.sqrt_le_sqrt hs
  have hRpos : 0 < R := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one ((hX1 y).trans hXy)) hR
  have hρpos : 0 < ρ := lt_min hRpos (Real.sqrt_pos.2 ht)
  have hρR : ρ ≤ R := min_le_left _ _
  have hPm : AEMeasurable hP volume :=
    (continuous_euclideanNorm_l819.measurable.comp_aemeasurable hmeas).ennreal_ofReal
  have hPqm : AEMeasurable (fun w => hP w ^ q) volume := hPm.pow_const q
  set G : Vec d → ℝ := fun z =>
    t ^ (-(d : ℝ) / 2) * Real.exp (-(q * α * euclideanSq (z - x)) / (4 * t)) with hG
  set A : ℝ := t ^ (-q / 2) * t ^ (-(q - 1) * d / 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpow : ∀ z, (K * t ^ (-(d : ℝ) / 2 - 1 / 2) *
      Real.exp (-(α * euclideanSq (x - z)) / (4 * t))) ^ q = K ^ q * A * G z := by
    intro z
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ht.le, ← Real.exp_mul, hA, hG,
      euclideanSq_sub_comm_l819 x z]
    have ht' : t ^ ((-(d : ℝ) / 2 - 1 / 2) * q) =
        t ^ (-q / 2) * t ^ (-(q - 1) * d / 2) * t ^ (-(d : ℝ) / 2) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1
      ring
    have he' :
        -(α * euclideanSq (z - x)) / (4 * t) * q = -(q * α * euclideanSq (z - x)) / (4 * t) := by
      ring
    rw [ht', he']
    ring
  have hstep : ∀ z ∈ ball y R, (volume (ball z ρ))⁻¹ * ∫⁻ w in ball z ρ, hP w ^ q ≤
      ENNReal.ofReal (K ^ 2 * A) * ENNReal.ofReal (G z) := by
    intro z hz
    have h3 := normalizedLqNorm_two_ball_min_le ht hX1 hXlip H52 Hbig x y hs hR hz
    rw [← hK] at h3
    have hB0 := volume_ball_ne_zero_l819 z hρpos
    have hBt := volume_ball_ne_top_l819 z hρpos
    rw [← normalizedLqNorm_rpow_self _ hq]
    calc normalizedLqNorm (ball z ρ) q hP ^ q
        ≤ normalizedLqNorm (ball z ρ) 2 hP ^ q :=
          ENNReal.rpow_le_rpow (normalizedLqNorm_le_two hB0 hBt hq hq2 hPm) hq.le
      _ ≤ ENNReal.ofReal (K * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α * euclideanSq (x - z)) / (4 * t))) ^ q :=
          ENNReal.rpow_le_rpow h3 hq.le
      _ = ENNReal.ofReal (K ^ q * A * G z) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq.le, hpow z]
      _ ≤ ENNReal.ofReal (K ^ 2 * A * G z) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ hA0) (by positivity))
          calc K ^ q ≤ K ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 hq2
            _ = K ^ 2 := Real.rpow_two K
      _ = ENNReal.ofReal (K ^ 2 * A) * ENNReal.ofReal (G z) :=
          ENNReal.ofReal_mul (by positivity)
  rw [normalizedLqNorm_rpow_self _ hq]
  calc (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, hP w ^ q
      ≤ 2 ^ d * ((volume (ball y R))⁻¹ *
          ∫⁻ z in ball y R, (volume (ball z ρ))⁻¹ * ∫⁻ w in ball z ρ, hP w ^ q) :=
        lintegral_ball_le_average_balls hρpos hρR y hPqm
    _ ≤ 2 ^ d * ((volume (ball y R))⁻¹ *
          ∫⁻ z in ball y R, ENNReal.ofReal (K ^ 2 * A) * ENNReal.ofReal (G z)) := by
        exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
          (setLIntegral_mono' (measurableSet_ball_l819 y R) hstep))
    _ = ENNReal.ofReal (lemma819Eq865Const d C52 Cb * t ^ (-q / 2) * t ^ (-(q - 1) * d / 2)) *
          ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal (G z)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have e : ENNReal.ofReal (lemma819Eq865Const d C52 Cb * t ^ (-q / 2) *
            t ^ (-(q - 1) * d / 2)) = 2 ^ d * ENNReal.ofReal (K ^ 2 * A) := by
          rw [lemma819Eq865Const, ← hK, mul_assoc, mul_assoc, ← hA,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_ofNat, ← mul_assoc]
        rw [e]
        ring

end QSH
