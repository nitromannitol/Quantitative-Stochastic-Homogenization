import QuantitativeStochasticHomogenization.Ch08.Sec05.Lemma819Far
import QuantitativeStochasticHomogenization.Ch08.Sec05.Lemma819Near

/-!
# Lemma 8.19, Step 4: the term with `∇_y P` for `t ≤ 4s`, and the case `p = ∞` of Step 3

Armstrong–Kuusi–Mourrat, Section 8.5, proof of Lemma 8.19, (8.60) (AKM.txt 20338-20603).

* `lintegral_far_of_average_bound_finite`, `lintegral_far_of_average_bound_top`: (8.66) and
  "the same argument as in the end of Step 3" (AKM 20603) for any `h` with the bound of the last line
  of (8.67), for `p < ∞` and for `p = ∞` (Hölder with `q = 1`, plan E7).
* `average_ratio_grad_le_far`, `average_green_grad_far`: (8.67) for `t ≤ 4s`, as printed: the first
  inequality of (8.65) on balls `B_{√t/4}(z)`, the comparison (8.63) of the Gaussians on these balls
  (`|w - z| ≤ √t/4 ≤ √s/2`), Hölder `L̲^q ≤ L̲²` and the bound on `B_{√t}(z)` at the time `t`.
* `lemma819_far_grad_finite`, `lemma819_far_grad_top`: the `∇_y P` term of the `B_{r√t}(x)` branch for
  `t ≤ 4s`; the case `t > 4s` is erratum 8.19-g (not in this file).
* `lemma819_near_top`: the `B_{r√s}(y)` branch for `p = ∞`, both terms ((8.65) with `q = 1`).

The exponents between `β` and `α₁` (plan E9): the print's `β' = ½(Λ⁻¹ + β)` is replaced by
`β₂ = β + (α₁ - β)/3` (the Gaussian in the denominator on the small balls) and the decay of `∇_y P`
is taken with `α₃ = β + 2(α₁ - β)/3`; the print's `α' = ½(α + β)` is kept.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

theorem measurableSet_ball_fg (z : Vec d) (r : ℝ) : MeasurableSet (ball z r) := by
  show MeasurableSet {w : Vec d | euclideanNorm (w - z) < r}
  exact measurableSet_lt
    ((by unfold euclideanNorm euclideanSq dot; fun_prop : Continuous fun w : Vec d =>
      euclideanNorm (w - z)).measurable) measurable_const

theorem continuous_euclideanNorm_fg : Continuous fun v : Vec d => euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- `(c Φ(s/α, y - z))^q = c^q q^{-d/2} (4π/α)^{-(q-1)d/2} s^{-(q-1)d/2} Φ(s/(qα), z - y)`. -/
theorem ofReal_mul_heatKernel_rpow_fg {c s α q : ℝ} (hc : 0 ≤ c) (hs : 0 < s) (hα : 0 < α)
    (hq : 0 < q) (y z : Vec d) :
    ENNReal.ofReal (c * euclideanHeatKernel (s / α) (y - z)) ^ q =
      ENNReal.ofReal (c ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi / α) ^ (-((q - 1) * d) / 2) *
        s ^ (-((q - 1) * d) / 2)) *
      ENNReal.ofReal (euclideanHeatKernel (s / (q * α)) (z - y)) := by
  have hΦ := euclideanHeatKernel_nonneg (d := d) (div_pos hs hα).le (y - z)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hc hΦ) hq.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.mul_rpow hc hΦ, euclideanHeatKernel_rpow_far hs hα hq,
    euclideanHeatKernel_sub_comm_far _ y z,
    show 4 * Real.pi * (s / α) = (4 * Real.pi / α) * s by ring,
    Real.mul_rpow (by positivity) hs.le]
  ring

/-! ## (8.66) and the end of Step 3 for a general `h` -/

section General

/-- **(8.66) and the end of Step 3, `p < ∞`** (AKM 20563-20603): if, for every `r > 1`,
`⨍_{B_{r√t}(x)} H^q ≤ c₀ s^{-(q-1)d/2} ⨍_{B_{r√t}(x)} Φ(s/(qα), · - y)` (the last line of (8.67)),
then `∫ Φ(t/β, x - z) |g(z)| H(z) dz ≤ C c₀^{1/q} (t+s)^{-d/2} e^{-α|x-y|²/(4(t+s))}
  ((t+s)/s)^{d/(2p)} (∫_1^∞ r^{d+1} e^{-p(β-α)r²/8} ‖g‖^p_{L̲^p(B_{r√t}(x))} dr)^{1/p}`. -/
theorem lintegral_far_of_average_bound_finite (hd : 1 ≤ d) {α β p q : ℝ} (hα : 0 < α)
    (hαβ : α < β) (hpq : p.HolderConjugate q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : Vec d) (t s c₀ : ℝ), 0 < t → 0 < s → 0 ≤ c₀ →
      ∀ g : Vec d → ℝ, Measurable g → ∀ H : Vec d → ℝ≥0∞, AEMeasurable H volume →
      (∀ r : ℝ, 1 < r →
        (volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), H w ^ q ≤
          ENNReal.ofReal (c₀ * s ^ (-((q - 1) * d) / 2)) *
            ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
              ENNReal.ofReal (euclideanHeatKernel (s / (q * α)) (w - y)))) →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / β) (x - z)) * (‖g z‖ₑ * H z) ≤
        ENNReal.ofReal (C * c₀ ^ (1 / q) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p))) *
            (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
                Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
              normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p)) := by
  have hq := hpq.symm.pos
  have hqα : 0 < q * α := mul_pos hq hα
  obtain ⟨CA, hCA, hA⟩ := lintegral_heatKernel_mul_le_holder_far hd hα hαβ hpq
  obtain ⟨CB, hCB, hB⟩ := lintegral_average_le_heatKernel_far hd hqα
  have hB₀0 : 0 < CB * (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2) := by positivity
  refine ⟨CA * (CB * (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2)) ^ (1 / q), by positivity,
    fun x y t s c₀ ht hs hc₀ g hg H hH hball => ?_⟩
  have hu : 0 < t + s := by linarith
  have hM0 : 0 ≤ c₀ * s ^ (-((q - 1) * d) / 2) := mul_nonneg hc₀ (Real.rpow_nonneg hs.le _)
  have hX : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
        normalizedLqNorm (ball x (r * Real.sqrt t)) q H ^ q ≤
      ENNReal.ofReal (c₀ * s ^ (-((q - 1) * d) / 2)) * ENNReal.ofReal CB *
        ENNReal.ofReal (euclideanHeatKernel (t / (q * α) + s / (q * α)) (x - y)) := by
    simp_rw [normalizedLqNorm_rpow_self_far _ hq H]
    exact hB t ht x y (s / (q * α)) (div_pos hs hqα) (fun w => H w ^ q) _ hball
  have hΦ : euclideanHeatKernel (t / (q * α) + s / (q * α)) (x - y) =
      (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q := by
    rw [show t / (q * α) + s / (q * α) = (t + s) / (q * α) by ring,
      euclideanHeatKernel_div_eq_rpow_far hqα hu, ← Real.exp_mul]
    congr 2
    ring
  have hprod : c₀ * s ^ (-((q - 1) * d) / 2) * CB *
      euclideanHeatKernel (t / (q * α) + s / (q * α)) (x - y) =
      (c₀ * (CB * (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2))) * s ^ (-((q - 1) * d) / 2) *
        (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) ^ q := by
    rw [hΦ]
    ring
  have hΦ0 : 0 ≤ euclideanHeatKernel (t / (q * α) + s / (q * α)) (x - y) :=
    euclideanHeatKernel_nonneg (by positivity) _
  have hW0 : 0 ≤ CA * (CB * (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2)) ^ (1 / q) *
      c₀ ^ (1 / q) * (t + s) ^ (-(d : ℝ) / 2) *
      Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) := by positivity
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / β) (x - z)) * (‖g z‖ₑ * H z)
      ≤ ENNReal.ofReal CA *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(q * α * r ^ 2) / 4)) *
            normalizedLqNorm (ball x (r * Real.sqrt t)) q H ^ q) ^ (1 / q) *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
              Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
            normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p) :=
        hA t ht x g hg H hH
    _ ≤ ENNReal.ofReal CA * (ENNReal.ofReal (c₀ * s ^ (-((q - 1) * d) / 2)) * ENNReal.ofReal CB *
          ENNReal.ofReal (euclideanHeatKernel (t / (q * α) + s / (q * α)) (x - y))) ^ (1 / q) *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
              Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
            normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p) :=
        mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow hX (one_div_nonneg.2 hq.le)) _) _
    _ = _ := by
        rw [← ENNReal.ofReal_mul hM0, ← ENNReal.ofReal_mul (mul_nonneg hM0 hCB.le),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg hM0 hCB.le) hΦ0)
            (one_div_nonneg.2 hq.le),
          hprod, rpow_closing_far hpq (mul_nonneg hc₀ hB₀0.le) hs hu (Real.exp_pos _).le,
          Real.mul_rpow hc₀ hB₀0.le,
          ← mul_assoc (ENNReal.ofReal (CA * (CB * (4 * Real.pi / (q * α)) ^ (-(d : ℝ) / 2)) ^
            (1 / q) * c₀ ^ (1 / q) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))))),
          ← ENNReal.ofReal_mul hW0, ← ENNReal.ofReal_mul hCA.le]
        congr 2
        ring

/-- **(8.66) and the end of Step 3, `p = ∞`** (Hölder with `q = 1`, plan E7): if, for every `r > 1`,
`⨍_{B_{r√t}(x)} H ≤ c₀ ⨍_{B_{r√t}(x)} Φ(s/α, · - y)`, then
`∫ Φ(t/β, x - z) |g(z)| H(z) dz ≤ C c₀ (t+s)^{-d/2} e^{-α|x-y|²/(4(t+s))}
  sup_{r ≥ 1} e^{-(β-α)r²/8} ‖g‖_{L^∞(B_{r√t}(x))}`. -/
theorem lintegral_far_of_average_bound_top (hd : 1 ≤ d) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : Vec d) (t s c₀ : ℝ), 0 < t → 0 < s → 0 ≤ c₀ →
      ∀ g : Vec d → ℝ, Measurable g → ∀ H : Vec d → ℝ≥0∞, AEMeasurable H volume →
      (∀ r : ℝ, 1 < r →
        (volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), H w ≤
          ENNReal.ofReal c₀ *
            ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
              ENNReal.ofReal (euclideanHeatKernel (s / α) (w - y)))) →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / β) (x - z)) * (‖g z‖ₑ * H z) ≤
        ENNReal.ofReal (C * c₀ * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) := by
  obtain ⟨CA, hCA, hA⟩ := lintegral_heatKernel_mul_le_sup_far hd hα hαβ
  obtain ⟨CB, hCB, hB⟩ := lintegral_average_le_heatKernel_far hd hα
  refine ⟨CA * CB * (4 * Real.pi / α) ^ (-(d : ℝ) / 2), by positivity,
    fun x y t s c₀ ht hs hc₀ g hg H hH hball => ?_⟩
  have hu : 0 < t + s := by linarith
  have hX := hB t ht x y (s / α) (div_pos hs hα) H (ENNReal.ofReal c₀) hball
  have hΦ : euclideanHeatKernel (t / α + s / α) (x - y) =
      (4 * Real.pi / α) ^ (-(d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) := by
    rw [show t / α + s / α = (t + s) / α by ring, euclideanHeatKernel_div_eq_rpow_far hα hu]
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / β) (x - z)) * (‖g z‖ₑ * H z)
      ≤ ENNReal.ofReal CA *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) *
            ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), H w)) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) :=
        hA t ht x g hg H hH
    _ ≤ ENNReal.ofReal CA * (ENNReal.ofReal c₀ * ENNReal.ofReal CB *
          ENNReal.ofReal (euclideanHeatKernel (t / α + s / α) (x - y))) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) :=
        mul_le_mul_left (mul_le_mul_right hX _) _
    _ = _ := by
        rw [hΦ, ← ENNReal.ofReal_mul hc₀, ← ENNReal.ofReal_mul (mul_nonneg hc₀ hCB.le),
          ← ENNReal.ofReal_mul hCA.le]
        congr 2
        ring

end General

/-! ## (8.67) for `t ≤ 4s` -/

section Eq867

/-- `‖h‖_{L̲²(B_{√t/4}(z))} ≤ 2^d ‖h‖_{L̲²(B_{√t}(z))}` (two doublings). -/
theorem normalizedLqNorm_two_quarter_le_fg (z : Vec d) {t : ℝ} (ht : 0 < t) (h : Vec d → ℝ≥0∞) :
    normalizedLqNorm (ball z (Real.sqrt t / 4)) 2 h ≤
      ENNReal.ofReal (2 ^ (d : ℝ)) * normalizedLqNorm (ball z (Real.sqrt t)) 2 h := by
  have hst := Real.sqrt_pos.2 ht
  have h1 := normalizedLqNorm_two_ball_le_of_le_two_mul z (r := Real.sqrt t / 4)
    (r' := Real.sqrt t / 2) (by positivity) (by linarith) (by linarith) h
  have h2 := normalizedLqNorm_two_ball_le_of_le_two_mul z (r := Real.sqrt t / 2)
    (r' := Real.sqrt t) (by positivity) (by linarith) (by linarith) h
  calc normalizedLqNorm (ball z (Real.sqrt t / 4)) 2 h
      ≤ ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) *
          (ENNReal.ofReal (2 ^ ((d : ℝ) / 2)) * normalizedLqNorm (ball z (Real.sqrt t)) 2 h) :=
        h1.trans (mul_le_mul_right h2 _)
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
          show (d : ℝ) / 2 + (d : ℝ) / 2 = d by ring]

/-- **(8.67) on a ball `B_{√t/4}(z)`, for `t ≤ 4s`** (AKM 20584-20600, the first two lines):
for `w ∈ B_{√t/4}(z)`, `Φ(s/α', y - w) ≤ C Φ(s/α, y - z)` and `Φ(t/β, x - w)⁻¹ ≤ C Φ(t/β₂, x - z)⁻¹`
((8.63), since `|w - z| ≤ √t/4 ≤ √s/2`); Hölder `L̲^q ≤ L̲²` (`q ≤ 2`); the doubling from `√t/4` to
`√t`; and the bound `hslice` on `B_{√t}(z)` at the time `t` (decay `α₃ ≥ β₂`). The result is
`⨍_{B_{√t/4}(z)} h^q ≤ (C Φ(s/α, y - z))^q` with
`h(w) = c Φ(s/α', y - w) t^{1/2} D(w) / Φ(t/β, x - w)`. -/
theorem average_ratio_grad_le_fg {α α' β β₂ α₃ Cb t s : ℝ} (hα : 0 < α) (hαα' : α < α')
    (hβ : 0 < β) (hββ₂ : β < β₂) (hβ₂α₃ : β₂ ≤ α₃) (hCb : 0 ≤ Cb) (ht : 0 < t) (hts : t ≤ 4 * s)
    {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 2) {D : Vec d → ℝ} (hD0 : ∀ w, 0 ≤ D w)
    (hDm : AEMeasurable D volume) (x y : Vec d)
    (hslice : ∀ z, setMeanLpNorm volume (ball z (Real.sqrt t)) 2 D ≤
      ENNReal.ofReal (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) *
        Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t))))
    {c : ℝ} (hc : 0 ≤ c) (z : Vec d) :
    (volume (ball z (Real.sqrt t / 4)))⁻¹ * ∫⁻ w in ball z (Real.sqrt t / 4),
        ENNReal.ofReal (c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w) /
          euclideanHeatKernel (t / β) (x - w)) ^ q ≤
      ENNReal.ofReal (c * lemma819StepTwoConst d α α' * lemma819StepTwoConst d β β₂ *
        2 ^ (d : ℝ) * Cb * (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) *
        euclideanHeatKernel (s / α) (y - z)) ^ q := by
  have hs : 0 < s := by linarith
  have hβ₂ : 0 < β₂ := hβ.trans hββ₂
  have hst := Real.sqrt_pos.2 ht
  have hρ : 0 < Real.sqrt t / 4 := by positivity
  set K1 := lemma819StepTwoConst d α α' with hK1
  set K2 := lemma819StepTwoConst d β β₂ with hK2
  have hK10 : 0 < K1 := lemma819StepTwoConst_pos hα hαα'
  have hK20 : 0 < K2 := lemma819StepTwoConst_pos hβ hββ₂
  set Φsz := euclideanHeatKernel (s / α) (y - z) with hΦsz
  set Φtz := euclideanHeatKernel (t / β₂) (x - z) with hΦtz
  have hΦsz0 : 0 ≤ Φsz := euclideanHeatKernel_nonneg (div_pos hs hα).le _
  have hΦtz0 : 0 < Φtz := euclideanHeatKernel_pos_far (div_pos ht hβ₂) _
  have hKz0 : 0 ≤ c * K1 * K2 * Real.sqrt t * Φsz / Φtz := by positivity
  -- the pointwise bound on the small ball
  have hpt : ∀ w ∈ ball z (Real.sqrt t / 4),
      ENNReal.ofReal (c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w) /
          euclideanHeatKernel (t / β) (x - w)) ^ q ≤
        ENNReal.ofReal (c * K1 * K2 * Real.sqrt t * Φsz / Φtz) ^ q *
          ENNReal.ofReal (D w) ^ q := by
    intro w hw
    have hwz : euclideanNorm (w - z) < Real.sqrt t / 4 := hw
    have hsts : Real.sqrt t ≤ 2 * Real.sqrt s := by
      rw [show 2 * Real.sqrt s = Real.sqrt (4 * s) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt hts
    have hws : w ∈ ball z (Real.sqrt s) := show euclideanNorm (w - z) < Real.sqrt s by
      have := Real.sqrt_nonneg s
      linarith
    have hwt : w ∈ ball z (Real.sqrt t) := show euclideanNorm (w - z) < Real.sqrt t by linarith
    have hl := heatKernel_div_le_of_mem_ball_left hα hαα' hs y z w hws
    have hr := heatKernel_div_le_of_mem_ball_right hβ hββ₂ ht x z w hwt
    have hΦtw := euclideanHeatKernel_pos_far (d := d) (div_pos ht hβ) (x - w)
    have hΦl0 := euclideanHeatKernel_nonneg (d := d) (div_pos hs (hα.trans hαα')).le (y - w)
    have hDw := hD0 w
    have h1 : 1 ≤ K2 * euclideanHeatKernel (t / β) (x - w) / Φtz :=
      (one_le_div hΦtz0).2 hr
    have hreal : c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w) /
        euclideanHeatKernel (t / β) (x - w) ≤ c * K1 * K2 * Real.sqrt t * Φsz / Φtz * D w := by
      rw [div_le_iff₀ hΦtw]
      calc c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w)
          ≤ c * (K1 * Φsz) * (Real.sqrt t * D w) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hc)
              (mul_nonneg (Real.sqrt_nonneg _) hDw)
        _ = (c * K1 * Real.sqrt t * Φsz * D w) * 1 := by ring
        _ ≤ (c * K1 * Real.sqrt t * Φsz * D w) *
            (K2 * euclideanHeatKernel (t / β) (x - w) / Φtz) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = c * K1 * K2 * Real.sqrt t * Φsz / Φtz * D w *
            euclideanHeatKernel (t / β) (x - w) := by ring
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.ofReal_mul hKz0]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hreal) hq.le
  -- the slice bound on `B_{√t/4}(z)`
  have hDe : AEMeasurable (fun w => ENNReal.ofReal (D w)) volume := hDm.ennreal_ofReal
  have hN : normalizedLqNorm (ball z (Real.sqrt t / 4)) q (fun w => ENNReal.ofReal (D w)) ≤
      ENNReal.ofReal (2 ^ (d : ℝ) * (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) *
        Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t)))) := by
    calc normalizedLqNorm (ball z (Real.sqrt t / 4)) q (fun w => ENNReal.ofReal (D w))
        ≤ normalizedLqNorm (ball z (Real.sqrt t / 4)) 2 (fun w => ENNReal.ofReal (D w)) :=
          normalizedLqNorm_le_two (volume_ball_ne_zero_l819 z hρ) (volume_ball_ne_top_l819 z hρ)
            hq hq2 hDe
      _ ≤ ENNReal.ofReal (2 ^ (d : ℝ)) *
            normalizedLqNorm (ball z (Real.sqrt t)) 2 (fun w => ENNReal.ofReal (D w)) :=
          normalizedLqNorm_two_quarter_le_fg z ht _
      _ ≤ ENNReal.ofReal (2 ^ (d : ℝ)) * ENNReal.ofReal (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t))) :=
          mul_le_mul_right ((normalizedLqNorm_two_le_setMeanLpNorm _ hD0).trans (hslice z)) _
      _ = _ := (ENNReal.ofReal_mul (by positivity)).symm
  -- the Gaussians: `t^{1/2} t^{-d/2-1/2} e^{-α₃|x-z|²/(4t)} ≤ (4π/β₂)^{d/2} Φ(t/β₂, x - z)`
  have hG : Real.sqrt t * (t ^ (-(d : ℝ) / 2 - 1 / 2) *
      Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t))) ≤
      (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) * Φtz := by
    have e1 : (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) * ((4 * Real.pi / β₂) ^ (-(d : ℝ) / 2) *
        t ^ (-(d : ℝ) / 2) * Real.exp (-(β₂ * euclideanSq (x - z)) / (4 * t))) =
        t ^ (-(d : ℝ) / 2) * Real.exp (-(β₂ * euclideanSq (x - z)) / (4 * t)) := by
      rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add (by positivity),
        show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]
    have e2 : Real.sqrt t * (t ^ (-(d : ℝ) / 2 - 1 / 2) *
        Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t))) =
        t ^ (-(d : ℝ) / 2) * Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t)) := by
      rw [← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add ht,
        show 1 / 2 + (-(d : ℝ) / 2 - 1 / 2) = -(d : ℝ) / 2 by ring]
    rw [hΦtz, euclideanHeatKernel_div_eq_rpow_far hβ₂ ht, e1, e2]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg ht.le _)
    have hS := euclideanSq_nonneg (x - z)
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hfin : c * K1 * K2 * Real.sqrt t * Φsz / Φtz * (2 ^ (d : ℝ) *
      (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t)))) ≤
      c * K1 * K2 * 2 ^ (d : ℝ) * Cb * (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) * Φsz := by
    have e : c * K1 * K2 * Real.sqrt t * Φsz / Φtz * (2 ^ (d : ℝ) *
        (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t)))) =
        (c * K1 * K2 * 2 ^ (d : ℝ) * Cb * Φsz) * ((Real.sqrt t * (t ^ (-(d : ℝ) / 2 - 1 / 2) *
          Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t)))) / Φtz) := by ring
    rw [e]
    calc (c * K1 * K2 * 2 ^ (d : ℝ) * Cb * Φsz) * ((Real.sqrt t * (t ^ (-(d : ℝ) / 2 - 1 / 2) *
          Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t)))) / Φtz)
        ≤ (c * K1 * K2 * 2 ^ (d : ℝ) * Cb * Φsz) * (4 * Real.pi / β₂) ^ ((d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hΦtz0).2 hG) (by positivity)
      _ = _ := by ring
  calc (volume (ball z (Real.sqrt t / 4)))⁻¹ * ∫⁻ w in ball z (Real.sqrt t / 4),
        ENNReal.ofReal (c * euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * D w) /
          euclideanHeatKernel (t / β) (x - w)) ^ q
      ≤ (volume (ball z (Real.sqrt t / 4)))⁻¹ * ∫⁻ w in ball z (Real.sqrt t / 4),
          ENNReal.ofReal (c * K1 * K2 * Real.sqrt t * Φsz / Φtz) ^ q * ENNReal.ofReal (D w) ^ q :=
        mul_le_mul_right (setLIntegral_mono' (measurableSet_ball_fg z _) hpt) _
    _ = ENNReal.ofReal (c * K1 * K2 * Real.sqrt t * Φsz / Φtz) ^ q *
          normalizedLqNorm (ball z (Real.sqrt t / 4)) q (fun w => ENNReal.ofReal (D w)) ^ q := by
        rw [normalizedLqNorm_rpow_self _ hq, lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top)]
        ring
    _ ≤ ENNReal.ofReal (c * K1 * K2 * Real.sqrt t * Φsz / Φtz) ^ q *
          ENNReal.ofReal (2 ^ (d : ℝ) * (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t)))) ^ q :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hN hq.le) _
    _ = ENNReal.ofReal (c * K1 * K2 * Real.sqrt t * Φsz / Φtz * (2 ^ (d : ℝ) *
          (Cb * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α₃ * euclideanSq (x - z)) / (4 * t))))) ^ q := by
        rw [ENNReal.ofReal_mul hKz0, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    _ ≤ _ := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hfin) hq.le

/-- **(8.67) for the Green function, `t ≤ 4s`** (AKM 20584-20600): for `R ≥ √t` and `q ∈ (0, 2]`,
with `α' = ½(α + β)`,
`⨍_{B_R(x)} h^q ≤ 2^d ⨍_{z ∈ B_R(x)} (C Φ(s/α, y - z))^q`,
`h(w) = (β/α')^{d/2} Φ(s/α', y - w) t^{1/2} |∇_y P(t, x, w)| / Φ(t/β, x - w)`.
The first inequality of (8.65) on the balls `B_{√t/4}(z)` (`lintegral_ball_le_average_balls`) and
`average_ratio_grad_le_fg`.

Filled gap: (AKM 20589-20592) the slice norm on `B_{√t/4}(z)` at the time `t` from the cylinder
`Q_{√t/2}(t, z)`: Lemma 8.2 (8.10) at the exact time `t` by the 8.5-c (i) argument; the print cites
only the computation of (8.65). Here it is the bound on `B_{√t}(z)` of `green_slice_dy_sqrt` (which
contains that step), after Hölder and two doublings. -/
theorem average_green_grad_fg {Λ α β α₁ K : ℝ} (hd : 2 ≤ d) (hα : 0 < α)
    (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → t ≤ 4 * s → ∀ q : ℝ, 0 < q → q ≤ 2 →
      ∀ R : ℝ, Real.sqrt t ≤ R →
        (volume (ball x R))⁻¹ * ∫⁻ w in ball x R,
            ENNReal.ofReal ((β / ((α + β) / 2)) ^ ((d : ℝ) / 2) *
              euclideanHeatKernel (s / ((α + β) / 2)) (y - w) *
              (Real.sqrt t * euclideanNorm (DyP t x w)) /
              euclideanHeatKernel (t / β) (x - w)) ^ q ≤
          2 ^ d * ((volume (ball x R))⁻¹ * ∫⁻ z in ball x R,
            ENNReal.ofReal (C * euclideanHeatKernel (s / α) (y - z)) ^ q) := by
  have hβ : 0 < β := hα.trans hαβ
  set α' := (α + β) / 2 with hα'
  have hαα' : α < α' := by rw [hα']; linarith
  set β₂ := β + (α₁ - β) / 3 with hβ₂
  set α₃ := β + 2 * (α₁ - β) / 3 with hα₃
  have hββ₂ : β < β₂ := by rw [hβ₂]; linarith
  have hβ₂α₃ : β₂ ≤ α₃ := by rw [hβ₂, hα₃]; linarith
  have hα₃0 : 0 < α₃ := by rw [hα₃]; linarith
  have hα₃α₁ : α₃ < α₁ := by rw [hα₃]; linarith
  obtain ⟨Cb, hCb, hb⟩ := green_slice_dy_sqrt (d := d) (Λ := Λ) hd hα₃0 hα₃α₁ hK
  have hc0 : 0 ≤ (β / α') ^ ((d : ℝ) / 2) := by positivity
  refine ⟨(β / α') ^ ((d : ℝ) / 2) * lemma819StepTwoConst d α α' *
    lemma819StepTwoConst d β β₂ * 2 ^ (d : ℝ) * Cb * (4 * Real.pi / β₂) ^ ((d : ℝ) / 2),
    by have := lemma819StepTwoConst_pos (d := d) hα hαα'
       have := lemma819StepTwoConst_pos (d := d) hβ hββ₂
       positivity,
    fun a P DxP DyP DDP hP hR hE8 x y t s ht hts q hq hq2 R hR' => ?_⟩
  have hst := Real.sqrt_pos.2 ht
  have hρ : 0 < Real.sqrt t / 4 := by positivity
  have hρR : Real.sqrt t / 4 ≤ R := by linarith
  have hDm : AEMeasurable (fun w => euclideanNorm (DyP t x w)) volume :=
    continuous_euclideanNorm_fg.measurable.comp_aemeasurable (aemeasurable_greenDyP hR x ht)
  have hhm : AEMeasurable (fun w => ENNReal.ofReal ((β / α') ^ ((d : ℝ) / 2) *
      euclideanHeatKernel (s / α') (y - w) * (Real.sqrt t * euclideanNorm (DyP t x w)) /
      euclideanHeatKernel (t / β) (x - w)) ^ q) volume :=
    ((((continuous_const.mul (continuous_euclideanHeatKernel_sub_far (s / α') y)).measurable
      |>.aemeasurable).mul (continuous_const.measurable.aemeasurable.mul hDm)).div
      (continuous_euclideanHeatKernel_sub_far (t / β) x).measurable.aemeasurable
      |>.ennreal_ofReal).pow_const q
  refine (lintegral_ball_le_average_balls hρ hρR x hhm).trans ?_
  refine mul_le_mul_right (mul_le_mul_right (lintegral_mono fun z => ?_) _) _
  exact average_ratio_grad_le_fg hα hαα' hβ hββ₂ hβ₂α₃ hCb.le ht hts hq hq2
    (fun w => Real.sqrt_nonneg _) hDm x y (fun z => hb a P DxP DyP DDP hP hR hE8 x z t ht) hc0 z

end Eq867

/-! ## The `∇_y P` term of the `B_{r√t}(x)` branch, `t ≤ 4s` -/

section GradTerm

/-- **The `∇_y P` term of Step 4, `p ∈ [2, ∞)`, `t ≤ 4s`** (AKM 20538-20603, as printed for
`t ≤ 4s`; the case `t > 4s` is erratum 8.19-g): with `q = p/(p - 1)`,
`∫ Φ(s/β, y - z) |g(z)| t^{1/2} |∇_y P(t, x, z)| dz
  ≤ C ((t+s)/s)^{d/(2p)} (t + s)^{-d/2} e^{-α|x-y|²/(4(t+s))}
    (∫_1^∞ r^{d+1} e^{-p(β-α)r²/8} ‖g‖^p_{L̲^p(B_{r√t}(x))} dr)^{1/p}`.
The factorization of Step 4 with `α' = ½(α + β)` (`g̃ = e^{-(β-α')|· - y|²/(4s)} g`, `|g̃| ≤ |g|`),
(8.67) (`average_green_grad_fg`), and (8.66) with the end of Step 3. -/
theorem lemma819_far_grad_finite {Λ α β α₁ K p q : ℝ} (hd : 2 ≤ d) (hα : 0 < α)
    (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) (hpq : p.HolderConjugate q) (hq2 : q ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → t ≤ 4 * s → ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt t * euclideanNorm (DyP t x z))) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p))) *
            (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
                Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
              normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p)) := by
  have hβ : 0 < β := hα.trans hαβ
  have hp := hpq.pos
  have hq := hpq.symm.pos
  have hα'0 : 0 < (α + β) / 2 := by linarith
  have hα'β : (α + β) / 2 < β := by linarith
  obtain ⟨C1, hC1, hloc⟩ := average_green_grad_fg (Λ := Λ) hd hα hαβ hβα₁ hK
  obtain ⟨CG, hCG, hgen⟩ := lintegral_far_of_average_bound_finite (d := d) (by omega) hα hαβ hpq
  have hM0 : 0 ≤ 2 ^ d * (C1 ^ q * q ^ (-(d : ℝ) / 2) *
      (4 * Real.pi / α) ^ (-((q - 1) * d) / 2)) := by positivity
  refine ⟨CG * (2 ^ d * (C1 ^ q * q ^ (-(d : ℝ) / 2) *
      (4 * Real.pi / α) ^ (-((q - 1) * d) / 2))) ^ (1 / q), by positivity,
    fun a P DxP DyP DDP hP hR hE8 x y t s ht hts g hg => ?_⟩
  have hs : 0 < s := by linarith
  have hst := Real.sqrt_pos.2 ht
  set gt : Vec d → ℝ := fun z =>
    Real.exp (-((β - (α + β) / 2) * euclideanSq (z - y)) / (4 * s)) * g z with hgt
  have hgtm : Measurable gt :=
    ((by unfold euclideanSq dot; fun_prop : Continuous fun z : Vec d =>
      Real.exp (-((β - (α + β) / 2) * euclideanSq (z - y)) / (4 * s))).measurable).mul hg
  set H : Vec d → ℝ≥0∞ := fun w => ENNReal.ofReal ((β / ((α + β) / 2)) ^ ((d : ℝ) / 2) *
    euclideanHeatKernel (s / ((α + β) / 2)) (y - w) *
    (Real.sqrt t * euclideanNorm (DyP t x w)) / euclideanHeatKernel (t / β) (x - w)) with hH
  have hDm : AEMeasurable (fun w => euclideanNorm (DyP t x w)) volume :=
    continuous_euclideanNorm_fg.measurable.comp_aemeasurable (aemeasurable_greenDyP hR x ht)
  have hHm : AEMeasurable H volume :=
    (((continuous_const.mul (continuous_euclideanHeatKernel_sub_far _ y)).measurable
      |>.aemeasurable).mul (continuous_const.measurable.aemeasurable.mul hDm)).div
      (continuous_euclideanHeatKernel_sub_far (t / β) x).measurable.aemeasurable
      |>.ennreal_ofReal
  have e2 : ENNReal.ofReal (2 ^ d) = 2 ^ d := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hball : ∀ r : ℝ, 1 < r →
      (volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), H w ^ q ≤
        ENNReal.ofReal (2 ^ d * (C1 ^ q * q ^ (-(d : ℝ) / 2) *
            (4 * Real.pi / α) ^ (-((q - 1) * d) / 2)) * s ^ (-((q - 1) * d) / 2)) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
            ENNReal.ofReal (euclideanHeatKernel (s / (q * α)) (w - y))) := by
    intro r hr
    have hR' : Real.sqrt t ≤ r * Real.sqrt t := le_mul_of_one_le_left hst.le hr.le
    refine (hloc a P DxP DyP DDP hP hR hE8 x y t s ht hts q hq hq2 _ hR').trans (le_of_eq ?_)
    simp_rw [ofReal_mul_heatKernel_rpow_fg hC1.le hs hα hq y]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      show 2 ^ d * (C1 ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi / α) ^ (-((q - 1) * d) / 2)) *
          s ^ (-((q - 1) * d) / 2) = 2 ^ d * (C1 ^ q * q ^ (-(d : ℝ) / 2) *
            (4 * Real.pi / α) ^ (-((q - 1) * d) / 2) * s ^ (-((q - 1) * d) / 2)) by ring,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ d), e2]
    ring
  have hY : (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
        Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
        normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖gt z‖ₑ) ^ p) ^ (1 / p) ≤
      (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
        Real.exp (-(p * (β - α) * r ^ 2) / 8)) *
        normalizedLqNorm (ball x (r * Real.sqrt t)) p (fun z => ‖g z‖ₑ) ^ p) ^ (1 / p) :=
    ENNReal.rpow_le_rpow (lintegral_mono fun r => mul_le_mul_right (ENNReal.rpow_le_rpow
      (normalizedLqNorm_mono_far _ hp.le fun z =>
        enorm_exp_mul_le_far (exponent_nonpos_far hα'β hs (z - y)) (g z)) hp.le) _)
      (one_div_nonneg.2 hp.le)
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt t * euclideanNorm (DyP t x z)))
      = ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / β) (x - z)) * (‖gt z‖ₑ * H z) :=
        lintegral_congr fun z => heatKernel_mul_eq_far hα'0 hβ hs ht x y z (g z) _
    _ ≤ _ := hgen x y t s _ ht hs hM0 gt hgtm H hHm hball
    _ ≤ _ := mul_le_mul_right (mul_le_mul_right hY _) _

/-- **The `∇_y P` term of Step 4, `p = ∞`, `t ≤ 4s`** (Hölder with `q = 1`, plan E7):
`∫ Φ(s/β, y - z) |g(z)| t^{1/2} |∇_y P(t, x, z)| dz ≤ C (t + s)^{-d/2} e^{-α|x-y|²/(4(t+s))}
  sup_{r ≥ 1} e^{-(β-α)r²/8} ‖g‖_{L^∞(B_{r√t}(x))}`. -/
theorem lemma819_far_grad_top {Λ α β α₁ K : ℝ} (hd : 2 ≤ d) (hα : 0 < α)
    (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → t ≤ 4 * s → ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt t * euclideanNorm (DyP t x z))) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) := by
  have hβ : 0 < β := hα.trans hαβ
  have hα'0 : 0 < (α + β) / 2 := by linarith
  have hα'β : (α + β) / 2 < β := by linarith
  obtain ⟨C1, hC1, hloc⟩ := average_green_grad_fg (Λ := Λ) hd hα hαβ hβα₁ hK
  obtain ⟨CG, hCG, hgen⟩ := lintegral_far_of_average_bound_top (d := d) (by omega) hα hαβ
  refine ⟨CG * (2 ^ d * C1), by positivity,
    fun a P DxP DyP DDP hP hR hE8 x y t s ht hts g hg => ?_⟩
  have hs : 0 < s := by linarith
  have hst := Real.sqrt_pos.2 ht
  set gt : Vec d → ℝ := fun z =>
    Real.exp (-((β - (α + β) / 2) * euclideanSq (z - y)) / (4 * s)) * g z with hgt
  have hgtm : Measurable gt :=
    ((by unfold euclideanSq dot; fun_prop : Continuous fun z : Vec d =>
      Real.exp (-((β - (α + β) / 2) * euclideanSq (z - y)) / (4 * s))).measurable).mul hg
  set H : Vec d → ℝ≥0∞ := fun w => ENNReal.ofReal ((β / ((α + β) / 2)) ^ ((d : ℝ) / 2) *
    euclideanHeatKernel (s / ((α + β) / 2)) (y - w) *
    (Real.sqrt t * euclideanNorm (DyP t x w)) / euclideanHeatKernel (t / β) (x - w)) with hH
  have hDm : AEMeasurable (fun w => euclideanNorm (DyP t x w)) volume :=
    continuous_euclideanNorm_fg.measurable.comp_aemeasurable (aemeasurable_greenDyP hR x ht)
  have hHm : AEMeasurable H volume :=
    (((continuous_const.mul (continuous_euclideanHeatKernel_sub_far _ y)).measurable
      |>.aemeasurable).mul (continuous_const.measurable.aemeasurable.mul hDm)).div
      (continuous_euclideanHeatKernel_sub_far (t / β) x).measurable.aemeasurable
      |>.ennreal_ofReal
  have e2 : ENNReal.ofReal (2 ^ d) = 2 ^ d := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hball : ∀ r : ℝ, 1 < r →
      (volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t), H w ≤
        ENNReal.ofReal (2 ^ d * C1) *
          ((volume (ball x (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball x (r * Real.sqrt t),
            ENNReal.ofReal (euclideanHeatKernel (s / α) (w - y))) := by
    intro r hr
    have hR' : Real.sqrt t ≤ r * Real.sqrt t := le_mul_of_one_le_left hst.le hr.le
    have h1 := hloc a P DxP DyP DDP hP hR hE8 x y t s ht hts 1 one_pos one_le_two _ hR'
    simp only [ENNReal.rpow_one] at h1
    refine h1.trans (le_of_eq ?_)
    have e3 : ∀ z, ENNReal.ofReal (C1 * euclideanHeatKernel (s / α) (y - z)) =
        ENNReal.ofReal C1 * ENNReal.ofReal (euclideanHeatKernel (s / α) (z - y)) := fun z => by
      rw [ENNReal.ofReal_mul hC1.le, euclideanHeatKernel_sub_comm_far _ y z]
    simp_rw [e3]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ d), e2]
    ring
  have hS : (⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
        eLpNorm gt ∞ (volume.restrict (ball x (r * Real.sqrt t)))) ≤
      ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
        eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) :=
    iSup₂_mono fun r _ => mul_le_mul_right (eLpNorm_mono hgtm.aestronglyMeasurable fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact abs_exp_mul_le_far (exponent_nonpos_far hα'β hs (z - y)) (g z)) _
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt t * euclideanNorm (DyP t x z)))
      = ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / β) (x - z)) * (‖gt z‖ₑ * H z) :=
        lintegral_congr fun z => heatKernel_mul_eq_far hα'0 hβ hs ht x y z (g z) _
    _ ≤ _ := hgen x y t s _ ht hs (by positivity) gt hgtm H hHm hball
    _ ≤ _ := mul_le_mul_right hS _

end GradTerm

/-! ## The `B_{r√s}(y)` branch for `p = ∞` -/

section NearTop

/-- **The `B_{r√s}(y)` branch of (8.60) for `p = ∞`** (AKM 20458-20537 with Hölder at `q = 1`,
plan E7): for `t > 0`, `s ≥ X(y)²` and measurable `g`,
`(Φ(s/β, ·) ∗ (|g| (|P(t, x, ·)| + t^{1/2} |∇_y P(t, x, ·)|)))(y)
  ≤ C (t + s)^{-d/2} exp(-α|x - y|²/(4(t + s))) sup_{r ≥ 1} e^{-(β-α)r²/8} ‖g‖_{L^∞(B_{r√s}(y))}`.
(8.61) at the centre `y` and Hölder with `q = 1` (`lintegral_heatKernel_mul_le_sup_far`); (8.65) with
`q = 1` for `t^{1/2} ∇_y P` (`lemma819_eq865_green`) and the Nash–Aronson bound for `P`; the end of
Step 3 (`lintegral_average_le_heatKernel_far` at the centre `y`, scale `s`, `σ = t/α`). -/
theorem lemma819_near_top (d : ℕ) (Λ α β α₁ K CL : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hα : 0 < α)
    (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K → (∀ x, 1 ≤ X x) →
      (∀ x z, |X x - X z| ≤ euclideanNorm (x - z)) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          greenTailLpNorm ∞ (β - α) (Real.sqrt s) y g := by
  have hβ : 0 < β := hα.trans hαβ
  have hαα₁ : α < α₁ := hαβ.trans hβα₁
  have hd0 : 0 < d := by omega
  obtain ⟨C65, hC65, h65⟩ := lemma819_eq865_green d Λ α α₁ K CL hd hΛ hα hαα₁ hK hCL
  obtain ⟨CA, hCA, hA⟩ := lintegral_heatKernel_mul_le_sup_far (d := d) (by omega) hα hαβ
  obtain ⟨CB, hCB, hB⟩ := lintegral_average_le_heatKernel_far (d := d) (by omega) hα
  have hc₁0 : 0 < (K + C65) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) := by positivity
  refine ⟨CA * ((K + C65) * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) * CB *
      (4 * Real.pi / α) ^ (-(d : ℝ) / 2), by positivity,
    fun a P DxP DyP DDP X hP hR hNA hE8 hX1 hXlip hXL x y t s ht hs g hg => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by nlinarith [hX1 y] : (0 : ℝ) < X y ^ 2) hs
  have hu : 0 < t + s := by linarith
  have hst := Real.sqrt_pos.2 hs0
  have hPm : AEMeasurable (fun z => P t x z) volume := by
    have h := ((hR.2.1 t x ht) ⟨0, hd0⟩).1.aestronglyMeasurable
    rw [Measure.restrict_univ] at h
    exact h.aemeasurable
  have hDm : AEMeasurable (fun w => euclideanNorm (DyP t x w)) volume :=
    continuous_euclideanNorm_fg.measurable.comp_aemeasurable (aemeasurable_greenDyP hR x ht)
  set fP : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal |P t x z| with hfP
  set fD : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.sqrt t * euclideanNorm (DyP t x z))
    with hfD
  have hfPm : AEMeasurable fP volume :=
    (continuous_abs.measurable.comp_aemeasurable hPm).ennreal_ofReal
  have hfDm : AEMeasurable fD volume :=
    (continuous_const.measurable.aemeasurable.mul hDm).ennreal_ofReal
  set Ψ : Vec d → ℝ≥0∞ := fun w => ENNReal.ofReal (euclideanHeatKernel (t / α) (w - x)) with hΨ
  -- `t^{-d/2} e^{-α|z-x|²/(4t)} = (4π/α)^{d/2} Φ(t/α, z - x)`
  have hgauss : ∀ z : Vec d, t ^ (-(d : ℝ) / 2) *
      Real.exp (-(1 * α * euclideanSq (z - x)) / (4 * t)) =
      (4 * Real.pi / α) ^ ((d : ℝ) / 2) * euclideanHeatKernel (t / α) (z - x) := by
    intro z
    rw [euclideanHeatKernel_div_eq_rpow_far hα ht, one_mul, ← mul_assoc, ← mul_assoc,
      ← Real.rpow_add (by positivity), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul]
  -- the bound of the averages on `B_R(y)`, `R ≥ √s`
  have hball : ∀ r : ℝ, 1 < r →
      (volume (ball y (r * Real.sqrt s)))⁻¹ * ∫⁻ w in ball y (r * Real.sqrt s), (fP w + fD w) ≤
        ENNReal.ofReal ((K + C65) * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
          ((volume (ball y (r * Real.sqrt s)))⁻¹ * ∫⁻ w in ball y (r * Real.sqrt s), Ψ w) := by
    intro r hr
    set R := r * Real.sqrt s with hRdef
    have hR' : Real.sqrt s ≤ R := le_mul_of_one_le_left hst.le hr.le
    -- the `P` term: Nash–Aronson
    have hP1 : (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, fP w ≤
        ENNReal.ofReal (K * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
          ((volume (ball y R))⁻¹ * ∫⁻ w in ball y R, Ψ w) := by
      calc (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, fP w
          ≤ (volume (ball y R))⁻¹ * ∫⁻ w in ball y R,
              ENNReal.ofReal (K * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) * Ψ w := by
            refine mul_le_mul_right (lintegral_mono fun w => ?_) _
            simp only [hfP, hΨ]
            rw [← ENNReal.ofReal_mul (by positivity), euclideanHeatKernel_sub_comm_far _ w x]
            exact ENNReal.ofReal_le_ofReal
              (abs_le_heatKernel_of_nashAronson_far hNA hK.le hα hαα₁.le ht x w)
        _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; ring
    -- the gradient term: (8.65) with `q = 1`
    have hD1 : (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, fD w ≤
        ENNReal.ofReal (C65 * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
          ((volume (ball y R))⁻¹ * ∫⁻ w in ball y R, Ψ w) := by
      have h1 := h65 a P DxP DyP DDP X hP hR hNA hE8 hX1 hXlip hXL x y t s R 1 ht one_pos one_le_two
        hs hR'
      rw [normalizedLqNorm_rpow_self _ one_pos] at h1
      simp only [ENNReal.rpow_one, sub_self, neg_zero, zero_mul, zero_div, Real.rpow_zero,
        mul_one] at h1
      simp_rw [hgauss, ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤
        4 * Real.pi / α) ((d : ℝ) / 2))] at h1
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
      have e : (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, fD w =
          ENNReal.ofReal (Real.sqrt t) * ((volume (ball y R))⁻¹ *
            ∫⁻ w in ball y R, ENNReal.ofReal (euclideanNorm (DyP t x w))) := by
        simp only [hfD]
        simp_rw [ENNReal.ofReal_mul (Real.sqrt_nonneg t)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        ring
      rw [e]
      calc ENNReal.ofReal (Real.sqrt t) * ((volume (ball y R))⁻¹ *
            ∫⁻ w in ball y R, ENNReal.ofReal (euclideanNorm (DyP t x w)))
          ≤ ENNReal.ofReal (Real.sqrt t) * (ENNReal.ofReal (C65 * t ^ (-1 / 2 : ℝ)) *
              ((volume (ball y R))⁻¹ * (ENNReal.ofReal ((4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
                ∫⁻ w in ball y R, Ψ w))) := mul_le_mul_right h1 _
        _ = ENNReal.ofReal (Real.sqrt t * (C65 * t ^ (-1 / 2 : ℝ)) *
              (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
              ((volume (ball y R))⁻¹ * ∫⁻ w in ball y R, Ψ w) := by
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.sqrt t * (C65 * t ^ (-1 / 2 : ℝ))),
              ENNReal.ofReal_mul (Real.sqrt_nonneg t), ENNReal.ofReal_mul hC65.le]
            ring
        _ = _ := by
            congr 2
            rw [Real.sqrt_eq_rpow, mul_comm C65, ← mul_assoc, ← Real.rpow_add ht,
              show (1 / 2 : ℝ) + -1 / 2 = 0 by ring, Real.rpow_zero, one_mul]
    calc (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, (fP w + fD w)
        = (volume (ball y R))⁻¹ * (∫⁻ w in ball y R, fP w) +
            (volume (ball y R))⁻¹ * ∫⁻ w in ball y R, fD w := by
          rw [lintegral_add_left' hfPm.restrict, mul_add]
      _ ≤ ENNReal.ofReal (K * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
            ((volume (ball y R))⁻¹ * ∫⁻ w in ball y R, Ψ w) +
          ENNReal.ofReal (C65 * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
            ((volume (ball y R))⁻¹ * ∫⁻ w in ball y R, Ψ w) := add_le_add hP1 hD1
      _ = _ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have hHm : AEMeasurable (fun w => fP w + fD w) volume := hfPm.add hfDm
  have hX := hB s hs0 y x (t / α) (div_pos ht hα) (fun w => fP w + fD w) _ hball
  have hsplit : ∀ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
      (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) =
      ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * (‖g z‖ₑ * (fP z + fD z)) := by
    intro z
    have hΦ := euclideanHeatKernel_nonneg (div_pos hs0 hβ).le (y - z)
    simp only [hfP, hfD]
    rw [← ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg t)
        (show 0 ≤ euclideanNorm (DyP t x z) from Real.sqrt_nonneg _)),
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hΦ,
      mul_assoc]
  have hΦ : euclideanHeatKernel (s / α + t / α) (y - x) =
      (4 * Real.pi / α) ^ (-(d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) := by
    rw [show s / α + t / α = (t + s) / α by ring, euclideanHeatKernel_div_eq_rpow_far hα hu,
      euclideanSq_sub_comm_far y x]
  unfold greenTailLpNorm
  simp only [↓reduceIte]
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z)))
      = ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) * (‖g z‖ₑ * (fP z + fD z)) :=
        lintegral_congr hsplit
    _ ≤ ENNReal.ofReal CA *
          (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(α * r ^ 2) / 4)) *
            ((volume (ball y (r * Real.sqrt s)))⁻¹ *
              ∫⁻ w in ball y (r * Real.sqrt s), (fP w + fD w))) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball y (r * Real.sqrt s))) :=
        hA s hs0 y g hg _ hHm
    _ ≤ ENNReal.ofReal CA * (ENNReal.ofReal ((K + C65) * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
          ENNReal.ofReal CB * ENNReal.ofReal (euclideanHeatKernel (s / α + t / α) (y - x))) *
          ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
            eLpNorm g ∞ (volume.restrict (ball y (r * Real.sqrt s))) :=
        mul_le_mul_left (mul_le_mul_right hX _) _
    _ = _ := by
        rw [hΦ, ← ENNReal.ofReal_mul hc₁0.le, ← ENNReal.ofReal_mul (mul_nonneg hc₁0.le hCB.le),
          ← ENNReal.ofReal_mul hCA.le]
        congr 2
        ring

end NearTop

end QSH
