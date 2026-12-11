import QuantitativeStochasticHomogenization.AppD.RemarkD6Statements
import QuantitativeStochasticHomogenization.AppD.RemarkD6Integer
import QuantitativeStochasticHomogenization.AppD.PropositionD1Integer
import QuantitativeStochasticHomogenization.Ch04.Sec06.MeyersGaussianInputs

/-!
# Remark D.6, (D.26) for `p > 2`: the local version of Proposition D.1 with the weight `Ψ`

Armstrong–Kuusi–Mourrat, Remark D.6 (AKM.txt 30074-30117), with the printed proof of the first
inequality of (D.1) (Step 2 of Proposition D.1, AKM.txt 29794-29915). The weight is
`Ψ(x) = exp(-|x|) = expWeight x`.

This file follows the plan of the c38 report: the route of the `p = 2` file
(AppD/RemarkD6Integer.lean) with the `p > 2` tools of AppD/PropositionD1Integer.lean
(`lintegral_remainder_heatSquare_le`, `enorm_heatFlow_tau_le`).

## The weighted heat flow
* `rpow_lintegral_heatKernel_le`: Jensen for the probability kernel `Φ(s, x - ·)`;
* `lintegral_expWeight_rpow_heatKernel_le` (FILL): `∫ Ψ (Φ(s) ∗ V)^p ≤ 2^{d/2} e² ∫ Ψ V^p`;
* `lintegral_expWeight_heatFlow_tau_le` (FILL): the time `τ = 3/8` of (D.24) in `L^p(Ψ)`;
* `lintegral_expWeight_heatFlow_half_le` (FILL): the contraction from `τ` to `1/2` in `L^p(Ψ)`.

## The remainder (D.23) and the boundary terms (D.24), `q = p/(p - 1)`
* `lintegral_remainder_weighted_le`: (D.22) at `s/2`, Cauchy–Schwarz in `s`, Hölder in `x` with
  `Ψ^{1/p} Ψ^{-1/p}`;
* `lintegral_remainder_test_weighted_le`: the test side in `L^q(Ψ^{1-q})`, by Proposition D.2
  (`propositionD2_integer`, (D.3) for `q < 2`) near `B₂` and the Gaussian decay away from `B₂`;
* `enorm_integral_mul_heatSmooth_one_le_Lp`, `lintegral_boundary_test_weighted_le`: the terms
  `j < k` at `t = 1`, split at `1/2`.

## (D.26)
* `enorm_integral_mul_le_heatSquare_Lp`: the pairing with a test of the unit ball of `W^{m,q}(B₁)`;
  the Taylor order is `k = ⌊m/2⌋ + 1`: AKM.txt 29806 prints "k − 1 ⩽ 2α < k", where "2α" is the
  fraction `α/2`, as "2t" is `t/2` in (D.22);
* `remarkD6_D26 : remarkD6_D26_statement d`.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The weighted heat flow -/

/-- **Jensen's inequality for the heat kernel at one point**:
`(∫ Φ(s, x - y) V(y) dy)^p ≤ ∫ Φ(s, x - y) V(y)^p dy` for `p > 1` (`Φ(s, x - ·)` is a
probability density). -/
theorem rpow_lintegral_heatKernel_le {s : ℝ} (hs : 0 < s) {p : ℝ} (hp : 1 < p)
    {V : Vec d → ℝ≥0∞} (hV : Measurable V) (x : Vec d) :
    (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (x - y)) * V y) ^ p ≤
      ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (x - y)) * V y ^ p := by
  have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
  set q := p / (p - 1) with hq
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  set K : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (euclideanHeatKernel s z) with hK
  have hKm : Measurable K := (continuous_euclideanHeatKernel s).measurable.ennreal_ofReal
  have hKx : ∫⁻ y, K (x - y) = 1 := by
    have h : ∀ y, K (x - y) = ENNReal.ofReal (euclideanHeatKernel s (y - x)) := fun y => by
      rw [hK]
      simp only
      rw [← euclideanHeatKernel_neg, neg_sub]
    simp_rw [h]
    exact lintegral_euclideanHeatKernel_sub hs x
  have h1pq : 1 / p + 1 / q = 1 := by
    rw [one_div, one_div]
    exact hpq.inv_add_inv_eq_one
  have hf : AEMeasurable (fun y => K (x - y) ^ (1 / p) * V y) volume :=
    (((hKm.comp (measurable_const.sub measurable_id)).pow_const _).mul hV).aemeasurable
  have hg : AEMeasurable (fun y => K (x - y) ^ (1 / q)) volume :=
    ((hKm.comp (measurable_const.sub measurable_id)).pow_const _).aemeasurable
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf hg
  simp only [Pi.mul_apply] at hH
  have e1 : ∀ y, K (x - y) ^ (1 / p) * V y * K (x - y) ^ (1 / q) = K (x - y) * V y := fun y => by
    rw [mul_comm (K (x - y) ^ (1 / p)), mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _
      hpq.one_div_nonneg hpq.symm.one_div_nonneg, h1pq, ENNReal.rpow_one, mul_comm]
  have e2 : ∀ y, (K (x - y) ^ (1 / p) * V y) ^ p = K (x - y) * V y ^ p := fun y => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  have e3 : ∀ y, (K (x - y) ^ (1 / q)) ^ q = K (x - y) := fun y => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  simp only [e1, e2, e3, hKx, ENNReal.one_rpow, mul_one] at hH
  calc (∫⁻ y, K (x - y) * V y) ^ p
      ≤ ((∫⁻ y, K (x - y) * V y ^ p) ^ (1 / p)) ^ p := ENNReal.rpow_le_rpow hH hp0.le
    _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- **The heat kernel contracts `L^p(Ψ)`**: for `0 < s ≤ 1` and `p > 1`,
`∫ Ψ(x) (∫ Φ(s, x - y) V(y) dy)^p dx ≤ 2^{d/2} e² ∫ Ψ V^p`.

FILL: the book uses "the heat kernel contracts `L^p`-norms" (AKM.txt 29891) and Remark D.6 replaces
`L^p(ℝ^d)` by `L^p(Ψ)` (AKM.txt 30076-30077) without saying how the contraction carries over. In
`L^p(Ψ)` it holds up to a constant: Jensen at each point (`rpow_lintegral_heatKernel_le`) and
`∫ Ψ(x) Φ(s, y - x) dx ≤ 2^{d/2} e^{2s} Ψ(y)` (`lintegral_expWeight_mul_heatKernel_le`). -/
theorem lintegral_expWeight_rpow_heatKernel_le {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) {p : ℝ}
    (hp : 1 < p) {V : Vec d → ℝ≥0∞} (hV : Measurable V) :
    ∫⁻ x, ENNReal.ofReal (expWeight x) *
        (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (x - y)) * V y) ^ p ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
        ∫⁻ y, ENNReal.ofReal (expWeight y) * V y ^ p := by
  have hK : 2 ^ ((d : ℝ) / 2) * Real.exp (2 * s) ≤ 2 ^ ((d : ℝ) / 2) * Real.exp 2 :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hm : Measurable fun z : Vec d × Vec d => ENNReal.ofReal (expWeight z.1) *
      (ENNReal.ofReal (euclideanHeatKernel s (z.1 - z.2)) * V z.2 ^ p) :=
    (ENNReal.measurable_ofReal.comp (measurable_expWeight.comp measurable_fst)).mul
      ((ENNReal.measurable_ofReal.comp ((contDiff_euclideanHeatKernel s).continuous.measurable.comp
        (measurable_fst.sub measurable_snd))).mul ((hV.pow_const p).comp measurable_snd))
  calc ∫⁻ x, ENNReal.ofReal (expWeight x) *
        (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (x - y)) * V y) ^ p
      ≤ ∫⁻ x, ENNReal.ofReal (expWeight x) *
          ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (x - y)) * V y ^ p :=
        lintegral_mono fun x => mul_le_mul' le_rfl (rpow_lintegral_heatKernel_le hs hp hV x)
    _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (expWeight x) *
          (ENNReal.ofReal (euclideanHeatKernel s (x - y)) * V y ^ p) :=
        lintegral_congr fun x => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (expWeight x) *
          (ENNReal.ofReal (euclideanHeatKernel s (x - y)) * V y ^ p) :=
        lintegral_lintegral_swap (f := fun x y => ENNReal.ofReal (expWeight x) *
          (ENNReal.ofReal (euclideanHeatKernel s (x - y)) * V y ^ p)) hm.aemeasurable
    _ = ∫⁻ y, V y ^ p * ∫⁻ x, ENNReal.ofReal (expWeight x) *
          ENNReal.ofReal (euclideanHeatKernel s (y - x)) := by
        refine lintegral_congr fun y => ?_
        have hmx : Measurable fun x : Vec d =>
            ENNReal.ofReal (expWeight x) * ENNReal.ofReal (euclideanHeatKernel s (y - x)) :=
          measurable_expWeight.ennreal_ofReal.mul
            ((contDiff_euclideanHeatKernel s).continuous.measurable.comp
              (measurable_const.sub measurable_id)).ennreal_ofReal
        rw [← lintegral_const_mul _ hmx]
        refine lintegral_congr fun x => ?_
        rw [← euclideanHeatKernel_neg s (x - y), neg_sub]
        ring
    _ ≤ ∫⁻ y, V y ^ p * ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2 * expWeight y) :=
        lintegral_mono fun y => mul_le_mul' le_rfl ((lintegral_expWeight_mul_heatKernel_le hs y).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK (expWeight_pos y).le)))
    _ = ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
          ∫⁻ y, ENNReal.ofReal (expWeight y) * V y ^ p := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_mul (by positivity)]
        ring

/-- **The time `τ = 3/8` of (D.24) in `L^p(Ψ)`**:
`∫ Ψ |u ∗ Φ(τ, ·)|^p ≤ C ∫ Ψ (∫_0^1 t^α |u ∗ Φ(t, ·)|² dt/t)^{p/2}`.

FILL: the book says "we can find τ ∈ (1/4, 1/2) such that ‖u ∗ Φ(τ, ·)‖_{L^p} ⩽ C ‖(∫_0^1 t^α
|u ∗ Φ(t, ·)|² dt/t)^{1/2}‖_{L^p}" (AKM.txt 29884-29890), and Remark D.6 puts `L^p(Ψ)` in place of
`L^p` (AKM.txt 30076-30077). For `p > 2` averaging in `t` alone does not give it; as for
`lintegral_heatFlow_tau_le` (AppD/PropositionD1Integer.lean), the step uses the heat semigroup
(`enorm_heatFlow_tau_le`: `u ∗ Φ(τ)` is the average over `t ∈ (1/4, 5/16)` of `Φ(τ - t) ∗ (u ∗ Φ(t))`,
then Cauchy–Schwarz in `t`), and then the contraction of `L^p(Ψ)` by `Φ(1/8)`
(`lintegral_expWeight_rpow_heatKernel_le`, itself a FILL). -/
theorem lintegral_expWeight_heatFlow_tau_le {α : ℕ} (hα : 1 ≤ α) {p : ℝ} (hp : 1 < p)
    {U : ℝ → Vec d → ℝ}
    (hsg : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x, heatSmooth a (U b) x = U (a + b) x)
    {HU : ℝ × Vec d → ℝ} (hHUm : Measurable HU) (hHU : ∀ t, 0 < t → ∀ x, U t x = HU (t, x)) :
    ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖U (3 / 8) x‖ₑ ^ p ≤
      ENNReal.ofReal (4 * 2 ^ ((d : ℝ) / 2)) ^ p *
        ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) * ENNReal.ofReal (4 ^ (α - 1)) ^ (p / 2) *
        ∫⁻ x, ENNReal.ofReal (expWeight x) * (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
          ENNReal.ofReal (U t x ^ 2)) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  set J := Ioo (1 / 4 : ℝ) (5 / 16) with hJdef
  set V : Vec d → ℝ≥0∞ := fun y => (∫⁻ t in J, ‖HU (t, y)‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) with hV
  have hVm : Measurable V :=
    ((hHUm.enorm.pow_const (2 : ℝ)).lintegral_prod_left').pow_const _
  have hVW : ∀ y, V y ^ p ≤ ENNReal.ofReal (4 ^ (α - 1)) ^ (p / 2) *
      (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) * ENNReal.ofReal (U t y ^ 2)) ^ (p / 2) := by
    intro y
    have h2 : ∫⁻ t in J, ‖HU (t, y)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (4 ^ (α - 1)) *
        ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) * ENNReal.ofReal (U t y ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ∫⁻ t in J, ‖HU (t, y)‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ t in J, ENNReal.ofReal (4 ^ (α - 1)) *
              (ENNReal.ofReal (t ^ α / t) * ENNReal.ofReal (U t y ^ 2)) := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
            have ht0 : 0 < t := by linarith [ht.1]
            rw [← hHU t ht0 y, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
              show |U t y| ^ (2 : ℝ) = U t y ^ 2 by rw [Real.rpow_two, sq_abs]]
            calc ENNReal.ofReal (U t y ^ 2) = 1 * ENNReal.ofReal (U t y ^ 2) := (one_mul _).symm
              _ ≤ _ := mul_le_mul' (ENNReal.one_le_ofReal.mpr
                  (one_le_four_pow_mul_div hα ht.1.le)) le_rfl
        _ ≤ _ := lintegral_mono_set (show J ⊆ Ioc (0 : ℝ) 1 from
            fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    calc V y ^ p = (∫⁻ t in J, ‖HU (t, y)‖ₑ ^ (2 : ℝ)) ^ (p / 2) := by
          rw [hV, ← ENNReal.rpow_mul]
          congr 1
          ring
      _ ≤ (ENNReal.ofReal (4 ^ (α - 1)) * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
            ENNReal.ofReal (U t y ^ 2)) ^ (p / 2) := ENNReal.rpow_le_rpow h2 (by positivity)
      _ = _ := ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
  set c₁ := ENNReal.ofReal (4 * 2 ^ ((d : ℝ) / 2)) ^ p with hc₁
  have hc₁t : c₁ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  calc ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖U (3 / 8) x‖ₑ ^ p
      ≤ ∫⁻ x, ENNReal.ofReal (expWeight x) * (ENNReal.ofReal (4 * 2 ^ ((d : ℝ) / 2)) *
          ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (1 / 8) (x - y)) * V y) ^ p :=
        lintegral_mono fun x => mul_le_mul' le_rfl
          (ENNReal.rpow_le_rpow (enorm_heatFlow_tau_le hsg hHUm hHU x) hp0.le)
    _ = c₁ * ∫⁻ x, ENNReal.ofReal (expWeight x) *
          (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (1 / 8) (x - y)) * V y) ^ p := by
        rw [← lintegral_const_mul' _ _ hc₁t]
        refine lintegral_congr fun x => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        ring
    _ ≤ c₁ * (ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
          ∫⁻ y, ENNReal.ofReal (expWeight y) * V y ^ p) :=
        mul_le_mul' le_rfl (lintegral_expWeight_rpow_heatKernel_le (by norm_num) (by norm_num) hp hVm)
    _ ≤ c₁ * (ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
          ∫⁻ y, ENNReal.ofReal (expWeight y) * (ENNReal.ofReal (4 ^ (α - 1)) ^ (p / 2) *
            (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
              ENNReal.ofReal (U t y ^ 2)) ^ (p / 2))) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_mono fun y => mul_le_mul' le_rfl (hVW y)))
    _ = _ := by
        have h4 : ENNReal.ofReal (4 ^ (α - 1)) ^ (p / 2) ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
        have hB : ∫⁻ y, ENNReal.ofReal (expWeight y) * (ENNReal.ofReal (4 ^ (α - 1)) ^ (p / 2) *
            (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
              ENNReal.ofReal (U t y ^ 2)) ^ (p / 2)) =
            ENNReal.ofReal (4 ^ (α - 1)) ^ (p / 2) * ∫⁻ y, ENNReal.ofReal (expWeight y) *
              (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ α / t) *
                ENNReal.ofReal (U t y ^ 2)) ^ (p / 2) := by
          rw [← lintegral_const_mul' _ _ h4]
          exact lintegral_congr fun y => by ring
        rw [hB]
        ring

/-- `|Φ(s) ∗ F|(x) ≤ ∫ Φ(s, x - y) |F(y)| dy`. -/
theorem enorm_heatSmooth_le_lintegral (s : ℝ) (hs : 0 < s) (F : Vec d → ℝ) (x : Vec d) :
    ‖heatSmooth s F x‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel s (x - y)) * ‖F y‖ₑ := by
  rw [heatSmooth_eq_integral_sub_kernel]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y => ?_))
  rw [enorm_mul, Real.enorm_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]

/-- **The contraction from `τ = 3/8` to `1/2` in `L^p(Ψ)`**:
`∫ Ψ |u ∗ Φ(1/2, ·)|^p ≤ 2^{d/2} e² ∫ Ψ |u ∗ Φ(3/8, ·)|^p`, since
`u ∗ Φ(1/2, ·) = Φ(1/8) ∗ (u ∗ Φ(3/8, ·))`.

FILL: "since the heat kernel contracts L^p-norms" (AKM.txt 29891-29893), in `L^p(Ψ)` (Remark D.6,
AKM.txt 30076-30077) by `lintegral_expWeight_rpow_heatKernel_le`. The book writes `u ∗ Φ(1, ·)`
there; the term that (D.24) needs is `u ∗ Φ(1/2, ·)` (its own line above, AKM.txt 29880-29883), as
recorded in the rw04 report for the `p = 2` file. -/
theorem lintegral_expWeight_heatFlow_half_le {p : ℝ} (hp : 1 < p) {U : ℝ → Vec d → ℝ}
    (hsg : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x, heatSmooth a (U b) x = U (a + b) x)
    (hUm : Measurable (U (3 / 8))) :
    ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖U (1 / 2) x‖ₑ ^ p ≤
      ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
        ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖U (3 / 8) x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have h1 : ∀ x, U (1 / 2) x = heatSmooth (1 / 8) (U (3 / 8)) x := fun x => by
    rw [hsg _ _ (by norm_num) (by norm_num)]
    norm_num
  calc ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖U (1 / 2) x‖ₑ ^ p
      ≤ ∫⁻ x, ENNReal.ofReal (expWeight x) *
          (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (1 / 8) (x - y)) * ‖U (3 / 8) y‖ₑ) ^ p :=
        lintegral_mono fun x => mul_le_mul' le_rfl (by
          rw [h1]
          exact ENNReal.rpow_le_rpow (enorm_heatSmooth_le_lintegral _ (by norm_num) _ x) hp0.le)
    _ ≤ _ := lintegral_expWeight_rpow_heatKernel_le (by norm_num) (by norm_num) hp hUm.enorm

/-! ## The tests in the unit ball of `W^{m,q}(B₁)` -/

/-- The term `j = 0` of (B.3): `‖g‖_{L^q(U)} ≤ ‖g‖_{W^{α,q}(U)}`. -/
theorem eLpNorm_le_sobolevNormOn (α q : ℝ) (U : Set (Vec d)) (g : Vec d → ℝ) :
    eLpNorm g (ENNReal.ofReal q) (volume.restrict U) ≤ sobolevNormOn α q U g := by
  unfold sobolevNormOn
  refine le_trans ?_ le_self_add
  have h0 : (0 : ℕ) ∈ Finset.range (⌊α⌋₊ + 1) := Finset.mem_range.2 (Nat.succ_pos _)
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ w : Fin j → Fin d,
    eLpNorm ((List.ofFn w).foldr coordinateDerivative g) (ENNReal.ofReal q) (volume.restrict U))
    (fun _ _ => bot_le) h0)
  simp

/-- A derivative of order `j ≤ m` in (B.1): `‖∂_w g‖_{L^q(U)} ≤ ‖g‖_{W^{m,q}(U)}`. -/
theorem eLpNorm_foldr_le_sobolevNormOn (m : ℕ) (q : ℝ) (U : Set (Vec d)) (g : Vec d → ℝ)
    {j : ℕ} (hj : j ≤ m) (w : Fin j → Fin d) :
    eLpNorm ((List.ofFn w).foldr coordinateDerivative g) (ENNReal.ofReal q) (volume.restrict U) ≤
      sobolevNormOn (m : ℝ) q U g := by
  unfold sobolevNormOn
  refine le_trans ?_ le_self_add
  rw [Nat.floor_natCast]
  have hjm : j ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hj)
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ w : Fin j → Fin d,
    eLpNorm ((List.ofFn w).foldr coordinateDerivative g) (ENNReal.ofReal q) (volume.restrict U))
    (fun _ _ => bot_le) hjm)
  exact Finset.single_le_sum (f := fun w : Fin j → Fin d =>
    eLpNorm ((List.ofFn w).foldr coordinateDerivative g) (ENNReal.ofReal q) (volume.restrict U))
    (fun _ _ => bot_le) (Finset.mem_univ w)

/-- `‖ψ‖_{L¹} ≤ |B₁|^{1 - 1/q}` for a test of `B₁` in the unit ball of `W^{α,q}(B₁)`, `q ≥ 1`. -/
theorem lintegral_enorm_le_of_sobolevNormOn {α q : ℝ} (hq : 1 ≤ q) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (originBall d 1) ψ) (hn : sobolevNormOn α q (originBall d 1) ψ ≤ 1) :
    ∫⁻ x, ‖ψ x‖ₑ ≤ volume (originBall d 1) ^ (1 - 1 / q) := by
  have hsupp : Function.support (fun x => ‖ψ x‖ₑ) ⊆ originBall d 1 := fun x hx => by
    refine hψ.2.2 (subset_tsupport _ ?_)
    intro h
    exact hx (by simp [h])
  rw [← setLIntegral_eq_of_support_subset hsupp, ← eLpNorm_one_eq_lintegral_enorm]
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (originBall d 1))
    (p := 1) (q := ENNReal.ofReal q) (by simpa using hq)
    hψ.1.continuous.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (by linarith)] at h1
  all_goals try exact hψ.1.continuous.aestronglyMeasurable
  refine h1.trans ?_
  calc eLpNorm ψ (ENNReal.ofReal q) (volume.restrict (originBall d 1)) *
        volume (originBall d 1) ^ (1 / 1 - 1 / q)
      ≤ 1 * volume (originBall d 1) ^ (1 / 1 - 1 / q) :=
        mul_le_mul' ((eLpNorm_le_sobolevNormOn α q _ ψ).trans hn) le_rfl
    _ = _ := by rw [one_mul, div_one]

/-- **Away from `B_2`** (AKM.txt 30098-30110), with the `L¹` norm of the test as a parameter:
`|Φ(τ) ∗ Δ^k ψ (x)| ≤ D V exp(-|x|²/32)` for `|x| ≥ 2`, `τ ≤ 1` and `‖ψ‖_{L¹} ≤ V`; all the
derivatives are on the kernel. The proof is the one of `abs_heatSmooth_iterLaplacian_le_far`
(AppD/RemarkD6Integer.lean), whose hypothesis on `ψ` enters only through `‖ψ‖_{L¹}`. -/
theorem abs_heatSmooth_iterLaplacian_le_far_of_L1 (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ → ∀ V : ℝ, 0 ≤ V →
      ∫ y, ‖ψ y‖ ≤ V → ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ x : Vec d, 4 ≤ euclideanSq x →
        |heatSmooth τ (iterLaplacian k ψ) x| ≤ D * V * Real.exp (-(euclideanSq x) / 32) := by
  set L : (Fin k → Fin d) → List (Fin d) := fun w => (doubledList w).reverse with hL
  have hC := fun w : Fin k → Fin d =>
    abs_multiIndexDerivative_euclideanHeatKernel_le_far (d := d) (countIndex (L w).get)
  choose C hC0 hCb using hC
  refine ⟨∑ w, C w * Real.exp (1 / 16),
    Finset.sum_nonneg fun w _ => by have := hC0 w; positivity,
    fun ψ hψ V hV0 hL1 τ hτ hτ1 x hx => ?_⟩
  rw [heatSmooth_iterLaplacian_eq_sum_kernel τ hψ.1 hψ.2.1 k x, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  have hψI : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
  have hCw := hC0 w
  have hbound : ∀ y, ‖heatKernelDeriv τ (L w) (x - y) * ψ y‖ ≤
      C w * Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) * |ψ y| := fun y => by
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hy : ψ y = 0
    · rw [hy]
      simp
    · have hyB : euclideanNorm y < 1 :=
        hψ.2.2 (subset_tsupport _ (Function.mem_support.mpr hy))
      have hy1 : euclideanSq y < 1 := by
        rw [← sq_euclideanNorm]
        nlinarith [euclideanNorm_nonneg y]
      have hxy := euclideanSq_sub_ge x y
      have h1 : 1 ≤ euclideanSq (x - y) := by linarith
      have h2 := hCb w τ hτ hτ1 (x - y) h1
      rw [← heatKernelDeriv_eq_multiIndexDerivative] at h2
      have h3 : Real.exp (-(euclideanSq (x - y)) / 16) ≤
          Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith
      calc |heatKernelDeriv τ (L w) (x - y)| * |ψ y|
          ≤ C w * Real.exp (-(euclideanSq (x - y)) / 16) * |ψ y| := by gcongr
        _ ≤ C w * (Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32)) * |ψ y| := by gcongr
        _ = _ := by ring
  rw [kconv_apply]
  calc |∫ y, heatKernelDeriv τ (L w) (x - y) * ψ y|
      ≤ ∫ y, C w * Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) * |ψ y| := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (hψI.abs.const_mul _) (Eventually.of_forall hbound)
    _ = C w * Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) * ∫ y, ‖ψ y‖ := by
        rw [integral_const_mul]
        simp only [Real.norm_eq_abs]
    _ ≤ C w * Real.exp (1 / 16) * Real.exp (-(euclideanSq x) / 32) * V := by gcongr
    _ = C w * Real.exp (1 / 16) * V * Real.exp (-(euclideanSq x) / 32) := by ring

/-! ## The remainder (D.23) in `L^p(Ψ)` -/

/-- The square density `∫_0^1 t^n |Φ(t) ∗ F(x)|² dt` of (D.26) (`t^n = t^m/t`, `n = m - 1`). -/
def heatSquareDensityLoc (n : ℕ) (F : Vec d → ℝ) (x : Vec d) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ n) * ‖heatSmooth t F x‖ₑ ^ (2 : ℝ)

/-- The change of variables `t = s/2` at one point:
`∫_0^1 s^n |Φ(s/2) ∗ F(x)|² ds ≤ 2^{n+1} ∫_0^1 t^n |Φ(t) ∗ F(x)|² dt`. -/
theorem lintegral_half_le_heatSquareDensityLoc (F : Vec d → ℝ) (n : ℕ) (x : Vec d) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) * ‖heatSmooth (s / 2) F x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 ^ n * 2) * heatSquareDensityLoc n F x := by
  set f : ℝ → ℝ≥0∞ := (Ioc (0 : ℝ) 1).indicator
    (fun t => ENNReal.ofReal (t ^ n) * ‖heatSmooth t F x‖ₑ ^ (2 : ℝ)) with hf
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) * ‖heatSmooth (s / 2) F x‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (2 ^ n) * f (s / 2) := fun s hs => by
    have hs2 : s / 2 ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [hf, indicator_of_mem hs2,
      show s ^ n = 2 ^ n * (s / 2) ^ n by rw [← mul_pow]; congr 1; ring,
      ENNReal.ofReal_mul (by positivity)]
    ring
  calc ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) * ‖heatSmooth (s / 2) F x‖ₑ ^ (2 : ℝ)
      = ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 ^ n) * f (s / 2) :=
        setLIntegral_congr_fun measurableSet_Ioc hpt
    _ ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (2 ^ n) * f (s / 2) := lintegral_mono_set Ioc_subset_Ioi_self
    _ = ENNReal.ofReal (2 ^ n) * (2 * ∫⁻ t in Ioi 0, f t) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_comp_half]
    _ ≤ ENNReal.ofReal (2 ^ n) * (2 * ∫⁻ t, f t) := by
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by
        rw [hf, lintegral_indicator measurableSet_Ioc, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_ofNat, mul_assoc]
        rfl

/-- `exp(-|x|)^{1/p} exp((q - 1)|x|)^{1/q} = 1` for conjugate exponents (`(q - 1)/q = 1/p`). -/
theorem ofReal_expWeight_rpow_mul_rpow {p q : ℝ} (hpq : p.HolderConjugate q) (x : Vec d) :
    ENNReal.ofReal (expWeight x) ^ (1 / p) *
      ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) ^ (1 / q) = 1 := by
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  rw [ENNReal.ofReal_rpow_of_nonneg (expWeight_pos x).le hpq.one_div_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hpq.symm.one_div_nonneg,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (expWeight_pos x).le _), expWeight, ← Real.exp_mul,
    ← Real.exp_mul,
    ← Real.exp_add]
  have h1 : 1 / p + 1 / q = 1 := by rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
  have h2 : -euclideanNorm x * (1 / p) + (q - 1) * euclideanNorm x * (1 / q) = 0 := by
    have : (q - 1) * (1 / q) = 1 / p := by
      field_simp
      field_simp at h1
      linarith
    linear_combination euclideanNorm x * this
  rw [h2, Real.exp_zero, ENNReal.ofReal_one]

/-- **(D.23) in `L^p(Ψ)`** (AKM.txt 29820-29864, localized as in Remark D.6): with
`ρ^{(k)}(s) = ∫ (Φ(s/2) ∗ F) (Φ(s/2) ∗ χ)` (D.22), Cauchy–Schwarz in `s` with the weights `s^n` and
`s^e` (`n + e = 2P`), then Hölder's inequality in `x` with `Ψ^{1/p} Ψ^{-1/p}`:
`∫_0^1 s^P |∫ F Φ(s) ∗ χ| ds ≤ (2^{n+1})^{1/2} ‖(∫_0^1 t^n |Φ(t) ∗ F|² dt)^{1/2}‖_{L^p(Ψ)}
‖(∫_0^1 s^e |Φ(s/2) ∗ χ|² ds)^{1/2}‖_{L^q(Ψ^{1-q})}`. -/
theorem lintegral_remainder_weighted_le {p q : ℝ} (hpq : p.HolderConjugate q) {F : Vec d → ℝ}
    (hFm : Measurable F) (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2))
    {n e P : ℕ} (hP : n + e = 2 * P) {χ : Vec d → ℝ} (hχ : Continuous χ)
    (hcχ : HasCompactSupport χ) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ P) * ‖∫ x, F x * heatSmooth s χ x‖ₑ ≤
      ENNReal.ofReal (2 ^ n * 2) ^ (1 / 2 : ℝ) *
        ((∫⁻ x, ENNReal.ofReal (expWeight x) * heatSquareDensityLoc n F x ^ (p / 2)) ^ (1 / p) *
          (∫⁻ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) *
            (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ e) *
              ‖heatSmooth (s / 2) χ x‖ₑ ^ (2 : ℝ)) ^ (q / 2)) ^ (1 / q)) := by
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  have hG := measurable_heatSmooth_comp hFm (tf := fun s : ℝ => s / 2) (measurable_id.div_const 2)
  have hH := measurable_heatSmooth_comp hχ.measurable (tf := fun s : ℝ => s / 2)
    (measurable_id.div_const 2)
  set a : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ n) ^ (1 / 2 : ℝ) with ha
  set b : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ e) ^ (1 / 2 : ℝ) with hb
  have ham : Measurable a := ((measurable_id.pow_const n).ennreal_ofReal).pow_const _
  have hbm : Measurable b := ((measurable_id.pow_const e).ennreal_ofReal).pow_const _
  set A : Vec d → ℝ≥0∞ := fun x => ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ n) *
    ‖heatSmooth (s / 2) F x‖ₑ ^ (2 : ℝ) with hA
  set B : Vec d → ℝ≥0∞ := fun x => ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ e) *
    ‖heatSmooth (s / 2) χ x‖ₑ ^ (2 : ℝ) with hB
  have hAm : Measurable A := by
    refine Measurable.lintegral_prod_left' (f := fun z : ℝ × Vec d => ENNReal.ofReal (z.1 ^ n) *
      ‖heatSmooth (z.1 / 2) F z.2‖ₑ ^ (2 : ℝ)) ?_
    exact ((measurable_fst.pow_const n).ennreal_ofReal).mul (hG.enorm.pow_const _)
  have hBm : Measurable B := by
    refine Measurable.lintegral_prod_left' (f := fun z : ℝ × Vec d => ENNReal.ofReal (z.1 ^ e) *
      ‖heatSmooth (z.1 / 2) χ z.2‖ₑ ^ (2 : ℝ)) ?_
    exact ((measurable_fst.pow_const e).ennreal_ofReal).mul (hH.enorm.pow_const _)
  -- Cauchy–Schwarz in `s` at each point
  have hCS : ∀ x, ∫⁻ s in Ioc (0 : ℝ) 1, a s * b s *
      (‖heatSmooth (s / 2) F x‖ₑ * ‖heatSmooth (s / 2) χ x‖ₑ) ≤
      A x ^ (1 / 2 : ℝ) * B x ^ (1 / 2 : ℝ) := by
    intro x
    have hf : AEMeasurable (fun s => a s * ‖heatSmooth (s / 2) F x‖ₑ)
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (ham.mul (hG.comp (measurable_id.prodMk measurable_const)).enorm).aemeasurable
    have hg : AEMeasurable (fun s => b s * ‖heatSmooth (s / 2) χ x‖ₑ)
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (hbm.mul (hH.comp (measurable_id.prodMk measurable_const)).enorm).aemeasurable
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) 1))
      Real.HolderConjugate.two_two hf hg
    have e1 : ∀ s, (a s * ‖heatSmooth (s / 2) F x‖ₑ) ^ (2 : ℝ) =
        ENNReal.ofReal (s ^ n) * ‖heatSmooth (s / 2) F x‖ₑ ^ (2 : ℝ) := fun s => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ha, ← ENNReal.rpow_mul]
      norm_num
    have e2 : ∀ s, (b s * ‖heatSmooth (s / 2) χ x‖ₑ) ^ (2 : ℝ) =
        ENNReal.ofReal (s ^ e) * ‖heatSmooth (s / 2) χ x‖ₑ ^ (2 : ℝ) := fun s => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hb, ← ENNReal.rpow_mul]
      norm_num
    simp only [Pi.mul_apply, e1, e2] at h
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun s => ?_
    ring
  -- Hölder in `x` with the weight
  set wp : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (expWeight x) with hwp
  set wq : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) with hwq
  have hwpm : Measurable wp := measurable_expWeight.ennreal_ofReal
  have hwqm : Measurable wq :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_euclideanNorm)).measurable.ennreal_ofReal
  have hHo : ∫⁻ x, A x ^ (1 / 2 : ℝ) * B x ^ (1 / 2 : ℝ) ≤
      (∫⁻ x, wp x * A x ^ (p / 2)) ^ (1 / p) * (∫⁻ x, wq x * B x ^ (q / 2)) ^ (1 / q) := by
    have hf : AEMeasurable (fun x => wp x ^ (1 / p) * A x ^ (1 / 2 : ℝ)) volume :=
      ((hwpm.pow_const _).mul (hAm.pow_const _)).aemeasurable
    have hg : AEMeasurable (fun x => wq x ^ (1 / q) * B x ^ (1 / 2 : ℝ)) volume :=
      ((hwqm.pow_const _).mul (hBm.pow_const _)).aemeasurable
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf hg
    have e0 : ∀ x, wp x ^ (1 / p) * A x ^ (1 / 2 : ℝ) * (wq x ^ (1 / q) * B x ^ (1 / 2 : ℝ)) =
        A x ^ (1 / 2 : ℝ) * B x ^ (1 / 2 : ℝ) := fun x => by
      have := ofReal_expWeight_rpow_mul_rpow hpq x
      calc wp x ^ (1 / p) * A x ^ (1 / 2 : ℝ) * (wq x ^ (1 / q) * B x ^ (1 / 2 : ℝ))
          = (wp x ^ (1 / p) * wq x ^ (1 / q)) * (A x ^ (1 / 2 : ℝ) * B x ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [hwp, hwq, this, one_mul]
    have e1 : ∀ x, (wp x ^ (1 / p) * A x ^ (1 / 2 : ℝ)) ^ p = wp x * A x ^ (p / 2) := fun x => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      congr 2
      ring
    have e2 : ∀ x, (wq x ^ (1 / q) * B x ^ (1 / 2 : ℝ)) ^ q = wq x * B x ^ (q / 2) := fun x => by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      congr 2
      ring
    simp only [Pi.mul_apply, e0, e1, e2] at h
    exact h
  have hAW : ∀ x, A x ≤ ENNReal.ofReal (2 ^ n * 2) * heatSquareDensityLoc n F x := fun x =>
    lintegral_half_le_heatSquareDensityLoc F n x
  have hmeas2 : AEMeasurable (Function.uncurry fun (s : ℝ) (x : Vec d) => a s * b s *
      (‖heatSmooth (s / 2) F x‖ₑ * ‖heatSmooth (s / 2) χ x‖ₑ))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) :=
    (((ham.comp measurable_fst).mul (hbm.comp measurable_fst)).mul
      (hG.enorm.mul hH.enorm)).aemeasurable
  calc ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ P) * ‖∫ x, F x * heatSmooth s χ x‖ₑ
      = ∫⁻ s in Ioc (0 : ℝ) 1, a s * b s *
          ‖∫ x, heatSmooth (s / 2) F x * heatSmooth (s / 2) χ x‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        rw [← integral_mul_heatSmooth_add_eq hFm hF (half_pos hs.1) (half_pos hs.1) hχ hcχ,
          add_halves, ofReal_pow_eq_rpow_half_mul hs.1.le hP]
    _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x, a s * b s *
          (‖heatSmooth (s / 2) F x‖ₑ * ‖heatSmooth (s / 2) χ x‖ₑ) := by
        gcongr with s
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top))]
        gcongr
        refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
        simp_rw [enorm_mul]
    _ = ∫⁻ x, ∫⁻ s in Ioc (0 : ℝ) 1, a s * b s *
          (‖heatSmooth (s / 2) F x‖ₑ * ‖heatSmooth (s / 2) χ x‖ₑ) :=
        lintegral_lintegral_swap hmeas2
    _ ≤ ∫⁻ x, A x ^ (1 / 2 : ℝ) * B x ^ (1 / 2 : ℝ) := lintegral_mono hCS
    _ ≤ (∫⁻ x, wp x * A x ^ (p / 2)) ^ (1 / p) * (∫⁻ x, wq x * B x ^ (q / 2)) ^ (1 / q) := hHo
    _ ≤ (∫⁻ x, wp x * (ENNReal.ofReal (2 ^ n * 2) * heatSquareDensityLoc n F x) ^ (p / 2)) ^
          (1 / p) * (∫⁻ x, wq x * B x ^ (q / 2)) ^ (1 / q) := by
        gcongr with x
        exact hAW x
    _ = _ := by
        have hc : ∀ x, wp x * (ENNReal.ofReal (2 ^ n * 2) * heatSquareDensityLoc n F x) ^ (p / 2) =
            ENNReal.ofReal (2 ^ n * 2) ^ (p / 2) * (wp x * heatSquareDensityLoc n F x ^ (p / 2)) :=
          fun x => by rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]; ring
        simp_rw [hc]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity)
          ENNReal.ofReal_ne_top), ENNReal.mul_rpow_of_nonneg _ _ hpq.one_div_nonneg,
          ← ENNReal.rpow_mul, show p / 2 * (1 / p) = 1 / 2 by field_simp, mul_assoc]

/-! ## The test side of the remainder in `L^q(Ψ^{1-q})` -/

theorem volume_unitOriginBall_ne_top : volume (originBall d 1) ≠ ⊤ :=
  ((measure_mono fun x hx => by
    simpa [Metric.mem_ball, dist_zero_right] using norm_lt_one_of_mem_originBall hx).trans_lt
    (measure_ball_lt_top (x := (0 : Vec d)) (r := 1))).ne

/-- `‖(∑_{|v| = m} |∂_v ψ|²)^{1/2}‖_{L^q(ℝ^d)} ≤ d^m ‖ψ‖_{W^{m,q}(B₁)}` for a test of `B₁`, `q ≥ 1`. -/
theorem sobolevSeminormLp_le_sobolevNormOn {m : ℕ} {q : ℝ} (hq : 1 ≤ q) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (originBall d 1) ψ) :
    sobolevSeminormLp m q (fun l => l.foldr coordinateDerivative ψ) ≤
      (d : ℝ≥0∞) ^ m * sobolevNormOn (m : ℝ) q (originBall d 1) ψ := by
  have hq0 : 0 < q := by linarith
  have hg : ContDiff ℝ ∞ ψ := hψ.1
  set F : Vec d → ℝ := fun x => ∑ v : Fin m → Fin d,
    |(List.ofFn v).foldr coordinateDerivative ψ x| with hF
  have hpt : ∀ x, ENNReal.ofReal (∑ v : Fin m → Fin d,
      (List.ofFn v).foldr coordinateDerivative ψ x ^ 2) ^ (q / 2) ≤ ‖F x‖ₑ ^ q := by
    intro x
    have hF0 : 0 ≤ F x := Finset.sum_nonneg fun v _ => abs_nonneg _
    have hle : ∑ v : Fin m → Fin d, (List.ofFn v).foldr coordinateDerivative ψ x ^ 2 ≤ F x ^ 2 := by
      rw [hF, sq, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [← sq_abs, sq]
      exact Finset.single_le_sum (f := fun w => |(List.ofFn v).foldr coordinateDerivative ψ x| *
        |(List.ofFn w).foldr coordinateDerivative ψ x|)
        (fun w _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ v)
    rw [Real.enorm_of_nonneg hF0, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun v _ =>
        sq_nonneg _) (by positivity), ENNReal.ofReal_rpow_of_nonneg hF0 hq0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∑ v : Fin m → Fin d, (List.ofFn v).foldr coordinateDerivative ψ x ^ 2) ^ (q / 2)
        ≤ (F x ^ 2) ^ (q / 2) := Real.rpow_le_rpow (Finset.sum_nonneg fun v _ => sq_nonneg _)
          hle (by positivity)
      _ = F x ^ q := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hF0]
          congr 1
          push_cast
          ring
  have hFm : AEStronglyMeasurable F volume :=
    (continuous_finsetSum _ fun v _ =>
      (foldr_coordinateDerivative_contDiff hg (List.ofFn v)).continuous.abs).aestronglyMeasurable
  unfold sobolevSeminormLp
  calc (∫⁻ x, ENNReal.ofReal (∑ v : Fin m → Fin d,
          (List.ofFn v).foldr coordinateDerivative ψ x ^ 2) ^ (q / 2)) ^ (1 / q)
      ≤ (∫⁻ x, ‖F x‖ₑ ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ = eLpNorm F (ENNReal.ofReal q) volume := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hFm,
          ENNReal.toReal_ofReal hq0.le]
    _ ≤ ∑ v : Fin m → Fin d,
          eLpNorm (fun x => |(List.ofFn v).foldr coordinateDerivative ψ x|)
            (ENNReal.ofReal q) volume := by
        have h := eLpNorm_sum_le (μ := volume) (p := ENNReal.ofReal q) (s := Finset.univ)
          (f := fun (v : Fin m → Fin d) x => |(List.ofFn v).foldr coordinateDerivative ψ x|)
          (ENNReal.one_le_ofReal.mpr hq)
        refine le_trans (le_of_eq ?_) h
        congr 1
        funext x
        simp [hF, Finset.sum_apply]
    _ ≤ ∑ _v : Fin m → Fin d, sobolevNormOn (m : ℝ) q (originBall d 1) ψ := by
        refine Finset.sum_le_sum fun v _ => ?_
        have hc := (foldr_coordinateDerivative_contDiff hg (List.ofFn v)).continuous
        have hsupp : Function.support ((List.ofFn v).foldr coordinateDerivative ψ) ⊆
            originBall d 1 :=
          (subset_tsupport _).trans
            ((tsupport_foldr_coordinateDerivative_subset ψ (List.ofFn v)).trans hψ.2.2)
        calc eLpNorm (fun x => |(List.ofFn v).foldr coordinateDerivative ψ x|)
              (ENNReal.ofReal q) volume
            = eLpNorm ((List.ofFn v).foldr coordinateDerivative ψ) (ENNReal.ofReal q) volume := by
              simpa only [Real.norm_eq_abs] using
                eLpNorm_norm (μ := volume) (p := ENNReal.ofReal q)
                  ((List.ofFn v).foldr coordinateDerivative ψ) hc.aestronglyMeasurable
          _ = eLpNorm ((List.ofFn v).foldr coordinateDerivative ψ) (ENNReal.ofReal q)
                (volume.restrict (originBall d 1)) :=
              (eLpNorm_restrict_eq_of_support_subset hc.aestronglyMeasurable hsupp).symm
          _ ≤ _ := eLpNorm_foldr_le_sobolevNormOn m q _ ψ le_rfl v
    _ = (d : ℝ≥0∞) ^ m * sobolevNormOn (m : ℝ) q (originBall d 1) ψ := by
        simp [Finset.card_univ]

/-- **The test side, at one point** (all the derivatives `Δ^K` as `∇^{2K}`, then `t = s/2`):
`∫_0^1 s^e |Φ(s/2) ∗ Δ^K ψ(x)|² ds ≤ d^{2K} 2^{e+1} ∫_0^∞ t^{e+1} |∇^{2K}Φ(t) ∗ ψ(x)|² dt/t`. -/
theorem lintegral_test_le_heatGradSq {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (K e : ℕ) (x : Vec d) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ e) *
        ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((d : ℝ) ^ (2 * K) * 2 ^ e * 2) *
        ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (e + 1) / t) *
          ENNReal.ofReal (heatGradSq (2 * K) t ψ x) := by
  set f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ e) *
    ENNReal.ofReal ((d : ℝ) ^ (2 * K) * heatGradSq (2 * K) t ψ x) with hf
  have hpt : ∀ s ∈ Ioi (0 : ℝ), ENNReal.ofReal (s ^ e) *
      ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (2 ^ e) * f (s / 2) := by
    intro s hs
    have hs2 : 0 < s / 2 := half_pos hs
    have hb := abs_heatSmooth_iterLaplacian_le hψ hcψ hs2 K x
    have h2 : ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal ((d : ℝ) ^ (2 * K) * heatGradSq (2 * K) (s / 2) ψ x) := by
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two]
      calc |heatSmooth (s / 2) (iterLaplacian K ψ) x| ^ 2
          ≤ ((d : ℝ) ^ K * Real.sqrt (heatGradSq (2 * K) (s / 2) ψ x)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hb 2
        _ = _ := by
            rw [mul_pow, Real.sq_sqrt (heatGradSq_nonneg _ _ _ _), ← pow_mul, mul_comm K 2]
    rw [hf, show s ^ e = 2 ^ e * (s / 2) ^ e by rw [← mul_pow]; congr 1; ring,
      ENNReal.ofReal_mul (by positivity), mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl h2)
  calc ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ e) *
        ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ e) *
          ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono_set Ioc_subset_Ioi_self
    _ ≤ ∫⁻ s in Ioi 0, ENNReal.ofReal (2 ^ e) * f (s / 2) := setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (2 ^ e) * (2 * ∫⁻ t in Ioi 0, f t) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_comp_half]
    _ = _ := by
        have hf' : ∫⁻ t in Ioi 0, f t = ENNReal.ofReal ((d : ℝ) ^ (2 * K)) *
            ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (e + 1) / t) *
              ENNReal.ofReal (heatGradSq (2 * K) t ψ x) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht0 : (0 : ℝ) < t := ht
          simp only [hf]
          rw [ENNReal.ofReal_mul (by positivity),
            show t ^ (e + 1) / t = t ^ e by rw [pow_succ, mul_div_assoc, div_self ht0.ne', mul_one]]
          ring
        rw [hf', ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_ofNat]
        ring

/-- The Gaussian bound of the weight away from `B₂`:
`exp((q - 1)|x|) (h² )^{q/2} ≤ H^q e^{16(q-1)²/q} exp(-q|x|²/64)` when `|h| ≤ H exp(-|x|²/32)`. -/
theorem exp_mul_rpow_le_of_far {q : ℝ} (hq : 1 < q) {H : ℝ} (hH : 0 ≤ H) (x : Vec d) :
    Real.exp ((q - 1) * euclideanNorm x) * (H ^ 2 * Real.exp (-(euclideanSq x) / 16)) ^ (q / 2) ≤
      H ^ q * Real.exp (16 * (q - 1) ^ 2 / q) * Real.exp (-(euclideanSq x) / (4 * (16 / q))) := by
  have hq0 : 0 < q := by linarith
  set ρ := euclideanNorm x with hρ
  have hr : euclideanSq x = ρ ^ 2 := (sq_euclideanNorm x).symm
  rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
    show (H ^ 2) ^ (q / 2) = H ^ q by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH]; congr 1; push_cast; ring]
  have key : (q - 1) * ρ + -(euclideanSq x) / 16 * (q / 2) ≤
      16 * (q - 1) ^ 2 / q + -(euclideanSq x) / (4 * (16 / q)) := by
    rw [hr]
    have h1 : 16 * (q - 1) ^ 2 / q - (q - 1) * ρ + q * ρ ^ 2 / 64 =
        q / 64 * (ρ - 32 * (q - 1) / q) ^ 2 := by
      field_simp
      ring
    have h2 : -ρ ^ 2 / (4 * (16 / q)) = -(q * ρ ^ 2 / 64) := by
      field_simp
      ring
    have h3 : 0 ≤ q / 64 * (ρ - 32 * (q - 1) / q) ^ 2 := by positivity
    rw [h2]
    nlinarith
  calc Real.exp ((q - 1) * ρ) * (H ^ q * Real.exp (-(euclideanSq x) / 16 * (q / 2)))
      = H ^ q * Real.exp ((q - 1) * ρ + -(euclideanSq x) / 16 * (q / 2)) := by
        rw [Real.exp_add]; ring
    _ ≤ H ^ q * Real.exp (16 * (q - 1) ^ 2 / q + -(euclideanSq x) / (4 * (16 / q))) := by
        gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- **The test side of the remainder** (AKM.txt 29903-29913 and 30098-30110), in
`L^q(Ψ^{1-q})`: `∫ exp((q - 1)|x|) (∫_0^1 s^e |Φ(s/2) ∗ Δ^K ψ|² ds)^{q/2} dx ≤ C`,
`e = 2K - m - 1`, over the tests in the unit ball of `W^{m,q}(B₁)`: (D.3) for `g` (Proposition D.2
with `2K` derivatives, `propositionD2_integer`) near `B₂`, where the weight is at most
`exp(2(q - 1))`; the Gaussian decay of the kernel away from `B₂` (Remark D.6). -/
theorem lintegral_remainder_test_weighted_le (m K e : ℕ) (he : e + m + 1 = 2 * K) {q : ℝ}
    (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      sobolevNormOn (m : ℝ) q (originBall d 1) ψ ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) *
        (∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ e) *
          ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ (2 : ℝ)) ^ (q / 2) ≤ ENNReal.ofReal C := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C₂, hC₂, hD2⟩ := propositionD2_integer (d := d) m (2 * K) (by omega) q hq
  obtain ⟨D, hD0, hfar⟩ := abs_heatSmooth_iterLaplacian_le_far_of_L1 (d := d) K
  set V : ℝ := (volume (originBall d 1) ^ (1 - 1 / q)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set c : ℝ := (d : ℝ) ^ (2 * K) * 2 ^ e * 2 with hc
  set N : ℝ := C₂ * (d : ℝ) ^ m with hN
  set E : ℝ := ∫ x : Vec d, Real.exp (-(euclideanSq x) / (4 * (16 / q))) with hE
  have hEi : Integrable (fun x : Vec d => Real.exp (-(euclideanSq x) / (4 * (16 / q)))) :=
    integrable_exp_neg_euclideanSq_div (by positivity)
  have hE0 : 0 ≤ E := integral_nonneg fun x => (Real.exp_pos _).le
  set Kf : ℝ := (D * V) ^ q * Real.exp (16 * (q - 1) ^ 2 / q) with hKf
  have hKf0 : 0 ≤ Kf := mul_nonneg (Real.rpow_nonneg (mul_nonneg hD0 hV0) _) (Real.exp_pos _).le
  have hc0' : 0 ≤ c := by positivity
  have hN0' : 0 ≤ N := mul_nonneg hC₂ (by positivity)
  refine ⟨Real.exp (2 * (q - 1)) * (c ^ (q / 2) * N ^ q) + Kf * E,
    add_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg hc0' _)
      (Real.rpow_nonneg hN0' _))) (mul_nonneg hKf0 hE0), fun ψ hψ hψn => ?_⟩
  set I : Vec d → ℝ≥0∞ := fun x => ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ e) *
    ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ (2 : ℝ) with hI
  set G : Vec d → ℝ≥0∞ := fun x => ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (2 * K - m) / t) *
    ENNReal.ofReal (heatGradSq (2 * K) t ψ x) with hG
  have hIG : ∀ x, I x ≤ ENNReal.ofReal c * G x := fun x => by
    have h := lintegral_test_le_heatGradSq hψ.1 hψ.2.1 K e x
    rwa [show e + 1 = 2 * K - m by omega] at h
  have hc0 : 0 ≤ c := by positivity
  have hN0 : 0 ≤ N := mul_nonneg hC₂ (by positivity)
  -- the `L¹` norm of `ψ`
  have hL1 : ∫ y, ‖ψ y‖ ≤ V := by
    have hψI : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
    rw [integral_norm_eq_lintegral_enorm hψI.aestronglyMeasurable, hV]
    exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by
      have : 1 / q ≤ 1 := by rw [div_le_one hq0]; linarith
      linarith) volume_unitOriginBall_ne_top) (lintegral_enorm_le_of_sobolevNormOn hq.le hψ hψn)
  -- away from `B₂`
  have hfarI : ∀ x, 4 ≤ euclideanSq x →
      I x ≤ ENNReal.ofReal ((D * V) ^ 2 * Real.exp (-(euclideanSq x) / 16)) := by
    intro x hx
    calc I x ≤ ∫⁻ s in Ioc (0 : ℝ) 1,
          ENNReal.ofReal ((D * V) ^ 2 * Real.exp (-(euclideanSq x) / 16)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          have hb := hfar ψ hψ V hV0 hL1 (s / 2) (half_pos hs.1) (by linarith [hs.2]) x hx
          have h1 : ENNReal.ofReal (s ^ e) ≤ 1 :=
            ENNReal.ofReal_le_one.2 (pow_le_one₀ hs.1.le hs.2)
          have h2 : ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ (2 : ℝ) ≤
              ENNReal.ofReal ((D * V) ^ 2 * Real.exp (-(euclideanSq x) / 16)) := by
            rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [Real.rpow_two]
            calc |heatSmooth (s / 2) (iterLaplacian K ψ) x| ^ 2
                ≤ (D * V * Real.exp (-(euclideanSq x) / 32)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) hb 2
              _ = _ := by
                  rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
                    show -(euclideanSq x) / 32 + -(euclideanSq x) / 32 = -(euclideanSq x) / 16 by
                      ring]
          calc ENNReal.ofReal (s ^ e) * ‖heatSmooth (s / 2) (iterLaplacian K ψ) x‖ₑ ^ (2 : ℝ)
              ≤ 1 * ENNReal.ofReal ((D * V) ^ 2 * Real.exp (-(euclideanSq x) / 16)) :=
                mul_le_mul' h1 h2
            _ = _ := one_mul _
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  have hpt : ∀ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) * I x ^ (q / 2) ≤
      ENNReal.ofReal (Real.exp (2 * (q - 1))) * I x ^ (q / 2) +
        ENNReal.ofReal (Kf * Real.exp (-(euclideanSq x) / (4 * (16 / q)))) := by
    intro x
    by_cases hx : 4 ≤ euclideanSq x
    · refine le_add_left ?_
      calc ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) * I x ^ (q / 2)
          ≤ ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) *
              ENNReal.ofReal ((D * V) ^ 2 * Real.exp (-(euclideanSq x) / 16)) ^ (q / 2) :=
            mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hfarI x hx) (by positivity))
        _ = ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x) *
              ((D * V) ^ 2 * Real.exp (-(euclideanSq x) / 16)) ^ (q / 2)) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
            rw [hKf]; exact exp_mul_rpow_le_of_far hq (mul_nonneg hD0 hV0) x)
    · refine le_add_right ?_
      have hx2 : euclideanNorm x < 2 := by
        have h := sq_euclideanNorm x
        push Not at hx
        nlinarith [euclideanNorm_nonneg x]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith))) le_rfl
  have hGq : ∫⁻ x, G x ^ (q / 2) ≤ ENNReal.ofReal N ^ q := by
    have h := hD2 ψ (fun l => l.foldr coordinateDerivative ψ)
      (isSobolevFamilyLp_of_smooth q m hψ.1 hψ.2.1)
    have h2 : (∫⁻ x, G x ^ (q / 2)) ^ (1 / q) ≤ ENNReal.ofReal N := by
      refine h.trans ?_
      calc ENNReal.ofReal C₂ * sobolevSeminormLp m q (fun l => l.foldr coordinateDerivative ψ)
          ≤ ENNReal.ofReal C₂ * ((d : ℝ≥0∞) ^ m * 1) :=
            mul_le_mul' le_rfl ((sobolevSeminormLp_le_sobolevNormOn hq.le hψ).trans
              (mul_le_mul' le_rfl hψn))
        _ = _ := by
            rw [mul_one, hN, ENNReal.ofReal_mul hC₂, ENNReal.ofReal_pow (Nat.cast_nonneg d),
              ENNReal.ofReal_natCast]
    calc ∫⁻ x, G x ^ (q / 2) = ((∫⁻ x, G x ^ (q / 2)) ^ (1 / q)) ^ q := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow h2 hq0.le
  have hgm : Measurable fun x : Vec d =>
      ENNReal.ofReal (Kf * Real.exp (-(euclideanSq x) / (4 * (16 / q)))) :=
    (measurable_const.mul (Real.continuous_exp.comp
      (continuous_euclideanSq.neg.div_const _)).measurable).ennreal_ofReal
  have hmain : ∫⁻ x, I x ^ (q / 2) ≤ ENNReal.ofReal c ^ (q / 2) * ENNReal.ofReal N ^ q :=
    calc ∫⁻ x, I x ^ (q / 2) ≤ ∫⁻ x, (ENNReal.ofReal c * G x) ^ (q / 2) :=
          lintegral_mono fun x => ENNReal.rpow_le_rpow (hIG x) (by positivity)
      _ = ENNReal.ofReal c ^ (q / 2) * ∫⁻ x, G x ^ (q / 2) := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ q / 2)]
          rw [lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)]
      _ ≤ _ := mul_le_mul' le_rfl hGq
  have hgauss : ∫⁻ x : Vec d, ENNReal.ofReal (Kf * Real.exp (-(euclideanSq x) / (4 * (16 / q)))) =
      ENNReal.ofReal (Kf * E) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hEi.const_mul Kf)
      (Eventually.of_forall fun x => mul_nonneg hKf0 (Real.exp_pos _).le), integral_const_mul, hE]
  have hfin : ENNReal.ofReal (Real.exp (2 * (q - 1))) * (ENNReal.ofReal c ^ (q / 2) *
      ENNReal.ofReal N ^ q) + ENNReal.ofReal (Kf * E) =
      ENNReal.ofReal (Real.exp (2 * (q - 1)) * (c ^ (q / 2) * N ^ q) + Kf * E) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hc0 (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hN0 hq0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hc0 _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (Real.rpow_nonneg hc0 _) (Real.rpow_nonneg hN0 _))) (mul_nonneg hKf0 hE0)]
  rw [← hfin]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ hgm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hgauss]
  exact add_le_add (mul_le_mul' le_rfl hmain) le_rfl

/-! ## The boundary terms `j < k` in `L^p(Ψ)` -/

/-- `‖ψ‖_{L¹} ≤ |B₁|^{1 - 1/q}` as a real inequality. -/
theorem integral_norm_le_of_sobolevNormOn {α q : ℝ} (hq : 1 < q) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (originBall d 1) ψ) (hn : sobolevNormOn α q (originBall d 1) ψ ≤ 1) :
    ∫ y, ‖ψ y‖ ≤ (volume (originBall d 1) ^ (1 - 1 / q)).toReal := by
  have hq0 : 0 < q := by linarith
  have hψI : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
  rw [integral_norm_eq_lintegral_enorm hψI.aestronglyMeasurable]
  exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by
    have : 1 / q ≤ 1 := by rw [div_le_one hq0]; linarith
    linarith) volume_unitOriginBall_ne_top) (lintegral_enorm_le_of_sobolevNormOn hq.le hψ hn)

/-- `|Φ(1/2) ∗ Δ^k ψ (x)| ≤ D ‖ψ‖_{L¹}` at every `x`: all the derivatives on the kernel, and
`|∂^l Φ(1/2, z)| ≤ M Φ(1, z) ≤ M (4π)^{-d/2}`. -/
theorem abs_heatSmooth_half_iterLaplacian_le (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ → ∀ V : ℝ,
      ∫ y, ‖ψ y‖ ≤ V → ∀ x : Vec d, |heatSmooth (1 / 2) (iterLaplacian k ψ) x| ≤ D * V := by
  set L : (Fin k → Fin d) → List (Fin d) := fun w => (doubledList w).reverse with hL
  have hM := fun w : Fin k → Fin d =>
    abs_heatKernelDeriv_le_heatKernel (d := d) (b := 1 / 2) (by norm_num) (L w)
  choose M hM0 hMb using hM
  set P0 : ℝ := (4 * Real.pi * 1) ^ (-(d : ℝ) / 2) with hP0
  have hP00 : 0 ≤ P0 := by positivity
  refine ⟨∑ w, M w * P0, Finset.sum_nonneg fun w _ => mul_nonneg (hM0 w) hP00,
    fun ψ hψ V hL1 x => ?_⟩
  rw [heatSmooth_iterLaplacian_eq_sum_kernel _ hψ.1 hψ.2.1 k x, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  have hψI : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
  have hbound : ∀ y, ‖heatKernelDeriv (1 / 2) (L w) (x - y) * ψ y‖ ≤ M w * P0 * |ψ y| :=
    fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hMb w (x - y)
      have h2 : euclideanHeatKernel (2 * (1 / 2)) (x - y) ≤ P0 := by
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, hP0]
        unfold euclideanHeatKernel
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zero_le_euclideanSq _)) (by positivity)))
      have hMw := hM0 w
      calc |heatKernelDeriv (1 / 2) (L w) (x - y)| * |ψ y|
          ≤ M w * euclideanHeatKernel (2 * (1 / 2)) (x - y) * |ψ y| := by gcongr
        _ ≤ M w * P0 * |ψ y| := by gcongr
  rw [kconv_apply]
  calc |∫ y, heatKernelDeriv (1 / 2) (L w) (x - y) * ψ y|
      ≤ ∫ y, M w * P0 * |ψ y| := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (hψI.abs.const_mul _) (Eventually.of_forall hbound)
    _ = M w * P0 * ∫ y, ‖ψ y‖ := by
        rw [integral_const_mul]
        simp only [Real.norm_eq_abs]
    _ ≤ M w * P0 * V := by
        have := hM0 w
        gcongr

/-- **The test side of the boundary terms** in `L^q(Ψ^{1-q})`:
`∫ exp((q - 1)|x|) |Φ(1/2) ∗ Δ^k ψ|^q ≤ C` over the tests in the unit ball of `W^{α,q}(B₁)`
(the bound by `‖ψ‖_{L¹}` near `B₂`, the Gaussian decay away from `B₂`). -/
theorem lintegral_boundary_test_weighted_le (α : ℝ) (k : ℕ) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      sobolevNormOn α q (originBall d 1) ψ ≤ 1 →
      ∫⁻ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) *
        ‖heatSmooth (1 / 2) (iterLaplacian k ψ) x‖ₑ ^ q ≤ ENNReal.ofReal C := by
  have hq0 : 0 < q := by linarith
  obtain ⟨Dn, hDn0, hnear⟩ := abs_heatSmooth_half_iterLaplacian_le (d := d) k
  obtain ⟨D, hD0, hfar⟩ := abs_heatSmooth_iterLaplacian_le_far_of_L1 (d := d) k
  set V : ℝ := (volume (originBall d 1) ^ (1 - 1 / q)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set A : ℝ := Real.exp (2 * (q - 1)) * (Dn * V) ^ q * Real.exp 1 with hA
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg (mul_nonneg hDn0 hV0) _)) (Real.exp_pos _).le
  set Kf : ℝ := (D * V) ^ q * Real.exp (16 * (q - 1) ^ 2 / q) with hKf
  have hKf0 : 0 ≤ Kf := mul_nonneg (Real.rpow_nonneg (mul_nonneg hD0 hV0) _) (Real.exp_pos _).le
  set g : Vec d → ℝ := fun x => A * Real.exp (-(euclideanSq x) / (4 * 1)) +
    Kf * Real.exp (-(euclideanSq x) / (4 * (16 / q))) with hg
  have hgi : Integrable g :=
    ((integrable_exp_neg_euclideanSq_div one_pos).const_mul A).add
      ((integrable_exp_neg_euclideanSq_div (by positivity)).const_mul Kf)
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    simp only [hg]; exact add_nonneg (mul_nonneg hA0 (Real.exp_pos _).le)
      (mul_nonneg hKf0 (Real.exp_pos _).le)
  refine ⟨∫ x, g x, integral_nonneg hg0, fun ψ hψ hψn => ?_⟩
  have hL1 : ∫ y, ‖ψ y‖ ≤ V := integral_norm_le_of_sobolevNormOn hq hψ hψn
  have hpt : ∀ x, Real.exp ((q - 1) * euclideanNorm x) *
      |heatSmooth (1 / 2) (iterLaplacian k ψ) x| ^ q ≤ g x := by
    intro x
    set h := heatSmooth (1 / 2) (iterLaplacian k ψ) x with hh
    by_cases hx : 4 ≤ euclideanSq x
    · have hb := hfar ψ hψ V hV0 hL1 (1 / 2) (by norm_num) (by norm_num) x hx
      have h2 : |h| ^ q ≤ ((D * V) ^ 2 * Real.exp (-(euclideanSq x) / 16)) ^ (q / 2) := by
        rw [show |h| ^ q = (|h| ^ 2) ^ (q / 2) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring]
        refine Real.rpow_le_rpow (sq_nonneg _) ?_ (by positivity)
        calc |h| ^ 2 ≤ (D * V * Real.exp (-(euclideanSq x) / 32)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hb 2
          _ = _ := by
              rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
                show -(euclideanSq x) / 32 + -(euclideanSq x) / 32 = -(euclideanSq x) / 16 by ring]
      calc Real.exp ((q - 1) * euclideanNorm x) * |h| ^ q
          ≤ Real.exp ((q - 1) * euclideanNorm x) *
              ((D * V) ^ 2 * Real.exp (-(euclideanSq x) / 16)) ^ (q / 2) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ ≤ Kf * Real.exp (-(euclideanSq x) / (4 * (16 / q))) := by
            rw [hKf]; exact exp_mul_rpow_le_of_far hq (mul_nonneg hD0 hV0) x
        _ ≤ g x := by
            simp only [hg]
            linarith [mul_nonneg hA0 (Real.exp_pos (-(euclideanSq x) / (4 * 1))).le]
    · push Not at hx
      have hx2 : euclideanNorm x < 2 := by
        have h := sq_euclideanNorm x
        nlinarith [euclideanNorm_nonneg x]
      have hb := hnear ψ hψ V hL1 x
      have h1 : Real.exp ((q - 1) * euclideanNorm x) ≤ Real.exp (2 * (q - 1)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h2 : |h| ^ q ≤ (Dn * V) ^ q := Real.rpow_le_rpow (abs_nonneg _) hb hq0.le
      have h3 : 1 ≤ Real.exp 1 * Real.exp (-(euclideanSq x) / (4 * 1)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      calc Real.exp ((q - 1) * euclideanNorm x) * |h| ^ q
          ≤ Real.exp (2 * (q - 1)) * (Dn * V) ^ q :=
            mul_le_mul h1 h2 (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
        _ ≤ Real.exp (2 * (q - 1)) * (Dn * V) ^ q *
              (Real.exp 1 * Real.exp (-(euclideanSq x) / (4 * 1))) :=
            le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le
              (Real.rpow_nonneg (mul_nonneg hDn0 hV0) _)) h3
        _ = A * Real.exp (-(euclideanSq x) / (4 * 1)) := by rw [hA]; ring
        _ ≤ g x := by
            simp only [hg]
            linarith [mul_nonneg hKf0 (Real.exp_pos (-(euclideanSq x) / (4 * (16 / q)))).le]
  calc ∫⁻ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) *
        ‖heatSmooth (1 / 2) (iterLaplacian k ψ) x‖ₑ ^ q
      = ∫⁻ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x) *
          |heatSmooth (1 / 2) (iterLaplacian k ψ) x| ^ q) := by
        refine lintegral_congr fun x => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ ∫⁻ x, ENNReal.ofReal (g x) := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hg0)).symm

/-- **A boundary term** `ρ^{(j)}(1)` (AKM.txt 29866-29870, localized): `∫ F Φ(1) ∗ χ =
∫ (Φ(1/2) ∗ F) (Φ(1/2) ∗ χ)`, then Hölder's inequality with `Ψ^{1/p} Ψ^{-1/p}`. -/
theorem enorm_integral_mul_heatSmooth_one_le_Lp {p q : ℝ} (hpq : p.HolderConjugate q)
    {F : Vec d → ℝ} (hFm : Measurable F)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2)) {χ : Vec d → ℝ}
    (hχ : Continuous χ) (hcχ : HasCompactSupport χ) :
    ‖∫ x, F x * heatSmooth 1 χ x‖ₑ ≤
      (∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth (1 / 2) F x‖ₑ ^ p) ^ (1 / p) *
        (∫⁻ x, ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) *
          ‖heatSmooth (1 / 2) χ x‖ₑ ^ q) ^ (1 / q) := by
  have hp0 := hpq.pos
  have hq0 := hpq.symm.pos
  have hsplit : ∫ x, F x * heatSmooth 1 χ x =
      ∫ x, heatSmooth (1 / 2) F x * heatSmooth (1 / 2) χ x := by
    have h := integral_mul_heatSmooth_add_eq hFm hF (a := 1 / 2) (b := 1 / 2) (by norm_num)
      (by norm_num) hχ hcχ
    rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h
  set wp : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (expWeight x) with hwp
  set wq : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp ((q - 1) * euclideanNorm x)) with hwq
  have hwpm : Measurable wp := measurable_expWeight.ennreal_ofReal
  have hwqm : Measurable wq :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_euclideanNorm)).measurable.ennreal_ofReal
  have hGm : Measurable fun x => ‖heatSmooth (1 / 2) F x‖ₑ :=
    (stronglyMeasurable_heatSmooth hFm _).measurable.enorm
  have hHm : Measurable fun x => ‖heatSmooth (1 / 2) χ x‖ₑ :=
    (stronglyMeasurable_heatSmooth hχ.measurable _).measurable.enorm
  have hf : AEMeasurable (fun x => wp x ^ (1 / p) * ‖heatSmooth (1 / 2) F x‖ₑ) volume :=
    ((hwpm.pow_const _).mul hGm).aemeasurable
  have hg : AEMeasurable (fun x => wq x ^ (1 / q) * ‖heatSmooth (1 / 2) χ x‖ₑ) volume :=
    ((hwqm.pow_const _).mul hHm).aemeasurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf hg
  have e0 : ∀ x, wp x ^ (1 / p) * ‖heatSmooth (1 / 2) F x‖ₑ *
      (wq x ^ (1 / q) * ‖heatSmooth (1 / 2) χ x‖ₑ) =
      ‖heatSmooth (1 / 2) F x‖ₑ * ‖heatSmooth (1 / 2) χ x‖ₑ := fun x => by
    have := ofReal_expWeight_rpow_mul_rpow hpq x
    calc wp x ^ (1 / p) * ‖heatSmooth (1 / 2) F x‖ₑ * (wq x ^ (1 / q) * ‖heatSmooth (1 / 2) χ x‖ₑ)
        = (wp x ^ (1 / p) * wq x ^ (1 / q)) *
            (‖heatSmooth (1 / 2) F x‖ₑ * ‖heatSmooth (1 / 2) χ x‖ₑ) := by ring
      _ = _ := by rw [hwp, hwq, this, one_mul]
  have e1 : ∀ x, (wp x ^ (1 / p) * ‖heatSmooth (1 / 2) F x‖ₑ) ^ p =
      wp x * ‖heatSmooth (1 / 2) F x‖ₑ ^ p := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
      ENNReal.rpow_one]
  have e2 : ∀ x, (wq x ^ (1 / q) * ‖heatSmooth (1 / 2) χ x‖ₑ) ^ q =
      wq x * ‖heatSmooth (1 / 2) χ x‖ₑ ^ q := fun x => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
  simp only [Pi.mul_apply, e0, e1, e2] at h
  rw [hsplit]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp_rw [enorm_mul]
  exact h

/-- `F ∈ L^p(Ψ)`, `p > 2`, gives `F ∈ L²(Ψ)`: `F² ≤ 1 + |F|^p`. -/
theorem integrable_expWeight_sq_of_rpow {p : ℝ} (hp : 2 < p) {F : Vec d → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * |F x| ^ p)) :
    Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2) := by
  have hc : Continuous fun x : Vec d => Real.exp (-euclideanNorm x) :=
    Real.continuous_exp.comp continuous_euclideanNorm.neg
  refine ((integrable_expWeight.add hF).mono' (hc.aestronglyMeasurable.mul (hFm.pow 2))
    (Eventually.of_forall fun x => ?_))
  have he := Real.exp_pos (-euclideanNorm x)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hF2 : F x ^ 2 ≤ 1 + |F x| ^ p := by
    rcases le_or_gt |F x| 1 with h | h
    · have : F x ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (F x)]
      linarith [Real.rpow_nonneg (abs_nonneg (F x)) p]
    · have : F x ^ 2 ≤ |F x| ^ p := by
        rw [← sq_abs, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h.le (by push_cast; linarith)
      linarith
  show Real.exp (-euclideanNorm x) * F x ^ 2 ≤
    expWeight x + Real.exp (-euclideanNorm x) * |F x| ^ p
  rw [expWeight]
  nlinarith

/-! ## Remark D.6, (D.26) -/

/-- The hypothesis of the Taylor formula (D.21) from `F ∈ L²(Ψ)`, in every dimension. -/
theorem integrable_mul_exp_norm_sq_of_weighted' {F : Vec d → ℝ}
    (hFm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun x => Real.exp (-euclideanNorm x) * F x ^ 2)) :
    Integrable (fun x => F x * Real.exp (-(‖x‖ ^ 2) / 16)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : ∀ x : Vec 0, euclideanNorm x = 0 := fun v => by
      simp [euclideanNorm, euclideanSq, dot]
    have h1 : ∀ x : Vec 0, ‖x‖ = 0 := fun x => by simp [Subsingleton.elim x 0]
    refine ((integrable_expWeight.add hF).div_const 2).mono'
      (hFm.mul (by fun_prop : Continuous fun x : Vec 0 =>
        Real.exp (-(‖x‖ ^ 2) / 16)).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    simp only [h0, h1, expWeight, neg_zero, Real.exp_zero, one_mul, mul_one, Real.norm_eq_abs,
      Pi.add_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    nlinarith [sq_nonneg (|F x| - 1), sq_abs (F x)]
  · exact integrable_mul_exp_norm_sq_of_weighted hd hFm hF

theorem ofReal_sq_eq_enorm_rpow_two (a : ℝ) : ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ (2 : ℝ) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    Real.rpow_two, sq_abs]

/-- **The pathwise bound of the pairing** (the proof of (D.1), Step 2, localized as in Remark D.6,
AKM.txt 30083-30110): for a test `ψ` in the unit ball of `W^{m,q}(B₁)`, `q = p/(p - 1)`,
`|∫ F ψ| ≤ C ‖(∫_0^1 t^m |Φ(t) ∗ F|² dt/t)^{1/2}‖_{L^p(Ψ)}`. The Taylor formula (D.21) is of the
order `k` with `k - 1 ≤ α/2 < k`, `α = m`: AKM.txt 29806 prints "k − 1 ⩽ 2α < k", where `2α` is the
fraction `α/2` (as "2t" in (D.22) is `t/2`), so `k = ⌊m/2⌋ + 1` (any `k` with `2k > α` works,
since (D.3) is used for `∇^{2k}`, and the smallest is taken). The terms `j < k` (D.24) use
`‖Φ(1/2) ∗ F‖_{L^p(Ψ)} ≤ C (square function)` (the two FILLs above); the remainder (D.23) is
`lintegral_remainder_weighted_le` with the test side `lintegral_remainder_test_weighted_le`. -/
theorem enorm_integral_mul_le_heatSquare_Lp (m : ℕ) (hm : 1 ≤ m) (p : ℝ) (hp : 2 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ F : Vec d → ℝ, Measurable F →
      Integrable (fun x => Real.exp (-euclideanNorm x) * |F x| ^ p) →
      ∀ ψ : Vec d → ℝ, IsSpatialTest (originBall d 1) ψ →
      sobolevNormOn (m : ℝ) (p / (p - 1)) (originBall d 1) ψ ≤ 1 →
      ‖∫ x, F x * ψ x‖ₑ ≤ K *
        (∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          (∫⁻ t in Ioc (0 : ℝ) 1,
            ENNReal.ofReal (t ^ m / t) * ‖heatSmooth t F x‖ₑ ^ (2 : ℝ)) ^ (p / 2)) ^ (1 / p) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  set q := p / (p - 1) with hqdef
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
  have hq : 1 < q := hpq.symm.lt
  set P := (n + 1) / 2 with hPdef
  set e := 2 * P - n with hedef
  have hP : n + e = 2 * P := by omega
  have he : e + (n + 1) + 1 = 2 * (P + 1) := by omega
  obtain ⟨CR, hCR0, hR⟩ := lintegral_remainder_test_weighted_le (d := d) (n + 1) (P + 1) e he hq
  have hB := fun k : ℕ => lintegral_boundary_test_weighted_le (d := d) ((n + 1 : ℕ) : ℝ) k hq
  choose CB hCB0 hCB using hB
  set A0 : ℝ≥0∞ := ENNReal.ofReal (4 * 2 ^ ((d : ℝ) / 2)) ^ p *
    ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) *
    ENNReal.ofReal (4 ^ (n + 1 - 1)) ^ (p / 2) with hA0
  set H0 : ℝ≥0∞ := ENNReal.ofReal (2 ^ ((d : ℝ) / 2) * Real.exp 2) with hH0
  have hp' : (0 : ℝ) ≤ 1 / p := hpq.one_div_nonneg
  have hq' : (0 : ℝ) ≤ 1 / q := hpq.symm.one_div_nonneg
  have hHA : H0 * A0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hp0.le zero_le_two) ENNReal.ofReal_ne_top))
  refine ⟨(∑ k ∈ Finset.range (P + 1), (H0 * A0) ^ (1 / p) * ENNReal.ofReal (CB k) ^ (1 / q)) +
    ENNReal.ofReal (2 ^ n * 2) ^ (1 / 2 : ℝ) * ENNReal.ofReal CR ^ (1 / q), ?_,
    fun F hFm hF ψ hψ hψn => ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun k _ => ?_, ?_⟩
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp' hHA)
        (ENNReal.rpow_ne_top_of_nonneg hq' ENNReal.ofReal_ne_top)
    · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg hq' ENNReal.ofReal_ne_top)
  set S : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
    (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (n + 1) / t) *
      ‖heatSmooth t F x‖ₑ ^ (2 : ℝ)) ^ (p / 2) with hS
  have hF2 := integrable_expWeight_sq_of_rpow hp hFm.aestronglyMeasurable hF
  have hsupp : ∀ z ∈ tsupport ψ, ‖z‖ ≤ 1 := fun z hz =>
    (norm_lt_one_of_mem_originBall (hψ.2.2 hz)).le
  have hsm := iterLaplacian_smooth hψ.1 hψ.2.1
  -- `‖Φ(1/2) ∗ F‖^p_{L^p(Ψ)} ≤ H0 A0 S`
  have hsg : ∀ a b : ℝ, 0 < a → 0 < b → ∀ x,
      heatSmooth a (heatSmooth b F) x = heatSmooth (a + b) F x := fun a b ha hb x =>
    (heatSmooth_add_of_integrable ha hb hFm.aestronglyMeasurable x
      (integrable_euclideanHeatKernel_mul_of_weighted hFm.aestronglyMeasurable hF2
        (add_pos ha hb) x)).symm
  have hHUm : Measurable (fun z : ℝ × Vec d => heatSmooth z.1 F z.2) :=
    measurable_heatSmooth_comp hFm (tf := id) measurable_id
  have hhalf : ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth (1 / 2) F x‖ₑ ^ p ≤
      H0 * A0 * S := by
    have h1 := lintegral_expWeight_heatFlow_half_le (U := fun t x => heatSmooth t F x) hp1 hsg
      (stronglyMeasurable_heatSmooth hFm _).measurable
    have h2 := lintegral_expWeight_heatFlow_tau_le (U := fun t x => heatSmooth t F x)
      (Nat.le_add_left 1 n) hp1 hsg hHUm (fun t _ x => rfl)
    have h3 : ∫⁻ x, ENNReal.ofReal (expWeight x) * (∫⁻ t in Ioc (0 : ℝ) 1,
        ENNReal.ofReal (t ^ (n + 1) / t) * ENNReal.ofReal (heatSmooth t F x ^ 2)) ^ (p / 2) = S := by
      simp only [hS, expWeight, ofReal_sq_eq_enorm_rpow_two]
    rw [h3] at h2
    calc _ ≤ H0 * ∫⁻ x, ENNReal.ofReal (expWeight x) * ‖heatSmooth (3 / 8) F x‖ₑ ^ p := h1
      _ ≤ H0 * (A0 * S) := mul_le_mul' le_rfl h2
      _ = H0 * A0 * S := (mul_assoc _ _ _).symm
  rw [integral_mul_heatTaylor hFm.aestronglyMeasurable
    (integrable_mul_exp_norm_sq_of_weighted' hFm.aestronglyMeasurable hF2) hψ.1 hψ.2.1 hsupp P,
    add_mul, Finset.sum_mul]
  refine enorm_sub_le.trans (add_le_add ?_ ?_)
  · refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [enorm_mul]
    have hcoef : ‖(-1 : ℝ) ^ k / (Nat.factorial k : ℝ)‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (by positivity : (0 : ℝ) < Nat.factorial k), ENNReal.ofReal_le_one]
      exact div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)) (by positivity)
    have hb := enorm_integral_mul_heatSmooth_one_le_Lp hpq hFm hF2 (hsm k).1.continuous (hsm k).2
    calc ‖(-1 : ℝ) ^ k / (Nat.factorial k : ℝ)‖ₑ * ‖∫ x, F x * heatSmooth 1 (iterLaplacian k ψ) x‖ₑ
        ≤ 1 * ((H0 * A0 * S) ^ (1 / p) * ENNReal.ofReal (CB k) ^ (1 / q)) := by
          refine mul_le_mul' hcoef (hb.trans (mul_le_mul' ?_ ?_))
          · exact ENNReal.rpow_le_rpow hhalf hp'
          · exact ENNReal.rpow_le_rpow (hCB k ψ hψ hψn) hq'
      _ = _ := by
          rw [one_mul, ENNReal.mul_rpow_of_nonneg _ _ hp']
          ring
  · rw [intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hX : ∫⁻ x, ENNReal.ofReal (expWeight x) * heatSquareDensityLoc n F x ^ (p / 2) = S := by
      simp only [hS, expWeight]
      refine lintegral_congr fun x => ?_
      congr 2
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [pow_succ, mul_div_assoc, div_self ht.1.ne', mul_one]
    calc ∫⁻ s in Ioc (0 : ℝ) 1, ‖(-s) ^ P / (Nat.factorial P : ℝ) *
          ∫ x, F x * heatSmooth s (iterLaplacian (P + 1) ψ) x‖ₑ
        ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ P) *
            ‖∫ x, F x * heatSmooth s (iterLaplacian (P + 1) ψ) x‖ₑ := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          rw [enorm_mul]
          gcongr
          rw [Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_div, abs_pow, abs_neg, abs_of_pos hs.1,
            abs_of_pos (by positivity : (0 : ℝ) < Nat.factorial P)]
          exact div_le_self (by have := hs.1; positivity)
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero P))
      _ ≤ _ := lintegral_remainder_weighted_le hpq hFm hF2 hP (hsm (P + 1)).1.continuous
            (hsm (P + 1)).2
      _ ≤ ENNReal.ofReal (2 ^ n * 2) ^ (1 / 2 : ℝ) * (S ^ (1 / p) * ENNReal.ofReal CR ^ (1 / q)) := by
          rw [hX]
          exact mul_le_mul' le_rfl (mul_le_mul' le_rfl
            (ENNReal.rpow_le_rpow (hR ψ hψ hψn) hq'))
      _ = _ := by ring

/-- **Remark D.6, (D.26)** (AKM.txt 30078-30082): for `m ∈ ℕ`, `m ≥ 1`, and `p ∈ (2, ∞)`,
`‖u‖_{W^{-m,p}(B₁)} ≤ C (∫ exp(-|x|) (∫_0^1 t^m |u ∗ Φ(t, ·)(x)|² dt/t)^{p/2} dx)^{1/p}`.
The order of the Taylor formula (D.21) is `k = ⌊m/2⌋ + 1`: AKM.txt 29806 prints
"k − 1 ⩽ 2α < k" for `k - 1 ≤ α/2 < k` (and "2t" for `t/2` in (D.22)). -/
theorem remarkD6_D26 : remarkD6_D26_statement d := by
  intro m hm p hp
  obtain ⟨K, hK, hb⟩ := enorm_integral_mul_le_heatSquare_Lp (d := d) m hm p hp
  refine ⟨K.toReal, ENNReal.toReal_nonneg, fun u hum hu => ?_⟩
  rw [ENNReal.ofReal_toReal hK]
  set u' := hum.mk u with hu'def
  have hu'm : Measurable u' := hum.stronglyMeasurable_mk.measurable
  have huu' : u =ᵐ[volume] u' := hum.ae_eq_mk
  have hu' : Integrable (fun x => Real.exp (-euclideanNorm x) * |u' x| ^ p) :=
    hu.congr (by filter_upwards [huu'] with x hx; rw [hx])
  have hheat : ∀ t x, heatSmooth t u x = heatSmooth t u' x := fun t x => by
    show kconv _ u x = kconv _ u' x
    rw [kconv_apply, kconv_apply]
    exact integral_congr_ae (by filter_upwards [huu'] with y hy; rw [hy])
  simp_rw [hheat]
  unfold negativeSobolevNormBall
  refine iSup_le fun g => ?_
  have hzero : ∀ x ∉ originBall d 1, u x * g.1 x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (g.2.1.2.2 h), mul_zero]
  have hint : ∫ x, u x * g.1 x = ∫ x, u' x * g.1 x :=
    integral_congr_ae (by filter_upwards [huu'] with x hx; rw [hx])
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hint, ← Real.enorm_eq_ofReal_abs]
  exact hb u' hu'm hu' g.1 g.2.1 g.2.2

end QSH
