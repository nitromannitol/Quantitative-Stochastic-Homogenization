import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Random
import QuantitativeStochasticHomogenization.Ch08.Sec06.GreenInputs

/-!
# Section 8.6: Corollary 8.21, (8.74) by integration in time

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Corollary 8.21 (AKM.txt 20684–20705) and its proof (AKM.txt 21433–21446):

"We can immediately pass from (8.70) to (8.74) by integration in time, using formula (8.49) and,
in dimension d = 2, the formula (8.50)."

This module carries out the integration in time of (8.70) for one realization, with (8.49)
(`ellipticGreenOf` for `d > 2`):

* `integral_rpow_mul_gaussianDecay`: `∫_0^∞ t^{-β} t^{-d/2} exp(-α|z|²/(4t)) dt =
  (4/(α|z|²))^a Γ(a)`, `a = d/2 + β - 1 > 0` (the substitution `t = 1/s` and the Gamma
  integral); with `|z|² = R²` this is `(4/α)^a Γ(a) R^{-2β} R^{2-d}`
  (`four_div_mul_sq_rpow`);
* `abs_setIntegral_Ioi_le_of_gaussian`: the time integral of a function bounded by (8.47) at every
  time and by the (8.70)-type bound `K t^{-β} t^{-d/2} exp(-α|z|²/(4t))` for `√t ⩾ ρ`, split at
  `t = ρ²`: the large times give `K (4/α)^a Γ(a) R^{-2β} R^{2-d}`, the small times are bounded by
  (8.47) alone, and their contribution `∫_0^{ρ²} t^{-d/2} exp(-α R²/(4t)) dt` is written out;
* `ellipticGreen_sub_homogenizedEllipticGreen_le` (`d > 2`): the existence of `G(x, y)` and
  `Ḡ(x - y)` (`HasEllipticGreenOf`, `HasHomogenizedEllipticGreen`) and
  `|G(x, y) - Ḡ(x - y)| ⩽ K (4/α)^a Γ(a) R^{-2β} R^{2-d} + (K_A + K̄) ∫_0^{ρ²} t^{-d/2}
  exp(-α R²/(4t)) dt`, `R = |x - y|`, from (8.47) for `P`, the Gaussian bound of `P̄`, and the
  (8.70)-type bound above `ρ`.

The exponent: with (8.70), `β = δ(d - σ)`, so the gain is `R^{-δ'}`, `δ' = 2δ(d - σ)`.

The small-time term. The printed proof integrates (8.70), which holds only for `√t ⩾ Y_σ(y)`;
for `t < Y_σ(y)²` only (8.47) is available, and its contribution is
`R^{2-d} ∫_{R²/Y²}^∞ s^{d/2-2} e^{-αs/4} ds`, which has no factor `R^{-δ'}` when `R` is close
to `Y_σ(y)`. ROUTE DEVIATION (erratum 8.21-small, ruling of lc-coord, 10 Dec): the corollary's
scale is `ρ^q`, `ρ` the scale of Theorem 8.20 at `σ' = (σ + d)/2` (with `ρ ⩾ 1`) and
`q = σ'/σ > 1`; for `|x - y| ⩾ ρ^q` the small times are bounded by (8.47) alone
(`setIntegral_gaussianDecay_Ioc_le_of_rpow_le`), and (8.74) follows for `d > 2`
(`ellipticGreen_sub_homogenizedEllipticGreen_le_of_rpow_le`) with
`δ' = min(2β, 2(1 - 1/q))`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanSq_nonneg_c821 (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem euclideanSq_pos_c821 {x : Vec d} (hx : 0 < euclideanNorm x) :
    0 < euclideanSq x := by
  unfold euclideanNorm at hx
  exact Real.sqrt_pos.1 hx

private theorem euclideanNorm_sq_c821 (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg_c821 x)

/-! ## The Gaussian time integral -/

/-- The time profile `t ↦ t^{-d/2} exp(-α|z|²/(4t))` is measurable. -/
theorem measurable_gaussianDecay_time (α : ℝ) (z : Vec d) :
    Measurable (fun t : ℝ => gaussianDecay α t z) := by
  unfold gaussianDecay
  fun_prop

/-- The change of variables `t = 1/s` in the time profile: for `s > 0`,
`s^{-2} (s^{-1})^{-β} (s^{-1})^{-d/2} exp(-α|z|²/(4 s^{-1})) = s^{a-1} exp(-(α|z|²/4) s)`,
`a = d/2 + β - 1`. -/
private theorem gaussianDecay_inv_eq {α β s : ℝ} (hs : 0 < s) (z : Vec d) :
    (|(-1 : ℝ)| * s ^ ((-1 : ℝ) - 1)) • ((s ^ (-1 : ℝ)) ^ (-β) * gaussianDecay α (s ^ (-1 : ℝ)) z) =
      s ^ (((d : ℝ) / 2 + β - 1) - 1) * Real.exp (-(α * euclideanSq z / 4 * s)) := by
  unfold gaussianDecay
  rw [smul_eq_mul, abs_neg, abs_one, one_mul, ← Real.rpow_mul hs.le, ← Real.rpow_mul hs.le,
    Real.rpow_neg_one]
  have hexp : -(α * euclideanSq z) / (4 * s⁻¹) = -(α * euclideanSq z / 4 * s) := by
    field_simp
  rw [hexp, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hs, ← Real.rpow_add hs]
  congr 2
  ring

/-- **The Gaussian time integral.** For `α > 0`, `z ≠ 0` and `a = d/2 + β - 1 > 0`,
`t ↦ t^{-β} t^{-d/2} exp(-α|z|²/(4t))` is integrable on `(0, ∞)` and
`∫_0^∞ t^{-β} t^{-d/2} exp(-α|z|²/(4t)) dt = (4/(α|z|²))^a Γ(a)`. -/
theorem integral_rpow_mul_gaussianDecay {α β : ℝ} (hα : 0 < α) {z : Vec d}
    (hz : 0 < euclideanNorm z) (ha : 0 < (d : ℝ) / 2 + β - 1) :
    IntegrableOn (fun t => t ^ (-β) * gaussianDecay α t z) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-β) * gaussianDecay α t z =
        (4 / (α * euclideanSq z)) ^ ((d : ℝ) / 2 + β - 1) *
          Real.Gamma ((d : ℝ) / 2 + β - 1) := by
  set a := (d : ℝ) / 2 + β - 1 with ha_def
  have hS := euclideanSq_pos_c821 hz
  have hA : 0 < α * euclideanSq z / 4 := by positivity
  set f : ℝ → ℝ := fun t => t ^ (-β) * gaussianDecay α t z with hf
  have heq : EqOn (fun s : ℝ => (|(-1 : ℝ)| * s ^ ((-1 : ℝ) - 1)) • f (s ^ (-1 : ℝ)))
      (fun s => s ^ (a - 1) * Real.exp (-(α * euclideanSq z / 4 * s))) (Ioi 0) :=
    fun s hs => gaussianDecay_inv_eq (mem_Ioi.1 hs) z
  have hg : IntegrableOn (fun s : ℝ => s ^ (a - 1) * Real.exp (-(α * euclideanSq z / 4 * s)))
      (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := a - 1) (p := 1) (b := α * euclideanSq z / 4)
      (by linarith) one_pos hA
    refine h.congr_fun (fun s hs => ?_) measurableSet_Ioi
    simp only [Real.rpow_one, neg_mul]
  refine ⟨(integrableOn_Ioi_comp_rpow_iff f (p := -1) (by norm_num)).1
    (hg.congr_fun heq.symm measurableSet_Ioi), ?_⟩
  rw [← integral_comp_rpow_Ioi f (p := -1) (by norm_num), setIntegral_congr_fun measurableSet_Ioi heq,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hA, one_div_div]

/-- `(4/(α R²))^a = (4/α)^a R^{-2β} R^{2-d}` for `a = d/2 + β - 1`, `α, R > 0`. -/
theorem four_div_mul_sq_rpow {α β R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    (4 / (α * R ^ 2)) ^ ((d : ℝ) / 2 + β - 1) =
      (4 / α) ^ ((d : ℝ) / 2 + β - 1) * (R ^ (-(2 * β)) * R ^ (2 - (d : ℝ))) := by
  rw [← div_div, Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
    ← Real.rpow_add hR, ← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_neg hR.le]
  congr 2
  push_cast
  ring

/-! ## The time integral split at `ρ²` -/

/-- **The time integral of a bound of type (8.47) and (8.70)** (the integration in time of AKM
21434–21435). Let `f` be measurable on `(0, ∞)` with `|f(t)| ⩽ K₁ t^{-d/2} exp(-α|z|²/(4t))` for
every `t > 0` (8.47) and `|f(t)| ⩽ K₂ t^{-β} t^{-d/2} exp(-α|z|²/(4t))` for `√t ⩾ ρ` (8.70), with
`β > 0`, `a = d/2 + β - 1 > 0`, `ρ > 0`, `z ≠ 0`. Then `f` is integrable on `(0, ∞)` and
`|∫_0^∞ f| ⩽ K₂ (4/(α|z|²))^a Γ(a) + K₁ ∫_0^{ρ²} t^{-d/2} exp(-α|z|²/(4t)) dt`. -/
theorem abs_setIntegral_Ioi_le_of_gaussian {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) {α β ρ K₁ K₂ : ℝ} {z : Vec d}
    (hα : 0 < α) (hz : 0 < euclideanNorm z) (hβ : 0 < β) (ha : 0 < (d : ℝ) / 2 + β - 1)
    (hρ : 0 < ρ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h1 : ∀ t : ℝ, 0 < t → |f t| ≤ K₁ * gaussianDecay α t z)
    (h2 : ∀ t : ℝ, 0 < t → ρ ≤ Real.sqrt t → |f t| ≤ K₂ * t ^ (-β) * gaussianDecay α t z) :
    IntegrableOn f (Ioi 0) ∧
      |∫ t in Ioi (0 : ℝ), f t| ≤
        K₂ * ((4 / (α * euclideanSq z)) ^ ((d : ℝ) / 2 + β - 1) *
          Real.Gamma ((d : ℝ) / 2 + β - 1)) +
        K₁ * ∫ t in Ioc (0 : ℝ) (ρ ^ 2), gaussianDecay α t z := by
  obtain ⟨hgi, hgv⟩ := integral_rpow_mul_gaussianDecay (β := β) hα hz ha
  set g : ℝ → ℝ := fun t => t ^ (-β) * gaussianDecay α t z with hg
  -- below `ρ²`, `1 ⩽ (ρ²)^β t^{-β}`
  have hsmall : ∀ t : ℝ, 0 < t → t ≤ ρ ^ 2 →
      gaussianDecay α t z ≤ (ρ ^ 2) ^ β * g t := by
    intro t ht htρ
    have h1le : 1 ≤ (ρ ^ 2) ^ β * t ^ (-β) := by
      rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, ← Real.div_rpow (by positivity) ht.le]
      exact Real.one_le_rpow ((one_le_div ht).2 htρ) hβ.le
    have hgd := gaussianDecay_nonneg (α := α) ht z
    calc gaussianDecay α t z = 1 * gaussianDecay α t z := (one_mul _).symm
      _ ≤ ((ρ ^ 2) ^ β * t ^ (-β)) * gaussianDecay α t z := by gcongr
      _ = (ρ ^ 2) ^ β * g t := by rw [hg]; ring
  have hsqrt : ∀ t : ℝ, ρ ^ 2 < t → ρ ≤ Real.sqrt t := fun t ht => by
    rw [← Real.sqrt_sq hρ.le]
    exact Real.sqrt_le_sqrt ht.le
  -- the domination on `(0, ∞)`
  have hdom : ∀ t : ℝ, 0 < t → |f t| ≤ (K₁ * (ρ ^ 2) ^ β + K₂) * g t := by
    intro t ht
    have hgt : 0 ≤ g t := mul_nonneg (Real.rpow_nonneg ht.le _) (gaussianDecay_nonneg ht z)
    rcases le_or_gt t (ρ ^ 2) with htρ | htρ
    · calc |f t| ≤ K₁ * gaussianDecay α t z := h1 t ht
        _ ≤ K₁ * ((ρ ^ 2) ^ β * g t) := by gcongr; exact hsmall t ht htρ
        _ ≤ (K₁ * (ρ ^ 2) ^ β + K₂) * g t := by nlinarith
    · calc |f t| ≤ K₂ * t ^ (-β) * gaussianDecay α t z := h2 t ht (hsqrt t htρ)
        _ = K₂ * g t := by rw [hg]; ring
        _ ≤ (K₁ * (ρ ^ 2) ^ β + K₂) * g t := by
          have : 0 ≤ K₁ * (ρ ^ 2) ^ β := mul_nonneg hK₁ (Real.rpow_nonneg (sq_nonneg ρ) _)
          nlinarith
  have hfi : IntegrableOn f (Ioi 0) := by
    refine Integrable.mono' (hgi.const_mul (K₁ * (ρ ^ 2) ^ β + K₂)) hf ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact hdom t ht
  refine ⟨hfi, ?_⟩
  -- the small-time profile is integrable on `(0, ρ²]`
  have hgdi : IntegrableOn (fun t => gaussianDecay α t z) (Ioc 0 (ρ ^ 2)) := by
    refine Integrable.mono' ((hgi.mono_set Ioc_subset_Ioi_self).const_mul ((ρ ^ 2) ^ β))
      (measurable_gaussianDecay_time α z).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianDecay_nonneg ht.1 z)]
    exact hsmall t ht.1 ht.2
  have hfa : IntegrableOn (fun t => |f t|) (Ioi 0) := hfi.abs
  have hsplit := setIntegral_union (Ioc_disjoint_Ioi_same (a := (0 : ℝ)) (b := ρ ^ 2))
    measurableSet_Ioi (hfa.mono_set Ioc_subset_Ioi_self)
    (hfa.mono_set (Ioi_subset_Ioi (sq_nonneg ρ)))
  rw [Ioc_union_Ioi_eq_Ioi (sq_nonneg ρ)] at hsplit
  have hI1 : ∫ t in Ioc (0 : ℝ) (ρ ^ 2), |f t| ≤ K₁ * ∫ t in Ioc (0 : ℝ) (ρ ^ 2), gaussianDecay α t z := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hfa.mono_set Ioc_subset_Ioi_self) (hgdi.const_mul K₁)
      measurableSet_Ioc fun t ht => h1 t ht.1
  have hI2 : ∫ t in Ioi (ρ ^ 2), |f t| ≤ K₂ * ∫ t in Ioi (0 : ℝ), g t := by
    rw [← integral_const_mul]
    calc ∫ t in Ioi (ρ ^ 2), |f t| ≤ ∫ t in Ioi (ρ ^ 2), K₂ * g t := by
          refine setIntegral_mono_on (hfa.mono_set (Ioi_subset_Ioi (sq_nonneg ρ)))
            (IntegrableOn.mono_set (hgi.const_mul K₂) (Ioi_subset_Ioi (sq_nonneg ρ)))
            measurableSet_Ioi
            fun t ht => ?_
          have ht0 : 0 < t := (sq_nonneg ρ).trans_lt ht
          calc |f t| ≤ K₂ * t ^ (-β) * gaussianDecay α t z := h2 t ht0 (hsqrt t ht)
            _ = K₂ * g t := by rw [hg]; ring
      _ ≤ ∫ t in Ioi (0 : ℝ), K₂ * g t := by
          refine setIntegral_mono_set (hgi.const_mul K₂) ?_
            (Eventually.of_forall (Ioi_subset_Ioi (sq_nonneg ρ)))
          refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
          exact mul_nonneg hK₂ (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
            (gaussianDecay_nonneg ht z))
  calc |∫ t in Ioi (0 : ℝ), f t| ≤ ∫ t in Ioi (0 : ℝ), |f t| := abs_integral_le_integral_abs
    _ = (∫ t in Ioc (0 : ℝ) (ρ ^ 2), |f t|) + ∫ t in Ioi (ρ ^ 2), |f t| := hsplit
    _ ≤ K₁ * (∫ t in Ioc (0 : ℝ) (ρ ^ 2), gaussianDecay α t z) + K₂ * ∫ t in Ioi (0 : ℝ), g t :=
        add_le_add hI1 hI2
    _ = _ := by rw [hgv]; ring

/-! ## (8.74) for `d > 2` -/

/-- **`t ↦ P̄(t, w)` is measurable.** -/
theorem measurable_homogenizedHeatKernel_time (A : Mat d) (w : Vec d) :
    Measurable (fun t : ℝ => homogenizedHeatKernel A t w) := by
  unfold homogenizedHeatKernel
  fun_prop

/-- **(8.74) for `d > 2` by integration in time** (AKM 21434–21435, with (8.49) for `G` and `Ḡ`),
for one realization, with the small-time term written out (see the module docstring). Let `P` be
continuous in `t > 0` at `(x, y)`, `R = |x - y| > 0`, `|P(t, x, y)| ⩽ K_A t^{-d/2}
exp(-α R²/(4t))` (8.47), `|P̄(t, x - y)| ⩽ K̄ t^{-d/2} exp(-α R²/(4t))`, and
`|P(t, x, y) - P̄(t, x - y)| ⩽ K t^{-β} t^{-d/2} exp(-α R²/(4t))` for `√t ⩾ ρ` (8.70), `β > 0`,
`ρ > 0`. Then `G(x, y)` and `Ḡ(x - y)` exist and
`|G(x, y) - Ḡ(x - y)| ⩽ K (4/α)^a Γ(a) R^{-2β} R^{2-d} + (K_A + K̄) ∫_0^{ρ²} t^{-d/2}
exp(-α R²/(4t)) dt`, `a = d/2 + β - 1`. -/
theorem ellipticGreen_sub_homogenizedEllipticGreen_le (hd : 2 < d)
    {P : ℝ → Vec d → Vec d → ℝ} {aBar : Mat d} {x y : Vec d}
    (hcont : ContinuousOn (fun t => P t x y) (Ioi 0)) {α β ρ KA Kb K : ℝ} (hα : 0 < α)
    (hR : 0 < euclideanNorm (x - y)) (hβ : 0 < β) (hρ : 0 < ρ) (hKA : 0 ≤ KA) (hKb : 0 ≤ Kb)
    (hK : 0 ≤ K)
    (hNA : ∀ t : ℝ, 0 < t → |P t x y| ≤ KA * gaussianDecay α t (x - y))
    (hbar : ∀ t : ℝ, 0 < t → |homogenizedHeatKernel aBar t (x - y)| ≤
      Kb * gaussianDecay α t (x - y))
    (h870 : ∀ t : ℝ, 0 < t → ρ ≤ Real.sqrt t →
      |P t x y - homogenizedHeatKernel aBar t (x - y)| ≤
        K * t ^ (-β) * gaussianDecay α t (x - y)) :
    HasEllipticGreenOf P x y ∧ HasHomogenizedEllipticGreen aBar (x - y) ∧
      |ellipticGreenOf P x y - homogenizedEllipticGreen aBar (x - y)| ≤
        K * (4 / α) ^ ((d : ℝ) / 2 + β - 1) * Real.Gamma ((d : ℝ) / 2 + β - 1) *
            euclideanNorm (x - y) ^ (-(2 * β)) * euclideanNorm (x - y) ^ (2 - (d : ℝ)) +
          (KA + Kb) * ∫ t in Ioc (0 : ℝ) (ρ ^ 2), gaussianDecay α t (x - y) := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  have ha : 0 < (d : ℝ) / 2 + β - 1 := by linarith
  have ha0 : 0 < (d : ℝ) / 2 + (0 : ℝ) - 1 := by linarith
  -- the profile `t^{-d/2} exp(-α R²/(4t))` is integrable on `(0, ∞)` for `d > 2`
  have hgi : IntegrableOn (fun t => gaussianDecay α t (x - y)) (Ioi 0) := by
    refine ((integral_rpow_mul_gaussianDecay (β := 0) hα hR ha0).1).congr_fun
      (fun t _ => ?_) measurableSet_Ioi
    simp
  have hPm : AEStronglyMeasurable (fun t => P t x y) (volume.restrict (Ioi 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hbm : AEStronglyMeasurable (fun t => homogenizedHeatKernel aBar t (x - y))
      (volume.restrict (Ioi 0)) :=
    (measurable_homogenizedHeatKernel_time aBar (x - y)).aestronglyMeasurable
  have hPi : IntegrableOn (fun t => P t x y) (Ioi 0) := by
    refine Integrable.mono' (hgi.const_mul KA) hPm ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact hNA t ht
  have hbi : IntegrableOn (fun t => homogenizedHeatKernel aBar t (x - y)) (Ioi 0) := by
    refine Integrable.mono' (hgi.const_mul Kb) hbm ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact hbar t ht
  have hG : ellipticGreenOf P x y = ∫ t in Ioi (0 : ℝ), P t x y := by
    rw [ellipticGreenOf, ite_eq_left_of_eq_true _ _ (eq_true hd)]
  have hGb : homogenizedEllipticGreen aBar (x - y) =
      ∫ t in Ioi (0 : ℝ), homogenizedHeatKernel aBar t (x - y) := by
    rw [homogenizedEllipticGreen, ellipticGreenOf, ite_eq_left_of_eq_true _ _ (eq_true hd)]
    simp only [sub_zero]
  refine ⟨by rw [HasEllipticGreenOf, ite_eq_left_of_eq_true _ _ (eq_true hd)]; exact hPi, ?_, ?_⟩
  · rw [HasHomogenizedEllipticGreen, HasEllipticGreenOf, ite_eq_left_of_eq_true _ _ (eq_true hd)]
    simpa only [sub_zero] using hbi
  obtain ⟨-, hbd⟩ := abs_setIntegral_Ioi_le_of_gaussian (hPm.sub hbm) hα hR hβ ha hρ
    (add_nonneg hKA hKb) hK (fun t ht => (abs_sub _ _).trans (by
      have := hNA t ht; have := hbar t ht; linarith)) h870
  rw [hG, hGb, ← integral_sub hPi hbi]
  rw [← euclideanNorm_sq_c821, four_div_mul_sq_rpow hα hR] at hbd
  refine hbd.trans (le_of_eq ?_)
  ring

/-! ## (8.74) for `d = 2`: erratum E3 -/

/-- The time profile `t^{-d/2} exp(-α|z|²/(4t))` is integrable on `(0, T]` for `z ≠ 0`. -/
theorem integrableOn_gaussianDecay_Ioc (hd : 1 ≤ d) {α T : ℝ} (hα : 0 < α) {z : Vec d}
    (hz : 0 < euclideanNorm z) :
    IntegrableOn (fun t => gaussianDecay α t z) (Ioc 0 T) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hgi, -⟩ := integral_rpow_mul_gaussianDecay (β := 1) hα hz (by linarith)
  refine Integrable.mono' ((hgi.mono_set Ioc_subset_Ioi_self).const_mul T)
    (measurable_gaussianDecay_time α z).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  have hg := gaussianDecay_nonneg (α := α) ht0 z
  rw [Real.norm_eq_abs, abs_of_nonneg hg, Real.rpow_neg_one]
  have h1 : 1 ≤ T * t⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div ht0]
    exact ht.2
  calc gaussianDecay α t z = 1 * gaussianDecay α t z := (one_mul _).symm
    _ ≤ T * t⁻¹ * gaussianDecay α t z := mul_le_mul_of_nonneg_right h1 hg
    _ = T * (t⁻¹ * gaussianDecay α t z) := by ring

/-- **The additive constant `c(y)` of (8.74) in dimension 2** (erratum E3 of Section 8.6):
`c(y) = lim_{T→∞} ∫_0^T ((P̄(t, ·) ∗ Φ(1, ·))(0) - (P(t, ·, y) ∗ Φ(1, ·))(0)) dt`, the difference of
the normalizations that (8.50) gives to `G(·, y)` and to `Ḡ`. -/
def ellipticGreenConstantTwo (P : ℝ → Vec d → Vec d → ℝ) (aBar : Mat d) (y : Vec d) : ℝ :=
  limUnder atTop (fun T : ℝ => ∫ t in (0 : ℝ)..T,
    ((∫ z, homogenizedHeatKernel aBar t z * euclideanHeatKernel 1 (0 - z)) -
      ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)))

/-- ROUTE DEVIATION (erratum E3 of Section 8.6): **(8.74) for `d = 2` by integration in time,
with (8.50)** (AKM 21434–21435). AKM 21434–21435 pass from (8.70) to (8.74) "using
formula (8.49) and, in dimension d = 2, the formula (8.50)". With (8.50) for both `G` and `Ḡ`,
`G(x, y) - Ḡ(x - y)` contains the constant `c(y)` (`ellipticGreenConstantTwo`), the difference of
the two normalizations at the origin, which does not decay in `x` (for `a = Id`, `P = P̄`, it is
`∫_0^∞ (Φ(t + 1, 0) - Φ(t + 1, y)) dt > 0` for `y ≠ 0`). Replacement (approved): (8.74) for
`G(x, y) - c(y) - Ḡ(x - y)`. By (8.50) for `G` and `Ḡ`, `G(x, y) - c(y) - Ḡ(x - y) =
∫_0^∞ (P(t, x, y) - P̄(t, x - y)) dt`, and the time integral is bounded as for `d > 2`.

For one realization, with the hypotheses of `ellipticGreen_sub_homogenizedEllipticGreen_le` and:
the heat averages `(P(t, ·, y) ∗ Φ(1, ·))(0)` exist and are integrable in `t` on `(0, T)`, `Ḡ(x - y)`
exists (`HasHomogenizedEllipticGreen`), and the limit defining `c(y)` exists. Then `G(x, y)` exists
and `|G(x, y) - c(y) - Ḡ(x - y)|` has the bound of the case `d > 2`. -/
theorem ellipticGreen_sub_const_sub_homogenizedEllipticGreen_le_two (hd : d = 2)
    {P : ℝ → Vec d → Vec d → ℝ} {aBar : Mat d} {x y : Vec d}
    (hcont : ContinuousOn (fun t => P t x y) (Ioi 0)) {α β ρ KA Kb K : ℝ} (hα : 0 < α)
    (hR : 0 < euclideanNorm (x - y)) (hβ : 0 < β) (hρ : 0 < ρ) (hKA : 0 ≤ KA) (hKb : 0 ≤ Kb)
    (hK : 0 ≤ K)
    (hNA : ∀ t : ℝ, 0 < t → |P t x y| ≤ KA * gaussianDecay α t (x - y))
    (hbar : ∀ t : ℝ, 0 < t → |homogenizedHeatKernel aBar t (x - y)| ≤
      Kb * gaussianDecay α t (x - y))
    (h870 : ∀ t : ℝ, 0 < t → ρ ≤ Real.sqrt t →
      |P t x y - homogenizedHeatKernel aBar t (x - y)| ≤
        K * t ^ (-β) * gaussianDecay α t (x - y))
    (hPc : ∀ t : ℝ, 0 < t → Integrable (fun z => P t z y * euclideanHeatKernel 1 (0 - z)))
    (hPci : ∀ T : ℝ, 0 < T → IntervalIntegrable
      (fun t => ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)) volume 0 T)
    (hGb : HasHomogenizedEllipticGreen aBar (x - y))
    (hc : ∃ L : ℝ, Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T,
      ((∫ z, homogenizedHeatKernel aBar t z * euclideanHeatKernel 1 (0 - z)) -
        ∫ z, P t z y * euclideanHeatKernel 1 (0 - z))) atTop (𝓝 L)) :
    HasEllipticGreenOf P x y ∧
      |ellipticGreenOf P x y - ellipticGreenConstantTwo P aBar y -
          homogenizedEllipticGreen aBar (x - y)| ≤
        K * (4 / α) ^ ((d : ℝ) / 2 + β - 1) * Real.Gamma ((d : ℝ) / 2 + β - 1) *
            euclideanNorm (x - y) ^ (-(2 * β)) * euclideanNorm (x - y) ^ (2 - (d : ℝ)) +
          (KA + Kb) * ∫ t in Ioc (0 : ℝ) (ρ ^ 2), gaussianDecay α t (x - y) := by
  subst hd
  have hnd : ¬ (2 < 2) := lt_irrefl 2
  have ha : 0 < ((2 : ℕ) : ℝ) / 2 + β - 1 := by push_cast; linarith
  obtain ⟨L, hL⟩ := hc
  have hPm : AEStronglyMeasurable (fun t => P t x y) (volume.restrict (Ioi 0)) :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hbm : AEStronglyMeasurable (fun t => homogenizedHeatKernel aBar t (x - y))
      (volume.restrict (Ioi 0)) :=
    (measurable_homogenizedHeatKernel_time aBar (x - y)).aestronglyMeasurable
  obtain ⟨hint, hbd⟩ := abs_setIntegral_Ioi_le_of_gaussian (hPm.sub hbm) hα hR hβ ha hρ
    (add_nonneg hKA hKb) hK (fun t ht => (abs_sub _ _).trans (by
      have := hNA t ht; have := hbar t ht; linarith)) h870
  -- `Ḡ` by (8.50)
  rw [HasHomogenizedEllipticGreen, HasEllipticGreenOf, ite_eq_right_of_eq_false _ _ (eq_false hnd)] at hGb
  simp only [sub_zero] at hGb
  obtain ⟨-, hBi, Lb, hLb⟩ := hGb
  -- `P(·, x, y)` and `P̄(·, x - y)` are integrable on `(0, T)`
  have hpi : ∀ T : ℝ, 0 < T → IntervalIntegrable (fun t => P t x y) volume 0 T := by
    intro T hT
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 ?_
    refine Integrable.mono' ((integrableOn_gaussianDecay_Ioc (T := T) (by norm_num) hα hR).const_mul KA)
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact hNA t ht.1
  have hbi : ∀ T : ℝ, 0 < T →
      IntervalIntegrable (fun t => homogenizedHeatKernel aBar t (x - y)) volume 0 T := by
    intro T hT
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 ?_
    refine Integrable.mono' ((integrableOn_gaussianDecay_Ioc (T := T) (by norm_num) hα hR).const_mul Kb)
      (measurable_homogenizedHeatKernel_time aBar (x - y)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact hbar t ht.1
  have hBci : ∀ T : ℝ, 0 < T → IntervalIntegrable
      (fun t => ∫ z, homogenizedHeatKernel aBar t z * euclideanHeatKernel 1 (0 - z)) volume 0 T := by
    intro T hT
    have h := (hbi T hT).sub (hBi T hT)
    simpa using h
  -- `P - (P ∗ Φ(1))(0) = (P - P̄) + (P̄ - (P̄ ∗ Φ(1))(0)) + ((P̄ ∗ Φ(1))(0) - (P ∗ Φ(1))(0))`
  have hsplit : ∀ T : ℝ, 0 < T →
      ((∫ t in (0 : ℝ)..T, (P t x y - homogenizedHeatKernel aBar t (x - y))) +
        (∫ t in (0 : ℝ)..T, (homogenizedHeatKernel aBar t (x - y) -
          ∫ z, homogenizedHeatKernel aBar t z * euclideanHeatKernel 1 (0 - z))) +
        ∫ t in (0 : ℝ)..T, ((∫ z, homogenizedHeatKernel aBar t z * euclideanHeatKernel 1 (0 - z)) -
          ∫ z, P t z y * euclideanHeatKernel 1 (0 - z))) =
      ∫ t in (0 : ℝ)..T, (P t x y - ∫ z, P t z y * euclideanHeatKernel 1 (0 - z)) := by
    intro T hT
    rw [← intervalIntegral.integral_add ((hpi T hT).sub (hbi T hT)) (hBi T hT),
      ← intervalIntegral.integral_add (((hpi T hT).sub (hbi T hT)).add (hBi T hT))
        ((hBci T hT).sub (hPci T hT))]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  have hT : Tendsto (fun T : ℝ =>
      ∫ t in (0 : ℝ)..T, (P t x y - ∫ z, P t z y * euclideanHeatKernel 1 (0 - z))) atTop
      (𝓝 ((∫ t in Ioi (0 : ℝ), (P t x y - homogenizedHeatKernel aBar t (x - y))) + Lb + L)) := by
    have h1 := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
    refine ((h1.add hLb).add hL).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    exact hsplit T hT
  refine ⟨?_, ?_⟩
  · rw [HasEllipticGreenOf, ite_eq_right_of_eq_false _ _ (eq_false hnd)]
    exact ⟨hPc, fun T hT => (hpi T hT).sub (hPci T hT), _, hT⟩
  have hG : ellipticGreenOf P x y =
      (∫ t in Ioi (0 : ℝ), (P t x y - homogenizedHeatKernel aBar t (x - y))) + Lb + L := by
    rw [ellipticGreenOf, ite_eq_right_of_eq_false _ _ (eq_false hnd)]
    exact hT.limUnder_eq
  have hGb : homogenizedEllipticGreen aBar (x - y) = Lb := by
    rw [homogenizedEllipticGreen, ellipticGreenOf, ite_eq_right_of_eq_false _ _ (eq_false hnd)]
    simp only [sub_zero]
    exact hLb.limUnder_eq
  have hc : ellipticGreenConstantTwo P aBar y = L := hL.limUnder_eq
  rw [hG, hGb, hc, show ∀ I : ℝ, I + Lb + L - L - Lb = I from fun I => by ring]
  rw [← euclideanNorm_sq_c821, four_div_mul_sq_rpow hα hR] at hbd
  refine hbd.trans (le_of_eq ?_)
  ring

/-! ## (8.74): the small times (erratum 8.21-small) -/

/-- ROUTE DEVIATION (erratum 8.21-small): **the small times of (8.74)**. AKM 21434–21435 integrate
(8.70) in time, but (8.70) holds only for `√t ⩾ Y_σ(y)`; for `t < Y_σ(y)²` only (8.47) is
available, and its contribution has no factor `|x - y|^{-δ'}` when `|x - y|` is close to
`Y_σ(y)`. Replacement (ruling of lc-coord, 10 Dec): the corollary's scale is `ρ^q`, with `ρ` the
scale of Theorem 8.20 at `σ' = (σ + d)/2` and `q = σ'/σ > 1`. For `R = |z| ⩾ ρ^q`, the small times
are bounded by (8.47) alone: `t^{-d/2} e^{-αR²/(4t)} ⩽ ρ² t^{-1} t^{-d/2} e^{-αR²/(4t)}` on
`(0, ρ²]`, so `∫_0^{ρ²} t^{-d/2} exp(-α R²/(4t)) dt ⩽ (4/α)^{d/2} Γ(d/2) ρ² R^{-2} R^{2-d} ⩽
(4/α)^{d/2} Γ(d/2) R^{-2(1 - 1/q)} R^{2-d}`. -/
theorem setIntegral_gaussianDecay_Ioc_le_of_rpow_le (hd : 1 ≤ d) {α ρ q : ℝ} (hα : 0 < α)
    {z : Vec d} (hz : 0 < euclideanNorm z) (hρ : 0 < ρ) (hq : 0 < q)
    (hρR : ρ ^ q ≤ euclideanNorm z) :
    ∫ t in Ioc (0 : ℝ) (ρ ^ 2), gaussianDecay α t z ≤
      (4 / α) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) *
        (euclideanNorm z ^ (-(2 * (1 - 1 / q))) * euclideanNorm z ^ (2 - (d : ℝ))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hgi, hgv⟩ := integral_rpow_mul_gaussianDecay (β := 1) hα hz (by linarith)
  have hle : ∫ t in Ioc (0 : ℝ) (ρ ^ 2), gaussianDecay α t z ≤
      ∫ t in Ioc (0 : ℝ) (ρ ^ 2), ρ ^ 2 * (t ^ (-(1 : ℝ)) * gaussianDecay α t z) := by
    refine setIntegral_mono_on (integrableOn_gaussianDecay_Ioc hd hα hz)
      ((hgi.mono_set Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := ht.1
    have hg := gaussianDecay_nonneg (α := α) ht0 z
    rw [Real.rpow_neg_one, ← mul_assoc]
    have h1 : 1 ≤ ρ ^ 2 * t⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div ht0]
      exact ht.2
    calc gaussianDecay α t z = 1 * gaussianDecay α t z := (one_mul _).symm
      _ ≤ ρ ^ 2 * t⁻¹ * gaussianDecay α t z := mul_le_mul_of_nonneg_right h1 hg
  have hle2 : ∫ t in Ioc (0 : ℝ) (ρ ^ 2), ρ ^ 2 * (t ^ (-(1 : ℝ)) * gaussianDecay α t z) ≤
      ρ ^ 2 * ∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ)) * gaussianDecay α t z := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hgi ?_
      (Eventually.of_forall Ioc_subset_Ioi_self)) (sq_nonneg ρ)
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (gaussianDecay_nonneg ht z)
  have hρ2 : ρ ^ 2 ≤ euclideanNorm z ^ (2 / q) := by
    have h1 : ρ ≤ euclideanNorm z ^ (1 / q) := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg hρ.le q) hρR (by positivity : (0 : ℝ) ≤ 1 / q)
      rwa [← Real.rpow_mul hρ.le, mul_one_div_cancel hq.ne', Real.rpow_one] at this
    calc ρ ^ 2 ≤ (euclideanNorm z ^ (1 / q)) ^ 2 := pow_le_pow_left₀ hρ.le h1 2
      _ = euclideanNorm z ^ (2 / q) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
          congr 1
          push_cast
          ring
  rw [hgv, ← euclideanNorm_sq_c821, four_div_mul_sq_rpow hα hz,
    show (d : ℝ) / 2 + 1 - 1 = (d : ℝ) / 2 by ring] at hle2
  have hΓ : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hc : 0 ≤ (4 / α) ^ ((d : ℝ) / 2) * (euclideanNorm z ^ (-(2 * (1 : ℝ))) *
      euclideanNorm z ^ (2 - (d : ℝ))) * Real.Gamma ((d : ℝ) / 2) := by positivity
  have e : euclideanNorm z ^ (2 / q) * euclideanNorm z ^ (-(2 * (1 : ℝ))) =
      euclideanNorm z ^ (-(2 * (1 - 1 / q))) := by
    rw [← Real.rpow_add hz]
    congr 1
    ring
  refine hle.trans (hle2.trans ?_)
  calc ρ ^ 2 * ((4 / α) ^ ((d : ℝ) / 2) * (euclideanNorm z ^ (-(2 * (1 : ℝ))) *
        euclideanNorm z ^ (2 - (d : ℝ))) * Real.Gamma ((d : ℝ) / 2))
      ≤ euclideanNorm z ^ (2 / q) * ((4 / α) ^ ((d : ℝ) / 2) * (euclideanNorm z ^ (-(2 * (1 : ℝ))) *
        euclideanNorm z ^ (2 - (d : ℝ))) * Real.Gamma ((d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right hρ2 hc
    _ = _ := by rw [← e]; ring

/-- Two powers `R^{-a}`, `R^{-b}` are at most `R^{-δ}` for `R ⩾ 1` and `δ ⩽ a, b`. -/
theorem add_rpow_neg_le_of_one_le {R a b δ c₁ c₂ e : ℝ} (hR : 1 ≤ R) (ha : δ ≤ a) (hb : δ ≤ b)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    c₁ * R ^ (-a) * R ^ e + c₂ * (R ^ (-b) * R ^ e) ≤ (c₁ + c₂) * R ^ (-δ) * R ^ e := by
  have h1 : R ^ (-a) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have h2 : R ^ (-b) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have he : 0 ≤ R ^ e := Real.rpow_nonneg (by linarith) _
  have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc₁) he
  have h2' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 he) hc₂
  nlinarith

/-- ROUTE DEVIATION (erratum 8.21-small): **(8.74) for `d > 2` above the scale `ρ^q`** (AKM
21434–21435 with the small times of `setIntegral_gaussianDecay_Ioc_le_of_rpow_le`). Under the
hypotheses of `ellipticGreen_sub_homogenizedEllipticGreen_le`, with `1 ⩽ ρ`, `q > 1` and
`ρ^q ⩽ R = |x - y|`: `G(x, y)` and `Ḡ(x - y)` exist and `|G(x, y) - Ḡ(x - y)| ⩽ C' R^{-δ'} R^{2-d}`,
`δ' = min(2β, 2(1 - 1/q))`, `C' = K (4/α)^a Γ(a) + (K_A + K̄)(4/α)^{d/2} Γ(d/2)`,
`a = d/2 + β - 1`. -/
theorem ellipticGreen_sub_homogenizedEllipticGreen_le_of_rpow_le (hd : 2 < d)
    {P : ℝ → Vec d → Vec d → ℝ} {aBar : Mat d} {x y : Vec d}
    (hcont : ContinuousOn (fun t => P t x y) (Ioi 0)) {α β ρ q KA Kb K : ℝ} (hα : 0 < α)
    (hR : 0 < euclideanNorm (x - y)) (hβ : 0 < β) (hρ : 1 ≤ ρ) (hq : 1 < q)
    (hρR : ρ ^ q ≤ euclideanNorm (x - y)) (hKA : 0 ≤ KA) (hKb : 0 ≤ Kb) (hK : 0 ≤ K)
    (hNA : ∀ t : ℝ, 0 < t → |P t x y| ≤ KA * gaussianDecay α t (x - y))
    (hbar : ∀ t : ℝ, 0 < t → |homogenizedHeatKernel aBar t (x - y)| ≤
      Kb * gaussianDecay α t (x - y))
    (h870 : ∀ t : ℝ, 0 < t → ρ ≤ Real.sqrt t →
      |P t x y - homogenizedHeatKernel aBar t (x - y)| ≤
        K * t ^ (-β) * gaussianDecay α t (x - y)) :
    HasEllipticGreenOf P x y ∧ HasHomogenizedEllipticGreen aBar (x - y) ∧
      |ellipticGreenOf P x y - homogenizedEllipticGreen aBar (x - y)| ≤
        (K * (4 / α) ^ ((d : ℝ) / 2 + β - 1) * Real.Gamma ((d : ℝ) / 2 + β - 1) +
            (KA + Kb) * ((4 / α) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2))) *
          euclideanNorm (x - y) ^ (-min (2 * β) (2 * (1 - 1 / q))) *
          euclideanNorm (x - y) ^ (2 - (d : ℝ)) := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨h1, h2, h3⟩ := ellipticGreen_sub_homogenizedEllipticGreen_le hd hcont hα hR hβ hρ0 hKA
    hKb hK hNA hbar h870
  refine ⟨h1, h2, ?_⟩
  have hsmall := setIntegral_gaussianDecay_Ioc_le_of_rpow_le (by omega) hα hR hρ0
    (by linarith) hρR
  have hR1 : 1 ≤ euclideanNorm (x - y) :=
    (Real.one_le_rpow hρ (by linarith)).trans hρR
  have hΓa : 0 < Real.Gamma ((d : ℝ) / 2 + β - 1) := Real.Gamma_pos_of_pos (by linarith)
  have hΓ : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  refine h3.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall (add_nonneg hKA hKb))).trans
    ?_)
  have hc := add_rpow_neg_le_of_one_le (R := euclideanNorm (x - y)) (a := 2 * β)
    (b := 2 * (1 - 1 / q)) (δ := min (2 * β) (2 * (1 - 1 / q))) (e := 2 - (d : ℝ)) hR1
    (min_le_left _ _) (min_le_right _ _)
    (by positivity : 0 ≤ K * (4 / α) ^ ((d : ℝ) / 2 + β - 1) * Real.Gamma ((d : ℝ) / 2 + β - 1))
    (by positivity : 0 ≤ (KA + Kb) * ((4 / α) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)))
  calc K * (4 / α) ^ ((d : ℝ) / 2 + β - 1) * Real.Gamma ((d : ℝ) / 2 + β - 1) *
          euclideanNorm (x - y) ^ (-(2 * β)) * euclideanNorm (x - y) ^ (2 - (d : ℝ)) +
        (KA + Kb) * ((4 / α) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2) *
          (euclideanNorm (x - y) ^ (-(2 * (1 - 1 / q))) * euclideanNorm (x - y) ^ (2 - (d : ℝ))))
      = K * (4 / α) ^ ((d : ℝ) / 2 + β - 1) * Real.Gamma ((d : ℝ) / 2 + β - 1) *
          euclideanNorm (x - y) ^ (-(2 * β)) * euclideanNorm (x - y) ^ (2 - (d : ℝ)) +
        (KA + Kb) * ((4 / α) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) *
          (euclideanNorm (x - y) ^ (-(2 * (1 - 1 / q))) *
            euclideanNorm (x - y) ^ (2 - (d : ℝ))) := by ring
    _ ≤ _ := hc

/-! ## (8.75): the additive constants -/

/-- **The difference of the additive constants of `H` and `F`** (AKM 21436–21442: "it is necessary
to control the difference between the 'additive constants' in the definitions of H and F, i.e.,
the difference between `∫_0^∞ (φ_{e_k} ∗ Φ(t, ·))(y) ∂_{x_k}P̄(t, x − y) dt` and
`(φ_{e_k} ∗ Φ(|x − y|², ·))(y) ∂_{x_k}Ḡ(x − y)`"). Filled gap (the print leaves the details to the
reader): with `h(t) = (φ_{e_k} ∗ Φ(t, ·))(y)`, `R = |z|` and `g(t)` a derivative of `P̄(t, z)` with
`|g(t)| ⩽ K₁ t^{-1} t^{-d/2} exp(-α R²/(4t))` (the bound of `∇∂_kP̄`), the difference is
`∫_0^∞ (h(t) - h(R²)) g(t) dt`. If `|h(t) - h(R²)| ⩽ K₂ max(t, R²)^{(1-θ)/2}` for `√t ⩾ ρ` (the
sublinear growth of the heat-averaged correctors above the scale) and `|h(t) - h(R²)| ⩽ K₃` for
`√t < ρ`, then `(h(t) - h(R²)) g(t)` is integrable on `(0, ∞)` and its integral is at most
`K₁ K₂ ((4/α)^{a₁} Γ(a₁) + (4/α)^{d/2} Γ(d/2)) R^{-θ} R^{1-d} + K₁ K₃ ∫_0^{ρ²} t^{-1} t^{-d/2}
exp(-α R²/(4t)) dt`, `a₁ = d/2 + (1 + θ)/2 - 1`. As in (8.74), the small-time term is written out. -/
theorem abs_setIntegral_heatAverage_sub_mul_le (hd : 1 ≤ d) {h g : ℝ → ℝ} {z : Vec d}
    (hm : AEStronglyMeasurable (fun t => (h t - h (euclideanNorm z ^ 2)) * g t)
      (volume.restrict (Ioi 0)))
    {α θ ρ K₁ K₂ K₃ : ℝ} (hα : 0 < α) (hz : 0 < euclideanNorm z) (hθ : 0 < θ)
    (hρ : 0 < ρ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃)
    (hg : ∀ t : ℝ, 0 < t → |g t| ≤ K₁ * (t ^ (-(1 : ℝ)) * gaussianDecay α t z))
    (hh : ∀ t : ℝ, 0 < t → ρ ≤ Real.sqrt t →
      |h t - h (euclideanNorm z ^ 2)| ≤ K₂ * max t (euclideanNorm z ^ 2) ^ ((1 - θ) / 2))
    (hh0 : ∀ t : ℝ, 0 < t → Real.sqrt t < ρ → |h t - h (euclideanNorm z ^ 2)| ≤ K₃) :
    IntegrableOn (fun t => (h t - h (euclideanNorm z ^ 2)) * g t) (Ioi 0) ∧
      |∫ t in Ioi (0 : ℝ), (h t - h (euclideanNorm z ^ 2)) * g t| ≤
        K₁ * K₂ * ((4 / α) ^ ((d : ℝ) / 2 + (1 + θ) / 2 - 1) *
            Real.Gamma ((d : ℝ) / 2 + (1 + θ) / 2 - 1) +
          (4 / α) ^ ((d : ℝ) / 2) * Real.Gamma ((d : ℝ) / 2)) *
          (euclideanNorm z ^ (-θ) * euclideanNorm z ^ (1 - (d : ℝ))) +
        K₁ * K₃ * ∫ t in Ioc (0 : ℝ) (ρ ^ 2), t ^ (-(1 : ℝ)) * gaussianDecay α t z := by
  set R := euclideanNorm z with hRdef
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha₁ : 0 < (d : ℝ) / 2 + (1 + θ) / 2 - 1 := by linarith
  have ha₂ : 0 < (d : ℝ) / 2 + 1 - 1 := by linarith
  obtain ⟨hi₁, hv₁⟩ := integral_rpow_mul_gaussianDecay (β := (1 + θ) / 2) hα hz ha₁
  obtain ⟨hi₂, hv₂⟩ := integral_rpow_mul_gaussianDecay (β := 1) hα hz ha₂
  set g₁ : ℝ → ℝ := fun t => t ^ (-((1 + θ) / 2)) * gaussianDecay α t z with hg₁
  set g₂ : ℝ → ℝ := fun t => t ^ (-(1 : ℝ)) * gaussianDecay α t z with hg₂
  have hg₁0 : ∀ t : ℝ, 0 < t → 0 ≤ g₁ t := fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.le _) (gaussianDecay_nonneg ht z)
  have hg₂0 : ∀ t : ℝ, 0 < t → 0 ≤ g₂ t := fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.le _) (gaussianDecay_nonneg ht z)
  have hR1 : 0 ≤ R ^ (1 - θ) := Real.rpow_nonneg hz.le _
  -- `max(t, R²)^{(1-θ)/2} t^{-1} ⩽ t^{-(1+θ)/2} + R^{1-θ} t^{-1}`
  have hmax : ∀ t : ℝ, 0 < t → max t (R ^ 2) ^ ((1 - θ) / 2) * g₂ t ≤ g₁ t + R ^ (1 - θ) * g₂ t := by
    intro t ht
    have hRθ : (R ^ 2) ^ ((1 - θ) / 2) = R ^ (1 - θ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hz.le]
      congr 1
      push_cast
      ring
    rcases le_total t (R ^ 2) with htR | htR
    · rw [max_eq_right htR, hRθ]
      linarith [hg₁0 t ht]
    · rw [max_eq_left htR]
      have he : t ^ ((1 - θ) / 2) * g₂ t = g₁ t := by
        rw [hg₁, hg₂]
        simp only
        rw [← mul_assoc, ← Real.rpow_add ht]
        congr 2
        ring
      rw [he]
      linarith [mul_nonneg hR1 (hg₂0 t ht)]
  -- the bound on `(0, ∞)`, with the small times on the indicator of `(0, ρ²]`
  have hdom : ∀ t : ℝ, 0 < t → |(h t - h (R ^ 2)) * g t| ≤
      K₁ * K₂ * (g₁ t + R ^ (1 - θ) * g₂ t) + (Ioc 0 (ρ ^ 2)).indicator (fun t => K₁ * K₃ * g₂ t) t := by
    intro t ht
    rw [abs_mul]
    have hgt := hg t ht
    have hg2 : 0 ≤ g₂ t := hg₂0 t ht
    rcases le_or_gt ρ (Real.sqrt t) with hρt | hρt
    · have h1 := hh t ht hρt
      have hind : 0 ≤ (Ioc 0 (ρ ^ 2)).indicator (fun t => K₁ * K₃ * g₂ t) t :=
        indicator_nonneg (fun s hs => mul_nonneg (mul_nonneg hK₁ hK₃) (hg₂0 s hs.1)) t
      have hmx := hmax t ht
      calc |h t - h (R ^ 2)| * |g t| ≤ (K₂ * max t (R ^ 2) ^ ((1 - θ) / 2)) * (K₁ * g₂ t) :=
            mul_le_mul h1 hgt (abs_nonneg _) (mul_nonneg hK₂ (Real.rpow_nonneg
              (le_max_of_le_left ht.le) _))
        _ = K₁ * K₂ * (max t (R ^ 2) ^ ((1 - θ) / 2) * g₂ t) := by ring
        _ ≤ K₁ * K₂ * (g₁ t + R ^ (1 - θ) * g₂ t) :=
            mul_le_mul_of_nonneg_left hmx (mul_nonneg hK₁ hK₂)
        _ ≤ _ := le_add_of_nonneg_right hind
    · have htρ : t ∈ Ioc 0 (ρ ^ 2) := by
        refine ⟨ht, ?_⟩
        have h2 := Real.sq_sqrt ht.le
        nlinarith [Real.sqrt_nonneg t]
      rw [indicator_of_mem htρ]
      have h1 := hh0 t ht hρt
      have hpos : 0 ≤ K₁ * K₂ * (g₁ t + R ^ (1 - θ) * g₂ t) :=
        mul_nonneg (mul_nonneg hK₁ hK₂) (add_nonneg (hg₁0 t ht) (mul_nonneg hR1 hg2))
      calc |h t - h (R ^ 2)| * |g t| ≤ K₃ * (K₁ * g₂ t) :=
            mul_le_mul h1 hgt (abs_nonneg _) hK₃
        _ = K₁ * K₃ * g₂ t := by ring
        _ ≤ _ := le_add_of_nonneg_left hpos
  have hbig : IntegrableOn (fun t => K₁ * K₂ * (g₁ t + R ^ (1 - θ) * g₂ t)) (Ioi 0) :=
    (hi₁.add (hi₂.const_mul (R ^ (1 - θ)))).const_mul (K₁ * K₂)
  have hind : IntegrableOn ((Ioc 0 (ρ ^ 2)).indicator (fun t => K₁ * K₃ * g₂ t)) (Ioi 0) :=
    ((hi₂.const_mul (K₁ * K₃)).indicator measurableSet_Ioc)
  have hfi : IntegrableOn (fun t => (h t - h (R ^ 2)) * g t) (Ioi 0) := by
    refine Integrable.mono' (hbig.add hind) hm ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs]
    exact hdom t ht
  refine ⟨hfi, ?_⟩
  have hI : ∫ t in Ioi (0 : ℝ), (Ioc 0 (ρ ^ 2)).indicator (fun t => K₁ * K₃ * g₂ t) t =
      K₁ * K₃ * ∫ t in Ioc (0 : ℝ) (ρ ^ 2), g₂ t := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self,
      integral_const_mul]
  have hJ : ∫ t in Ioi (0 : ℝ), K₁ * K₂ * (g₁ t + R ^ (1 - θ) * g₂ t) =
      K₁ * K₂ * ((∫ t in Ioi (0 : ℝ), g₁ t) + R ^ (1 - θ) * ∫ t in Ioi (0 : ℝ), g₂ t) := by
    rw [integral_const_mul, integral_add hi₁ (hi₂.const_mul _), integral_const_mul]
  -- the powers of `R`
  have hS : euclideanSq z = R ^ 2 := (euclideanNorm_sq_c821 z).symm
  have hP₁ : (4 / (α * euclideanSq z)) ^ ((d : ℝ) / 2 + (1 + θ) / 2 - 1) =
      (4 / α) ^ ((d : ℝ) / 2 + (1 + θ) / 2 - 1) * (R ^ (-θ) * R ^ (1 - (d : ℝ))) := by
    rw [hS, four_div_mul_sq_rpow hα hz, ← Real.rpow_add hz, ← Real.rpow_add hz]
    congr 2
    ring
  have hP₂ : R ^ (1 - θ) * (4 / (α * euclideanSq z)) ^ ((d : ℝ) / 2 + 1 - 1) =
      (4 / α) ^ ((d : ℝ) / 2) * (R ^ (-θ) * R ^ (1 - (d : ℝ))) := by
    have e : R ^ (1 - θ) * R ^ (-(2 * (1 : ℝ))) * R ^ (2 - (d : ℝ)) =
        R ^ (-θ) * R ^ (1 - (d : ℝ)) := by
      rw [← Real.rpow_add hz, ← Real.rpow_add hz, ← Real.rpow_add hz]
      congr 1
      ring
    rw [hS, four_div_mul_sq_rpow hα hz, show (d : ℝ) / 2 + 1 - 1 = (d : ℝ) / 2 by ring, ← e]
    ring
  calc |∫ t in Ioi (0 : ℝ), (h t - h (R ^ 2)) * g t|
      ≤ ∫ t in Ioi (0 : ℝ), |(h t - h (R ^ 2)) * g t| := abs_integral_le_integral_abs
    _ ≤ ∫ t in Ioi (0 : ℝ), (K₁ * K₂ * (g₁ t + R ^ (1 - θ) * g₂ t) +
          (Ioc 0 (ρ ^ 2)).indicator (fun t => K₁ * K₃ * g₂ t) t) :=
        setIntegral_mono_on hfi.abs (hbig.add hind) measurableSet_Ioi hdom
    _ = K₁ * K₂ * ((∫ t in Ioi (0 : ℝ), g₁ t) + R ^ (1 - θ) * ∫ t in Ioi (0 : ℝ), g₂ t) +
          K₁ * K₃ * ∫ t in Ioc (0 : ℝ) (ρ ^ 2), g₂ t := by
        rw [integral_add hbig hind, hJ, hI]
    _ = _ := by
        rw [hv₁, hv₂, hP₁, ← mul_assoc (R ^ (1 - θ)), hP₂,
          show (d : ℝ) / 2 + 1 - 1 = (d : ℝ) / 2 by ring]
        ring

end QSH
