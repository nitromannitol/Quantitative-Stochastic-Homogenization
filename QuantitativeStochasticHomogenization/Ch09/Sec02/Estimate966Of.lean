import QuantitativeStochasticHomogenization.Ch09.Sec02.Estimates966970Of
import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBound

/-!
# The estimate (9.66) from Lemma 9.14 (printed step proved; inputs open)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 9.2, p. 373: "Observe that the bound (9.65) implies the following estimate on
P̄ − Q: ... (9.66)".

Proved here: `estimate_9_66_of_lemma_9_14 : lemma_9_14_statement → estimate_9_66_statement`, and
`estimates_9_66_9_70_of_lemma_9_14`, both estimates from Lemma 9.14 (inputs open: Lemma 9.14).

The printed proof step by step (book step → Lean):
* `P̄ − Q = m(t, y)·∇P̄(t, x − y)` ((9.57), algebra) → `Estimate966.sub_firstMomentHeatKernel`;
  `|m·∇P̄| ≤ d|m| max_k |∂_kP̄|` → `Estimate966.abs_dot_le`.
* the Gaussian bound `|∇P̄(t, z)| ≤ Kt^{−1/2−d/2}exp(−α|z|²/(4t))`, `K = K(α, d, Λ)` (filled gap: not
  written in the book; the direct computation of `Estimates966970Of.lean`) →
  `Estimate966.abs_coordinateDerivative_le`.
* `t ≥ 1`: (9.65) `|m| ≤ O_σ(C dimLog)` times the deterministic factor (`AEOsBound.const_mul`,
  `AEOsBound.of_le_ae`) → `estimate_9_66_of_lemma_9_14`, first case.
* `0 < t < 1`: filled gap: (9.65) is for `t ≥ 1`; for `t < 1` the deterministic (9.63)
  `|m| ≤ Ct^{1/2}` is used, with `t^{1/2} ≤ 2 dimLog d (1 + t)` (for `d = 2`:
  `t ≤ 4 log(1 + t)` on `(0, 1]`, `Estimate966.sqrt_le_two_mul_dimLog`) and a deterministic bound
  is `O_σ` (`osBound_of_le_const`) → second case.
* Filled gap: the measurability in `a` of `m(t, y)` (from `IsGreenFamily.measurable_green`) →
  `Estimate966.measurable_greenFirstMoment`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Estimate966

open Estimate970

/-- `P̄(t, x − y) − Q(t, x, y) = m(t, y)·∇P̄(t, x − y)` ((9.57)). -/
theorem sub_firstMomentHeatKernel (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (t : ℝ)
    (x y : Vec d) :
    homogenizedHeatKernel A t (x - y) - firstMomentHeatKernel A G t x y =
      ∑ k, greenFirstMoment G t y k * coordinateDerivative k (homogenizedHeatKernel A t) (x - y) := by
  unfold firstMomentHeatKernel dot gradient
  ring

/-- `|∑_k m_k v_k| ≤ d |m| B` when `|v_k| ≤ B` for every `k`. -/
theorem abs_dot_le {m v : Vec d} {B : ℝ} (hv : ∀ k, |v k| ≤ B) :
    |∑ k, m k * v k| ≤ d * B * euclideanNorm m := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k, |m k * v k| ≤ ∑ _k : Fin d, euclideanNorm m * B := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (Real.abs_le_sqrt (sq_apply_le_euclideanSq_hk m k)) (hv k)
          (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = d * B * euclideanNorm m := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Filled gap (direct computation on the Gaussian, not written in the book):
`|∂_kP̄(t, z)| ≤ K t^{−1/2−d/2} exp(−α|z|²/(4t))` with `K = K(α, d, Λ)` (`gaussK`). -/
theorem abs_coordinateDerivative_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) {t : ℝ} (ht : 0 < t)
    (z : Vec d) (k : Fin d) :
    |coordinateDerivative k (homogenizedHeatKernel A t) z| ≤
      gaussK d Λ α * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        Real.exp (-α * euclideanSq z / (4 * t)) := by
  have hΛ : 0 < Λ := inv_pos.mp (hα.1.trans hα.2)
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  have h1 := pw_first hsymm hA hΛ hs z k
  have h2 := hkPoly_le hsymm hA hα ht z
  rw [weight_eq] at h2
  have hsq : (s ^ 2) ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) = (s ^ 2) ^ (-(d : ℝ) / 2) / s := by
    rw [show -(1 / 2 : ℝ) - (d : ℝ) / 2 = -(d : ℝ) / 2 + -(1 / 2 : ℝ) by ring,
      Real.rpow_add ht, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le,
      div_eq_mul_inv ((s ^ 2) ^ (-(d : ℝ) / 2)) s]
  rw [hsq]
  calc _ ≤ _ := h1
    _ ≤ gaussK d Λ α * (s ^ 2) ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq z / (4 * s ^ 2)) / s :=
        div_le_div_of_nonneg_right h2 hs.le
    _ = _ := by ring

/-- Filled gap: `a ↦ m(t, y)` is measurable, from the joint measurability of `G`
(`IsGreenFamily.measurable_green`). -/
theorem measurable_greenFirstMoment {Λ : ℝ}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    (hG : Measurable
      (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2.1 p.2.2.2))
    (t : ℝ) (y : Vec d) : Measurable (fun a => greenFirstMoment (G a) t y) := by
  have hGm : Measurable (fun p : CoefficientField d Λ × Vec d => G p.1 t p.2 y) :=
    hG.comp (measurable_fst.prodMk
      (measurable_const.prodMk (measurable_snd.prodMk measurable_const)))
  unfold greenFirstMoment
  exact ((hGm.smul (measurable_snd.sub_const y)).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable

/-- `0 ≤ dimLog d (1 + t)` for `0 ≤ t`. -/
theorem dimLog_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ dimLog d (1 + t) := by
  unfold dimLog
  split_ifs
  · exact zero_le_one
  · exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _

/-- Filled gap (small times): `t^{1/2} ≤ 2 dimLog d (1 + t)` for `0 < t ≤ 1`; for `d = 2` it is
`t ≤ 4 log(1 + t)`, from `log(1 + t) ≥ 1 − (1 + t)⁻¹ ≥ t/2`. -/
theorem sqrt_le_two_mul_dimLog {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    t ^ (1 / 2 : ℝ) ≤ 2 * dimLog d (1 + t) := by
  unfold dimLog
  split_ifs
  · linarith [Real.rpow_le_one ht.le ht1 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · have hlog := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + t)
    have hinv : (1 + t)⁻¹ ≤ 1 - t / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    have hle : t ≤ 4 * Real.log (1 + t) := by linarith
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    calc √t ≤ √(4 * Real.log (1 + t)) := Real.sqrt_le_sqrt hle
      _ = 2 * √(Real.log (1 + t)) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]

end Estimate966

open Estimate966 Estimate970

/-- **(9.66) from Lemma 9.14** (printed step proved; inputs open: Lemma 9.14),
p. 373: "Observe that the bound (9.65) implies the following estimate on P̄ − Q: for
all exponents σ ∈ (0, 2) and α ∈ (0, Λ⁻¹), there exists C(σ, α, d, Λ) < ∞ such that, for every
t > 0 and x, y ∈ Rd, |P̄(t, x − y) − Q(t, x, y)| ⩽ Oσ(Ct^{−1/2−d/2} exp(−α|x − y|²/(4t))) if
d > 2, Oσ(C log^{1/2}(1 + t)t^{−1/2−d/2} exp(−α|x − y|²/(4t))) if d = 2. (9.66)"

The printed step: `P̄ − Q = m(t, y)·∇P̄(t, x − y)` (9.57), the bound (9.65) on `|m|` and the
Gaussian bound on `∇P̄` (filled gap: direct computation, `abs_coordinateDerivative_le`). Filled gap: (9.65) is
for `t ≥ 1`; for `t < 1` the deterministic (9.63) is used (`sqrt_le_two_mul_dimLog`,
`osBound_of_le_const`). Filled gap: the measurability in `a` of `m(t, y)`. -/
theorem estimate_9_66_of_lemma_9_14 (h914 : lemma_9_14_statement) : estimate_9_66_statement := by
  intro d hd Λ hΛ σ hσ α hα
  obtain ⟨C₁, hC₁⟩ := (h914 d hd Λ hΛ).1
  obtain ⟨C₂, hC₂⟩ := (h914 d hd Λ hΛ).2 σ hσ
  obtain ⟨K, hK0, hKg⟩ : ∃ K : ℝ, 0 < K ∧ gaussK d Λ α ≤ K :=
    ⟨gaussK d Λ α + 1, by linarith [gaussK_nonneg d hα.2], by linarith⟩
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 < L ∧ L = Real.log 2 ^ σ⁻¹ :=
    ⟨_, Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _, rfl⟩
  have hd0 : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hC1 : 0 < |C₁| + 1 := by positivity
  refine ⟨d * K * (|C₂| + 2 * (|C₁| + 1) / L), ?_⟩
  intro P G DxG DyG hdata t ht x y
  have : IsProbabilityMeasure P := hdata.law.1
  obtain ⟨hsymm, hA⟩ := homogenizedMatrix_symm_bounds hdata.law hΛ
  have hD0 : 0 ≤ dimLog d (1 + t) := dimLog_nonneg ht.le
  have hw : 0 < t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  have he : 0 < Real.exp (-α * euclideanSq (x - y) / (4 * t)) := Real.exp_pos _
  -- the deterministic factor `c = d K t^{−1/2−d/2} exp(−α|x − y|²/(4t))`
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧
      c = d * K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        Real.exp (-α * euclideanSq (x - y) / (4 * t)) :=
    ⟨_, mul_pos (mul_pos (mul_pos hd0 hK0) hw) he, rfl⟩
  -- the pointwise bound `|P̄ − Q| ≤ c |m|`
  have hpt : ∀ a, |homogenizedHeatKernel (homogenizedMatrix P) t (x - y) -
      firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y| ≤
        c * euclideanNorm (greenFirstMoment (G a) t y) := by
    intro a
    rw [sub_firstMomentHeatKernel, hc]
    refine (abs_dot_le (B := K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
      Real.exp (-α * euclideanSq (x - y) / (4 * t))) fun k => (abs_coordinateDerivative_le hsymm hA hα ht (x - y) k).trans
      ?_).trans (le_of_eq (by ring))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKg hw.le) he.le
  -- measurability in `a`
  have hX : Measurable (fun a => |homogenizedHeatKernel (homogenizedMatrix P) t (x - y) -
      firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y|) := by
    have hm := measurable_greenFirstMoment hdata.family.measurable_green t y
    simp_rw [sub_firstMomentHeatKernel]
    exact continuous_abs.measurable.comp
      (Finset.measurable_sum _ fun k _ => ((measurable_pi_apply k).comp hm).mul_const _)
  have hrest : 0 ≤ d * K * (2 * (|C₁| + 1) / L) * dimLog d (1 + t) *
      t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hd0.le hK0.le)
      (div_nonneg (by positivity) hL0.le)) hD0) hw.le) he.le
  have hsplit : d * K * (|C₂| + 2 * (|C₁| + 1) / L) * dimLog d (1 + t) *
      t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) =
        c * (|C₂| * dimLog d (1 + t)) + d * K * (2 * (|C₁| + 1) / L) * dimLog d (1 + t) *
          t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by
    rw [hc]
    ring
  rcases le_or_gt 1 t with h1 | h1
  · -- `t ≥ 1`: (9.65)
    have h65 := ((hC₂ P G DxG DyG hdata t h1 y).2.mono_scale
      (mul_le_mul_of_nonneg_right (le_abs_self C₂) hD0)).const_mul hc0
    refine (h65.of_le_ae hX.aemeasurable (Eventually.of_forall hpt)).mono_scale ?_
    rw [hsplit]
    linarith
  · -- `t < 1`: the deterministic (9.63)
    have hs0 : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
    have hb : ∀ a, |homogenizedHeatKernel (homogenizedMatrix P) t (x - y) -
        firstMomentHeatKernel (homogenizedMatrix P) (G a) t x y| ≤
          c * ((|C₁| + 1) * t ^ (1 / 2 : ℝ)) := by
      intro a
      obtain ⟨-, hmb⟩ := hC₁ G DxG DyG hdata.family a t ht y
      have hn1 : 0 ≤ t * euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t) :=
        mul_nonneg ht.le (Real.sqrt_nonneg _)
      have hmn : euclideanNorm (greenFirstMoment (G a) t y) ≤ (|C₁| + 1) * t ^ (1 / 2 : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right
          (show C₁ ≤ |C₁| + 1 by linarith [le_abs_self C₁]) hs0.le]
      exact (hpt a).trans (mul_le_mul_of_nonneg_left hmn hc0.le)
    have hO := (osBound_of_le_const (P := P) hX hσ.1 (mul_pos hc0 (mul_pos hC1 hs0))
      (Eventually.of_forall hb)).aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)
    refine hO.mono_scale ?_
    rw [← hL, hsplit]
    have h12 := sqrt_le_two_mul_dimLog (d := d) ht h1.le
    have hcD : 0 ≤ c * |C₂| * dimLog d (1 + t) := mul_nonneg (mul_nonneg hc0.le (abs_nonneg _)) hD0
    calc c * ((|C₁| + 1) * t ^ (1 / 2 : ℝ)) / L
        ≤ c * ((|C₁| + 1) * (2 * dimLog d (1 + t))) / L :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 hC1.le) hc0.le) hL0.le
      _ = d * K * (2 * (|C₁| + 1) / L) * dimLog d (1 + t) *
            t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) := by
          rw [hc]
          ring
      _ ≤ _ := by linarith

/-- **(9.66) and (9.70) from Lemma 9.14** (printed step proved; inputs open: Lemma 9.14). -/
theorem estimates_9_66_9_70_of_lemma_9_14 (h914 : lemma_9_14_statement) :
    estimate_9_66_statement ∧ estimate_9_70_statement :=
  ⟨estimate_9_66_of_lemma_9_14 h914, estimate_9_70_of_lemma_9_14 h914⟩

end QSH
