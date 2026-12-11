import QuantitativeStochasticHomogenization.Ch05.Sec02.SobolevMajorant
import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarTimeIntegral
import QuantitativeStochasticHomogenization.AppD.PropositionD1Fractional
import QuantitativeStochasticHomogenization.AppD.HeatTaylorPairing
import QuantitativeStochasticHomogenization.AppD.DerivativeCommutation

/-!
# The endpoint duality bound for Proposition 5.14

Proposition 5.14 reduces (5.20) to (5.34) "by Propositions B.13 and D.1". Proposition D.1 is
stated for `p ∈ (1, ∞)`, while the step needs the endpoint `p = ∞`: the test side is in `W^{α,1}`
and the field side is measured by `∫_0^1 t^{α/2-1} ‖Φ(t) ∗ u‖_∞ dt`. This file proves that
endpoint bound directly, as a fill of the step.

For `α > 0`, `N = ⌊α⌋`, `β = α - N` and `K = ⌊N/2⌋`, the Taylor formula of the heat semigroup
(`integral_mul_heatTaylor`) writes `∫ u f` as the terms `∫ (Φ(1) ∗ u) Δ^k f`, `k ≤ K`, and the
remainder `∫_0^1 (-s)^K/K! ∫ (Φ(s/2) ∗ u) (Φ(s/2) ∗ Δ^{K+1} f) ds`. The terms are bounded by
`‖Φ(1) ∗ u‖_∞ ‖Δ^k f‖_{L¹}`. In the remainder, `2K + 2 - N ∈ {1, 2}` derivatives fall on the heat
kernel and `N` on `f`. Since a derivative of positive order of the heat kernel has integral zero,
`‖∇^j Φ(t) ∗ v‖_{L¹} ≤ C t^{-j/2} ∫∫ Φ(2t, x - y) |v y - v x|`, which is at most
`C t^{(β-j)/2} [v]_{W^{β,1}}` for `β > 0` and `2 C t^{-j/2} ‖v‖_{L¹}` for `β = 0`. The time weight
is then `s^{α/2-1}`, which gives the left side of (5.34).

The corollary bounds the pairing of the level-`n` Haar field with a test in the unit ball by
`C(d, α)` times `unitCubeHeatHaarTimeIntegral`, the left side of (5.34), and the norm of the test
used in (5.20).
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal ContDiff Nat

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## The heat kernel against the fractional kernel -/

/-- `r^c ≤ (c + 1)^c e^r` for `r, c ≥ 0`. -/
theorem rpow_le_mul_exp {c r : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) :
    r ^ c ≤ (c + 1) ^ c * Real.exp r := by
  have hc1 : 0 < c + 1 := by linarith
  have hy : 0 ≤ r / (c + 1) := div_nonneg hr hc1.le
  have h1 : r / (c + 1) ≤ Real.exp (r / (c + 1) - 1) := by
    have := Real.add_one_le_exp (r / (c + 1) - 1)
    linarith
  have h2 : (r / (c + 1)) ^ c ≤ Real.exp (c * (r / (c + 1) - 1)) := by
    calc (r / (c + 1)) ^ c ≤ (Real.exp (r / (c + 1) - 1)) ^ c := Real.rpow_le_rpow hy h1 hc
      _ = _ := by rw [← Real.exp_mul, mul_comm]
  have h3 : c * (r / (c + 1) - 1) ≤ r := by
    have h4 : c * (r / (c + 1)) ≤ r := by
      rw [← mul_div_assoc, div_le_iff₀ hc1]
      nlinarith
    nlinarith
  rw [Real.div_rpow hr hc1.le, div_le_iff₀ (Real.rpow_pos_of_pos hc1 c)] at h2
  calc r ^ c ≤ Real.exp (c * (r / (c + 1) - 1)) * (c + 1) ^ c := h2
    _ ≤ Real.exp r * (c + 1) ^ c := by gcongr
    _ = _ := mul_comm _ _

/-- The constant `(8π)^{-d/2} 8^c (c + 1)^c`, `c = (d + β)/2`, of
`euclideanNorm_rpow_mul_euclideanHeatKernel_le`. -/
def heatFractionalConstant (d : ℕ) (β : ℝ) : ℝ :=
  (8 * Real.pi) ^ (-(d : ℝ) / 2) * 8 ^ (((d : ℝ) + β) / 2) * (((d : ℝ) + β) / 2 + 1) ^
    (((d : ℝ) + β) / 2)

theorem heatFractionalConstant_nonneg (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ heatFractionalConstant d β := by
  unfold heatFractionalConstant
  positivity

/-- `|z|^{d+β} Φ(2t, z) ≤ C t^{β/2}` with `C = heatFractionalConstant d β`. -/
theorem euclideanNorm_rpow_mul_euclideanHeatKernel_le {t : ℝ} (ht : 0 < t) {β : ℝ}
    (hβ : 0 ≤ β) (z : Vec d) :
    euclideanNorm z ^ ((d : ℝ) + β) * euclideanHeatKernel (2 * t) z ≤
      heatFractionalConstant d β * t ^ (β / 2) := by
  set c : ℝ := ((d : ℝ) + β) / 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hS : 0 ≤ euclideanSq z := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  set r : ℝ := euclideanSq z / (8 * t) with hr
  have hr0 : 0 ≤ r := by positivity
  have hnorm : euclideanNorm z ^ ((d : ℝ) + β) = 8 ^ c * t ^ c * r ^ c := by
    rw [euclideanNorm, Real.sqrt_eq_rpow, ← Real.rpow_mul hS, ← Real.mul_rpow (by norm_num) ht.le,
      ← Real.mul_rpow (by positivity) hr0, hr, show 1 / 2 * ((d : ℝ) + β) = c by rw [hc]; ring]
    congr 1
    field_simp
  have hker : euclideanHeatKernel (2 * t) z =
      (8 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * Real.exp (-r) := by
    rw [euclideanHeatKernel, show 4 * Real.pi * (2 * t) = (8 * Real.pi) * t by ring,
      Real.mul_rpow (by positivity) ht.le, hr]
    congr 2
    field_simp
    ring
  have ht' : t ^ c * t ^ (-(d : ℝ) / 2) = t ^ (β / 2) := by
    rw [← Real.rpow_add ht, hc]
    congr 1
    ring
  have hrc : r ^ c * Real.exp (-r) ≤ (c + 1) ^ c := by
    have h := rpow_le_mul_exp hc0 hr0
    calc r ^ c * Real.exp (-r) ≤ (c + 1) ^ c * Real.exp r * Real.exp (-r) := by gcongr
      _ = (c + 1) ^ c := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  rw [hnorm, hker]
  have hA : 0 ≤ (8 * Real.pi) ^ (-(d : ℝ) / 2) * 8 ^ c * t ^ (β / 2) := by positivity
  calc 8 ^ c * t ^ c * r ^ c * ((8 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * Real.exp (-r))
      = (8 * Real.pi) ^ (-(d : ℝ) / 2) * 8 ^ c * (t ^ c * t ^ (-(d : ℝ) / 2)) *
          (r ^ c * Real.exp (-r)) := by ring
    _ ≤ (8 * Real.pi) ^ (-(d : ℝ) / 2) * 8 ^ c * t ^ (β / 2) * (c + 1) ^ c := by
        rw [ht']
        exact mul_le_mul_of_nonneg_left hrc hA
    _ = _ := by rw [heatFractionalConstant, ← hc]; ring

/-- `Φ(2t, x - y) |v y - v x| ≤ C t^{β/2} |v x - v y| / |x - y|^{d+β}`, also on the diagonal. -/
theorem euclideanHeatKernel_mul_abs_sub_le {t : ℝ} (ht : 0 < t) {β : ℝ} (hβ : 0 ≤ β)
    (v : Vec d → ℝ) (x y : Vec d) :
    euclideanHeatKernel (2 * t) (x - y) * |v y - v x| ≤
      heatFractionalConstant d β * t ^ (β / 2) *
        (|v x - v y| / euclideanNorm (x - y) ^ ((d : ℝ) + β)) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hpos : 0 < euclideanNorm (x - y) ^ ((d : ℝ) + β) :=
    Real.rpow_pos_of_pos (euclideanNorm_pos_of_ne_zero (sub_ne_zero.mpr hxy)) _
  have h := euclideanNorm_rpow_mul_euclideanHeatKernel_le ht hβ (x - y)
  rw [abs_sub_comm, mul_div_assoc', le_div_iff₀ hpos]
  calc euclideanHeatKernel (2 * t) (x - y) * |v x - v y| * euclideanNorm (x - y) ^ ((d : ℝ) + β)
      = euclideanNorm (x - y) ^ ((d : ℝ) + β) * euclideanHeatKernel (2 * t) (x - y) *
          |v x - v y| := by ring
    _ ≤ heatFractionalConstant d β * t ^ (β / 2) * |v x - v y| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)


/-! ## `L¹` bounds of heat kernel derivatives convolved with a test -/

/-- For `j ≥ 1` and a list `l` of length `j`,
`∫ |∂_l Φ(t) ∗ v| ≤ C (2t)^{-j/2} ∫∫ Φ(2t, x - y) |v y - v x|`. -/
theorem lintegral_enorm_kconv_heatKernelDeriv_le {j : ℕ} (hj : 0 < j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ v : Vec d → ℝ, Continuous v → HasCompactSupport v →
      ∀ l : List (Fin d), l.length = j →
        ∫⁻ x, ‖kconv (heatKernelDeriv t l) v x‖ₑ ≤
          ENNReal.ofReal (C * (Real.sqrt (2 * t))⁻¹ ^ j) *
            ∫⁻ x, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
              ENNReal.ofReal |v y - v x| := by
  obtain ⟨C, hC, h⟩ := ofReal_sqrt_heatGradSq_le (d := d) hj
  refine ⟨C, hC, fun t ht v hv hcv l hl => ?_⟩
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  have hint : ∀ w : Fin j → Fin d,
      Integrable (fun y => heatKernelDeriv t (List.ofFn w) (x - y) * v y) := by
    intro w
    obtain ⟨CK, -, hCK⟩ := abs_foldr_euclideanHeatKernel_le (d := d) ht (List.ofFn w)
    exact (hv.integrable_of_hasCompactSupport hcv).bdd_mul
      ((continuous_heatKernelDeriv t _).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        exact hCK (x - y))
  calc ‖kconv (heatKernelDeriv t l) v x‖ₑ
      ≤ ENNReal.ofReal (Real.sqrt (heatGradSq j t v x)) := by
        rw [Real.enorm_eq_ofReal_abs, ← Real.sqrt_sq_eq_abs]
        refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
        have := sq_kconv_heatKernelDeriv_le_heatGradSq t v l x
        rwa [hl] at this
    _ ≤ _ := h t ht v x hint

/-- `∫∫ Φ(2t, x - y) |v y - v x| ≤ 2 ∫ |v|`. -/
theorem lintegral_heatKernel_abs_sub_le_two {t : ℝ} (ht : 0 < t) {v : Vec d → ℝ}
    (hv : Continuous v) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
        ENNReal.ofReal |v y - v x| ≤ 2 * ∫⁻ x, ‖v x‖ₑ := by
  have ht2 : 0 < 2 * t := by linarith
  have hKx : ∀ x : Vec d,
      Measurable fun y => ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) :=
    fun x => ENNReal.measurable_ofReal.comp
      ((continuous_euclideanHeatKernel _).comp (continuous_const.sub continuous_id)).measurable
  have hone : ∀ x : Vec d, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) = 1 :=
    fun x => lintegral_euclideanHeatKernel_sub_left ht2 x
  have hone' : ∀ y : Vec d, ∫⁻ x, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) = 1 := by
    intro y
    rw [← hone y]
    refine lintegral_congr fun x => ?_
    rw [← neg_sub y x, euclideanHeatKernel_neg]
  have hpt : ∀ x y,
      ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) * ENNReal.ofReal |v y - v x| ≤
      ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) * ‖v y‖ₑ +
        ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) * ‖v x‖ₑ := by
    intro x y
    rw [← mul_add]
    refine mul_le_mul' le_rfl ?_
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_sub _ _)
  have hswap : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) * ‖v y‖ₑ =
      ∫⁻ y, ‖v y‖ₑ := by
    have hm : Measurable fun p : Vec d × Vec d =>
        ENNReal.ofReal (euclideanHeatKernel (2 * t) (p.1 - p.2)) * ‖v p.2‖ₑ :=
      (ENNReal.measurable_ofReal.comp ((continuous_euclideanHeatKernel _).comp
        (continuous_fst.sub continuous_snd)).measurable).mul
        (hv.measurable.comp measurable_snd).enorm
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [lintegral_mul_const' _ _ enorm_ne_top, hone' y, one_mul]
  calc _ ≤ ∫⁻ x, ((∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) * ‖v y‖ₑ) +
          ‖v x‖ₑ) := by
        refine lintegral_mono fun x => (lintegral_mono fun y => hpt x y).trans_eq ?_
        have hm : Measurable fun y => ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
            ‖v y‖ₑ := (hKx x).mul hv.measurable.enorm
        rw [lintegral_add_left hm, lintegral_mul_const' _ _ enorm_ne_top, hone x, one_mul]
    _ = (∫⁻ y, ‖v y‖ₑ) + ∫⁻ x, ‖v x‖ₑ := by
        rw [lintegral_add_right _ hv.measurable.enorm, hswap]
    _ = 2 * ∫⁻ x, ‖v x‖ₑ := by rw [two_mul]

/-- `∫∫ Φ(2t, x - y) |v y - v x| ≤ C t^{β/2} ∫∫ |v x - v y| / |x - y|^{d+β}`. -/
theorem lintegral_heatKernel_abs_sub_le_fractional {t : ℝ} (ht : 0 < t) {β : ℝ} (hβ : 0 ≤ β)
    (v : Vec d → ℝ) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
        ENNReal.ofReal |v y - v x| ≤
      ENNReal.ofReal (heatFractionalConstant d β * t ^ (β / 2)) * ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal (|v x - v y| / euclideanNorm (x - y) ^ ((d : ℝ) + β)) := by
  have hA := heatFractionalConstant_nonneg d hβ
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul (euclideanHeatKernel_nonneg (by linarith) _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (euclideanHeatKernel_mul_abs_sub_le ht hβ v x y)

/-- At `q = 1`, the double integral of (B.2) is `(1 - β)^{-1} [v]_{W^{β,1}}`. -/
theorem lintegral_eq_fractionalSeminorm_one {β : ℝ} (hβ1 : β < 1) (v : Vec d → ℝ) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|v x - v y| / euclideanNorm (x - y) ^ ((d : ℝ) + β)) =
      ENNReal.ofReal (1 / (1 - β)) * fractionalSeminorm β 1 v := by
  have h1 : (0 : ℝ) < 1 - β := by linarith
  rw [fractionalSeminorm]
  simp only [Real.rpow_one, mul_one, div_one, ENNReal.rpow_one]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel h1.ne',
    ENNReal.ofReal_one, one_mul]

/-! ## The test norm of (5.20) -/

/-- A derivative of order at most `⌊α⌋` is bounded in `L¹` by the test norm of (5.20). -/
theorem eLpNorm_foldr_le_smoothSobolevOneNorm (α : ℝ≥0) (f : NoiseTest d) (l : List (Fin d))
    (hl : l.length ≤ ⌊(α : ℝ)⌋₊) :
    eLpNorm (l.foldr coordinateDerivative (f : Vec d → ℝ)) 1 volume ≤
      smoothSobolevOneNorm α f := by
  let w : Fin d → Fin (⌊(α : ℝ)⌋₊ + 1) := fun i =>
    ⟨l.count i, Nat.lt_succ_of_le (List.count_le_length.trans hl)⟩
  have hw : l.foldr coordinateDerivative (f : Vec d → ℝ) = multiIndexDerivative w f :=
    foldr_coordinateDerivative_eq_multiIndexDerivative f.contDiff w fun i => rfl
  have hsum : (∑ j, (w j).val) ≤ ⌊(α : ℝ)⌋₊ := by
    simp only [w]
    rw [sum_count_eq_length]
    exact hl
  rw [hw]
  simp only [smoothSobolevOneNorm]
  refine le_add_right ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun w : Fin d → Fin (⌊(α : ℝ)⌋₊ + 1) =>
    if (∑ j, (w j).val) ≤ ⌊(α : ℝ)⌋₊ then
      eLpNorm (multiIndexDerivative w (f : Vec d → ℝ)) 1 volume else 0)
    (fun _ _ => zero_le) (Finset.mem_univ w))
  simp only [hsum, ↓reduceIte, le_refl]

/-- For non-integer `α`, the seminorm of order `α - ⌊α⌋` of a derivative of order `⌊α⌋` is
bounded by the test norm of (5.20). -/
theorem fractionalSeminorm_foldr_le_smoothSobolevOneNorm (α : ℝ≥0) (f : NoiseTest d)
    (l : List (Fin d)) (hl : l.length = ⌊(α : ℝ)⌋₊) (hβ : (α : ℝ) - ⌊(α : ℝ)⌋₊ ≠ 0) :
    fractionalSeminorm ((α : ℝ) - ⌊(α : ℝ)⌋₊) 1 (l.foldr coordinateDerivative (f : Vec d → ℝ)) ≤
      smoothSobolevOneNorm α f := by
  let w : Fin d → Fin (⌊(α : ℝ)⌋₊ + 1) := fun i =>
    ⟨l.count i, Nat.lt_succ_of_le (List.count_le_length.trans hl.le)⟩
  have hw : l.foldr coordinateDerivative (f : Vec d → ℝ) = multiIndexDerivative w f :=
    foldr_coordinateDerivative_eq_multiIndexDerivative f.contDiff w fun i => rfl
  have hsum : (∑ j, (w j).val) = ⌊(α : ℝ)⌋₊ := by
    simp only [w]
    rw [sum_count_eq_length, hl]
  rw [hw]
  simp only [smoothSobolevOneNorm]
  refine le_add_left ?_
  simp only [hβ, ↓reduceIte]
  refine le_trans ?_ (Finset.single_le_sum (f := fun w : Fin d → Fin (⌊(α : ℝ)⌋₊ + 1) =>
    if (∑ j, (w j).val) = ⌊(α : ℝ)⌋₊ then
      fractionalSeminorm ((α : ℝ) - ⌊(α : ℝ)⌋₊) 1 (multiIndexDerivative w (f : Vec d → ℝ))
    else 0) (fun _ _ => zero_le) (Finset.mem_univ w))
  simp only [hsum, ↓reduceIte, le_refl]

/-- `‖Δ^k f‖_{L¹} ≤ d^k ‖f‖` for `2k ≤ ⌊α⌋`, with the test norm of (5.20). -/
theorem eLpNorm_iterLaplacian_le_smoothSobolevOneNorm (α : ℝ≥0) (f : NoiseTest d) {k : ℕ}
    (hk : 2 * k ≤ ⌊(α : ℝ)⌋₊) :
    eLpNorm (iterLaplacian k (f : Vec d → ℝ)) 1 volume ≤
      (d : ℝ≥0∞) ^ k * smoothSobolevOneNorm α f := by
  have hsum : iterLaplacian k (f : Vec d → ℝ) =
      ∑ w : Fin k → Fin d, (doubledList w).foldr coordinateDerivative (f : Vec d → ℝ) := by
    rw [iterLaplacian_eq_sum f.contDiff k]
    funext x
    rw [Finset.sum_apply]
  rw [hsum]
  calc _ ≤ ∑ w : Fin k → Fin d,
        eLpNorm ((doubledList w).foldr coordinateDerivative (f : Vec d → ℝ)) 1 volume :=
        eLpNorm_sum_le le_rfl
    _ ≤ ∑ _w : Fin k → Fin d, smoothSobolevOneNorm α f := Finset.sum_le_sum fun w _ =>
        eLpNorm_foldr_le_smoothSobolevOneNorm α f _ (by rw [length_doubledList]; exact hk)
    _ = _ := by simp [Finset.card_univ]

/-! ## The remainder of the heat Taylor formula in `L¹` -/

/-- `(2t)^{-j/2} t^b = 2^{-j/2} t^{b - j/2}`. -/
theorem sqrt_two_mul_inv_pow_mul_rpow {t : ℝ} (ht : 0 < t) (j : ℕ) (b : ℝ) :
    (Real.sqrt (2 * t))⁻¹ ^ j * t ^ b = (2 : ℝ) ^ (-(j : ℝ) / 2) * t ^ (b - j / 2) := by
  have h1 : (Real.sqrt (2 * t))⁻¹ ^ j = (2 * t) ^ (-(j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [h1, Real.mul_rpow (by norm_num) ht.le, mul_assoc, ← Real.rpow_add ht]
  congr 2
  ring

/-- **The remainder in `L¹`**: with `N = ⌊α⌋` and `K = ⌊N/2⌋`,
`‖Φ(t) ∗ Δ^{K+1} f‖_{L¹} ≤ C t^{(α - 2(K+1))/2} ‖f‖`, with the test norm of (5.20). Here
`2K + 2 - N ≥ 1` derivatives fall on the heat kernel and `N` on `f`. -/
theorem lintegral_enorm_heatSmooth_iterLaplacian_le (α : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ f : NoiseTest d,
      ∫⁻ x, ‖heatSmooth t (iterLaplacian (⌊(α : ℝ)⌋₊ / 2 + 1) (f : Vec d → ℝ)) x‖ₑ ≤
        ENNReal.ofReal (C * t ^ (((α : ℝ) - 2 * (((⌊(α : ℝ)⌋₊ / 2 : ℕ) : ℝ) + 1)) / 2)) *
          smoothSobolevOneNorm α f := by
  set N := ⌊(α : ℝ)⌋₊ with hN
  set K := N / 2 with hK
  set j := 2 * (K + 1) - N with hjdef
  have hj : 0 < j := by omega
  have hjN : j + N = 2 * (K + 1) := by omega
  set β : ℝ := (α : ℝ) - N with hβdef
  have hβ0 : 0 ≤ β := sub_nonneg.mpr (Nat.floor_le α.2)
  have hβ1 : β < 1 := by
    have := Nat.lt_floor_add_one (α : ℝ)
    rw [hβdef]
    linarith
  have hjr : (j : ℝ) = 2 * ((K : ℝ) + 1) - N := by
    rw [hjdef, Nat.cast_sub (by omega)]
    push_cast
    ring
  obtain ⟨Cj, hCj, hL⟩ := lintegral_enorm_kconv_heatKernelDeriv_le (d := d) hj
  set A := heatFractionalConstant d β with hAdef
  have hA : 0 ≤ A := heatFractionalConstant_nonneg d hβ0
  set B : ℝ := 2 + A * (1 / (1 - β)) with hBdef
  have hB : 2 ≤ B := by
    have : 0 ≤ A * (1 / (1 - β)) := mul_nonneg hA (by rw [one_div_nonneg]; linarith)
    linarith
  set c₀ : ℝ := Cj * (2 : ℝ) ^ (-(j : ℝ) / 2) * B with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨(d : ℝ) ^ (K + 1) * c₀, by positivity, fun t ht f => ?_⟩
  set g : Vec d → ℝ := ⇑f with hgdef
  have hg : ContDiff ℝ ∞ g := f.contDiff
  have hcg : HasCompactSupport g := f.hasCompactSupport
  set F := smoothSobolevOneNorm α f with hF
  set e : ℝ := ((α : ℝ) - 2 * ((K : ℝ) + 1)) / 2 with he
  have hsm : ∀ L : List (Fin d), ContDiff ℝ ∞ (L.foldr coordinateDerivative g) ∧
      HasCompactSupport (L.foldr coordinateDerivative g) := fun L =>
    foldr_coordinateDerivative_smooth hg hcg L
  -- the bound on the double integral of a derivative of order `N`
  have hI : ∀ L₂ : List (Fin d), L₂.length = N →
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
          ENNReal.ofReal |L₂.foldr coordinateDerivative g y - L₂.foldr coordinateDerivative g x| ≤
        ENNReal.ofReal (B * t ^ (β / 2)) * F := by
    intro L₂ hL₂
    set v := L₂.foldr coordinateDerivative g with hv
    by_cases hβz : β = 0
    · have h1 : t ^ (β / 2) = 1 := by rw [hβz, zero_div, Real.rpow_zero]
      have hvn : ∫⁻ x, ‖v x‖ₑ ≤ F := by
        rw [← eLpNorm_one_eq_lintegral_enorm (hsm L₂).1.continuous.aestronglyMeasurable]
        exact eLpNorm_foldr_le_smoothSobolevOneNorm α f L₂ hL₂.le
      calc _ ≤ 2 * ∫⁻ x, ‖v x‖ₑ := lintegral_heatKernel_abs_sub_le_two ht (hsm L₂).1.continuous
        _ ≤ ENNReal.ofReal 2 * F := by
            rw [ENNReal.ofReal_ofNat]
            exact mul_le_mul' le_rfl hvn
        _ ≤ _ := by
            rw [h1, mul_one]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal hB) le_rfl
    · have hvn : fractionalSeminorm β 1 v ≤ F :=
        fractionalSeminorm_foldr_le_smoothSobolevOneNorm α f L₂ hL₂ hβz
      calc _ ≤ ENNReal.ofReal (A * t ^ (β / 2)) * ∫⁻ x, ∫⁻ y,
            ENNReal.ofReal (|v x - v y| / euclideanNorm (x - y) ^ ((d : ℝ) + β)) :=
            lintegral_heatKernel_abs_sub_le_fractional ht hβ0 v
        _ = ENNReal.ofReal (A * t ^ (β / 2)) * (ENNReal.ofReal (1 / (1 - β)) *
            fractionalSeminorm β 1 v) := by rw [lintegral_eq_fractionalSeminorm_one hβ1 v]
        _ ≤ ENNReal.ofReal (A * t ^ (β / 2)) * (ENNReal.ofReal (1 / (1 - β)) * F) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl hvn)
        _ = ENNReal.ofReal (A * (1 / (1 - β)) * t ^ (β / 2)) * F := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            ring
        _ ≤ _ := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have : 0 ≤ t ^ (β / 2) := by positivity
            nlinarith
  -- the bound on each term of the Laplacian expansion
  have hterm : ∀ w : Fin (K + 1) → Fin d,
      ∫⁻ x, ‖heatSmooth t ((doubledList w).foldr coordinateDerivative g) x‖ₑ ≤
        ENNReal.ofReal (c₀ * t ^ e) * F := by
    intro w
    set L := doubledList w with hLdef
    have hLlen : L.length = 2 * (K + 1) := length_doubledList w
    have hL₁ : (L.take j).reverse.length = j := by
      simp only [List.length_reverse, List.length_take, hLlen]
      omega
    have hL₂ : (L.drop j).length = N := by
      simp only [List.length_drop, hLlen]
      omega
    have hsplit : heatSmooth t (L.foldr coordinateDerivative g) =
        kconv (heatKernelDeriv t (L.take j).reverse) ((L.drop j).foldr coordinateDerivative g) := by
      rw [kconv_heatKernelDeriv_eq_heatSmooth (hsm _).1 (hsm _).2, List.reverse_reverse,
        ← List.foldr_append, List.take_append_drop]
    rw [hsplit]
    have hexpo : β / 2 - (j : ℝ) / 2 = e := by
      rw [he, hjr, hβdef]
      ring
    have hexp : Cj * (Real.sqrt (2 * t))⁻¹ ^ j * (B * t ^ (β / 2)) = c₀ * t ^ e := by
      calc Cj * (Real.sqrt (2 * t))⁻¹ ^ j * (B * t ^ (β / 2))
          = Cj * B * ((Real.sqrt (2 * t))⁻¹ ^ j * t ^ (β / 2)) := by ring
        _ = c₀ * t ^ e := by
            rw [sqrt_two_mul_inv_pow_mul_rpow ht j, hexpo, hc₀]
            ring
    calc _ ≤ ENNReal.ofReal (Cj * (Real.sqrt (2 * t))⁻¹ ^ j) * ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
            ENNReal.ofReal |(L.drop j).foldr coordinateDerivative g y -
              (L.drop j).foldr coordinateDerivative g x| :=
          hL t ht _ (hsm _).1.continuous (hsm _).2 _ hL₁
      _ ≤ ENNReal.ofReal (Cj * (Real.sqrt (2 * t))⁻¹ ^ j) *
            (ENNReal.ofReal (B * t ^ (β / 2)) * F) :=
          mul_le_mul' le_rfl (hI _ hL₂)
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hexp]
  have hcont : ∀ w : Fin (K + 1) → Fin d,
      Continuous (heatSmooth t ((doubledList w).foldr coordinateDerivative g)) := fun w =>
    (hsm _).2.continuous_convolution_right _
      (continuous_euclideanHeatKernel t).locallyIntegrable (hsm _).1.continuous
  have hexpand : heatSmooth t (iterLaplacian (K + 1) g) = fun x =>
      ∑ w : Fin (K + 1) → Fin d, heatSmooth t ((doubledList w).foldr coordinateDerivative g) x := by
    funext x
    rw [iterLaplacian_eq_sum hg (K + 1), heatSmooth_finsetSum
      (f := fun w : Fin (K + 1) → Fin d => (doubledList w).foldr coordinateDerivative g)
      Finset.univ (fun w _ => ⟨(hsm _).1.continuous, (hsm _).2⟩) x]
  rw [hexpand]
  calc _ ≤ ∫⁻ x, ∑ w : Fin (K + 1) → Fin d,
        ‖heatSmooth t ((doubledList w).foldr coordinateDerivative g) x‖ₑ :=
        lintegral_mono fun x => enorm_sum_le _ _
    _ = ∑ w : Fin (K + 1) → Fin d,
        ∫⁻ x, ‖heatSmooth t ((doubledList w).foldr coordinateDerivative g) x‖ₑ :=
        lintegral_finsetSum' _ fun w _ => (hcont w).measurable.enorm.aemeasurable
    _ ≤ ∑ _w : Fin (K + 1) → Fin d, ENNReal.ofReal (c₀ * t ^ e) * F :=
        Finset.sum_le_sum fun w _ => hterm w
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [show ((d ^ (K + 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((d : ℝ) ^ (K + 1)) by
          push_cast
          rw [ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast],
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring


/-! ## The endpoint duality bound -/

/-- `|∫ a b| ≤ ‖a‖_∞ ‖b‖_{L¹}`. -/
theorem enorm_integral_mul_le_eLpNormEssSup_mul {a b : Vec d → ℝ}
    (hb : AEStronglyMeasurable b volume) :
    ‖∫ x, a x * b x‖ₑ ≤ eLpNormEssSup a volume * ∫⁻ x, ‖b x‖ₑ := by
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul'' _ hb.enorm]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := volume)] with x hx
  rw [enorm_mul]
  exact mul_le_mul' hx le_rfl

/-- The maximum principle along the heat flow of `u ∈ L^p`: `t ↦ ‖Φ(t) ∗ u‖_∞` is nonincreasing
on `(0, ∞)`. -/
theorem eLpNormEssSup_heatSmooth_antitone {p : ℝ} (hp : 1 ≤ p) {u : Vec d → ℝ}
    (hu : MemLp u (ENNReal.ofReal p) volume) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    eLpNormEssSup (heatSmooth t u) volume ≤ eLpNormEssSup (heatSmooth s u) volume := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  set E := eLpNormEssSup (heatSmooth s u) volume with hEdef
  rcases eq_or_ne E ⊤ with hE | hE
  · rw [hE]
    exact le_top
  have hb : ∀ᵐ w, |heatSmooth s u w| ≤ E.toReal := by
    filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := heatSmooth s u)] with w hw
    rw [Real.enorm_eq_ofReal_abs] at hw
    exact (ENNReal.ofReal_le_iff_le_toReal hE).mp hw
  calc _ ≤ ENNReal.ofReal E.toReal :=
        eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, show t = (t - s) + s by ring,
            heatSmooth_add_of_memLp (sub_pos.mpr hlt) hs hp hu y, heatSmooth_eq_kconv, kconv_apply]
          exact abs_heat_convolution_le_of_ae_bound (sub_pos.mpr hlt) hb y)
    _ = E := ENNReal.ofReal_toReal hE

/-- **The endpoint duality bound** (fill for "by Propositions B.13 and D.1" in the proof of
Proposition 5.14): for `α ≥ 0` there is `C(d, α)` such that, for `u ∈ L^p(ℝ^d)`, `p ∈ (1, ∞)`,
and a smooth test `f` supported in the ball `{‖z‖ ≤ R}`, `R ≥ 0`,
`|∫ u f| ≤ C (∫_0^1 t^{α/2-1} ‖Φ(t) ∗ u‖_∞ dt + ‖Φ(1) ∗ u‖_∞) ‖f‖_{W^{α,1}}`, with the test norm
of (5.20) (`smoothSobolevOneNorm`). The time integral is the left side of (5.34). This is the
endpoint `p = ∞` of the first inequality of (D.2), which Proposition D.1 does not cover. The
constant does not depend on `R`: the support enters only through the Taylor formula.

Filled gap: (5.52) ⟹ (5.50) "by Propositions B.13 and D.1" (AKM 13375-13382): the first
inequality of (D.2) at p = ∞, applied to the heat mollification of G₄ through the endpoint lemma of
Proposition 5.14, ε → 0; B.13 is not needed at p = ∞; the boundary term t = 1 is bounded by (5.53).
This lemma is that endpoint lemma; the same reading serves the identical words in Proposition 5.14
(ruling of lc-chk3 on qa-275f2-form). -/
theorem abs_integral_mul_le_heatTimeIntegral_of_norm_le (α : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 ≤ R → ∀ {p : ℝ}, 1 < p → ∀ u : Vec d → ℝ,
      MemLp u (ENNReal.ofReal p) volume →
      ∀ f : NoiseTest d, (∀ z ∈ tsupport (f : Vec d → ℝ), ‖z‖ ≤ R) →
        ENNReal.ofReal |∫ x, u x * f x| ≤ ENNReal.ofReal C *
          ((∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ ((α : ℝ) / 2 - 1)) *
              eLpNormEssSup (heatSmooth t u) volume) +
            eLpNormEssSup (heatSmooth 1 u) volume) * smoothSobolevOneNorm α f := by
  set N := ⌊(α : ℝ)⌋₊ with hN
  set K := N / 2 with hK
  obtain ⟨C₂, hC₂, hR⟩ := lintegral_enorm_heatSmooth_iterLaplacian_le (d := d) α
  set e : ℝ := ((α : ℝ) - 2 * ((K : ℝ) + 1)) / 2 with he
  set C₁ : ℝ := ∑ k ∈ Finset.range (K + 1), 1 / (k ! : ℝ) * (d : ℝ) ^ k with hC₁def
  set C₃ : ℝ := 1 / (K ! : ℝ) * C₂ * (2 : ℝ) ^ (-e) * (2 : ℝ) ^ ((α : ℝ) / 2) with hC₃def
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun k _ => by positivity
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨C₁ + C₃, add_nonneg hC₁ hC₃, fun {R} hR0 {p} hp u hu f hsupp => ?_⟩
  set g : Vec d → ℝ := ⇑f with hgdef
  have hg : ContDiff ℝ ∞ g := f.contDiff
  have hcg : HasCompactSupport g := f.hasCompactSupport
  set T := ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ ((α : ℝ) / 2 - 1)) *
    eLpNormEssSup (heatSmooth t u) volume with hTdef
  set E := eLpNormEssSup (heatSmooth 1 u) volume with hEdef
  set F := smoothSobolevOneNorm α f with hFdef
  rw [← Real.enorm_eq_ofReal_abs, integral_mul_heatTaylor_ball hR0 hu.aestronglyMeasurable
    (integrable_mul_exp_neg_norm_sq_of_memLp hp.le hu) hg hcg hsupp K]
  have hT : ∀ k ∈ Finset.range (K + 1),
      ‖(-1) ^ k / (k ! : ℝ) * ∫ x, u x * heatSmooth 1 (iterLaplacian k g) x‖ₑ ≤
        ENNReal.ofReal (1 / (k ! : ℝ) * (d : ℝ) ^ k) * (E * F) := by
    intro k hk
    have h2k : 2 * k ≤ N := by
      rw [Finset.mem_range] at hk
      omega
    have hsm := iterLaplacian_smooth hg hcg k
    have hc : ‖(-1) ^ k / (k ! : ℝ)‖ₑ = ENNReal.ofReal (1 / (k ! : ℝ)) := by
      rw [Real.enorm_eq_ofReal_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    rw [enorm_mul, hc, integral_mul_heatSmooth_comm one_pos hu.aestronglyMeasurable
      (integrable_mul_euclideanHeatKernel_of_memLp (by norm_num) hp.le hu) hsm.1.continuous hsm.2]
    calc ENNReal.ofReal (1 / (k ! : ℝ)) * ‖∫ y, heatSmooth 1 u y * iterLaplacian k g y‖ₑ
        ≤ ENNReal.ofReal (1 / (k ! : ℝ)) * (E * ((d : ℝ≥0∞) ^ k * F)) := by
          refine mul_le_mul' le_rfl ((enorm_integral_mul_le_eLpNormEssSup_mul
            hsm.1.continuous.aestronglyMeasurable).trans (mul_le_mul' le_rfl ?_))
          rw [← eLpNorm_one_eq_lintegral_enorm hsm.1.continuous.aestronglyMeasurable]
          exact eLpNorm_iterLaplacian_le_smoothSobolevOneNorm α f h2k
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg d),
            ENNReal.ofReal_natCast]
          ring
  have hAm : AEMeasurable (fun s : ℝ => ENNReal.ofReal (s ^ ((α : ℝ) / 2) / s) *
      eLpNormEssSup (heatSmooth (s / 2) u) volume) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine (Measurable.ennreal_ofReal ?_).aemeasurable.mul
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc fun a ha b hb hab =>
        eLpNormEssSup_heatSmooth_antitone hp.le hu (half_pos ha.1) (by linarith))
    exact (measurable_id.pow_const _).div measurable_id
  have hRem : ‖∫ s in (0 : ℝ)..1, (-s) ^ K / (K ! : ℝ) *
      ∫ x, u x * heatSmooth s (iterLaplacian (K + 1) g) x‖ₑ ≤ ENNReal.ofReal C₃ * (T * F) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hsm := iterLaplacian_smooth hg hcg (K + 1)
    have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, ‖(-s) ^ K / (K ! : ℝ) *
        ∫ x, u x * heatSmooth s (iterLaplacian (K + 1) g) x‖ₑ ≤
          ENNReal.ofReal (1 / (K ! : ℝ) * C₂ * (2 : ℝ) ^ (-e)) * F *
            (ENNReal.ofReal (s ^ ((α : ℝ) / 2) / s) *
              eLpNormEssSup (heatSmooth (s / 2) u) volume) := by
      intro s hs
      have hs0 : 0 < s := hs.1
      have hs2 : 0 < s / 2 := half_pos hs.1
      have hc : ‖(-s) ^ K / (K ! : ℝ)‖ₑ = ENNReal.ofReal (s ^ K * (1 / (K ! : ℝ))) := by
        rw [Real.enorm_eq_ofReal_abs]
        congr 1
        rw [abs_div, abs_pow, abs_neg, abs_of_pos hs.1, Nat.abs_cast, mul_one_div]
      have hreal : s ^ K * (1 / (K ! : ℝ)) * (C₂ * (s / 2) ^ e) =
          1 / (K ! : ℝ) * C₂ * (2 : ℝ) ^ (-e) * (s ^ ((α : ℝ) / 2) / s) := by
        have h1 : (s / 2) ^ e = s ^ e * (2 : ℝ) ^ (-e) := by
          rw [Real.div_rpow hs.1.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
        have h2 : s ^ K * s ^ e = s ^ ((α : ℝ) / 2) / s := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hs.1, ← Real.rpow_sub_one hs.1.ne', he]
          congr 1
          ring
        rw [h1]
        calc s ^ K * (1 / (K ! : ℝ)) * (C₂ * (s ^ e * (2 : ℝ) ^ (-e)))
            = 1 / (K ! : ℝ) * C₂ * (2 : ℝ) ^ (-e) * (s ^ K * s ^ e) := by ring
          _ = _ := by rw [h2]
      rw [enorm_mul, hc, integral_mul_heatSmooth_split hs.1 hp hu hsm.1.continuous hsm.2]
      calc ENNReal.ofReal (s ^ K * (1 / (K ! : ℝ))) *
            ‖∫ x, heatSmooth (s / 2) u x * heatSmooth (s / 2) (iterLaplacian (K + 1) g) x‖ₑ
          ≤ ENNReal.ofReal (s ^ K * (1 / (K ! : ℝ))) *
              (eLpNormEssSup (heatSmooth (s / 2) u) volume *
                (ENNReal.ofReal (C₂ * (s / 2) ^ e) * F)) :=
            mul_le_mul' le_rfl ((enorm_integral_mul_le_eLpNormEssSup_mul
              (hsm.2.continuous_convolution_right _
                (continuous_euclideanHeatKernel (s / 2)).locallyIntegrable
                hsm.1.continuous).aestronglyMeasurable).trans
              (mul_le_mul' le_rfl (hR (s / 2) hs2 f)))
        _ = ENNReal.ofReal (s ^ K * (1 / (K ! : ℝ)) * (C₂ * (s / 2) ^ e)) * F *
              eLpNormEssSup (heatSmooth (s / 2) u) volume := by
            rw [ENNReal.ofReal_mul (p := s ^ K * (1 / (K ! : ℝ))) (by positivity)]
            ring
        _ = _ := by
            rw [hreal, ENNReal.ofReal_mul (by positivity)]
            ring
    have hw : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ ((α : ℝ) / 2) / t) *
        eLpNormEssSup (heatSmooth t u) volume = T := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      rw [Real.rpow_sub_one ht.1.ne']
    calc ∫⁻ s in Ioc (0 : ℝ) 1, ‖(-s) ^ K / (K ! : ℝ) *
          ∫ x, u x * heatSmooth s (iterLaplacian (K + 1) g) x‖ₑ
        ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (1 / (K ! : ℝ) * C₂ * (2 : ℝ) ^ (-e)) * F *
            (ENNReal.ofReal (s ^ ((α : ℝ) / 2) / s) *
              eLpNormEssSup (heatSmooth (s / 2) u) volume) :=
          setLIntegral_mono' measurableSet_Ioc hpt
      _ = ENNReal.ofReal (1 / (K ! : ℝ) * C₂ * (2 : ℝ) ^ (-e)) * F *
            ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ ((α : ℝ) / 2) / s) *
              eLpNormEssSup (heatSmooth (s / 2) u) volume :=
          lintegral_const_mul'' _ hAm
      _ ≤ ENNReal.ofReal (1 / (K ! : ℝ) * C₂ * (2 : ℝ) ^ (-e)) * F *
            (ENNReal.ofReal ((2 : ℝ) ^ ((α : ℝ) / 2)) * T) := by
          rw [← hw]
          exact mul_le_mul' le_rfl (lintegral_Ioc_weight_comp_half_le _
            (fun t => eLpNormEssSup (heatSmooth t u) volume))
      _ = _ := by
          rw [hC₃def, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / (K ! : ℝ) * C₂ *
            (2 : ℝ) ^ (-e))]
          ring
  refine (enorm_sub_le).trans ?_
  refine (add_le_add (enorm_sum_le _ _) le_rfl).trans ?_
  refine (add_le_add (Finset.sum_le_sum hT) hRem).trans ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity), ← hC₁def,
    ENNReal.ofReal_add hC₁ hC₃]
  calc ENNReal.ofReal C₁ * (E * F) + ENNReal.ofReal C₃ * (T * F)
      ≤ ENNReal.ofReal C₁ * (E * F) + ENNReal.ofReal C₃ * (T * F) +
          (ENNReal.ofReal C₁ * (T * F) + ENNReal.ofReal C₃ * (E * F)) := le_self_add
    _ = _ := by ring

/-- **The endpoint duality bound** for tests supported in the unit ball (the case `R = 1` of
`abs_integral_mul_le_heatTimeIntegral_of_norm_le`). -/
theorem abs_integral_mul_le_heatTimeIntegral (α : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ}, 1 < p → ∀ u : Vec d → ℝ, MemLp u (ENNReal.ofReal p) volume →
      ∀ f : NoiseTest d, (∀ z ∈ tsupport (f : Vec d → ℝ), ‖z‖ ≤ 1) →
        ENNReal.ofReal |∫ x, u x * f x| ≤ ENNReal.ofReal C *
          ((∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ ((α : ℝ) / 2 - 1)) *
              eLpNormEssSup (heatSmooth t u) volume) +
            eLpNormEssSup (heatSmooth 1 u) volume) * smoothSobolevOneNorm α f := by
  obtain ⟨C, hC, h⟩ := abs_integral_mul_le_heatTimeIntegral_of_norm_le (d := d) α
  exact ⟨C, hC, fun hp u hu f hf => h zero_le_one hp u hu f hf⟩

/-! ## The Haar level of Proposition 5.14 -/

/-- The level-`n` Haar field is in `L²(ℝ^d)`. -/
theorem memLp_two_unitCubeHaarInitial (d n : ℕ) (ξ : DyadicHaarGlobalIndex d → ℝ) :
    MemLp (unitCubeHaarInitial d n ξ) (ENNReal.ofReal 2) volume := by
  have hi := integrable_unitCubeHaarInitial d n ξ
  rw [ENNReal.ofReal_ofNat, memLp_two_iff_integrable_sq hi.aestronglyMeasurable]
  refine (hi.norm.const_mul ((Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) *
    (unitCubeHaarCoefficientMax d n ξ : ℝ) /
      Real.sqrt (volume.real (dyadicCell (n : ℤ) (0 : Fin d → ℤ))))).mono'
    (hi.aestronglyMeasurable.pow 2) ?_
  filter_upwards [abs_unitCubeHaarInitial_le_ae d n ξ] with x hx
  simp only [Real.norm_eq_abs, sq, abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- The heat flow of the level-`n` Haar field is the heat-Haar increment `u_n(t)`. -/
theorem heatSmooth_unitCubeHaarInitial {n : ℕ} {t : ℝ} (ht : 0 < t)
    (ξ : DyadicHaarGlobalIndex d → ℝ) :
    heatSmooth t (unitCubeHaarInitial d n ξ) = fun y => unitCubeHeatHaarIncrement d n t y ξ := by
  funext y
  rw [heatSmooth_eq_kconv, kconv_apply]
  exact heat_convolution_unitCubeHaarInitial_of_pos ht y ξ

/-- `‖u_n(1)‖_∞ ≤ (α/2) ∫_0^1 t^{α/2-1} ‖u_n(t)‖_∞ dt`, since `t ↦ ‖u_n(t)‖_∞` is
nonincreasing. -/
theorem eLpNormEssSup_unitCubeHeatHaarIncrement_one_le {n : ℕ} {α : ℝ} (hα : 0 < α)
    (ξ : DyadicHaarGlobalIndex d → ℝ) :
    eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n 1 x ξ) volume ≤
      ENNReal.ofReal (α / 2) * unitCubeHeatHaarTimeIntegral d n α ξ := by
  set E₁ := eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n 1 x ξ) volume
  have hlow : ENNReal.ofReal (2 / α) * E₁ ≤ unitCubeHeatHaarTimeIntegral d n α ξ := by
    calc ENNReal.ofReal (2 / α) * E₁
        = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (α / 2 - 1)) * E₁ := by
          rw [lintegral_mul_const (f := fun t : ℝ => ENNReal.ofReal (t ^ (α / 2 - 1))) _
              (measurable_id.pow_const (α / 2 - 1)).ennreal_ofReal,
            lintegral_Ioc_rpow_heatWeight hα le_rfl zero_le_one, Real.one_rpow,
            Real.zero_rpow (by positivity), sub_zero, one_div_div]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun t ht =>
          mul_le_mul' le_rfl (eLpNormEssSup_unitCubeHeatHaarIncrement_antitone ht.1 ht.2 ξ)
  calc E₁ = ENNReal.ofReal (α / 2) * (ENNReal.ofReal (2 / α) * E₁) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show α / 2 * (2 / α) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul' le_rfl hlow

/-- **The pairing at the Haar level `n`** (Proposition 5.14 with the endpoint fill): for `α > 0`
there is `C(d, α)` such that, for every test `f` supported in the unit ball,
`|∫ u_n(0) f| ≤ C (∫_0^1 t^{α/2-1} ‖u_n(t)‖_∞ dt) ‖f‖_{W^{α,1}}`, with the test norm of (5.20).
The time integral is the left side of (5.34). -/
theorem abs_integral_unitCubeHaarInitial_mul_le {α : ℝ≥0} (hα : 0 < (α : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ξ : DyadicHaarGlobalIndex d → ℝ) (f : NoiseTest d),
      tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
        ENNReal.ofReal |∫ x, unitCubeHaarInitial d n ξ x * f x| ≤
          ENNReal.ofReal C * unitCubeHeatHaarTimeIntegral d n α ξ * smoothSobolevOneNorm α f := by
  obtain ⟨C, hC, h⟩ := abs_integral_mul_le_heatTimeIntegral (d := d) α
  refine ⟨C * (1 + (α : ℝ) / 2), by positivity, fun n ξ f hf => ?_⟩
  have hsupp : ∀ z ∈ tsupport (f : Vec d → ℝ), ‖z‖ ≤ 1 := fun z hz => by
    have h1 : euclideanNorm (z - 0) < 1 := hf hz
    rw [sub_zero] at h1
    exact (norm_le_euclideanNorm z).trans h1.le
  have hb := h (by norm_num : (1 : ℝ) < 2) _ (memLp_two_unitCubeHaarInitial d n ξ) f hsupp
  have hT : (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ ((α : ℝ) / 2 - 1)) *
      eLpNormEssSup (heatSmooth t (unitCubeHaarInitial d n ξ)) volume) =
        unitCubeHeatHaarTimeIntegral d n α ξ := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [heatSmooth_unitCubeHaarInitial ht.1]
  rw [hT, heatSmooth_unitCubeHaarInitial one_pos] at hb
  calc _ ≤ _ := hb
    _ ≤ ENNReal.ofReal C * (unitCubeHeatHaarTimeIntegral d n α ξ +
          ENNReal.ofReal ((α : ℝ) / 2) * unitCubeHeatHaarTimeIntegral d n α ξ) *
          smoothSobolevOneNorm α f :=
        mul_le_mul' (mul_le_mul' le_rfl (add_le_add le_rfl
          (eLpNormEssSup_unitCubeHeatHaarIncrement_one_le hα ξ))) le_rfl
    _ = _ := by
        rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add zero_le_one (by positivity),
          ENNReal.ofReal_one]
        ring

/-- **The majorant of (5.20) at the Haar level `n`**: the supremum of `|∫ u_n(0) f|` over the
tests of (5.20) is at most `C(d, α)` times the left side of (5.34). -/
theorem iSup_abs_integral_unitCubeHaarInitial_le {α : ℝ≥0} (hα : 0 < (α : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ξ : DyadicHaarGlobalIndex d → ℝ),
      (⨆ f : {f : NoiseTest d // tsupport (f : Vec d → ℝ) ⊆ ball 0 1 ∧
          smoothSobolevOneNorm α f ≤ 1},
        ENNReal.ofReal |∫ x, unitCubeHaarInitial d n ξ x * f.1 x|) ≤
        ENNReal.ofReal C * unitCubeHeatHaarTimeIntegral d n α ξ := by
  obtain ⟨C, hC, h⟩ := abs_integral_unitCubeHaarInitial_mul_le (d := d) hα
  refine ⟨C, hC, fun n ξ => iSup_le fun f => ?_⟩
  refine (h n ξ f.1 f.2.1).trans ?_
  calc ENNReal.ofReal C * unitCubeHeatHaarTimeIntegral d n α ξ * smoothSobolevOneNorm α f.1
      ≤ ENNReal.ofReal C * unitCubeHeatHaarTimeIntegral d n α ξ * 1 := mul_le_mul' le_rfl f.2.2
    _ = _ := mul_one _

/-- **(5.34) controls the majorant of (5.20) at the Haar level `n`**: almost surely, the
supremum of `|∫ u_n(0) f|` over the tests of (5.20) is at most `C(d, α)` times the measurable
majorant of (5.34), `unitCubeHeatHaarTimeIntegralMajorant`, whose law is bounded by
`osBound_unitCubeHeatHaarTimeIntegralMajorant`. -/
theorem iSup_abs_integral_unitCubeHaarInitial_le_majorant_ae (hd : 0 < d) {α : ℝ≥0}
    (hα : 0 < (α : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ᵐ ξ ∂gaussSeq (DyadicHaarGlobalIndex d),
      (⨆ f : {f : NoiseTest d // tsupport (f : Vec d → ℝ) ⊆ ball 0 1 ∧
          smoothSobolevOneNorm α f ≤ 1},
        ENNReal.ofReal |∫ x, unitCubeHaarInitial d n ξ x * f.1 x|) ≤
        ENNReal.ofReal (C * unitCubeHeatHaarTimeIntegralMajorant d n α ξ) := by
  obtain ⟨C, hC, h⟩ := iSup_abs_integral_unitCubeHaarInitial_le (d := d) hα
  refine ⟨C, hC, fun n => ?_⟩
  filter_upwards [unitCubeHeatHaarTimeIntegral_le_majorant_ae hd n hα] with ξ hξ
  rw [ENNReal.ofReal_mul hC]
  exact (h n ξ).trans (mul_le_mul' le_rfl hξ)

end QSH.WhiteNoise
