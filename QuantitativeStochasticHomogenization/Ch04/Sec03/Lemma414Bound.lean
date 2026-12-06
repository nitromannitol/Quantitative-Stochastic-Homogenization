import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Sup
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Gradient
import QuantitativeStochasticHomogenization.Ch04.Sec04.SmoothedObservationOs
import QuantitativeStochasticHomogenization.Ch03.Sec01.Proposition32

/-!
# Lemma 4.14: the deterministic bound by `H_r(x)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 4.14, the inequality in the proof of (4.46),
`|∫_{Φ_{x,r}} (ā - a)∇u| ≤ ‖∇u‖_{L²(Φ_{x,r})} H_r(x)` for `u ∈ A₁`, with
`H_r(x) = sup_{w ∈ A₁(x,r)} |∫_{Φ_{x,r}} (a - ā)∇w|` (`commutatorSup`), and the measurability of
`x ↦ H_r(x)` used for the integral on the right of (4.46). Everything here holds for every
coefficient field and every symmetric matrix `A` with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²`.

* `HarmonicA1.smul`: `A₁` is closed under multiplication by constants.
* `HarmonicA1.euclideanNorm_integral_sub_mulVec_le`: the scaling bound. If
  `‖∇u‖_{L²(Φ_{x,r})} > 0`, then `u / ‖∇u‖_{L²(Φ_{x,r})} ∈ A₁(x, r)`; otherwise `∇u = 0`
  almost everywhere.
* `HarmonicA1.continuous_integral_heatKernel_mul_euclideanSq_grad` and
  `HarmonicA1.continuous_integral_heatKernel_smul_sub_mulVec`: the Gaussian energy and the
  Gaussian commutator of `u ∈ A₁` are continuous in the centre (dominated convergence, moving the
  centre of the Gaussian with `heatKernel_le_shift`).
* `commutatorSup_eq_iSup`, `measurable_commutatorSup`: by the scaling bound,
  `H_r(x) = sup_{w ∈ A₁} |∫_{Φ_{x,r}} (a - A)∇w| / max(1, ‖∇w‖_{L²(Φ_{x,r})})`, a supremum of
  continuous functions of `x`, hence lower semicontinuous and measurable.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ}

/-! ## Scaling in `A₁` -/

/-- **`A₁` is closed under multiplication by scalars**: `c u ∈ A₁` for `u ∈ A₁`, with potential `c u` and gradient
`c ∇u`. -/
def HarmonicA1.smul {a : CoefficientField d Λ} (c : ℝ) (u : HarmonicA1 a) : HarmonicA1 a where
  potential := c • u.potential
  grad := c • u.grad
  weak_gradient := u.weak_gradient.const_mul c
  local_energy := fun R hR => by
    obtain ⟨h1, h2⟩ := u.local_energy R hR
    refine ⟨h1.const_smul c, ?_⟩
    have e : (fun x => euclideanNorm ((c • u.grad) x)) =
        fun x => |c| * euclideanNorm (u.grad x) := by
      funext x
      rw [Pi.smul_apply, euclideanNorm_smul_eq_abs_mul]
    rw [e]
    exact h2.const_mul |c|
  harmonic := by
    have e : (fun x => (a x).mulVec ((c • u.grad) x)) =
        fun x => c • (a x).mulVec (u.grad x) := by
      funext x
      rw [Pi.smul_apply, Matrix.mulVec_smul]
    rw [e]
    exact u.harmonic.const_smul' c
  growth := by
    have e : ∀ R : ℝ, |c| * (R ^ (-2 : ℤ) * Real.sqrt (⨍ x in ball 0 R, |u.potential x| ^ 2)) =
        R ^ (-2 : ℤ) * Real.sqrt (⨍ x in ball 0 R, |(c • u.potential) x| ^ 2) := by
      intro R
      have h : (⨍ x in ball 0 R, |(c • u.potential) x| ^ 2) =
          c ^ 2 * ⨍ x in ball 0 R, |u.potential x| ^ 2 := by
        simp only [Pi.smul_apply, smul_eq_mul, abs_mul, mul_pow, sq_abs]
        rw [average_eq, average_eq, integral_const_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
      ring
    have h := u.growth.const_mul |c|
    rw [mul_zero] at h
    exact h.congr e

@[simp] theorem HarmonicA1.smul_grad {a : CoefficientField d Λ} (c : ℝ) (u : HarmonicA1 a)
    (y : Vec d) : (u.smul c).grad y = c • u.grad y := rfl

/-! ## Pointwise bounds on the commutator -/

/-- `|(a(y) - A)ξ|² ≤ (2Λ)² |ξ|²` when `|Aξ| ≤ Λ|ξ|`. -/
private theorem euclideanSq_sub_mulVec_le (a : CoefficientField d Λ) {A : Mat d}
    (hAs : A.transpose = A) (hAb : HomogenizedMatrixBounds A Λ) (hΛ : 0 ≤ Λ) (y ξ : Vec d) :
    euclideanSq ((a y - A).mulVec ξ) ≤ (2 * Λ) ^ 2 * euclideanSq ξ := by
  have h1 : euclideanNorm ((a y).mulVec ξ) ≤ Λ * euclideanNorm ξ := by
    have h := euclideanSq_mulVec_le a y ξ
    rw [← euclideanNorm_sq, ← euclideanNorm_sq, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (euclideanNorm_nonneg _)
      (mul_nonneg hΛ (euclideanNorm_nonneg _)) two_ne_zero).mp h
  have h2 := euclideanNorm_homogenized_mulVec_le hAs hAb hΛ ξ
  have h3 := euclideanNorm_sub_le ((a y).mulVec ξ) (A.mulVec ξ)
  rw [← euclideanNorm_sq, ← euclideanNorm_sq, Matrix.sub_mulVec]
  have h0 := euclideanNorm_nonneg ((a y).mulVec ξ - A.mulVec ξ)
  have h4 : euclideanNorm ((a y).mulVec ξ - A.mulVec ξ) ≤ 2 * Λ * euclideanNorm ξ := by linarith
  calc euclideanNorm ((a y).mulVec ξ - A.mulVec ξ) ^ 2
      ≤ (2 * Λ * euclideanNorm ξ) ^ 2 := pow_le_pow_left₀ h0 h4 2
    _ = (2 * Λ) ^ 2 * euclideanNorm ξ ^ 2 := by ring

/-- The commutator field `(a - A)g` of a measurable field `g` is measurable. -/
private theorem aemeasurable_sub_mulVec (a : CoefficientField d Λ) (A : Mat d)
    {g : Vec d → Vec d} (hg : AEMeasurable g volume) :
    AEMeasurable (fun y => (a y - A).mulVec (g y)) volume := by
  have hFeq : ∀ y, (a y - A).mulVec (g y) = (a y).mulVec (g y) - A.mulVec (g y) :=
    fun y => Matrix.sub_mulVec _ _ _
  simp only [hFeq]
  exact (aemeasurable_mulVec a hg).sub
    ((Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp_aemeasurable hg)

/-- `|∫ Φ_{z,r} (a - A) g| ≤ 2Λ` for a field `g` with `‖g‖_{L²(Φ_{z,r})} ≤ 1`, when
`|Aξ| ≤ Λ|ξ|` (the bound (4.15) on each element of the set defining `H_r(z)`). -/
private theorem euclideanNorm_integral_sub_mulVec_le_two_mul (a : CoefficientField d Λ)
    {A : Mat d} (hAs : A.transpose = A) (hAb : HomogenizedMatrixBounds A Λ) (hΛ : 0 ≤ Λ)
    (z : Vec d) {r : ℝ} (hr : 0 < r) {g : Vec d → Vec d} (hg : AEMeasurable g volume)
    (hint : Integrable (fun x => heatKernel z r x * euclideanNorm (g x) ^ 2))
    (hE : Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (g x) ^ 2) ≤ 1) :
    euclideanNorm (∫ x, heatKernel z r x • ((a x - A).mulVec (g x))) ≤ 2 * Λ := by
  have hΦ0 := heatKernel_nonneg z r
  have hΦ := integrable_heatKernel z hr
  have hFm := aemeasurable_sub_mulVec a A hg
  have hpt : ∀ x, euclideanSq ((a x - A).mulVec (g x)) ≤
      (2 * Λ) ^ 2 * euclideanNorm (g x) ^ 2 := fun x => by
    rw [euclideanNorm_sq]
    exact euclideanSq_sub_mulVec_le a hAs hAb hΛ x (g x)
  have hF2 : Integrable (fun x => heatKernel z r x * euclideanSq ((a x - A).mulVec (g x))) := by
    refine Integrable.mono' (hint.const_mul ((2 * Λ) ^ 2))
      ((hΦ.aestronglyMeasurable.aemeasurable.mul
        (aemeasurable_dot hFm hFm)).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΦ0 x) (euclideanSq_nonneg _))]
    calc heatKernel z r x * euclideanSq ((a x - A).mulVec (g x))
        ≤ heatKernel z r x * ((2 * Λ) ^ 2 * euclideanNorm (g x) ^ 2) :=
          mul_le_mul_of_nonneg_left (hpt x) (hΦ0 x)
      _ = (2 * Λ) ^ 2 * (heatKernel z r x * euclideanNorm (g x) ^ 2) := by ring
  have hJ := euclideanSq_maskIntegral_le hΦ0 hΦ (integral_heatKernel z hr).le hFm hF2
  have hE1 : ∫ x, heatKernel z r x * euclideanNorm (g x) ^ 2 ≤ 1 := Real.sqrt_le_one.mp hE
  have hv : euclideanSq (∫ x, heatKernel z r x • ((a x - A).mulVec (g x))) ≤ (2 * Λ) ^ 2 := by
    refine hJ.trans ?_
    calc ∫ x, heatKernel z r x * euclideanSq ((a x - A).mulVec (g x))
        ≤ ∫ x, (2 * Λ) ^ 2 * (heatKernel z r x * euclideanNorm (g x) ^ 2) :=
          integral_mono hF2 (hint.const_mul _) fun x => by
            have := mul_le_mul_of_nonneg_left (hpt x) (hΦ0 x)
            linarith
      _ = (2 * Λ) ^ 2 * ∫ x, heatKernel z r x * euclideanNorm (g x) ^ 2 := integral_const_mul _ _
      _ ≤ (2 * Λ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hE1 (sq_nonneg _)
      _ = (2 * Λ) ^ 2 := mul_one _
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hv⟩

/-- The set defining `H_r(z)` is bounded above (by `2Λ`), and each of its elements is at most
`H_r(z)`. -/
private theorem le_commutatorSup (a : CoefficientField d Λ) {A : Mat d}
    (hAs : A.transpose = A) (hAb : HomogenizedMatrixBounds A Λ) (hΛ : 0 ≤ Λ) (z : Vec d)
    {r : ℝ} (hr : 0 < r) (w : HarmonicA1 a)
    (hint : Integrable (fun x => heatKernel z r x * euclideanNorm (w.grad x) ^ 2))
    (hE : Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (w.grad x) ^ 2) ≤ 1) :
    euclideanNorm (∫ x, heatKernel z r x • ((a x - A).mulVec (w.grad x))) ≤
      commutatorSup a A z r := by
  refine le_csSup ⟨2 * Λ, fun e he => ?_⟩ ⟨w, hint, hE, rfl⟩
  obtain ⟨v, hvi, hvE, rfl⟩ := he
  exact euclideanNorm_integral_sub_mulVec_le_two_mul a hAs hAb hΛ z hr v.aemeasurable_grad hvi hvE

/-! ## The scaling bound -/

/-- **The scaling bound** in the proof of (4.46): for every `u ∈ A₁`,
`|∫_{Φ_{x,r}} (a - A)∇u| ≤ ‖∇u‖_{L²(Φ_{x,r})} H_r(x)`. If `‖∇u‖_{L²(Φ_{x,r})} > 0`, then
`u / ‖∇u‖_{L²(Φ_{x,r})} ∈ A₁(x, r)`; otherwise `∇u = 0` almost everywhere on `{Φ_{x,r} > 0} = ℝ^d`. -/
theorem HarmonicA1.euclideanNorm_integral_sub_mulVec_le (hΛ : 1 ≤ Λ) {a : CoefficientField d Λ}
    {A : Mat d} (hAs : A.transpose = A) (hAb : HomogenizedMatrixBounds A Λ) (u : HarmonicA1 a)
    (x : Vec d) {r : ℝ} (hr : 0 < r) :
    euclideanNorm (∫ y, heatKernel x r y • ((a y - A).mulVec (u.grad y))) ≤
      Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y)) * commutatorSup a A x r := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hint := u.integrable_heatKernel_mul_euclideanSq_grad hΛ x hr
  set e := ∫ y, heatKernel x r y * euclideanSq (u.grad y) with he
  have he0 : 0 ≤ e :=
    integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x r y) (euclideanSq_nonneg _)
  rcases he0.lt_or_eq with hpos | hzero
  · -- `u / ‖∇u‖_{L²(Φ_{x,r})} ∈ A₁(x, r)`
    set s := Real.sqrt e with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
    have hss : s ^ 2 = e := Real.sq_sqrt he0
    set w := u.smul s⁻¹ with hw
    have hsq : ∀ y, heatKernel x r y * euclideanNorm (w.grad y) ^ 2 =
        (s⁻¹) ^ 2 * (heatKernel x r y * euclideanSq (u.grad y)) := fun y => by
      rw [hw, HarmonicA1.smul_grad, euclideanNorm_smul_eq_abs_mul, mul_pow, sq_abs,
        euclideanNorm_sq]
      ring
    have hwint : Integrable (fun y => heatKernel x r y * euclideanNorm (w.grad y) ^ 2) := by
      simp only [hsq]
      exact hint.const_mul _
    have hwE : Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (w.grad y) ^ 2) ≤ 1 := by
      simp only [hsq]
      rw [integral_const_mul, ← he, inv_pow, hss, inv_mul_cancel₀ hpos.ne', Real.sqrt_one]
    have hle := le_commutatorSup a hAs hAb hΛ0 x hr w hwint hwE
    have hval : (∫ y, heatKernel x r y • ((a y - A).mulVec (w.grad y))) =
        s⁻¹ • ∫ y, heatKernel x r y • ((a y - A).mulVec (u.grad y)) := by
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hw, HarmonicA1.smul_grad, Matrix.mulVec_smul]
      rw [smul_comm]
    rw [hval, euclideanNorm_smul_eq_abs_mul, abs_of_pos (inv_pos.mpr hs0)] at hle
    have := mul_le_mul_of_nonneg_left hle hs0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul] at this
  · -- `∇u = 0` almost everywhere
    have hae : (fun y => heatKernel x r y * euclideanSq (u.grad y)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (heatKernel_nonneg x r y)
        (euclideanSq_nonneg _)) hint).mp hzero.symm
    have h0 : (∫ y, heatKernel x r y • ((a y - A).mulVec (u.grad y))) = 0 := by
      rw [← integral_zero (Vec d) (Vec d)]
      refine integral_congr_ae (hae.mono fun y hy => ?_)
      have hy' : euclideanSq (u.grad y) = 0 := by
        have := (mul_eq_zero.mp hy).resolve_left (heatKernel_pos x hr y).ne'
        exact this
      have hg : u.grad y = 0 := eq_zero_of_euclideanSq_le_zero hy'.le
      simp [hg]
    rw [h0, ← hzero, Real.sqrt_zero, zero_mul]
    have : euclideanNorm (0 : Vec d) = 0 := by
      simp [euclideanNorm, euclideanSq, dot]
    rw [this]

/-! ## Continuity in the centre -/

/-- **The Gaussian energy of `u ∈ A₁` is continuous in the centre**: `x ↦ ∫ Φ_{x,r} |∇u|²`, by
dominated convergence with `Φ_{x,r} ≤ 2^{d/2} e^{|x-x₀|²/(4r²)} Φ_{x₀,√2 r}`. -/
theorem HarmonicA1.continuous_integral_heatKernel_mul_euclideanSq_grad (hΛ : 1 ≤ Λ)
    {a : CoefficientField d Λ} (u : HarmonicA1 a) {r : ℝ} (hr : 0 < r) :
    Continuous fun x : Vec d => ∫ y, heatKernel x r y * euclideanSq (u.grad y) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hr' : 0 < Real.sqrt 2 * r := by positivity
  set K : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (4 * r ^ 2)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hcont : ∀ y, Continuous fun p : Vec d => heatKernel p r y := fun y =>
    (continuous_heatKernel_uncurry (d := d) r).comp (continuous_id.prodMk continuous_const)
  have hEm : AEStronglyMeasurable (fun y => euclideanSq (u.grad y)) volume :=
    (continuous_euclideanSq.measurable.comp_aemeasurable u.aemeasurable_grad).aestronglyMeasurable
  refine MeasureTheory.continuousAt_of_dominated (bound := fun y =>
      K * (heatKernel p₀ (Real.sqrt 2 * r) y * euclideanSq (u.grad y))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun p =>
      ((contDiff_heatKernel_top p r).continuous.aestronglyMeasurable).mul hEm
  · have hb : ∀ᶠ p in 𝓝 p₀, euclideanSq (p - p₀) < 1 := by
      have hc : Continuous fun p : Vec d => euclideanSq (p - p₀) :=
        continuous_euclideanSq.comp (continuous_id.sub continuous_const)
      have h0 : euclideanSq (p₀ - p₀) < 1 := by
        rw [sub_self]
        simp [euclideanSq, dot]
      exact hc.continuousAt.eventually_lt continuousAt_const h0
    filter_upwards [hb] with p hp
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_pos p hr y).le
      (euclideanSq_nonneg _))]
    have h1 := heatKernel_le_shift p p₀ y hr
    have h2 : Real.exp (euclideanSq (p - p₀) / (4 * r ^ 2)) ≤ Real.exp (1 / (4 * r ^ 2)) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right hp.le (by positivity))
    have h3 : heatKernel p r y ≤ K * heatKernel p₀ (Real.sqrt 2 * r) y := by
      refine h1.trans ?_
      rw [hK]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (by positivity)) (heatKernel_pos p₀ hr' y).le
    calc heatKernel p r y * euclideanSq (u.grad y)
        ≤ (K * heatKernel p₀ (Real.sqrt 2 * r) y) * euclideanSq (u.grad y) :=
          mul_le_mul_of_nonneg_right h3 (euclideanSq_nonneg _)
      _ = _ := by ring
  · exact (u.integrable_heatKernel_mul_euclideanSq_grad hΛ p₀ hr').const_mul K
  · exact Eventually.of_forall fun y => ((hcont y).mul continuous_const).continuousAt

/-- **The Gaussian commutator of `u ∈ A₁` is continuous in the centre**:
`x ↦ ∫ Φ_{x,r} (a - A)∇u` (`continuous_heatKernel_average`). -/
theorem HarmonicA1.continuous_integral_heatKernel_smul_sub_mulVec (hΛ : 1 ≤ Λ)
    {a : CoefficientField d Λ} {A : Mat d} (hAs : A.transpose = A)
    (hAb : HomogenizedMatrixBounds A Λ) (u : HarmonicA1 a) {r : ℝ} (hr : 0 < r) :
    Continuous fun x : Vec d => ∫ y, heatKernel x r y • ((a y - A).mulVec (u.grad y)) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hr' : 0 < Real.sqrt 2 * r := by positivity
  have hFm := aemeasurable_sub_mulVec a A u.aemeasurable_grad
  refine continuous_heatKernel_average hFm.aestronglyMeasurable hr fun p => ?_
  refine Integrable.mono' ((u.integrable_heatKernel_mul_euclideanSq_grad hΛ p hr').const_mul
    ((2 * Λ) ^ 2)) (((contDiff_heatKernel_top p _).continuous.aestronglyMeasurable).mul
      (continuous_euclideanSq.measurable.comp_aemeasurable hFm).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  have hΦ0 := (heatKernel_pos p hr' y).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hΦ0 (euclideanSq_nonneg _))]
  calc heatKernel p (Real.sqrt 2 * r) y * euclideanSq ((a y - A).mulVec (u.grad y))
      ≤ heatKernel p (Real.sqrt 2 * r) y * ((2 * Λ) ^ 2 * euclideanSq (u.grad y)) :=
        mul_le_mul_of_nonneg_left (euclideanSq_sub_mulVec_le a hAs hAb hΛ0 y _) hΦ0
    _ = _ := by ring

/-! ## Measurability of `H_r` in the centre -/

/-- **`H_r(x)` as a supremum over all of `A₁`**:
`H_r(x) = sup_{w ∈ A₁} |∫_{Φ_{x,r}} (a - A)∇w| / max(1, ‖∇w‖_{L²(Φ_{x,r})})`. The elements of
`A₁(x, r)` are those with `max(1, ‖∇w‖_{L²(Φ_{x,r})}) = 1`, and every quotient is at most `H_r(x)`
by the scaling bound. -/
theorem commutatorSup_eq_iSup (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {A : Mat d}
    (hAs : A.transpose = A) (hAb : HomogenizedMatrixBounds A Λ) (x : Vec d) {r : ℝ}
    (hr : 0 < r) :
    commutatorSup a A x r = ⨆ w : HarmonicA1 a,
      euclideanNorm (∫ y, heatKernel x r y • ((a y - A).mulVec (w.grad y))) /
        max 1 (Real.sqrt (∫ y, heatKernel x r y * euclideanSq (w.grad y))) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have : Nonempty (HarmonicA1 a) := ⟨zeroHarmonicA1 a⟩
  set f : HarmonicA1 a → ℝ := fun w =>
    euclideanNorm (∫ y, heatKernel x r y • ((a y - A).mulVec (w.grad y))) /
      max 1 (Real.sqrt (∫ y, heatKernel x r y * euclideanSq (w.grad y))) with hf
  have hfH : ∀ w, f w ≤ commutatorSup a A x r := fun w => by
    have hm : 0 < max 1 (Real.sqrt (∫ y, heatKernel x r y * euclideanSq (w.grad y))) :=
      zero_lt_one.trans_le (le_max_left _ _)
    rw [hf, div_le_iff₀ hm]
    refine (w.euclideanNorm_integral_sub_mulVec_le hΛ hAs hAb x hr).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (commutatorSup_nonneg a A x r)
  have hbdd : BddAbove (Set.range f) := ⟨_, by rintro _ ⟨w, rfl⟩; exact hfH w⟩
  refine le_antisymm (Real.sSup_le (fun e he => ?_) ?_) (ciSup_le hfH)
  · obtain ⟨w, -, hE, rfl⟩ := he
    have hE' : Real.sqrt (∫ y, heatKernel x r y * euclideanSq (w.grad y)) ≤ 1 := by
      simpa only [euclideanNorm_sq] using hE
    have hfw : f w = euclideanNorm (∫ y, heatKernel x r y • ((a y - A).mulVec (w.grad y))) := by
      rw [hf]
      simp only
      rw [max_eq_left hE', div_one]
    rw [← hfw]
    exact le_ciSup hbdd w
  · have h0 : f (zeroHarmonicA1 a) = 0 := by
      rw [hf]
      simp [zeroHarmonicA1, euclideanNorm, euclideanSq, dot]
    rw [← h0]
    exact le_ciSup hbdd _

/-- **`x ↦ H_r(x)` is measurable**: it is a supremum of continuous functions of `x`
(`commutatorSup_eq_iSup`), hence lower semicontinuous. -/
theorem measurable_commutatorSup (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {A : Mat d}
    (hAs : A.transpose = A) (hAb : HomogenizedMatrixBounds A Λ) {r : ℝ} (hr : 0 < r) :
    Measurable fun x => commutatorSup a A x r := by
  have e : (fun x => commutatorSup a A x r) = fun x => ⨆ w : HarmonicA1 a,
      euclideanNorm (∫ y, heatKernel x r y • ((a y - A).mulVec (w.grad y))) /
        max 1 (Real.sqrt (∫ y, heatKernel x r y * euclideanSq (w.grad y))) :=
    funext fun x => commutatorSup_eq_iSup hΛ a hAs hAb x hr
  rw [e]
  have : Nonempty (HarmonicA1 a) := ⟨zeroHarmonicA1 a⟩
  refine LowerSemicontinuous.measurable (lowerSemicontinuous_ciSup (fun x => ?_) fun w => ?_)
  · refine ⟨commutatorSup a A x r, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hm : 0 < max 1 (Real.sqrt (∫ y, heatKernel x r y * euclideanSq (w.grad y))) :=
      zero_lt_one.trans_le (le_max_left _ _)
    show _ / _ ≤ _
    rw [div_le_iff₀ hm]
    refine (w.euclideanNorm_integral_sub_mulVec_le hΛ hAs hAb x hr).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (commutatorSup_nonneg a A x r)
  · refine Continuous.lowerSemicontinuous (Continuous.div ?_ ?_ fun x => ?_)
    · exact continuous_euclideanNorm'.comp
        (w.continuous_integral_heatKernel_smul_sub_mulVec hΛ hAs hAb hr)
    · exact continuous_const.max
        (Real.continuous_sqrt.comp (w.continuous_integral_heatKernel_mul_euclideanSq_grad hΛ hr))
    · exact (zero_lt_one.trans_le (le_max_left _ _)).ne'

end QSH

end
