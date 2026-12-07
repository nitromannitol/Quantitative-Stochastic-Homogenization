import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Interpolation
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma416Steps
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianBounds

/-!
# Theorem 4.1, Step 2: (4.136) and the large-scale limit of `φ_e ∗ Φ_R`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.1, Step 2, in dimensions `d ≥ 3`, with `s̄ = 2 + ε` and the exponents
`s < s̄² / (2 (s̄ - 1))` of (4.132) (`theorem_4_1_grad_decay`).

* (4.136) (`theorem_4_1_heatAverage_doubling`):
  `|φ_e ∗ Φ_{2R}(x) - φ_e ∗ Φ_R(x)| ≤ O_s(C R^{1 - d/s̄})` for `R ≥ 1`. By the semigroup property
  `Φ_{2R} = Φ_R ∗ Φ_{√3 R}` (`heatSmooth_add_eq_integral`) and `∫ Φ_{√3R} = 1`, the difference is
  `∫ Φ_{x,√3R}(w) (φ_e ∗ Φ_R(w) - φ_e ∗ Φ_R(x)) dw`; (4.133) bounds the integrand by
  `|w - x| ∫₀¹ |∇φ_e ∗ Φ_R(tw + (1-t)x)| dt`, and Lemma A.4, first in `t` and then over the
  Gaussian in `w`, with (4.132) and the first moment `∫ Φ_{x,ρ}(w)|w - x| dw ≤ 2^{d/2+1} ρ`,
  gives the bound.
* The large-scale limit (`theorem_4_1_largeScaleLimit`): since `d/s̄ > 1`, the dyadic differences
  are summable (Lemma A.4 for series, `osBound_tsum_nat`), so almost surely
  `(φ_e)_∞ := lim_n (φ_e ∗ Φ_{2^n})(0)` exists (`Corrector.largeScaleLimit`), and
  `|(φ_e)_∞ - (φ_e ∗ Φ_{2^m})(x)| ≤ O_s(C 2^{m(1 - d/s̄)})`. For every centre `x`, almost surely
  `(φ_e ∗ Φ_{2^n})(x) → (φ_e)_∞` as well: by (4.133) and (4.132) the difference of the two
  centres is at most `|x| Zₙ` with `Zₙ ≤ O_1(C 2^{-nd/s̄})` summable.

The potential `φ_e(a)` is determined by `∇φ_e(a)` only up to an additive constant, which need not
depend measurably on `a`; so `(φ_e)_∞` need not be measurable, while
`(φ_e)_∞ - (φ_e ∗ Φ_R)(x)` is almost surely measurable (it is a limit of differences of heat
averages, `Corrector.aemeasurable_heatAverage_sub`). The bound is stated for that difference.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The first moment of the Gaussian -/

/-- `|y| e^{-|y|²/(8ρ²)} ≤ 2ρ`, from `e^v ≥ 1 + v`. -/
private theorem mul_exp_neg_sq_le {u ρ : ℝ} (hρ : 0 < ρ) :
    u * Real.exp (-u ^ 2 / (8 * ρ ^ 2)) ≤ 2 * ρ := by
  have h1 := Real.add_one_le_exp (u ^ 2 / (8 * ρ ^ 2))
  have h2 : u ≤ 2 * ρ * (u ^ 2 / (8 * ρ ^ 2) + 1) := by
    have e : 2 * ρ * (u ^ 2 / (8 * ρ ^ 2) + 1) = (u ^ 2 + 8 * ρ ^ 2) / (4 * ρ) := by
      field_simp
      ring
    rw [e, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (u - 2 * ρ), sq_nonneg ρ]
  have h3 : u ≤ 2 * ρ * Real.exp (u ^ 2 / (8 * ρ ^ 2)) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
  calc u * Real.exp (-u ^ 2 / (8 * ρ ^ 2))
      ≤ 2 * ρ * Real.exp (u ^ 2 / (8 * ρ ^ 2)) * Real.exp (-u ^ 2 / (8 * ρ ^ 2)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = 2 * ρ := by rw [mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero,
          mul_one]

/-- **The first moment of the Gaussian**: `w ↦ Φ_{x,ρ}(w) |w - x|` is integrable and
`∫ Φ_{x,ρ}(w) |w - x| dw ≤ 2^{d/2+1} ρ`. -/
theorem integrable_heatKernel_mul_euclideanNorm_sub (x : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun w => heatKernel x ρ w * euclideanNorm (w - x)) ∧
      ∫ w, heatKernel x ρ w * euclideanNorm (w - x) ≤ 2 * (2 : ℝ) ^ ((d : ℝ) / 2) * ρ := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hs2 : 0 < Real.sqrt 2 * ρ := by positivity
  have hpt : ∀ w, heatKernel x ρ w * euclideanNorm (w - x) ≤
      2 * (2 : ℝ) ^ ((d : ℝ) / 2) * ρ * heatKernel x (Real.sqrt 2 * ρ) w := by
    intro w
    simp only [heatKernel]
    rw [euclideanHeatKernel_eq_two_mul hρ2, show (Real.sqrt 2 * ρ) ^ 2 = 2 * ρ ^ 2 by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)],
      euclideanSq_eq_euclideanNorm_sq]
    have hk := euclideanHeatKernel_nonneg (d := d) (by positivity : (0 : ℝ) ≤ 2 * ρ ^ 2) (w - x)
    have key := mul_exp_neg_sq_le (u := euclideanNorm (w - x)) hρ
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
    calc (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-euclideanNorm (w - x) ^ 2 / (8 * ρ ^ 2)) *
          euclideanHeatKernel (2 * ρ ^ 2) (w - x) * euclideanNorm (w - x)
        = (2 : ℝ) ^ ((d : ℝ) / 2) * (euclideanNorm (w - x) *
            Real.exp (-euclideanNorm (w - x) ^ 2 / (8 * ρ ^ 2))) *
            euclideanHeatKernel (2 * ρ ^ 2) (w - x) := by ring
      _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * ρ) * euclideanHeatKernel (2 * ρ ^ 2) (w - x) := by
        gcongr
      _ = _ := by ring
  have hm : AEStronglyMeasurable (fun w => heatKernel x ρ w * euclideanNorm (w - x)) volume :=
    ((measurable_heatKernel x ρ).mul
      (measurable_euclideanNorm.comp (measurable_id.sub measurable_const))).aestronglyMeasurable
  have hnn : ∀ w, 0 ≤ heatKernel x ρ w * euclideanNorm (w - x) := fun w =>
    mul_nonneg (heatKernel_nonneg _ _ _) (euclideanNorm_nonneg _)
  have hdom := (integrable_heatKernel x hs2).const_mul (2 * (2 : ℝ) ^ ((d : ℝ) / 2) * ρ)
  have hint : Integrable (fun w => heatKernel x ρ w * euclideanNorm (w - x)) :=
    hdom.mono' hm (Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn w)]
      exact hpt w)
  refine ⟨hint, ?_⟩
  calc ∫ w, heatKernel x ρ w * euclideanNorm (w - x)
      ≤ ∫ w, 2 * (2 : ℝ) ^ ((d : ℝ) / 2) * ρ * heatKernel x (Real.sqrt 2 * ρ) w :=
        integral_mono_of_nonneg (Eventually.of_forall hnn) hdom (Eventually.of_forall hpt)
    _ = 2 * (2 : ℝ) ^ ((d : ℝ) / 2) * ρ := by
        rw [integral_const_mul, integral_heatKernel x hs2, mul_one]

/-! ## The segment average of (4.133) -/

variable {P : Measure (CoefficientField d Λ)} {e : Vec d}

/-- The right side of (4.133) without the factor `|w - x|`:
`∫₀¹ |∇φ_e ∗ Φ_R(tw + (1 - t)x)| dt`. -/
def Corrector.segmentGrad (φ : Corrector P e) (R : ℝ) (x w : Vec d)
    (a : CoefficientField d Λ) : ℝ :=
  ∫ t in (0 : ℝ)..1, euclideanNorm (∫ z, heatKernel (t • w + (1 - t) • x) R z • φ.grad a z)

theorem Corrector.segmentGrad_nonneg (φ : Corrector P e) (R : ℝ) (x w : Vec d)
    (a : CoefficientField d Λ) : 0 ≤ φ.segmentGrad R x w a :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ => euclideanNorm_nonneg _

/-! ### Measurability and Lemma A.4 for a jointly measurable family of fields -/

section Family

variable {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Vec d → Vec d}

/-- `(ω, z) ↦ ∫ Φ_{z,R} G(ω)` is jointly measurable. -/
theorem measurable_integral_heatKernel_smul_family
    (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) (R : ℝ) :
    Measurable fun q : Ω × Vec d => ∫ z, heatKernel q.2 R z • G q.1 z := by
  have h : StronglyMeasurable fun p : (Ω × Vec d) × Vec d =>
      heatKernel p.1.2 R p.2 • G p.1.1 p.2 :=
    (((continuous_heatKernel_uncurry R).measurable.comp
      (measurable_fst.snd.prodMk measurable_snd)).smul
      (hG.comp (measurable_fst.fst.prodMk measurable_snd))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

/-- `((w, ω), t) ↦ |∫ Φ_{tw + (1-t)x, R} G(ω)|` is jointly measurable. -/
theorem measurable_segment_family (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) (R : ℝ)
    (x : Vec d) :
    Measurable fun q : (Vec d × Ω) × ℝ =>
      euclideanNorm (∫ z, heatKernel (q.2 • q.1.1 + (1 - q.2) • x) R z • G q.1.2 z) := by
  have hpair : Measurable fun q : (Vec d × Ω) × ℝ =>
      ((q.1.2, q.2 • q.1.1 + (1 - q.2) • x) : Ω × Vec d) := by
    fun_prop
  have h := (measurable_integral_heatKernel_smul_family hG R).comp hpair
  exact measurable_euclideanNorm.comp h

/-- `(w, ω) ↦ ∫₀¹ |∫ Φ_{tw + (1-t)x, R} G(ω)| dt` is jointly measurable. -/
theorem measurable_segmentIntegral_family (hG : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (R : ℝ) (x : Vec d) :
    Measurable fun p : Vec d × Ω => ∫ t in (0 : ℝ)..1,
      euclideanNorm (∫ z, heatKernel (t • p.1 + (1 - t) • x) R z • G p.2 z) := by
  have h := ((measurable_segment_family hG R x).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Set.Ioc (0 : ℝ) 1))).measurable
  have e : (fun p : Vec d × Ω => ∫ t in (0 : ℝ)..1,
      euclideanNorm (∫ z, heatKernel (t • p.1 + (1 - t) • x) R z • G p.2 z)) =
      fun p : Vec d × Ω => ∫ t in Set.Ioc (0 : ℝ) 1,
        euclideanNorm (∫ z, heatKernel (t • p.1 + (1 - t) • x) R z • G p.2 z) :=
    funext fun p => intervalIntegral.integral_of_le zero_le_one
  rw [e]
  exact h

/-- `w ↦ W(w) ∫₀¹ |∫ Φ_{tw + (1-t)x, R} G(ω)| dt`, jointly measurable in `(w, ω)`. -/
theorem measurable_weighted_segmentIntegral_family
    (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) (R : ℝ) (x : Vec d) {W : Vec d → ℝ}
    (hW : Measurable W) :
    Measurable (Function.uncurry fun (w : Vec d) (ω : Ω) => W w * ∫ t in (0 : ℝ)..1,
      euclideanNorm (∫ z, heatKernel (t • w + (1 - t) • x) R z • G ω z)) :=
  (hW.comp measurable_fst).mul (measurable_segmentIntegral_family hG R x)

/-- For fixed `ω`, `w ↦ ∫₀¹ |∫ Φ_{tw + (1-t)x, R} G(ω)| dt` is measurable. -/
theorem measurable_segmentIntegral_family_left
    (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) (R : ℝ) (x : Vec d) (ω : Ω) :
    Measurable fun w : Vec d => ∫ t in (0 : ℝ)..1,
      euclideanNorm (∫ z, heatKernel (t • w + (1 - t) • x) R z • G ω z) := by
  have h : Measurable (Function.uncurry fun (w : Vec d) (ω : Ω) => ∫ t in (0 : ℝ)..1,
      euclideanNorm (∫ z, heatKernel (t • w + (1 - t) • x) R z • G ω z)) :=
    measurable_segmentIntegral_family hG R x
  exact h.of_uncurry_right

/-- **Lemma A.4 on the segment**: if `|∫ Φ_{z,R} G| ≤ O_s(c)` at every centre `z`, with `s ≥ 1`,
then `∫₀¹ |∫ Φ_{tw + (1-t)x, R} G| dt ≤ O_s(c)`. -/
theorem osBound_segmentIntegral_family {Q : Measure Ω} [SFinite Q]
    (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) {R s c : ℝ} (hs : 1 ≤ s)
    (hb : ∀ z, OsBound Q (fun ω => euclideanNorm (∫ y, heatKernel z R y • G ω y)) s c)
    (x w : Vec d) :
    OsBound Q (fun ω => ∫ t in (0 : ℝ)..1,
      euclideanNorm (∫ z, heatKernel (t • w + (1 - t) • x) R z • G ω z)) s c := by
  have hc : 0 < c := (hb 0).scale_pos
  have hpair : Measurable fun q : ℝ × Ω =>
      ((q.2, q.1 • w + (1 - q.1) • x) : Ω × Vec d) := by
    fun_prop
  have hXm' := (measurable_integral_heatKernel_smul_family hG R).comp hpair
  have hXm : Measurable fun q : ℝ × Ω =>
      euclideanNorm (∫ z, heatKernel (q.1 • w + (1 - q.1) • x) R z • G q.2 z) :=
    measurable_euclideanNorm.comp hXm'
  have hvol : ∫ _ in Set.Ioc (0 : ℝ) 1, c = c := by simp
  obtain ⟨-, h⟩ := osBound_integral (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
    (X := fun (t : ℝ) (ω : Ω) =>
      euclideanNorm (∫ z, heatKernel (t • w + (1 - t) • x) R z • G ω z))
    (θ := fun _ => c) hs hXm (fun _ _ => euclideanNorm_nonneg _) measurable_const
    (integrable_const c) (by rw [hvol]; exact hc) (fun t => hb _)
  rw [hvol] at h
  have e : (fun ω => ∫ t in (0 : ℝ)..1,
      euclideanNorm (∫ z, heatKernel (t • w + (1 - t) • x) R z • G ω z)) =
      fun ω => ∫ t in Set.Ioc (0 : ℝ) 1,
        euclideanNorm (∫ z, heatKernel (t • w + (1 - t) • x) R z • G ω z) :=
    funext fun ω => intervalIntegral.integral_of_le zero_le_one
  rw [e]
  exact h

end Family

/-- `(w, a) ↦ ∫₀¹ |∇φ_e(a) ∗ Φ_R(tw + (1 - t)x)| dt` is jointly measurable. -/
theorem Corrector.measurable_segmentGrad (φ : Corrector P e) (R : ℝ) (x : Vec d) :
    Measurable (fun p : Vec d × CoefficientField d Λ => φ.segmentGrad R x p.1 p.2) :=
  measurable_segmentIntegral_family φ.measurable_grad R x

/-- **Lemma A.4 on the segment** for the corrector: if `|∫ Φ_{z,R} ∇φ_e| ≤ O_s(c)` at every
centre `z`, with `s ≥ 1`, then `∫₀¹ |∇φ_e ∗ Φ_R(tw + (1 - t)x)| dt ≤ O_s(c)`. -/
theorem Corrector.osBound_segmentGrad [IsProbabilityMeasure P] (φ : Corrector P e) {R s c : ℝ}
    (hs : 1 ≤ s)
    (hG : ∀ z, OsBound P (fun a => euclideanNorm (∫ y, heatKernel z R y • φ.grad a y)) s c)
    (x w : Vec d) : OsBound P (φ.segmentGrad R x w) s c :=
  osBound_segmentIntegral_family φ.measurable_grad hs hG x w

/-! ## (4.136) -/

/-- **The semigroup step of (4.136)**: for a potential `f` with the heat calculus, `R > 0` and a
centre `x`, `Φ_{2R} = Φ_R ∗ Φ_{√3R}` and (4.133) give
`|f ∗ Φ_{2R}(x) - f ∗ Φ_R(x)| ≤ ∫ Φ_{x,√3R}(w) |w - x| ∫₀¹ |∇f ∗ Φ_R(tw + (1-t)x)| dt dw`
whenever the right side is integrable. -/
theorem HeatCalculusData.abs_heatAverage_two_mul_sub_le {f : Vec d → ℝ} {g : Vec d → Vec d}
    (H : HeatCalculusData f g) {R : ℝ} (hR : 0 < R) (x : Vec d)
    (hi : Integrable (fun w => heatKernel x (Real.sqrt 3 * R) w * (euclideanNorm (w - x) *
      ∫ t in (0 : ℝ)..1, euclideanNorm (∫ z, heatKernel (t • w + (1 - t) • x) R z • g z)))) :
    |(∫ z, heatKernel x (2 * R) z * f z) - ∫ z, heatKernel x R z * f z| ≤
      ∫ w, heatKernel x (Real.sqrt 3 * R) w * (euclideanNorm (w - x) *
        ∫ t in (0 : ℝ)..1, euclideanNorm (∫ z, heatKernel (t • w + (1 - t) • x) R z • g z)) := by
  have hρ : 0 < Real.sqrt 3 * R := by positivity
  have h3 : 0 < (Real.sqrt 3 * R) ^ 2 := by positivity
  have hR2 : 0 < R ^ 2 := by positivity
  obtain ⟨hint, hsg⟩ := heatSmooth_add_eq_integral H.aestronglyMeasurable
    (fun s hs x => H.integrable_abs hs x) h3 hR2 x
  have e2 : (Real.sqrt 3 * R) ^ 2 + R ^ 2 = (2 * R) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  rw [e2] at hsg
  have hK : ∀ w, euclideanHeatKernel ((Real.sqrt 3 * R) ^ 2) (x - w) =
      heatKernel x (Real.sqrt 3 * R) w := by
    intro w
    simp only [heatKernel]
    rw [← euclideanHeatKernel_neg, neg_sub]
  simp only [hK] at hint hsg
  have hKi := integrable_heatKernel x hρ
  rw [integral_heatKernel_mul_eq_heatSmooth x (2 * R) f,
    integral_heatKernel_mul_eq_heatSmooth x R f, hsg]
  have hsplit : (∫ w, heatKernel x (Real.sqrt 3 * R) w * heatSmooth (R ^ 2) f w) -
      heatSmooth (R ^ 2) f x = ∫ w, heatKernel x (Real.sqrt 3 * R) w *
        (heatSmooth (R ^ 2) f w - heatSmooth (R ^ 2) f x) := by
    simp only [mul_sub]
    rw [integral_sub hint (hKi.mul_const _), integral_mul_const, integral_heatKernel x hρ,
      one_mul]
  rw [hsplit]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun w => abs_nonneg _) hi (Eventually.of_forall fun w => ?_))
  dsimp only
  rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (heatKernel_nonneg _ _ _)
  have h := H.abs_heatAverage_sub_le hR x w
  simpa only [integral_heatKernel_mul_eq_heatSmooth] using h

/-- **(4.136) from (4.132)**: if, for a given `ε > 0`, (4.132) holds with `s̄ = 2 + ε` for every
`s ∈ (0, s̄² / (2 (s̄ - 1)))`, then for every such `s` there is `C` with
`|φ_e ∗ Φ_{2R}(x) - φ_e ∗ Φ_R(x)| ≤ O_s(C R^{1 - d/s̄})` for every admissible law, `e ∈ B₁`,
corrector `φ_e`, centre `x` and `R ≥ 1`. Lemma A.4 is applied at the exponent `max s 1`. -/
theorem heatAverage_doubling_of_grad_decay (hΛ : 1 < Λ) {ε : ℝ} (hε : 0 < ε)
    (hdec : ∀ s : ℝ, 0 < s → s < (2 + ε) ^ 2 / (2 * (2 + ε - 1)) →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ (φ : Corrector P e) (x : Vec d) (r : ℝ), 1 ≤ r →
        OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • φ.grad a y)) s
          (C * r ^ (-(d : ℝ) / (2 + ε))))
    {s : ℝ} (hs : 0 < s) (hss : s < (2 + ε) ^ 2 / (2 * (2 + ε - 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ (φ : Corrector P e) (x : Vec d) (R : ℝ), 1 ≤ R →
        AEOsBound P (fun a => |(∫ y, heatKernel x (2 * R) y * φ.potential a y) -
          ∫ y, heatKernel x R y * φ.potential a y|) s (C * R ^ (1 - (d : ℝ) / (2 + ε))) := by
  have h1 : 1 < (2 + ε) ^ 2 / (2 * (2 + ε - 1)) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  obtain ⟨C₁, hC₁, hG⟩ := hdec (max s 1) (lt_max_of_lt_right one_pos) (max_lt hss h1)
  have hs'1 : 1 ≤ max s 1 := le_max_right _ _
  have he1 : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  set M : ℝ := 4 * (2 : ℝ) ^ ((d : ℝ) / 2) + 1 with hM
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * (M * C₁),
    mul_pos (Real.rpow_pos_of_pos he1 _) (mul_pos hM0 hC₁), fun P hP e he φ x R hR => ?_⟩
  have := hP.1
  have hR0 : 0 < R := by linarith
  set c : ℝ := C₁ * R ^ (-(d : ℝ) / (2 + ε)) with hcdef
  have hc : 0 < c := mul_pos hC₁ (Real.rpow_pos_of_pos hR0 _)
  have hGz : ∀ z, OsBound P (fun a => euclideanNorm (∫ y, heatKernel z R y • φ.grad a y))
      (max s 1) c := fun z => hG P hP e he φ z R hR
  set ρ : ℝ := Real.sqrt 3 * R with hρdef
  have hρ : 0 < ρ := by positivity
  have hρR : ρ ≤ 2 * R := by
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    have h0 := Real.sqrt_nonneg 3
    have : Real.sqrt 3 ≤ 2 := by nlinarith
    rw [hρdef]
    nlinarith
  -- Lemma A.4 over the Gaussian `Φ_{x,√3R}`.
  set X : Vec d → CoefficientField d Λ → ℝ := fun w a =>
    heatKernel x ρ w * (euclideanNorm (w - x) + 1) * φ.segmentGrad R x w a with hXdef
  set θ : Vec d → ℝ := fun w => heatKernel x ρ w * (euclideanNorm (w - x) + 1) * c with hθdef
  have hwm : Measurable fun w : Vec d => heatKernel x ρ w * (euclideanNorm (w - x) + 1) :=
    (measurable_heatKernel x ρ).mul
      ((measurable_euclideanNorm.comp (measurable_id.sub measurable_const)).add measurable_const)
  have hXm : Measurable (Function.uncurry X) :=
    measurable_weighted_segmentIntegral_family φ.measurable_grad R x hwm
  have hw0 : ∀ w, 0 < heatKernel x ρ w * (euclideanNorm (w - x) + 1) := fun w =>
    mul_pos (heatKernel_pos x hρ w) (by linarith [euclideanNorm_nonneg (w - x)])
  have hX0 : ∀ w a, 0 ≤ X w a := fun w a =>
    mul_nonneg (hw0 w).le (φ.segmentGrad_nonneg R x w a)
  obtain ⟨hmom, hmomle⟩ := integrable_heatKernel_mul_euclideanNorm_sub (d := d) x hρ
  have hKi := integrable_heatKernel x hρ
  have hθeq : θ = fun w => heatKernel x ρ w * euclideanNorm (w - x) * c + heatKernel x ρ w * c :=
    funext fun w => by simp only [hθdef]; ring
  have hθi : Integrable θ := by
    rw [hθeq]
    exact (hmom.mul_const c).add (hKi.mul_const c)
  have hθint : ∫ w, θ w = (∫ w, heatKernel x ρ w * euclideanNorm (w - x)) * c + c := by
    rw [hθeq, integral_add (hmom.mul_const c) (hKi.mul_const c), integral_mul_const,
      integral_mul_const, integral_heatKernel x hρ, one_mul]
  have hmom0 : 0 ≤ ∫ w, heatKernel x ρ w * euclideanNorm (w - x) :=
    integral_nonneg fun w => mul_nonneg (heatKernel_nonneg _ _ _) (euclideanNorm_nonneg _)
  have hθpos : 0 < ∫ w, θ w := by
    rw [hθint]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hmom0 hc.le) hc
  have hXos : ∀ w, OsBound P (X w) (max s 1) (θ w) := fun w =>
    (φ.osBound_segmentGrad hs'1 hGz x w).const_mul (hw0 w)
  obtain ⟨hint, hO⟩ := osBound_integral hs'1 hXm hX0 (hwm.mul_const c) hθi hθpos hXos
  -- The scale.
  have hθle : ∫ w, θ w ≤ M * C₁ * R ^ (1 - (d : ℝ) / (2 + ε)) := by
    rw [hθint]
    have hpow : R ^ (1 - (d : ℝ) / (2 + ε)) = R * R ^ (-(d : ℝ) / (2 + ε)) := by
      rw [show 1 - (d : ℝ) / (2 + ε) = 1 + -(d : ℝ) / (2 + ε) by ring,
        Real.rpow_add hR0, Real.rpow_one]
    have hm2 : ∫ w, heatKernel x ρ w * euclideanNorm (w - x) ≤
        4 * (2 : ℝ) ^ ((d : ℝ) / 2) * R := by
      have h2d : (0 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hρR h2d]
    rw [hpow]
    have hc' : M * C₁ * (R * R ^ (-(d : ℝ) / (2 + ε))) = M * R * c := by
      rw [hcdef]
      ring
    rw [hc', hM]
    nlinarith [mul_le_mul_of_nonneg_right hm2 hc.le, mul_le_mul_of_nonneg_right hR hc.le]
  have hO' := (hO.mono_scale hθle).mono_exponent hs (le_max_left s 1)
  have hmeas : AEMeasurable (fun a => |(∫ y, heatKernel x (2 * R) y * φ.potential a y) -
      ∫ y, heatKernel x R y * φ.potential a y|) P :=
    continuous_abs.measurable.comp_aemeasurable
      (φ.aemeasurable_heatAverage_sub hΛ.le x x (by positivity) hR0)
  refine ((hO'.aeOsBound_of_ae_eq (EventuallyEq.refl _ _)).of_le_ae hmeas ?_).mono_scale
    (le_of_eq (by ring))
  filter_upwards [φ.ae_heatCalculusData hΛ.le, hint] with a H hia
  have hsm : Measurable fun w => φ.segmentGrad R x w a :=
    measurable_segmentIntegral_family_left φ.measurable_grad R x a
  have hi : Integrable (fun w => heatKernel x ρ w * (euclideanNorm (w - x) *
      φ.segmentGrad R x w a)) := by
    refine hia.mono' (((measurable_heatKernel x ρ).mul
      ((measurable_euclideanNorm.comp (measurable_id.sub measurable_const)).mul
        hsm)).aestronglyMeasurable) (Eventually.of_forall fun w => ?_)
    have hk := heatKernel_nonneg x ρ w
    have hn := euclideanNorm_nonneg (w - x)
    have hg := φ.segmentGrad_nonneg R x w a
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (mul_nonneg hn hg))]
    simp only [hXdef]
    nlinarith [mul_nonneg hk hg]
  refine (H.abs_heatAverage_two_mul_sub_le hR0 x hi).trans
    (integral_mono_of_nonneg (Eventually.of_forall fun w => ?_) hia
      (Eventually.of_forall fun w => ?_))
  · exact mul_nonneg (heatKernel_nonneg _ _ _)
      (mul_nonneg (euclideanNorm_nonneg _) (φ.segmentGrad_nonneg R x w a))
  · have hk := heatKernel_nonneg x ρ w
    have hn := euclideanNorm_nonneg (w - x)
    have hg := φ.segmentGrad_nonneg R x w a
    show heatKernel x ρ w * (euclideanNorm (w - x) * φ.segmentGrad R x w a) ≤
      heatKernel x ρ w * (euclideanNorm (w - x) + 1) * φ.segmentGrad R x w a
    nlinarith [mul_nonneg hk hg]

/-- **(4.136)** (Theorem 4.1, Step 2, `d ≥ 3`): there is `ε ∈ (0, ½)` such that, with
`s̄ = 2 + ε`, for every `s ∈ (0, s̄² / (2 (s̄ - 1)))` there is `C(s, d, Λ)` with
`|φ_e ∗ Φ_{2R}(x) - φ_e ∗ Φ_R(x)| ≤ O_s(C R^{1 - d/s̄})` for every admissible law, every
`e ∈ B₁`, every first-order corrector `φ_e`, every centre `x` and every `R ≥ 1`. From (4.132)
(`theorem_4_1_grad_decay`), (4.133), the semigroup property and Lemma A.4. -/
theorem theorem_4_1_heatAverage_doubling (hd : 3 ≤ d) (hΛ : 1 < Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < (2 + ε) ^ 2 / (2 * (2 + ε - 1)) →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ (φ : Corrector P e) (x : Vec d) (R : ℝ), 1 ≤ R →
        AEOsBound P (fun a => |(∫ y, heatKernel x (2 * R) y * φ.potential a y) -
          ∫ y, heatKernel x R y * φ.potential a y|) s (C * R ^ (1 - (d : ℝ) / (2 + ε))) := by
  obtain ⟨ε, hε, hε2, hdec⟩ := theorem_4_1_grad_decay hd hΛ
  exact ⟨ε, hε, hε2, fun s hs hss => heatAverage_doubling_of_grad_decay hΛ hε hdec hs hss⟩

/-! ## The large-scale limit -/

/-- `(φ_e)_∞(a) := lim_n (φ_e(a) ∗ Φ_{2^n})(0)`, as `limUnder`; in `d ≥ 3` the limit exists
almost surely (`theorem_4_1_largeScaleLimit`). -/
def Corrector.largeScaleLimit (φ : Corrector P e) (a : CoefficientField d Λ) : ℝ :=
  limUnder atTop fun n : ℕ => ∫ y, heatKernel 0 ((2 : ℝ) ^ n) y * φ.potential a y

private theorem summable_two_pow_rpow {κ : ℝ} (hκ : κ < 0) (c : ℝ) :
    Summable fun n : ℕ => c * ((2 : ℝ) ^ n) ^ κ := by
  simp only [two_pow_rpow]
  exact (summable_geometric_of_lt_one (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hκ)).mul_left c

/-- **The dyadic tails** (Lemma A.4 for series): if
`|φ_e ∗ Φ_{2R}(z) - φ_e ∗ Φ_R(z)| ≤ O_s(C R^κ)` for `R ≥ 1` with `κ < 0`, then almost surely
the dyadic differences `|φ_e ∗ Φ_{2^{n+1}}(z) - φ_e ∗ Φ_{2^n}(z)|` are summable, and each tail
`∑_{k ≥ m}` is at most a random variable `T ≤ O_s(C_s C 2^{mκ} (1 - 2^κ)⁻¹)`. -/
theorem Corrector.dyadic_tail [IsProbabilityMeasure P] (φ : Corrector P e) {z : Vec d}
    {s C κ : ℝ} (hκ : κ < 0)
    (hB : ∀ R : ℝ, 1 ≤ R → AEOsBound P (fun a => |(∫ y, heatKernel z (2 * R) y *
      φ.potential a y) - ∫ y, heatKernel z R y * φ.potential a y|) s (C * R ^ κ)) :
    (∀ᵐ a ∂P, Summable fun n : ℕ => |(∫ y, heatKernel z ((2 : ℝ) ^ (n + 1)) y *
      φ.potential a y) - ∫ y, heatKernel z ((2 : ℝ) ^ n) y * φ.potential a y|) ∧
    ∀ m : ℕ, ∃ T : CoefficientField d Λ → ℝ,
      OsBound P T s (averageConstant s * (C * ((2 : ℝ) ^ m) ^ κ * (1 - (2 : ℝ) ^ κ)⁻¹)) ∧
      ∀ᵐ a ∂P, ∑' k : ℕ, |(∫ y, heatKernel z ((2 : ℝ) ^ (m + k + 1)) y * φ.potential a y) -
        ∫ y, heatKernel z ((2 : ℝ) ^ (m + k)) y * φ.potential a y| ≤ T a := by
  set D : ℕ → CoefficientField d Λ → ℝ := fun n a =>
    |(∫ y, heatKernel z ((2 : ℝ) ^ (n + 1)) y * φ.potential a y) -
      ∫ y, heatKernel z ((2 : ℝ) ^ n) y * φ.potential a y|
  have hD : ∀ n, AEOsBound P (D n) s (C * ((2 : ℝ) ^ n) ^ κ) := by
    intro n
    have h := hB ((2 : ℝ) ^ n) (one_le_pow₀ one_le_two)
    simp only [← pow_succ'] at h
    exact h
  choose Y hYeq hY using fun n => (hD n).exists_osBound
  have hY' : ∀ n, OsBound P (fun a => max (Y n a) 0) s (C * ((2 : ℝ) ^ n) ^ κ) := fun n =>
    (hY n).of_le_ae ((hY n).1.max measurable_const) ((hYeq n).mono fun a ha => by
      rw [← ha, max_eq_left (abs_nonneg _)])
  have hall : ∀ᵐ a ∂P, ∀ n, D n a = max (Y n a) 0 := ae_all_iff.2 fun n =>
    (hYeq n).mono fun a ha => by rw [← ha, max_eq_left (abs_nonneg _)]
  have hq0 : 0 < (2 : ℝ) ^ κ := by positivity
  have hq1 : (2 : ℝ) ^ κ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hκ
  have htail : ∀ m : ℕ, (∀ᵐ a ∂P, Summable fun k => max (Y (m + k) a) 0) ∧
      OsBound P (fun a => ∑' k, max (Y (m + k) a) 0) s
        (averageConstant s * (C * ((2 : ℝ) ^ m) ^ κ * (1 - (2 : ℝ) ^ κ)⁻¹)) := by
    intro m
    have hθ : ∀ k : ℕ, C * ((2 : ℝ) ^ (m + k)) ^ κ =
        C * ((2 : ℝ) ^ m) ^ κ * ((2 : ℝ) ^ κ) ^ k := by
      intro k
      rw [two_pow_rpow, two_pow_rpow, pow_add]
      ring
    obtain ⟨h1, h2⟩ := osBound_tsum_nat (X := fun k a => max (Y (m + k) a) 0)
      (θ := fun k => C * ((2 : ℝ) ^ (m + k)) ^ κ) (fun _ _ => le_max_right _ _)
      (by simpa only [hθ] using ((summable_geometric_of_lt_one hq0.le hq1).mul_left
        (C * ((2 : ℝ) ^ m) ^ κ))) (fun k => hY' (m + k))
    refine ⟨h1, ?_⟩
    have hsum : ∑' k : ℕ, C * ((2 : ℝ) ^ (m + k)) ^ κ =
        C * ((2 : ℝ) ^ m) ^ κ * (1 - (2 : ℝ) ^ κ)⁻¹ := by
      simp only [hθ]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
    rw [hsum] at h2
    exact h2
  refine ⟨?_, fun m => ⟨_, (htail m).2, ?_⟩⟩
  · filter_upwards [hall, (htail 0).1] with a ha hs0
    simp only [zero_add] at hs0
    refine hs0.congr fun n => ?_
    exact (ha n).symm
  · filter_upwards [hall] with a ha
    refine le_of_eq (tsum_congr fun k => ?_)
    exact ha (m + k)

/-- **The large-scale limit of `φ_e ∗ Φ_R`** (Theorem 4.1, Step 2, `d ≥ 3`): there is
`ε ∈ (0, ½)` such that, with `s̄ = 2 + ε`, for every `s ∈ (0, s̄² / (2 (s̄ - 1)))` there is
`C(s, d, Λ)` such that for every admissible law, every `e ∈ B₁`, every first-order corrector
`φ_e` and every centre `x`: almost surely `(φ_e ∗ Φ_{2^n})(x) → (φ_e)_∞` (the limit
`Corrector.largeScaleLimit`, taken at the centre `0`, so the same limit at every centre), and
`|(φ_e)_∞ - (φ_e ∗ Φ_R)(x)| ≤ O_s(C R^{1 - d/s̄})` for every dyadic `R = 2^m ≥ 1`. The dyadic
differences are summable by (4.136) and Lemma A.4 for series since `d/s̄ > 1`; the centres are
compared by (4.133) and (4.132). -/
theorem theorem_4_1_largeScaleLimit (hd : 3 ≤ d) (hΛ : 1 < Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < (2 + ε) ^ 2 / (2 * (2 + ε - 1)) →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ (φ : Corrector P e) (x : Vec d),
        (∀ᵐ a ∂P, Tendsto (fun n : ℕ => ∫ y, heatKernel x ((2 : ℝ) ^ n) y * φ.potential a y)
          atTop (𝓝 (φ.largeScaleLimit a))) ∧
        ∀ m : ℕ, AEOsBound P (fun a => |φ.largeScaleLimit a -
          ∫ y, heatKernel x ((2 : ℝ) ^ m) y * φ.potential a y|) s
          (C * ((2 : ℝ) ^ m) ^ (1 - (d : ℝ) / (2 + ε))) := by
  obtain ⟨ε, hε, hε2, hdec⟩ := theorem_4_1_grad_decay hd hΛ
  refine ⟨ε, hε, hε2, fun s hs hss => ?_⟩
  obtain ⟨Cb, hCb, hB⟩ := heatAverage_doubling_of_grad_decay hΛ hε hdec hs hss
  have h1 : 1 < (2 + ε) ^ 2 / (2 * (2 + ε - 1)) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  obtain ⟨C₁, hC₁, hG1⟩ := hdec 1 one_pos h1
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hκ : 1 - (d : ℝ) / (2 + ε) < 0 := by
    rw [sub_neg, one_lt_div (by linarith)]
    linarith
  have hκ' : -(d : ℝ) / (2 + ε) < 0 := by
    rw [neg_div, neg_lt_zero]
    exact div_pos (by linarith) (by linarith)
  have hq1 : (2 : ℝ) ^ (1 - (d : ℝ) / (2 + ε)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hκ
  refine ⟨averageConstant s * Cb * (1 - (2 : ℝ) ^ (1 - (d : ℝ) / (2 + ε)))⁻¹,
    mul_pos (mul_pos (lt_of_lt_of_le one_pos (one_le_averageConstant s)) hCb)
      (inv_pos.2 (sub_pos.2 hq1)), fun P hP e he φ x => ?_⟩
  have := hP.1
  have h2n : ∀ n : ℕ, (0 : ℝ) < (2 : ℝ) ^ n := fun n => by positivity
  obtain ⟨hsumx, htailx⟩ := φ.dyadic_tail hκ (hB P hP e he φ x)
  obtain ⟨hsum0, -⟩ := φ.dyadic_tail hκ (hB P hP e he φ 0)
  -- The centres `x` and `0`: `|x| Zₙ` with `Zₙ` summable.
  have hZ : ∀ n : ℕ, OsBound P (φ.segmentGrad ((2 : ℝ) ^ n) 0 x) 1
      (C₁ * ((2 : ℝ) ^ n) ^ (-(d : ℝ) / (2 + ε))) := fun n =>
    φ.osBound_segmentGrad le_rfl
      (fun z => hG1 P hP e he φ z _ (one_le_pow₀ one_le_two)) 0 x
  obtain ⟨hZsum, -⟩ := osBound_tsum_nat (X := fun n => φ.segmentGrad ((2 : ℝ) ^ n) 0 x)
    (θ := fun n => C₁ * ((2 : ℝ) ^ n) ^ (-(d : ℝ) / (2 + ε)))
    (fun n a => φ.segmentGrad_nonneg _ 0 x a) (summable_two_pow_rpow hκ' C₁) hZ
  -- The limit at the centre `0`.
  have hlim0 : ∀ᵐ a ∂P, Tendsto (fun n : ℕ => ∫ y, heatKernel 0 ((2 : ℝ) ^ n) y *
      φ.potential a y) atTop (𝓝 (φ.largeScaleLimit a)) := by
    filter_upwards [hsum0] with a ha
    obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable
      (f := fun n : ℕ => ∫ y, heatKernel 0 ((2 : ℝ) ^ n) y * φ.potential a y) _
      (fun n => ((Real.dist_eq _ _).trans (abs_sub_comm _ _)).le) ha)
    rwa [Corrector.largeScaleLimit, hℓ.limUnder_eq]
  have hlimx : ∀ᵐ a ∂P, Tendsto (fun n : ℕ => ∫ y, heatKernel x ((2 : ℝ) ^ n) y *
      φ.potential a y) atTop (𝓝 (φ.largeScaleLimit a)) := by
    filter_upwards [hlim0, hZsum, φ.ae_abs_heatAverage_sub_le hΛ.le] with a h0 hz h433
    have hsq : Tendsto (fun n : ℕ => (∫ y, heatKernel x ((2 : ℝ) ^ n) y * φ.potential a y) -
        ∫ y, heatKernel 0 ((2 : ℝ) ^ n) y * φ.potential a y) atTop (𝓝 0) := by
      have hlim : Tendsto (fun n : ℕ => euclideanNorm (x - 0) *
          φ.segmentGrad ((2 : ℝ) ^ n) 0 x a) atTop (𝓝 0) := by
        have h := hz.tendsto_atTop_zero.const_mul (euclideanNorm (x - 0))
        rwa [mul_zero] at h
      refine squeeze_zero_norm (fun n => ?_) hlim
      rw [Real.norm_eq_abs]
      exact h433 _ (h2n n) 0 x
    have h2 := h0.add hsq
    rw [add_zero] at h2
    exact h2.congr fun n => by ring
  refine ⟨hlimx, fun m => ?_⟩
  obtain ⟨T, hT, hTle⟩ := htailx m
  have hmeas : AEMeasurable (fun a => |φ.largeScaleLimit a -
      ∫ y, heatKernel x ((2 : ℝ) ^ m) y * φ.potential a y|) P := by
    refine continuous_abs.measurable.comp_aemeasurable
      (aemeasurable_of_tendsto_metrizable_ae' (fun n =>
        φ.aemeasurable_heatAverage_sub hΛ.le 0 x (h2n n) (h2n m)) ?_)
    filter_upwards [hlim0] with a ha
    exact ha.sub_const _
  refine ((hT.aeOsBound_of_ae_eq (EventuallyEq.refl _ _)).of_le_ae hmeas ?_).mono_scale
    (le_of_eq (by ring))
  filter_upwards [hsumx, hlimx, hTle] with a hs' hl hle
  rw [abs_sub_comm, ← Real.dist_eq]
  exact (dist_le_tsum_of_dist_le_of_tendsto
    (f := fun n : ℕ => ∫ y, heatKernel x ((2 : ℝ) ^ n) y * φ.potential a y) _
    (fun n => ((Real.dist_eq _ _).trans (abs_sub_comm _ _)).le) hs' hl m).trans hle

end QSH
