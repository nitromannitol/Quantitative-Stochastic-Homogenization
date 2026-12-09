import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import PDEFoundation.Measure.ENNRealMomentExhaustion

/-!
# The Marcinkiewicz interpolation theorem (strong-type endpoints)

Library form of the Marcinkiewicz interpolation theorem used in Step 4 of the proof of
Proposition D.2 of Armstrong–Kuusi–Mourrat (AKM.txt 29666-29684, "By the Marcinkiewicz
interpolation theorem (see e.g. [126, Appendix D])"): a sublinear operator which is bounded on
`L^{p₀}` and on `L^{p₁}` is bounded on `L^q` for every `q ∈ (p₀, p₁)`.
The book prints no proof; [126] is Taylor, *Measure Theory and Integration*, whose Appendix D
proves the theorem by the standard route followed here.

The operator `T` sends functions `α → E` to `ℝ≥0∞`-valued functions. It is assumed to be of strong
type `(p₀, p₀)` on `L^{p₀}` and of strong type `(p₁, p₁)` on `L^{p₁}`, and subadditive,
`T (g₀ + g₁) ≤ T g₀ + T g₁` a.e., for `g₀ ∈ L^{p₀}` and `g₁ ∈ L^{p₁}`. No homogeneity is needed.

Proof: for `t > 0` split `f = f 1_{|f| > t} + f 1_{|f| ≤ t}`; the first piece lies in `L^{p₀}`, the
second in `L^{p₁}`. Chebyshev's inequality at each endpoint bounds `μ {T f > t}`, and the layer-cake
formula together with Tonelli's theorem gives
`∫ (T f)^q ≤ q ((2 C₀)^{p₀}/(q - p₀) + (2 C₁)^{p₁}/(p₁ - q)) ∫ |f|^q`
(`lintegral_rpow_le_marcinkiewicz`, `marcinkiewicz_interpolation_strong`).

Mathlib has no interpolation theorem of this kind (no `HasWeakType`/`HasStrongType` API).
The layer-cake formula for an `ℝ≥0∞`-valued function is reduced to the real one by the finite caps
of the elliptic regularity library (`PDE.lintegral_rpow_le_of_cappedENNReal`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Layer-cake inequality for an a.e.-measurable `ℝ≥0∞`-valued function:
`∫ F^q ≤ q ∫_0^∞ μ {F > t} t^{q-1} dt`. -/
theorem lintegral_rpow_le_lintegral_meas_lt_mul (μ : Measure α) {F : α → ℝ≥0∞}
    (hF : AEMeasurable F μ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, F x ^ q ∂μ ≤
      ENNReal.ofReal q *
        ∫⁻ t in Ioi 0, μ {x | ENNReal.ofReal t < F x} * ENNReal.ofReal (t ^ (q - 1)) := by
  set G := hF.mk F
  have hG : Measurable G := hF.measurable_mk
  have hFG : F =ᵐ[μ] G := hF.ae_eq_mk
  have hset : ∀ t : ℝ, μ {x | ENNReal.ofReal t < F x} = μ {x | ENNReal.ofReal t < G x} := by
    intro t
    apply measure_congr
    filter_upwards [hFG] with x hx
    rw [hx]
  simp_rw [hset]
  rw [lintegral_congr_ae (g := fun x => G x ^ q) (hFG.mono fun x hx => by simp only [hx])]
  refine PDE.lintegral_rpow_le_of_cappedENNReal μ G hG hq (fun n => ?_)
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (ae_of_all _ fun x => PDE.cappedENNReal_nonneg _ _)
    (PDE.Measurable.cappedENNReal hG _).aemeasurable hq]
  gcongr ENNReal.ofReal q * ?_
  refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
  gcongr ?_ * _
  exact measure_mono fun y hy => ((PDE.lt_cappedENNReal_iff (le_of_lt ht)).mp hy).1

/-- `∫_0^r t^a dt = r^{a+1}/(a+1)` for `a > -1`, as a lower Lebesgue integral over `(0, ∞)`. -/
theorem lintegral_Ioi_ite_lt_rpow {r a : ℝ} (hr : 0 ≤ r) (ha : -1 < a) :
    ∫⁻ t in Ioi 0, (if t < r then ENNReal.ofReal (t ^ a) else 0) =
      ENNReal.ofReal (a + 1)⁻¹ * ENNReal.ofReal (r ^ (a + 1)) := by
  have hs : 0 < a + 1 := by linarith
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul (Measure.dirac ())
    (f := fun _ : Unit => r) (ae_of_all _ fun _ => hr) aemeasurable_const hs
  have key : ∀ t : ℝ, (Measure.dirac ()) {_x : Unit | t < r} * ENNReal.ofReal (t ^ (a + 1 - 1)) =
      if t < r then ENNReal.ofReal (t ^ a) else 0 := by
    intro t
    split_ifs with htr <;> simp [htr]
  simp only [key, lintegral_const, measure_univ, mul_one] at h
  rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le), inv_mul_cancel₀ hs.ne',
    ENNReal.ofReal_one, one_mul]

/-- `∫_r^∞ t^a dt = r^{a+1}/(-(a+1))` for `a < -1` and `r > 0`, as a lower Lebesgue integral over
`(0, ∞)`. -/
theorem lintegral_Ioi_ite_le_rpow {r a : ℝ} (hr : 0 < r) (ha : a < -1) :
    ∫⁻ t in Ioi 0, (if r ≤ t then ENNReal.ofReal (t ^ a) else 0) =
      ENNReal.ofReal (-(a + 1))⁻¹ * ENNReal.ofReal (r ^ (a + 1)) := by
  have hind : (fun t : ℝ => if r ≤ t then ENNReal.ofReal (t ^ a) else 0) =
      (Ici r).indicator fun t => ENNReal.ofReal (t ^ a) := by
    ext t
    simp [Set.indicator_apply]
  rw [hind, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    inter_eq_left.2 (Ici_subset_Ioi.2 hr),
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt ha hr)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : r < t) =>
        Real.rpow_nonneg (hr.trans ht).le _)),
    integral_Ioi_rpow_of_lt ha hr, ← ENNReal.ofReal_mul (inv_nonneg.2 (by linarith))]
  congr 1
  have : a + 1 ≠ 0 := by linarith
  field_simp

/-- `‖x‖ₑ ^ p = ofReal (‖x‖ ^ p)` for `p ≥ 0`. -/
theorem enorm_rpow_eq_ofReal_norm {E : Type*} [NormedAddCommGroup E] (x : E) {p : ℝ} (hp : 0 ≤ p) :
    ‖x‖ₑ ^ p = ENNReal.ofReal (‖x‖ ^ p) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

/-- `eLpNorm g p ^ p = ∫ ‖g‖ₑ ^ p` for a finite real exponent `p > 0`. -/
theorem eLpNorm_ofReal_rpow_eq {ε : Type*} [TopologicalSpace ε] [ENorm ε] {g : α → ε}
    (hg : AEStronglyMeasurable g μ)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖g x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_eLpNorm' (by simpa using hp) ENNReal.ofReal_ne_top hg,
    ENNReal.toReal_ofReal hp.le, lintegral_rpow_enorm_eq_rpow_eLpNorm' hp]

/-- A piece `1_s f` of `f ∈ L^q` with `|f|^p ≤ c |f|^q` on `s` lies in `L^p`. -/
theorem memLp_indicator_of_rpow_le {E : Type*} [NormedAddCommGroup E] {f : α → E} {q : ℝ}
    (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) μ) {s : Set α} (hs : NullMeasurableSet s μ)
    {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (h : ∀ x ∈ s, ‖f x‖ ^ p ≤ c * ‖f x‖ ^ q) :
    MemLp (s.indicator f) (ENNReal.ofReal p) μ := by
  have hm : AEStronglyMeasurable (s.indicator f) μ := hf.aestronglyMeasurable.indicator₀ hs
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hp)
    ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp.le]
  have hfq : ∫⁻ x, ‖f x‖ₑ ^ q ∂μ < ⊤ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hq)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable).1 hf.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hq.le] at this
  calc ∫⁻ x, ‖s.indicator f x‖ₑ ^ p ∂μ ≤ ∫⁻ x, ENNReal.ofReal c * ‖f x‖ₑ ^ q ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx, enorm_rpow_eq_ofReal_norm _ hp.le,
            enorm_rpow_eq_ofReal_norm _ hq.le, ← ENNReal.ofReal_mul hc]
          exact ENNReal.ofReal_le_ofReal (h x hx)
        · rw [Set.indicator_of_notMem hx, enorm_zero, ENNReal.zero_rpow_of_pos hp]
          exact zero_le
    _ = ENNReal.ofReal c * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfq

/-- Chebyshev's inequality at a strong-type endpoint, multiplied by the layer-cake weight:
`μ {T h ≥ t/2} t^{q-1} ≤ 2^p C^p t^{q-p-1} ∫ |h|^p`. -/
theorem meas_le_mul_rpow_of_strongType {E : Type*} [NormedAddCommGroup E] {S : α → ℝ≥0∞}
    {h : α → E} {p q : ℝ} {C : ℝ≥0∞} {t : ℝ} (ht : 0 < t) (hp : 0 < p)
    (hh : AEStronglyMeasurable h μ)
    (hS : eLpNorm S (ENNReal.ofReal p) μ ≤ C * eLpNorm h (ENNReal.ofReal p) μ) :
    μ {x | ENNReal.ofReal (t / 2) ≤ S x} * ENNReal.ofReal (t ^ (q - 1)) ≤
      ENNReal.ofReal (2 ^ p) * C ^ p *
        (ENNReal.ofReal (t ^ (q - p - 1)) * ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ p) ∂μ) := by
  have hcheb := meas_ge_le_mul_pow_eLpNorm_enorm (μ := μ) (by simpa using hp)
    ENNReal.ofReal_ne_top (f := S) (ε := ENNReal.ofReal (t / 2)) (by simpa using ht)
    (fun h' => absurd h' ENNReal.ofReal_ne_top)
  simp only [enorm_eq_self, ENNReal.toReal_ofReal hp.le] at hcheb
  have hpow : eLpNorm S (ENNReal.ofReal p) μ ^ p ≤
      C ^ p * ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ p) ∂μ := by
    calc eLpNorm S (ENNReal.ofReal p) μ ^ p ≤ (C * eLpNorm h (ENNReal.ofReal p) μ) ^ p :=
          ENNReal.rpow_le_rpow hS hp.le
      _ = C ^ p * eLpNorm h (ENNReal.ofReal p) μ ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp.le
      _ = C ^ p * ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ p) ∂μ := by
        rw [eLpNorm_ofReal_rpow_eq hh hp]
        simp_rw [enorm_rpow_eq_ofReal_norm _ hp.le]
  have hfac : (ENNReal.ofReal (t / 2))⁻¹ ^ p * ENNReal.ofReal (t ^ (q - 1)) =
      ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (t ^ (q - p - 1)) := by
    have ht2 : 0 < t / 2 := by positivity
    rw [← ENNReal.ofReal_inv_of_pos ht2, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [inv_div, Real.div_rpow zero_le_two ht.le, div_eq_mul_inv, mul_assoc,
      ← Real.rpow_neg ht.le, ← Real.rpow_add ht]
    ring_nf
  calc μ {x | ENNReal.ofReal (t / 2) ≤ S x} * ENNReal.ofReal (t ^ (q - 1))
      ≤ ((ENNReal.ofReal (t / 2))⁻¹ ^ p * (C ^ p * ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ p) ∂μ)) *
          ENNReal.ofReal (t ^ (q - 1)) := by
        gcongr
        exact hcheb.trans (by gcongr)
    _ = ((ENNReal.ofReal (t / 2))⁻¹ ^ p * ENNReal.ofReal (t ^ (q - 1))) *
          (C ^ p * ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ p) ∂μ) := by ring
    _ = _ := by rw [hfac]; ring

/-- The constant of the Marcinkiewicz interpolation theorem in integral form,
`q ((2 C₀)^{p₀}/(q - p₀) + (2 C₁)^{p₁}/(p₁ - q))`. -/
def marcinkiewiczConstant (p₀ p₁ q : ℝ) (C₀ C₁ : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal q * (ENNReal.ofReal (2 ^ p₀) * C₀ ^ p₀ * ENNReal.ofReal (q - p₀)⁻¹ +
    ENNReal.ofReal (2 ^ p₁) * C₁ ^ p₁ * ENNReal.ofReal (p₁ - q)⁻¹)

/-- The Marcinkiewicz constant is finite when the endpoint constants are. -/
theorem marcinkiewiczConstant_ne_top {p₀ p₁ q : ℝ} {C₀ C₁ : ℝ≥0∞} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hC₀ : C₀ ≠ ⊤) (hC₁ : C₁ ≠ ⊤) : marcinkiewiczConstant p₀ p₁ q C₀ C₁ ≠ ⊤ := by
  unfold marcinkiewiczConstant
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp₀ hC₀)) ENNReal.ofReal_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hp₁ hC₁)) ENNReal.ofReal_ne_top

/-- **Marcinkiewicz interpolation, integral form.** Let `T` be subadditive on `L^{p₀} + L^{p₁}`
and of strong types `(p₀, p₀)` and `(p₁, p₁)` with constants `C₀`, `C₁`, where `0 < p₀ < p₁`.
Then for `q ∈ (p₀, p₁)` and `f ∈ L^q` with `T f` measurable,
`∫ (T f)^q ≤ q ((2 C₀)^{p₀}/(q - p₀) + (2 C₁)^{p₁}/(p₁ - q)) ∫ |f|^q`. -/
theorem lintegral_rpow_le_marcinkiewicz [SFinite μ] {E : Type*} [NormedAddCommGroup E]
    {T : (α → E) → α → ℝ≥0∞} {p₀ p₁ q : ℝ} {C₀ C₁ : ℝ≥0∞}
    (hp₀ : 0 < p₀) (hp₀q : p₀ < q) (hqp₁ : q < p₁)
    (hT_add : ∀ g₀ g₁ : α → E, MemLp g₀ (ENNReal.ofReal p₀) μ → MemLp g₁ (ENNReal.ofReal p₁) μ →
      T (g₀ + g₁) ≤ᵐ[μ] T g₀ + T g₁)
    (hT₀ : ∀ g : α → E, MemLp g (ENNReal.ofReal p₀) μ →
      eLpNorm (T g) (ENNReal.ofReal p₀) μ ≤ C₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ g : α → E, MemLp g (ENNReal.ofReal p₁) μ →
      eLpNorm (T g) (ENNReal.ofReal p₁) μ ≤ C₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {f : α → E} (hf : MemLp f (ENNReal.ofReal q) μ) (hTf : AEMeasurable (T f) μ) :
    ∫⁻ x, T f x ^ q ∂μ ≤
      marcinkiewiczConstant p₀ p₁ q C₀ C₁ * ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ q) ∂μ := by
  have hq : 0 < q := hp₀.trans hp₀q
  have hp₁ : 0 < p₁ := hq.trans hqp₁
  have hfm := hf.aestronglyMeasurable
  set g := hfm.mk f
  have hg : StronglyMeasurable g := hfm.stronglyMeasurable_mk
  set a : α → ℝ := fun x => ‖g x‖ with ha_def
  have ha : Measurable a := hg.norm.measurable
  have ha0 : ∀ x, 0 ≤ a x := fun x => norm_nonneg _
  have hfa : ∀ᵐ x ∂μ, ‖f x‖ = a x := hfm.ae_eq_mk.mono fun x hx => by simp only [a, g, hx]
  set a₀ : ℝ≥0∞ := ENNReal.ofReal (2 ^ p₀) * C₀ ^ p₀
  set a₁ : ℝ≥0∞ := ENNReal.ofReal (2 ^ p₁) * C₁ ^ p₁
  let F₀ : ℝ → α → ℝ≥0∞ := fun t x =>
    ENNReal.ofReal (a x ^ p₀) * (if t < a x then ENNReal.ofReal (t ^ (q - p₀ - 1)) else 0)
  let F₁ : ℝ → α → ℝ≥0∞ := fun t x =>
    ENNReal.ofReal (a x ^ p₁) * (if a x ≤ t then ENNReal.ofReal (t ^ (q - p₁ - 1)) else 0)
  have hF₀ : Measurable (Function.uncurry F₀) := by
    refine ((ha.comp measurable_snd).pow_const _).ennreal_ofReal.mul ?_
    exact Measurable.ite (measurableSet_lt measurable_fst (ha.comp measurable_snd))
      ((measurable_fst.pow_const _).ennreal_ofReal) measurable_const
  have hF₁ : Measurable (Function.uncurry F₁) := by
    refine ((ha.comp measurable_snd).pow_const _).ennreal_ofReal.mul ?_
    exact Measurable.ite (measurableSet_le (ha.comp measurable_snd) measurable_fst)
      ((measurable_fst.pow_const _).ennreal_ofReal) measurable_const
  -- the distribution estimate, multiplied by the layer-cake weight
  have hclaim : ∀ t ∈ Ioi (0 : ℝ),
      μ {x | ENNReal.ofReal t < T f x} * ENNReal.ofReal (t ^ (q - 1)) ≤
        ∫⁻ x, (a₀ * F₀ t x + a₁ * F₁ t x) ∂μ := by
    intro t ht
    have ht : (0 : ℝ) < t := ht
    set s : Set α := {x | t < ‖f x‖} with hs_def
    have hs : NullMeasurableSet s μ := hfm.norm.aemeasurable.nullMeasurable measurableSet_Ioi
    have hmem₀ : MemLp (s.indicator f) (ENNReal.ofReal p₀) μ := by
      refine memLp_indicator_of_rpow_le hq hf hs hp₀ (Real.rpow_nonneg ht.le (p₀ - q))
        fun x (hx : t < ‖f x‖) => ?_
      calc ‖f x‖ ^ p₀ = ‖f x‖ ^ (p₀ - q + q) := by rw [sub_add_cancel]
        _ = ‖f x‖ ^ (p₀ - q) * ‖f x‖ ^ q :=
          Real.rpow_add' (norm_nonneg _) (by rw [sub_add_cancel]; exact hp₀.ne')
        _ ≤ t ^ (p₀ - q) * ‖f x‖ ^ q := by
          have hz : p₀ - q ≤ 0 := by linarith
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht hx.le hz)
            (Real.rpow_nonneg (norm_nonneg _) _)
    have hmem₁ : MemLp (sᶜ.indicator f) (ENNReal.ofReal p₁) μ := by
      refine memLp_indicator_of_rpow_le hq hf hs.compl hp₁ (Real.rpow_nonneg ht.le (p₁ - q))
        fun x hx => ?_
      have hx : ‖f x‖ ≤ t := not_lt.1 hx
      calc ‖f x‖ ^ p₁ = ‖f x‖ ^ (p₁ - q + q) := by rw [sub_add_cancel]
        _ = ‖f x‖ ^ (p₁ - q) * ‖f x‖ ^ q :=
          Real.rpow_add' (norm_nonneg _) (by rw [sub_add_cancel]; exact hp₁.ne')
        _ ≤ t ^ (p₁ - q) * ‖f x‖ ^ q := by gcongr
    have hsub := hT_add _ _ hmem₀ hmem₁
    rw [Set.indicator_self_add_compl s f] at hsub
    have hmeas : μ {x | ENNReal.ofReal t < T f x} ≤
        μ {x | ENNReal.ofReal (t / 2) ≤ T (s.indicator f) x} +
          μ {x | ENNReal.ofReal (t / 2) ≤ T (sᶜ.indicator f) x} := by
      refine (measure_mono_ae ?_).trans (measure_union_le _ _)
      filter_upwards [hsub] with x hx hxt
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hcon hxt
      have : T f x < ENNReal.ofReal t :=
        calc T f x ≤ T (s.indicator f) x + T (sᶜ.indicator f) x := hx
          _ < ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := ENNReal.add_lt_add hcon.1 hcon.2
          _ = ENNReal.ofReal t := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
      exact absurd hxt (not_lt.2 this.le)
    have h₀ := meas_le_mul_rpow_of_strongType (q := q) ht hp₀ hmem₀.aestronglyMeasurable
      (hT₀ _ hmem₀)
    have h₁ := meas_le_mul_rpow_of_strongType (q := q) ht hp₁ hmem₁.aestronglyMeasurable
      (hT₁ _ hmem₁)
    have hI₀ : ENNReal.ofReal (t ^ (q - p₀ - 1)) *
        ∫⁻ x, ENNReal.ofReal (‖s.indicator f x‖ ^ p₀) ∂μ = ∫⁻ x, F₀ t x ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [hfa] with x hx
      by_cases hxs : x ∈ s
      · have hta : t < a x := by rw [← hx]; exact hxs
        simp only [F₀, Set.indicator_of_mem hxs, hta, ite_true, hx]
        ring
      · have hta : ¬ t < a x := by rw [← hx]; exact hxs
        simp [F₀, Set.indicator_of_notMem hxs, hta, Real.zero_rpow hp₀.ne']
    have hI₁ : ENNReal.ofReal (t ^ (q - p₁ - 1)) *
        ∫⁻ x, ENNReal.ofReal (‖sᶜ.indicator f x‖ ^ p₁) ∂μ = ∫⁻ x, F₁ t x ∂μ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr_ae
      filter_upwards [hfa] with x hx
      by_cases hxs : x ∈ sᶜ
      · have hta : a x ≤ t := by rw [← hx]; exact not_lt.1 hxs
        simp only [F₁, Set.indicator_of_mem hxs, hta, ite_true, hx]
        ring
      · have hta : ¬ a x ≤ t := by
          rw [← hx, not_le]
          simpa [s] using hxs
        simp [F₁, Set.indicator_of_notMem hxs, hta, Real.zero_rpow hp₁.ne']
    calc μ {x | ENNReal.ofReal t < T f x} * ENNReal.ofReal (t ^ (q - 1))
        ≤ (μ {x | ENNReal.ofReal (t / 2) ≤ T (s.indicator f) x} +
            μ {x | ENNReal.ofReal (t / 2) ≤ T (sᶜ.indicator f) x}) *
              ENNReal.ofReal (t ^ (q - 1)) := by gcongr
      _ = μ {x | ENNReal.ofReal (t / 2) ≤ T (s.indicator f) x} * ENNReal.ofReal (t ^ (q - 1)) +
            μ {x | ENNReal.ofReal (t / 2) ≤ T (sᶜ.indicator f) x} *
              ENNReal.ofReal (t ^ (q - 1)) := add_mul _ _ _
      _ ≤ a₀ * (ENNReal.ofReal (t ^ (q - p₀ - 1)) *
              ∫⁻ x, ENNReal.ofReal (‖s.indicator f x‖ ^ p₀) ∂μ) +
            a₁ * (ENNReal.ofReal (t ^ (q - p₁ - 1)) *
              ∫⁻ x, ENNReal.ofReal (‖sᶜ.indicator f x‖ ^ p₁) ∂μ) := add_le_add h₀ h₁
      _ = a₀ * ∫⁻ x, F₀ t x ∂μ + a₁ * ∫⁻ x, F₁ t x ∂μ := by rw [hI₀, hI₁]
      _ = ∫⁻ x, (a₀ * F₀ t x + a₁ * F₁ t x) ∂μ := by
        rw [lintegral_add_left (hF₀.of_uncurry_left.const_mul a₀),
          lintegral_const_mul _ hF₀.of_uncurry_left, lintegral_const_mul _ hF₁.of_uncurry_left]
  -- the integrals in `t`, for fixed `x`
  have hinner : ∀ x, ∫⁻ t in Ioi 0, (a₀ * F₀ t x + a₁ * F₁ t x) =
      (a₀ * ENNReal.ofReal (q - p₀)⁻¹ + a₁ * ENNReal.ofReal (p₁ - q)⁻¹) *
        ENNReal.ofReal (a x ^ q) := by
    intro x
    have hm₀ : Measurable fun t => F₀ t x := hF₀.of_uncurry_right
    have hm₁ : Measurable fun t => F₁ t x := hF₁.of_uncurry_right
    have e₀ : ∫⁻ t in Ioi 0, F₀ t x =
        ENNReal.ofReal (q - p₀)⁻¹ * ENNReal.ofReal (a x ^ q) := by
      simp only [F₀]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_Ioi_ite_lt_rpow (ha0 x) (by linarith : -1 < q - p₀ - 1),
        show q - p₀ - 1 + 1 = q - p₀ by ring, mul_left_comm,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (ha0 x) _),
        ← Real.rpow_add' (ha0 x) (by rw [add_sub_cancel]; exact hq.ne'), add_sub_cancel]
    have e₁ : ∫⁻ t in Ioi 0, F₁ t x =
        ENNReal.ofReal (p₁ - q)⁻¹ * ENNReal.ofReal (a x ^ q) := by
      simp only [F₁]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rcases (ha0 x).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hp₁.ne', Real.zero_rpow hq.ne']
        simp
      rw [lintegral_Ioi_ite_le_rpow hpos (by linarith : q - p₁ - 1 < -1),
        show q - p₁ - 1 + 1 = q - p₁ by ring, neg_sub, mul_left_comm,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (ha0 x) _),
        ← Real.rpow_add' (ha0 x) (by rw [add_sub_cancel]; exact hq.ne'), add_sub_cancel]
    rw [lintegral_add_left (hm₀.const_mul a₀), lintegral_const_mul _ hm₀,
      lintegral_const_mul _ hm₁, e₀, e₁]
    ring
  have hG : Measurable (Function.uncurry fun t x => a₀ * F₀ t x + a₁ * F₁ t x) :=
    (hF₀.const_mul a₀).add (hF₁.const_mul a₁)
  calc ∫⁻ x, T f x ^ q ∂μ
      ≤ ENNReal.ofReal q *
          ∫⁻ t in Ioi 0, μ {x | ENNReal.ofReal t < T f x} * ENNReal.ofReal (t ^ (q - 1)) :=
        lintegral_rpow_le_lintegral_meas_lt_mul μ hTf hq
    _ ≤ ENNReal.ofReal q * ∫⁻ t in Ioi 0, ∫⁻ x, (a₀ * F₀ t x + a₁ * F₁ t x) ∂μ := by
        gcongr ENNReal.ofReal q * ?_
        exact setLIntegral_mono' measurableSet_Ioi hclaim
    _ = ENNReal.ofReal q * ∫⁻ x, (∫⁻ t in Ioi 0, (a₀ * F₀ t x + a₁ * F₁ t x)) ∂μ := by
        rw [lintegral_lintegral_swap hG.aemeasurable]
    _ = ENNReal.ofReal q * ∫⁻ x, (a₀ * ENNReal.ofReal (q - p₀)⁻¹ +
          a₁ * ENNReal.ofReal (p₁ - q)⁻¹) * ENNReal.ofReal (a x ^ q) ∂μ := by
        simp_rw [hinner]
    _ = marcinkiewiczConstant p₀ p₁ q C₀ C₁ * ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ q) ∂μ := by
        rw [lintegral_const_mul _ (ha.pow_const q).ennreal_ofReal,
          lintegral_congr_ae (f := fun x => ENNReal.ofReal (a x ^ q))
            (g := fun x => ENNReal.ofReal (‖f x‖ ^ q))
            (hfa.mono fun x hx => by beta_reduce; rw [hx]),
          marcinkiewiczConstant]
        ring

/-- **Marcinkiewicz interpolation theorem** (strong-type endpoints, subadditive operators).
Let `0 < p₀ < q < p₁`, and let `T`, sending functions `α → E` to `ℝ≥0∞`-valued functions, be
subadditive, `T (g₀ + g₁) ≤ T g₀ + T g₁` a.e. for `g₀ ∈ L^{p₀}` and `g₁ ∈ L^{p₁}`, and bounded on
`L^{p₀}` and on `L^{p₁}`: `‖T g‖_{L^{pᵢ}} ≤ Cᵢ ‖g‖_{L^{pᵢ}}` for `g ∈ L^{pᵢ}`. Then for `f ∈ L^q`
with `T f` measurable, `‖T f‖_{L^q} ≤ K^{1/q} ‖f‖_{L^q}` with
`K = q ((2 C₀)^{p₀}/(q - p₀) + (2 C₁)^{p₁}/(p₁ - q))` (`marcinkiewiczConstant`). -/
theorem marcinkiewicz_interpolation_strong [SFinite μ] {E : Type*} [NormedAddCommGroup E]
    {T : (α → E) → α → ℝ≥0∞} {p₀ p₁ q : ℝ} {C₀ C₁ : ℝ≥0∞}
    (hp₀ : 0 < p₀) (hp₀q : p₀ < q) (hqp₁ : q < p₁)
    (hT_add : ∀ g₀ g₁ : α → E, MemLp g₀ (ENNReal.ofReal p₀) μ → MemLp g₁ (ENNReal.ofReal p₁) μ →
      T (g₀ + g₁) ≤ᵐ[μ] T g₀ + T g₁)
    (hT₀ : ∀ g : α → E, MemLp g (ENNReal.ofReal p₀) μ →
      eLpNorm (T g) (ENNReal.ofReal p₀) μ ≤ C₀ * eLpNorm g (ENNReal.ofReal p₀) μ)
    (hT₁ : ∀ g : α → E, MemLp g (ENNReal.ofReal p₁) μ →
      eLpNorm (T g) (ENNReal.ofReal p₁) μ ≤ C₁ * eLpNorm g (ENNReal.ofReal p₁) μ)
    {f : α → E} (hf : MemLp f (ENNReal.ofReal q) μ) (hTf : AEMeasurable (T f) μ) :
    eLpNorm (T f) (ENNReal.ofReal q) μ ≤
      marcinkiewiczConstant p₀ p₁ q C₀ C₁ ^ q⁻¹ * eLpNorm f (ENNReal.ofReal q) μ := by
  have hq : 0 < q := hp₀.trans hp₀q
  have h := lintegral_rpow_le_marcinkiewicz hp₀ hp₀q hqp₁ hT_add hT₀ hT₁ hf hTf
  have hT : eLpNorm (T f) (ENNReal.ofReal q) μ ^ q = ∫⁻ x, T f x ^ q ∂μ := by
    rw [eLpNorm_ofReal_rpow_eq hTf.aestronglyMeasurable hq]
    simp only [enorm_eq_self]
  have hF : eLpNorm f (ENNReal.ofReal q) μ ^ q = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ q) ∂μ := by
    rw [eLpNorm_ofReal_rpow_eq hf.aestronglyMeasurable hq]
    simp_rw [enorm_rpow_eq_ofReal_norm _ hq.le]
  rw [← hT, ← hF] at h
  have hq' : 0 ≤ q⁻¹ := inv_nonneg.2 hq.le
  calc eLpNorm (T f) (ENNReal.ofReal q) μ
      = (eLpNorm (T f) (ENNReal.ofReal q) μ ^ q) ^ q⁻¹ := (ENNReal.rpow_rpow_inv hq.ne' _).symm
    _ ≤ (marcinkiewiczConstant p₀ p₁ q C₀ C₁ * eLpNorm f (ENNReal.ofReal q) μ ^ q) ^ q⁻¹ :=
        ENNReal.rpow_le_rpow h hq'
    _ = marcinkiewiczConstant p₀ p₁ q C₀ C₁ ^ q⁻¹ * eLpNorm f (ENNReal.ofReal q) μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq', ENNReal.rpow_rpow_inv hq.ne']

end QSH
