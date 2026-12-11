import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526RiemannSum
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536

/-!
# Theorem 5.26, steps 3-5: from `J₁^{(δ)}(r x, r^η)` to `r^{-d} ∫ g(y, r) J₁^{(δ)}(y, r^{η₁}) dy`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.26, p. 231-232, after (5.120):

* step 3: "By the additivity property in (5.88), Lemma A.4 and (5.120)",
  `∫ f(x) J(rx, r^η) dx = ∫ f(x) ∫ Φ_{rx, √(r^{2η} - r^{2η₁})} J(·, r^{η₁}) dx + O_s(C r^{-η₁α})`
  (`osBound_abs_integral_mul_sub_le_526`): (5.88) at every point `rx` is integrated against
  `|f(x)| dx` by Lemma A.4 in the form `osBound_integral_mul_lemma536`;
* step 4: "The first term may be rewritten as" `r^{-d} ∫ g(y, r) J(y, r^{η₁}) dy`
  (`integral_mul_heatAverage_eq_weight526`): Fubini and the change of variables `x ↦ x / r`,
  with `g = weight526 f r (r^{2η} - r^{2η₁})`; `g(·, r) ∈ L¹` (`integrable_weight526`);
* step 5: the decomposition (5.122) of `∫ g J` over the cubes `□_{r^κ}(z)`, `z ∈ r^κ ℤ^d`
  (`hasSum_integral_latticeCell_of_pos`), with the cubes `latticeCell (r^κ) k` of step 11.

`osBound_step345_526` combines the three for an abstract field: `F a z` is `J₁^{(δ)}(z, R)` and
`J a y` is `J₁^{(δ)}(y, r₁)` at the sample `a`, `ρ = √(R² - r₁²)`; the hypothesis `hD` is (5.88)
at every center, which the library states as `LocalizedAdditivityInput` with the defect
`CA r₁^{-γ}` (the print's `C r^{-α}` of (5.88) at the exponent `γ` of Theorem 4.6 (i)). The
bound `M` and the joint measurability of `(a, z) ↦ J₁^{(δ)}(z, r)` are the hypotheses the
assembly takes from `LocalizedFieldInput` and the joint version of `J₁`. The constant of
Lemma A.4 is `lemmaA4Const s` (`= 1` for `s ≥ 1`); with (5.120), `∫ |f| ≤ 1`.
-/

open MeasureTheory Set Function

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanHeatKernel_sub_comm_526 (t : ℝ) (x y : Vec d) :
    euclideanHeatKernel t (x - y) = euclideanHeatKernel t (y - x) := by
  unfold euclideanHeatKernel
  rw [euclideanSq_sub_comm]

private theorem integral_euclideanHeatKernel_sub_right_526 {t : ℝ} (ht : 0 < t) (z : Vec d) :
    ∫ y, euclideanHeatKernel t (y - z) = 1 := by
  rw [integral_sub_right_eq_self (μ := volume) (fun w => euclideanHeatKernel t w) z]
  exact integral_euclideanHeatKernel ht

private theorem integrable_euclideanHeatKernel_sub_right_526 {t : ℝ} (ht : 0 < t) (z : Vec d) :
    Integrable fun y => euclideanHeatKernel t (y - z) :=
  (integrable_euclideanHeatKernel ht).comp_sub_right z

/-- `g(·, r) ∈ L¹` for `f ∈ L¹`: it is the heat flow at time `t` of `f(·/r)`. -/
theorem integrable_weight526 {f : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) : Integrable (weight526 f r t) := by
  set F : Vec d × Vec d → ℝ := fun p => f (r⁻¹ • p.1) * euclideanHeatKernel t (p.1 - p.2)
    with hF
  have hFm : Measurable F :=
    (hfm.comp ((measurable_const_smul r⁻¹).comp measurable_fst)).mul
      ((continuous_euclideanHeatKernel t).measurable.comp (measurable_fst.sub measurable_snd))
  have hfr : Integrable fun x : Vec d => f (r⁻¹ • x) := hf.comp_smul (inv_ne_zero hr.ne')
  have hFi : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hFm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · exact ((integrable_euclideanHeatKernel ht).comp_sub_left x).const_mul (f (r⁻¹ • x))
    · refine hfr.norm.congr (Filter.Eventually.of_forall fun x => ?_)
      have e : ∀ y, ‖F (x, y)‖ = ‖f (r⁻¹ • x)‖ * euclideanHeatKernel t (x - y) := fun y => by
        rw [hF, norm_mul, Real.norm_eq_abs (euclideanHeatKernel t _),
          abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
      simp only [e]
      rw [integral_const_mul,
        integral_sub_left_eq_self (μ := volume) (fun w => euclideanHeatKernel t w) x,
        integral_euclideanHeatKernel ht, mul_one]
  exact hFi.integral_prod_right

/-- **Step 4 of the proof of Theorem 5.26**: for `f ∈ L¹` and a bounded measurable `J`,
`∫ f(x) (Φ_{rx, ρ} ∗ J) dx = r^{-d} ∫ g(y, r) J(y) dy` with `g = weight526 f r ρ²`
(Fubini, then `x ↦ x / r`). -/
theorem integral_mul_heatAverage_eq_weight526 {f : Vec d → ℝ} (hfm : Measurable f)
    (hf : Integrable f) {J : Vec d → ℝ} (hJm : Measurable J) {M : ℝ} (hJ : ∀ y, |J y| ≤ M)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    ∫ x, f x * ∫ y, heatKernel (r • x) ρ y * J y =
      (r ^ d)⁻¹ * ∫ y, weight526 f r (ρ ^ 2) y * J y := by
  have ht : 0 < ρ ^ 2 := by positivity
  set K : Vec d → Vec d → ℝ :=
    fun x y => f x * (euclideanHeatKernel (ρ ^ 2) (y - r • x) * J y) with hK
  have hKm : Measurable (uncurry K) :=
    (hfm.comp measurable_fst).mul
      (((continuous_euclideanHeatKernel _).measurable.comp
        (measurable_snd.sub ((measurable_const_smul r).comp measurable_fst))).mul
          (hJm.comp measurable_snd))
  have hJb : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖J y‖ ≤ M :=
    Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hJ y
  have hKi : Integrable (uncurry K) (volume.prod volume) := by
    rw [integrable_prod_iff hKm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
    · exact (((integrable_euclideanHeatKernel_sub_right_526 ht (r • x)).mul_bdd
        hJm.aestronglyMeasurable hJb).const_mul (f x) :)
    · refine (hf.norm.mul_const M).mono'
        (hKm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      show ‖∫ y, ‖K x y‖‖ ≤ ‖f x‖ * M
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      have hrhs : Integrable fun y => ‖f x‖ * (euclideanHeatKernel (ρ ^ 2) (y - r • x) * M) :=
        ((integrable_euclideanHeatKernel_sub_right_526 ht (r • x)).mul_const M).const_mul _
      calc ∫ y, ‖K x y‖
          ≤ ∫ y, ‖f x‖ * (euclideanHeatKernel (ρ ^ 2) (y - r • x) * M) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
              hrhs (Filter.Eventually.of_forall fun y => ?_)
            have h0 := euclideanHeatKernel_nonneg ht.le (y - r • x)
            simp only [hK, norm_mul, Real.norm_eq_abs (euclideanHeatKernel _ _), abs_of_nonneg h0]
            gcongr
            exact (Real.norm_eq_abs _).trans_le (hJ y)
        _ = ‖f x‖ * M := by
            rw [integral_const_mul, integral_mul_const,
              integral_euclideanHeatKernel_sub_right_526 ht, one_mul]
  have hL : ∀ x, f x * ∫ y, heatKernel (r • x) ρ y * J y = ∫ y, K x y := fun x => by
    rw [← integral_const_mul]
    rfl
  have hin : ∀ y, ∫ x, K x y = (r ^ d)⁻¹ * (weight526 f r (ρ ^ 2) y * J y) := fun y => by
    have hsub := Measure.integral_comp_smul_of_nonneg volume
      (fun u => f (r⁻¹ • u) * euclideanHeatKernel (ρ ^ 2) (u - y)) r (hR := hr.le)
    rw [Module.finrank_fin_fun, smul_eq_mul] at hsub
    simp only [inv_smul_smul₀ hr.ne'] at hsub
    have e : ∀ x, K x y = f x * euclideanHeatKernel (ρ ^ 2) (r • x - y) * J y := fun x => by
      rw [hK, euclideanHeatKernel_sub_comm_526, mul_assoc]
    simp only [e]
    rw [integral_mul_const, hsub, weight526]
    ring
  calc ∫ x, f x * ∫ y, heatKernel (r • x) ρ y * J y
      = ∫ x, ∫ y, K x y := by simp only [hL]
    _ = ∫ y, ∫ x, K x y := integral_integral_swap hKi
    _ = ∫ y, (r ^ d)⁻¹ * (weight526 f r (ρ ^ 2) y * J y) := by simp only [hin]
    _ = (r ^ d)⁻¹ * ∫ y, weight526 f r (ρ ^ 2) y * J y := integral_const_mul _ _

/-- **Step 3 of the proof of Theorem 5.26** for an abstract field: if `|F(z) - H(z)| ≤ O_s(c)`
at every center `z` ((5.88)), then by Lemma A.4 against `|f(x)| dx`,
`|∫ f(x) F(rx) dx - ∫ f(x) H(rx) dx| ≤ O_s(c_s c ∫ |f|)`. -/
theorem osBound_abs_integral_mul_sub_le_526 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F H : Ω → Vec d → ℝ} {M s c : ℝ}
    (hFm : Measurable fun p : Ω × Vec d => F p.1 p.2)
    (hHm : Measurable fun p : Ω × Vec d => H p.1 p.2)
    (hF : ∀ a z, |F a z| ≤ M) (hH : ∀ a z, |H a z| ≤ M)
    (hD : ∀ z, OsBound P (fun a => |F a z - H a z|) s c)
    {f : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f) (hf0 : 0 < ∫ x, |f x|) (r : ℝ) :
    OsBound P (fun a => |(∫ x, f x * F a (r • x)) - ∫ x, f x * H a (r • x)|) s
      (lemmaA4Const s * (c * ∫ x, |f x|)) := by
  have hc : 0 < c := (hD 0).2.2.1
  set X : Vec d → Ω → ℝ := fun x a => |F a (r • x) - H a (r • x)| with hX
  have hsm : Measurable fun p : Vec d × Ω => (p.2, r • p.1) :=
    measurable_snd.prodMk ((measurable_const_smul r).comp measurable_fst)
  have hXm : Measurable (uncurry X) := ((hFm.comp hsm).sub (hHm.comp hsm)).abs
  have h := osBound_integral_mul_lemma536 (P := P) (G := fun x => |f x|) hfm.abs
    (fun x => abs_nonneg _) hf.abs hf0 hXm (fun x a => abs_nonneg _) hc (fun x => hD (r • x))
  have hint : ∀ (a : Ω) (G : Ω → Vec d → ℝ), (Measurable fun p : Ω × Vec d => G p.1 p.2) →
      (∀ z, |G a z| ≤ M) → Integrable fun x => f x * G a (r • x) := by
    intro a G hG hb
    have hm : Measurable fun x : Vec d => (a, r • x) :=
      measurable_const.prodMk (measurable_const_smul r)
    exact hf.mul_bdd (hG.comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb _)
  have hIm : ∀ G : Ω → Vec d → ℝ, (Measurable fun p : Ω × Vec d => G p.1 p.2) →
      Measurable fun a => ∫ x, f x * G a (r • x) := by
    intro G hG
    have hs : StronglyMeasurable (uncurry fun (a : Ω) (x : Vec d) => f x * G a (r • x)) :=
      ((hfm.comp measurable_snd).mul (hG.comp (measurable_fst.prodMk
        ((measurable_const_smul r).comp measurable_snd)))).stronglyMeasurable
    exact hs.integral_prod_right.measurable
  have hA : Measurable fun a => ∫ x, f x * F a (r • x) := hIm F hFm
  have hB : Measurable fun a => ∫ x, f x * H a (r • x) := hIm H hHm
  have hAB : Measurable fun a => |(∫ x, f x * F a (r • x)) - ∫ x, f x * H a (r • x)| :=
    (hA.sub hB).abs
  refine h.of_le hAB fun a => ?_
  refine (le_of_eq (congrArg abs
    (integral_sub (hint a F hFm (hF a)) (hint a H hHm (hH a))).symm)).trans ?_
  refine abs_integral_le_integral_abs.trans
    (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)))
  show |f x * F a (r • x) - f x * H a (r • x)| = |f x| * |F a (r • x) - H a (r • x)|
  rw [← mul_sub, abs_mul]

/-- **The decomposition (5.122)** over the cubes `□_L(z)`, `z ∈ Lℤ^d`, of an integrable
function. -/
theorem hasSum_integral_latticeCell_of_pos {G : Vec d → ℝ} (hG : Integrable G) {L : ℝ}
    (hL : 0 < L) :
    HasSum (fun k => ∫ y in latticeCell L k, G y) (∫ y, G y) := by
  have h := hasSum_integral_iUnion (fun k => measurableSet_latticeCell L k)
    (pairwise_disjoint_latticeCell_526 hL) hG.integrableOn
  rwa [iUnion_latticeCell_526 hL, Measure.restrict_univ] at h

/-- **Steps 3-5 of the proof of Theorem 5.26**. Let `F a z` be `J₁^{(δ)}(z, R)` and `J a y` be
`J₁^{(δ)}(y, r₁)` at the sample `a`, bounded by `M` and jointly measurable, and let (5.88) hold
at every center with `ρ = √(R² - r₁²)`: `|F(z) - Φ_{z,ρ} ∗ J| ≤ O_s(c)`. Then, with
`g = weight526 f r ρ²`, for every `a` the integral `∫ g J` is the sum (5.122) over the cubes of
`Lℤ^d`, and `|∫ f(x) F(rx) dx - r^{-d} ∫ g J| ≤ O_s(c_s c ∫ |f|)`. -/
theorem osBound_step345_526 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F J : Ω → Vec d → ℝ} {M s c ρ : ℝ} (hρ : 0 < ρ)
    (hFm : Measurable fun p : Ω × Vec d => F p.1 p.2)
    (hJm : Measurable fun p : Ω × Vec d => J p.1 p.2)
    (hF : ∀ a z, |F a z| ≤ M) (hJ : ∀ a y, |J a y| ≤ M)
    (hD : ∀ z, OsBound P (fun a => |F a z - ∫ y, heatKernel z ρ y * J a y|) s c)
    {f : Vec d → ℝ} (hfm : Measurable f) (hf : Integrable f) (hf0 : 0 < ∫ x, |f x|)
    {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    (∀ a, HasSum (fun k => ∫ y in latticeCell L k, weight526 f r (ρ ^ 2) y * J a y)
        (∫ y, weight526 f r (ρ ^ 2) y * J a y)) ∧
      OsBound P (fun a => |(∫ x, f x * F a (r • x)) -
        (r ^ d)⁻¹ * ∫ y, weight526 f r (ρ ^ 2) y * J a y|) s
        (lemmaA4Const s * (c * ∫ x, |f x|)) := by
  have ht : 0 < ρ ^ 2 := by positivity
  have hJa : ∀ a, Measurable (J a) := fun a =>
    hJm.comp (measurable_const.prodMk measurable_id)
  constructor
  · intro a
    refine hasSum_integral_latticeCell_of_pos ?_ hL
    exact (integrable_weight526 hfm hf hr ht).mul_bdd (hJa a).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hJ a y)
  set H : Ω → Vec d → ℝ := fun a z => ∫ y, heatKernel z ρ y * J a y with hHdef
  have hHm : Measurable fun p : Ω × Vec d => H p.1 p.2 := by
    have hs : StronglyMeasurable (uncurry fun (p : Ω × Vec d) (y : Vec d) =>
        euclideanHeatKernel (ρ ^ 2) (y - p.2) * J p.1 y) :=
      (((continuous_euclideanHeatKernel _).measurable.comp
        (measurable_snd.sub (measurable_snd.comp measurable_fst))).mul
          (hJm.comp ((measurable_fst.comp measurable_fst).prodMk
            measurable_snd))).stronglyMeasurable
    exact hs.integral_prod_right.measurable
  have hH : ∀ a z, |H a z| ≤ M := by
    intro a z
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hJ a z)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le
      ((integrable_euclideanHeatKernel_sub_right_526 ht z).mul_const M)
      (Filter.Eventually.of_forall fun y => ?_)).trans_eq ?_
    · rw [norm_mul, Real.norm_eq_abs (heatKernel z ρ y), heatKernel,
        abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (hJ a y))
        (euclideanHeatKernel_nonneg ht.le _)
    · rw [integral_mul_const, integral_euclideanHeatKernel_sub_right_526 ht, one_mul]
  have h := osBound_abs_integral_mul_sub_le_526 hFm hHm hF hH hD hfm hf hf0 r
  have e : ∀ a, ∫ x, f x * H a (r • x) = (r ^ d)⁻¹ * ∫ y, weight526 f r (ρ ^ 2) y * J a y :=
    fun a => integral_mul_heatAverage_eq_weight526 hfm hf (hJa a) (hJ a) hr hρ
  simp only [e] at h
  exact h

end QSH
