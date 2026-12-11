import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display93
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display92
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display90Q
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma915Two
import QuantitativeStochasticHomogenization.Ch09.Sec02.Induction973Of
import QuantitativeStochasticHomogenization.Ch08.Sec06.CorrectorHeatAverage

/-!
# Lemma 9.19, Step 1: the corrector bound (9.94) and its use in (9.95), (9.96)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23858-23906:

"For the second term in (9.92), we apply Theorem 4.1 and Remark 3.19 to obtain, for
k ∈ {1, . . . , d} and t′ ⩾ 1, z ∈ R^d,
|φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)| ⩽ O_{2+δ}(C) if d > 2, O_σ(C log^{1/2}(1 + t′ + |z − y|))
if d = 2, (9.94)
and, consequently, by (9.90), |(φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)) ∂ₜ∂_{z_k}Q(t′, z, y)| ⩽
C O(C(t′)^{−3/2}Φ(t′/β, z − y)) (9.95). We also obtain, by (9.94), that
|∑_k ∂ₜ(φ_{e_k} ∗ Φ(t′, ·))(y) ∂_{z_k}Q(t′, z, y)| ⩽ O(C(t′)^{−3/2}Φ(t′/β, z − y)) (9.96)."

* `display_9_94`: (9.94) for every `d ≥ 2`, `Λ ≥ 1`, at every exponent `s ∈ [1, 2)`:
  `|φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)| ≤ O_s(M dimLog(1 + t′)(1 + |z − y|/√t′))`. This is the
  bound of Lemma 9.15 for the same objects (Theorem 4.1 and Remark 3.19: `corrector_bound_three_le`
  for `d ≥ 3`, `corrector_bound_two` for `d = 2` with (4.147) of Proposition 4.27 as a hypothesis,
  `corrector_zero_one` for `Λ = 1`). Filled gap, as in Lemma 9.15: the change of centre `z → y`
  gives the factor `1 + |z − y|/√t′`, absorbed later by `Φ(t′/β, ·) → Φ(t′/α, ·)`, `α < β`
  (`one_add_mul_phiShort_le`). For `d > 2` the printed exponent is `2 + δ`; it is used here at
  `O_s`, `s < 2` (RULING c95h, Q2: "(9.82) needs only O_σ"). For `d = 2` the printed factor is
  `log^{1/2}(1 + t′ + |z − y|)`; the factor `log^{1/2}(1 + t′)(1 + |z − y|/√t′)` used here is the
  one of Lemma 9.15.
* `aeOsBound_integral_abs_sub_mul`: Lemma A.4 (`Induction973.lemmaA4`) for
  `∫|f(z) − h|w(z) dz` with a deterministic weight `w`. Filled gap: the book integrates the
  bounds (9.95), (9.96) in `z` in (9.97) ("by the semigroup property and the Nash–Aronson bound
  for P") without naming Lemma A.4, as it names it at (9.98).
* `greenGauss`, `lintegral_phiShort_mul_gauss`: the semigroup property
  `∫Φ(t′/α, z − y) r^{−d/2}exp(−α|z − x|²/(4r)) dz = C(r + t′)^{−d/2}exp(−α|x − y|²/(4(r + t′)))`
  (`lintegral_heatKernel_mul_gauss`); the second factor is the Nash–Aronson majorant of
  `P(r, x, z)` ((E.7), `Lemma918Bridges.green_gaussian_bound`).
* `abs_heatAverageTimeDeriv_le`: `|∂ₜ(φ ∗ Φ(t, ·))(y)| ≤ 2^d(24 + d)t^{−1}∫|φ(w) − (φ ∗ Φ(t, ·))(y)|Φ(2t, w − y) dw`
  (`∫∂ₜΦ = 0`, `abs_heatKernelTimeDeriv_le`): the step "by (9.94)" of (9.96).
* `integral_9_95`: the convolution of the corrector factor of (9.95) against `Φ(t′/β, z − y)` and the
  Nash–Aronson majorant, `O_s(C dimLog(1 + t′)(r + t′)^{−d/2}exp(−α|x − y|²/(4(r + t′))))`.
* `integral_9_96`: `∫|φ_{e_k}(w) − (φ_{e_k} ∗ Φ(t′, ·))(y)|Φ(2t′, w − y) dw ≤ O_s(C dimLog(1 + t′))`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

namespace Lemma919

open Estimate970

variable {d : ℕ}

/-! ## The factor `dimLog` -/

theorem dimLog_one_add_pos {t : ℝ} (ht : 1 ≤ t) : 0 < dimLog d (1 + t) := by
  unfold dimLog
  split_ifs
  · exact one_pos
  · exact Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _

theorem sqrt_log_two_le_dimLog {t : ℝ} (ht : 1 ≤ t) :
    Real.sqrt (Real.log 2) ≤ dimLog d (1 + t) := by
  unfold dimLog
  split_ifs
  · rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.log_two_lt_d9])
  · rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (Real.log_le_log two_pos (by linarith))

/-! ## (9.94) -/

/-- **(9.94)** (AKM.txt 23858-23866), for every `d ≥ 2`, `Λ ≥ 1` and exponent `s ∈ [1, 2)`:
`|φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)| ≤ O_s(M dimLog(1 + t′)(1 + |z − y|/√t′))` for `t′ ≥ 1`
(Theorem 4.1 and Remark 3.19, through the corrector bounds of Lemma 9.15). For `d = 2`, (4.147)
of Proposition 4.27 is a hypothesis, as in `lemma_9_15_of`. -/
theorem display_9_94
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∃ M : ℝ, 0 < M ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ (φ : (k : Fin d) → Corrector P (unitVector k)),
      (∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (k : Fin d) (z y : Vec d) (t : ℝ), 1 ≤ t →
        AEOsBound P (fun a => |(φ k).potential a z -
          correctorHeatAverage ((φ k).potential a) t y|) s
          (M * dimLog d (1 + t) * (1 + euclideanNorm (z - y) / Real.sqrt t)) := by
  rcases hΛ.eq_or_lt with h1 | hΛ1
  · subst h1
    refine ⟨1, one_pos, fun P hP φ _ hφc k z y t ht => ?_⟩
    have := hP.1
    have hL := dimLog_one_add_pos (d := d) ht
    have hu : 0 ≤ euclideanNorm (z - y) / Real.sqrt t :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact Lemma915.aeOsBound_of_ae_eq_zero
      (Lemma915.corrector_zero_one hd φ hφc k z y (by linarith)) (by linarith)
      (mul_pos (mul_pos one_pos hL) (by linarith))
  rcases hd.eq_or_lt with h2 | h3
  · subst h2
    exact Lemma915.corrector_bound_two hΛ1 (h427 Λ hΛ1) hs1 hs2
  · obtain ⟨M, hM, hb⟩ := Lemma915.corrector_bound_three_le h3 hΛ1 hs1 hs2
    refine ⟨M, hM, fun P hP φ hφm hφc k z y t ht => ?_⟩
    have hdl : dimLog d (1 + t) = 1 := by unfold dimLog; exact ite_eq_left_iff.2 fun h => absurd h3 h
    rw [hdl, mul_one]
    exact hb P hP φ hφm hφc k z y t ht

/-! ## Lemma A.4 against a deterministic weight -/

/-- The heat average `(f(a) ∗ Φ(t, ·))(y)` is measurable in `a` for a jointly measurable `f`. -/
theorem measurable_correctorHeatAverage {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Vec d → ℝ}
    (hf : Measurable (fun p : Ω × Vec d => f p.1 p.2)) (t : ℝ) (y : Vec d) :
    Measurable (fun a => correctorHeatAverage (f a) t y) := by
  unfold correctorHeatAverage
  exact ((hf.mul ((continuous_euclideanHeatKernel t).measurable.comp
    (measurable_const.sub measurable_snd))).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable

/-- **Lemma A.4 for `∫|f(z) − h|w(z) dz`** with a deterministic positive weight `w`: if
`|f(z) − h| ≤ O_s(θ(z))` for every `z` (`s ≥ 1`) and `θw` is integrable, then almost surely
`z ↦ |f(z) − h|w(z)` is integrable and `∫|f − h|w ≤ O_s(∫θw)`. -/
theorem aeOsBound_integral_abs_sub_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → Vec d → ℝ}
    (hf : Measurable (fun p : Ω × Vec d => f p.1 p.2)) {h : Ω → ℝ} (hh : Measurable h)
    {w θ : Vec d → ℝ} (hw : Measurable w) (hw0 : ∀ z, 0 < w z) (hθm : Measurable θ)
    (hθ0 : ∀ z, 0 < θ z) (hθw : Integrable (fun z => θ z * w z)) {s : ℝ} (hs : 1 ≤ s)
    (hb : ∀ z, AEOsBound P (fun a => |f a z - h a|) s (θ z)) :
    (∀ᵐ a ∂P, Integrable (fun z => |f a z - h a| * w z)) ∧
      AEOsBound P (fun a => ∫ z, |f a z - h a| * w z) s (∫ z, θ z * w z) := by
  have hpos : 0 < ∫ z, θ z * w z := by
    have hsupp : Function.support (fun z => θ z * w z) = univ := by
      ext z
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (mul_pos (hθ0 z) (hw0 z)).ne'
    rw [integral_pos_iff_support_of_nonneg (fun z => (mul_pos (hθ0 z) (hw0 z)).le) hθw, hsupp,
      Measure.measure_univ_pos]
    exact NeZero.ne _
  have hXm : Measurable (fun p : Ω × Vec d => |f p.1 p.2 - h p.1| * w p.2) :=
    (hf.sub (hh.comp measurable_fst)).abs.mul (hw.comp measurable_snd)
  have hA := Induction973.lemmaA4 (P := P) (μ := (volume : Measure (Vec d)))
    (X := fun z a => |f a z - h a| * w z) (θ := fun z => θ z * w z) (σ := s) hXm
    (fun z a => mul_nonneg (abs_nonneg _) (hw0 z).le) (hθm.mul hw) hθw hpos
    (fun z => by
      have h1 := (hb z).const_mul (hw0 z)
      simp only [mul_comm (w z)] at h1
      exact h1)
  simp only [show ¬ s < 1 from not_lt.2 hs, ↓reduceIte, one_mul] at hA
  exact hA

/-! ## The Gaussian weights -/

/-- The Nash–Aronson majorant `r^{−d/2}exp(−α|z − x|²/(4r))` of `P(r, x, z)` ((E.7)). -/
def greenGauss (α r : ℝ) (x z : Vec d) : ℝ :=
  r ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (z - x)) / (4 * r))

theorem greenGauss_pos (α : ℝ) {r : ℝ} (hr : 0 < r) (x z : Vec d) : 0 < greenGauss α r x z :=
  mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)

theorem continuous_greenGauss (α r : ℝ) (x : Vec d) : Continuous (greenGauss α r x) := by
  unfold greenGauss euclideanSq dot
  fun_prop

theorem phiShort_pos (β : ℝ) {t : ℝ} (ht : 0 < t) (w : Vec d) : 0 < phiShort β t w :=
  mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)

theorem continuous_phiShort (β t : ℝ) : Continuous (phiShort β t : Vec d → ℝ) := by
  unfold phiShort euclideanSq dot
  fun_prop

/-- The bound of `|P(r, x, z)|` by the Nash–Aronson majorant, at the exponent `α`. -/
theorem abs_green_le_greenGauss {Λ : ℝ} (hE1 : propositionE1_statement d Λ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a P DxP DyP →
      ∀ (r : ℝ), 0 < r → ∀ x z : Vec d, |P r x z| ≤ C * greenGauss α r x z := by
  obtain ⟨CA, hCA⟩ := Lemma918Bridges.green_gaussian_bound hE1
  refine ⟨max (CA α) 0, le_max_right _ _, fun a P DxP DyP hP r hr x z => ?_⟩
  refine (hCA a P DxP DyP hP α hα.1 hα.2 r hr x z).trans ?_
  unfold greenGauss
  rw [euclideanSq_sub_comm_93 x z]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le)

/-- `(1 + |v|/√t)Φ(t/β, v) ≤ cΦ(t/α, v)` for `α < β`, with `c = max 2 (β − α)⁻¹`. -/
theorem one_add_mul_phiShort_le {α β t : ℝ} (hαβ : α < β) (ht : 0 < t) (v : Vec d) :
    (1 + euclideanNorm v / Real.sqrt t) * phiShort β t v ≤
      max 2 (β - α)⁻¹ * phiShort α t v := by
  unfold phiShort
  have h := Lemma915.one_add_mul_exp_le hαβ ht v
  have hp : 0 ≤ t ^ (-(d : ℝ) / 2) := Real.rpow_nonneg ht.le _
  calc (1 + euclideanNorm v / Real.sqrt t) *
        (t ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq v / (4 * t)))
      = t ^ (-(d : ℝ) / 2) *
          ((1 + euclideanNorm v / Real.sqrt t) * Real.exp (-β * euclideanSq v / (4 * t))) := by
        ring
    _ ≤ t ^ (-(d : ℝ) / 2) * (max 2 (β - α)⁻¹ * Real.exp (-α * euclideanSq v / (4 * t))) :=
        mul_le_mul_of_nonneg_left h hp
    _ = _ := by ring

/-- A nonnegative measurable `f` with `∫⁻ f ≤ B` is integrable with `∫ f ≤ B`. -/
theorem integrable_and_integral_le {f : Vec d → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    {B : ℝ} (hB : 0 ≤ B) (h : ∫⁻ z, ENNReal.ofReal (f z) ≤ ENNReal.ofReal B) :
    Integrable f ∧ ∫ z, f z ≤ B := by
  refine ⟨⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall hf0)).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hf.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB h

/-- **The semigroup property** in the shorthand: `∫Φ(t/α, z − y) r^{−d/2}exp(−α|z − x|²/(4r)) dz =
(4π/α)^{d/2}(r + t)^{−d/2}exp(−α|x − y|²/(4(r + t)))` (`lintegral_heatKernel_mul_gauss`). -/
theorem lintegral_phiShort_mul_gauss {α : ℝ} (hα : 0 < α) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (x y : Vec d) :
    ∫⁻ z, ENNReal.ofReal (phiShort α t (z - y) * greenGauss α r x z) =
      ENNReal.ofReal ((4 * Real.pi / α) ^ ((d : ℝ) / 2) * ((r + t) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (y - x)) / (4 * (r + t))))) := by
  have hK0 : 0 ≤ (4 * Real.pi / α) ^ ((d : ℝ) / 2) := by positivity
  have hE : ∀ z : Vec d, 0 ≤ euclideanHeatKernel (t / α) (y - z) := fun z => by
    unfold euclideanHeatKernel
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  calc ∫⁻ z, ENNReal.ofReal (phiShort α t (z - y) * greenGauss α r x z)
      = ∫⁻ z, ENNReal.ofReal ((4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
          (ENNReal.ofReal (euclideanHeatKernel (t / α) (y - z)) *
            ENNReal.ofReal (r ^ (-(d : ℝ) / 2) *
              Real.exp (-(α * euclideanSq (z - x)) / (4 * r)))) := by
        refine lintegral_congr fun z => ?_
        rw [phiShort_eq_heatKernel hα ht, show z - y = -(y - z) by abel, euclideanHeatKernel_neg,
          ← ENNReal.ofReal_mul (hE z), ← ENNReal.ofReal_mul hK0]
        unfold greenGauss
        congr 1
        ring
    _ = ENNReal.ofReal ((4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
          ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / α) (y - z)) *
            ENNReal.ofReal (r ^ (-(d : ℝ) / 2) *
              Real.exp (-(α * euclideanSq (z - x)) / (4 * r))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
        rw [lintegral_heatKernel_mul_gauss hα hr ht x y, ← ENNReal.ofReal_mul hK0]

/-- The Bochner form of `lintegral_phiShort_mul_gauss`. -/
theorem integral_phiShort_mul_gauss_le {α : ℝ} (hα : 0 < α) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (x y : Vec d) :
    Integrable (fun z => phiShort α t (z - y) * greenGauss α r x z) ∧
      ∫ z, phiShort α t (z - y) * greenGauss α r x z ≤
        (4 * Real.pi / α) ^ ((d : ℝ) / 2) * ((r + t) ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (y - x)) / (4 * (r + t)))) := by
  refine integrable_and_integral_le
    (((continuous_phiShort α t).comp (continuous_id.sub continuous_const)).mul
      (continuous_greenGauss α r x)).measurable
    (fun z => mul_nonneg (phiShort_nonneg α ht _) (greenGauss_pos α hr x z).le)
    (by positivity) (lintegral_phiShort_mul_gauss hα hr ht x y).le

/-- **The weight of (9.95)**: `∫(1 + |z − y|/√t)Φ(t/β, z − y) r^{−d/2}exp(−α|z − x|²/(4r)) dz ≤
c(4π/α)^{d/2}(r + t)^{−d/2}exp(−α|x − y|²/(4(r + t)))` for `α < β`. -/
theorem integral_one_add_mul_phiShort_gauss_le {α β : ℝ} (hα : 0 < α) (hαβ : α < β) {r t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (x y : Vec d) :
    Integrable (fun z => (1 + euclideanNorm (z - y) / Real.sqrt t) *
        (phiShort β t (z - y) * greenGauss α r x z)) ∧
      ∫ z, (1 + euclideanNorm (z - y) / Real.sqrt t) * (phiShort β t (z - y) * greenGauss α r x z) ≤
        max 2 (β - α)⁻¹ * ((4 * Real.pi / α) ^ ((d : ℝ) / 2) * ((r + t) ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (y - x)) / (4 * (r + t))))) := by
  have hc : 0 ≤ max 2 (β - α)⁻¹ := le_trans zero_le_two (le_max_left _ _)
  have hu : ∀ z : Vec d, 0 ≤ 1 + euclideanNorm (z - y) / Real.sqrt t := fun z =>
    add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine integrable_and_integral_le ?_ (fun z => mul_nonneg (hu z)
      (mul_nonneg (phiShort_nonneg β ht _) (greenGauss_pos α hr x z).le)) (by positivity) ?_
  · exact ((continuous_const.add ((Lemma915.continuous_euclideanNorm_915.comp
      (continuous_id.sub continuous_const)).div_const _)).mul
      (((continuous_phiShort β t).comp (continuous_id.sub continuous_const)).mul
        (continuous_greenGauss α r x))).measurable
  · calc ∫⁻ z, ENNReal.ofReal ((1 + euclideanNorm (z - y) / Real.sqrt t) *
          (phiShort β t (z - y) * greenGauss α r x z))
        ≤ ∫⁻ z, ENNReal.ofReal (max 2 (β - α)⁻¹) *
            ENNReal.ofReal (phiShort α t (z - y) * greenGauss α r x z) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul hc]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := one_add_mul_phiShort_le hαβ ht (z - y)
          have hg := (greenGauss_pos α hr x z).le
          calc (1 + euclideanNorm (z - y) / Real.sqrt t) *
                (phiShort β t (z - y) * greenGauss α r x z)
              = ((1 + euclideanNorm (z - y) / Real.sqrt t) * phiShort β t (z - y)) *
                  greenGauss α r x z := by ring
            _ ≤ (max 2 (β - α)⁻¹ * phiShort α t (z - y)) * greenGauss α r x z :=
                mul_le_mul_of_nonneg_right h1 hg
            _ = _ := by ring
      _ = ENNReal.ofReal (max 2 (β - α)⁻¹) *
            ∫⁻ z, ENNReal.ofReal (phiShort α t (z - y) * greenGauss α r x z) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by rw [lintegral_phiShort_mul_gauss hα hr ht x y, ← ENNReal.ofReal_mul hc]

/-- **The weight of (9.96)**: `∫(1 + |z − y|/√t)Φ(2t, z − y) dz ≤ c` with `c` depending only on
`d`. -/
theorem integral_one_add_mul_heatKernel_two_le :
    ∃ c : ℝ, 0 < c ∧ ∀ (t : ℝ), 0 < t → ∀ y : Vec d,
      Integrable (fun z => (1 + euclideanNorm (z - y) / Real.sqrt t) *
          euclideanHeatKernel (2 * t) (z - y)) ∧
        ∫ z, (1 + euclideanNorm (z - y) / Real.sqrt t) * euclideanHeatKernel (2 * t) (z - y) ≤ c := by
  set K₂ := (4 * Real.pi / (1 / 2)) ^ ((d : ℝ) / 2) with hK₂
  set K₄ := (4 * Real.pi / (1 / 4)) ^ ((d : ℝ) / 2) with hK₄
  set c₀ := max 2 ((1 / 2 : ℝ) - 1 / 4)⁻¹ with hc₀
  have hK₂0 : 0 < K₂ := by positivity
  have hK₄0 : 0 < K₄ := by positivity
  have hc₀0 : 0 < c₀ := lt_of_lt_of_le two_pos (le_max_left _ _)
  refine ⟨c₀ * K₄ / K₂, by positivity, fun t ht y => ?_⟩
  have hu : ∀ z : Vec d, 0 ≤ 1 + euclideanNorm (z - y) / Real.sqrt t := fun z =>
    add_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hE : ∀ (τ : ℝ), 0 < τ → ∀ z : Vec d, 0 ≤ euclideanHeatKernel τ z := fun τ hτ z => by
    unfold euclideanHeatKernel
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  have ht4 : 0 < t / (1 / 4) := by positivity
  have hint4 : Integrable (fun z => euclideanHeatKernel (t / (1 / 4)) (z - y)) :=
    (integrable_euclideanHeatKernel ht4).comp_sub_right y
  have hone : ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / (1 / 4)) (z - y)) =
      ENNReal.ofReal 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint4 (Eventually.of_forall fun z => hE _ ht4 _),
      integral_euclideanHeatKernel_sub_right ht4 y]
  refine integrable_and_integral_le ?_ (fun z => mul_nonneg (hu z) (hE _ (by positivity) _))
    (by positivity) ?_
  · exact ((continuous_const.add ((Lemma915.continuous_euclideanNorm_915.comp
      (continuous_id.sub continuous_const)).div_const _)).mul
      ((continuous_euclideanHeatKernel_space (2 * t)).comp
        (continuous_id.sub continuous_const))).measurable
  · calc ∫⁻ z, ENNReal.ofReal ((1 + euclideanNorm (z - y) / Real.sqrt t) *
          euclideanHeatKernel (2 * t) (z - y))
        ≤ ∫⁻ z, ENNReal.ofReal (c₀ * K₄ / K₂) *
            ENNReal.ofReal (euclideanHeatKernel (t / (1 / 4)) (z - y)) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 := phiShort_eq_heatKernel (by norm_num : (0 : ℝ) < 1 / 2) ht (z - y)
          have h4 := phiShort_eq_heatKernel (by norm_num : (0 : ℝ) < 1 / 4) ht (z - y)
          rw [← hK₂, show t / (1 / 2) = 2 * t by ring] at h2
          rw [← hK₄] at h4
          have h1 := one_add_mul_phiShort_le (by norm_num : (1 / 4 : ℝ) < 1 / 2) ht (z - y)
          rw [← hc₀, h2, h4] at h1
          have e : euclideanHeatKernel (2 * t) (z - y) =
              (K₂ * euclideanHeatKernel (2 * t) (z - y)) / K₂ := by field_simp
          rw [e, mul_div_assoc', div_le_iff₀ hK₂0]
          calc (1 + euclideanNorm (z - y) / Real.sqrt t) *
                (K₂ * euclideanHeatKernel (2 * t) (z - y))
              ≤ c₀ * (K₄ * euclideanHeatKernel (t / (1 / 4)) (z - y)) := h1
            _ = c₀ * K₄ / K₂ * euclideanHeatKernel (t / (1 / 4)) (z - y) * K₂ := by
                field_simp
      _ = ENNReal.ofReal (c₀ * K₄ / K₂) * ENNReal.ofReal 1 := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hone]
      _ = ENNReal.ofReal (c₀ * K₄ / K₂) := by rw [ENNReal.ofReal_one, mul_one]

/-! ## The time derivative of the heat average -/

/-- **The step "by (9.94)" of (9.96)**: `|∂ₜ(f ∗ Φ(t, ·))(y)| ≤
2^d(24 + d)t^{−1}∫|f(w) − (f ∗ Φ(t, ·))(y)|Φ(2t, w − y) dw`, since `∫∂ₜΦ(t, w − y) dw = 0`. If
`f ∂ₜΦ(t, · − y)` is not integrable, the left side is `0`. -/
theorem abs_heatAverageTimeDeriv_le (f : Vec d → ℝ) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    ENNReal.ofReal |heatAverageTimeDeriv f t y| ≤
      ENNReal.ofReal (2 ^ d * ((24 + d) / t)) *
        ∫⁻ x, ENNReal.ofReal (|f x - correctorHeatAverage f t y| *
          euclideanHeatKernel (2 * t) (x - y)) := by
  set c := correctorHeatAverage f t y
  set B : ℝ := 2 ^ d * ((24 + d) / t) with hB
  have hB0 : 0 ≤ B := by positivity
  have hbd : ∀ x, |heatKernelTimeDeriv t (x - y)| ≤ B * euclideanHeatKernel (2 * t) (x - y) :=
    fun x => abs_heatKernelTimeDeriv_le ht (by linarith) (by linarith) (x - y)
  by_cases hi : Integrable (fun x => f x * heatKernelTimeDeriv t (x - y))
  · have hTm : AEStronglyMeasurable (fun x => heatKernelTimeDeriv t (x - y)) volume :=
      ((continuous_heatKernelTimeDeriv_space t).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable
    have hT1 : Integrable fun x => heatKernelTimeDeriv t (x - y) := by
      refine Integrable.mono' (((integrable_euclideanHeatKernel
        (by positivity : (0 : ℝ) < 2 * t)).comp_sub_right y).const_mul B) hTm
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      exact hbd x
    have h0 := integral_heatKernelTimeDeriv_eq_zero ht y
    unfold heatAverageTimeDeriv at h0 ⊢
    simp only [one_mul] at h0
    have e : ∫ x, f x * heatKernelTimeDeriv t (x - y) =
        ∫ x, (f x - c) * heatKernelTimeDeriv t (x - y) := by
      have hfun : (fun x => (f x - c) * heatKernelTimeDeriv t (x - y)) =
          fun x => f x * heatKernelTimeDeriv t (x - y) - c * heatKernelTimeDeriv t (x - y) := by
        funext x
        ring
      rw [hfun, integral_sub hi (hT1.const_mul c), integral_const_mul, h0, mul_zero, sub_zero]
    rw [e]
    calc ENNReal.ofReal |∫ x, (f x - c) * heatKernelTimeDeriv t (x - y)|
        = ‖∫ x, (f x - c) * heatKernelTimeDeriv t (x - y)‖ₑ :=
          (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ x, ‖(f x - c) * heatKernelTimeDeriv t (x - y)‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ x, ENNReal.ofReal B *
            ENNReal.ofReal (|f x - c| * euclideanHeatKernel (2 * t) (x - y)) := by
          refine lintegral_mono fun x => ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hB0]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [abs_mul]
          calc |f x - c| * |heatKernelTimeDeriv t (x - y)|
              ≤ |f x - c| * (B * euclideanHeatKernel (2 * t) (x - y)) :=
                mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg _)
            _ = _ := by ring
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · unfold heatAverageTimeDeriv
    rw [integral_undef hi, abs_zero, ENNReal.ofReal_zero]
    exact bot_le

/-! ## (9.95) and (9.96) integrated -/

/-- **(9.95) integrated in `z`** (AKM.txt 23867-23880 with the semigroup step of (9.97), Lemma A.4):
for `α < β < Λ⁻¹`, `r > 0`, `t′ ≥ 1`, almost surely `z ↦ |φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)|
Φ(t′/β, z − y)r^{−d/2}exp(−α|z − x|²/(4r))` is integrable, and its integral is
`O_s(C dimLog(1 + t′)(r + t′)^{−d/2}exp(−α|x − y|²/(4(r + t′))))`, `s = max σ 1`. -/
theorem integral_9_95
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ (φ : (k : Fin d) → Corrector P (unitVector k)),
      (∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (k : Fin d) (x y : Vec d) (r t : ℝ), 0 < r → 1 ≤ t →
        (∀ᵐ a ∂P, Integrable (fun z => |(φ k).potential a z -
            correctorHeatAverage ((φ k).potential a) t y| *
              (phiShort β t (z - y) * greenGauss α r x z))) ∧
        AEOsBound P (fun a => ∫ z, |(φ k).potential a z -
            correctorHeatAverage ((φ k).potential a) t y| *
              (phiShort β t (z - y) * greenGauss α r x z)) (max σ 1)
          (C * dimLog d (1 + t) * ((r + t) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (y - x)) / (4 * (r + t))))) := by
  obtain ⟨M, hM, hb⟩ := display_9_94 h427 hd hΛ (le_max_right σ 1) (max_lt hσ.2 (by norm_num))
  set c := max 2 (β - α)⁻¹ * (4 * Real.pi / α) ^ ((d : ℝ) / 2) with hcdef
  have hc : 0 < c := by
    rw [hcdef]
    exact mul_pos (lt_of_lt_of_le two_pos (le_max_left _ _)) (by positivity)
  refine ⟨M * c, mul_pos hM hc, fun P hP φ hφm hφc k x y r t hr ht => ?_⟩
  have := hP.1
  have ht0 : 0 < t := by linarith
  have hL := dimLog_one_add_pos (d := d) ht
  obtain ⟨hwi, hwle⟩ := integral_one_add_mul_phiShort_gauss_le (d := d) hα hαβ hr ht0 x y
  have hθw : Integrable (fun z => (M * dimLog d (1 + t) *
      (1 + euclideanNorm (z - y) / Real.sqrt t)) * (phiShort β t (z - y) * greenGauss α r x z)) :=
    (hwi.const_mul (M * dimLog d (1 + t))).congr (Eventually.of_forall fun z => by ring)
  obtain ⟨h1, h2⟩ := aeOsBound_integral_abs_sub_mul (P := P)
    (f := fun a z => (φ k).potential a z) (hφm k)
    (h := fun a => correctorHeatAverage ((φ k).potential a) t y)
    (measurable_correctorHeatAverage (hφm k) t y)
    (w := fun z => phiShort β t (z - y) * greenGauss α r x z)
    (θ := fun z => M * dimLog d (1 + t) * (1 + euclideanNorm (z - y) / Real.sqrt t))
    (((continuous_phiShort β t).comp (continuous_id.sub continuous_const)).mul
      (continuous_greenGauss α r x)).measurable
    (fun z => mul_pos (phiShort_pos β ht0 _) (greenGauss_pos α hr x z))
    (measurable_const.mul (measurable_const.add
      ((Lemma915.continuous_euclideanNorm_915.comp
        (continuous_id.sub continuous_const)).measurable.div_const _)))
    (fun z => mul_pos (mul_pos hM hL) (add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
    hθw (le_max_right σ 1) (fun z => hb P hP φ hφm hφc k z y t ht)
  refine ⟨h1, h2.mono_scale ?_⟩
  have e : ∫ z, (M * dimLog d (1 + t) * (1 + euclideanNorm (z - y) / Real.sqrt t)) *
      (phiShort β t (z - y) * greenGauss α r x z) =
      M * dimLog d (1 + t) * ∫ z, (1 + euclideanNorm (z - y) / Real.sqrt t) *
        (phiShort β t (z - y) * greenGauss α r x z) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [e]
  calc M * dimLog d (1 + t) * ∫ z, (1 + euclideanNorm (z - y) / Real.sqrt t) *
        (phiShort β t (z - y) * greenGauss α r x z)
      ≤ M * dimLog d (1 + t) * (max 2 (β - α)⁻¹ * ((4 * Real.pi / α) ^ ((d : ℝ) / 2) *
          ((r + t) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (y - x)) / (4 * (r + t)))))) :=
        mul_le_mul_of_nonneg_left hwle (mul_pos hM hL).le
    _ = _ := by rw [hcdef]; ring

/-- **(9.96), the corrector factor** (AKM.txt 23881-23895, "by (9.94)"): for `t′ ≥ 1`, almost
surely `w ↦ |φ_{e_k}(w) − (φ_{e_k} ∗ Φ(t′, ·))(y)|Φ(2t′, w − y)` is integrable, and its integral is
`O_s(C dimLog(1 + t′))`, `s = max σ 1` (Lemma A.4). With `abs_heatAverageTimeDeriv_le` this gives
`|∂ₜ(φ_{e_k} ∗ Φ(t′, ·))(y)| ≤ O_s(C dimLog(1 + t′)/t′)`. -/
theorem integral_9_96
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ (φ : (k : Fin d) → Corrector P (unitVector k)),
      (∀ k, Measurable (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (k : Fin d) (y : Vec d) (t : ℝ), 1 ≤ t →
        (∀ᵐ a ∂P, Integrable (fun z => |(φ k).potential a z -
            correctorHeatAverage ((φ k).potential a) t y| *
              euclideanHeatKernel (2 * t) (z - y))) ∧
        AEOsBound P (fun a => ∫ z, |(φ k).potential a z -
            correctorHeatAverage ((φ k).potential a) t y| *
              euclideanHeatKernel (2 * t) (z - y)) (max σ 1) (C * dimLog d (1 + t)) := by
  obtain ⟨M, hM, hb⟩ := display_9_94 h427 hd hΛ (le_max_right σ 1) (max_lt hσ.2 (by norm_num))
  obtain ⟨c, hc, hw⟩ := integral_one_add_mul_heatKernel_two_le (d := d)
  refine ⟨M * c, mul_pos hM hc, fun P hP φ hφm hφc k y t ht => ?_⟩
  have := hP.1
  have ht0 : 0 < t := by linarith
  have hL := dimLog_one_add_pos (d := d) ht
  obtain ⟨hwi, hwle⟩ := hw t ht0 y
  have hθw : Integrable (fun z => (M * dimLog d (1 + t) *
      (1 + euclideanNorm (z - y) / Real.sqrt t)) * euclideanHeatKernel (2 * t) (z - y)) :=
    (hwi.const_mul (M * dimLog d (1 + t))).congr (Eventually.of_forall fun z => by ring)
  have hpos : ∀ z : Vec d, 0 < euclideanHeatKernel (2 * t) (z - y) := fun z => by
    unfold euclideanHeatKernel
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  obtain ⟨h1, h2⟩ := aeOsBound_integral_abs_sub_mul (P := P)
    (f := fun a z => (φ k).potential a z) (hφm k)
    (h := fun a => correctorHeatAverage ((φ k).potential a) t y)
    (measurable_correctorHeatAverage (hφm k) t y)
    (w := fun z => euclideanHeatKernel (2 * t) (z - y))
    (θ := fun z => M * dimLog d (1 + t) * (1 + euclideanNorm (z - y) / Real.sqrt t))
    ((continuous_euclideanHeatKernel_space (2 * t)).comp
      (continuous_id.sub continuous_const)).measurable hpos
    (measurable_const.mul (measurable_const.add
      ((Lemma915.continuous_euclideanNorm_915.comp
        (continuous_id.sub continuous_const)).measurable.div_const _)))
    (fun z => mul_pos (mul_pos hM hL) (add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
    hθw (le_max_right σ 1) (fun z => hb P hP φ hφm hφc k z y t ht)
  refine ⟨h1, h2.mono_scale ?_⟩
  have e : ∫ z, (M * dimLog d (1 + t) * (1 + euclideanNorm (z - y) / Real.sqrt t)) *
      euclideanHeatKernel (2 * t) (z - y) =
      M * dimLog d (1 + t) * ∫ z, (1 + euclideanNorm (z - y) / Real.sqrt t) *
        euclideanHeatKernel (2 * t) (z - y) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [e]
  calc M * dimLog d (1 + t) * ∫ z, (1 + euclideanNorm (z - y) / Real.sqrt t) *
        euclideanHeatKernel (2 * t) (z - y)
      ≤ M * dimLog d (1 + t) * c := mul_le_mul_of_nonneg_left hwle (mul_pos hM hL).le
    _ = _ := by ring

end Lemma919

end QSH
