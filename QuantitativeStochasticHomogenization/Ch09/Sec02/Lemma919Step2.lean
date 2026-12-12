import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Step2B

/-!
# Lemma 9.19, Step 2: (9.102)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 2, AKM.txt 24038-24099:

"Step 2. We next show that there is a constant C(σ, α, d, Λ) < ∞ such that
∫_{t+s−2}^{t+s−1} |∫_{ℝ^d} (K(t′, z, y) − K̄(z)) P(t + s − t′, x, z) dz| dt′
⩽ O_σ(C(t + s)^{−1/2} log^{1/2}(1 + t + s) Φ((t + s)/α, z − y)) if d = 2,
  O_{2+δ}(…) if d > 2. (9.102)
… Using the semigroup property, together with Lemma A.4, we obtain (9.102) after integration in time."

ROUTE DEVIATION (erratum L919-S2, approved; DEVIATIONS.md): the first pointwise display of Step 2
(AKM.txt 24070-24078) holds only on `|z − x| < √(t + s)`; the bound at one time `t′`
(`step2_det`, `Lemma919Step2B.lean`) splits near/far, and `B̄` is FILL F1. Here the bound is integrated
over `t′ ∈ [t + s − 2, t + s − 1]` with Lemma A.4 on `[t + s − 2, t + s − 1] × ℝ^d`
(`aeOsBound_integral_abs_sub_mul_prod`). The right side has `Φ((t + s)/α, x − y)`: the printed
`z − y` is a print slip (F2, erratum L919-S2), `z` being integrated out.

* `measurable_correctorHeatAverage_time`: `(a, t) ↦ (f_a ∗ Φ(t, ·))(y)` is measurable.
* `aeOsBound_integral_abs_sub_mul_prod`: Lemma A.4 for `∫|f(z) − h(τ)|w(τ, z) d(τ, z)` on a product.
* `integrable_prod_Ioc_le`: a product integral over `(a, b] × ℝ^d` bounded slice by slice.
* N11 `display_9_102`: (9.102), for `t ≥ 1`, `s ≥ 2`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma919

open Estimate970

variable {d : ℕ}

/-! ## Tools -/

/-- `(a, t) ↦ (f_a ∗ Φ(t, ·))(y)` is jointly measurable. -/
theorem measurable_correctorHeatAverage_time {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Vec d → ℝ}
    (hf : Measurable (fun p : Ω × Vec d => f p.1 p.2)) (y : Vec d) :
    Measurable (fun p : Ω × ℝ => correctorHeatAverage (f p.1) p.2 y) := by
  unfold correctorHeatAverage
  have hK : Measurable (fun q : (Ω × ℝ) × Vec d => euclideanHeatKernel q.1.2 (y - q.2)) := by
    unfold euclideanHeatKernel euclideanSq dot
    fun_prop
  exact ((hf.comp (measurable_fst.fst.prodMk measurable_snd)).mul
    hK).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d))) |>.measurable

/-- **Lemma A.4 on a product** for `∫|f(z) − h(τ)|w(τ, z) dμ(τ, z)`, with a deterministic positive
weight `w`: if `|f(z) − h(τ)| ≤ O_s(θ(τ, z))` for every `(τ, z)` (`s ≥ 1`) and `θw` is integrable,
then almost surely the integrand is integrable and the integral is `O_s(∫θw dμ)`. -/
theorem aeOsBound_integral_abs_sub_mul_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure (ℝ × Vec d)} [SFinite μ] (hμ : μ ≠ 0)
    {f : Ω → Vec d → ℝ} (hf : Measurable (fun p : Ω × Vec d => f p.1 p.2))
    {h : Ω → ℝ → ℝ} (hh : Measurable (fun p : Ω × ℝ => h p.1 p.2))
    {w θ : ℝ × Vec d → ℝ} (hw : Measurable w) (hw0 : ∀ p, 0 < w p) (hθm : Measurable θ)
    (hθ0 : ∀ p, 0 < θ p) (hθw : Integrable (fun p => θ p * w p) μ) {s : ℝ} (hs : 1 ≤ s)
    (hb : ∀ p : ℝ × Vec d, AEOsBound P (fun a => |f a p.2 - h a p.1|) s (θ p)) :
    (∀ᵐ a ∂P, Integrable (fun p => |f a p.2 - h a p.1| * w p) μ) ∧
      AEOsBound P (fun a => ∫ p, |f a p.2 - h a p.1| * w p ∂μ) s (∫ p, θ p * w p ∂μ) := by
  have hpos : 0 < ∫ p, θ p * w p ∂μ := by
    have hsupp : Function.support (fun p => θ p * w p) = univ := by
      ext p
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (mul_pos (hθ0 p) (hw0 p)).ne'
    rw [integral_pos_iff_support_of_nonneg (fun p => (mul_pos (hθ0 p) (hw0 p)).le) hθw, hsupp,
      Measure.measure_univ_pos]
    exact hμ
  have hf' : Measurable (fun q : Ω × (ℝ × Vec d) => f q.1 q.2.2) :=
    hf.comp (measurable_fst.prodMk measurable_snd.snd)
  have hh' : Measurable (fun q : Ω × (ℝ × Vec d) => h q.1 q.2.1) :=
    hh.comp (measurable_fst.prodMk measurable_snd.fst)
  have hXm : Measurable (fun q : Ω × (ℝ × Vec d) => |f q.1 q.2.2 - h q.1 q.2.1| * w q.2) :=
    (hf'.sub hh').abs.mul (hw.comp measurable_snd)
  have hA := Induction973.lemmaA4 (P := P) (μ := μ)
    (X := fun p a => |f a p.2 - h a p.1| * w p) (θ := fun p => θ p * w p) (σ := s) hXm
    (fun p a => mul_nonneg (abs_nonneg _) (hw0 p).le) (hθm.mul hw) hθw hpos
    (fun p => by
      have h1 := (hb p).const_mul (hw0 p)
      simp only [mul_comm (w p)] at h1
      exact h1)
  simp only [show ¬ s < 1 from not_lt.2 hs, ↓reduceIte, one_mul] at hA
  exact hA

/-- `(volume.restrict (a, b]).prod volume ≠ 0` for `a < b`. -/
theorem prod_Ioc_ne_zero {a b : ℝ} (hab : a < b) :
    ((volume.restrict (Ioc a b)).prod (volume : Measure (Vec d))) ≠ 0 := by
  rw [← Measure.measure_univ_pos, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Real.volume_Ioc]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by linarith)).ne' ?_
  exact (Measure.measure_univ_pos.2 (NeZero.ne _)).ne'

/-- **A product integral over `(a, b] × ℝ^d`, slice by slice**: if `F ≥ 0` is measurable and, for every
`τ ∈ (a, b]`, `F(τ, ·)` is integrable with `∫F(τ, z) dz ≤ c`, then `F` is integrable on the product and
`∫F ≤ c(b − a)`. -/
theorem integrable_prod_Ioc_le {a b c : ℝ} (hab : a ≤ b) {F : ℝ × Vec d → ℝ} (hFm : Measurable F)
    (hF0 : ∀ p, 0 ≤ F p) (hFs : ∀ τ ∈ Ioc a b, Integrable (fun z => F (τ, z)) ∧
      ∫ z, F (τ, z) ≤ c) :
    Integrable F ((volume.restrict (Ioc a b)).prod volume) ∧
      ∫ p, F p ∂((volume.restrict (Ioc a b)).prod volume) ≤ c * (b - a) := by
  have hae : ∀ᵐ τ ∂(volume.restrict (Ioc a b)), Integrable (fun z => F (τ, z)) ∧
      ∫ z, F (τ, z) ≤ c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hFs τ hτ
  have hIm : StronglyMeasurable (fun τ => ∫ z, F (τ, z)) :=
    hFm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))
  have hI : Integrable (fun τ => ∫ z, F (τ, z)) (volume.restrict (Ioc a b)) := by
    refine Integrable.of_bound hIm.aestronglyMeasurable c ?_
    filter_upwards [hae] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun z => hF0 (τ, z))]
    exact hτ.2
  have hFi : Integrable F ((volume.restrict (Ioc a b)).prod volume) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).2 ⟨hae.mono fun τ hτ => hτ.1, ?_⟩
    refine hI.congr (Eventually.of_forall fun τ => ?_)
    exact integral_congr_ae (Eventually.of_forall fun z => by
      simp only [Real.norm_eq_abs, abs_of_nonneg (hF0 (τ, z))])
  refine ⟨hFi, ?_⟩
  rw [integral_prod F hFi]
  calc ∫ τ, ∫ z, F (τ, z) ∂volume ∂(volume.restrict (Ioc a b))
      ≤ ∫ _τ, c ∂(volume.restrict (Ioc a b)) :=
        integral_mono_ae hI (integrable_const c) (hae.mono fun τ hτ => hτ.2)
    _ = c * (b - a) := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]

/-! ## N11: (9.102) -/

/-- ROUTE DEVIATION (erratum L919-S2): **N11, (9.102)** (AKM.txt 24038-24099). Book location
AKM.txt 24070-24078 (the first pointwise display, "for z ∈ ℝ^d", which fails for `|z − x| ≫ √(t + s)`);
the Lean route: the bound at one time `t′` by the near/far split (`step2_det`: `integral_A_le`,
(9.90), (8.63), (9.70) and the Nash–Aronson tail), `B` by the printed second display and `B̄`
(FILL F1) by (9.94) at time `t + s`, then Lemma A.4 on `[t + s − 2, t + s − 1] × ℝ^d`
(`aeOsBound_integral_abs_sub_mul_prod`) with (9.94) at times `t′` and `t + s` and the semigroup
property. For `1 ≤ t`, `2 ≤ s`, there is `X` with, almost surely (where `m(·, y)` is differentiable),
`∫_{t+s−2}^{t+s−1} |∫(K(t′, z, y) − K̄(z))P(t + s − t′, x, z) dz| dt′ ≤ X` and
`X ≤ O_σ(C dimLog(1 + t + s)(t + s)^{−1/2}Φ((t + s)/α, x − y))`. The right side reads `x − y`
(F2, print slip: the printed `Φ((t + s)/α, z − y)` has `z` integrated out); `dimLog d (1 + t + s)`
as printed (AKM.txt 24050-24051). -/
theorem display_9_102 (h914 : lemma_9_14_statement)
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
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (x y : Vec d) (t s : ℝ), 1 ≤ t → 2 ≤ s →
        ∃ X : CoefficientField d Λ → ℝ,
          (∀ᵐ a ∂P, (∀ τ, 0 < τ → DifferentiableAt ℝ (fun τ' => greenFirstMoment (G a) τ' y) τ) →
            ∫ t' in (t + s - 2)..(t + s - 1), |∫ z, (twoScaleFirstMoment (homogenizedMatrix P)
                (G a) (fun k => (φ k).potential a) t' z y -
              terminalExpansion (homogenizedMatrix P) (G a) (fun k => (φ k).potential a)
                (t + s) x y z) * G a (t + s - t') x z| ≤ X a) ∧
          AEOsBound P X σ (C * dimLog d (1 + (t + s)) * (t + s) ^ (-(1 / 2 : ℝ)) *
            (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) := by
  -- the exponents
  set σ₁ := max σ 1 with hσ₁def
  have hs1 : 1 ≤ σ₁ := le_max_right _ _
  have hs0 : 0 < σ₁ := by linarith
  set β := (α + Λ⁻¹) / 2 with hβdef
  have hα0 : 0 < α := hα.1
  have hαβ : α < β := by rw [hβdef]; linarith [hα.2]
  have hβ0 : 0 < β := hα0.trans hαβ
  -- the inputs
  obtain ⟨KAp, c₀, hKAp0, hc₀, hdet⟩ := step2_det h914 hd hΛ hE1 hα
  obtain ⟨M, hM, h94⟩ := display_9_94 h427 hd hΛ hs1 (max_lt hσ.2 (by norm_num))
  -- the constants
  set K0 := (4 * Real.pi / α) ^ ((d : ℝ) / 2) with hK0
  have hK00 : 0 < K0 := by rw [hK0]; positivity
  set K2 := 2 * (1 + 8 / (α - α / 2)) * (4 * Real.pi / (α / 2)) ^ ((d : ℝ) / 2) with hK2
  have hK20 : 0 < K2 := by
    have : 0 < α - α / 2 := by linarith
    rw [hK2]; positivity
  set lg := Real.log 2 ^ σ₁⁻¹ with hlg
  have hlg0 : 0 < lg := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set l₀ := Real.sqrt (Real.log 2) with hl₀
  have hl₀0 : 0 < l₀ := Real.sqrt_pos.2 (Real.log_pos one_lt_two)
  set mx := max 2 (β - α)⁻¹ with hmx
  have hmx0 : 0 < mx := lt_max_of_lt_left two_pos
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  set κ := (2 * Real.exp 1 - 1) ^ σ⁻¹ with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  set Ctot := KAp / lg / l₀ + c₀ * ((d : ℝ) * (M * mx * K0 * Real.sqrt 3)) +
    c₀ * ((d : ℝ) * (M * K2)) * mx with hCtot
  refine ⟨κ * Ctot, fun P G DxG DyG φ hG hφm hφc x y t s ht hs => ?_⟩
  have := hG.law.1
  set T := t + s with hTdef
  have hT3 : 3 ≤ T := by rw [hTdef]; linarith
  have hT0 : 0 < T := by linarith
  set a₀ := T - 2 with ha₀
  set b₀ := T - 1 with hb₀
  have hab : a₀ < b₀ := by rw [ha₀, hb₀]; linarith
  set μ : Measure (ℝ × Vec d) := (volume.restrict (Ioc a₀ b₀)).prod volume with hμ
  have hμ0 : μ ≠ 0 := prod_Ioc_ne_zero hab
  -- the clamped times
  set τc : ℝ → ℝ := fun t' => max t' 1 with hτc
  set rc : ℝ → ℝ := fun t' => max (T - t') 1 with hrc
  have hτc1 : ∀ t', 1 ≤ τc t' := fun t' => le_max_right _ _
  have hrc1 : ∀ t', 1 ≤ rc t' := fun t' => le_max_right _ _
  have hτcI : ∀ t' ∈ Ioc a₀ b₀, τc t' = t' := fun t' h' =>
    max_eq_left (by rw [ha₀] at h'; linarith [h'.1])
  have hrcI : ∀ t' ∈ Ioc a₀ b₀, rc t' = T - t' := fun t' h' =>
    max_eq_left (by rw [hb₀] at h'; linarith [h'.2])
  have hτcm : Measurable τc := measurable_id.max measurable_const
  have hrcm : Measurable rc := (measurable_const.sub measurable_id).max measurable_const
  set L := dimLog d (1 + T) with hLdef
  have hL : 0 < L := dimLog_one_add_pos (by linarith : (1 : ℝ) ≤ T)
  have hlL : l₀ ≤ L := sqrt_log_two_le_dimLog (by linarith : (1 : ℝ) ≤ T)
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  set iT := (Real.sqrt T)⁻¹ with hiT
  have hiT0 : 0 < iT := inv_pos.2 hsT
  set Φα := phiShort α T (x - y) with hΦα
  set Φβ := phiShort β T (x - y) with hΦβ
  have hΦα0 : 0 < Φα := phiShort_pos α hT0 _
  have hΦβ0 : 0 < Φβ := phiShort_pos β hT0 _
  set KA := KAp * (iT * Φα) with hKA
  have hKA0 : 0 < KA := by rw [hKA]; positivity
  -- the weights and the scales
  set wB : ℝ × Vec d → ℝ := fun p => (Real.sqrt (τc p.1))⁻¹ *
    (phiShort β (τc p.1) (p.2 - y) * greenGauss α (rc p.1) x p.2) with hwB
  set θB : ℝ × Vec d → ℝ := fun p => M * dimLog d (1 + τc p.1) *
    (1 + euclideanNorm (p.2 - y) / Real.sqrt (τc p.1)) with hθB
  set wBb : ℝ × Vec d → ℝ := fun p => greenGauss α (rc p.1) x p.2 with hwBb
  set θBb : ℝ × Vec d → ℝ := fun p => M * L * (1 + euclideanNorm (p.2 - y) / Real.sqrt T)
    with hθBb
  have hnorm_m : Measurable (fun p : ℝ × Vec d => euclideanNorm (p.2 - y)) :=
    (Lemma915.continuous_euclideanNorm_915.comp
      (continuous_snd.sub continuous_const)).measurable
  have hwB0 : ∀ p, 0 < wB p := fun p => mul_pos
    (inv_pos.2 (Real.sqrt_pos.2 (by linarith [hτc1 p.1])))
    (mul_pos (phiShort_pos β (by linarith [hτc1 p.1]) _)
      (greenGauss_pos α (by linarith [hrc1 p.1]) x p.2))
  have hwBb0 : ∀ p, 0 < wBb p := fun p => greenGauss_pos α (by linarith [hrc1 p.1]) x p.2
  have hθB0 : ∀ p, 0 < θB p := fun p => mul_pos
    (mul_pos hM (dimLog_one_add_pos (hτc1 p.1)))
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hθBb0 : ∀ p, 0 < θBb p := fun p => mul_pos (mul_pos hM hL)
    (add_pos_of_pos_of_nonneg one_pos (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hwBm : Measurable wB := by
    rw [hwB]
    unfold phiShort greenGauss euclideanSq dot
    fun_prop
  have hwBbm : Measurable wBb := by
    rw [hwBb]
    unfold greenGauss euclideanSq dot
    fun_prop
  have hθBm : Measurable θB := by
    rw [hθB]
    have hdl : Measurable (fun p : ℝ × Vec d => dimLog d (1 + τc p.1)) := by
      unfold dimLog
      split_ifs
      · exact measurable_const
      · fun_prop
    exact (measurable_const.mul hdl).mul (measurable_const.add
      (hnorm_m.div (Real.continuous_sqrt.measurable.comp (hτcm.comp measurable_fst))))
  have hθBbm : Measurable θBb := measurable_const.mul (measurable_const.add (hnorm_m.div_const _))
  -- the slices of `θ_B w_B` and `θ_{B̄} w_{B̄}`
  have hsliceB : ∀ t' ∈ Ioc a₀ b₀, Integrable (fun z => θB (t', z) * wB (t', z)) ∧
      ∫ z, θB (t', z) * wB (t', z) ≤ M * mx * K0 * Real.sqrt 3 * L * iT * Φα := by
    intro t' h'
    have ht'1 : 1 ≤ t' := by rw [ha₀] at h'; linarith [h'.1]
    have ht'0 : 0 < t' := by linarith
    have hr0 : 0 < T - t' := by rw [hb₀] at h'; linarith [h'.2]
    have hst : 0 < Real.sqrt t' := Real.sqrt_pos.2 ht'0
    have hsq : (Real.sqrt t')⁻¹ ≤ Real.sqrt 3 * iT := by
      have h1 : Real.sqrt T ≤ Real.sqrt 3 * Real.sqrt t' := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt (by rw [ha₀] at h'; linarith [h'.1])
      rw [hiT, ← div_eq_mul_inv, le_div_iff₀ hsT, inv_mul_le_iff₀ hst]
      linarith
    have hLt : dimLog d (1 + t') ≤ L :=
      Induction973.dimLog_mono (by linarith) (by rw [hb₀] at h'; linarith [h'.2])
    have hLt0 := dimLog_one_add_pos (d := d) ht'1
    obtain ⟨hgi, hgle⟩ := integral_phiShort_mul_gauss_le (d := d) hα0 hr0 ht'0 x y
    have e1 : (T - t' + t') = T := by ring
    rw [e1, euclideanSq_sub_comm_93 y x] at hgle
    have hE : phiShort α T (x - y) =
        T ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * T)) := by
      unfold phiShort; rw [neg_mul]
    have hgle' : ∫ z, phiShort α t' (z - y) * greenGauss α (T - t') x z ≤ K0 * Φα := by
      rw [hΦα, hE, hK0]; exact hgle
    set cst := M * dimLog d (1 + t') * (Real.sqrt t')⁻¹ * mx with hcst
    have hcst0 : 0 ≤ cst := by rw [hcst]; positivity
    have hpt : ∀ z, θB (t', z) * wB (t', z) ≤
        cst * (phiShort α t' (z - y) * greenGauss α (T - t') x z) := by
      intro z
      simp only [hθB, hwB, hτcI t' h', hrcI t' h']
      have h1 := one_add_mul_phiShort_le (d := d) hαβ ht'0 (z - y)
      have hg := (greenGauss_pos α hr0 x z).le
      calc M * dimLog d (1 + t') * (1 + euclideanNorm (z - y) / Real.sqrt t') *
            ((Real.sqrt t')⁻¹ * (phiShort β t' (z - y) * greenGauss α (T - t') x z))
          = M * dimLog d (1 + t') * (Real.sqrt t')⁻¹ * greenGauss α (T - t') x z *
              ((1 + euclideanNorm (z - y) / Real.sqrt t') * phiShort β t' (z - y)) := by ring
        _ ≤ M * dimLog d (1 + t') * (Real.sqrt t')⁻¹ * greenGauss α (T - t') x z *
              (mx * phiShort α t' (z - y)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by rw [hcst]; ring
    have hsm : Measurable (fun z => θB (t', z) * wB (t', z)) :=
      (hθBm.mul hwBm).comp (measurable_const.prodMk measurable_id)
    have hdom : Integrable (fun z => cst * (phiShort α t' (z - y) * greenGauss α (T - t') x z)) :=
      hgi.const_mul cst
    have hi : Integrable (fun z => θB (t', z) * wB (t', z)) :=
      hdom.mono' hsm.aestronglyMeasurable (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_pos (hθB0 _) (hwB0 _)).le]
        exact hpt z)
    refine ⟨hi, (integral_mono hi hdom hpt).trans ?_⟩
    rw [integral_const_mul]
    calc cst * ∫ z, phiShort α t' (z - y) * greenGauss α (T - t') x z
        ≤ cst * (K0 * Φα) := mul_le_mul_of_nonneg_left hgle' hcst0
      _ = M * mx * K0 * Φα * ((Real.sqrt t')⁻¹ * dimLog d (1 + t')) := by rw [hcst]; ring
      _ ≤ M * mx * K0 * Φα * ((Real.sqrt 3 * iT) * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsq hLt hLt0.le (by positivity)) (by positivity)
      _ = _ := by ring
  have hsliceBb : ∀ t' ∈ Ioc a₀ b₀, Integrable (fun z => θBb (t', z) * wBb (t', z)) ∧
      ∫ z, θBb (t', z) * wBb (t', z) ≤ M * L * K2 * (1 + euclideanNorm (x - y) / Real.sqrt T) := by
    intro t' h'
    have hr0 : 0 < T - t' := by rw [hb₀] at h'; linarith [h'.2]
    have hr2 : T - t' ≤ 2 := by rw [ha₀] at h'; linarith [h'.1]
    obtain ⟨hwi, hwle⟩ := integral_one_add_div_greenGauss_le (d := d) hα0 hr0 hr2
      (by linarith : (1 : ℝ) ≤ T) x y
    have e : (fun z => θBb (t', z) * wBb (t', z)) = fun z => (M * L) *
        ((1 + euclideanNorm (z - y) / Real.sqrt T) * greenGauss α (T - t') x z) := by
      funext z
      simp only [hθBb, hwBb, hrcI t' h']
      ring
    rw [e]
    refine ⟨hwi.const_mul _, ?_⟩
    rw [integral_const_mul]
    calc M * L * ∫ z, (1 + euclideanNorm (z - y) / Real.sqrt T) * greenGauss α (T - t') x z
        ≤ M * L * ((1 + euclideanNorm (x - y) / Real.sqrt T) * K2) :=
          mul_le_mul_of_nonneg_left hwle (by positivity)
      _ = _ := by ring
  obtain ⟨hθwB, hθwBle⟩ := integrable_prod_Ioc_le hab.le (hθBm.mul hwBm)
    (fun p => (mul_pos (hθB0 p) (hwB0 p)).le) hsliceB
  obtain ⟨hθwBb, hθwBble⟩ := integrable_prod_Ioc_le hab.le (hθBbm.mul hwBbm)
    (fun p => (mul_pos (hθBb0 p) (hwBb0 p)).le) hsliceBb
  have hba : b₀ - a₀ = 1 := by rw [ha₀, hb₀]; ring
  rw [hba, mul_one] at hθwBle hθwBble
  -- Lemma A.4 on the product, for each `k`
  have hA4B := fun k => aeOsBound_integral_abs_sub_mul_prod (P := P) hμ0
    (f := fun a z => (φ k).potential a z) (hφm k)
    (h := fun a t' => correctorHeatAverage ((φ k).potential a) (τc t') y)
    ((measurable_correctorHeatAverage_time (hφm k) y).comp
      (measurable_fst.prodMk (hτcm.comp measurable_snd)))
    hwBm hwB0 hθBm hθB0 hθwB hs1 (fun p => h94 P hG.law φ hφm hφc k p.2 y (τc p.1) (hτc1 p.1))
  have hA4Bb := fun k => aeOsBound_integral_abs_sub_mul_prod (P := P) hμ0
    (f := fun a z => (φ k).potential a z) (hφm k)
    (h := fun a _ => correctorHeatAverage ((φ k).potential a) T y)
    ((measurable_correctorHeatAverage (hφm k) T y).comp measurable_fst)
    hwBbm hwBb0 hθBbm hθBb0 hθwBb hs1
    (fun p => h94 P hG.law φ hφm hφc k p.2 y T (by linarith))
  set YB : Fin d → CoefficientField d Λ → ℝ := fun k a => ∫ p, |(φ k).potential a p.2 -
    correctorHeatAverage ((φ k).potential a) (τc p.1) y| * wB p ∂μ with hYB
  set YBb : Fin d → CoefficientField d Λ → ℝ := fun k a => ∫ p, |(φ k).potential a p.2 -
    correctorHeatAverage ((φ k).potential a) T y| * wBb p ∂μ with hYBb
  refine ⟨fun a => KA + c₀ * (∑ k : Fin d, YB k a) + c₀ * iT * Φβ * ∑ k : Fin d, YBb k a, ?_, ?_⟩
  · -- the pathwise bound
    filter_upwards [ae_all_iff.2 fun k => (hA4B k).1, ae_all_iff.2 fun k => (hA4Bb k).1,
      ae_all_iff.2 hφc] with a hiB hiBb hc hm
    set f : Fin d → Vec d → ℝ := fun k => (φ k).potential a with hf
    set FB : Fin d → ℝ × Vec d → ℝ := fun k p =>
      |f k p.2 - correctorHeatAverage (f k) (τc p.1) y| * wB p with hFB
    set FBb : Fin d → ℝ × Vec d → ℝ := fun k p =>
      |f k p.2 - correctorHeatAverage (f k) T y| * wBb p with hFBb
    have hiB' : ∀ k, Integrable (FB k) μ := hiB
    have hiBb' : ∀ k, Integrable (FBb k) μ := hiBb
    have hYB0 : ∀ k, 0 ≤ YB k a := fun k =>
      integral_nonneg fun p => mul_nonneg (abs_nonneg _) (hwB0 p).le
    have hYBb0 : ∀ k, 0 ≤ YBb k a := fun k =>
      integral_nonneg fun p => mul_nonneg (abs_nonneg _) (hwBb0 p).le
    have hX0 : 0 ≤ KA + c₀ * (∑ k : Fin d, YB k a) + c₀ * iT * Φβ * ∑ k : Fin d, YBb k a := by
      have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hYB0 k
      have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hYBb0 k
      positivity
    -- the time function
    have i1 : Integrable (fun _ : ℝ => KA) (volume.restrict (Ioc a₀ b₀)) := integrable_const _
    have i2 : Integrable (fun t' => c₀ * ∑ k : Fin d, ∫ z, FB k (t', z))
        (volume.restrict (Ioc a₀ b₀)) :=
      (integrable_finsetSum _ fun k _ => (hiB' k).integral_prod_left).const_mul c₀
    have i3 : Integrable (fun t' => c₀ * iT * Φβ * ∑ k : Fin d, ∫ z, FBb k (t', z))
        (volume.restrict (Ioc a₀ b₀)) :=
      (integrable_finsetSum _ fun k _ => (hiBb' k).integral_prod_left).const_mul _
    have hgTi : IntegrableOn (fun t' => KA + c₀ * (∑ k : Fin d, ∫ z, FB k (t', z)) +
      c₀ * iT * Φβ * ∑ k : Fin d, ∫ z, FBb k (t', z)) (Ioc a₀ b₀) := (i1.add i2).add i3
    have hgTint : ∫ t' in Ioc a₀ b₀, (KA + c₀ * (∑ k : Fin d, ∫ z, FB k (t', z)) +
      c₀ * iT * Φβ * ∑ k : Fin d, ∫ z, FBb k (t', z)) =
        KA + c₀ * (∑ k : Fin d, YB k a) + c₀ * iT * Φβ * ∑ k : Fin d, YBb k a := by
      have e1 : ∫ t' in Ioc a₀ b₀, (KA + c₀ * (∑ k : Fin d, ∫ z, FB k (t', z)) +
      c₀ * iT * Φβ * ∑ k : Fin d, ∫ z, FBb k (t', z)) = (∫ t' in Ioc a₀ b₀, (KA + c₀ * ∑ k : Fin d,
          ∫ z, FB k (t', z))) + ∫ t' in Ioc a₀ b₀, c₀ * iT * Φβ * ∑ k : Fin d,
            ∫ z, FBb k (t', z) := integral_add (i1.add i2) i3
      have e2 : ∫ t' in Ioc a₀ b₀, (KA + c₀ * ∑ k : Fin d, ∫ z, FB k (t', z)) =
          (∫ _t' in Ioc a₀ b₀, KA) + ∫ t' in Ioc a₀ b₀, c₀ * ∑ k : Fin d, ∫ z, FB k (t', z) :=
        integral_add i1 i2
      have e3 : ∫ _t' in Ioc a₀ b₀, KA = KA := by
        rw [integral_const, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith), hba, one_smul]
      have e4 : ∫ t' in Ioc a₀ b₀, c₀ * ∑ k : Fin d, ∫ z, FB k (t', z) =
          c₀ * ∑ k : Fin d, YB k a := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => (hiB' k).integral_prod_left]
        congr 1
        exact Finset.sum_congr rfl fun k _ => (integral_prod (FB k) (hiB' k)).symm
      have e5 : ∫ t' in Ioc a₀ b₀, c₀ * iT * Φβ * ∑ k : Fin d, ∫ z, FBb k (t', z) =
          c₀ * iT * Φβ * ∑ k : Fin d, YBb k a := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ => (hiBb' k).integral_prod_left]
        congr 1
        exact Finset.sum_congr rfl fun k _ => (integral_prod (FBb k) (hiBb' k)).symm
      rw [e1, e2, e3, e4, e5]
    -- the bound at almost every time
    have hsec : ∀ᵐ t' ∂(volume.restrict (Ioc a₀ b₀)), t' ∈ Ioc a₀ b₀ ∧
        (∀ k, Integrable (fun z => FB k (t', z))) ∧ (∀ k, Integrable (fun z => FBb k (t', z))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_all_iff.2 fun k => (hiB' k).prod_right_ae,
        ae_all_iff.2 fun k => (hiBb' k).prod_right_ae] with t' h1 h2 h3
      exact ⟨h1, h2, h3⟩
    set F : ℝ → ℝ := fun t' => |∫ z, (twoScaleFirstMoment (homogenizedMatrix P) (G a) f t' z y -
      terminalExpansion (homogenizedMatrix P) (G a) f T x y z) * G a (T - t') x z| with hF
    have hFle : ∀ᵐ t' ∂(volume.restrict (Ioc a₀ b₀)), F t' ≤ KA + c₀ * (∑ k : Fin d, ∫ z, FB k (t', z)) +
      c₀ * iT * Φβ * ∑ k : Fin d, ∫ z, FBb k (t', z) := by
      filter_upwards [hsec] with t' ⟨h', hB1, hB2⟩
      have ht'1 : 1 ≤ t' := by rw [ha₀] at h'; linarith [h'.1]
      have ht'0 : 0 < t' := by linarith
      have hr0 : 0 < T - t' := by rw [hb₀] at h'; linarith [h'.2]
      have hr2 : T - t' ≤ 2 := by rw [ha₀] at h'; linarith [h'.1]
      have hst : 0 < Real.sqrt t' := Real.sqrt_pos.2 ht'0
      have eT : t' + (T - t') = T := by ring
      have hFBe : ∀ k z, FB k (t', z) = (Real.sqrt t')⁻¹ *
          (|f k z - correctorHeatAverage (f k) t' y| *
            (phiShort β t' (z - y) * greenGauss α (T - t') x z)) := fun k z => by
        simp only [hFB, hwB, hτcI t' h', hrcI t' h']
        ring
      have hFBbe : ∀ k z, FBb k (t', z) =
          |f k z - correctorHeatAverage (f k) T y| * greenGauss α (T - t') x z := fun k z => by
        simp only [hFBb, hwBb, hrcI t' h']
      have h8 : ∀ k, Integrable (fun z => |f k z - correctorHeatAverage (f k) t' y| *
          (phiShort β t' (z - y) * greenGauss α (T - t') x z)) := fun k =>
        ((hB1 k).const_mul (Real.sqrt t')).congr (Eventually.of_forall fun z => by
          simp only [hFBe k z]
          field_simp)
      have h9 : ∀ k, Integrable (fun z => |f k z - correctorHeatAverage (f k) (t' + (T - t')) y| *
          greenGauss α (T - t') x z) := fun k => by
        rw [eT]
        exact (hB2 k).congr (Eventually.of_forall fun z => hFBbe k z)
      obtain ⟨_, hle⟩ := hdet P G DxG DyG hG a f x y t' (T - t') hm hc ht'1 hr0 hr2 h8 h9
      rw [eT] at hle
      have hsumB : (Real.sqrt t')⁻¹ * ∑ k : Fin d, ∫ z, |f k z - correctorHeatAverage (f k) t' y| *
          (phiShort β t' (z - y) * greenGauss α (T - t') x z) = ∑ k : Fin d, ∫ z, FB k (t', z) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun z => (hFBe k z).symm)
      have hsumBb : ∑ k : Fin d, ∫ z, |f k z - correctorHeatAverage (f k) T y| *
          greenGauss α (T - t') x z = ∑ k : Fin d, ∫ z, FBb k (t', z) :=
        Finset.sum_congr rfl fun k _ =>
          integral_congr_ae (Eventually.of_forall fun z => (hFBbe k z).symm)
      calc F t' ≤ ∫ z, |(twoScaleFirstMoment (homogenizedMatrix P) (G a) f t' z y -
            terminalExpansion (homogenizedMatrix P) (G a) f T x y z) * G a (T - t') x z| :=
            abs_integral_le_integral_abs
        _ ≤ _ := hle
        _ = _ := by
            simp only [hKA, hΦα, hΦβ, hiT, hβdef]
            simp only [hβdef] at hsumB
            linear_combination c₀ * hsumB +
              c₀ * (Real.sqrt T)⁻¹ * phiShort ((α + Λ⁻¹) / 2) T (x - y) * hsumBb
    -- the time integral
    show ∫ t' in a₀..b₀, F t' ≤ _
    by_cases hFi : IntervalIntegrable F volume a₀ b₀
    · rw [intervalIntegral.integral_of_le hab.le, ← hgTint]
      exact setIntegral_mono_ae_restrict hFi.1 hgTi hFle
    · rw [intervalIntegral.integral_undef hFi]
      exact hX0
  · -- the stochastic bound
    have bA : AEOsBound P (fun _ => KA) σ₁ (KA / lg) :=
      (osBound_of_le_const measurable_const hs0 hKA0
        (Eventually.of_forall fun _ => le_rfl)).aeOsBound_of_ae_eq
        (Eventually.of_forall fun _ => rfl)
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have bB : AEOsBound P (fun a => ∑ k : Fin d, YB k a) σ₁
        (∑ _k : Fin d, M * mx * K0 * Real.sqrt 3 * L * iT * Φα) :=
      aeOsBound_finset_sum Finset.univ hne hs1 fun k _ => ((hA4B k).2).mono_scale hθwBle
    have bBb : AEOsBound P (fun a => ∑ k : Fin d, YBb k a) σ₁
        (∑ _k : Fin d, M * L * K2 * (1 + euclideanNorm (x - y) / Real.sqrt T)) :=
      aeOsBound_finset_sum Finset.univ hne hs1 fun k _ => ((hA4Bb k).2).mono_scale hθwBble
    have htot := ((bA.add (bB.const_mul hc₀) hs1).add
      (bBb.const_mul (by positivity : 0 < c₀ * iT * Φβ)) hs1).mono_exponent hσ.1
      (le_max_left σ 1)
    refine htot.mono_scale ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have t1 : KA / lg ≤ KAp / lg / l₀ * L * iT * Φα := by
      have h1 : 1 ≤ L / l₀ := (one_le_div hl₀0).2 hlL
      have h0 : 0 ≤ KAp / lg * iT * Φα := by positivity
      calc KA / lg = KAp / lg * iT * Φα * 1 := by rw [hKA]; ring
        _ ≤ KAp / lg * iT * Φα * (L / l₀) := mul_le_mul_of_nonneg_left h1 h0
        _ = _ := by field_simp
    have t3 : c₀ * iT * Φβ * ((d : ℝ) * (M * L * K2 * (1 + euclideanNorm (x - y) / Real.sqrt T)))
        ≤ c₀ * ((d : ℝ) * (M * K2)) * mx * L * iT * Φα := by
      have h := one_add_mul_phiShort_le (d := d) hαβ hT0 (x - y)
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      calc c₀ * iT * Φβ * ((d : ℝ) * (M * L * K2 * (1 + euclideanNorm (x - y) / Real.sqrt T)))
          = c₀ * ((d : ℝ) * (M * K2)) * L * iT *
              ((1 + euclideanNorm (x - y) / Real.sqrt T) * Φβ) := by ring
        _ ≤ c₀ * ((d : ℝ) * (M * K2)) * L * iT * (mx * Φα) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := by ring
    have hθ : KA / lg + c₀ * ((d : ℝ) * (M * mx * K0 * Real.sqrt 3 * L * iT * Φα)) +
        c₀ * iT * Φβ * ((d : ℝ) * (M * L * K2 * (1 + euclideanNorm (x - y) / Real.sqrt T))) ≤
        Ctot * L * iT * Φα := by
      have t5 : Ctot * L * iT * Φα = KAp / lg / l₀ * L * iT * Φα +
          c₀ * ((d : ℝ) * (M * mx * K0 * Real.sqrt 3 * L * iT * Φα)) +
          c₀ * ((d : ℝ) * (M * K2)) * mx * L * iT * Φα := by
        rw [hCtot]; ring
      linarith
    have eT : T ^ (-(1 / 2 : ℝ)) = iT := by
      rw [hiT, Real.rpow_neg hT0.le, ← Real.sqrt_eq_rpow]
    calc κ * (KA / lg + c₀ * ((d : ℝ) * (M * mx * K0 * Real.sqrt 3 * L * iT * Φα)) +
          c₀ * iT * Φβ * ((d : ℝ) * (M * L * K2 * (1 + euclideanNorm (x - y) / Real.sqrt T))))
        ≤ κ * (Ctot * L * iT * Φα) := mul_le_mul_of_nonneg_left hθ hκ0.le
      _ = κ * Ctot * L * T ^ (-(1 / 2 : ℝ)) * T ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * T)) := by
          rw [eT, hΦα]; unfold phiShort; ring

end Lemma919

end QSH
