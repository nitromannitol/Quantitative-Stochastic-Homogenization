import QuantitativeStochasticHomogenization.Ch04.Sec06.Remark428Kernel
import QuantitativeStochasticHomogenization.Ch04.Sec06.Remark428Heat
import QuantitativeStochasticHomogenization.Ch04.Sec06.MeyersGaussianInputs
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatAverageBounds
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationLogSteps
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticHeatGradientBound

/-!
# Remark 4.28, (4.169): the random bounds of the pieces `t ∈ (1, T)` and `t > T`

Armstrong–Kuusi–Mourrat, Section 4.6, Remark 4.28 (AKM.txt 12097–12180), in `d = 2`. With
`g = f_r(x − ·) − Φ_{x,r}` (`Remark428.kernelDiff`, mass zero) and `F_t = φ ∗ Φ(t)`, the proof of
(4.169) splits `∫ g φ = ∫ g (φ − F₁) + ∫ g (F₁ − F_T) + ∫ g F_T`. This file bounds the last two
pieces in `O_s`.

* The piece `t ∈ (1, T)` (AKM.txt 12118–12138, as printed): the heat-flow identity of
  `Remark428Heat` writes `∫ g (F₁ − F_T) = ∫_1^T ∫ ∇g · (Φ(t) ∗ ∇φ) dt`; (4.2) at the scale `√t`
  bounds `|Φ(t) ∗ ∇φ|` by `O_s(C t^{-1/2})`, and Lemma A.4 in `(t, y)` gives
  `O_s(C ‖∇g‖_{L¹} ∫_1^T t^{-1/2} dt)` (`aeOsBound_pieceOne`).
* The integrability hypotheses of the identity hold almost surely by Lemma A.4 in `y`, with the
  Gaussian averages of `|∇φ|` in `O_σ` (the unit-ball energies (3.87) of the correctors,
  `exists_absGradBound`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

namespace Remark428

variable {Λ : ℝ} {P : Measure (CoefficientField 2 Λ)} {e : Vec 2}

/-! ## Measurability of the Gaussian averages of `∇φ` -/

/-- `(a, t, z) ↦ (Φ(t) ∗ ∂ⱼφ)(z)` is jointly measurable. -/
theorem measurable_heatSmooth_grad (φ : Corrector P e) (j : Fin 2) :
    Measurable (fun p : CoefficientField 2 Λ × ℝ × Vec 2 =>
      heatSmooth p.2.1 (fun y => φ.grad p.1 y j) p.2.2) :=
  measurable_heatSmooth_uncurry (F := fun a y => φ.grad a y j)
    ((measurable_pi_apply j).comp φ.measurable_grad)

/-- `(a, t, z) ↦ (Φ(t) ∗ |∂ⱼφ|)(z)` is jointly measurable. -/
theorem measurable_heatSmooth_absGrad (φ : Corrector P e) (j : Fin 2) :
    Measurable (fun p : CoefficientField 2 Λ × ℝ × Vec 2 =>
      heatSmooth p.2.1 (fun y => |φ.grad p.1 y j|) p.2.2) :=
  measurable_heatSmooth_uncurry (F := fun a y => |φ.grad a y j|)
    ((measurable_pi_apply j).comp φ.measurable_grad).abs

theorem heatSmooth_abs_nonneg {t : ℝ} (ht : 0 ≤ t) (u : Vec 2 → ℝ) (z : Vec 2) :
    0 ≤ heatSmooth t (fun y => |u y|) z := by
  rw [heatSmooth_eq_integral_sub]
  exact integral_nonneg fun y => mul_nonneg (euclideanHeatKernel_nonneg ht _) (abs_nonneg _)

/-! ## (4.2) at every centre and every scale `≥ 1` -/

/-- **(4.2) in `d = 2`** at every centre `z` and every radius `ρ ≥ 1`: `Φ_{z,ρ} ∇φ` is almost
surely integrable and `|∫ Φ_{z,ρ} ∇φ| ≤ O_s(C₀ ρ^{-1})`. -/
def GradBound (φ : Corrector P e) (s C₀ : ℝ) : Prop :=
  ∀ (z : Vec 2) (ρ : ℝ), 1 ≤ ρ →
    (∀ᵐ a ∂P, Integrable (fun y => heatKernel z ρ y • φ.grad a y)) ∧
      AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z ρ y • φ.grad a y)) s (C₀ * ρ⁻¹)

/-- `theorem_4_1_gradient` in `d = 2` gives `GradBound` with one constant for every law. -/
theorem exists_gradBound (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        GradBound (S.corrector e) s C₀ := by
  obtain ⟨C, hC, h⟩ := theorem_4_1_gradient (d := 2) le_rfl hΛ hs0 hs2
  refine ⟨C, hC, fun P hP S e he z ρ hρ => ?_⟩
  obtain ⟨h1, h2⟩ := h P hP S e he z ρ hρ
  have e2 : (-((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  rw [e2, Real.rpow_neg_one] at h2
  exact ⟨h1, h2⟩

/-- `(Φ(t) ∗ ∂ⱼφ)(z)` is the `j`-th component of `∫ Φ_{z,√t} ∇φ` when the latter is
integrable. -/
theorem abs_heatSmooth_le_euclideanNorm {G : Vec 2 → Vec 2} {t : ℝ} (ht : 0 ≤ t) (z : Vec 2)
    (hi : Integrable (fun y => heatKernel z (Real.sqrt t) y • G y)) (j : Fin 2) :
    |heatSmooth t (fun y => G y j) z| ≤
      euclideanNorm (∫ y, heatKernel z (Real.sqrt t) y • G y) := by
  have h : heatSmooth t (fun y => G y j) z = (∫ y, heatKernel z (Real.sqrt t) y • G y) j := by
    rw [eval_integral (fun l => hi.eval l) j, heatSmooth_eq_integral_sub]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, heatKernel_eq_euclideanHeatKernel_sub,
      Real.sq_sqrt ht]
  rw [h]
  exact abs_apply_le_euclideanNorm _ j

/-! ## Gaussian averages of `|∇φ|` -/

/-- **Gaussian averages of `|∂ⱼφ|`** at times `t ≥ 1` are `O_σ(C₁)` with `σ ≥ 1`: almost
everywhere `|∂ⱼφ| ≤ 1 + 2Λ²(1 + U)`, `U` the energy of the corrected coordinates, and the Gaussian
average of `U` is `O_σ(C)` by (3.87) on unit balls and Lemma A.4 (as in
`heatSmooth_rescaled_osBound`). -/
theorem exists_absGradBound (hΛ : 1 < Λ) :
    ∃ σ C₁ : ℝ, 1 ≤ σ ∧ 0 < C₁ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 → ∀ t : ℝ, 1 ≤ t →
      ∀ (z : Vec 2) (j : Fin 2),
        OsBound P (fun a => heatSmooth t (fun y => |(S.corrector e).grad a y j|) z) σ C₁ := by
  obtain ⟨δ, CE, hδ, hCE, hE⟩ := unitBallColumnEnergy_osBound (d := 2) le_rfl hΛ
  set σ : ℝ := (2 + δ) / 2 with hσdef
  have hσ : 1 ≤ σ := by rw [hσdef]; linarith
  have hσ0 : 0 < σ := by linarith
  set B : ℝ := volume.real (ball (0 : Vec 2) 1) with hBdef
  have hB : 0 < B := ball_volume_pos_finite 2 1 one_pos
  set A : ℝ := 2 * Λ ^ 2 with hAdef
  have hA : 0 < A := by positivity
  set κ : ℝ := Real.exp (1 / 4) * 2 ^ (((2 : ℕ) : ℝ) / 2) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨σ, (1 + A) / Real.log 2 ^ σ⁻¹ + A * (CE * κ / B), hσ, ?_,
    fun P hP S e he t ht z j => ?_⟩
  · have hl : 0 < Real.log 2 ^ σ⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
    positivity
  have := hP.1
  have ht0 : 0 < t := by linarith
  obtain ⟨hEo, hEae⟩ := hE P hP S
  let w : Vec 2 → ℝ := fun y => euclideanHeatKernel t (y - z)
  let W : Vec 2 → ℝ := fun y => κ * euclideanHeatKernel (2 * t) (y - z)
  have hwm : Measurable w := (measurable_euclideanHeatKernel t).comp (measurable_id.sub_const z)
  have hWm : Measurable W := measurable_const.mul
    ((measurable_euclideanHeatKernel (2 * t)).comp (measurable_id.sub_const z))
  have hW0 : ∀ y, 0 < W y := fun y => mul_pos hκ0 (euclideanHeatKernel_pos (by positivity) _)
  have hWi : Integrable W :=
    ((integrable_euclideanHeatKernel (d := 2) (by positivity : (0 : ℝ) < 2 * t)).comp_sub_right
      z).const_mul κ
  have hWint : ∫ y, W y = κ := by
    change ∫ y, κ * euclideanHeatKernel (2 * t) (y - z) = κ
    rw [integral_const_mul, integral_sub_right_eq_self (fun y => euclideanHeatKernel (2 * t) y) z,
      integral_euclideanHeatKernel (by positivity), mul_one]
  have hwW : ∀ y y', euclideanNorm (y - y') < 1 → w y ≤ W y' := fun y y' h =>
    euclideanHeatKernel_le_of_lt ht0 (by rw [one_pow]; exact ht) z y y' h
  obtain ⟨Z₀, hZ₀, hZ₀0, hZ₀ae⟩ := osBound_lintegral_weight_of_unitBall (P := P)
    (U := columnEnergy S) (measurable_columnEnergy_apply S) hσ
    (measurable_unitBallColumnEnergy S) (unitBallColumnEnergy_nonneg S) hEo
    (hEae.mono fun a ha z => (ha z).le) hWm hW0 hWi hwW
  rw [hWint] at hZ₀
  have hconst : OsBound P (fun _ => 1 + A) σ ((1 + A) / Real.log 2 ^ σ⁻¹) :=
    osBound_of_le_const measurable_const hσ0 (by positivity) (Eventually.of_forall fun _ => le_rfl)
  have hY : OsBound P (fun a => (1 + A) + A * Z₀ a) σ
      ((1 + A) / Real.log 2 ^ σ⁻¹ + A * (CE * κ / B)) :=
    osBound_add hconst (hZ₀.const_mul hA) hσ
  refine hY.of_le_ae ((measurable_heatSmooth_absGrad _ j).comp
    (f := fun a : CoefficientField 2 Λ => (a, t, z)) (by fun_prop)) ?_
  filter_upwards [hZ₀ae, ae_sq_le_columnEnergy (d := 2) le_rfl hΛ hP S he] with a h1 h2
  have hpt : ∀ᵐ y ∂(volume : Measure (Vec 2)),
      ENNReal.ofReal (euclideanHeatKernel t (z - y) * |(S.corrector e).grad a y j|) ≤
        ENNReal.ofReal (w y) * ENNReal.ofReal (1 + A) +
          ENNReal.ofReal A * (ENNReal.ofReal (w y) * ENNReal.ofReal (columnEnergy S a y)) := by
    filter_upwards [h2] with y hy
    have hg := (hy.2 j).1
    have hU := columnEnergy_nonneg S a y
    have hw0 : 0 ≤ w y := euclideanHeatKernel_nonneg ht0.le _
    have hsym : euclideanHeatKernel t (z - y) = w y := by
      change _ = euclideanHeatKernel t (y - z)
      rw [← euclideanHeatKernel_neg, neg_sub]
    rw [hsym, ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul hA.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set G := (S.corrector e).grad a y j
    have hG : |G| ≤ 1 + A * (1 + columnEnergy S a y) := by
      nlinarith [sq_abs G, abs_nonneg G, sq_nonneg (|G| - 1)]
    nlinarith [mul_le_mul_of_nonneg_left hG hw0]
  have hlin : ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (z - y) * |(S.corrector e).grad a y j|)
      ≤ ENNReal.ofReal ((1 + A) + A * Z₀ a) := by
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_add_left (hwm.ennreal_ofReal.mul_const _), lintegral_mul_const _
      hwm.ennreal_ofReal, lintegral_const_mul _
      (f := fun y => ENNReal.ofReal (w y) * ENNReal.ofReal (columnEnergy S a y))
      (hwm.ennreal_ofReal.mul (measurable_columnEnergy_apply S a).ennreal_ofReal),
      lintegral_euclideanHeatKernel_sub ht0 z, one_mul,
      ENNReal.ofReal_add (by positivity) (mul_nonneg hA.le (hZ₀0 a)), ENNReal.ofReal_mul hA.le]
    gcongr
  have hGm : Measurable (fun y => (S.corrector e).grad a y j) :=
    (measurable_pi_apply j).comp ((S.corrector e).measurable_grad.comp
      (f := fun y : Vec 2 => (a, y)) measurable_prodMk_left)
  rw [heatSmooth_eq_integral_sub, integral_eq_lintegral_of_nonneg_ae
    (f := fun y => euclideanHeatKernel t (z - y) * |(S.corrector e).grad a y j|)
    (Eventually.of_forall fun y => mul_nonneg (euclideanHeatKernel_nonneg ht0.le _) (abs_nonneg _))
    (((measurable_euclideanHeatKernel t).comp (measurable_const.sub measurable_id)).mul
      hGm.abs).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (by positivity) (mul_nonneg hA.le (hZ₀0 a)))
    hlin

/-- **Almost sure integrability by Lemma A.4**: for `u ∈ L¹` and `T > 0`, if the Gaussian averages
`(Φ(T) ∗ |∂ⱼφ|)(z)` are `O_σ(C₁)` at every centre (`σ ≥ 1`), then `|u| (Φ(T) ∗ |∂ⱼφ|)` is almost
surely integrable. -/
theorem ae_integrable_mul_heatSmooth_absGrad [IsProbabilityMeasure P] (φ : Corrector P e)
    {σ C₁ T : ℝ} (hσ : 1 ≤ σ) (hT : 0 < T) {j : Fin 2}
    (hU : ∀ z : Vec 2, OsBound P (fun a => heatSmooth T (fun y => |φ.grad a y j|) z) σ C₁)
    {u : Vec 2 → ℝ} (hu : Integrable u) :
    ∀ᵐ a ∂P, Integrable (fun z => |u z| * ∫ y, euclideanHeatKernel T (z - y) * |φ.grad a y j|) := by
  have hC₁ : 0 < C₁ := (hU 0).scale_pos
  set v := hu.1.mk u
  have hvm : Measurable v := hu.1.stronglyMeasurable_mk.measurable
  have hvi : Integrable v := hu.congr hu.1.ae_eq_mk
  set X : Vec 2 → CoefficientField 2 Λ → ℝ :=
    fun z a => |v z| * heatSmooth T (fun y => |φ.grad a y j|) z with hXdef
  set θ : Vec 2 → ℝ := fun z => (|v z| + euclideanHeatKernel 1 z) * C₁ with hθdef
  have h2 : Measurable (fun p : Vec 2 × CoefficientField 2 Λ =>
      heatSmooth T (fun y => |φ.grad p.2 y j|) p.1) :=
    (measurable_heatSmooth_absGrad φ j).comp
      (f := fun p : Vec 2 × CoefficientField 2 Λ => (p.2, T, p.1)) (by fun_prop)
  have hXm : Measurable (Function.uncurry X) := (hvm.abs.comp measurable_fst).mul h2
  have hX0 : ∀ z a, 0 ≤ X z a := fun z a =>
    mul_nonneg (abs_nonneg _) (heatSmooth_abs_nonneg hT.le _ z)
  have hX : ∀ z, OsBound P (X z) σ (θ z) := fun z =>
    ((hU z).const_mul (add_pos_of_nonneg_of_pos (abs_nonneg (v z))
      (euclideanHeatKernel_pos one_pos z))).of_le (hXm.comp
        (f := fun a : CoefficientField 2 Λ => (z, a)) (by fun_prop)) fun a =>
          mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_right (euclideanHeatKernel_nonneg zero_le_one z))
            (heatSmooth_abs_nonneg hT.le _ z)
  have hθm : Measurable θ := (hvm.abs.add (measurable_euclideanHeatKernel 1)).mul_const C₁
  have hθi : Integrable θ := (hvi.abs.add (integrable_euclideanHeatKernel one_pos)).mul_const C₁
  have hθpos : 0 < ∫ z, θ z := by
    refine lt_of_lt_of_le ?_ (integral_mono ((integrable_euclideanHeatKernel (d := 2)
      one_pos).mul_const C₁) hθi fun z => mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (abs_nonneg (v z))) hC₁.le)
    rw [integral_mul_const, integral_euclideanHeatKernel one_pos, one_mul]
    exact hC₁
  filter_upwards [(osBound_integral (P := P) hσ hXm hX0 hθm hθi hθpos hX).1] with a ha
  refine ha.congr ?_
  filter_upwards [hu.1.ae_eq_mk] with z hz
  simp only [hXdef]
  rw [heatSmooth_eq_integral_sub, hz]

/-! ## The piece `t ∈ (1, T)` (AKM.txt 12118–12138) -/

/-- `∫_{(1, T]} max(1, t)^{-1/2} dt = 2(√T − 1)`. -/
theorem integral_Ioc_inv_sqrt {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in Ioc 1 T, (Real.sqrt (max 1 t))⁻¹ = 2 * (Real.sqrt T - 1) := by
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t => t ^ (-(1 / 2 : ℝ))) fun t ht => by
      simp only
      rw [max_eq_right ht.1.le, Real.sqrt_eq_rpow, Real.rpow_neg (by linarith [ht.1])],
    ← intervalIntegral.integral_of_le hT, integral_rpow (Or.inl (by norm_num)),
    show (-(1 / 2 : ℝ) + 1) = 1 / 2 by norm_num, Real.one_rpow, ← Real.sqrt_eq_rpow]
  ring

/-- **The piece `t ∈ (1, T)`** (AKM.txt 12118–12138, as printed). Let `1 < T`, `u ∈ L¹` with
weak gradient `Du ∈ L¹`, (4.2) at every scale `≥ 1` (`GradBound`, `s ≥ 1`), and the almost sure
integrabilities of the heat-flow identity on `[1, T]`. Then `u (F₁ − F_T)` is almost surely
integrable and, for every `ρ > 0`,

  `|∫ u (φ ∗ Φ(1) − φ ∗ Φ(T))| ≤ O_s(2 C₀ √T (∑ⱼ ‖∂ⱼu‖_{L¹} + ρ))`.

The identity `∫ u (F₁ − F_T) = ∫_1^T ∫ ∇u · (Φ(t) ∗ ∇φ) dt` (`integral_mul_heatSmooth_sub_eq`),
`|Φ(t) ∗ ∂ⱼφ| ≤ |∫ Φ_{·,√t} ∇φ| = O_s(C₀ t^{-1/2})`, and Lemma A.4 in `(t, y)` with the weight
`(∑ⱼ |∂ⱼu(y)| + ρ Φ(1, y)) C₀ t^{-1/2}` (the term `ρ Φ(1, ·)` keeps the weight positive);
`∫_1^T t^{-1/2} dt ≤ 2√T`. -/
theorem aeOsBound_pieceOne [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ) (φ : Corrector P e)
    {s C₀ : ℝ} (hs : 1 ≤ s) (hG : GradBound φ s C₀) {u : Vec 2 → ℝ} {Du : Vec 2 → Vec 2}
    (hw : HasWeakGradient univ u Du) (hu : Integrable u)
    (hDu : ∀ j, Integrable (fun z => Du z j)) {T ρ : ℝ} (hT : 1 < T) (hρ : 0 < ρ)
    (hh : ∀ᵐ a ∂P, ∀ j : Fin 2,
      Integrable (fun z => |u z| * ∫ y, euclideanHeatKernel (2 * T) (z - y) * |φ.grad a y j|) ∧
      Integrable (fun z => |Du z j| *
        ∫ y, euclideanHeatKernel (2 * T) (z - y) * |φ.grad a y j|)) :
    (∀ᵐ a ∂P, Integrable (fun z => u z *
        (heatSmooth 1 (φ.potential a) z - heatSmooth T (φ.potential a) z))) ∧
      AEOsBound P (fun a => |∫ z, u z *
        (heatSmooth 1 (φ.potential a) z - heatSmooth T (φ.potential a) z)|) s
        (2 * C₀ * Real.sqrt T * ((∑ j, ∫ z, |Du z j|) + ρ)) := by
  have hC₀ : 0 < C₀ := by
    have := (hG 0 1 le_rfl).2.2.2.1
    rwa [inv_one, mul_one] at this
  have hDv' : ∀ j : Fin 2, ∃ v : Vec 2 → ℝ, Measurable v ∧ (fun z => Du z j) =ᵐ[volume] v :=
    fun j => ⟨_, (hDu j).1.stronglyMeasurable_mk.measurable, (hDu j).1.ae_eq_mk⟩
  choose Dv hDvm hDv using hDv'
  have hDvi : ∀ j, Integrable (fun z => |Dv j z|) := fun j => ((hDu j).congr (hDv j)).abs
  set A : Vec 2 → ℝ := fun z => (∑ j, |Dv j z|) + ρ * euclideanHeatKernel 1 z with hAdef
  set B : ℝ → ℝ := fun t => C₀ * (Real.sqrt (max 1 t))⁻¹ with hBdef
  set X : ℝ × Vec 2 → CoefficientField 2 Λ → ℝ := fun p a =>
    ∑ j, |Dv j p.2| * |heatSmooth (max 1 p.1) (fun y => φ.grad a y j) p.2| with hXdef
  set θ : ℝ × Vec 2 → ℝ := fun p => B p.1 * A p.2 with hθdef
  have hAm : Measurable A := (Finset.measurable_sum _ fun j _ => (hDvm j).abs).add
    (measurable_const.mul (measurable_euclideanHeatKernel 1))
  have hA0 : ∀ z, 0 < A z := fun z => add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun j _ => abs_nonneg _) (mul_pos hρ (euclideanHeatKernel_pos one_pos z))
  have hBc : Continuous B := continuous_const.mul ((Real.continuous_sqrt.comp
    (continuous_const.max continuous_id)).inv₀ fun t => (Real.sqrt_pos.mpr
      (lt_of_lt_of_le one_pos (le_max_left 1 t))).ne')
  have hXm : Measurable (Function.uncurry X) := by
    show Measurable (fun q : (ℝ × Vec 2) × CoefficientField 2 Λ =>
      ∑ j, |Dv j q.1.2| * |heatSmooth (max 1 q.1.1) (fun y => φ.grad q.2 y j) q.1.2|)
    refine Finset.measurable_sum _ fun j _ => ?_
    have h2 : Measurable (fun q : (ℝ × Vec 2) × CoefficientField 2 Λ =>
        heatSmooth (max 1 q.1.1) (fun y => φ.grad q.2 y j) q.1.2) :=
      (measurable_heatSmooth_grad φ j).comp
        (f := fun q : (ℝ × Vec 2) × CoefficientField 2 Λ => (q.2, max 1 q.1.1, q.1.2))
        (by fun_prop)
    exact ((hDvm j).abs.comp (f := fun q : (ℝ × Vec 2) × CoefficientField 2 Λ => q.1.2)
      (by fun_prop)).mul h2.abs
  have hX0 : ∀ p a, 0 ≤ X p a := fun p a =>
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hX : ∀ p, OsBound P (X p) s (θ p) := by
    intro p
    have h1 : 1 ≤ Real.sqrt (max 1 p.1) := Real.one_le_sqrt.mpr (le_max_left _ _)
    obtain ⟨hi, hb⟩ := hG p.2 _ h1
    have hN := (hb.osBound_of_measurable
      (measurable_euclideanNorm_integral_heatKernel_grad φ p.2 _)).const_mul (hA0 p.2)
    refine (hN.of_le_ae (hXm.comp (f := fun a : CoefficientField 2 Λ => (p, a)) (by fun_prop))
      ?_).mono_scale (le_of_eq (by simp only [hθdef, hBdef]; ring))
    filter_upwards [hi] with a ha
    set N := euclideanNorm (∫ y, heatKernel p.2 (Real.sqrt (max 1 p.1)) y • φ.grad a y)
    have hk : ∀ j, |heatSmooth (max 1 p.1) (fun y => φ.grad a y j) p.2| ≤ N := fun j =>
      abs_heatSmooth_le_euclideanNorm (zero_le_one.trans (le_max_left _ _)) p.2 ha j
    show (∑ j, |Dv j p.2| * |heatSmooth (max 1 p.1) (fun y => φ.grad a y j) p.2|) ≤ A p.2 * N
    calc (∑ j, |Dv j p.2| * |heatSmooth (max 1 p.1) (fun y => φ.grad a y j) p.2|)
        ≤ ∑ j, |Dv j p.2| * N :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hk j) (abs_nonneg _)
      _ = (∑ j, |Dv j p.2|) * N := (Finset.sum_mul _ _ _).symm
      _ ≤ A p.2 * N := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
          (mul_nonneg hρ.le (euclideanHeatKernel_nonneg zero_le_one _))) (euclideanNorm_nonneg _)
  have hθm : Measurable θ := (hBc.measurable.comp measurable_fst).mul (hAm.comp measurable_snd)
  have hBi : Integrable B (volume.restrict (Ioc 1 T)) :=
    (hBc.integrableOn_Icc (a := 1) (b := T)).mono_set Ioc_subset_Icc_self
  have hAi : Integrable A := (integrable_finsetSum _ fun j _ => hDvi j).add
    ((integrable_euclideanHeatKernel one_pos).const_mul ρ)
  have hθi : Integrable θ ((volume.restrict (Ioc 1 T)).prod volume) := hBi.mul_prod hAi
  have hAint : ∫ z, A z = (∑ j, ∫ z, |Du z j|) + ρ := by
    rw [integral_add (integrable_finsetSum _ fun j _ => hDvi j)
      ((integrable_euclideanHeatKernel one_pos).const_mul ρ),
      integral_finsetSum _ (fun j _ => hDvi j), integral_const_mul,
      integral_euclideanHeatKernel one_pos, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
    filter_upwards [hDv j] with z hz
    rw [hz]
  have hθint : ∫ p, θ p ∂((volume.restrict (Ioc 1 T)).prod volume) =
      C₀ * (2 * (Real.sqrt T - 1)) * ((∑ j, ∫ z, |Du z j|) + ρ) := by
    show ∫ p, B p.1 * A p.2 ∂((volume.restrict (Ioc 1 T)).prod volume) = _
    rw [integral_prod_mul (f := B) (g := A), hAint, hBdef, integral_const_mul,
      integral_Ioc_inv_sqrt hT.le]
  have hS : 0 ≤ (∑ j, ∫ z, |Du z j|) + ρ :=
    add_nonneg (Finset.sum_nonneg fun j _ => integral_nonneg fun z => abs_nonneg _) hρ.le
  have hsq : 1 < Real.sqrt T := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt zero_le_one hT
  have hθpos : 0 < ∫ p, θ p ∂((volume.restrict (Ioc 1 T)).prod volume) := by
    rw [hθint]
    have : 0 < (∑ j, ∫ z, |Du z j|) + ρ :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ => integral_nonneg fun z => abs_nonneg _)
        hρ
    have : 0 < Real.sqrt T - 1 := by linarith
    positivity
  obtain ⟨hae, hY⟩ := osBound_integral (P := P)
    (μ := (volume.restrict (Ioc 1 T)).prod volume) hs hXm hX0 hθm hθi hθpos hX
  set K : CoefficientField 2 Λ → ℝ := fun a =>
    ∫ t in Ioc 1 T, ∫ z, ∑ j, Dv j z * heatSmooth t (fun y => φ.grad a y j) z with hKdef
  have hKm : Measurable K := by
    have h1 : Measurable (fun q : (CoefficientField 2 Λ × ℝ) × Vec 2 =>
        ∑ j, Dv j q.2 * heatSmooth q.1.2 (fun y => φ.grad q.1.1 y j) q.2) :=
      Finset.measurable_sum _ fun j _ => ((hDvm j).comp
        (f := fun q : (CoefficientField 2 Λ × ℝ) × Vec 2 => q.2) (by fun_prop)).mul
        ((measurable_heatSmooth_grad φ j).comp
          (f := fun q : (CoefficientField 2 Λ × ℝ) × Vec 2 => (q.1.1, q.1.2, q.2)) (by fun_prop))
    have h2 := (h1.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec 2)))).measurable
    exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc 1 T))).measurable
  have hpath : ∀ᵐ a ∂P, Integrable (fun z => u z *
      (heatSmooth 1 (φ.potential a) z - heatSmooth T (φ.potential a) z)) ∧
      ∫ z, u z * (heatSmooth 1 (φ.potential a) z - heatSmooth T (φ.potential a) z) = K a ∧
      |K a| ≤ ∫ p, X p a ∂((volume.restrict (Ioc 1 T)).prod volume) := by
    filter_upwards [φ.ae_heatCalculusData hΛ, hh, hae] with a H hha hXa
    obtain ⟨hint, heq⟩ := integral_mul_heatSmooth_sub_eq H hw hu hDu one_pos hT.le
      (fun j => (hha j).1) (fun j => (hha j).2)
    refine ⟨hint, ?_, ?_⟩
    · rw [heq, intervalIntegral.integral_of_le hT.le]
      simp only [hKdef]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hDv] with z hz
      exact Finset.sum_congr rfl fun j _ => by rw [hz j]
    · rw [integral_prod _ hXa, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hXa.integral_prod_left ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hXa.prod_right_ae] with t ht hti
      refine norm_integral_le_of_norm_le hti (Eventually.of_forall fun z => ?_)
      show ‖∑ j, Dv j z * heatSmooth t (fun y => φ.grad a y j) z‖ ≤
        ∑ j, |Dv j z| * |heatSmooth (max 1 t) (fun y => φ.grad a y j) z|
      rw [Real.norm_eq_abs, max_eq_right ht.1.le]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [abs_mul]
  have hKae : (fun a => |∫ z, u z *
      (heatSmooth 1 (φ.potential a) z - heatSmooth T (φ.potential a) z)|) =ᵐ[P]
      fun a => |K a| := by
    filter_upwards [hpath] with a ha
    rw [ha.2.1]
  refine ⟨hpath.mono fun a ha => ha.1, ?_⟩
  refine (AEOsBound.of_le_ae ⟨hY.1.aemeasurable, hY.2⟩
    (hKm.abs.aemeasurable.congr hKae.symm) ?_).mono_scale ?_
  · filter_upwards [hpath] with a ha
    rw [ha.2.1]
    exact ha.2.2
  · rw [hθint]
    nlinarith [mul_nonneg hC₀.le hS]

end Remark428

end QSH
