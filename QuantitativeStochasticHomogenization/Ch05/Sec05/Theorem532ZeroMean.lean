import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Smoothed
import QuantitativeStochasticHomogenization.Ch05.Sec05.HelmholtzDecay
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimatesAll
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43

/-!
# Theorem 5.32, step 5: (5.142) and (5.143) for the Helmholtz potential

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.5, proof of Theorem 5.32, AKM 15079-15110.

For `F` of zero mean with the Helmholtz–Hodge decomposition `F = ā∇h + g` (5.139), the book
writes, with `w = φ_e ∗ Φ_{r^η}`,

* by Lemma 5.36 and (4.1): `∫ ∇h·(ā + b_{r^η})[e + ∇w] = O_s(C r^{-η(d/2+κ)})`;
* an integration by parts: `∫ ∇h·āe = 0`;
* (5.142), by Lemma 5.24 and Theorem 4.1: `|∫ ∇h·b_{r^η}∇w| ≤ O_{s/2}(C r^{-ηd})`;
* hence (5.143): `|∫ ā∇h·∇w + ∫ ∇h·b_{r^η}e| ≤ O_s(C r^{-η(d/2+κ)}) + O_{s/2}(C r^{-ηd})`
  (the sign `+` of ruling R3, item 3).

As in `lemma_5_36_rescaled` (the corrected scaling), the integrals are taken at `ψ = h(·/r)` and
multiplied by `r^{1-d/2}`: `r^{d/2} ∫ ā∇h(x)·∇w(rx) dx = r^{1-d/2} ∫ ā∇ψ·∇w`
(`scaled_homogenizedCorrectorPairing_eq`), and `‖∇ψ‖_{L¹} = r^{d-1} ‖∇h‖_{L¹}`.

Contents:
* `osBound_integral_mul_lemma536_integrable`: Lemma A.4 against `G dx` also gives the almost sure
  integrability of `x ↦ G(x) X(x)`;
* the three integrals of (5.143) (`homogenizedCorrectorPairing`, `coarsenedCoefficientPairing`)
  and of (5.142) (`coarsenedCorrectorPairing`);
* Lemma 5.24 and (4.2) for the jointly measurable versions of `b_ρ(x)` and `∇w(x)` at every centre;
* (5.142): `coarsenedCorrectorPairing_aeOsBound` and its rescaled form at `ψ = h(·/r)`, `ρ = r^η`;
* the identity `∫ ā∇ψ·∇w + ∫ ∇ψ·b e = pairing − ∫ ∇ψ·b∇w` when `∫ ∇ψ·āe = 0`
  (`ae_homogenizedCorrectorPairing_add_eq`);
* (5.143): `theorem_5_32_eq_5_143` for any `h` with the hypotheses of Lemma 5.36 and `∫ ∇h = 0`,
  and `theorem_5_32_eq_5_143_helmholtz` for the Helmholtz potential of a mean-zero `F`.
-/

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## Lemma A.4 against `G dx`, with the integrability -/

/-- **Lemma A.4 against `G dx`, integrability**: under the hypotheses of
`osBound_integral_mul_lemma536`, `x ↦ G(x) X(x, ω)` is integrable for almost every `ω`. -/
theorem osBound_integral_mul_lemma536_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Vec d → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGi : Integrable G) (hGp : 0 < ∫ x, G x) {X : Vec d → Ω → ℝ}
    (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ x ω, 0 ≤ X x ω) {s θ : ℝ} (hθ : 0 < θ)
    (hX : ∀ x, OsBound P (X x) s θ) :
    ∀ᵐ ω ∂P, Integrable fun x => G x * X x ω := by
  set μ : Measure (Vec d) := volume.withDensity fun x => ((G x).toNNReal : ℝ≥0∞) with hμ
  have hμuniv : μ Set.univ = ENNReal.ofReal (∫ x, G x) := by
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall hG0)]
    rfl
  have : IsFiniteMeasure μ := ⟨by rw [hμuniv]; exact ENNReal.ofReal_lt_top⟩
  have hθint : ∫ _x, θ ∂μ = θ * ∫ x, G x := by
    rw [integral_const, smul_eq_mul, measureReal_def, hμuniv,
      ENNReal.toReal_ofReal (integral_nonneg hG0)]
    ring
  have hθpos : 0 < ∫ _x, θ ∂μ := by
    rw [hθint]
    exact mul_pos hθ hGp
  filter_upwards [(osBound_integral_lemmaA4 (μ := μ) hXm hX0 measurable_const
    (integrable_const _) hθpos hX).1] with ω hω
  rw [hμ, integrable_withDensity_iff_integrable_smul hGm.real_toNNReal] at hω
  refine hω.congr (Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hG0 x)]

/-! ## The integrals of (5.142)–(5.143) -/

section Pairings

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) (e : Vec d) (ρ : ℝ)
  (ψ : Vec d → ℝ) (a : CoefficientField d Λ)

/-- `∫ ā∇ψ(x)·∇(φ_e ∗ Φ_ρ)(x) dx`, the first integral of (5.143). -/
def homogenizedCorrectorPairing : ℝ :=
  ∫ x, dot (S.homogenized.mulVec (gradient ψ x)) (correctorHeatGradient S e ρ a x)

/-- `∫ ∇ψ(x)·b_ρ(x)e dx`, the second integral of (5.143). -/
def coarsenedCoefficientPairing : ℝ :=
  ∫ x, dot (gradient ψ x) ((coarsenedCoefficient a S.homogenized x ρ).mulVec e)

/-- `∫ ∇ψ(x)·b_ρ(x)∇(φ_e ∗ Φ_ρ)(x) dx`, the left side of (5.142). -/
def coarsenedCorrectorPairing : ℝ :=
  ∫ x, dot (gradient ψ x)
    ((coarsenedCoefficient a S.homogenized x ρ).mulVec (correctorHeatGradient S e ρ a x))

end Pairings

/-! ## The versions of `b_ρ(x)` and `∇(φ_e ∗ Φ_ρ)(x)` -/

section Versions

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)

theorem measurable_matrixSize_coarsenedCoefficientVersion_uncurry (A : Mat d) (r : ℝ) :
    Measurable fun w : CoefficientField d Λ × Vec d =>
      matrixSize (coarsenedCoefficientVersion S A w.2 r w.1) := by
  unfold matrixSize
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun k _ =>
      (measurable_coarsenedCoefficientVersion_uncurry S A r j k).pow_const 2)

theorem measurable_euclideanNorm_lemma536AverageVersion_sub_uncurry (e : Vec d) (r : ℝ) :
    Measurable fun w : CoefficientField d Λ × Vec d =>
      euclideanNorm (lemma536AverageVersion S e r w.2 w.1 - e) :=
  continuous_euclideanNorm'.measurable.comp
    ((measurable_lemma536AverageVersion_uncurry S e r).sub_const e)

variable {S} {e : Vec d} {a : CoefficientField d Λ}

/-- On the event of Lemma 5.36, `∇(φ_e ∗ Φ_r)(x)` is the version `∑ eᵢ ∫ Φ_{x,r} Wᵢ` minus `e`. -/
theorem Lemma536Event.correctorHeatGradient_eq (h : Lemma536Event S e a) {r : ℝ} (hr : 0 < r)
    (x : Vec d) : correctorHeatGradient S e r a x = lemma536AverageVersion S e r x a - e := by
  have hint := fun i => h.energy i x r hr
  rw [correctorHeatGradient_eq_integral S e hr a h.heat x, eq_sub_iff_add_eq']
  have hg := h.heat.integrable_heatKernel_smul_grad x hr
  have hc : Integrable fun y => heatKernel x r y • e :=
    (integrable_heatKernel x hr).smul_const e
  calc e + ∫ y, heatKernel x r y • (S.corrector e).grad a y
      = ∫ y, heatKernel x r y • (e + (S.corrector e).grad a y) := by
        simp only [smul_add]
        rw [integral_add hc hg, integral_heatKernel_smul_const x hr e]
    _ = ∫ y, heatKernel x r y • correctedField S a e y :=
        integral_congr_ae (h.field.mono fun y hy => by simp only at hy ⊢; rw [hy])
    _ = _ := integral_heatKernel_smul_correctedField S x hr hint e

/-- On the event of Lemma 5.36, `b_r(x)` is its version. -/
theorem Lemma536Event.coarsenedCoefficient_eq (h : Lemma536Event S e a) {r : ℝ} (hr : 0 < r)
    (x : Vec d) : coarsenedCoefficient a S.homogenized x r =
      coarsenedCoefficientVersion S S.homogenized x r a :=
  coarsenedCoefficient_eq_version S S.homogenized x hr (fun i => h.energy i x r hr) h.corrected

end Versions

/-- **Lemma 5.24, (5.63), for the version of `b_ρ(x)`**: `|b̃_ρ(x)| ≤ O_s(C ρ^{-d/2})` at every
centre, with `b̃` measurable. -/
theorem osBound_matrixSize_coarsenedCoefficientVersion (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (x : Vec d) (ρ : ℝ), 1 ≤ ρ →
        OsBound P (fun a => matrixSize (coarsenedCoefficientVersion S S.homogenized x ρ a)) s
          (C * ρ ^ (-(d : ℝ) / 2)) := by
  obtain ⟨C, hC, h524⟩ := lemma_5_24 hd hΛ hs0 hs2
  refine ⟨C, hC, fun P hP S x ρ hρ => ?_⟩
  have := hP.1
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨Y, hY, hYb⟩ := (h524 P hP S x ρ hρ).1.exists_osBound
  have h2 : (fun a => matrixSize (coarsenedCoefficientVersion S S.homogenized x ρ a)) =ᵐ[P] Y := by
    filter_upwards [ae_lemma536Event S 0 hd hΛ hP, hY] with a ha hya
    rw [← ha.coarsenedCoefficient_eq hρ0 x]
    exact hya
  obtain ⟨-, hs, hθ, hint⟩ := hYb.aeOsBound_of_ae_eq h2
  refine ⟨?_, hs, hθ, hint⟩
  have hm := (measurable_matrixSize_coarsenedCoefficientVersion_uncurry S S.homogenized ρ).comp
    (measurable_prodMk_right (y := x))
  simpa only [Function.comp_def] using hm

/-- **Theorem 4.1, (4.2), for the version of `∇(φ_e ∗ Φ_ρ)(x)`**: `|∇w̃(x)| ≤ O_s(C ρ^{-d/2})` at
every centre, with `∇w̃` measurable. -/
theorem osBound_lemma536AverageVersion_sub (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (ρ : ℝ), 1 ≤ ρ →
        OsBound P (fun a => euclideanNorm (lemma536AverageVersion S e ρ x a - e)) s
          (C * ρ ^ (-(d : ℝ) / 2)) := by
  obtain ⟨C, hC, h41⟩ := theorem_4_1_gradient hd hΛ hs0 hs2
  refine ⟨C, hC, fun P hP S e he x ρ hρ => ?_⟩
  have := hP.1
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨Y, hY, hYb⟩ := (h41 P hP S e he x ρ hρ).2.exists_osBound
  have h2 : (fun a => euclideanNorm (lemma536AverageVersion S e ρ x a - e)) =ᵐ[P] Y := by
    filter_upwards [ae_lemma536Event S e hd hΛ hP, hY] with a ha hya
    rw [← ha.correctorHeatGradient_eq hρ0 x, correctorHeatGradient_eq_integral S e hρ0 a ha.heat x]
    exact hya
  obtain ⟨-, hs, hθ, hint⟩ := hYb.aeOsBound_of_ae_eq h2
  refine ⟨?_, hs, hθ, hint⟩
  have hm := (measurable_euclideanNorm_lemma536AverageVersion_sub_uncurry S e ρ).comp
    (measurable_prodMk_right (y := x))
  simpa only [Function.comp_def] using hm

/-! ## (5.142) -/

/-- The product `|b̃_ρ(x)| |∇w̃(x)|` of (5.142), jointly measurable in `(x, a)`. -/
theorem measurable_coarsenedCorrectorProduct_uncurry {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (ρ : ℝ) :
    Measurable (Function.uncurry fun (x : Vec d) (a : CoefficientField d Λ) =>
      matrixSize (coarsenedCoefficientVersion S S.homogenized x ρ a) *
        euclideanNorm (lemma536AverageVersion S e ρ x a - e)) := by
  have h := ((measurable_matrixSize_coarsenedCoefficientVersion_uncurry S S.homogenized ρ).mul
    (measurable_euclideanNorm_lemma536AverageVersion_sub_uncurry S e ρ)).comp measurable_swap
  exact h

/-- The swap of a jointly measurable version: `x ↦ f(x, a)` from `(a, x) ↦ f(x, a)`. -/
private theorem measurable_uncurry_of_swap {f : Vec d → CoefficientField d Λ → ℝ}
    (hf : Measurable fun w : CoefficientField d Λ × Vec d => f w.2 w.1) :
    Measurable (Function.uncurry f) :=
  hf.comp measurable_swap

/-- **The (5.142) bound, the probabilistic inputs**: for `s ∈ (0, 2)`, with `G = |∇ψ|`:
almost surely `x ↦ G|b̃_ρ||∇w̃|`, `x ↦ G|∇w̃|` and `x ↦ G|b̃_ρ|` are integrable, and
`∫ G|b̃_ρ||∇w̃| ≤ O_{s/2}(C ρ^{-d} ‖∇ψ‖_{L¹})` (Lemma 5.24, (4.2), Lemma A.3 (ii), Lemma A.4). -/
theorem coarsenedCorrectorProduct_bounds (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 → ∀ ρ : ℝ, 1 ≤ ρ →
      ∀ G : Vec d → ℝ, Measurable G → (∀ x, 0 ≤ G x) → Integrable G → 0 < ∫ x, G x →
        (∀ᵐ a ∂P, Integrable (fun x => G x *
            (matrixSize (coarsenedCoefficientVersion S S.homogenized x ρ a) *
              euclideanNorm (lemma536AverageVersion S e ρ x a - e))) ∧
          Integrable (fun x => G x * euclideanNorm (lemma536AverageVersion S e ρ x a - e)) ∧
          Integrable (fun x => G x *
            matrixSize (coarsenedCoefficientVersion S S.homogenized x ρ a))) ∧
        OsBound P (fun a => ∫ x, G x *
            (matrixSize (coarsenedCoefficientVersion S S.homogenized x ρ a) *
              euclideanNorm (lemma536AverageVersion S e ρ x a - e))) (s / 2)
          (C * ρ ^ (-(d : ℝ)) * ∫ x, G x) := by
  obtain ⟨Cb, hCb, hb⟩ := osBound_matrixSize_coarsenedCoefficientVersion hd hΛ hs0 hs2
  obtain ⟨Cg, hCg, hg⟩ := osBound_lemma536AverageVersion_sub hd hΛ hs0 hs2
  refine ⟨lemmaA4Const (s / 2) * (Cb * Cg), mul_pos
    (zero_lt_one.trans_le (one_le_lemmaA4Const (by linarith))) (mul_pos hCb hCg),
    fun P hP S e he ρ hρ G hGm hG0 hGi hGp => ?_⟩
  have := hP.1
  have hρ0 : 0 < ρ := by linarith
  have hρd : 0 < ρ ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hρ0 _
  have hss : s * s / (s + s) = s / 2 := by
    rw [div_eq_div_iff (add_pos hs0 hs0).ne' two_ne_zero]
    ring
  have hθθ : Cb * ρ ^ (-(d : ℝ) / 2) * (Cg * ρ ^ (-(d : ℝ) / 2)) = Cb * Cg * ρ ^ (-(d : ℝ)) := by
    rw [mul_mul_mul_comm, ← Real.rpow_add hρ0]
    congr 2
    ring
  have hbx := fun x => hb P hP S x ρ hρ
  have hgx := fun x => hg P hP S e he x ρ hρ
  have hb0 : ∀ x a, 0 ≤ matrixSize (coarsenedCoefficientVersion S S.homogenized x ρ a) :=
    fun _ _ => Real.sqrt_nonneg _
  have hg0 : ∀ x a, 0 ≤ euclideanNorm (lemma536AverageVersion S e ρ x a - e) :=
    fun _ _ => Real.sqrt_nonneg _
  have hpx : ∀ x, OsBound P (fun a =>
      matrixSize (coarsenedCoefficientVersion S S.homogenized x ρ a) *
      euclideanNorm (lemma536AverageVersion S e ρ x a - e)) (s / 2) (Cb * Cg * ρ ^ (-(d : ℝ))) :=
    fun x => by
      have := (hbx x).mul (hgx x) (hb0 x) (hg0 x)
      rwa [hss, hθθ] at this
  have hθ : 0 < Cb * Cg * ρ ^ (-(d : ℝ)) := by positivity
  have hXm := measurable_coarsenedCorrectorProduct_uncurry S e ρ
  have hgm : Measurable (Function.uncurry fun (x : Vec d) (a : CoefficientField d Λ) =>
      euclideanNorm (lemma536AverageVersion S e ρ x a - e)) :=
    measurable_uncurry_of_swap (measurable_euclideanNorm_lemma536AverageVersion_sub_uncurry S e ρ)
  have hbm : Measurable (Function.uncurry fun (x : Vec d) (a : CoefficientField d Λ) =>
      matrixSize (coarsenedCoefficientVersion S S.homogenized x ρ a)) :=
    measurable_uncurry_of_swap
      (measurable_matrixSize_coarsenedCoefficientVersion_uncurry S S.homogenized ρ)
  refine ⟨?_, ?_⟩
  · filter_upwards [osBound_integral_mul_lemma536_integrable hGm hG0 hGi hGp hXm
        (fun x a => mul_nonneg (hb0 x a) (hg0 x a)) hθ hpx,
      osBound_integral_mul_lemma536_integrable hGm hG0 hGi hGp hgm hg0
        (mul_pos hCg hρd) hgx,
      osBound_integral_mul_lemma536_integrable hGm hG0 hGi hGp hbm hb0
        (mul_pos hCb hρd) hbx] with a h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · have h := osBound_integral_mul_lemma536 hGm hG0 hGi hGp hXm
      (fun x a => mul_nonneg (hb0 x a) (hg0 x a)) hθ hpx
    refine h.mono_scale (le_of_eq ?_)
    ring

/-- `dot (M v) w = dot v (Mᵀ w)`. -/
private theorem dot_mulVec_left_eq (M : Mat d) (v w : Vec d) :
    dot (M.mulVec v) w = dot v (M.transpose.mulVec w) := by
  change dotProduct (M.mulVec v) w = dotProduct v (M.transpose.mulVec w)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

/-- The integrand of `coarsenedCorrectorPairing` on the event, with the versions. -/
private theorem Lemma536Event.coarsenedCorrectorPairing_eq {P : Measure (CoefficientField d Λ)}
    {S : HomogenizationData P} {e : Vec d} {a : CoefficientField d Λ} (h : Lemma536Event S e a)
    {ρ : ℝ} (hρ : 0 < ρ) (ψ : Vec d → ℝ) :
    coarsenedCorrectorPairing S e ρ ψ a = ∫ x, dot (gradient ψ x)
      ((coarsenedCoefficientVersion S S.homogenized x ρ a).mulVec
        (lemma536AverageVersion S e ρ x a - e)) := by
  unfold coarsenedCorrectorPairing
  simp only [h.correctorHeatGradient_eq hρ, h.coarsenedCoefficient_eq hρ]

/-- `|∇ψ·M v| ≤ |∇ψ| |M| |v|`. -/
private theorem abs_dot_mulVec_le_matrixSize (g v : Vec d) (M : Mat d) :
    |dot g (M.mulVec v)| ≤ euclideanNorm g * (matrixSize M * euclideanNorm v) :=
  (abs_dot_le g _).trans (mul_le_mul_of_nonneg_left (euclideanNorm_mulVec_le M v)
    (Real.sqrt_nonneg _))

/-- **(5.142)**, by Lemma 5.24 and Theorem 4.1: for `s ∈ (0, 2)`, `e ∈ B₁`, `ρ ≥ 1` and
`ψ ∈ C¹` with `∇ψ ∈ L¹`, `∇ψ ≢ 0`, `|∫ ∇ψ·b_ρ∇(φ_e ∗ Φ_ρ)| ≤ O_{s/2}(C ρ^{-d} ‖∇ψ‖_{L¹})`. -/
theorem coarsenedCorrectorPairing_aeOsBound (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 → ∀ ρ : ℝ, 1 ≤ ρ →
      ∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ → Integrable (fun x => euclideanNorm (gradient ψ x)) →
        0 < ∫ x, euclideanNorm (gradient ψ x) →
        AEOsBound P (fun a => |coarsenedCorrectorPairing S e ρ ψ a|) (s / 2)
          (C * ρ ^ (-(d : ℝ)) * ∫ x, euclideanNorm (gradient ψ x)) := by
  obtain ⟨C, hC, hB⟩ := coarsenedCorrectorProduct_bounds hd hΛ hs0 hs2
  refine ⟨C, hC, fun P hP S e he ρ hρ ψ hψ hGi hGp => ?_⟩
  have := hP.1
  have hρ0 : 0 < ρ := by linarith
  have hgc := continuous_gradient_of_contDiff hψ
  have hGc : Continuous fun x => euclideanNorm (gradient ψ x) :=
    continuous_euclideanNorm'.comp hgc
  obtain ⟨hint, hbd⟩ := hB P hP S e he ρ hρ _ hGc.measurable (fun _ => Real.sqrt_nonneg _) hGi hGp
  -- the version of the pairing is measurable
  have hm : Measurable fun w : CoefficientField d Λ × Vec d => dot (gradient ψ w.2)
      ((coarsenedCoefficientVersion S S.homogenized w.2 ρ w.1).mulVec
        (lemma536AverageVersion S e ρ w.2 w.1 - e)) := by
    have h2 : Measurable fun w : CoefficientField d Λ × Vec d => gradient ψ w.2 :=
      hgc.measurable.comp measurable_snd
    have h3 : Measurable fun w : CoefficientField d Λ × Vec d =>
        lemma536AverageVersion S e ρ w.2 w.1 - e :=
      (measurable_lemma536AverageVersion_uncurry S e ρ).sub_const e
    have h1 : Measurable fun w : CoefficientField d Λ × Vec d =>
        (coarsenedCoefficientVersion S S.homogenized w.2 ρ w.1).mulVec
          (lemma536AverageVersion S e ρ w.2 w.1 - e) := by
      refine measurable_pi_iff.mpr fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_fun_sum _ fun j _ =>
        (measurable_coarsenedCoefficientVersion_uncurry S S.homogenized ρ i j).mul
          (measurable_pi_iff.mp h3 j)
    simp only [dot]
    exact Finset.measurable_fun_sum _ fun k _ =>
      (measurable_pi_iff.mp h2 k).mul (measurable_pi_iff.mp h1 k)
  have hev := ae_lemma536Event S e hd hΛ hP
  have hmeas : AEMeasurable (coarsenedCorrectorPairing S e ρ ψ) P :=
    ⟨_, (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable,
      by filter_upwards [hev] with a ha; exact ha.coarsenedCorrectorPairing_eq hρ0 ψ⟩
  have hle : ∀ᵐ a ∂P, |coarsenedCorrectorPairing S e ρ ψ a| ≤ ∫ x, euclideanNorm (gradient ψ x) *
      (matrixSize (coarsenedCoefficientVersion S S.homogenized x ρ a) *
        euclideanNorm (lemma536AverageVersion S e ρ x a - e)) := by
    filter_upwards [hev, hint] with a ha hia
    rw [ha.coarsenedCorrectorPairing_eq hρ0 ψ]
    refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) hia.1 (Eventually.of_forall fun x => ?_))
    exact abs_dot_mulVec_le_matrixSize _ _ _
  exact ((hbd.aeOsBound_of_ae_eq EventuallyEq.rfl).of_le_ae hmeas.abs hle)

/-! ## The identity behind (5.143) -/

/-- Measurability of `x ↦ g(x)·M(x)u(x)`. -/
private theorem measurable_dot_mulVec {g u : Vec d → Vec d} {M : Vec d → Mat d}
    (hg : Measurable g) (hM : ∀ i j, Measurable fun x => M x i j) (hu : Measurable u) :
    Measurable fun x => dot (g x) ((M x).mulVec (u x)) := by
  have h1 : Measurable fun x => (M x).mulVec (u x) := by
    refine measurable_pi_iff.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.measurable_fun_sum _ fun j _ => (hM i j).mul (measurable_pi_iff.mp hu j)
  simp only [dot]
  exact Finset.measurable_fun_sum _ fun k _ =>
    (measurable_pi_iff.mp hg k).mul (measurable_pi_iff.mp h1 k)

/-- **The identity behind (5.143)**: on the event of Lemma 5.36, if `∫ ∇ψ·āe = 0` and the
integrals below converge absolutely,
`∫ ā∇ψ·∇w + ∫ ∇ψ·b_ρ e = ∫ ∇ψ·(ā + b_ρ)[e + ∇w] − ∫ ∇ψ·b_ρ∇w`, `w = φ_e ∗ Φ_ρ`. -/
theorem Lemma536Event.homogenizedCorrectorPairing_add_eq {P : Measure (CoefficientField d Λ)}
    {S : HomogenizationData P} {e : Vec d} {a : CoefficientField d Λ} (h : Lemma536Event S e a)
    {ρ : ℝ} (hρ : 0 < ρ) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hGi : Integrable fun x => euclideanNorm (gradient ψ x))
    (hmean : ∫ x, dot (gradient ψ x) (S.homogenized.mulVec e) = 0)
    (h1 : Integrable fun x => euclideanNorm (gradient ψ x) *
      (matrixSize (coarsenedCoefficientVersion S S.homogenized x ρ a) *
        euclideanNorm (lemma536AverageVersion S e ρ x a - e)))
    (h2 : Integrable fun x => euclideanNorm (gradient ψ x) *
      euclideanNorm (lemma536AverageVersion S e ρ x a - e))
    (h3 : Integrable fun x => euclideanNorm (gradient ψ x) *
      matrixSize (coarsenedCoefficientVersion S S.homogenized x ρ a)) :
    homogenizedCorrectorPairing S e ρ ψ a + coarsenedCoefficientPairing S e ρ ψ a =
      lemma536Pairing S e ρ ψ a - coarsenedCorrectorPairing S e ρ ψ a := by
  have hgm : Measurable fun x => gradient ψ x := (continuous_gradient_of_contDiff hψ).measurable
  have hBm : ∀ i j, Measurable fun x => coarsenedCoefficientVersion S S.homogenized x ρ a i j :=
    fun i j => by
      have hm := (measurable_coarsenedCoefficientVersion_uncurry S S.homogenized ρ i j).comp
        (measurable_prodMk_left (x := a))
      simpa only [Function.comp_def] using hm
  have hvm : Measurable fun x => lemma536AverageVersion S e ρ x a - e := by
    have hm := (measurable_lemma536AverageVersion_uncurry S e ρ).comp
      (measurable_prodMk_left (x := a))
    simpa only [Function.comp_def] using hm.sub_const e
  have hcm : ∀ i j, Measurable fun _ : Vec d => S.homogenized i j := fun _ _ => measurable_const
  -- the four integrands
  have i1 : Integrable fun x => dot (gradient ψ x) (S.homogenized.mulVec e) := by
    refine (hGi.mul_const (euclideanNorm (S.homogenized.mulVec e))).mono'
      (measurable_dot_mulVec hgm hcm measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_dot_le _ _
  have i2 : Integrable fun x => dot (gradient ψ x)
      (S.homogenized.mulVec (lemma536AverageVersion S e ρ x a - e)) := by
    refine (h2.const_mul (matrixSize S.homogenized)).mono'
      (measurable_dot_mulVec hgm hcm hvm).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_dot_mulVec_le_matrixSize _ _ _).trans (le_of_eq ?_)
    ring
  have i3 : Integrable fun x => dot (gradient ψ x)
      ((coarsenedCoefficientVersion S S.homogenized x ρ a).mulVec e) := by
    refine (h3.mul_const (euclideanNorm e)).mono'
      (measurable_dot_mulVec hgm hBm measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_dot_mulVec_le_matrixSize _ _ _).trans (le_of_eq ?_)
    ring
  have i4 : Integrable fun x => dot (gradient ψ x)
      ((coarsenedCoefficientVersion S S.homogenized x ρ a).mulVec
        (lemma536AverageVersion S e ρ x a - e)) := by
    refine h1.mono' (measurable_dot_mulVec hgm hBm hvm).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact abs_dot_mulVec_le_matrixSize _ _ _
  -- the integrals in the versions
  have hsplit : ∀ (g v : Vec d) (B : Mat d), dot g ((S.homogenized + B).mulVec (e + v)) =
      dot g (S.homogenized.mulVec e) + dot g (S.homogenized.mulVec v) + dot g (B.mulVec e) +
        dot g (B.mulVec v) := fun g v B => by
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, dot, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  have eP : lemma536Pairing S e ρ ψ a = ∫ x, (dot (gradient ψ x) (S.homogenized.mulVec e) +
      dot (gradient ψ x) (S.homogenized.mulVec (lemma536AverageVersion S e ρ x a - e)) +
      dot (gradient ψ x) ((coarsenedCoefficientVersion S S.homogenized x ρ a).mulVec e) +
      dot (gradient ψ x) ((coarsenedCoefficientVersion S S.homogenized x ρ a).mulVec
        (lemma536AverageVersion S e ρ x a - e))) := by
    rw [lemma536Pairing_eq_correctorHeatGradient]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [h.correctorHeatGradient_eq hρ, h.coarsenedCoefficient_eq hρ, hsplit]
  have eH : homogenizedCorrectorPairing S e ρ ψ a = ∫ x, dot (gradient ψ x)
      (S.homogenized.mulVec (lemma536AverageVersion S e ρ x a - e)) := by
    unfold homogenizedCorrectorPairing
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [h.correctorHeatGradient_eq hρ, dot_mulVec_left_eq, S.symmetric]
  have eC : coarsenedCoefficientPairing S e ρ ψ a = ∫ x, dot (gradient ψ x)
      ((coarsenedCoefficientVersion S S.homogenized x ρ a).mulVec e) := by
    unfold coarsenedCoefficientPairing
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [h.coarsenedCoefficient_eq hρ]
  rw [eP, eH, eC, h.coarsenedCorrectorPairing_eq hρ ψ]
  -- the split of the integral, with the integrands as opaque functions
  generalize hf1 : (fun x => dot (gradient ψ x) (S.homogenized.mulVec e)) = f1 at i1 hmean
  generalize hf2 : (fun x => dot (gradient ψ x)
    (S.homogenized.mulVec (lemma536AverageVersion S e ρ x a - e))) = f2 at i2
  generalize hf3 : (fun x => dot (gradient ψ x)
    ((coarsenedCoefficientVersion S S.homogenized x ρ a).mulVec e)) = f3 at i3
  generalize hf4 : (fun x => dot (gradient ψ x)
    ((coarsenedCoefficientVersion S S.homogenized x ρ a).mulVec
      (lemma536AverageVersion S e ρ x a - e))) = f4 at i4
  have k1 : (∫ x, (f1 x + f2 x + f3 x + f4 x)) = (∫ x, f1 x) + (∫ x, f2 x) + (∫ x, f3 x) +
      ∫ x, f4 x := by
    have j12 : Integrable fun x => f1 x + f2 x := i1.add i2
    have j123 : Integrable fun x => f1 x + f2 x + f3 x := j12.add i3
    rw [integral_add j123 i4, integral_add j12 i3, integral_add i1 i2]
  have k2 : (∫ x, f1 x) = 0 := hmean
  subst hf1 hf2 hf3 hf4
  beta_reduce at k1 k2
  rw [k1, k2]
  ring

/-! ## The scaling `ψ = h(·/r)` -/

section Scaling

variable {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h) {r : ℝ} (hr : 0 < r)
include hh

/-- `∇[h(·/r)](y) = r⁻¹ ∇h(y/r)`. -/
theorem gradient_comp_inv_smul (y : Vec d) :
    gradient (fun y => h (r⁻¹ • y)) y = r⁻¹ • gradient h (r⁻¹ • y) := by
  funext i
  simp only [gradient, coordinateDerivative, Pi.smul_apply, smul_eq_mul]
  exact fderiv_comp_smul_apply (hh.differentiable one_ne_zero) r⁻¹ y (unitVector i)

include hr

/-- `|∇[h(·/r)](y)| = r⁻¹ |∇h(y/r)|`. -/
theorem euclideanNorm_gradient_comp_inv_smul (y : Vec d) :
    euclideanNorm (gradient (fun y => h (r⁻¹ • y)) y) =
      r⁻¹ * euclideanNorm (gradient h (r⁻¹ • y)) := by
  rw [gradient_comp_inv_smul hh, euclideanNorm_smul_eq_abs_mul, abs_of_pos (inv_pos.mpr hr)]

/-- `‖∇[h(·/r)]‖_{L¹} = r^{d-1} ‖∇h‖_{L¹}`. -/
theorem integral_euclideanNorm_gradient_comp_inv_smul :
    ∫ y, euclideanNorm (gradient (fun y => h (r⁻¹ • y)) y) =
      r⁻¹ * (r ^ d * ∫ y, euclideanNorm (gradient h y)) := by
  simp only [euclideanNorm_gradient_comp_inv_smul hh hr]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => euclideanNorm (gradient h y)) hr.le, Module.finrank_fin_fun, smul_eq_mul]

theorem integrable_euclideanNorm_gradient_comp_inv_smul
    (hi : Integrable fun x => euclideanNorm (gradient h x)) :
    Integrable fun y => euclideanNorm (gradient (fun y => h (r⁻¹ • y)) y) := by
  simp only [euclideanNorm_gradient_comp_inv_smul hh hr]
  exact (hi.comp_smul (inv_ne_zero hr.ne')).const_mul _

/-- `∫ ∇[h(·/r)]·v = r^{d-1} ∫ ∇h·v`. -/
theorem integral_dot_gradient_comp_inv_smul (v : Vec d) :
    ∫ y, dot (gradient (fun y => h (r⁻¹ • y)) y) v =
      r⁻¹ * (r ^ d * ∫ y, dot (gradient h y) v) := by
  have hs : ∀ y, dot (gradient (fun y => h (r⁻¹ • y)) y) v =
      r⁻¹ * dot (gradient h (r⁻¹ • y)) v := fun y => by
    rw [gradient_comp_inv_smul hh]
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  simp only [hs]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y => dot (gradient h y) v) hr.le, Module.finrank_fin_fun, smul_eq_mul]

end Scaling

/-! ## (5.142) and (5.143) at `ψ = h(·/r)`, `ρ = r^η` -/

/-- **(5.142), rescaled**: with `ψ = h(·/r)` and `ρ = r^η`,
`r^{1-d/2} |∫ ∇ψ·b_ρ∇(φ_e ∗ Φ_ρ)| ≤ O_{s/2}(C ‖∇h‖_{L¹} r^{d/2-ηd})`; this is
`r^{d/2} |∫ ∇h(x)·b_{r^η}(rx)∇(φ_e ∗ Φ_{r^η})(rx) dx|`, the book's `O_{s/2}(C r^{-ηd})`. -/
theorem coarsenedCorrectorPairing_rescaled (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ η : ℝ, 0 < η → ∀ r : ℝ, 1 ≤ r →
      ∀ h : Vec d → ℝ, ContDiff ℝ 1 h → Integrable (fun x => euclideanNorm (gradient h x)) →
        0 < ∫ x, euclideanNorm (gradient h x) →
        AEOsBound P (fun a => r ^ (1 - (d : ℝ) / 2) *
            |coarsenedCorrectorPairing S e (r ^ η) (fun y => h (r⁻¹ • y)) a|) (s / 2)
          (C * (∫ x, euclideanNorm (gradient h x)) *
            r ^ ((d : ℝ) / 2 - η * (d : ℝ))) := by
  obtain ⟨C, hC, hT⟩ := coarsenedCorrectorPairing_aeOsBound hd hΛ hs0 hs2
  refine ⟨C, hC, fun P hP S e he η hη r hr h hh hi hp => ?_⟩
  have hr0 : 0 < r := by linarith
  have hrη : 1 ≤ r ^ η := Real.one_le_rpow hr hη.le
  have hψ : ContDiff ℝ 1 fun y => h (r⁻¹ • y) := hh.comp (contDiff_const_smul _)
  have hint := integral_euclideanNorm_gradient_comp_inv_smul hh hr0
  have hψ0 : 0 < ∫ y, euclideanNorm (gradient (fun y => h (r⁻¹ • y)) y) := by
    rw [hint]
    positivity
  have hb := hT P hP S e he (r ^ η) hrη _ hψ
    (integrable_euclideanNorm_gradient_comp_inv_smul hh hr0 hi) hψ0
  have hc0 : 0 < r ^ (1 - (d : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
  refine (hb.const_mul hc0).mono_scale (le_of_eq ?_)
  rw [hint, ← Real.rpow_mul hr0.le, ← Real.rpow_natCast, ← Real.rpow_neg_one]
  have e1 : r ^ (1 - (d : ℝ) / 2) * (C * r ^ (η * -(d : ℝ)) * (r ^ (-1 : ℝ) *
      (r ^ (d : ℝ) * ∫ y, euclideanNorm (gradient h y)))) =
      C * (∫ y, euclideanNorm (gradient h y)) * (r ^ (1 - (d : ℝ) / 2) * r ^ (-1 : ℝ) *
        r ^ (d : ℝ) * r ^ (η * -(d : ℝ))) := by ring
  rw [e1, ← Real.rpow_add hr0, ← Real.rpow_add hr0, ← Real.rpow_add hr0]
  congr 2
  ring

/-- **(5.143)** (with the sign `+` of ruling R3, item 3), at `ψ = h(·/r)` and `ρ = r^η`, for `h`
with the hypotheses of Lemma 5.36, `∇h ∈ L¹` and `∫ ∇h = 0` (the integration by parts
`∫ ∇h·āe = 0`): almost surely
`r^{1-d/2} |∫ ā∇ψ·∇(φ_e ∗ Φ_ρ) + ∫ ∇ψ·b_ρ e| ≤ X₁ + X₂` with
`X₁ = r^{1-d/2} |∫ ∇ψ·(ā + b_ρ)[e + ∇(φ_e ∗ Φ_ρ)]| ≤ O_s(C ‖∇h‖_{L¹} r^{d/2-η(d/2+κ)})`
(Lemma 5.36 and (4.1)) and `X₂ = r^{1-d/2} |∫ ∇ψ·b_ρ∇(φ_e ∗ Φ_ρ)| ≤ O_{s/2}(C ‖∇h‖_{L¹} r^{d/2-ηd})`
((5.142)). In the book's variables, `r^{1-d/2} ∫ ā∇ψ·∇w = r^{d/2} ∫ ā∇h(x)·∇w(rx) dx`
(`scaled_homogenizedCorrectorPairing_eq`). -/
theorem theorem_5_32_eq_5_143 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ η : ℝ, 0 < η → ∀ r : ℝ, 1 ≤ r →
      ∀ h : Vec d → ℝ, ContDiff ℝ 1 h → (∃ K : ℝ, DecaysAtInfinity h K) →
        Integrable (fun x => euclideanNorm (gradient h x)) →
        0 < ∫ x, euclideanNorm (gradient h x) →
        (∀ v : Vec d, ∫ x, dot (gradient h x) v = 0) →
        (∀ᵐ a ∂P, |r ^ (1 - (d : ℝ) / 2) *
            (homogenizedCorrectorPairing S e (r ^ η) (fun y => h (r⁻¹ • y)) a +
              coarsenedCoefficientPairing S e (r ^ η) (fun y => h (r⁻¹ • y)) a)| ≤
            r ^ (1 - (d : ℝ) / 2) * |lemma536Pairing S e (r ^ η) (fun y => h (r⁻¹ • y)) a| +
              r ^ (1 - (d : ℝ) / 2) *
                |coarsenedCorrectorPairing S e (r ^ η) (fun y => h (r⁻¹ • y)) a|) ∧
        AEOsBound P (fun a => r ^ (1 - (d : ℝ) / 2) *
            |lemma536Pairing S e (r ^ η) (fun y => h (r⁻¹ • y)) a|) s
          (C₁ * (∫ x, euclideanNorm (gradient h x)) *
            r ^ ((d : ℝ) / 2 - η * ((d : ℝ) / 2 + lemma536Kappa d s))) ∧
        AEOsBound P (fun a => r ^ (1 - (d : ℝ) / 2) *
            |coarsenedCorrectorPairing S e (r ^ η) (fun y => h (r⁻¹ • y)) a|) (s / 2)
          (C₂ * (∫ x, euclideanNorm (gradient h x)) *
            r ^ ((d : ℝ) / 2 - η * (d : ℝ))) := by
  obtain ⟨C₁, hC₁, h536⟩ := lemma_5_36_rescaled hd hΛ hs0 hs2
  obtain ⟨C₂, hC₂, h542⟩ := coarsenedCorrectorPairing_rescaled hd hΛ hs0 hs2
  obtain ⟨C₃, -, hB⟩ := coarsenedCorrectorProduct_bounds hd hΛ hs0 hs2
  refine ⟨C₁, C₂, hC₁, hC₂, fun P hP S e he η hη r hr h hh hK hi hp hmean => ⟨?_,
    h536 P hP S e he η hη r hr h hh hK hp, h542 P hP S e he η hη r hr h hh hi hp⟩⟩
  have hr0 : 0 < r := by linarith
  have hρ0 : 0 < r ^ η := Real.rpow_pos_of_pos hr0 η
  have hrη : 1 ≤ r ^ η := Real.one_le_rpow hr hη.le
  have hψ : ContDiff ℝ 1 fun y => h (r⁻¹ • y) := hh.comp (contDiff_const_smul _)
  have hGi := integrable_euclideanNorm_gradient_comp_inv_smul hh hr0 hi
  have hψ0 : 0 < ∫ y, euclideanNorm (gradient (fun y => h (r⁻¹ • y)) y) := by
    rw [integral_euclideanNorm_gradient_comp_inv_smul hh hr0]
    positivity
  have hψmean : ∫ x, dot (gradient (fun y => h (r⁻¹ • y)) x) (S.homogenized.mulVec e) = 0 := by
    rw [integral_dot_gradient_comp_inv_smul hh hr0, hmean, mul_zero, mul_zero]
  have hGc : Continuous fun x => euclideanNorm (gradient (fun y => h (r⁻¹ • y)) x) :=
    continuous_euclideanNorm'.comp (continuous_gradient_of_contDiff hψ)
  obtain ⟨hint, -⟩ := hB P hP S e he (r ^ η) hrη _ hGc.measurable
    (fun _ => Real.sqrt_nonneg _) hGi hψ0
  filter_upwards [ae_lemma536Event S e hd hΛ hP, hint] with a ha hia
  rw [ha.homogenizedCorrectorPairing_add_eq hρ0 hψ hGi hψmean hia.1 hia.2.1 hia.2.2,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 (1 - (d : ℝ) / 2)), ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.rpow_pos_of_pos hr0 _).le

/-- **The change of variables of (5.143)**: `r^{d/2} ∫ ā∇h(x)·∇w(rx) dx = r^{1-d/2} ∫ ā∇ψ·∇w` for
`ψ = h(·/r)`, `w = φ_e ∗ Φ_ρ`. -/
theorem scaled_homogenizedCorrectorPairing_eq {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (e : Vec d) (ρ : ℝ) (a : CoefficientField d Λ) {h : Vec d → ℝ}
    (hh : ContDiff ℝ 1 h) {r : ℝ} (hr : 0 < r) :
    r ^ ((d : ℝ) / 2) * ∫ x, dot (S.homogenized.mulVec (gradient h x))
        (correctorHeatGradient S e ρ a (r • x)) =
      r ^ (1 - (d : ℝ) / 2) * homogenizedCorrectorPairing S e ρ (fun y => h (r⁻¹ • y)) a := by
  set f : Vec d → ℝ := fun y => dot (S.homogenized.mulVec (gradient h (r⁻¹ • y)))
    (correctorHeatGradient S e ρ a y) with hf
  have h1 : ∫ x, dot (S.homogenized.mulVec (gradient h x))
      (correctorHeatGradient S e ρ a (r • x)) = (r ^ d)⁻¹ * ∫ y, f y := by
    have := Measure.integral_comp_smul (volume : Measure (Vec d)) f r
    rw [Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hr d)), smul_eq_mul] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hf, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have h2 : homogenizedCorrectorPairing S e ρ (fun y => h (r⁻¹ • y)) a = r⁻¹ * ∫ y, f y := by
    unfold homogenizedCorrectorPairing
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hf, gradient_comp_inv_smul hh, Matrix.mulVec_smul, dot, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
  rw [h1, h2, ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_neg_one, ← Real.rpow_add hr,
    ← Real.rpow_add hr]
  congr 1
  ring

/-- **(5.143) for the Helmholtz potential** `h = u^ā_F` of a mean-zero `F ∈ C_c^∞` (5.139)–(5.140):
the hypotheses of `theorem_5_32_eq_5_143` hold by (5.140)
(`decaysAtInfinity_helmholtzPotential`, `integrable_euclideanNorm_gradient_helmholtzPotential`) and
the integration by parts `∫ ∇h·v = 0` (`integral_dot_gradient_helmholtzPotential_eq_zero`). -/
theorem theorem_5_32_eq_5_143_helmholtz (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (S.homogenized.mulVec ξ)) →
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ η : ℝ, 0 < η → ∀ r : ℝ, 1 ≤ r →
      ∀ F : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
        (∀ i, ∫ y, F y i = 0) →
        0 < ∫ x, euclideanNorm
          (gradient (WhiteNoise.constantCoefficientPotential S.homogenized F) x) →
        (∀ᵐ a ∂P, |r ^ (1 - (d : ℝ) / 2) *
            (homogenizedCorrectorPairing S e (r ^ η)
                (fun y => WhiteNoise.constantCoefficientPotential S.homogenized F (r⁻¹ • y)) a +
              coarsenedCoefficientPairing S e (r ^ η)
                (fun y => WhiteNoise.constantCoefficientPotential S.homogenized F (r⁻¹ • y)) a)| ≤
            r ^ (1 - (d : ℝ) / 2) * |lemma536Pairing S e (r ^ η)
                (fun y => WhiteNoise.constantCoefficientPotential S.homogenized F (r⁻¹ • y)) a| +
              r ^ (1 - (d : ℝ) / 2) * |coarsenedCorrectorPairing S e (r ^ η)
                (fun y => WhiteNoise.constantCoefficientPotential S.homogenized F (r⁻¹ • y)) a|) ∧
        AEOsBound P (fun a => r ^ (1 - (d : ℝ) / 2) * |lemma536Pairing S e (r ^ η)
            (fun y => WhiteNoise.constantCoefficientPotential S.homogenized F (r⁻¹ • y)) a|) s
          (C₁ * (∫ x, euclideanNorm
              (gradient (WhiteNoise.constantCoefficientPotential S.homogenized F) x)) *
            r ^ ((d : ℝ) / 2 - η * ((d : ℝ) / 2 + lemma536Kappa d s))) ∧
        AEOsBound P (fun a => r ^ (1 - (d : ℝ) / 2) * |coarsenedCorrectorPairing S e (r ^ η)
            (fun y => WhiteNoise.constantCoefficientPotential S.homogenized F (r⁻¹ • y)) a|) (s / 2)
          (C₂ * (∫ x, euclideanNorm
              (gradient (WhiteNoise.constantCoefficientPotential S.homogenized F) x)) *
            r ^ ((d : ℝ) / 2 - η * (d : ℝ))) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, H⟩ := theorem_5_32_eq_5_143 hd hΛ hs0 hs2
  refine ⟨C₁, C₂, hC₁, hC₂, fun P hP S ha e he η hη r hr F hF hFc hmean hp => ?_⟩
  have hd0 : 0 < d := by omega
  exact H P hP S e he η hη r hr _
    ((WhiteNoise.contDiff_constantCoefficientPotential hd0 S.symmetric ha hF hFc).of_le
      (by norm_num))
    (decaysAtInfinity_helmholtzPotential hd0 S.symmetric ha
      (hasGaussianTail_of_hasCompactSupport hF hFc) hmean)
    (integrable_euclideanNorm_gradient_helmholtzPotential hd0 S.symmetric ha
      (hasGaussianTail_of_hasCompactSupport hF hFc) hmean) hp
    (integral_dot_gradient_helmholtzPotential_eq_zero hd0 S.symmetric ha
      (hasGaussianTail_of_hasCompactSupport hF hFc) hmean)

end QSH
