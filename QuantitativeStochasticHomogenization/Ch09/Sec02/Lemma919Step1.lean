import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Step1Time
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Measurability
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display99
import QuantitativeStochasticHomogenization.Ch09.Sec02.Estimates966970Of
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Transfer

/-!
# Lemma 9.19, Step 1 for `s ≥ 2`: (9.86)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23730-24037. "Combining (9.101),
(9.91), (9.97), integrating over time and applying Lemma A.4, we obtain (9.86)" (24035-24037):
`∫_t^{t+s−1} |∫ (∂ₜ − ∇·a∇)K(t′, z, y)P(t + s − t′, x, z) dz| dt′ ⩽
O_σ(C dimLog(1 + t)t^{−1/2}(t + s)^{−d/2}exp(−α|x − y|²/(4(t + s))))`, with the absolute value
inside the time integral as `display_9_85_of` uses it.

* `abs_integral_le_9_87_fixed`: (9.87) at a fixed `t′` (Step 1, "for each t′ ∈ (t, t + s − 1)",
  23743-23771), with `∇_zP(T − t′, x, ·) ∈ L²` as a hypothesis. The book uses this square
  integrability implicitly; it is discharged for `t′` in a measurable full-measure set `N` of times
  by `ae_ae_memLp_gradY` (Filled gap, measurability row). The printed (9.87) is unchanged.
* `perTime_9_86`: for one `t′ ∈ N`, `|I(·, t′)| ⩽ O_σ(θ(t′))` by combining (9.101), (9.91) and
  (9.97) through (9.87); the three bounds are added at the exponent `max σ 1` (as in
  `display_9_101`) and lowered to the common `σ` of (9.82) (d > 2: the printed `O_{2+δ}` is not
  supported, RULING c95h Q2; d = 2: the print's `O_σ`).
  `θ(t′) = C dimLog(1 + t′)((t′)^{−1}(t′ ∧ (T − t′))^{−1/2} + 2(t′)^{−3/2})T^{−d/2}
  exp(−α|x − y|²/(4T))` keeps the factor
  `dimLog(1 + t′)` (RULING c95-A4t).
* `step1_9_86_of`: Lemma A.4 in time (`lemmaA4_time`, form (a′) of RULING c95-A4t) applied to
  `1_N(t′)|Ĩ(a, t′)|`, `Ĩ` of `exists_measurable_integrand_9_19`, and the time integral
  `integral_weight_9_86_le`, for flux correctors `S` with (6.5), (6.6) and (9.99).
* `step1_9_86`: the same with `S` the flux correctors of Section 6.1 (`d ≥ 3`: `h99_three`;
  `d = 2`: `h99_two`; `Λ = 1`: `S = 0`, `h99_unit`).
* `step1_9_86_transfer`: (9.86) for the correctors of `lemma_9_19_statement` (no continuity
  hypothesis), by the representative transfer of `Lemma919Transfer` (FILL c95g) at each time.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- **(9.87) at a fixed time `t′`**, almost surely, in the objects of `lemma_9_19_statement`
(`T = t + s`), with `∇_zP(T − t′, x, ·) ∈ L²` as a hypothesis. The book uses it implicitly; it is
discharged, for every `t′` of a measurable set of full measure, by `ae_ae_memLp_gradY`
(`step1_9_86_of`). Filled gap (c95j, c95q), as `ae_abs_integral_le_9_87`. -/
theorem abs_integral_le_9_87_fixed {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hE1 : propositionE1_statement d Λ) (P : Measure (CoefficientField d Λ))
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (φ : (k : Fin d) → Corrector P (unitVector k)) (hG : IsGreenFunctionData P G DxG DyG)
    (hsymm : (homogenizedMatrix P).transpose = homogenizedMatrix P)
    (hA : HomogenizedMatrixBounds (homogenizedMatrix P) Λ)
    (S : CoefficientField d Λ → Fin d → Vec d → Mat d)
    (hS : ∀ᵐ a ∂P, FluxHyps a (homogenizedMatrix P) (fun k => (φ k).grad a) (S a)) :
    ∀ᵐ a ∂P, ∀ y : Vec d,
      (∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment (G a) τ y) t) →
      ∀ x : Vec d, ∀ T t' : ℝ, 0 < t' → t' < T →
      (∀ i, MemLp (fun z => DyG a (T - t') x z i) 2 volume) →
      ∀ cS : Fin d → Mat d,
        ENNReal.ofReal |∫ z, (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
              (fun k => (φ k).potential a) τ z y) t' * G a (T - t') x z +
            dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
              (DyG a (T - t') x z))| ≤
          (∫⁻ z, ENNReal.ofReal ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                |S a k z i j - cS k i j| +
              ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                |a z i j * ((φ k).potential a z -
                  correctorHeatAverage ((φ k).potential a) t' y)|) *
              hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t' x' y) z *
              euclideanNorm (DyG a (T - t') x z))) +
            ENNReal.ofReal |∫ z, heatW (homogenizedMatrix P) (G a) t' y z * G a (T - t') x z| +
            ENNReal.ofReal |∫ z, (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' -
              heatT (homogenizedMatrix P) t' y z) * G a (T - t') x z| := by
  filter_upwards [hS, ae_all_iff.2 fun k => (φ k).ae_heatCalculusData hΛ,
    ae_all_iff.2 fun k => Corrector.ae_weightedL2 hΛ (φ k)] with a hF hH hφ y hm x T t' ht' htT
    hgt cS
  have hh := fun k => (hasDerivAt_correctorHeatAverage (hH k) y).1
  have hr : 0 < T - t' := by linarith
  exact abs_integral_le_9_87_time hΛ hE1 hsymm hA a (hG.family.green a) (hG.family.sliceGradY a)
    (fun k => (φ k).potential a) (fun k => (φ k).grad a) (fun k y β hβ => hφ k y β hβ)
    (S a) cS hF.2.2 hF.1 hF.2.1 x y hm (fun k r hr => hh k r hr) ht' hr hgt

/-- **The bound at one time `t′`** (AKM.txt 24035-24036, "combining (9.101), (9.91), (9.97)"): for
`1 ≤ t′`, `t′ + 1 ≤ T` and `∇_zP(T − t′, x, ·) ∈ L²` almost surely, the space integral of
`lemma_9_19_statement` is almost surely at most `X ⩽ O_σ(C θ(t′))`, `θ(t′) = weight986 d T t′ ·
T^{−d/2}exp(−α|x − y|²/(4T))` (the factor `dimLog(1 + t′)` kept, RULING c95-A4t). The three bounds
are added at the exponent `max σ 1` and lowered to the common `σ` of (9.82) (d > 2: the printed
`O_{2+δ}` is not supported, RULING c95h Q2; d = 2: the print's `O_σ`). -/
theorem perTime_9_86 (h914 : lemma_9_14_statement) (hb25 : greenConvolution_8_19)
    (hb26 : greenConvolution_8_19_noScale)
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
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hE1 : propositionE1_statement d Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) (C99 : ℝ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k))
      (S : CoefficientField d Λ → Fin d → Vec d → Mat d),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      (∀ᵐ a ∂P, FluxHyps a (homogenizedMatrix P) (fun k => (φ k).grad a) (S a)) →
      (∀ᵐ a ∂P, ∀ k i j, Measurable fun z => S a k z i j) →
      (∀ κ : ℝ, 0 < κ → ∀ (x y : Vec d) (T t' : ℝ), 1 ≤ t' → t' + 1 ≤ T →
          ∃ Yf : CoefficientField d Λ → ℝ,
            (∀ᵐ a ∂P, greenTailLpNorm 2 κ
                (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t'))
                (if t' < T - t' then y else x)
                (fun z => ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                  |S a k z i j - fluxAverage919 S a (if t' < T - t' then y else x)
                    (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')) k i j|) ≤
                ENNReal.ofReal (Yf a)) ∧
            AEOsBound P Yf (max σ 1) (C99 κ * dimLog d (1 + t'))) →
      ∀ (x y : Vec d) (T t' : ℝ), 1 ≤ t' → t' + 1 ≤ T →
        (∀ᵐ a ∂P, ∀ i, MemLp (fun z => DyG a (T - t') x z i) 2 volume) →
        ∃ X : CoefficientField d Λ → ℝ,
          (∀ᵐ a ∂P, |∫ z, (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' * G a (T - t') x z +
              dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                (DyG a (T - t') x z))| ≤ X a) ∧
          AEOsBound P X σ (C * weight986 d T t' * T ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * T))) := by
  set s := max σ 1 with hsdef
  have hs1 : 1 ≤ s := le_max_right _ _
  have hs : s ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, max_lt hσ.2 (by norm_num)⟩
  have hss : max s 1 = s := max_eq_left hs1
  obtain ⟨C1, h101⟩ := display_9_101 h914 hb25 hb26 h427 hd hΛ hs hα C99
  obtain ⟨C2, h91⟩ := display_9_91 h914 hb25 hb26 hd hΛ hs hα
  obtain ⟨C3, h97⟩ := display_9_97 h914 hb25 hb26 h427 hd hΛ hE1 hs hα
  obtain ⟨Cm, hCm⟩ := Lemma914.estimate_9_63_of hE1 hΛ
  set K := |C1| + |C2| + |C3| + 1 with hK
  have hK0 : 0 < K := by positivity
  set c := (2 * Real.exp 1 - 1) ^ σ⁻¹ with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  refine ⟨c * K, mul_pos hc0 hK0,
    fun P G DxG DyG φ S hG hφm hφc hS hSm h99 x y T t' ht' htT hg2 => ?_⟩
  have := hG.law.1
  have htT' : t' < T := by linarith
  have ht'0 : 0 < t' := by linarith
  obtain ⟨hsymm, hA⟩ := Estimate970.homogenizedMatrix_symm_bounds hG.law hΛ
  obtain ⟨X1, hX1, hO1⟩ := h101 P G DxG DyG φ S hG hφm hφc hSm
    (by rw [hss]; exact h99) x y T t' ht' htT
  obtain ⟨X2, hX2, hO2⟩ := h91 P G DxG DyG hG x y T t' ht' htT'
  obtain ⟨X3, hX3, hO3⟩ := h97 P G DxG DyG φ hG hφm hφc x y T t' ht' htT'
  have h87 := abs_integral_le_9_87_fixed hΛ hE1 P G DxG DyG φ hG hsymm hA S hS
  refine ⟨fun a => max (X1 a) 0 + max (X2 a) 0 + max (X3 a) 0, ?_, ?_⟩
  · filter_upwards [h87, hX1, hX2, hX3, hg2] with a h87a h1 h2 h3 hga
    have hm : ∀ τ, 0 < τ → DifferentiableAt ℝ (fun τ' => greenFirstMoment (G a) τ' y) τ :=
      fun τ hτ => (hCm G DxG DyG hG.family a τ hτ y).1
    have hb := h87a y hm x T t' ht'0 htT' hga (fluxAverage919 S a (if t' < T - t' then y else x)
      (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')))
    have h3' := h3 hm
    have hsum : ENNReal.ofReal |∫ z, (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P)
          (G a) (fun k => (φ k).potential a) τ z y) t' * G a (T - t') x z +
        dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
          (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
          (DyG a (T - t') x z))| ≤
        ENNReal.ofReal (max (X1 a) 0 + max (X2 a) 0 + max (X3 a) 0) := by
      refine hb.trans ?_
      rw [ENNReal.ofReal_add (add_nonneg (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _),
        ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
      refine add_le_add (add_le_add (h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
        (ENNReal.ofReal_le_ofReal (h2.trans (le_max_left _ _))))
        (ENNReal.ofReal_le_ofReal (h3'.trans (le_max_left _ _)))
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg (le_max_right _ _)
      (le_max_right _ _)) (le_max_right _ _))).1 hsum
  · have hsum := (((aeOsBound_max_zero hO1).add (aeOsBound_max_zero hO2) hs1).add
      (aeOsBound_max_zero hO3) hs1).mono_exponent hσ.1 (le_max_left σ 1)
    refine hsum.mono_scale ?_
    -- the scales
    set L := dimLog d (1 + t') with hL
    have hL0 : 0 < L := dimLog_pos (by linarith)
    set E := T ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * T)) with hE
    have hE0 : 0 < E := mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
    set w := t'⁻¹ * (Real.sqrt (min (T - t') t'))⁻¹ with hw
    have hw0 : 0 ≤ w := mul_nonneg (inv_nonneg.2 ht'0.le) (inv_nonneg.2 (Real.sqrt_nonneg _))
    set p := t' ^ (-(3 / 2 : ℝ)) with hp
    have hp0 : 0 ≤ p := Real.rpow_nonneg ht'0.le _
    have e3 : t' ^ (-((3 : ℕ) : ℝ) / 2) = p := by rw [hp]; norm_num
    have hLE : 0 ≤ L * E := (mul_pos hL0 hE0).le
    have hle : C1 * L * w * E + C2 * L * p * E + C3 * L * p * E ≤ K * (L * (w + 2 * p)) * E := by
      have e : C1 * L * w * E + C2 * L * p * E + C3 * L * p * E =
          (L * E) * (C1 * w + (C2 + C3) * p) := by ring
      have e' : K * (L * (w + 2 * p)) * E = (L * E) * (K * w + 2 * K * p) := by ring
      rw [e, e']
      refine mul_le_mul_of_nonneg_left ?_ hLE
      have a1 : C1 * w ≤ K * w := mul_le_mul_of_nonneg_right
        (by rw [hK]; linarith [le_abs_self C1, abs_nonneg C2, abs_nonneg C3]) hw0
      have a2 : (C2 + C3) * p ≤ 2 * K * p := mul_le_mul_of_nonneg_right
        (by rw [hK]; linarith [le_abs_self C2, le_abs_self C3, abs_nonneg C1]) hp0
      linarith
    have hwt : weight986 d T t' = L * (w + 2 * p) := rfl
    rw [e3]
    calc c * (C1 * dimLog d (1 + t') * t'⁻¹ * (Real.sqrt (min (T - t') t'))⁻¹ *
            T ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * T)) +
          C2 * dimLog d (1 + t') * p * T ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * T)) +
          C3 * dimLog d (1 + t') * p * T ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * T)))
        = c * (C1 * L * w * E + C2 * L * p * E + C3 * L * p * E) := by
          rw [hL, hw, hE]; ring
      _ ≤ c * (K * (L * (w + 2 * p)) * E) := mul_le_mul_of_nonneg_left hle hc0.le
      _ = c * K * weight986 d T t' * T ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * T)) := by rw [hwt, hE]; ring

/-- **Step 1 of Lemma 9.19 for `s ≥ 2`, (9.86)**, for flux correctors `S` with (6.5), (6.6) and
(9.99): "integrating over time and applying Lemma A.4" (AKM.txt 24035-24037) in the form (a′) of
RULING c95-A4t. Lemma A.4 (`lemmaA4_time`) is applied to `1_N(t′)|Ĩ(a, t′)|`, with `Ĩ` the jointly
measurable version of the space integral (`exists_measurable_integrand_9_19`) and `N` a measurable
full-measure set of times on which `∇_zP(T − t′, x, ·) ∈ L²` almost surely (`ae_ae_memLp_gradY`), so
that (9.87) holds a.s. (`abs_integral_le_9_87_fixed`); almost surely `∫|I| = ∫1_N|Ĩ|`. Filled gap
(measurability), as `exists_measurable_integrand_9_19`. The time integral of the weights keeps
`dimLog(1 + t′)` (`integral_weight_9_86_le`), which gives the printed `log^{1/2}(1 + t)`. -/
theorem step1_9_86_of (h914 : lemma_9_14_statement) (hb25 : greenConvolution_8_19)
    (hb26 : greenConvolution_8_19_noScale)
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
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hE1 : propositionE1_statement d Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) (C99 : ℝ → ℝ) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k))
      (S : CoefficientField d Λ → Fin d → Vec d → Mat d),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      (∀ᵐ a ∂P, FluxHyps a (homogenizedMatrix P) (fun k => (φ k).grad a) (S a)) →
      (∀ᵐ a ∂P, ∀ k i j, Measurable fun z => S a k z i j) →
      (∀ κ : ℝ, 0 < κ → ∀ (x y : Vec d) (T t' : ℝ), 1 ≤ t' → t' + 1 ≤ T →
          ∃ Yf : CoefficientField d Λ → ℝ,
            (∀ᵐ a ∂P, greenTailLpNorm 2 κ
                (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t'))
                (if t' < T - t' then y else x)
                (fun z => ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                  |S a k z i j - fluxAverage919 S a (if t' < T - t' then y else x)
                    (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')) k i j|) ≤
                ENNReal.ofReal (Yf a)) ∧
            AEOsBound P Yf (max σ 1) (C99 κ * dimLog d (1 + t'))) →
      ∀ x y : Vec d, ∀ t : ℝ, 1 ≤ t → ∀ s : ℝ, 2 ≤ s →
        AEOsBound P (fun a => ∫ t' in t..(t + s - 1), |∫ z,
            (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                (DyG a (t + s - t') x z))|) σ
          (C * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) := by
  obtain ⟨Cp, hCp0, hper⟩ := perTime_9_86 h914 hb25 hb26 h427 hd hΛ hE1 hσ hα C99
  obtain ⟨Cm, hCm⟩ := Lemma914.estimate_9_63_of hE1 hΛ
  refine ⟨cA4 σ * Cp * 42, fun P G DxG DyG φ S hG hφm hφc hS hSm h99 x y t ht s hs => ?_⟩
  have := hG.law.1
  set T := t + s with hT
  have ht0 : 0 < t := by linarith
  have htb : t < T - 1 := by linarith
  have hT0 : 0 < T := by linarith
  -- the measurable version Ĩ of the space integral
  obtain ⟨It, hItm, hIt⟩ := exists_measurable_integrand_9_19 (homogenizedMatrix P) hG.family
    (u := fun k a z => (φ k).potential a z) hφm (Du := fun k a z => (φ k).grad a z)
    (fun k => (φ k).measurable_grad) x y T
  have hagree : ∀ᵐ a ∂P, ∀ t' ∈ Ioo t (T - 1),
      ∫ z, (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
          (fun k => (φ k).potential a) τ z y) t' * G a (T - t') x z +
        dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
          (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
          (DyG a (T - t') x z)) = It (a, t') := by
    filter_upwards [ae_all_iff.2 fun k => (φ k).ae_heatCalculusData hΛ] with a hH t' ht'
    refine hIt a (fun τ hτ => (hCm G DxG DyG hG.family a τ hτ y).1)
      (fun k τ hτ => ((hasDerivAt_correctorHeatAverage (hH k) y).1 τ hτ).differentiableAt) t'
      ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  -- the times where ∇_zP(T − t′, x, ·) ∈ L² almost surely
  set q : ℝ → Prop := fun t' => 0 < T - t' →
    ∀ᵐ a ∂P, ∀ i, MemLp (fun z => DyG a (T - t') x z i) 2 volume with hq
  have hqae : ∀ᵐ t' ∂(volume : Measure ℝ), q t' := by
    have hg := ae_ae_memLp_gradY (P := P) hE1 hΛ hG.family x
    exact (Measure.measurePreserving_sub_left volume T).quasiMeasurePreserving.ae hg
  set N : Set ℝ := (toMeasurable volume {t' | ¬ q t'})ᶜ with hN
  have hNm : MeasurableSet N := (measurableSet_toMeasurable _ _).compl
  have hNc : volume (Ioo t (T - 1) \ N) = 0 := by
    have hsub : Ioo t (T - 1) \ N ⊆ toMeasurable volume {t' | ¬ q t'} := fun z hz => by
      have := hz.2; simpa [hN] using this
    exact measure_mono_null hsub (by rw [measure_toMeasurable]; exact ae_iff.1 hqae)
  have hNq : ∀ t' ∈ N, q t' := fun t' h => by
    by_contra hc
    exact h (subset_toMeasurable _ _ hc)
  -- θ
  set E := T ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * T)) with hE
  have hE0 : 0 < E := mul_pos (Real.rpow_pos_of_pos hT0 _) (Real.exp_pos _)
  set θ : ℝ → ℝ := fun t' => Cp * weight986 d T t' * T ^ (-(d : ℝ) / 2) *
    Real.exp (-α * euclideanSq (x - y) / (4 * T)) with hθ
  have hθc : ContinuousOn θ (Icc t (T - 1)) :=
    ((continuousOn_const.mul (continuousOn_weight986 ht0 (by linarith))).mul
      continuousOn_const).mul continuousOn_const
  have hθpos : ∀ t' ∈ Icc t (T - 1), 0 < θ t' := fun t' h =>
    mul_pos (mul_pos (mul_pos hCp0 (weight986_pos (by linarith [h.1]) (by linarith [h.2])))
      (Real.rpow_pos_of_pos hT0 _)) (Real.exp_pos _)
  have hbound : ∀ t' ∈ N ∩ Ioo t (T - 1), AEOsBound P (fun a => |It (a, t')|) σ (θ t') := by
    intro t' ⟨hN', ht'⟩
    have hg2 := hNq t' hN' (by linarith [ht'.2])
    obtain ⟨X, hX, hO⟩ := hper P G DxG DyG φ S hG hφm hφc hS hSm h99 x y T t'
      (by linarith [ht'.1]) (by linarith [ht'.2]) hg2
    refine AEOsBound.of_le ((measurable_abs.comp (hItm.comp
      (measurable_id.prodMk measurable_const))).aemeasurable) hO ?_
    filter_upwards [hX, hagree] with a h1 h2
    rw [← h2 t' ht']
    exact h1
  have hA := lemmaA4_time (P := P) hItm htb hσ.1 hNm hNc hθc hθpos hagree hbound
  have hint : ∫ t' in t..(T - 1), θ t' = Cp * E * ∫ t' in t..(T - 1), weight986 d T t' := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext t'; simp only [hθ, hE]; ring
  have hw := integral_weight_9_86_le (d := d) ht htb.le (by linarith : T - 1 < T)
  refine hA.mono_scale ?_
  rw [hint]
  have hcA := cA4_pos hσ.1
  calc cA4 σ * (Cp * E * ∫ t' in t..(T - 1), weight986 d T t')
      ≤ cA4 σ * (Cp * E * (42 * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
          (mul_pos hCp0 hE0).le) hcA.le
    _ = cA4 σ * Cp * 42 * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ)) * T ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * T)) := by rw [hE]; ring

/-- **Step 1 of Lemma 9.19 for `s ≥ 2`, (9.86)** (AKM.txt 23730-24037), with the flux correctors of
Section 6.1: for `Λ > 1` the flux correctors `S_{e_k}` of `nonempty_fluxCorrector` ((9.99) by
`h99_three` for `d ≥ 3`, by `h99_two` for `d = 2`), for `Λ = 1` `S = 0` (`h99_unit`). The potentials
of the correctors are almost surely continuous (as in Lemma 9.15; the transfer to the statement's
correctors is `Lemma919Transfer`). -/
theorem step1_9_86 (h914 : lemma_9_14_statement) (hb25 : greenConvolution_8_19)
    (hb26 : greenConvolution_8_19_noScale)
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
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hE1 : propositionE1_statement d Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ x y : Vec d, ∀ t : ℝ, 1 ≤ t → ∀ s : ℝ, 2 ≤ s →
        AEOsBound P (fun a => ∫ t' in t..(t + s - 1), |∫ z,
            (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                (DyG a (t + s - t') x z))|) σ
          (C * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) := by
  have hs0 : 0 < max σ 1 := lt_of_lt_of_le one_pos (le_max_right σ 1)
  have hs2 : max σ 1 < 2 := max_lt hσ.2 (by norm_num)
  have hSm : ∀ {P : Measure (CoefficientField d Λ)} {φ : (k : Fin d) → Corrector P (unitVector k)}
      (Sf : (k : Fin d) → FluxCorrector (φ k)), ∀ᵐ a ∂P, ∀ k i j,
        Measurable fun z => (fun a k => (Sf k).potential a) a k z i j := fun Sf =>
    Eventually.of_forall fun a k i j => (continuous_entry_mat i j).measurable.comp
      ((Sf k).measurable_potential.comp (measurable_const.prodMk measurable_id))
  rcases hΛ.eq_or_lt with h | h
  · subst h
    obtain ⟨C, hC⟩ := step1_9_86_of h914 hb25 hb26 h427 hd le_rfl hE1 hσ hα (fun _ => 1)
    exact ⟨C, fun P G DxG DyG φ hG hφm hφc => hC P G DxG DyG φ (fun _ _ _ => 0) hG hφm hφc
      (ae_fluxHyps_unit hd hG.law φ) (Eventually.of_forall fun _ _ _ _ => measurable_const)
      (h99_unit hG.law hs0 (fun _ => 1) (fun _ => one_pos))⟩
  · by_cases h2 : d = 2
    · subst h2
      obtain ⟨C99, h99⟩ := h99_two h (le_max_right σ 1) hs2
      obtain ⟨C, hC⟩ := step1_9_86_of h914 hb25 hb26 h427 hd hΛ hE1 hσ hα C99
      refine ⟨C, fun P G DxG DyG φ hG hφm hφc => ?_⟩
      have Sf : ∀ k, FluxCorrector (φ k) := fun k =>
        (nonempty_fluxCorrector hd h hG.law (euclideanNorm_unitVector k) (φ k)).some
      exact hC P G DxG DyG φ (fun a k => (Sf k).potential a) hG hφm hφc
        (ae_fluxHyps_of_fluxCorrector hd h hG.law φ Sf) (hSm Sf) (h99 P hG.law φ Sf)
    · obtain ⟨C99, h99⟩ := h99_three (d := d) (show 3 ≤ d by omega) h hs0 hs2.le
      obtain ⟨C, hC⟩ := step1_9_86_of h914 hb25 hb26 h427 hd hΛ hE1 hσ hα C99
      refine ⟨C, fun P G DxG DyG φ hG hφm hφc => ?_⟩
      obtain ⟨Sf, hS⟩ := h99 P hG.law φ
      exact hC P G DxG DyG φ (fun a k => (Sf k).potential a) hG hφm hφc
        (ae_fluxHyps_of_fluxCorrector hd h hG.law φ Sf) (hSm Sf) hS

/-- **(9.86) for the correctors of `lemma_9_19_statement`** (`s ≥ 2`): no continuity hypothesis.
`exists_continuous_transfer` gives correctors `ψ` with jointly measurable, almost surely continuous
potentials; almost surely the space integrals for `φ` and `ψ` agree at every `t′ > 0`
(`integrand_eq_of_ae_sub_const`, the representative transfer, FILL c95g), so the time integrals
of their absolute values agree, and `step1_9_86` for `ψ` applies. -/
theorem step1_9_86_transfer (h914 : lemma_9_14_statement) (hb25 : greenConvolution_8_19)
    (hb26 : greenConvolution_8_19_noScale)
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
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hE1 : propositionE1_statement d Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      ∀ x y : Vec d, ∀ t : ℝ, 1 ≤ t → ∀ s : ℝ, 2 ≤ s →
        AEOsBound P (fun a => ∫ t' in t..(t + s - 1), |∫ z,
            (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
              dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                  (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
                (DyG a (t + s - t') x z))|) σ
          (C * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))) := by
  obtain ⟨C, hC⟩ := step1_9_86 h914 hb25 hb26 h427 hd hΛ hE1 hσ hα
  refine ⟨C, fun P G DxG DyG φ hG x y t ht s hs => ?_⟩
  have hP := hG.law
  obtain ⟨ψ, hψm, hψc, -⟩ := exists_continuous_transfer hd hΛ hP G DyG φ
  have h := hC P G DxG DyG ψ hG hψm hψc x y t ht s hs
  have heq : ∀ᵐ a ∂P, (∫ t' in t..(t + s - 1), |∫ z,
        (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
            (fun k => (ψ k).potential a) τ z y) t' * G a (t + s - t') x z +
          dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
              (fun k => (ψ k).potential a) (fun k => (ψ k).grad a) t' z y))
            (DyG a (t + s - t') x z))|) =
      ∫ t' in t..(t + s - 1), |∫ z,
        (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
            (fun k => (φ k).potential a) τ z y) t' * G a (t + s - t') x z +
          dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
              (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
            (DyG a (t + s - t') x z))| := by
    filter_upwards [ae_all_iff.2 fun k => Corrector.ae_grad_eq hd hΛ hP (φ k) (ψ k),
      ae_all_iff.2 fun k => (φ k).weak_gradient, ae_all_iff.2 fun k => (ψ k).weak_gradient,
      ae_all_iff.2 fun k => (ψ k).ae_heatCalculusData hΛ] with a hgr hwφ hwψ hHψ
    have hc : ∀ k, ∃ c : ℝ, (fun z => (φ k).potential a z - (ψ k).potential a z) =ᵐ[volume]
        fun _ => c := fun k =>
      ae_sub_const_of_hasWeakGradient_919 hd (hwφ k)
        (hasWeakGradient_congr_ae isOpen_univ (hwψ k) (ae_eq_refl _)
          (by rw [Measure.restrict_univ]; exact (hgr k).symm))
    choose c hc using hc
    refine intervalIntegral.integral_congr fun t' ht' => ?_
    rw [uIcc_of_le (by linarith)] at ht'
    rw [integrand_eq_of_ae_sub_const a (homogenizedMatrix P) (G a) (DyG a) hc hgr
      (fun k τ hτ y => integrable_mul_heatKernel_of_heatCalculus (hHψ k) hτ y) x y (t + s)
      (lt_of_lt_of_le (by linarith) ht'.1)]
  exact h.of_le_ae (h.1.congr heq) (heq.mono fun a h => h.symm.le)

end Lemma919

end QSH
