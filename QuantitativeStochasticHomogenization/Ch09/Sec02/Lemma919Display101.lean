import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display98

/-!
# Lemma 9.19, Step 1: (9.101), the first term of (9.87)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, p. 387:

"Therefore, combining (9.98) and (9.100), we get
|∫_{R^d} (f(t′, z, y) + g(t′, z, y)) ∇²_z Q(t′, z, y) ∇_y P(t + s − t′, x, z) dz|
⩽ O_{2+δ}(C(t′)^{−1}(t + s − t′)^{−1/2}Φ((t + s)/α, z − y)) if d > 2,
  O_σ(C log^{1/2}(1 + t′)(t′)^{−1}(t + s − t′)^{−1/2}Φ((t + s)/α, z − y)) if d = 2. (9.101)"

* `display_9_101`: the first term of (9.87) (as in `ae_abs_integral_le_9_87`, with the flux
  correctors centred at their averages over `E_{t′}`), from (9.98) (`display_9_98`) and (9.100)
  (`display_9_100`, given (9.99) as the hypothesis `h99`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- `z ↦ |∇²_z f| ` is measurable (`hessianNorm` of any function). -/
theorem measurable_hessianNorm (f : Vec d → ℝ) : Measurable (hessianNorm f) := by
  unfold hessianNorm
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => (measurable_coordinateDerivative i _).pow_const 2)


/-- `X ≤ O_s(θ)` gives `max X 0 ≤ O_s(θ)`. -/
theorem aeOsBound_max_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s θ : ℝ} (h : AEOsBound P X s θ) : AEOsBound P (fun ω => max (X ω) 0) s θ := by
  refine ⟨h.1.max aemeasurable_const, h.2.1, h.2.2.1, ?_⟩
  simp only [max_eq_left (le_max_right _ (0 : ℝ))]
  exact h.2.2.2

/-- Splitting `∫(f + g)hD` when the `f`-part is a.e. measurable. -/
theorem lintegral_add_split_le {f g hq D : Vec d → ℝ}
    (hAE : AEMeasurable (fun z => ENNReal.ofReal (f z * hq z * D z)))
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z) (hq0 : ∀ z, 0 ≤ hq z) (hD0 : ∀ z, 0 ≤ D z)
    {X Y : ℝ} (h1 : ∫⁻ z, ENNReal.ofReal (f z * hq z * D z) ≤ ENNReal.ofReal X)
    (h2 : ∫⁻ z, ENNReal.ofReal (g z * hq z * D z) ≤ ENNReal.ofReal Y) :
    ∫⁻ z, ENNReal.ofReal ((f z + g z) * hq z * D z) ≤ ENNReal.ofReal (max X 0 + max Y 0) := by
  have e : ∀ z, ENNReal.ofReal ((f z + g z) * hq z * D z) =
      ENNReal.ofReal (f z * hq z * D z) + ENNReal.ofReal (g z * hq z * D z) := by
    intro z
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (hf0 z) (hq0 z)) (hD0 z))
      (mul_nonneg (mul_nonneg (hg0 z) (hq0 z)) (hD0 z))]
    congr 1
    ring
  calc ∫⁻ z, ENNReal.ofReal ((f z + g z) * hq z * D z)
      = ∫⁻ z, (ENNReal.ofReal (f z * hq z * D z) + ENNReal.ofReal (g z * hq z * D z)) :=
        lintegral_congr e
    _ = (∫⁻ z, ENNReal.ofReal (f z * hq z * D z)) + ∫⁻ z, ENNReal.ofReal (g z * hq z * D z) :=
        lintegral_add_left' hAE (fun z => ENNReal.ofReal (g z * hq z * D z))
    _ ≤ ENNReal.ofReal X + ENNReal.ofReal Y := add_le_add h1 h2
    _ ≤ ENNReal.ofReal (max X 0) + ENNReal.ofReal (max Y 0) :=
        add_le_add (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    _ = ENNReal.ofReal (max X 0 + max Y 0) :=
        (ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)).symm

/-- **(9.101)** (p. 387), in the book's sense, with `T = t + s`: for `1 ≤ t′` and
`t′ + 1 ≤ T`, the first term of (9.87),
`∫ (|f| + |g|)(t′, z, y)|∇²_z Q(t′, z, y)||∇_y P(T − t′, x, z)| dz` with `f` centred at the averages
over `E_{t′}` (`fluxAverage919`), is almost surely at most
`X ≤ O_σ(C dimLog(1 + t′)(t′)^{−1}(t′ ∧ (T − t′))^{−1/2}T^{−d/2}exp(−α|x − y|²/(4T)))`: the sum of
(9.98) (`display_9_98`) and (9.100) (`display_9_100`, with (9.99) as the hypothesis `h99`, here at
the exponent `max σ 1`; proved by `Lemma919Display99`). The right side has the argument
`(T/α, x − y)` in place of the printed `(·, z − y)`: print slip (erratum L919-S2). Filled gap: on
{t' < X_sigma(y)^2} only (`greenConvolution_8_19_noScale`); Lemma 8.19 (`greenConvolution_8_19`) as printed for t' >= X_sigma(y)^2: the factor
`(t′ ∧ (T − t′))^{−1/2}`. -/
theorem display_9_101 (h914 : lemma_9_14_statement) (hb25 : greenConvolution_8_19)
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
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ}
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
        ∃ X : CoefficientField d Λ → ℝ,
          (∀ᵐ a ∂P, ∫⁻ z, ENNReal.ofReal ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                |S a k z i j - fluxAverage919 S a (if t' < T - t' then y else x)
                  (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')) k i j| +
              ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                |a z i j * ((φ k).potential a z -
                  correctorHeatAverage ((φ k).potential a) t' y)|) *
              hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t' x' y) z *
              euclideanNorm (DyG a (T - t') x z)) ≤ ENNReal.ofReal (X a)) ∧
          AEOsBound P X σ (C * dimLog d (1 + t') * t'⁻¹ * (Real.sqrt (min (T - t') t'))⁻¹ *
            T ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * T))) := by
  set s := max σ 1 with hsdef
  have hs1 : 1 ≤ s := le_max_right _ _
  have hs : s ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, max_lt hσ.2 (by norm_num)⟩
  obtain ⟨C98, h98⟩ := display_9_98 h914 hb25 hb26 h427 hd hΛ hs hα
  obtain ⟨C100, h100⟩ := display_9_100 h914 hb25 hb26 hd hΛ (σ := s) hα C99
  refine ⟨(2 * Real.exp 1 - 1) ^ σ⁻¹ * (C100 + C98),
    fun P G DxG DyG φ S hG hφm hφc hSm h99 x y T t' ht' htT => ?_⟩
  have htT' : t' < T := by linarith
  have hr : 0 < T - t' := by linarith
  obtain ⟨X98, hX98, hO98⟩ := h98 P G DxG DyG φ hG hφm hφc x y T t' ht' htT'
  obtain ⟨X100, hX100, hO100⟩ := h100 P G DxG DyG S hG hSm h99 x y T t' ht' htT
  have := hG.law.1
  refine ⟨fun a => max (X100 a) 0 + max (X98 a) 0, ?_, ?_⟩
  · filter_upwards [hX98, hX100, hSm] with a h1 h2 haS
    have hfm : Measurable fun z => ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
        |S a k z i j - fluxAverage919 S a (if t' < T - t' then y else x)
          (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')) k i j| :=
      Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ => ((haS k i j).sub measurable_const).abs
    have hc : ∀ i, AEMeasurable (fun z => DyG a (T - t') x z i) := fun i =>
      (locallyIntegrableOn_univ.1
        ((hG.family.sliceGradY a (T - t') hr x) i).2.1).aestronglyMeasurable.aemeasurable
    have hD : AEMeasurable fun z => euclideanNorm (DyG a (T - t') x z) := by
      unfold euclideanNorm euclideanSq dot
      exact Real.continuous_sqrt.measurable.comp_aemeasurable
        (Finset.aemeasurable_fun_sum _ fun i _ => (hc i).mul (hc i))
    exact lintegral_add_split_le
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((hfm.aemeasurable.mul (measurable_hessianNorm _).aemeasurable).mul hD))
      (fun z => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun z => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (fun z => Real.sqrt_nonneg _) (fun z => Real.sqrt_nonneg _) h2 h1
  · have hsum := ((aeOsBound_max_zero hO100).add (aeOsBound_max_zero hO98) hs1).mono_exponent
      hσ.1 (le_max_left σ 1)
    refine hsum.mono_scale (le_of_eq ?_)
    ring

end Lemma919

end QSH
