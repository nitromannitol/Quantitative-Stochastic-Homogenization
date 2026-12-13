import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorFracScales

/-!
# (4.126) for non-integer orders `α`, `α − ⌊α⌋ ≠ 1/2`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.6, Theorem 4.24, (4.126) with `p = 2` (AKM.txt 11101-11124) for `α ∉ ℕ`, in the norm
(B.4) of `H^{-α}(B₁)` (`negativeSobolevNormBall`); statement draft qa-424f, approved by lc-coord2.
The critical exponent `α − ⌊α⌋ = 1/2` of (D.28) is excluded (statement erratum D6-frac, lc-coord
ruling 2026-12-09T04:00Z option (a)); `α = d/2` is then impossible for `α ∉ ℕ`.

The proof is the printed one for `α ∉ ℕ` (AKM.txt 11535-11600) at `p = 2`: (D.28)
(`remarkD6_D28`), the split of the times at `ε²`, the small times by (4.143) without the
mollifier (the Meyers bound `weightedEnergy_rescaled_osBound`), the large times by (4.142):
* `α < d/2`: `heatKernel_component_below` at `λ = (2α/d + 1)/2 ∈ (2α/d, 1)`, decay
  `r^{-λd/2}`, `λd/2 > α`, with the exponent `σ > 2` of Lemma A.3 (ii);
* `α > d/2`: Theorem 4.1, (4.2)–(4.3) (`theorem_4_1_gradient`, `theorem_4_1_flux`), decay
  `r^{-d/2}`, at the exponent `s`;
and Lemma A.4 over `(x, t)` (`exists_osBound_vectorFrac_rescaled`). The time integrals give
`ε^{2 min(α, b)}` (`fracSquareScale_le`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **(4.126), `p = 2`, `α ∉ ℕ`, `α − ⌊α⌋ ≠ 1/2`, `α < d/2`**: `O_{2+δ}(C ε^α)` in the norm
(B.4) of `H^{-α}(B₁)` (componentwise sum), `δ = δ(α, d, Λ) > 0` and `C` chosen before the law.
The order `α − ⌊α⌋ = 1/2` is excluded (statement erratum D6-frac). Statement draft qa-424f. -/
def NegativeSobolevCorrectorFracBelow : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∀ α : ℝ, 0 < α → (∀ k : ℕ, α ≠ k) →
    α - ⌊α⌋ ≠ 1 / 2 → α < (d : ℝ) / 2 →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z (2 + δ) (C * ε ^ α) ∧
          ∀ᵐ a ∂P,
            (∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)) +
            ∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) j) ≤
            ENNReal.ofReal (Z a)

/-- **(4.126), `p = 2`, `α ∉ ℕ`, `α − ⌊α⌋ ≠ 1/2`, `α > d/2`**: `O_s(C ε^{d/2})` for every
`s ∈ (0, 2)`, in the norm (B.4) of `H^{-α}(B₁)` (componentwise sum), `C` chosen before the law.
The order `α − ⌊α⌋ = 1/2` is excluded (statement erratum D6-frac). Statement draft qa-424f. -/
def NegativeSobolevCorrectorFracAbove : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 < Λ → 0 < s → s < 2 → ∀ α : ℝ, (∀ k : ℕ, α ≠ k) →
    α - ⌊α⌋ ≠ 1 / 2 → (d : ℝ) / 2 < α →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P,
            (∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)) +
            ∑ j : Fin d, negativeSobolevNormBall α 2
              (fun x => ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) j) ≤
            ENNReal.ofReal (Z a)

theorem fracScaleConst_pos {α σ A b B : ℝ} (hα : 0 < α) (hb : b ≠ α) (hσ : 0 < σ)
    (hB : 0 < B) : 0 < fracScaleConst d α σ A b B := by
  have hq := two_le_quasiTriangleConst (half_pos hσ)
  have hL := one_le_lemmaA4Const (half_pos hσ)
  have hab : 0 < |b - α| := abs_pos.mpr (sub_ne_zero.mpr hb)
  have := expWeightMass_pos (d := d)
  have := heatYoungConst_pos d
  unfold fracScaleConst
  have : 0 < heatYoungConst d * B / α := by positivity
  have : 0 ≤ lemmaA4Const (σ / 2) * expWeightMass d * A ^ 2 / |b - α| := by positivity
  positivity

/-- **(4.126) for `α ∉ ℕ` from the scales**: (4.142) with the decay `r^{-b}`, `b ≠ α`, at the
radii `1 ≤ r ≤ ε⁻¹`, and (4.143) for `p = 2`, for the corrector gradient and the flux, give
`O_σ(K ε^{min(α, b)})` for the sum of the norms (B.4). `D = D(α, d)` is the constant of (D.28). -/
theorem negativeSobolevCorrector_frac_of_scales (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α)
    (hαh : α - ⌊α⌋ ≠ 1 / 2) :
    ∃ D : ℝ, 0 < D ∧ ∀ (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P]
      (S : HomogenizationData P) (e : Vec d) (ε σ A b B : ℝ), 0 < ε → ε < 1 → 0 < σ → 0 < B →
      b ≠ α →
      (∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • (S.corrector e).grad a y)) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • (S.corrector e).grad a y))
          σ (A * r ^ (-b))) →
      (∀ (z : Vec d) (r : ℝ), 1 ≤ r → r ≤ ε⁻¹ →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y •
          ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e))) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y •
          ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)))
          σ (A * r ^ (-b))) →
      (∀ j : Fin d, ∃ W : CoefficientField d Λ → ℝ, OsBound P W (σ / 2) B ∧ ∀ᵐ a ∂P,
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          ‖(S.corrector e).grad a (ε⁻¹ • x) j‖ₑ ^ 2 ≤ ENNReal.ofReal (W a)) →
      (∀ j : Fin d, ∃ W : CoefficientField d Λ → ℝ, OsBound P W (σ / 2) B ∧ ∀ᵐ a ∂P,
        ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          ‖((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
            S.homogenized.mulVec e) j‖ₑ ^ 2 ≤ ENNReal.ofReal (W a)) →
      ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
        OsBound P Z σ (2 * quasiTriangleConst σ * (D * (2 * quasiTriangleConst σ) ^ (d - 1) *
          fracScaleConst d α σ A b B ^ (1 / 2 : ℝ) * ε ^ min α b)) ∧
        ∀ᵐ a ∂P,
          (∑ j : Fin d, negativeSobolevNormBall α 2
            (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)) +
          ∑ j : Fin d, negativeSobolevNormBall α 2
            (fun x => ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
              S.homogenized.mulVec e) j) ≤
          ENNReal.ofReal (Z a) := by
  obtain ⟨D, hD, hv⟩ := exists_osBound_vectorFrac_rescaled.{0} hd hα hαh
  refine ⟨D, hD, fun P _ S e ε σ A b B hε hε1 hσ hB hbα hlg hlf hsg hsf => ?_⟩
  have hq := two_le_quasiTriangleConst hσ
  have hDq : 0 ≤ D * (2 * quasiTriangleConst σ) ^ (d - 1) :=
    mul_nonneg hD.le (pow_nonneg (by linarith) _)
  have hκ := (fracScaleConst_pos (d := d) (A := A) hα hbα hσ hB).le
  have hscale : D * (2 * quasiTriangleConst σ) ^ (d - 1) *
      fracSquareScale d α σ A b B ε ^ (1 / 2 : ℝ) ≤ D * (2 * quasiTriangleConst σ) ^ (d - 1) *
        fracScaleConst d α σ A b B ^ (1 / 2 : ℝ) * ε ^ min α b := by
    rw [mul_assoc _ (fracScaleConst d α σ A b B ^ (1 / 2 : ℝ)),
      ← rpow_half_mul_sq_sqfn hκ (Real.rpow_nonneg hε.le _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (fracSquareScale_nonneg hα hε hσ hB.le) (fracSquareScale_le hα hbα hε hε1 hσ hB.le)
      (by norm_num)) hDq
  obtain ⟨Z₁, -, hZ₁, hZ₁le⟩ := hv P (S.corrector e).grad (S.corrector e).measurable_grad
    ε σ A b B hε hε1 hσ hlg hsg
  obtain ⟨Z₂, -, hZ₂, hZ₂le⟩ := hv P (fluxVersion S e) (measurable_fluxVersion S e) ε σ A b B
    hε hε1 hσ (fun z r hr1 hr2 => fluxVersion_large_of_flux S e (hlf z r hr1 hr2)) fun j => by
      obtain ⟨W, hW, hWle⟩ := hsf j
      exact ⟨W, hW, fluxVersion_small_of_flux S e hε j hWle⟩
  have h := osBound_add_quasi (hZ₁.mono_scale hscale).max_zero (hZ₂.mono_scale hscale).max_zero
  refine ⟨fun a => max (Z₁ a) 0 + max (Z₂ a) 0, h.1, h.mono_scale (le_of_eq (by ring)), ?_⟩
  filter_upwards [hZ₁le, hZ₂le] with a ha1 ha2
  have hcongr : ∑ j : Fin d, negativeSobolevNormBall α 2
      (fun x => fluxVersion S e a (ε⁻¹ • x) j) =
      ∑ j : Fin d, negativeSobolevNormBall α 2
        (fun x => ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
          S.homogenized.mulVec e) j) := by
    refine Finset.sum_congr rfl fun j _ => negativeSobolevNormBall_congr_ae ?_
    filter_upwards [ae_fluxVersion_rescaled_eq S e a hε] with x hx
    rw [hx]
  rw [← hcongr, ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
  exact add_le_add (ha1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    (ha2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- **(4.126), `α ∉ ℕ`, below the critical exponent**, with `δ = σ − 2` and `C` chosen before the
law: (4.142) at `λ = (2α/d + 1)/2 ∈ (2α/d, 1)` with the exponent
`σ = min(4(2 + δ₁)/(4 + δ₁(1 + λ)), 2 + δ₂) > 2` (Lemma A.3 (ii)), and the Meyers bound (4.143)
at `σ/2`. -/
theorem negativeSobolevCorrectorFracBelow_holds : NegativeSobolevCorrectorFracBelow := by
  intro d hd Λ hΛ α hα0 _ hαh hαd
  have hd0 : (0 : ℝ) < d := by positivity
  set l : ℝ := (2 * α / d + 1) / 2 with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by
    have : 2 * α / d < 1 := by rw [div_lt_one hd0]; linarith
    linarith
  have hld : l * d / 2 = (2 * α + d) / 4 := by
    rw [hl]
    field_simp
    ring
  have hb : α < l * d / 2 := by rw [hld]; linarith
  obtain ⟨δ₁, hδ₁, hB⟩ := heatKernel_component_below hd hΛ
  obtain ⟨C₁, hC₁, hBl⟩ := hB l hl0 hl1
  obtain ⟨δ₂, C₂, hδ₂, hC₂, hE⟩ := weightedEnergy_rescaled_osBound hd hΛ
  obtain ⟨Cg, -, hG⟩ := theorem_4_1_gradient hd hΛ one_pos one_lt_two
  obtain ⟨Cf, -, hF⟩ := theorem_4_1_flux hd hΛ one_pos one_lt_two
  obtain ⟨D, hD, hDs⟩ := negativeSobolevCorrector_frac_of_scales (Λ := Λ) (by omega : 1 ≤ d)
    hα0 hαh
  have hσ₁ := two_lt_pointwiseExponent hδ₁ hl0 hl1
  set σ : ℝ := min (4 * (2 + δ₁) / (4 + δ₁ * (1 + l))) (2 + δ₂) with hσ
  have hσ2 : 2 < σ := lt_min hσ₁ (by linarith)
  have hσδ : σ ≤ 2 + δ₂ := min_le_right _ _
  set A : ℝ := d * ((2 * Real.exp 1 - 1) ^ σ⁻¹ * C₁) with hA
  set B : ℝ := (2 * Real.exp 1 - 1) ^ (σ / 2)⁻¹ * C₂ with hB
  have he : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hB0 : 0 < B := mul_pos (Real.rpow_pos_of_pos (by linarith) _) hC₂
  have hq := two_le_quasiTriangleConst (s := σ) (by linarith)
  have hκ := Real.rpow_pos_of_pos (fracScaleConst_pos (d := d) (A := A) hα0 hb.ne'
    (by linarith : 0 < σ) hB0) (1 / 2 : ℝ)
  refine ⟨σ - 2, 2 * quasiTriangleConst σ * (D * (2 * quasiTriangleConst σ) ^ (d - 1) *
    fracScaleConst d α σ A (l * d / 2) B ^ (1 / 2 : ℝ)), by linarith, by positivity,
    fun P hP => ?_⟩
  have := hP.1
  obtain ⟨S⟩ := (uniformGaussianInputs_holds hd hΛ).nonempty_homogenizationData P hP
  refine ⟨S, fun e he ε hε hε2 => ?_⟩
  have hmono : ∀ {X : CoefficientField d Λ → ℝ} {r : ℝ},
      AEOsBound P X (4 * (2 + δ₁) / (4 + δ₁ * (1 + l))) (C₁ * r ^ (-(l * d) / 2)) →
      AEOsBound P X σ ((2 * Real.exp 1 - 1) ^ σ⁻¹ * (C₁ * r ^ (-(l * d) / 2))) :=
    fun h => h.mono_exponent (by linarith) (min_le_left _ _)
  have hlarge : ∀ {z : Vec d} {r : ℝ} {F : CoefficientField d Λ → Vec d → Vec d},
      (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • F a y)) →
      AEMeasurable (fun a => euclideanNorm (∫ y, heatKernel z r y • F a y)) P →
      (∀ j : Fin d, AEOsBound P (fun a => |∫ y, heatKernel z r y * F a y j|) σ
        ((2 * Real.exp 1 - 1) ^ σ⁻¹ * (C₁ * r ^ (-(l * d) / 2)))) →
      AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • F a y)) σ
        (A * r ^ (-(l * d / 2))) := fun hi hm hc =>
    (aeOsBound_norm_of_components (by omega) (by linarith) hi hm hc).mono_scale
      (le_of_eq (by rw [hA, neg_div]; ring))
  have hsmall : ∀ {W : CoefficientField d Λ → ℝ}, OsBound P W ((2 + δ₂) / 2) C₂ →
      OsBound P W (σ / 2) B := fun h =>
    h.mono_exponent (by linarith) (by linarith)
  obtain ⟨W, hWos, -, hWae⟩ := hE P hP S e he ε hε hε2 0
  obtain ⟨Z, hZm, hZ, hae⟩ := hDs P S e ε σ A (l * d / 2) B hε (by linarith) (by linarith) hB0
    hb.ne'
    (fun z r hr1 _ => ⟨(hG P hP S e he z r hr1).1, hlarge (hG P hP S e he z r hr1).1
      (hG P hP S e he z r hr1).2.1 fun j => hmono (hBl P hP S e he z r hr1 j).1⟩)
    (fun z r hr1 _ => ⟨(hF P hP S e he z r hr1).1, hlarge (hF P hP S e he z r hr1).1
      (hF P hP S e he z r hr1).2.1 fun j => hmono (hBl P hP S e he z r hr1 j).2⟩)
    (fun j => ⟨W, hsmall hWos, hWae.mono fun a ha => by
      rw [lintegral_expWeight_enorm_sq_eq (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)]
      exact (ha j).1⟩)
    (fun j => ⟨W, hsmall hWos, hWae.mono fun a ha => by
      rw [lintegral_expWeight_enorm_sq_eq (fun x => ((a (ε⁻¹ • x)).mulVec
        (e + (S.corrector e).grad a (ε⁻¹ • x)) - S.homogenized.mulVec e) j)]
      exact (ha j).2⟩)
  refine ⟨Z, hZm, ?_, hae⟩
  rw [show 2 + (σ - 2) = σ by ring]
  rw [min_eq_left hb.le] at hZ
  exact hZ.mono_scale (le_of_eq (by ring))

/-- **(4.126), `α ∉ ℕ`, above the critical exponent**: (4.142) by Theorem 4.1, (4.2)–(4.3), at
the exponent `s`, and the Meyers bound (4.143) at `s/2`. -/
theorem negativeSobolevCorrectorFracAbove_holds : NegativeSobolevCorrectorFracAbove := by
  intro d hd Λ s hΛ hs0 hs2 α _ hαh hαd
  have hd0 : (0 : ℝ) < d := by positivity
  have hα0 : 0 < α := by linarith [div_pos hd0 two_pos]
  obtain ⟨Cg, hCg, hG⟩ := theorem_4_1_gradient hd hΛ hs0 hs2
  obtain ⟨Cf, hCf, hF⟩ := theorem_4_1_flux hd hΛ hs0 hs2
  obtain ⟨δ₂, C₂, hδ₂, hC₂, hE⟩ := weightedEnergy_rescaled_osBound hd hΛ
  obtain ⟨D, hD, hDs⟩ := negativeSobolevCorrector_frac_of_scales (Λ := Λ) (by omega : 1 ≤ d)
    hα0 hαh
  set A : ℝ := Cg + Cf with hA
  set B : ℝ := (2 * Real.exp 1 - 1) ^ (s / 2)⁻¹ * C₂ with hB
  have he : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hB0 : 0 < B := mul_pos (Real.rpow_pos_of_pos (by linarith) _) hC₂
  have hq := two_le_quasiTriangleConst hs0
  have hκ := Real.rpow_pos_of_pos (fracScaleConst_pos (d := d) (A := A) hα0 hαd.ne hs0 hB0)
    (1 / 2 : ℝ)
  refine ⟨2 * quasiTriangleConst s * (D * (2 * quasiTriangleConst s) ^ (d - 1) *
    fracScaleConst d α s A ((d : ℝ) / 2) B ^ (1 / 2 : ℝ)), by positivity, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨S⟩ := (uniformGaussianInputs_holds hd hΛ).nonempty_homogenizationData P hP
  refine ⟨S, fun e he ε hε hε2 => ?_⟩
  have hsmall : ∀ {W : CoefficientField d Λ → ℝ}, OsBound P W ((2 + δ₂) / 2) C₂ →
      OsBound P W (s / 2) B := fun h => h.mono_exponent (by linarith) (by linarith)
  obtain ⟨W, hWos, -, hWae⟩ := hE P hP S e he ε hε hε2 0
  obtain ⟨Z, hZm, hZ, hae⟩ := hDs P S e ε s A ((d : ℝ) / 2) B hε (by linarith) hs0 hB0 hαd.ne
    (fun z r hr1 _ => ⟨(hG P hP S e he z r hr1).1, (hG P hP S e he z r hr1).2.mono_scale
      (by rw [neg_div]; gcongr; linarith)⟩)
    (fun z r hr1 _ => ⟨(hF P hP S e he z r hr1).1, (hF P hP S e he z r hr1).2.mono_scale
      (by rw [neg_div]; gcongr; linarith)⟩)
    (fun j => ⟨W, hsmall hWos, hWae.mono fun a ha => by
      rw [lintegral_expWeight_enorm_sq_eq (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)]
      exact (ha j).1⟩)
    (fun j => ⟨W, hsmall hWos, hWae.mono fun a ha => by
      rw [lintegral_expWeight_enorm_sq_eq (fun x => ((a (ε⁻¹ • x)).mulVec
        (e + (S.corrector e).grad a (ε⁻¹ • x)) - S.homogenized.mulVec e) j)]
      exact (ha j).2⟩)
  rw [min_eq_right hαd.le] at hZ
  exact ⟨Z, hZm, hZ.mono_scale (le_of_eq (by ring)), hae⟩

end QSH
