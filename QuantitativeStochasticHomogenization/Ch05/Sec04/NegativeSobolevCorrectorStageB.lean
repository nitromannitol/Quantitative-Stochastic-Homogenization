import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSquareFunction
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevPointwise
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenFromSlope
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem46Localization

/-!
# (4.126) below and at the critical exponent

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.6, Theorem 4.24, (4.126) with `p = 2` and an integer `m ≤ d/2`.

The square function bounds `negativeSobolevCorrector_below_of_scales` and
`negativeSobolevCorrector_critical_of_scales` (Remark D.6, (D.26), (D.28)) take two inputs:
* **large heat times, (4.142)**: below the critical exponent, `heatKernel_component_below` at
  `λ = (2m/d + 1)/2`, so that `b = λd/2 > m`, with the exponent `σ > 2` of Lemma A.3 (ii)
  (`two_lt_pointwiseExponent`); at `m = d/2`, Theorem 4.1, (4.2)–(4.3);
* **small heat times, (4.143)**: the Meyers bound `weightedEnergy_rescaled_osBound`, in place of
  the mollifier `ζ_ε`.
The components of (4.142) are summed into the Euclidean norm (`aeOsBound_norm_of_components`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `|∫ Φ_{z,r} F| ≤ ∑ⱼ |∫ Φ_{z,r} Fⱼ|`: component bounds `O_σ(θ)`, `σ ≥ 1`, give `O_σ(d θ)`. -/
theorem aeOsBound_norm_of_components {P : Measure (CoefficientField d Λ)}
    {F : CoefficientField d Λ → Vec d → Vec d} {z : Vec d} {r σ θ : ℝ} (hd : 0 < d)
    (hσ : 1 ≤ σ) (hi : ∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • F a y))
    (hm : AEMeasurable (fun a => euclideanNorm (∫ y, heatKernel z r y • F a y)) P)
    (hc : ∀ j : Fin d, AEOsBound P (fun a => |∫ y, heatKernel z r y * F a y j|) σ θ) :
    AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • F a y)) σ (d * θ) := by
  have hs := aeOsBound_finset_sum Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩ hσ fun j _ => hc j
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  refine hs.of_le_ae hm (hi.mono fun a ha => ?_)
  refine (euclideanNorm_le_sum_abs_apply _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  rw [eval_integral (fun i => ha.eval i) j]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- The weight `exp(-|x|)` and `‖G‖ₑ²` in the form of (4.143) for the square function. -/
theorem lintegral_expWeight_enorm_sq_eq (G : Vec d → ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) * ‖G x‖ₑ ^ 2 =
      ∫⁻ x, ENNReal.ofReal (expWeight (x - 0)) * ENNReal.ofReal (G x ^ 2) := by
  refine lintegral_congr fun x => ?_
  rw [sub_zero, expWeight, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- **(4.126), `α = m < d/2` an integer** (`d ≥ 3`): `O_{2+δ}(C ε^m)`, `δ = δ(m, d, Λ) > 0` chosen
before the law. -/
def NegativeSobolevCorrectorBelow : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∀ m : ℕ, 0 < m → (m : ℝ) < (d : ℝ) / 2 →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z (2 + δ) (C * ε ^ m) ∧
          ∀ᵐ a ∂P,
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) ≤
            ENNReal.ofReal (Z a)

/-- **(4.126), `α = m = d/2`** (`d` even): `O_s(C ε^{d/2} |log ε|^{1/2})` for every
`s ∈ (0, 2)`. -/
def NegativeSobolevCorrectorCritical : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 < Λ → 0 < s → s < 2 → ∀ m : ℕ, (m : ℝ) = (d : ℝ) / 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) ∧
          ∀ᵐ a ∂P,
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (S.corrector e).grad a (ε⁻¹ • x)) +
            vectorNegativeIntegerSobolevNorm m (originBall d 1)
              (fun x => (a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
                S.homogenized.mulVec e) ≤
            ENNReal.ofReal (Z a)

/-- **(4.126) below the critical exponent**, with `δ = σ - 2` and `C` chosen before the law:
(4.142) at `λ = (2m/d + 1)/2` with the exponent `σ = min(4(2 + δ₁)/(4 + δ₁(1 + λ)), 2 + δ₂) > 2`,
and the Meyers bound (4.143) at `σ/2`. -/
theorem negativeSobolevCorrectorBelow_holds : NegativeSobolevCorrectorBelow := by
  intro d hd Λ hΛ m hm0 hmd
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  push_cast at hmd
  have hd0 : (0 : ℝ) < d := by positivity
  set l : ℝ := (2 * ((n : ℝ) + 1) / d + 1) / 2 with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l < 1 := by
    have : 2 * ((n : ℝ) + 1) / d < 1 := by rw [div_lt_one hd0]; linarith
    linarith
  have hld : l * d / 2 = (2 * ((n : ℝ) + 1) + d) / 4 := by
    rw [hl]
    field_simp
    ring
  have hb : (n : ℝ) + 1 < l * d / 2 := by rw [hld]; linarith
  obtain ⟨δ₁, hδ₁, hB⟩ := heatKernel_component_below hd hΛ
  obtain ⟨C₁, hC₁, hBl⟩ := hB l hl0 hl1
  obtain ⟨δ₂, C₂, hδ₂, hC₂, hE⟩ := weightedEnergy_rescaled_osBound hd hΛ
  obtain ⟨Cg, -, hG⟩ := theorem_4_1_gradient hd hΛ one_pos one_lt_two
  obtain ⟨Cf, -, hF⟩ := theorem_4_1_flux hd hΛ one_pos one_lt_two
  obtain ⟨D, hD, hDs⟩ := negativeSobolevCorrector_below_of_scales (Λ := Λ) (by omega : 1 ≤ d) n
  have hσ₁ := two_lt_pointwiseExponent hδ₁ hl0 hl1
  set σ : ℝ := min (4 * (2 + δ₁) / (4 + δ₁ * (1 + l))) (2 + δ₂) with hσ
  have hσ2 : 2 < σ := lt_min hσ₁ (by linarith)
  have hσδ : σ ≤ 2 + δ₂ := min_le_right _ _
  set A : ℝ := d * ((2 * Real.exp 1 - 1) ^ σ⁻¹ * C₁) with hA
  set B : ℝ := (2 * Real.exp 1 - 1) ^ (σ / 2)⁻¹ * C₂ with hB
  have he : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hA0 : 0 < A := mul_pos hd0 (mul_pos (Real.rpow_pos_of_pos (by linarith) _) hC₁)
  have hB0 : 0 < B := mul_pos (Real.rpow_pos_of_pos (by linarith) _) hC₂
  have hq := two_le_quasiTriangleConst (s := σ) (by linarith)
  have hq' := two_le_quasiTriangleConst (s := σ / 2) (by linarith)
  have h4 := one_le_lemmaA4Const (s := σ / 2) (by linarith)
  have hY := heatYoungConst_pos d
  have hW := expWeightMass_pos (d := d)
  refine ⟨σ - 2, 2 * quasiTriangleConst σ * (D * (2 * quasiTriangleConst σ) ^ (d - 1) *
    (quasiTriangleConst (σ / 2) * (lemmaA4Const (σ / 2) * expWeightMass d * A ^ 2 /
      (l * d / 2 - (n + 1)) + heatYoungConst d * B / (n + 1))) ^ (1 / 2 : ℝ)), by linarith,
    by have : 0 < l * d / 2 - (n + 1) := by linarith
       positivity, fun P hP => ?_⟩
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
  obtain ⟨Z, hZm, hZ, hae⟩ := hDs P S e ε σ A (l * d / 2) B hε (by linarith) (by linarith) hB0 hb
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
  exact hZ.mono_scale (le_of_eq (by ring))

/-- **(4.126) at the critical exponent `m = d/2`**: (4.142) by Theorem 4.1, (4.2)–(4.3), at the
exponent `s`, and the Meyers bound (4.143) at `s/2`. -/
theorem negativeSobolevCorrectorCritical_holds : NegativeSobolevCorrectorCritical := by
  intro d hd Λ s hΛ hs0 hs2 m hm
  have hm1 : 1 ≤ m := by
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : (1 : ℝ) ≤ m := by rw [hm]; linarith
    exact_mod_cast this
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  push_cast at hm
  obtain ⟨Cg, hCg, hG⟩ := theorem_4_1_gradient hd hΛ hs0 hs2
  obtain ⟨Cf, hCf, hF⟩ := theorem_4_1_flux hd hΛ hs0 hs2
  obtain ⟨δ₂, C₂, hδ₂, hC₂, hE⟩ := weightedEnergy_rescaled_osBound hd hΛ
  obtain ⟨D, hD, hDs⟩ := negativeSobolevCorrector_critical_of_scales (Λ := Λ) (by omega : 1 ≤ d) n
  set A : ℝ := Cg + Cf with hA
  set B : ℝ := (2 * Real.exp 1 - 1) ^ (s / 2)⁻¹ * C₂ with hB
  have he : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hB0 : 0 < B := mul_pos (Real.rpow_pos_of_pos (by linarith) _) hC₂
  have hq := two_le_quasiTriangleConst hs0
  have hq' := two_le_quasiTriangleConst (s := s / 2) (by linarith)
  have h4 := one_le_lemmaA4Const (s := s / 2) (by linarith)
  have hY := heatYoungConst_pos d
  have hW := expWeightMass_pos (d := d)
  have hl2 := Real.log_pos one_lt_two
  refine ⟨2 * quasiTriangleConst s * (D * (2 * quasiTriangleConst s) ^ (d - 1) *
    (quasiTriangleConst (s / 2) * (2 * (lemmaA4Const (s / 2) * expWeightMass d * A ^ 2) +
      heatYoungConst d * B / ((n + 1) * Real.log 2))) ^ (1 / 2 : ℝ)), by positivity,
    fun P hP => ?_⟩
  have := hP.1
  obtain ⟨S⟩ := (uniformGaussianInputs_holds hd hΛ).nonempty_homogenizationData P hP
  refine ⟨S, fun e he ε hε hε2 => ?_⟩
  have hexp : ∀ r : ℝ, r ^ (-(d : ℝ) / 2) = r ^ (-((n : ℝ) + 1)) := fun r => by
    rw [neg_div, ← hm]
  have hsmall : ∀ {W : CoefficientField d Λ → ℝ}, OsBound P W ((2 + δ₂) / 2) C₂ →
      OsBound P W (s / 2) B := fun h => h.mono_exponent (by linarith) (by linarith)
  obtain ⟨W, hWos, -, hWae⟩ := hE P hP S e he ε hε hε2 0
  obtain ⟨Z, hZm, hZ, hae⟩ := hDs P S e ε s A B hε hε2 hs0 hB0
    (fun z r hr1 _ => ⟨(hG P hP S e he z r hr1).1, (hG P hP S e he z r hr1).2.mono_scale
      (by rw [hexp]; gcongr; linarith)⟩)
    (fun z r hr1 _ => ⟨(hF P hP S e he z r hr1).1, (hF P hP S e he z r hr1).2.mono_scale
      (by rw [hexp]; gcongr; linarith)⟩)
    (fun j => ⟨W, hsmall hWos, hWae.mono fun a ha => by
      rw [lintegral_expWeight_enorm_sq_eq (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)]
      exact (ha j).1⟩)
    (fun j => ⟨W, hsmall hWos, hWae.mono fun a ha => by
      rw [lintegral_expWeight_enorm_sq_eq (fun x => ((a (ε⁻¹ • x)).mulVec
        (e + (S.corrector e).grad a (ε⁻¹ • x)) - S.homogenized.mulVec e) j)]
      exact (ha j).2⟩)
  refine ⟨Z, hZm, hZ.mono_scale (le_of_eq ?_), hae⟩
  rw [← hm, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  ring

end QSH
