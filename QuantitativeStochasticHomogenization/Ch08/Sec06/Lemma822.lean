import QuantitativeStochasticHomogenization.Ch08.Sec06.GreenInputs
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace

/-!
# Section 8.6: Lemma 8.22, the first steps of the proof

Armstrong–Kuusi–Mourrat, Section 8.6, plan task G4, the proof of Lemma 8.22 (AKM 20744-20815).
This module contains the steps of the printed proof that come before Poincaré's inequality.

* **Duhamel and zero mass** (AKM 20748-20760): for every constant `m`,
  `|Q(t, x, s, y) - P(t, x, y)| ≤ C ∫ t^{-d/2}-envelope(s, z - y) |P(t - s, x, z) - m| dz`
  (`abs_greenInitialValueApprox_sub_green_le`), with `m = (P(t - s, x, ·))_{B_{√s}(y)}` in the print.
  The bound of `P̄` enters through the hypothesis `hPbar`, with a constant chosen before the
  matrix: this is the order of the statement (`∃ C` before `aBar`).
* **The triangle inequality between the two means** (AKM 20771-20777, first inequality):
  `⨍_{B_{rρ}(y)} |f - (f)_{B_ρ(y)}| ≤ 2 r^d ⨍_{B_{rρ}(y)} |f - (f)_{B_{rρ}(y)}|` for `r ≥ 1`
  (`setAverage_abs_sub_setAverage_ball_le`), so that
  `r^d ⨍ |f - (f)_{B_{√s}(y)}| ≤ 2 r^{2d} ⨍ |f - (f)_{B_{r√s}(y)}|`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Duhamel's formula and the zero mass -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- **Duhamel's formula with the zero mass** (AKM 20748-20760). Let `0 < s < t`, `α' ∈ (0, Λ⁻¹)`,
`P̄(s, ·) ≤ CP gaussianDecay α' s` and the Aronson bound (E.7) with exponent `α'`. Then for every
constant `m`,
`|Q(t, x, s, y) - P(t, x, y)| ≤ (CP + CA(α')) ∫ gaussianDecay α' s (z - y) |P(t - s, x, z) - m| dz`,
and the integrand on the right is integrable. -/
theorem abs_greenInitialValueApprox_sub_green_le (hd : 0 < d) {A : Mat d}
    (hsymm : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ)
    (hP : IsParabolicGreenFunction a P DxP DyP) {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA)
    {α' : ℝ} (hα' : 0 < α') (hα'Λ : α' < Λ⁻¹) {CP : ℝ}
    (hPbar : ∀ s : ℝ, 0 < s → ∀ x : Vec d, homogenizedHeatKernel A s x ≤ CP * gaussianDecay α' s x)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (x y : Vec d) (m : ℝ) :
    Integrable (fun z => gaussianDecay α' s (z - y) * |P (t - s) x z - m|) ∧
      |greenInitialValueApprox A P t x s y - P t x y| ≤
        (CP + max (CA α') 0) * ∫ z, gaussianDecay α' s (z - y) * |P (t - s) x z - m| := by
  have hτ : 0 < t - s := sub_pos.mpr hst
  -- the difference `D = P̄(s, · - y) - P(s, ·, y)`
  set D : Vec d → ℝ := fun z => homogenizedHeatKernel A s (z - y) - P s z y with hDdef
  have hD : Integrable D :=
    ((integrable_homogenizedHeatKernel hsymm hA hs).comp_sub_right y).sub
      (integrable_green_slice hP hs y)
  have hD0 : ∫ z, D z = 0 := integral_homogenizedHeatKernel_sub_green_eq_zero hsymm hA hP hs y
  -- `P(t - s, x, ·)` is bounded and measurable
  obtain ⟨M, hM⟩ := exists_green_le hd a hP hτ
  have hfb : ∀ z, ‖P (t - s) x z‖ ≤ M := fun z => by
    rw [Real.norm_of_nonneg (hP.nonneg _ hτ x z)]
    exact hM _ le_rfl x z
  have hfm : AEStronglyMeasurable (fun z => P (t - s) x z) volume :=
    (integrable_green_slice_snd hP hτ x).aestronglyMeasurable
  have hfmm : AEStronglyMeasurable (fun z => |P (t - s) x z - m|) volume :=
    continuous_abs.comp_aestronglyMeasurable (hfm.sub aestronglyMeasurable_const)
  have hfmb : ∀ z, ‖|P (t - s) x z - m|‖ ≤ M + |m| := fun z => by
    rw [Real.norm_eq_abs, abs_abs]
    calc |P (t - s) x z - m| ≤ |P (t - s) x z| + |m| := abs_sub _ _
      _ ≤ M + |m| := by
          have := hfb z
          rw [Real.norm_eq_abs] at this
          linarith
  -- integrability of the right side
  have hg : Integrable (fun z => gaussianDecay α' s (z - y)) :=
    (integrable_gaussianDecay hα' hs).comp_sub_right y
  have hR : Integrable (fun z => gaussianDecay α' s (z - y) * |P (t - s) x z - m|) := by
    have h := hg.bdd_mul hfmm (Eventually.of_forall hfmb)
    refine h.congr (Eventually.of_forall fun z => ?_)
    show |P (t - s) x z - m| * gaussianDecay α' s (z - y) =
      gaussianDecay α' s (z - y) * |P (t - s) x z - m|
    exact mul_comm _ _
  refine ⟨hR, ?_⟩
  -- the integral of `D (f - m)` is the integral of `D f`
  have hDf : Integrable (fun z => D z * P (t - s) x z) := by
    have h := hD.bdd_mul hfm (Eventually.of_forall hfb)
    refine h.congr (Eventually.of_forall fun z => ?_)
    show P (t - s) x z * D z = D z * P (t - s) x z
    exact mul_comm _ _
  have hzero : ∫ z, D z * P (t - s) x z = ∫ z, D z * (P (t - s) x z - m) := by
    have h1 : (fun z => D z * (P (t - s) x z - m)) = fun z => D z * P (t - s) x z - m * D z := by
      funext z
      ring
    rw [h1, integral_sub hDf (hD.const_mul m), integral_const_mul, hD0, mul_zero, sub_zero]
  -- the pointwise bound of `D`
  have hDb : ∀ z, |D z| ≤ (CP + max (CA α') 0) * gaussianDecay α' s (z - y) := fun z => by
    have hgz := (gaussianDecay_pos (α := α') hs (z - y)).le
    have hP' : |P s z y| ≤ max (CA α') 0 * gaussianDecay α' s (z - y) :=
      (hNA α' hα' hα'Λ s hs z y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hgz)
    obtain ⟨-, lam, -, hlam, hdet, -⟩ := exists_inverse_eigenframe hsymm hA
    have hdet0 : 0 ≤ A.det := by
      have := one_le_det_of_frame hlam hdet
      linarith
    have hbar : |homogenizedHeatKernel A s (z - y)| ≤ CP * gaussianDecay α' s (z - y) := by
      rw [abs_of_nonneg (homogenizedHeatKernel_nonneg hdet0 hs _)]
      exact hPbar s hs (z - y)
    calc |D z| ≤ |homogenizedHeatKernel A s (z - y)| + |P s z y| := abs_sub _ _
      _ ≤ CP * gaussianDecay α' s (z - y) + max (CA α') 0 * gaussianDecay α' s (z - y) :=
          add_le_add hbar hP'
      _ = (CP + max (CA α') 0) * gaussianDecay α' s (z - y) := by ring
  rw [(greenInitialValueApprox_sub_green_eq_integral hd hsymm hA hP hs hst x y).2, hzero,
    ← integral_const_mul]
  have h := norm_integral_le_of_norm_le (hR.const_mul (CP + max (CA α') 0))
    (f := fun z => D z * (P (t - s) x z - m)) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hDb z) (abs_nonneg _))
  rwa [Real.norm_eq_abs] at h

end Green

/-! ## The triangle inequality between the means on two balls -/

/-- **Two means on nested sets**: for `s₁ ⊆ s₂` with `0 < |s₁|`, `|s₂| < ∞` and `f` integrable on
`s₂`, `∫_{s₂} |f - (f)_{s₁}| ≤ (1 + |s₂|/|s₁|) ∫_{s₂} |f - (f)_{s₂}|`. -/
theorem setIntegral_abs_sub_setAverage_le {s₁ s₂ : Set (Vec d)} (h12 : s₁ ⊆ s₂)
    (h1 : volume s₁ ≠ 0) (h2 : volume s₂ ≠ ⊤) {f : Vec d → ℝ}
    (hf : IntegrableOn f s₂) :
    ∫ x in s₂, |f x - ⨍ z in s₁, f z| ≤
      (1 + volume.real s₂ / volume.real s₁) * ∫ x in s₂, |f x - ⨍ z in s₂, f z| := by
  set m₁ := ⨍ z in s₁, f z with hm₁
  set m₂ := ⨍ z in s₂, f z with hm₂
  have h1' : volume s₁ ≠ ⊤ := ne_top_of_le_ne_top h2 (measure_mono h12)
  have hV₁ : 0 < volume.real s₁ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos h1 h1'
  have hf1 : IntegrableOn f s₁ := hf.mono_set h12
  have hI2 : IntegrableOn (fun x => |f x - m₂|) s₂ :=
    (hf.sub (integrableOn_const h2)).abs
  have hI1 : IntegrableOn (fun x => |f x - m₂|) s₁ := hI2.mono_set h12
  -- `m₁ - m₂` is the mean of `f - m₂` on `s₁`
  have hdiff : m₁ - m₂ = (volume.real s₁)⁻¹ * ∫ x in s₁, (f x - m₂) := by
    rw [integral_sub hf1 (integrableOn_const h1'), setIntegral_const, smul_eq_mul, hm₁,
      setAverage_eq, smul_eq_mul]
    field_simp
  have hkey : |m₁ - m₂| ≤ (volume.real s₁)⁻¹ * ∫ x in s₂, |f x - m₂| := by
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hV₁)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hV₁).le
    calc |∫ x in s₁, (f x - m₂)| ≤ ∫ x in s₁, |f x - m₂| := abs_integral_le_integral_abs
      _ ≤ ∫ x in s₂, |f x - m₂| :=
          setIntegral_mono_set hI2 (Eventually.of_forall fun x => abs_nonneg _)
            (Eventually.of_forall h12)
  calc ∫ x in s₂, |f x - m₁|
      ≤ ∫ x in s₂, (|f x - m₂| + |m₁ - m₂|) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
          (hI2.add (integrableOn_const h2)) (Eventually.of_forall fun x => ?_)
        calc |f x - m₁| = |(f x - m₂) - (m₁ - m₂)| := by ring_nf
          _ ≤ |f x - m₂| + |m₁ - m₂| := abs_sub _ _
    _ = (∫ x in s₂, |f x - m₂|) + volume.real s₂ * |m₁ - m₂| := by
        rw [integral_add hI2 (integrableOn_const h2), setIntegral_const, smul_eq_mul]
    _ ≤ (∫ x in s₂, |f x - m₂|) +
          volume.real s₂ * ((volume.real s₁)⁻¹ * ∫ x in s₂, |f x - m₂|) := by
        gcongr
    _ = (1 + volume.real s₂ / volume.real s₁) * ∫ x in s₂, |f x - m₂| := by
        ring

/-- **The triangle inequality of the proof of Lemma 8.22** (AKM 20771-20777, first inequality):
for `ρ > 0`, `r ≥ 1` and `f` integrable on `B_{rρ}(y)`,
`⨍_{B_{rρ}(y)} |f - (f)_{B_ρ(y)}| ≤ 2 r^d ⨍_{B_{rρ}(y)} |f - (f)_{B_{rρ}(y)}|`. -/
theorem setAverage_abs_sub_setAverage_ball_le (y : Vec d) {ρ r : ℝ} (hρ : 0 < ρ) (hr : 1 ≤ r)
    {f : Vec d → ℝ} (hf : IntegrableOn f (ball y (r * ρ))) :
    ⨍ x in ball y (r * ρ), |f x - ⨍ z in ball y ρ, f z| ≤
      2 * r ^ d * ⨍ x in ball y (r * ρ), |f x - ⨍ z in ball y (r * ρ), f z| := by
  set m₁ := ⨍ z in ball y ρ, f z with hm₁
  set m₂ := ⨍ z in ball y (r * ρ), f z with hm₂
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have hrρ : 0 < r * ρ := mul_pos hr0 hρ
  have hsub : ball y ρ ⊆ ball y (r * ρ) := fun z hz => by
    simp only [ball, mem_ofPred_eq] at hz ⊢
    nlinarith
  have hratio : volume.real (ball y (r * ρ)) / volume.real (ball y ρ) = r ^ d := by
    have hu := volume_real_ball_pos (0 : Vec d) one_pos
    rw [measureReal_def, measureReal_def, volume_ball_eq_ofReal_pow_mul y hrρ,
      volume_ball_eq_ofReal_pow_mul y hρ, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), mul_pow]
    rw [measureReal_def] at hu
    field_simp
  have h := setIntegral_abs_sub_setAverage_le hsub (volume_ball_pos y hρ).ne'
    (volume_ball_lt_top y (r * ρ)).ne hf
  rw [hratio] at h
  have hV : 0 < volume.real (ball y (r * ρ)) := volume_real_ball_pos y hrρ
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hJ : 0 ≤ ∫ x in ball y (r * ρ), |f x - m₂| :=
    setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun x => abs_nonneg _)
  have hrd : 1 ≤ r ^ d := one_le_pow₀ hr
  calc (volume.real (ball y (r * ρ)))⁻¹ * ∫ x in ball y (r * ρ), |f x - m₁|
      ≤ (volume.real (ball y (r * ρ)))⁻¹ *
          ((1 + r ^ d) * ∫ x in ball y (r * ρ), |f x - m₂|) :=
        mul_le_mul_of_nonneg_left h (inv_pos.mpr hV).le
    _ ≤ (volume.real (ball y (r * ρ)))⁻¹ *
          ((2 * r ^ d) * ∫ x in ball y (r * ρ), |f x - m₂|) := by
        gcongr
        linarith
    _ = 2 * r ^ d * ((volume.real (ball y (r * ρ)))⁻¹ *
          ∫ x in ball y (r * ρ), |f x - m₂|) := by ring

end QSH
