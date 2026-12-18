import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep2Event
import QuantitativeStochasticHomogenization.Ch04.Sec01.MinimalScaleInclusions
import QuantitativeStochasticHomogenization.Ch04.Sec01.MinimalScaleMaximizers
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417Slope
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma416
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma416Steps
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimatesLiouville
import QuantitativeStochasticHomogenization.Ch04.Sec03.AEOsBoundSum
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevLinearEstimates

/-!
# Lemma 4.21 by the printed route: Step 2, the bound (4.94) in `O_s`

Armstrong–Kuusi–Mourrat, Section 4.4, proof of Lemma 4.21, Step 2 (pp. 158-159).

* `estimate_4_94`: (4.94) under `Fluc(s, α)`, in the form `I[w_j - v_j]^{1/2} ≤ Z + tail` with
  `Z ≤ O_s(C S^{1-α})` (Lemmas 4.16 and 4.17) and the Gaussian tail of (4.97);
  `localizationObjective_le_sq_of_sqrt_le` gives the squared and `lintegral` forms used in Step 3.
* `IsJ1Maximizer.exists_slope_le`: on the event where (3.101)-(3.103) and Proposition 4.3 hold
  at `Φ_{0,S}`, the gradient of the maximizer `v(·, Φ_{0,S}, 0, q)` is a corrected field
  `Σ ξ_i (e_i + ∇φ_{e_i})` with `|ξ| ≤ (√2 |q| + 1)(2Λ)^{1/2}` (by (4.27) and (4.25)); this is the
  part of (4.87) concerning `v_j`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The slope of the maximizer `v(·, Φ_{0,S}, 0, q)`** ((4.27) and (4.25), used for (4.87)):
on the event where Proposition 4.3 holds at `Φ_{0,S}` with error `ε ≤ 1/(4Λ)` and (3.101)-(3.103)
hold at `Φ_{0,S}` with error `ε' ≤ 1/4`, `∇v = Σ ξ_i (e_i + ∇φ_{e_i})` a.e. with
`|ξ| ≤ (√2 |q| + 1)(2Λ)^{1/2}`. -/
theorem IsJ1Maximizer.exists_slope_le {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {H : HomogenizationData P} {a : CoefficientField d Λ} {S : ℝ} (hS0 : 0 < S)
    (hS : J1Structure H a) (hΨ : J1Mask H a (heatKernel 0 S))
    (hA : HomogenizedMatrixBounds H.homogenized Λ) (hΛ : 1 ≤ Λ) {ε ε' : ℝ}
    (hε : ε ≤ 1 / (4 * Λ))
    (hJ : ∀ p q : Vec d, |J1Heat a 0 S p q - homogenizedJ1 H.homogenized p q| ≤
      ε * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2))
    (hε' : ε' ≤ 1 / 4) (hG : GaussianAverageBounds a H.homogenized (correctedField H a) 0 S ε')
    {q : Vec d} {v : HarmonicA1 a} (hv : IsJ1Maximizer a (heatKernel 0 S) 0 q v) :
    ∃ ξ : Vec d, v.grad =ᵐ[volume] correctedField H a ξ ∧
      euclideanNorm ξ ≤ (Real.sqrt 2 * euclideanNorm q + 1) * Real.sqrt (2 * Λ) := by
  have hcorr : GradientsOfA1AreCorrected H a := by
    refine ⟨fun w => ?_, fun ξ => ?_⟩
    · obtain ⟨c, hc⟩ := hS.liouville w
      exact ⟨c, hc.mono fun x hx => by rw [hx, correctedAffineGrad_eq_correctedField]⟩
    · obtain ⟨w, hw⟩ := hS.exists_affine ξ
      exact ⟨w, ae_of_all _ fun x => by rw [hw, correctedAffineGrad_eq_correctedField]⟩
  obtain ⟨hi, -, hup⟩ := hv.norm_bounds_heatKernel hS hΨ hA hΛ hε hJ
  set k : ℝ := Real.sqrt 2 * euclideanNorm q + 1 with hk
  have hk1 : 1 ≤ k := by
    have := mul_nonneg (Real.sqrt_nonneg 2) (euclideanNorm_nonneg q); linarith
  have hk0 : 0 < k := by linarith
  set t : ℝ := k⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hk0
  set w : HarmonicA1 a := v.smul t with hw
  have hwg : ∀ x, w.grad x = t • v.grad x := fun x => rfl
  have hsq : (fun x => heatKernel 0 S x * euclideanNorm (w.grad x) ^ 2) =
      fun x => t ^ 2 * (heatKernel 0 S x * euclideanNorm (v.grad x) ^ 2) := funext fun x => by
    rw [hwg, euclideanNorm_smul, mul_pow, sq_abs]; ring
  have hmem : w.grad ∈ gradA1Ball a 0 S := by
    refine ⟨⟨w, rfl⟩, ?_, ?_⟩
    · rw [hsq]; exact hi.const_mul _
    · rw [hsq, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht0.le]
      calc t * Real.sqrt (∫ y, heatKernel 0 S y * euclideanNorm (v.grad y) ^ 2)
          ≤ t * (Real.sqrt 2 * euclideanNorm q) := mul_le_mul_of_nonneg_left hup ht0.le
        _ ≤ t * k := mul_le_mul_of_nonneg_left (by rw [hk]; linarith) ht0.le
        _ = 1 := inv_mul_cancel₀ hk0.ne'
  obtain ⟨ξw, hξw, hgw⟩ := (gradA1Ball_inclusions H a hcorr hA hΛ hS0 hε' hG).2 _ hmem
  refine ⟨k • ξw, ?_, ?_⟩
  · filter_upwards [hgw] with x hx
    rw [correctedField_smul_l417, ← hx, hwg, smul_smul, ht, mul_inv_cancel₀ hk0.ne', one_smul]
  · rw [euclideanNorm_smul, abs_of_pos hk0]
    exact mul_le_mul_of_nonneg_left hξw hk0.le

private theorem euclideanSq_nonneg_os (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem euclideanSq_sub_le_os (a b : Vec d) :
    euclideanSq (a - b) ≤ 2 * euclideanSq a + 2 * euclideanSq b := by
  simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i + b i)]

private theorem continuous_euclideanSq_os : Continuous (euclideanSq : Vec d → ℝ) := by
  unfold euclideanSq dot
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)

/-- `Φ|f - g|²` is integrable if `Φ|f|²` and `Φ|g|²` are. -/
private theorem integrable_heatKernel_mul_euclideanSq_sub_os {z : Vec d} {r : ℝ}
    {f g : Vec d → Vec d} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume)
    (hf2 : Integrable fun x => heatKernel z r x * euclideanSq (f x))
    (hg2 : Integrable fun x => heatKernel z r x * euclideanSq (g x)) :
    Integrable fun x => heatKernel z r x * euclideanSq (f x - g x) := by
  refine ((hf2.const_mul 2).add (hg2.const_mul 2)).mono'
    ((heatKernel_aestronglyMeasurable z r).mul
      (continuous_euclideanSq_os.comp_aestronglyMeasurable (hf.sub hg)))
    (ae_of_all _ fun x => ?_)
  have h0 := heatKernel_nonneg z r x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (euclideanSq_nonneg_os _))]
  have := euclideanSq_sub_le_os (f x) (g x)
  simp only [Pi.add_apply]
  nlinarith

/-- A vector field in `L²(B_R)` for every `R` is almost everywhere strongly measurable. -/
private theorem aestronglyMeasurable_of_memLp_ball_os {f : Vec d → Vec d}
    (hloc : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R))) :
    AEStronglyMeasurable f volume := by
  have hU : (Set.univ : Set (Vec d)) = ⋃ n : ℕ, ball (0 : Vec d) ((n : ℝ) + 1) := by
    refine (Set.eq_univ_of_forall fun y => ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm y)
    exact Set.mem_iUnion.mpr ⟨n, show euclideanNorm (y - 0) < (n : ℝ) + 1 by
      rw [sub_zero]; linarith⟩
  rw [← Measure.restrict_univ (μ := volume), hU, aestronglyMeasurable_iUnion_iff]
  exact fun n => (hloc _ (by positivity)).aestronglyMeasurable

private theorem euclideanNorm_unitVector_os (j : Fin d) :
    euclideanNorm (unitVector j : Vec d) = 1 := by
  have : euclideanSq (unitVector j : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  unfold euclideanNorm
  rw [this, Real.sqrt_one]

/-- **Step 2 of Lemma 4.21, (4.94)**, for `α < d/s` (Proposition 4.11 extension). -/
theorem estimate_4_94_ext (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF) {σ θ : ℝ} (hσ : 0 < σ)
    (hσ2 : 2 * σ ^ 2 ≤ 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
      ∀ S T : ℝ, 1 ≤ σ * S → S ≤ T → ∀ (j : Fin d) (v : (a : CoefficientField d Λ) → HarmonicA1 a),
      (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel 0 S) 0
        ((2 * Λ)⁻¹ • H.homogenized.mulVec (unitVector j)) (v a)) →
      ∃ Z : CoefficientField d Λ → ℝ, AEOsBound P Z s (C * S ^ (1 - α)) ∧
        ∀ᵐ a ∂P, ∀ ε ε' C₃ : ℝ, ε ≤ 1 / (4 * Λ) →
          (∀ p q : Vec d, |J1Heat a 0 S p q - homogenizedJ1 H.homogenized p q| ≤
            ε * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)) →
          ε' ≤ 1 / 4 → GaussianAverageBounds a H.homogenized (correctedField H a) 0 S ε' →
          (∀ ρ : ℝ, S ≤ ρ → ∀ i : Fin d,
            IntegrableOn (fun x => euclideanSq ((H.corrector (unitVector i)).grad a x))
              (ball 0 ρ) ∧
            ⨍ x in ball 0 ρ, euclideanSq ((H.corrector (unitVector i)).grad a x) ≤ C₃ ^ 2) →
          ∀ c : ℝ, (⨍ x in ball 0 (S / θ), heatSmooth ((σ * S) ^ 2)
              (fun x => ((v a).smul (2 * Λ)).potential x - dot (unitVector j) x + c) x = 0) →
          ∀ (C₀ : ℝ) (w : LocalHarmonic a 0 T), IsCoordinateMinimizer S σ θ C₀ j w →
          4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) ≤ C₀ →
          Real.sqrt (localizationObjective 0 T S σ θ
              (fun x => w.potential x - (((v a).smul (2 * Λ)).potential x + c))) ≤
            Z a + C * S * (4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) + 1) *
              Real.exp (-(T / S) ^ 2 / C) := by
  obtain ⟨C16, hC16, h416⟩ := lemma_4_16_ext hd hΛ hs0 hs2 hα0 hαs hCF
  obtain ⟨C17, hC17, h417⟩ := lemma_4_17_ext hd hΛ hs0 hs2 hα0 hαs hCF
  obtain ⟨C₁, hC₁, hev⟩ := sqrt_objective_le_on_event (d := d) hσ hσ2 hθ
  have hΛ0 : 0 < Λ := lt_trans one_pos hΛ
  set K : ℝ := 2 * (2 : ℝ) ^ s⁻¹ * C₁ * (2 * Λ * C17 + C16 * σ ^ (-α)) with hK
  have hK0 : 0 < K := by positivity
  set C : ℝ := max C₁ K with hC
  have hC₁C : C₁ ≤ C := le_max_left _ _
  have hKC : K ≤ C := le_max_right _ _
  refine ⟨C, lt_of_lt_of_le hC₁ hC₁C, ?_⟩
  intro P hP H J hJv hFl S T hσS hST j v hv
  have : IsProbabilityMeasure P := hP.1
  have hσ1 : σ ≤ 1 := by nlinarith
  have hS1 : 1 ≤ S := by nlinarith
  have hS0 : 0 < S := by linarith
  have hA := H.homogenizedMatrixBounds hΛ0.le
  set κ : ℝ := (2 * Λ)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  set q' : Vec d := κ • H.homogenized.mulVec (unitVector j) with hq'
  have hq'2 : euclideanNorm q' ≤ 1 / 2 := by
    rw [hq', euclideanNorm_smul, abs_of_pos hκ0]
    have h := euclideanNorm_mulVec_le_mul_of_bounds hΛ0.le H.symmetric hA (unitVector j)
    rw [euclideanNorm_unitVector_os, mul_one] at h
    calc κ * euclideanNorm (H.homogenized.mulVec (unitVector j)) ≤ κ * Λ :=
          mul_le_mul_of_nonneg_left h hκ0.le
      _ = 1 / 2 := by rw [hκ]; field_simp
  have hq'1 : euclideanNorm q' < 1 := by linarith
  have h0n : euclideanNorm (0 : Vec d) < 1 := by
    simp [euclideanNorm, euclideanSq, dot]
  have h17 := h417 P hP H J hJv hFl 0 S hS1 0 q' h0n hq'1 v hv
  have hσR : σ * S ≤ S / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 two_pos)]
    have h2 : σ * Real.sqrt 2 ≤ 1 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      nlinarith [Real.sqrt_nonneg 2, mul_self_nonneg (σ * Real.sqrt 2 - 1)]
    nlinarith
  have h16 := h416 P hP H J hJv hFl (unitVector j) (euclideanNorm_unitVector_os j).le 0 S
    (σ * S) hσS hσR
  set X₁ : CoefficientField d Λ → ℝ := fun a => Real.sqrt (∫ y, heatKernel 0 S y *
    euclideanNorm ((v a).grad y - (homogenizedSlope H.homogenized 0 q' +
      (H.corrector (homogenizedSlope H.homogenized 0 q')).grad a y)) ^ 2) with hX₁
  set X₂ : CoefficientField d Λ → ℝ := fun a => Real.sqrt (∫ y,
    heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y *
      euclideanNorm (∫ z, heatKernel y (σ * S) z • (H.corrector (unitVector j)).grad a z) ^ 2)
    with hX₂
  refine ⟨fun a => C₁ * S * (2 * Λ * X₁ a + X₂ a), ?_, ?_⟩
  · -- `Z ≤ O_s(C S^{1-α})`
    have hsum := (h17.const_mul (show 0 < C₁ * S * (2 * Λ) by positivity)).add_le_sum
      (h16.const_mul (show 0 < C₁ * S by positivity))
    have hfun : (fun a => C₁ * S * (2 * Λ) * X₁ a + C₁ * S * X₂ a) =
        fun a => C₁ * S * (2 * Λ * X₁ a + X₂ a) := funext fun a => by ring
    rw [hfun] at hsum
    refine hsum.mono_scale ?_
    have hSS : S * S ^ (-α) = S ^ (1 - α) := by
      rw [sub_eq_add_neg, Real.rpow_add hS0, Real.rpow_one]
    have hσS' : (σ * S) ^ (-α) = σ ^ (-α) * S ^ (-α) := Real.mul_rpow hσ.le hS0.le
    calc 2 * (2 : ℝ) ^ s⁻¹ * (C₁ * S * (2 * Λ) * (C17 * S ^ (-α)) +
          C₁ * S * (C16 * (σ * S) ^ (-α)))
        = K * (S * S ^ (-α)) := by rw [hσS', hK]; ring
      _ = K * S ^ (1 - α) := by rw [hSS]
      _ ≤ C * S ^ (1 - α) := mul_le_mul_of_nonneg_right hKC (by positivity)
  · -- the bound on the event
    filter_upwards [hv, ae_j1Structure hd hΛ hP H, ae_j1Mask_heatKernel hd hΛ hP H,
      ae_corrector_ae_eq_correctedField_l417 hd hΛ hP H H (κ • unitVector j),
      ae_corrector_ae_eq_correctedField_l417 hd hΛ hP H H (unitVector j)]
      with a hva hSa hMa hκa hea
    intro ε ε' C₃ hε hJ hε' hG h386 c hnorm C₀ w hw hC₀
    have hMS := hMa 0 S hS0
    obtain ⟨ξ, hξ, hξle⟩ := hva.exists_slope_le hS0 hSa hMS hA hΛ.le hε hJ hε' hG
    have hi := (hva.norm_bounds_heatKernel hSa hMS hA hΛ.le hε hJ).1
    set u : HarmonicA1 a := (v a).smul (2 * Λ) with hu
    have hug : ∀ x, u.grad x = (2 * Λ) • (v a).grad x := fun x => rfl
    have hucf : u.grad =ᵐ[volume] correctedField H a ((2 * Λ) • ξ) := by
      filter_upwards [hξ] with x hx
      rw [hug, hx, correctedField_smul_l417]
    have hM : euclideanNorm ((2 * Λ) • ξ) ≤ 4 * Λ * Real.sqrt (2 * Λ) := by
      rw [euclideanNorm_smul, abs_of_pos (by positivity)]
      have hs2' : Real.sqrt 2 * euclideanNorm q' ≤ 1 := by
        have h2 : Real.sqrt 2 ≤ 2 := by
          rw [show (2 : ℝ) = Real.sqrt 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by norm_num)
        nlinarith [euclideanNorm_nonneg q', Real.sqrt_nonneg 2]
      calc 2 * Λ * euclideanNorm ξ
          ≤ 2 * Λ * ((Real.sqrt 2 * euclideanNorm q' + 1) * Real.sqrt (2 * Λ)) :=
            mul_le_mul_of_nonneg_left hξle (by positivity)
        _ ≤ 2 * Λ * (2 * Real.sqrt (2 * Λ)) := by
            gcongr
            linarith
        _ = 4 * Λ * Real.sqrt (2 * Λ) := by ring
    -- measurability and Gaussian energies
    have hvm : AEStronglyMeasurable (v a).grad volume :=
      aestronglyMeasurable_of_memLp_ball_os fun R hR => by
        have := ((v a).memLp_sub_dot 0 hR).2
        simpa only [sub_zero] using this
    have hφm : AEStronglyMeasurable ((H.corrector (unitVector j)).grad a) volume :=
      ((H.corrector (unitVector j)).measurable_grad.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hcm : AEStronglyMeasurable (correctorColumn H a j) volume :=
      (aestronglyMeasurable_const.add hφm).congr (ae_of_all _ fun x => rfl)
    have hum : AEStronglyMeasurable u.grad volume :=
      (hvm.const_smul (2 * Λ)).congr (ae_of_all _ fun x => (hug x).symm)
    have hu2 : Integrable fun x => heatKernel 0 S x * euclideanSq (u.grad x) :=
      (hi.const_mul ((2 * Λ) ^ 2)).congr (ae_of_all _ fun x => by
        show (2 * Λ) ^ 2 * (heatKernel 0 S x * euclideanNorm ((v a).grad x) ^ 2) =
          heatKernel 0 S x * euclideanSq (u.grad x)
        rw [hug, euclideanSq_smul, ← BaseExponent.euclideanNorm_sq]; ring)
    have hX1i : Integrable fun x => heatKernel 0 S x *
        euclideanSq (u.grad x - (unitVector j + (H.corrector (unitVector j)).grad a x)) :=
      integrable_heatKernel_mul_euclideanSq_sub_os hum hcm hu2 (hMS.energy j)
    have hφρ : ∀ ρ : ℝ, 0 < ρ → Integrable fun z => heatKernel 0 ρ z *
        euclideanSq ((H.corrector (unitVector j)).grad a z) := by
      intro ρ hρ
      have hM := hMa 0 ρ hρ
      have he1 : Integrable fun z => heatKernel 0 ρ z * euclideanSq (unitVector j : Vec d) :=
        hM.integrable.mul_const _
      refine (integrable_heatKernel_mul_euclideanSq_sub_os hcm aestronglyMeasurable_const
        (hM.energy j) he1).congr (ae_of_all _ fun z => ?_)
      simp only [correctorColumn, add_sub_cancel_left]
    have hTpos : 0 < Real.sqrt (S ^ 2 - (σ * S) ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith)
    have hX2i : Integrable fun y => heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y *
        euclideanSq (∫ x, heatKernel y (σ * S) x • (H.corrector (unitVector j)).grad a x) := by
      have := integrable_heatKernel_mul_euclideanSq_smoothed (x := 0) hφm hφρ
        (show 0 < σ * S by positivity) hTpos 0
      simpa only [sub_zero] using this
    have hmain := hev H a hΛ.le S T hS0 hST C₃ (4 * Λ * Real.sqrt (2 * Λ)) (by positivity)
      h386 u ((2 * Λ) • ξ) hucf hM j c hnorm C₀ w hw hC₀ hX1i hX2i
    -- the quantities of Lemmas 4.16 and 4.17
    have hdet : IsUnit H.homogenized.det :=
      BaseExponent.isUnit_det_of_coercive fun ξ => (hA ξ).1
    have hslope : homogenizedSlope H.homogenized 0 q' = κ • unitVector j := by
      unfold homogenizedSlope
      rw [sub_zero, hq', Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have e1 : (∫ x, heatKernel 0 S x *
        euclideanSq (u.grad x - (unitVector j + (H.corrector (unitVector j)).grad a x))) =
        (2 * Λ) ^ 2 * ∫ y, heatKernel 0 S y *
          euclideanNorm ((v a).grad y - (homogenizedSlope H.homogenized 0 q' +
            (H.corrector (homogenizedSlope H.homogenized 0 q')).grad a y)) ^ 2 := by
      rw [hslope, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hκa, hea] with y hy1 hy2
      have hy1' : κ • unitVector j + (H.corrector (κ • unitVector j)).grad a y =
          κ • correctedField H a (unitVector j) y := by
        rw [← correctedField_smul_l417]; exact hy1
      have hy2' : unitVector j + (H.corrector (unitVector j)).grad a y =
          correctedField H a (unitVector j) y := hy2
      rw [hy1', hy2', hug, BaseExponent.euclideanNorm_sq]
      have hfac : (2 * Λ) • (v a).grad y - correctedField H a (unitVector j) y =
          (2 * Λ) • ((v a).grad y - κ • correctedField H a (unitVector j) y) := by
        rw [smul_sub, smul_smul, hκ, mul_inv_cancel₀ (by positivity), one_smul]
      rw [hfac, euclideanSq_smul]
      ring
    have e2 : (∫ y, heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y *
        euclideanSq (∫ x, heatKernel y (σ * S) x • (H.corrector (unitVector j)).grad a x)) =
        ∫ y, heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y *
          euclideanNorm (∫ z, heatKernel y (σ * S) z • (H.corrector (unitVector j)).grad a z) ^ 2 :=
      by simp only [BaseExponent.euclideanNorm_sq]
    rw [e1, e2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at hmain
    change _ ≤ C₁ * S * (2 * Λ * X₁ a + X₂ a +
      (4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) + 1) *
        Real.exp (-(T / S) ^ 2 / C₁)) at hmain
    set R : ℝ := 4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) + 1 with hR
    have hR0 : 0 ≤ R := by positivity
    have he : Real.exp (-(T / S) ^ 2 / C₁) ≤ Real.exp (-(T / S) ^ 2 / C) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hC₁ hC₁C
    calc _ ≤ C₁ * S * (2 * Λ * X₁ a + X₂ a + R * Real.exp (-(T / S) ^ 2 / C₁)) := hmain
      _ = C₁ * S * (2 * Λ * X₁ a + X₂ a) + C₁ * S * R * Real.exp (-(T / S) ^ 2 / C₁) := by
          ring
      _ ≤ C₁ * S * (2 * Λ * X₁ a + X₂ a) + C * S * R * Real.exp (-(T / S) ^ 2 / C) := by
          gcongr

/-- **(4.94) of Step 2 of the proof of Lemma 4.21** (pp. 158-159), under `Fluc(s, α)`. Let
`v'(a)` be the maximizer `v(·, Φ_{0,S}, 0, (2Λ)⁻¹ ā e_j)` (Lemma 4.17 needs `|q| < 1`, so the book's
`v_j = v(·, Φ_{0,S}, 0, ā e_j)` is `2Λ v'`, up to an additive constant), and let
`Z = C S (2Λ X₁^{1/2} + X₂^{1/2})` with `X₁` and `X₂` the quantities of Lemmas 4.17 and 4.16 (at
`r = S`, and at `r = σS`, `R = S`). Then `Z ≤ O_s(C S^{1-α})`, and almost surely, on the event
where Proposition 4.3 and (3.101)-(3.103) hold at `Φ_{0,S}` and (3.86) holds on the balls `B_ρ`,
`ρ ≥ S`, for the normalization constant `c` of (4.96) and every coordinate minimizer `w_j` of the
class `K` (constant `C₀ ≥ 4Λ(2Λ)^{1/2}(2d(1 + C₃²))^{1/2}`, (4.87)):
`I[w_j - (v_j + c)]^{1/2} ≤ Z + C S (4Λ(2Λ)^{1/2}(2d(1 + C₃²))^{1/2} + 1) exp(-(T/S)²/C)`.
The last term is the tail of (4.97); with `T/S = r^ε` it is `≤ C S^{-100d}` as printed. -/
theorem estimate_4_94 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) {σ θ : ℝ} (hσ : 0 < σ)
    (hσ2 : 2 * σ ^ 2 ≤ 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (H : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
      ∀ S T : ℝ, 1 ≤ σ * S → S ≤ T → ∀ (j : Fin d) (v : (a : CoefficientField d Λ) → HarmonicA1 a),
      (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel 0 S) 0
        ((2 * Λ)⁻¹ • H.homogenized.mulVec (unitVector j)) (v a)) →
      ∃ Z : CoefficientField d Λ → ℝ, AEOsBound P Z s (C * S ^ (1 - α)) ∧
        ∀ᵐ a ∂P, ∀ ε ε' C₃ : ℝ, ε ≤ 1 / (4 * Λ) →
          (∀ p q : Vec d, |J1Heat a 0 S p q - homogenizedJ1 H.homogenized p q| ≤
            ε * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)) →
          ε' ≤ 1 / 4 → GaussianAverageBounds a H.homogenized (correctedField H a) 0 S ε' →
          (∀ ρ : ℝ, S ≤ ρ → ∀ i : Fin d,
            IntegrableOn (fun x => euclideanSq ((H.corrector (unitVector i)).grad a x))
              (ball 0 ρ) ∧
            ⨍ x in ball 0 ρ, euclideanSq ((H.corrector (unitVector i)).grad a x) ≤ C₃ ^ 2) →
          ∀ c : ℝ, (⨍ x in ball 0 (S / θ), heatSmooth ((σ * S) ^ 2)
              (fun x => ((v a).smul (2 * Λ)).potential x - dot (unitVector j) x + c) x = 0) →
          ∀ (C₀ : ℝ) (w : LocalHarmonic a 0 T), IsCoordinateMinimizer S σ θ C₀ j w →
          4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) ≤ C₀ →
          Real.sqrt (localizationObjective 0 T S σ θ
              (fun x => w.potential x - (((v a).smul (2 * Λ)).potential x + c))) ≤
            Z a + C * S * (4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) + 1) *
              Real.exp (-(T / S) ^ 2 / C) :=
  estimate_4_94_ext hd hΛ hs0 hs2 hα0 (lt_div_of_le_half_l411 (by omega) hs0 hs2 hα) hCF hσ hσ2 hθ

/-- **(4.94) in the squared and the `lintegral` forms** (the forms taken by Step 3): if
`I[F]^{1/2} ≤ B` for `F` integrable on `B_T`, then `I[F] ≤ B²` and
`|B_{S/θ}|⁻¹ ∫⁻_{B_{S/θ}} ofReal((Φ_{σS} ∗ (1_{B_T} F))²) ≤ ofReal(B²)`. -/
theorem localizationObjective_le_sq_of_sqrt_le {T S σ θ B : ℝ} (hS : 0 < S) (hθ : 0 < θ)
    {F : Vec d → ℝ} (hF : IntegrableOn F (ball 0 T))
    (h : Real.sqrt (localizationObjective 0 T S σ θ F) ≤ B) :
    localizationObjective 0 T S σ θ F ≤ B ^ 2 ∧
      (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
        ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) ((ball 0 T).indicator F) y ^ 2) ≤
        ENNReal.ofReal (B ^ 2) := by
  have hI0 : 0 ≤ localizationObjective 0 T S σ θ F := by
    unfold localizationObjective
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)
  have hsq : localizationObjective 0 T S σ θ F ≤ B ^ 2 := by
    rw [← Real.sq_sqrt hI0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  refine ⟨hsq, ?_⟩
  rw [← ofReal_localizationObjective_eq hS hθ hF]
  exact ENNReal.ofReal_le_ofReal hsq

end QSH
