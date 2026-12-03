import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletPhysicalScale
import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletExistence
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearizedWeakData
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorDirichletComparison
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317OscillationGradient

/-!
# Quantitative comparison with a first-order corrector

The physical affine Dirichlet estimate and corrector oscillation estimate imply
an algebraic rate for their gradient difference on the half ball.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Extract the real root-mean-square bound from the physical four-term estimate. -/
theorem affine_dirichlet_scalar_rms_rate {r C a : ℝ} (hr : 1 ≤ r)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (u : Vec d → ℝ) (e : Vec d)
    (_hint : Integrable (fun x => (u x - dot e x) ^ 2) (volume.restrict (ball 0 r)))
    (B D E : ℝ≥0∞)
    (h : ENNReal.ofReal (scalarRms volume (ball 0 r) (fun x => u x - dot e x)) ^ 2 +
      B + D + E ≤ ENNReal.ofReal ((2 * r) ^ 2) *
        ENNReal.ofReal (C * (2 * r) ^ (-a))) :
    scalarRms volume (ball 0 r) (fun x => u x - dot e x) ≤
      2 * r * Real.sqrt C * r ^ (-a / 2) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hpow : (2 * r) ^ (-a) ≤ r ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
  have hscalar : ENNReal.ofReal (scalarRms volume (ball 0 r) (fun x => u x - dot e x)) ^ 2 ≤
      ENNReal.ofReal ((2 * r) ^ 2 * (C * r ^ (-a))) := by
    calc
      _ ≤ _ + B + D + E := (le_self_add.trans le_self_add).trans le_self_add
      _ ≤ ENNReal.ofReal ((2 * r) ^ 2) * ENNReal.ofReal (C * (2 * r) ^ (-a)) := h
      _ ≤ ENNReal.ofReal ((2 * r) ^ 2) * ENNReal.ofReal (C * r ^ (-a)) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hC)) _
      _ = _ := by rw [ENNReal.ofReal_mul (sq_nonneg _)]
  rw [← ENNReal.ofReal_pow (scalarRms_nonneg _ _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hscalar
  have hsqrt := Real.sqrt_le_sqrt hscalar
  have hroot : Real.sqrt (r ^ (-a)) = r ^ (-a / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr0.le]
    congr 1
    ring
  rw [Real.sqrt_sq (scalarRms_nonneg _ _), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity : 0 ≤ 2 * r), Real.sqrt_mul hC, hroot] at hsqrt
  convert hsqrt using 1 <;> ring

/-- Substitute the two decay rates into a Caccioppoli comparison. -/
theorem corrector_comparison_rate {r C T a b D x y z : ℝ}
    (hr : 1 ≤ r) (hT : 0 ≤ T) (hD : 0 ≤ D)
    (hx : x ≤ 2 * r * Real.sqrt C * r ^ (-a / 2))
    (hy : y ≤ T * r ^ (1 - b))
    (hz : z ≤ (D / r) * (x + y)) :
    z ≤ D * (2 * Real.sqrt C + T) * r ^ (-min (a / 2) b) := by
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hp₁ : r ^ (-a / 2) ≤ r ^ (-min (a / 2) b) := by
    apply Real.rpow_le_rpow_of_exponent_le hr
    have := min_le_left (a / 2) b
    linarith
  have hp₂ : r ^ (-b) ≤ r ^ (-min (a / 2) b) := by
    apply Real.rpow_le_rpow_of_exponent_le hr
    have := min_le_right (a / 2) b
    linarith
  have hp : r ^ (1 - b) = r * r ^ (-b) := by
    calc
      r ^ (1 - b) = r ^ (1 + -b) := by rw [sub_eq_add_neg]
      _ = r ^ (1 : ℝ) * r ^ (-b) := Real.rpow_add hr0 _ _
      _ = _ := by rw [Real.rpow_one]
  have hb : x + y ≤ r * (2 * Real.sqrt C + T) * r ^ (-min (a / 2) b) := by
    calc
      _ ≤ 2 * r * Real.sqrt C * r ^ (-a / 2) + T * r ^ (1 - b) := add_le_add hx hy
      _ = r * (2 * Real.sqrt C * r ^ (-a / 2) + T * r ^ (-b)) := by rw [hp]; ring
      _ ≤ r * (2 * Real.sqrt C * r ^ (-min (a / 2) b) +
          T * r ^ (-min (a / 2) b)) := by
            gcongr
      _ = _ := by ring
  calc
    z ≤ (D / r) * (x + y) := hz
    _ ≤ (D / r) * (r * (2 * Real.sqrt C + T) * r ^ (-min (a / 2) b)) :=
      mul_le_mul_of_nonneg_left hb (div_nonneg hD hr0.le)
    _ = _ := by field_simp

/-- An affine zero-boundary residual gives the local Sobolev properties of the solution. -/
theorem affine_dirichlet_memLp_gradient {r : ℝ} (hr : 0 < r) (e : Vec d)
    (u : Vec d → ℝ) (g : Vec d → Vec d)
    (h : H01 (ball 0 r) (fun x => u x - dot e x) (fun x => g x - e)) :
    MemLp u 2 (volume.restrict (ball 0 r)) ∧
      MemLp g 2 (volume.restrict (ball 0 r)) ∧ HasWeakGradient (ball 0 r) u g := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top_of_pos 0 hr)
  have hu := h.1.add (memLp_dot_ball e r)
  have hg := h.2.1.add (memLp_const e)
  change MemLp (fun x => (u x - dot e x) + dot e x) 2 (volume.restrict (ball 0 r)) at hu
  change MemLp (fun x => (g x - e) + e) 2 (volume.restrict (ball 0 r)) at hg
  have hw := hasWeakGradient_add h.2.2.1
    (hasWeakGradient_mono (subset_univ (ball (0 : Vec d) r)) (hasWeakGradient_dot e))
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Pi.add_apply, sub_add_cancel] using hu
  · simpa only [Pi.add_apply, sub_add_cancel] using hg
  · simpa only [sub_add_cancel] using hw

/-- On one event for all unit slopes, affine Dirichlet solutions exist and satisfy
    the quantitative half-ball comparison above the common scale. -/
theorem lemma_3_17_dirichlet_comparison (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ C Cs : ℝ, 0 < C ∧ 0 < Cs ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ S : HomogenizationData P,
      ∃ R : CoefficientField d K → ℝ, Measurable R ∧ OsBound P R s Cs ∧
        ∀ᵐ a ∂P, 1 ≤ R a ∧ ∀ r : ℝ, R a ≤ r →
          ∀ e : Vec d, euclideanNorm e = 1 →
          (∃ (u : Vec d → ℝ) (g : Vec d → Vec d),
            H01 (ball 0 r) (fun x => u x - dot e x) (fun x => g x - e) ∧
              HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x)) (fun _ => 0)) ∧
          ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
          H01 (ball 0 r) (fun x => u x - dot e x) (fun x => g x - e) →
          HasWeakDivergence (ball 0 r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
          Integrable (fun x => euclideanSq (g x - (e + (S.linearize.corrector e).grad a x)))
              (volume.restrict (ball 0 (r / 2))) ∧
            vectorRms volume (ball 0 (r / 2))
              (fun x => g x - (e + (S.linearize.corrector e).grad a x)) ≤
              C * r ^ (-min (α * ((d : ℝ) - s) / 2) (β * ((d : ℝ) - s))) := by
  obtain ⟨α, hα, h₁⟩ := affine_dirichlet_physical_scale (d := d) hd hK
  obtain ⟨β, T, hβ, hT, h₂⟩ := lemma_3_17_oscillation_gradient d hd K hK
  refine ⟨α, β, hα, hβ, fun s hs hsd => ?_⟩
  obtain ⟨C₁, C₁s, hC₁, hC₁s, h₁⟩ := h₁ s hs hsd
  obtain ⟨C₂s, hC₂s, h₂⟩ := h₂ s hs hsd
  let D : ℝ := Real.sqrt (2 ^ d * (4 * K * 64 ^ 2))
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D * (2 * Real.sqrt C₁ + T), (2 : ℝ) ^ s⁻¹ * max C₁s C₂s,
    by positivity, by positivity, fun P hP S => ?_⟩
  obtain ⟨R₁, hR₁, hR₁one, h₁⟩ := h₁ P hP
  obtain ⟨R₂, -, hR₂, h₂⟩ := h₂ P hP S
  let R := fun a => max (R₁ a) (R₂ a)
  have hR : OsBound P R s ((2 : ℝ) ^ s⁻¹ * max C₁s C₂s) := osBound_max hR₁ hR₂
  refine ⟨R, hR.1, hR, ?_⟩
  filter_upwards [h₁, h₂, S.linearize_weak_data] with a ha hb hc
  have hRone : 1 ≤ R a := (hR₁one a).trans (le_max_left _ _)
  refine ⟨hRone, fun r hr e he => ?_⟩
  have hr1 : 1 ≤ r := hRone.trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  letI : NeZero d := ⟨by omega⟩
  refine ⟨exists_affineDirichlet_solution a (isBounded_ball 0 r)
    (volume_ball_ne_zero' 0 hr0) e, ?_⟩
  intro u g hu hdiv
  have ha' := ha r ((le_max_left _ _).trans hr) e he u g hu hdiv
  have hb' := (hb.2 e he r ((le_max_right _ _).trans hr)).1
  have ⟨hφgrad, hloc, hφdiv⟩ := hc e
  have ⟨huLp, hgLp, hgrad⟩ := affine_dirichlet_memLp_gradient hr0 e u g hu
  have hc' := (S.linearize.corrector e).dirichlet_comparison_of_weak_data hK.le a
    hφgrad hloc hφdiv r hr0 u g huLp hgLp hgrad hdiv
  have hds : 0 ≤ (d : ℝ) - s := by linarith
  have hrate := affine_dirichlet_scalar_rms_rate hr1 hC₁.le (mul_nonneg hα.le hds) u e
    hu.1.integrable_sq _ _ _ ha'
  have hsub : ball (0 : Vec d) (r / 2) ⊆ ball 0 r := by
    intro x hx
    change euclideanNorm (x - 0) < r / 2 at hx
    change euclideanNorm (x - 0) < r
    linarith
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top_of_pos 0 hr0)
  have hm := hgLp.sub ((memLp_const e).add (hloc r hr0).2)
  have hm' := hm.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hi := integrable_finsetSum (μ := volume.restrict (ball (0 : Vec d) (r / 2)))
    Finset.univ (fun i _ => (hm'.eval i).integrable_sq)
  refine ⟨?_, corrector_comparison_rate hr1 hT.le hD.le hrate hb' hc'⟩
  convert hi using 1
  ext x
  simp [euclideanSq, dot, pow_two]

end QSH
