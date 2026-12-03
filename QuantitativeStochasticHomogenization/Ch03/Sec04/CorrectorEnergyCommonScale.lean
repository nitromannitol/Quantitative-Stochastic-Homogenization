import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEnergyDeterministicRate
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEnergyMinimizer
import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineEnergyRate

/-!
# Corrector energy on a common scale

The affine energy estimate and the gradient comparison hold simultaneously
above a single random scale for every unit direction.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- The energy of the selected corrector satisfies the two decay estimates on one scale. -/
theorem corrector_energy_common_scale (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ α α' β : ℝ, 0 < α ∧ 0 < α' ∧ 0 < β ∧
      ∀ s : ℝ, 0 < s → s < d → ∃ C C' Cs : ℝ, 0 < C ∧ 0 < C' ∧ 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ R : CoefficientField d Λ → ℝ, Measurable R ∧ OsBound P R s Cs ∧
        ∀ᵐ a ∂P, 1 ≤ R a ∧ ∀ r : ℝ, R a ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
          negativeSobolevTwoNorm 1 (ball 0 (r / 2)) (fun x =>
            (1 / 2 : ℝ) * dot (e + (S.linearize.corrector e).grad a x)
                ((a x).mulVec (e + (S.linearize.corrector e).grad a x)) -
              (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) ≤
          (2 : ℝ≥0∞) ^ d * ENNReal.ofReal (4 * C * r ^ (2 - α * ((d : ℝ) - s))) +
            ENNReal.ofReal (((volume (ball (0 : Vec d) 1)).toReal ^ ((2 : ℝ) / d) * Λ / 8 *
              C' * (2 * (Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt Λ) + C')) *
                r ^ (2 - min (α' * ((d : ℝ) - s) / 2) (β * ((d : ℝ) - s)))) := by
  obtain ⟨α, hα, hphysical⟩ := affine_dirichlet_physical_scale (d := d) hd hΛ
  obtain ⟨α', β, hα', hβ, hcompare⟩ := lemma_3_17_dirichlet_comparison d hd Λ hΛ
  refine ⟨α, α', β, hα, hα', hβ, fun s hs hsd => ?_⟩
  obtain ⟨C, Cs₁, hC, hCs₁, hphysical⟩ := hphysical s hs hsd
  obtain ⟨C', Cs₂, hC', hCs₂, hcompare⟩ := hcompare s hs hsd
  refine ⟨C, C', (2 : ℝ) ^ s⁻¹ * max Cs₁ Cs₂, hC, hC', by positivity, fun P hP S => ?_⟩
  obtain ⟨R₁, hR₁, hR₁one, hphysical⟩ := hphysical P hP
  obtain ⟨R₂, -, hR₂, hcompare⟩ := hcompare P hP S
  let R := fun a => max (R₁ a) (R₂ a)
  have hR : OsBound P R s ((2 : ℝ) ^ s⁻¹ * max Cs₁ Cs₂) := osBound_max hR₁ hR₂
  refine ⟨R, hR.1, hR, ?_⟩
  filter_upwards [hphysical, hcompare, S.linearize_weak_data] with a ha hb hc
  have hRone : 1 ≤ R a := (hR₁one a).trans (le_max_left _ _)
  refine ⟨hRone, fun r hr e he => ?_⟩
  have hr1 : 1 ≤ r := hRone.trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  let : NeZero d := ⟨by omega⟩
  have hG : MemLp (fun x => e + (S.linearize.corrector e).grad a x) 2
      (volume.restrict (ball 0 (r / 2))) := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (r / 2))) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 (r / 2))
    exact (memLp_const e).add ((hc e).2.1 (r / 2) (by positivity)).2
  obtain ⟨u, g, hu, hdiv, hg, hgR, hGR⟩ :=
    exists_affineDirichlet_minimizer_rms hr0 (by linarith) a e he _ hG
  have hsub : ball (0 : Vec d) (r / 2) ⊆ ball 0 r := by
    intro x hx
    change euclideanNorm (x - 0) < r / 2 at hx
    change euclideanNorm (x - 0) < r
    linarith
  have hghalf := hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hfull := ha r ((le_max_left _ _).trans hr) e he u g hu hdiv
  have henergy := (le_add_self : negativeSobolevTwoNorm 1 (ball 0 r) (fun x =>
      (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)) -
        (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) ≤ _) |>.trans hfull
  have hds : 0 ≤ (d : ℝ) - s := by linarith
  have henergy' := henergy.trans (affine_energy_physical_rate hr1 hC.le (mul_nonneg hα.le hds))
  have hcmp := ((hb.2 r ((le_max_right _ _).trans hr) e he).2 u g hu hdiv).2
  have haff : LocallyIntegrableOn (fun x => (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)))
      (ball 0 r) volume := IntegrableOn.locallyIntegrableOn
        (show IntegrableOn (fun x => (1 / 2 : ℝ) * dot (g x) ((a x).mulVec (g x)))
          (ball 0 r) volume from (integrable_dot_mulVec a _ hg).const_mul _)
  exact negativeSobolevTwoNorm_corrector_energy_rate (by omega) hΛ.le hr1 hC'.le
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (le_min (div_nonneg (mul_nonneg hα'.le hds) (by norm_num)) (mul_nonneg hβ.le hds))
    a g ((S.linearize.corrector e).grad a) e (homogenizedMatrix P)
    hghalf hG haff henergy' hgR hcmp

end QSH
