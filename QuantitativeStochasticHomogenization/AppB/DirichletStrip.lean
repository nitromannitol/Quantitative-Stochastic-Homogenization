import QuantitativeStochasticHomogenization.AppB.DirichletTests
import QuantitativeStochasticHomogenization.AppB.DirichletTranslation
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds

/-!
# The energy of the boundary strip for the Dirichlet Laplacian

Apply the difference test on the chart, translate inside the larger set V,
and use zero exterior data to estimate the full gradient on the strip E.
-/

open MeasureTheory Filter Set

namespace QSH.Dirichlet

variable {d : ℕ} {U V D E : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}

/-- The energy loss is linear in the displacement, measured in units
of the cutoff radius. The comparison uses the gradient only inside V. -/
theorem strip_energy (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hu : H1 univ u g) (h0 : ∀ x ∉ U, u x = 0 ∧ g x = 0)
    (hh : ∀ w G, H01 (V ∩ U) w G → (∫ x in V ∩ U, dot (g x) (G x)) = 0)
    {v : Vec d} (hv : ∀ x ∈ V, x - v ∈ U → x ∈ U)
    {h K : ℝ} (hpos : 0 < h) (hK : 0 ≤ K) (hle : (d : ℝ) * ‖v‖ ≤ h)
    (hE : MeasurableSet E) (he : ∀ x ∈ E, x - v ∉ U)
    (hD : MeasurableSet D) (hDV : ∀ x ∈ D, ∀ y : Vec d, ‖y‖ ≤ 2 * ‖v‖ → x + y ∈ V)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hc : tsupport χ ⊆ D)
    (hc' : ∀ x, x + v ∈ tsupport χ → x ∈ D) (hχ₀ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχE : ∀ x ∈ E, χ x = 1) (hinc : ∀ x, χ (x + v) - χ x ≤ K * h)
    (hder : ∀ x, euclideanNorm (gradient χ x) ≤ K) :
    (∫ x in E, euclideanSq (g x)) ≤ 3 * K * h * ∫ x in V, euclideanSq (g x) := by
  have hsub : D ⊆ V := by
    intro x hx
    simpa only [add_zero] using hDV x hx 0 (by rw [norm_zero]; positivity)
  obtain ⟨hi, hz⟩ := shift_pairing hU hb hV hVb hu h0 hh hv hχ (hc.trans hsub)
  have hu' : MemLp u 2 volume := by simpa only [Measure.restrict_univ] using hu.1
  have hg : Integrable (fun x => euclideanSq (g x)) := by
    simpa only [Measure.restrict_univ] using integrable_euclideanSq_of_memLp hu.2.1
  have hdif : IntegrableOn (fun x => (u x - u (x - v))^2) D :=
    (hu'.sub (hu'.comp_measurePreserving (measurePreserving_sub_right volume v))).integrable_sq.integrableOn
  have hprod : Integrable (fun x => χ (x + v) * euclideanSq (g x)) := by
    refine hg.bdd_mul (hχ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (c := 1) (Eventually.of_forall fun x => ?_)
    exact (Real.norm_of_nonneg (hχ₀ (x + v)).1).trans_le (hχ₀ (x + v)).2
  refine strip_energy_of_shift hsub hE hD hpos hK (fun x => (hχ₀ x).1) hχE hinc hder ?_
    (Eventually.of_forall fun x hx => (h0 (x-v) (he x hx)).2) hg hprod hdif hi hz ?_
  · intro x hx
    have h1 : x ∉ tsupport χ := fun h => hx (hc h)
    have h2 : x + v ∉ tsupport χ := mt (hc' x) hx
    exact ⟨image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2,
      gradient_eq_zero_of_notMem_tsupport' h1⟩
  · refine (shift_difference_sq hV (hu.mono (subset_univ _)) hu' hg.integrableOn hD v hDV).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 2)
      (integral_nonneg fun _ => euclideanSq_nonneg _)

end QSH.Dirichlet
