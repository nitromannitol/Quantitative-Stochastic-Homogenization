import QuantitativeStochasticHomogenization.Ch11.Sec04.DifferenceEquation
import QuantitativeStochasticHomogenization.Ch11.Sec01.MonotoneFluxCaccioppoli
import QuantitativeStochasticHomogenization.Ch04.Sec04.SlopeFromObservation
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds

/-!
# Translation of weak gradients, `H¹` functions and the Caccioppoli inequality

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4.

* `hasWeakGradient_comp_add_of_subset`: translation of a weak gradient between open sets.
* `h1_comp_add_of_subset`: translation of an `H¹` function between open sets.
* `caccioppoli_of_monotoneFlux_ball`: the nonlinear Caccioppoli inequality on balls with an
  arbitrary center.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem locallyIntegrableOn_comp_add_of_subset {U V : Set (Vec d)} (hU : IsOpen U)
    (hV : IsOpen V) {w : Vec d} (hVU : ∀ x ∈ V, x + w ∈ U) {f : Vec d → ℝ}
    (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun x => f (x + w)) V volume := by
  have hmp : MeasurePreserving (fun x : Vec d => x + w) volume volume :=
    measurePreserving_add_right volume w
  have hemb : MeasurableEmbedding (fun x : Vec d => x + w) :=
    (Homeomorph.addRight w).measurableEmbedding
  rw [locallyIntegrableOn_iff hV.isLocallyClosed]
  intro K hKV hK
  have hKU : (fun x : Vec d => x + w) '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hVU x (hKV hx)
  have h1 : IntegrableOn f ((fun x : Vec d => x + w) '' K) volume :=
    ((locallyIntegrableOn_iff hU.isLocallyClosed).1 hf) _ hKU
      (hK.image (continuous_id.add continuous_const))
  have e : (fun x : Vec d => x + w) ⁻¹' ((fun x : Vec d => x + w) '' K) = K :=
    (Homeomorph.addRight w).injective.preimage_image K
  rw [← e] at *
  exact (hmp.integrableOn_comp_preimage hemb).2 h1

private theorem integral_coordinateDerivative_spatialTest {U : Set (Vec d)} (i : Fin d)
    (f : Vec d → ℝ) {φ : Vec d → ℝ} (hφ : IsSpatialTest U φ) :
    ∫ x in U, f x * coordinateDerivative i φ x = ∫ x, f x * coordinateDerivative i φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have := congrFun (gradient_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h))) i
  simp only [gradient, Pi.zero_apply] at this
  rw [this, mul_zero]

private theorem memLp_comp_add_of_subset {E : Type*} [NormedAddCommGroup E] {U V : Set (Vec d)}
    {w : Vec d} (hVU : ∀ x ∈ V, x + w ∈ U) {f : Vec d → E}
    (hf : MemLp f 2 (volume.restrict U)) : MemLp (fun x => f (x + w)) 2 (volume.restrict V) := by
  have hmp : MeasurePreserving (fun x : Vec d => x + w) volume volume :=
    measurePreserving_add_right volume w
  have hemb : MeasurableEmbedding (fun x : Vec d => x + w) :=
    (Homeomorph.addRight w).measurableEmbedding
  have hsub : (fun x : Vec d => x + w) '' V ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hVU x hx
  exact (hf.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving
    (hmp.restrict_image_emb hemb V)

/-- **Translation of a weak gradient.** Let `U` and `V` be open and let `x + w ∈ U` for every
`x ∈ V`. If `g` is the weak gradient of `u` in `U`, then `x ↦ g (x + w)` is the weak gradient of
`x ↦ u (x + w)` in `V`. -/
theorem hasWeakGradient_comp_add_of_subset {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpen V)
    {w : Vec d} (hVU : ∀ x ∈ V, x + w ∈ U) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (H : HasWeakGradient U u g) :
    HasWeakGradient V (fun x => u (x + w)) (fun x => g (x + w)) := by
  intro i
  refine ⟨locallyIntegrableOn_comp_add_of_subset hU hV hVU (H i).1,
    locallyIntegrableOn_comp_add_of_subset hU hV hVU (H i).2.1, fun φ hφ => ?_⟩
  have htest : IsSpatialTest U (fun u => φ (u + -w)) := by
    refine ⟨hφ.1.comp (contDiff_id.add contDiff_const),
      hφ.2.1.comp_homeomorph (Homeomorph.addRight (-w)), ?_⟩
    have e := tsupport_comp_eq_preimage φ (Homeomorph.addRight (-w))
    change tsupport (φ ∘ (Homeomorph.addRight (-w))) ⊆ _
    rw [e]
    intro u hu
    have hu' : u + -w ∈ V := hφ.2.2 hu
    simpa using hVU _ hu'
  have h1 := (H i).2.2 _ htest
  rw [integral_coordinateDerivative_spatialTest i _ htest,
    setIntegral_mul_spatialTest_eq_integral _ htest] at h1
  have hgrad : ∀ u, coordinateDerivative i (fun u => φ (u + -w)) u =
      coordinateDerivative i φ (u + -w) := fun u => coordinateDerivative_comp_add i φ (-w) u
  simp only [hgrad] at h1
  have e1 := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
    (fun x => u x * coordinateDerivative i φ (x + -w)) w
  have e2 := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
    (fun x => g x i * φ (x + -w)) w
  simp only [add_neg_cancel_right] at e1 e2
  rw [integral_coordinateDerivative_spatialTest i _ hφ,
    setIntegral_mul_spatialTest_eq_integral _ hφ, e1, e2, h1]

/-- **Translation of an `H¹` function.** Let `U` and `V` be open and let `x + w ∈ U` for every
`x ∈ V`. If `u ∈ H¹(U)` with gradient `g`, then `x ↦ u (x + w)` is in `H¹(V)` with gradient
`x ↦ g (x + w)`. -/
theorem h1_comp_add_of_subset {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpen V)
    {w : Vec d} (hVU : ∀ x ∈ V, x + w ∈ U) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (H : H1 U u g) : H1 V (fun x => u (x + w)) (fun x => g (x + w)) := by
  exact ⟨memLp_comp_add_of_subset hVU H.1, memLp_comp_add_of_subset hVU H.2.1,
    hasWeakGradient_comp_add_of_subset hU hV hVU H.2.2⟩

private theorem preimage_add_right_ball' (y : Vec d) (r : ℝ) :
    (fun x => x + y) ⁻¹' ball y r = ball (0 : Vec d) r := by
  ext x
  show euclideanNorm (x + y - y) < r ↔ euclideanNorm (x - 0) < r
  rw [add_sub_cancel_right, sub_zero]

private theorem mem_ball_zero_add {x₀ : Vec d} {r : ℝ} {x : Vec d} (hx : x ∈ ball (0 : Vec d) r) :
    x + x₀ ∈ ball x₀ r := by
  have h : x ∈ (fun y : Vec d => y + x₀) ⁻¹' ball x₀ r := by
    rwa [preimage_add_right_ball']
  exact h

private theorem measurePreserving_add_ball_zero (x₀ : Vec d) (r : ℝ) :
    MeasurePreserving (fun x : Vec d => x + x₀) (volume.restrict (ball (0 : Vec d) r))
      (volume.restrict (ball x₀ r)) := by
  have hmp : MeasurePreserving (fun x : Vec d => x + x₀) volume volume :=
    measurePreserving_add_right volume x₀
  have h := hmp.restrict_preimage (isOpen_ball x₀ r).measurableSet
  rwa [preimage_add_right_ball'] at h

private theorem setAverage_ball_zero_add (x₀ : Vec d) (r : ℝ) (f : Vec d → ℝ) :
    ⨍ y in ball (0 : Vec d) r, f (y + x₀) = ⨍ y in ball x₀ r, f y := by
  simp_rw [add_comm _ x₀]
  exact setAverage_ball_add (c := x₀) (z := x₀) (z' := 0) (by simp) r f

/-- **`caccioppoli_of_monotoneFlux` on balls with an arbitrary center.** The constant `C` is the
one of `caccioppoli_of_monotoneFlux`, and does not depend on the center `x₀` or on `r`. -/
theorem caccioppoli_of_monotoneFlux_ball {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Vec d) (r : ℝ), 0 < r →
      ∀ (w : Vec d → ℝ) (h F : Vec d → Vec d),
      MemLp w 2 (volume.restrict (ball x₀ r)) →
      (∀ ρ : ℝ, ρ < r → MemLp h 2 (volume.restrict (ball x₀ ρ))) →
      HasWeakGradient (ball x₀ r) w h → HasWeakDivergence (ball x₀ r) F (fun _ => 0) →
      (∀ᵐ x ∂(volume.restrict (ball x₀ r)), euclideanSq (h x) ≤ dot (F x) (h x)) →
      (∀ᵐ x ∂(volume.restrict (ball x₀ r)), euclideanNorm (F x) ≤ Λ * euclideanNorm (h x)) →
      vectorRms volume (ball x₀ (r / 2)) h ≤
        C / r * scalarRms volume (ball x₀ r) (fun x => w x - ⨍ y in ball x₀ r, w y ∂volume) := by
  obtain ⟨C, hC, hcac⟩ := caccioppoli_of_monotoneFlux (d := d) hΛ
  refine ⟨C, hC, fun x₀ r hr w h F hw hh hgrad hdiv hmono hlip => ?_⟩
  have hopen : ∀ (z : Vec d) (ρ : ℝ), IsOpen (ball z ρ) := fun z ρ => isOpen_ball z ρ
  have key := hcac r hr (fun x => w (x + x₀)) (fun x => h (x + x₀)) (fun x => F (x + x₀))
    (hw.comp_measurePreserving (measurePreserving_add_ball_zero x₀ r))
    (fun ρ hρ => (hh ρ hρ).comp_measurePreserving (measurePreserving_add_ball_zero x₀ ρ))
    (hasWeakGradient_comp_add_of_subset (hopen x₀ r) (hopen 0 r) (fun x hx => mem_ball_zero_add hx)
      hgrad)
    (hasWeakDivergence_comp_add_of_subset (hopen x₀ r) (hopen 0 r)
      (fun x hx => mem_ball_zero_add hx) hdiv)
    ((measurePreserving_add_ball_zero x₀ r).quasiMeasurePreserving.ae hmono)
    ((measurePreserving_add_ball_zero x₀ r).quasiMeasurePreserving.ae hlip)
  have e1 : vectorRms volume (ball (0 : Vec d) (r / 2)) (fun x => h (x + x₀)) =
      vectorRms volume (ball x₀ (r / 2)) h := by
    unfold vectorRms
    rw [setAverage_ball_zero_add x₀ (r / 2) (fun y => euclideanSq (h y))]
  have e2 : scalarRms volume (ball (0 : Vec d) r)
        (fun x => w (x + x₀) - ⨍ y in ball (0 : Vec d) r, w (y + x₀) ∂volume) =
      scalarRms volume (ball x₀ r) (fun x => w x - ⨍ y in ball x₀ r, w y ∂volume) := by
    unfold scalarRms
    rw [setAverage_ball_zero_add x₀ r w,
      setAverage_ball_zero_add x₀ r (fun y => (w y - ⨍ z in ball x₀ r, w z ∂volume) ^ 2)]
  rw [e1, e2] at key
  exact key

end QSH
