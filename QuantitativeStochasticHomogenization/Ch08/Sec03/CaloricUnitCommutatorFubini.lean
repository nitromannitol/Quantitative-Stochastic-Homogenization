import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernel
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCutoffNeighborhood
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTerminalPoleFubini

/-!
# Integrating the unit caloric commutator kernel

An integrable datum defines a commutator integral on the common neighborhood.
Compact spatial tests allow the order of integration to be exchanged.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

open TwoScale

variable {d : ℕ}

/-- The unit-cylinder commutator integral of a spacetime datum. -/
def caloricUnitCommutatorIntegral (w : Vec d × ℝ → ℝ) (p : Vec d × ℝ) : ℝ :=
  ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, w z * caloricUnitCommutatorKernel p z

private theorem measurable_caloricUnitCommutatorKernel_fixed (p : Vec d × ℝ) :
    Measurable (fun z => caloricUnitCommutatorKernel p z) := by
  exact (measurable_caloricUnitCommutatorKernel (d := d)).of_uncurry_left

private theorem measurable_comp₂ {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {k : β → γ → δ} (hk : Measurable (Function.uncurry k))
    {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => k (f a) (g a)) :=
  hk.comp (hf.prodMk hg)

private theorem measurable_caloricUnitCommutatorKernel_time (τ : ℝ) :
    Measurable (fun q : Vec d × (Vec d × ℝ) =>
      caloricUnitCommutatorKernel (q.1, τ) q.2) := by
  have hm : Measurable (fun q : Vec d × (Vec d × ℝ) => (q.1, τ)) :=
    measurable_fst.prodMk measurable_const
  exact measurable_comp₂ (k := caloricUnitCommutatorKernel)
    (measurable_caloricUnitCommutatorKernel (d := d)) hm measurable_snd

/-- A uniform kernel bound makes the commutator integrand integrable. -/
theorem integrable_caloricUnitCommutatorKernel
    {C : ℝ} (hK : ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ∀ z ∈ ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        |caloricUnitCommutatorKernel p z| ≤ C)
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    {p : Vec d × ℝ} (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    IntegrableOn (fun z => w z * caloricUnitCommutatorKernel p z)
      (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
  have hm := measurable_caloricUnitCommutatorKernel_fixed p
  refine hw.mul_bdd hm.aestronglyMeasurable (c := C) ?_
  filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod measurableSet_Ioc)] with z hz
  simpa only [Real.norm_eq_abs] using hK p hp z hz

/-- The commutator integral is bounded by the integral of the absolute datum. -/
theorem abs_caloricUnitCommutatorIntegral_le
    {C : ℝ} (hK : ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ∀ z ∈ ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        |caloricUnitCommutatorKernel p z| ≤ C)
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    {p : Vec d × ℝ} (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    |caloricUnitCommutatorIntegral w p| ≤
      C * ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z| := by
  have hi := integrable_caloricUnitCommutatorKernel hK hw hp
  calc
    _ ≤ ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        |w z * caloricUnitCommutatorKernel p z| := by
      simpa only [caloricUnitCommutatorIntegral, Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun z => w z * caloricUnitCommutatorKernel p z))
    _ ≤ ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, C * |w z| := by
      apply integral_mono_ae hi.abs (hw.abs.const_mul C)
      filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod measurableSet_Ioc)] with z hz
      rw [abs_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hK p hp z hz) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

/-- A compact test times the commutator integrand is product integrable. -/
theorem integrable_caloricUnitCommutatorKernel_product
    {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ∀ z ∈ ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        |caloricUnitCommutatorKernel p z| ≤ C)
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    {τ : ℝ} (hτ : τ ∈ Icc (-(1 / 4 : ℝ)) 0)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ)
    (hψs : tsupport ψ ⊆ ball 0 (1 / 2)) :
    Integrable (fun q : Vec d × (Vec d × ℝ) =>
      ψ q.1 * w q.2 * caloricUnitCommutatorKernel (q.1, τ) q.2)
      (volume.prod (volume.restrict (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))) := by
  classical
  let s : Set (Vec d × (Vec d × ℝ)) := ball 0 (1 / 2) ×ˢ univ
  have hs : MeasurableSet s := (measurableSet_ball_zero (d := d) (1 / 2)).prod MeasurableSet.univ
  have hk := measurable_caloricUnitCommutatorKernel_time (d := d) τ
  have hψi : Integrable ψ := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2
  have hi := hψi.mul_prod hw
  have hb : ∀ᵐ q ∂(volume.prod (volume.restrict
      (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))),
      ‖s.indicator (fun q => caloricUnitCommutatorKernel (q.1, τ) q.2) q‖ ≤ C := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Vec d)))).ae
      (ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod measurableSet_Ioc))] with q hq
    by_cases hx : q.1 ∈ ball (0 : Vec d) (1 / 2)
    · have hqs : q ∈ s := ⟨hx, mem_univ _⟩
      simpa only [indicator_of_mem hqs, Real.norm_eq_abs] using
        hK (q.1, τ) (mem_caloricUnitCutoffNeighborhood hx hτ) q.2 hq
    · have hqs : q ∉ s := fun h => hx h.1
      simp only [indicator_of_notMem hqs, norm_zero, hC]
  have hj := hi.mul_bdd (hk.indicator hs).aestronglyMeasurable (c := C) hb
  refine hj.congr (Eventually.of_forall fun q => ?_)
  by_cases hx : q.1 ∈ ball (0 : Vec d) (1 / 2)
  · have hqs : q ∈ s := ⟨hx, mem_univ _⟩
    simp only [indicator_of_mem hqs]
  · have hqs : q ∉ s := fun h => hx h.1
    have hz : ψ q.1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hψs h))
    simp only [indicator_of_notMem hqs, hz, zero_mul]

/-- Testing the commutator integral exchanges spatial and spacetime integration. -/
theorem integral_caloricUnitCommutatorIntegral_test_swap
    {C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ∀ z ∈ ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        |caloricUnitCommutatorKernel p z| ≤ C)
    {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))
    {τ : ℝ} (hτ : τ ∈ Icc (-(1 / 4 : ℝ)) 0)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ)
    (hψs : tsupport ψ ⊆ ball 0 (1 / 2)) :
    Integrable (fun x : Vec d => ψ x * caloricUnitCommutatorIntegral w (x, τ)) ∧
    IntegrableOn (fun z : Vec d × ℝ => w z * ∫ x, ψ x *
      caloricUnitCommutatorKernel (x, τ) z)
      (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) ∧
    (∫ x : Vec d, ψ x * caloricUnitCommutatorIntegral w (x, τ)) =
      ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, w z *
        ∫ x, ψ x * caloricUnitCommutatorKernel (x, τ) z := by
  let μ : Measure (Vec d × ℝ) := volume.restrict (ball 0 1 ×ˢ Ioc (-1 : ℝ) 0)
  let G : Vec d × (Vec d × ℝ) → ℝ := fun q =>
    ψ q.1 * w q.2 * caloricUnitCommutatorKernel (q.1, τ) q.2
  have hi : Integrable G (volume.prod μ) :=
    integrable_caloricUnitCommutatorKernel_product hC hK hw hτ hψ hψs
  have hleft (x : Vec d) : (∫ z, G (x, z) ∂μ) =
      ψ x * caloricUnitCommutatorIntegral w (x, τ) := by
    rw [caloricUnitCommutatorIntegral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp [G]
    ring
  have hright (z : Vec d × ℝ) : (∫ x, G (x, z)) =
      w z * ∫ x, ψ x * caloricUnitCommutatorKernel (x, τ) z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp [G]
    ring
  refine ⟨hi.integral_prod_left.congr (Eventually.of_forall hleft),
    hi.integral_prod_right.congr (Eventually.of_forall hright), ?_⟩
  have h := integral_integral_swap (f := fun x z => G (x, z)) hi
  change (∫ x, ∫ z, G (x, z) ∂μ) = ∫ z, (∫ x, G (x, z)) ∂μ at h
  simpa only [hleft, hright, μ] using h

end QSH
