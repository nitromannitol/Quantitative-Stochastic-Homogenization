import QuantitativeStochasticHomogenization.Ch01.Sec05.CorrectorScaling
import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletBoundaryScaling

/-!
# Rescaling of Sobolev functions and divergence-free fields

For `R > 0` and an arbitrary set `S`, the rescaling `y ↦ R⁻¹ u (R y)` maps `H¹(S)` and
`H¹₀(S)` into `H¹({y | R y ∈ S})` and `H¹₀({y | R y ∈ S})` with gradient `y ↦ g (R y)`, and
`y ↦ F (R y)` is weakly divergence-free on `{y | R y ∈ S}` whenever `F` is weakly
divergence-free on `S`. No measurability of `S` is needed.
-/

open MeasureTheory Filter Set
open scoped Topology Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The image of the restricted Lebesgue measure on a dilated preimage under the dilation. -/
theorem map_smul_restrict_preimage {R : ℝ} (hR : 0 < R) (S : Set (Vec d)) :
    Measure.map (fun x : Vec d => R • x) (volume.restrict {y | R • y ∈ S}) =
      ENNReal.ofReal |(R ^ d)⁻¹| • volume.restrict S := by
  have hemb : MeasurableEmbedding (fun x : Vec d => R • x) :=
    (Homeomorph.smulOfNeZero R hR.ne').isClosedEmbedding.measurableEmbedding
  have h := hemb.restrict_map (volume : Measure (Vec d)) S
  rw [Measure.map_addHaar_smul volume hR.ne', Module.finrank_fin_fun, Measure.restrict_smul] at h
  exact h.symm

/-- Square integrability on `S` gives square integrability of the dilation on its preimage. -/
theorem MemLp.comp_smul_preimage {R : ℝ} (hR : 0 < R) {S : Set (Vec d)} {E : Type*}
    [NormedAddCommGroup E] {f : Vec d → E} {p : ENNReal} (hf : MemLp f p (volume.restrict S)) :
    MemLp (fun x => f (R • x)) p (volume.restrict {y | R • y ∈ S}) := by
  have hm : Measurable (fun x : Vec d => R • x) := measurable_const_smul R
  have hg : MemLp f p (Measure.map (fun x : Vec d => R • x)
      (volume.restrict {y | R • y ∈ S})) := by
    rw [map_smul_restrict_preimage hR]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hg.comp_of_map hm.aemeasurable

/-- Local integrability on `S` gives local integrability of the dilation on its preimage. -/
theorem LocallyIntegrableOn.comp_smul_preimage {R : ℝ} (hR : 0 < R) {S : Set (Vec d)}
    {E : Type*} [NormedAddCommGroup E] {f : Vec d → E} (hf : LocallyIntegrableOn f S volume) :
    LocallyIntegrableOn (fun x => f (R • x)) {y | R • y ∈ S} volume := by
  intro x hx
  obtain ⟨t, ht, hint⟩ := hf (R • x) hx
  have hmaps : MapsTo (fun y : Vec d => R • y) {y | R • y ∈ S} S := fun y hy => hy
  have hten : (fun y : Vec d => R • y) ⁻¹' t ∈ 𝓝[{y | R • y ∈ S}] x :=
    ((continuous_const_smul R).continuousWithinAt.tendsto_nhdsWithin hmaps) ht
  exact ⟨_, hten, memLp_one_iff_integrable.1
    (MemLp.comp_smul_preimage hR (memLp_one_iff_integrable.2 hint))⟩

/-- Square integrability on `S` gives local integrability on `S`. -/
theorem locallyIntegrableOn_of_memLp_two {S : Set (Vec d)} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict S)) : LocallyIntegrableOn f S volume := by
  intro x _
  refine ⟨S ∩ Metric.ball x 1, inter_mem_nhdsWithin S (Metric.ball_mem_nhds x one_pos), ?_⟩
  have : IsFiniteMeasure (volume.restrict (Metric.ball x 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have : IsFiniteMeasure ((volume.restrict S).restrict (Metric.ball x 1)) :=
    isFiniteMeasure_of_le (volume.restrict (Metric.ball x 1))
      (Measure.restrict_mono_measure Measure.restrict_le_self _)
  have h := (hf.mono_measure (Measure.restrict_le_self (μ := volume.restrict S)
    (s := Metric.ball x 1))).integrable one_le_two
  rwa [Measure.restrict_restrict Metric.isOpen_ball.measurableSet, inter_comm] at h

/-- **Rescaling of `H¹`.** `u ∈ H¹(S)` with gradient `g` gives `y ↦ R⁻¹ u(R y) ∈ H¹(R⁻¹ S)`
with gradient `y ↦ g(R y)`. -/
theorem H1.comp_smul_left {S : Set (Vec d)} {R : ℝ} (hR : 0 < R) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (h : H1 S u g) :
    H1 {y | R • y ∈ S} (fun y => R⁻¹ * u (R • y)) (fun y => g (R • y)) := by
  have hmap : ∀ y ∈ {y | R • y ∈ S}, R • y + 0 ∈ S := fun y hy => by simpa using hy
  have hw := hasWeakGradientOn_comp_smul_add hR 0 hmap h.2.2
  simp only [add_zero] at hw
  have hu := (MemLp.comp_smul_preimage hR h.1).const_mul R⁻¹
  have hg := MemLp.comp_smul_preimage hR h.2.1
  exact ⟨hu, hg, hasWeakGradient_of_hasWeakGradientOn' hw (locallyIntegrableOn_of_memLp_two hu)
    fun i => locallyIntegrableOn_of_memLp_two (hg.eval i)⟩

/-- **Rescaling of `H¹₀`.** -/
theorem H01.comp_smul_left {S : Set (Vec d)} {R : ℝ} (hR : 0 < R) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (h : H01 S u g) :
    H01 {y | R • y ∈ S} (fun y => R⁻¹ * u (R • y)) (fun y => g (R • y)) := by
  obtain ⟨hu, hg, hw, ψ, hψ, hψv, hψg⟩ := h
  have hc : R • {y | R • y ∈ S} = S := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    change R • R⁻¹ • x ∈ S ↔ _
    rw [smul_inv_smul₀ hR.ne']
  obtain ⟨h1, h2, h3⟩ := H1.comp_smul_left hR (S := S) ⟨hu, hg, hw⟩
  refine ⟨h1, h2, h3, fun n y => R⁻¹ * ψ n (R • y), fun n => ?_, ?_, ?_⟩
  · refine IsSpatialTest.comp_smul_inv hR ?_
    rw [hc]
    exact hψ n
  · have heq : ∀ n, (∫ y in {y | R • y ∈ S}, (R⁻¹ * ψ n (R • y) - R⁻¹ * u (R • y)) ^ 2) =
        (R⁻¹ ^ 2 * (R ^ d)⁻¹) * ∫ x in S, (ψ n x - u x) ^ 2 := by
      intro n
      calc
        _ = R⁻¹ ^ 2 * ∫ y in {y | R • y ∈ S}, (ψ n (R • y) - u (R • y)) ^ 2 := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards with y
          ring
        _ = _ := by
          rw [Measure.setIntegral_comp_smul_of_pos volume (fun x => (ψ n x - u x) ^ 2)
            {y | R • y ∈ S} hR, hc, Module.finrank_fin_fun, smul_eq_mul, mul_assoc]
    simpa only [heq, mul_zero] using hψv.const_mul (R⁻¹ ^ 2 * (R ^ d)⁻¹)
  · have heq : ∀ n, (∫ y in {y | R • y ∈ S}, euclideanSq
          (gradient (fun z => R⁻¹ * ψ n (R • z)) y - g (R • y))) =
        (R ^ d)⁻¹ * ∫ x in S, euclideanSq (gradient (ψ n) x - g x) := by
      intro n
      simp_rw [gradient_inv_mul_comp_smul hR ((hψ n).1.differentiable (by simp))]
      rw [Measure.setIntegral_comp_smul_of_pos volume
        (fun x => euclideanSq (gradient (ψ n) x - g x)) {y | R • y ∈ S} hR, hc,
        Module.finrank_fin_fun, smul_eq_mul]
    simpa only [heq, mul_zero] using hψg.const_mul ((R ^ d)⁻¹)

/-- **Rescaling of weakly divergence-free fields.** A weakly divergence-free field stays
weakly divergence-free under `x ↦ R x`. -/
theorem HasWeakDivergence.comp_smul_left {S : Set (Vec d)} {R : ℝ} (hR : 0 < R)
    {F : Vec d → Vec d} (h : HasWeakDivergence S F (fun _ => 0)) :
    HasWeakDivergence {y | R • y ∈ S} (fun y => F (R • y)) (fun _ => 0) := by
  have hmap : ∀ y ∈ {y | R • y ∈ S}, R • y + 0 ∈ S := fun y hy => by simpa using hy
  have h' := TwoScale.hasWeakDivergence_comp_smul_add hR 0 hmap h
    (fun i => by simpa using LocallyIntegrableOn.comp_smul_preimage hR (h.1 i))
  simpa only [add_zero] using h'

end QSH
