import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceContraction
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceIntegral
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatPathwiseBoundProof

/-!
# Gaussian heat energy under approximation

The backward Gaussian weighted space-time energy of heat convolutions.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Space-time measure weighted by the backward heat kernel. -/
def backwardHeatMeasure (T : ℝ) (z : Vec d) : Measure (ℝ × Vec d) :=
  ((volume.restrict (Ioo (0 : ℝ) T)).prod volume).withDensity
    (fun p => ENNReal.ofReal (heatKernel z (Real.sqrt (T - p.1)) p.2))

/-- Heat convolution of a vector field. -/
def heatVectorConvolution (g : Vec d → Vec d) (p : ℝ × Vec d) : Vec d :=
  ∫ y, heatKernel p.2 (Real.sqrt p.1) y • g y

private theorem measurable_backwardHeatKernel (T : ℝ) (z : Vec d) :
    Measurable fun p : ℝ × Vec d => heatKernel z (Real.sqrt (T - p.1)) p.2 :=
  (measurable_heatKernel_center_radius (d := d)).comp
    ((measurable_const.prodMk ((measurable_const.sub measurable_fst).sqrt)).prodMk measurable_snd)

private theorem measurable_heatVectorConvolution {g : Vec d → Vec d} (hg : Measurable g) :
    Measurable (heatVectorConvolution g) := by
  have hk : Measurable fun q : (ℝ × Vec d) × Vec d =>
      heatKernel q.1.2 (Real.sqrt q.1.1) q.2 :=
    (measurable_heatKernel_center_radius (d := d)).comp
      (((measurable_snd.comp measurable_fst).prodMk
        ((measurable_fst.comp measurable_fst).sqrt)).prodMk measurable_snd)
  exact ((hk.smul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable

/-- The convolution energy is integrable on space-time, and its integral is the iterated energy. -/
theorem integrable_heatVectorConvolution_energy {T : ℝ} (hT : 0 < T) (z : Vec d)
    {g : Vec d → Vec d} (hg : Measurable g)
    (henergy : Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (g x)) :
    Integrable (fun p => euclideanSq (heatVectorConvolution g p)) (backwardHeatMeasure T z) ∧
    (∫ p, euclideanSq (heatVectorConvolution g p) ∂backwardHeatMeasure T z) =
      ∫ t in Ioo (0 : ℝ) T, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
        euclideanSq (heatVectorConvolution g (t, x)) := by
  let μ : Measure (ℝ × Vec d) := (volume.restrict (Ioo (0 : ℝ) T)).prod volume
  let k : ℝ × Vec d → ℝ := fun p => heatKernel z (Real.sqrt (T - p.1)) p.2
  let E : ℝ × Vec d → ℝ := fun p => euclideanSq (heatVectorConvolution g p)
  have hk : Measurable k := measurable_backwardHeatKernel T z
  have hE : Measurable E := by
    have hsq : Measurable (euclideanSq (d := d)) := by unfold euclideanSq dot; fun_prop
    exact hsq.comp (measurable_heatVectorConvolution hg)
  have hp := heat_convolution_energy_le hT z hg henergy
  have hi : Integrable (fun p => k p * E p) μ := by
    apply (integrable_prod_iff (hk.mul hE).aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hp.2.1 t ht
    · have heq : (fun t => ∫ x, ‖k (t, x) * E (t, x)‖) =
          (fun t => ∫ x, k (t, x) * E (t, x)) := by
        funext t
        apply integral_congr_ae
        filter_upwards [] with x
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _))]
      change Integrable (fun t => ∫ x, ‖k (t, x) * E (t, x)‖) _
      rw [heq]
      exact hp.2.2.2.1
  have hk0 : ∀ p, 0 ≤ k p := fun _ => heatKernel_nonneg _ _ _
  have hwd : Integrable E (μ.withDensity fun p => ENNReal.ofReal (k p)) := by
    apply (integrable_withDensity_iff_integrable_smul' hk.ennreal_ofReal (by simp)).2
    simpa only [ENNReal.toReal_ofReal (hk0 _), smul_eq_mul] using hi
  refine ⟨hwd, ?_⟩
  change (∫ p, E p ∂μ.withDensity (fun p => ENNReal.ofReal (k p))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hk.ennreal_ofReal (by simp)]
  simp_rw [ENNReal.toReal_ofReal (hk0 _), smul_eq_mul]
  exact integral_prod _ hi

/-- Convolution preserves subtraction almost everywhere on backward heat space-time. -/
theorem heatVectorConvolution_sub_ae {T : ℝ} (hT : 0 < T) (z : Vec d)
    {f g : Vec d → Vec d} (hf : Measurable f) (hg : Measurable g)
    (hfenergy : Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (f x))
    (hgenergy : Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (g x)) :
    (fun p => heatVectorConvolution (fun x => f x - g x) p) =ᵐ[backwardHeatMeasure T z]
      (fun p => heatVectorConvolution f p - heatVectorConvolution g p) := by
  have hmf := measurable_heatVectorConvolution hf
  have hmg := measurable_heatVectorConvolution hg
  have hmd := measurable_heatVectorConvolution (hf.sub hg)
  apply (withDensity_absolutelyContinuous _ _).ae_eq
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hmd (hmf.sub hmg))).2
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  filter_upwards [(heat_convolution_energy_le hT z hf hfenergy).1 t ht,
    (heat_convolution_energy_le hT z hg hgenergy).1 t ht] with x hfi hgi
  change (∫ y, heatKernel x (Real.sqrt t) y • (f y - g y)) =
    (∫ y, heatKernel x (Real.sqrt t) y • f y) -
      ∫ y, heatKernel x (Real.sqrt t) y • g y
  simpa only [smul_sub] using integral_sub hfi hgi

/-- Squared differences of heat convolutions contract under the backward Gaussian measure. -/
theorem heatVectorConvolution_sub_energy_le {T : ℝ} (hT : 0 < T) (z : Vec d)
    {f g : Vec d → Vec d} (hf : Measurable f) (hg : Measurable g)
    (hfenergy : Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (f x))
    (hgenergy : Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (g x))
    (hdenergy : Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (f x - g x)) :
    Integrable (fun p => euclideanSq (heatVectorConvolution f p - heatVectorConvolution g p))
        (backwardHeatMeasure T z) ∧
    (∫ p, euclideanSq (heatVectorConvolution f p - heatVectorConvolution g p)
        ∂backwardHeatMeasure T z) ≤
      T * ∫ x, heatKernel z (Real.sqrt T) x * euclideanSq (f x - g x) := by
  have ha := heatVectorConvolution_sub_ae hT z hf hg hfenergy hgenergy
  have he := integrable_heatVectorConvolution_energy hT z (hf.sub hg) hdenergy
  have heq : (fun p => euclideanSq (heatVectorConvolution (fun x => f x - g x) p)) =ᵐ[backwardHeatMeasure T z]
      (fun p => euclideanSq (heatVectorConvolution f p - heatVectorConvolution g p)) :=
    ha.mono fun _ h => congrArg euclideanSq h
  refine ⟨he.1.congr heq, ?_⟩
  rw [← integral_congr_ae heq]
  change (∫ p, euclideanSq (heatVectorConvolution (f - g) p) ∂backwardHeatMeasure T z) ≤ _
  rw [he.2]
  exact (heat_convolution_energy_le hT z (hf.sub hg) hdenergy).2.2.2.2

/-- Weighted squared convergence of initial fields passes to their heat convolutions. -/
theorem tendsto_heatVectorConvolution_sub_energy {T : ℝ} (hT : 0 < T) (z : Vec d)
    {g : Vec d → Vec d} {gₙ : ℕ → Vec d → Vec d}
    (hg : Measurable g) (hgn : ∀ n, Measurable (gₙ n))
    (hgenergy : Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (g x))
    (hgnenergy : ∀ n, Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (gₙ n x))
    (hdenergy : ∀ n, Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (gₙ n x - g x))
    (hlim : Tendsto (fun n => ∫ x, heatKernel z (Real.sqrt T) x *
      euclideanSq (gₙ n x - g x)) atTop (𝓝 0)) :
    (∀ n, Integrable (fun p => euclideanSq (heatVectorConvolution (gₙ n) p -
      heatVectorConvolution g p)) (backwardHeatMeasure T z)) ∧
    Tendsto (fun n => ∫ p, euclideanSq (heatVectorConvolution (gₙ n) p -
      heatVectorConvolution g p) ∂backwardHeatMeasure T z) atTop (𝓝 0) := by
  have hbound := fun n => heatVectorConvolution_sub_energy_le hT z (hgn n) hg
    (hgnenergy n) hgenergy (hdenergy n)
  refine ⟨fun n => (hbound n).1, ?_⟩
  apply squeeze_zero (fun n => integral_nonneg fun _ => euclideanSq_nonneg _)
    (fun n => (hbound n).2)
  simpa only [mul_zero] using hlim.const_mul T

/-- Squared heat-convolution energies converge under weighted squared approximation. -/
theorem tendsto_heatVectorConvolution_energy {T : ℝ} (hT : 0 < T) (z : Vec d)
    {g : Vec d → Vec d} {gₙ : ℕ → Vec d → Vec d}
    (hg : Measurable g) (hgn : ∀ n, Measurable (gₙ n))
    (hgenergy : Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (g x))
    (hgnenergy : ∀ n, Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (gₙ n x))
    (hdenergy : ∀ n, Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (gₙ n x - g x))
    (hlim : Tendsto (fun n => ∫ x, heatKernel z (Real.sqrt T) x *
      euclideanSq (gₙ n x - g x)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p, euclideanSq (heatVectorConvolution (gₙ n) p)
      ∂backwardHeatMeasure T z) atTop
      (𝓝 (∫ p, euclideanSq (heatVectorConvolution g p) ∂backwardHeatMeasure T z)) := by
  let μ := backwardHeatMeasure T z
  let u : ℕ → (ℝ × Vec d) → EuclideanSpace ℝ (Fin d) :=
    fun n p => WithLp.toLp 2 (heatVectorConvolution (gₙ n) p)
  let v : (ℝ × Vec d) → EuclideanSpace ℝ (Fin d) :=
    fun p => WithLp.toLp 2 (heatVectorConvolution g p)
  have hmeas (h : Vec d → Vec d) (hh : Measurable h) :
      AEStronglyMeasurable (fun p => (WithLp.toLp 2 (heatVectorConvolution h p) :
        EuclideanSpace ℝ (Fin d))) μ := by
    exact ((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_heatVectorConvolution hh)).aestronglyMeasurable
  have hu (n) : MemLp (u n) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hmeas _ (hgn n))).2
    simpa only [u, norm_toLp_sq] using
      (integrable_heatVectorConvolution_energy hT z (hgn n) (hgnenergy n)).1
  have hv : MemLp v 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm (hmeas _ hg)).2
    simpa only [v, norm_toLp_sq] using (integrable_heatVectorConvolution_energy hT z hg hgenergy).1
  have hnorm (w : (ℝ × Vec d) → EuclideanSpace ℝ (Fin d)) (hw : MemLp w 2 μ) :
      ‖hw.toLp w‖ ^ 2 = ∫ p, ‖w p‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp] with p hp
    rw [hp, real_inner_self_eq_norm_sq]
  have hdiff (n) : ‖(hu n).toLp (u n) - hv.toLp v‖ ^ 2 =
      ∫ p, euclideanSq (heatVectorConvolution (gₙ n) p - heatVectorConvolution g p) ∂μ := by
    rw [← MemLp.toLp_sub (hu n) hv, hnorm]
    apply integral_congr_ae
    filter_upwards [] with p
    change ‖(WithLp.toLp 2 (heatVectorConvolution (gₙ n) p) : EuclideanSpace ℝ (Fin d)) -
      WithLp.toLp 2 (heatVectorConvolution g p)‖ ^ 2 = _
    rw [← WithLp.toLp_sub, norm_toLp_sq]
  have hs : Tendsto (fun n => ‖(hu n).toLp (u n) - hv.toLp v‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hdiff]
    exact (tendsto_heatVectorConvolution_sub_energy hT z hg hgn hgenergy hgnenergy hdenergy hlim).2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hs
  have hn : Tendsto (fun n => ‖(hu n).toLp (u n) - hv.toLp v‖) atTop (𝓝 0) := by
    change Tendsto (fun n => Real.sqrt (‖(hu n).toLp (u n) - hv.toLp v‖ ^ 2))
      atTop (𝓝 (Real.sqrt 0)) at hsqrt
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsqrt
  have hLp : Tendsto (fun n => (hu n).toLp (u n)) atTop (𝓝 (hv.toLp v)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hn
  have hf := hLp.norm.pow 2
  simpa only [hnorm, u, v, norm_toLp_sq] using hf


/-- A heat-convolved gradient has the heat smoothing of each coordinate as its component. -/
theorem heatVectorConvolution_gradient_apply {t : ℝ} (ht : 0 < t) (x : Vec d)
    {ψ : Vec d → ℝ} (hi : Integrable fun y => heatKernel x (Real.sqrt t) y • gradient ψ y)
    (j : Fin d) :
    heatVectorConvolution (gradient ψ) (t, x) j = heatSmooth t (coordinateDerivative j ψ) x := by
  rw [heatSmooth_eq_kconv, kconv_apply]
  have h := (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ).integral_comp_comm hi
  change (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ)
    (∫ y, heatKernel x (Real.sqrt t) y • gradient ψ y) = _
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [ContinuousLinearMap.proj_apply,
    Pi.smul_apply, smul_eq_mul, gradient, heatKernel_eq_euclideanHeatKernel_sub,
    Real.sq_sqrt ht.le]

/-- The vector convolution energy equals the sum of the smooth coordinate energies. -/
theorem integral_heatVectorConvolution_gradient_energy {T t : ℝ} (ht : 0 < t) (htT : t < T)
    (z : Vec d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ)
    (hi : ∀ᵐ x ∂(volume : Measure (Vec d)),
      Integrable fun y => heatKernel x (Real.sqrt t) y • gradient ψ y) :
    (∫ x, heatKernel z (Real.sqrt (T - t)) x *
      euclideanSq (heatVectorConvolution (gradient ψ) (t, x))) =
    ∑ j : Fin d, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
      heatSmooth t (coordinateDerivative j ψ) x ^ 2 := by
  classical
  have hs : 0 < T - t := sub_pos.mpr htT
  have hfin : ∀ j ∈ Finset.univ, Integrable (fun x =>
      heatKernel z (Real.sqrt (T - t)) x * heatSmooth t (coordinateDerivative j ψ) x ^ 2) := by
    intro j _
    simpa only [heatKernel, Real.sq_sqrt hs.le] using
      integrable_heatKernel_heatSmooth_sq hs ht z (hψ.coordinateDerivative j)
  rw [← integral_finsetSum Finset.univ hfin]
  apply integral_congr_ae
  filter_upwards [hi] with x hx
  simp only [← Finset.mul_sum, euclideanSq, dot]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [heatVectorConvolution_gradient_apply ht x hx j]
  ring


/-- Smooth gradient energies converge to the heat-convolution energy of the limiting field. -/
theorem tendsto_heatVariance_energy_of_approximation {T : ℝ} (hT : 0 < T) (z : Vec d)
    {g : Vec d → Vec d} {ψ : ℕ → Vec d → ℝ}
    (hg : Measurable g) (hψ : ∀ n, IsSmoothCompact (ψ n))
    (hgrad : ∀ n, Measurable (gradient (ψ n)))
    (hgenergy : Integrable fun x => heatKernel z (Real.sqrt T) x * euclideanSq (g x))
    (hgradenergy : ∀ n, Integrable fun x => heatKernel z (Real.sqrt T) x *
      euclideanSq (gradient (ψ n) x))
    (hdenergy : ∀ n, Integrable fun x => heatKernel z (Real.sqrt T) x *
      euclideanSq (gradient (ψ n) x - g x))
    (hlim : Tendsto (fun n => ∫ x, heatKernel z (Real.sqrt T) x *
      euclideanSq (gradient (ψ n) x - g x)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Ioo (0 : ℝ) T, ∑ j : Fin d, ∫ x,
      heatKernel z (Real.sqrt (T - t)) x * heatSmooth t (coordinateDerivative j (ψ n)) x ^ 2)
      atTop (𝓝 (∫ p, euclideanSq (heatVectorConvolution g p) ∂backwardHeatMeasure T z)) := by
  have heq (n : ℕ) : (∫ p, euclideanSq (heatVectorConvolution (gradient (ψ n)) p)
      ∂backwardHeatMeasure T z) =
      ∫ t in Ioo (0 : ℝ) T, ∑ j : Fin d, ∫ x,
        heatKernel z (Real.sqrt (T - t)) x * heatSmooth t (coordinateDerivative j (ψ n)) x ^ 2 := by
    rw [(integrable_heatVectorConvolution_energy hT z (hgrad n) (hgradenergy n)).2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact integral_heatVectorConvolution_gradient_energy ht.1 ht.2 z (hψ n)
      ((heat_convolution_energy_le hT z (hgrad n) (hgradenergy n)).1 t ht)
  have h := tendsto_heatVectorConvolution_energy hT z hg hgrad hgenergy hgradenergy hdenergy hlim
  simpa only [heq] using h

end QSH
