import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaMeasurability

/-!
# Linear operations on heat-selected flux gradients

The local heat selection is stable under scalar multiplication, addition, and spatially
constant shifts of the vector field.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace QSH

variable {d : ℕ}

private theorem heatGradientDensity_const_mul (c : ℝ) (g : Vec d → Vec d)
    (t : ℝ) (j k l : Fin d) (x y : Vec d) :
    heatGradientDensity (fun y => c • g y) t j k l x y =
      c * heatGradientDensity g t j k l x y := by
  unfold heatGradientDensity
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [mul_zero]

private theorem heatGradientSpaceIntegral_const_mul (c : ℝ) (g : Vec d → Vec d)
    (t : ℝ) (j k l : Fin d) (x : Vec d) :
    heatGradientSpaceIntegral (fun y => c • g y) t j k l x =
      c * heatGradientSpaceIntegral g t j k l x := by
  unfold heatGradientSpaceIntegral
  simp_rw [heatGradientDensity_const_mul, integral_const_mul]

private theorem iteratedHeatGradientTruncation_const_mul (c : ℝ) (g : Vec d → Vec d)
    (m n : ℕ) (j k l : Fin d) (x : Vec d) :
    iteratedHeatGradientTruncation (fun y => c • g y) m n j k l x =
      c * iteratedHeatGradientTruncation g m n j k l x := by
  unfold iteratedHeatGradientTruncation
  simp_rw [heatGradientSpaceIntegral_const_mul, integral_const_mul]

/-- Real multiples of a heat-selected field have the corresponding selected gradient. -/
theorem IsHeatSelectedFluxGradient.const_mul {g : Vec d → Vec d}
    {G : Fin d → Fin d → Vec d → Vec d} (h : IsHeatSelectedFluxGradient g G) (c : ℝ) :
    IsHeatSelectedFluxGradient (fun y => c • g y) (fun j k x => c • G j k x) := by
  intro j k l R
  obtain ⟨h1, h2, h3, h4⟩ := h j k l R
  refine ⟨fun m n => ?_, fun m n => ?_, ?_, ?_⟩
  · filter_upwards [h1 m n] with x hx
    refine ⟨?_, ?_⟩
    · filter_upwards [hx.1] with t ht
      simpa only [heatGradientDensity_const_mul] using ht.const_mul c
    · simpa only [heatGradientSpaceIntegral_const_mul] using hx.2.const_mul c
  · simpa only [iteratedHeatGradientTruncation_const_mul] using (h2 m n).const_mul c
  · simpa only [Pi.smul_apply, smul_eq_mul] using h3.const_mul c
  · have hlim := ENNReal.Tendsto.const_mul (a := ‖c‖ₑ) h4 (Or.inr enorm_ne_top)
    simp only [mul_zero] at hlim
    convert hlim using 1
    funext mn
    rw [← eLpNorm_const_smul c]
    congr 1
    funext x
    simp only [iteratedHeatGradientTruncation_const_mul, Pi.smul_apply, smul_eq_mul]
    ring

private theorem heatGradientDensity_add (g h : Vec d → Vec d)
    (t : ℝ) (j k l : Fin d) (x y : Vec d) :
    heatGradientDensity (fun y => g y + h y) t j k l x y =
      heatGradientDensity g t j k l x y + heatGradientDensity h t j k l x y := by
  unfold heatGradientDensity
  split_ifs
  · simp only [Pi.add_apply]
    ring
  · ring

private theorem heatGradientSpaceIntegral_add {g h : Vec d → Vec d}
    (t : ℝ) (j k l : Fin d) (x : Vec d)
    (hg : Integrable (fun y => heatGradientDensity g t j k l x y) volume)
    (hh : Integrable (fun y => heatGradientDensity h t j k l x y) volume) :
    heatGradientSpaceIntegral (fun y => g y + h y) t j k l x =
      heatGradientSpaceIntegral g t j k l x + heatGradientSpaceIntegral h t j k l x := by
  unfold heatGradientSpaceIntegral
  simp_rw [heatGradientDensity_add]
  exact integral_add hg hh

/-- The sum of two heat-selected fields has the sum of their selected gradients. -/
theorem IsHeatSelectedFluxGradient.add {g h : Vec d → Vec d}
    {G H : Fin d → Fin d → Vec d → Vec d}
    (hg : IsHeatSelectedFluxGradient g G) (hh : IsHeatSelectedFluxGradient h H) :
    IsHeatSelectedFluxGradient (fun y => g y + h y) (fun j k x => G j k x + H j k x) := by
  intro j k l R
  obtain ⟨hg1, hg2, hg3, hg4⟩ := hg j k l R
  obtain ⟨hh1, hh2, hh3, hh4⟩ := hh j k l R
  have hspace (m n : ℕ) : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (R + 1))),
      (∀ᵐ t ∂(volume.restrict (iteratedHeatTimeWindow m n)),
        heatGradientSpaceIntegral (fun y => g y + h y) t j k l x =
          heatGradientSpaceIntegral g t j k l x + heatGradientSpaceIntegral h t j k l x) ∧
      Integrable (fun t => heatGradientSpaceIntegral g t j k l x)
        (volume.restrict (iteratedHeatTimeWindow m n)) ∧
      Integrable (fun t => heatGradientSpaceIntegral h t j k l x)
        (volume.restrict (iteratedHeatTimeWindow m n)) := by
    filter_upwards [hg1 m n, hh1 m n] with x hx hy
    refine ⟨?_, hx.2, hy.2⟩
    filter_upwards [hx.1, hy.1] with t ht hu
    exact heatGradientSpaceIntegral_add t j k l x ht hu
  have htrunc (m n : ℕ) :
      (fun x => iteratedHeatGradientTruncation (fun y => g y + h y) m n j k l x) =ᵐ[volume.restrict (ball (0 : Vec d) (R + 1))]
      (fun x => iteratedHeatGradientTruncation g m n j k l x +
        iteratedHeatGradientTruncation h m n j k l x) := by
    filter_upwards [hspace m n] with x hx
    unfold iteratedHeatGradientTruncation
    rw [integral_congr_ae hx.1, integral_add hx.2.1 hx.2.2]
  refine ⟨fun m n => ?_, fun m n => ?_, ?_, ?_⟩
  · filter_upwards [hg1 m n, hh1 m n, hspace m n] with x hx hy hz
    refine ⟨?_, ?_⟩
    · filter_upwards [hx.1, hy.1] with t ht hu
      simp_rw [heatGradientDensity_add]
      change Integrable ((fun y => heatGradientDensity g t j k l x y) +
        fun y => heatGradientDensity h t j k l x y) volume
      exact ht.add hu
    · apply (hx.2.add hy.2).congr
      filter_upwards [hz.1] with t ht
      simpa only [Pi.add_apply] using ht.symm
  · apply (memLp_congr_ae (htrunc m n)).mpr
    change MemLp ((fun x => iteratedHeatGradientTruncation g m n j k l x) +
      fun x => iteratedHeatGradientTruncation h m n j k l x) 2 _
    exact (hg2 m n).add (hh2 m n)
  · change MemLp ((fun x => G j k x l) + fun x => H j k x l) 2 _
    exact hg3.add hh3
  · have hlim := hg4.add hh4
    simp only [add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hlim (fun _ => zero_le) (fun mn => ?_)
    have heq : (fun x => iteratedHeatGradientTruncation (fun y => g y + h y)
        mn.1 mn.2 j k l x - (G j k x + H j k x) l) =ᵐ[volume.restrict (ball (0 : Vec d) (R + 1))]
        (fun x => (iteratedHeatGradientTruncation g mn.1 mn.2 j k l x - G j k x l) +
          (iteratedHeatGradientTruncation h mn.1 mn.2 j k l x - H j k x l)) := by
      filter_upwards [htrunc mn.1 mn.2] with x hx
      simp only [Pi.add_apply, hx]
      ring
    rw [eLpNorm_congr_ae heq]
    exact eLpNorm_add_le (by norm_num)

private theorem integrable_heatGradientDensity_const (c : Vec d) {t : ℝ} (ht : 0 < t)
    (j k l : Fin d) (x : Vec d) :
    Integrable (fun y => heatGradientDensity (fun _ => c) t j k l x y) volume := by
  simp_rw [heatGradientDensity_eq_mixedHessian _ t ht]
  exact (((integrable_heatHessian ht j l).comp_sub_left x).const_mul (c k)).sub
    (((integrable_heatHessian ht k l).comp_sub_left x).const_mul (c j))

private theorem heatGradientSpaceIntegral_const (c : Vec d) {t : ℝ} (ht : 0 < t)
    (j k l : Fin d) (x : Vec d) :
    heatGradientSpaceIntegral (fun _ => c) t j k l x = 0 := by
  have hconv (i a : Fin d) (b : ℝ) : heatHessianConv t i a (fun _ => b) x = 0 := by
    have hint : Integrable (fun y : Vec d => coordinateDerivative a (coordinateDerivative i
        (euclideanHeatKernel t)) (x - y) * (0 : ℝ)) volume := by simp
    have heq := heatHessianConv_add_const ht i a x hint b
    simpa [heatHessianConv] using heq
  unfold heatGradientSpaceIntegral
  simp_rw [heatGradientDensity_eq_mixedHessian _ t ht]
  rw [integral_sub (((integrable_heatHessian ht j l).comp_sub_left x).const_mul (c k))
    (((integrable_heatHessian ht k l).comp_sub_left x).const_mul (c j))]
  have heq (i a : Fin d) (b : ℝ) :
      (∫ y : Vec d, b * coordinateDerivative a (coordinateDerivative i
        (euclideanHeatKernel t)) (x - y)) = heatHessianConv t i a (fun _ => b) x := by
    unfold heatHessianConv
    congr 1
    funext y
    ring
  rw [heq, heq, hconv, hconv, sub_zero]

/-- A spatially constant field has zero heat-selected gradient. -/
theorem isHeatSelectedFluxGradient_const (c : Vec d) :
    IsHeatSelectedFluxGradient (fun _ => c) (fun _ _ _ => 0) := by
  intro j k l R
  have hspace (m n : ℕ) (x : Vec d) :
      (fun t => heatGradientSpaceIntegral (fun _ => c) t j k l x) =ᵐ[volume.restrict (iteratedHeatTimeWindow m n)] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact heatGradientSpaceIntegral_const c
      (lt_of_lt_of_le (natCast_succ_inv_pos m) ht.1) j k l x
  have htrunc (m n : ℕ) (x : Vec d) :
      iteratedHeatGradientTruncation (fun _ => c) m n j k l x = 0 := by
    unfold iteratedHeatGradientTruncation
    rw [integral_congr_ae (hspace m n x)]
    exact integral_zero _ _
  refine ⟨fun m n => ?_, fun m n => ?_, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun x => ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact integrable_heatGradientDensity_const c
        (lt_of_lt_of_le (natCast_succ_inv_pos m) ht.1) j k l x
    · exact integrable_zero _ _ _ |>.congr (hspace m n x).symm
  · simpa only [htrunc] using (MemLp.zero' : MemLp (fun _ : Vec d => (0 : ℝ)) 2 _)
  · simp
  · simpa only [htrunc, Pi.zero_apply, sub_zero, eLpNorm_fun_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ × ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

/-- Spatially constant shifts do not affect the heat-selected gradient. -/
theorem IsHeatSelectedFluxGradient.add_const {g : Vec d → Vec d}
    {G : Fin d → Fin d → Vec d → Vec d} (h : IsHeatSelectedFluxGradient g G) (c : Vec d) :
    IsHeatSelectedFluxGradient (fun y => g y + c) G := by
  simpa only [add_zero] using h.add (isHeatSelectedFluxGradient_const c)

/-- The shifted selection is unchanged by almost-everywhere modification of the field. -/
theorem IsHeatSelectedFluxGradient.of_ae_eq_add_const {g h : Vec d → Vec d}
    {G : Fin d → Fin d → Vec d → Vec d} (hg : IsHeatSelectedFluxGradient g G)
    (c : Vec d) (heq : (fun y => g y + c) =ᵐ[volume] h) :
    IsHeatSelectedFluxGradient h G :=
  isHeatSelectedFluxGradient_congr_ae heq (hg.add_const c)

/-- Finite real linear combinations preserve heat selection. -/
theorem isHeatSelectedFluxGradient_finset_sum {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (a : ι → ℝ) (g : ι → Vec d → Vec d)
    (G : ι → Fin d → Fin d → Vec d → Vec d)
    (hG : ∀ i ∈ I, IsHeatSelectedFluxGradient (g i) (G i)) :
    IsHeatSelectedFluxGradient (fun x => ∑ i ∈ I, a i • g i x)
      (fun j k x => ∑ i ∈ I, a i • G i j k x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using (isHeatSelectedFluxGradient_const (0 : Vec d))
  | @insert i I hi ih =>
      have h1 := (hG i (Finset.mem_insert_self _ _)).const_mul (a i)
      have h2 := ih (fun j hj => hG j (Finset.mem_insert_of_mem hj))
      simpa only [Finset.sum_insert hi] using h1.add h2

/-- Finite real linear combinations retain their selection after a constant shift. -/
theorem isHeatSelectedFluxGradient_finset_sum_add_const {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (a : ι → ℝ) (g : ι → Vec d → Vec d)
    (G : ι → Fin d → Fin d → Vec d → Vec d)
    (hG : ∀ i ∈ I, IsHeatSelectedFluxGradient (g i) (G i)) (c : Vec d) :
    IsHeatSelectedFluxGradient (fun x => (∑ i ∈ I, a i • g i x) + c)
      (fun j k x => ∑ i ∈ I, a i • G i j k x) :=
  (isHeatSelectedFluxGradient_finset_sum I a g G hG).add_const c

/-- A constant shift leaves the heat-Hessian window unchanged. -/
theorem HasGaussianMoments.heatHessianWindow_add_const {f : Vec d → ℝ}
    (hf : HasGaussianMoments f) (hfm : Measurable f) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (i j : Fin d) (x : Vec d) (c : ℝ) :
    heatHessianWindow ε₁ ε₂ i j (fun y => f y + c) x =
      heatHessianWindow ε₁ ε₂ i j f x := by
  have hc : HasGaussianMoments (fun _ : Vec d => c) := by
    intro s hs ρ
    refine ⟨|c|, fun x _ => ⟨?_, ?_⟩⟩
    · exact ((integrable_euclideanHeatKernel hs).comp_sub_left x).mul_const |c|
    · rw [integral_mul_const, integral_sub_left_eq_self (euclideanHeatKernel (d := d) s),
        integral_euclideanHeatKernel hs, one_mul]
  have hzero : heatHessianWindow ε₁ ε₂ i j (fun _ => c) x = 0 := by
    unfold heatHessianWindow
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le hε₁ ht.1
    have hint : Integrable (fun y : Vec d => coordinateDerivative j (coordinateDerivative i
        (euclideanHeatKernel t)) (x - y) * (0 : ℝ)) volume := by simp
    have heq := heatHessianConv_add_const ht0 i j x hint c
    simpa [heatHessianConv] using heq
  have h := heatHessianWindow_add_of_moments hf hc hfm measurable_const (ε₂ := ε₂) hε₁ i j x
  change heatHessianWindow ε₁ ε₂ i j (f + fun _ => c) x =
    heatHessianWindow ε₁ ε₂ i j f x
  simpa only [hzero, add_zero] using h

/-- An almost-everywhere representative of a shifted finite combination has the same selection. -/
theorem isHeatSelectedFluxGradient_of_ae_eq_finset_sum_add_const
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ℝ) (g : ι → Vec d → Vec d)
    (G : ι → Fin d → Fin d → Vec d → Vec d)
    (hG : ∀ i ∈ I, IsHeatSelectedFluxGradient (g i) (G i)) (c : Vec d)
    {h : Vec d → Vec d} (heq : (fun x => (∑ i ∈ I, a i • g i x) + c) =ᵐ[volume] h) :
    IsHeatSelectedFluxGradient h (fun j k x => ∑ i ∈ I, a i • G i j k x) :=
  isHeatSelectedFluxGradient_congr_ae heq
    (isHeatSelectedFluxGradient_finset_sum_add_const I a g G hG c)

end QSH
