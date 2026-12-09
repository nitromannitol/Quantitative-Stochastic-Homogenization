import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitHigherDerivative
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorCylinderIdentification

/-!
# The unit caloric commutator representative is caloric pointwise

Armstrong–Kuusi–Mourrat, Lemma 8.11 and the interior regularity (8.30), at unit scale for the
heat equation. The book takes caloric functions to be smooth classical solutions; here this is a
filled gap for the representative `v = caloricUnitCommutatorIntegral w` of a caloric `w` on
`Q_1`: `∂ₜ v = Δ v` at every point of the cutoff neighborhood `B_{9/16} × (-5/16, 1/16)`, which
contains the open cylinder `B_{1/2} × (-1/4, 0)`, and `v = w` almost everywhere on `Q_{1/2}`
(`ae_eq_caloricUnitCommutatorIntegral_cylinder`).

* The ordered heat-kernel derivatives are caloric away from the pole: the time derivative of
  `∂_l Φ` is `∑ᵢ ∂_{l i i} Φ`, the spatial ones are `∂_{i l} Φ`, and an ordered derivative only
  depends on how often each direction occurs.
* The commutator kernel is a sum of cutoff coefficients times these pieces at the space-time
  difference; a nonzero coefficient keeps the difference away from the pole, so the kernel is
  caloric in the parameter on the cutoff neighborhood.
* The first and second derivatives pass through the integral
  (`iteratedFDeriv_caloricUnitCommutatorIntegral`).
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Derivatives as values of iterated derivatives -/

/-- The time derivative is the first iterated derivative in the time direction. -/
theorem parTimeDeriv_eq_iteratedFDeriv_one (F : Vec d × ℝ → ℝ) (z : Vec d × ℝ) :
    PDE.parTimeDeriv F z = iteratedFDeriv ℝ 1 F z (fun _ => ((0 : Vec d), (1 : ℝ))) := by
  rw [iteratedFDeriv_one_apply]
  rfl

/-- A pure second spatial derivative of a time slice is the second iterated derivative in that
spatial direction, at a point of an open set where the function is smooth. -/
theorem euclideanCoordSecondDeriv_slice_eq_iteratedFDeriv_two {F : Vec d × ℝ → ℝ}
    {U : Set (Vec d × ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {z : Vec d × ℝ}
    (hz : z ∈ U) (i : Fin d) :
    PDE.euclideanCoordSecondDeriv i i (fun y => F (y, z.2)) z.1 =
      iteratedFDeriv ℝ 2 F z (fun _ => (PDE.basisVec i, (0 : ℝ))) := by
  rcases z with ⟨x, t⟩
  rw [iteratedFDeriv_two_apply]
  set L : Vec d →L[ℝ] Vec d × ℝ := (ContinuousLinearMap.id ℝ (Vec d)).prod 0 with hL
  have hι : ∀ y : Vec d, HasFDerivAt (fun y : Vec d => ((y, t) : Vec d × ℝ)) L y := fun y =>
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
  have hFd : ∀ y : Vec d, (y, t) ∈ U → HasFDerivAt F (fderiv ℝ F (y, t)) (y, t) := fun y hy =>
    ((hF.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hmem : {y : Vec d | (y, t) ∈ U} ∈ 𝓝 x :=
    (hU.preimage (by fun_prop : Continuous fun y : Vec d => ((y, t) : Vec d × ℝ))).mem_nhds hz
  have hev : PDE.euclideanCoordDeriv i (fun y => F (y, t)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ F (y, t) (PDE.basisVec i, 0) := by
    filter_upwards [hmem] with y hy
    have h := (hFd y hy).comp y (hι y)
    show fderiv ℝ (F ∘ fun y : Vec d => ((y, t) : Vec d × ℝ)) y (PDE.basisVec i) = _
    rw [h.fderiv]
    simp [hL]
  show fderiv ℝ (PDE.euclideanCoordDeriv i (fun y => F (y, t))) x (PDE.basisVec i) = _
  rw [hev.fderiv_eq]
  have hF2 : DifferentiableAt ℝ (fderiv ℝ F) (x, t) :=
    ((hF.contDiffAt (hU.mem_nhds hz)).fderiv_right (m := 1) (by simp)).differentiableAt
      (by simp)
  have h1 := hF2.hasFDerivAt.comp x (hι x)
  have h2 := h1.clm_apply (hasFDerivAt_const ((PDE.basisVec i, (0 : ℝ)) : Vec d × ℝ) x)
  have h3 : HasFDerivAt (fun y : Vec d => fderiv ℝ F (y, t) (PDE.basisVec i, 0)) _ x := h2
  rw [h3.fderiv]
  simp [hL]

/-! ## The ordered heat-kernel derivatives are caloric away from the pole -/

/-- An ordered heat-kernel derivative only depends on how often each direction occurs. -/
theorem heatKernelDerivZeroExtension_cons_cons (l : List (Fin d)) (i : Fin d)
    (p : ℝ × Vec d) :
    heatKernelDerivZeroExtension (i :: i :: l) p =
      heatKernelDerivZeroExtension (l ++ [i, i]) p := by
  rcases le_or_gt p.1 0 with hp | hp
  · rw [heatKernelDerivZeroExtension_of_nonpos _ _ hp,
      heatKernelDerivZeroExtension_of_nonpos _ _ hp]
  · rw [heatKernelDerivZeroExtension_of_pos _ _ hp, heatKernelDerivZeroExtension_of_pos _ _ hp,
      heatKernelDeriv_eq_prod hp, heatKernelDeriv_eq_prod hp]
    have hperm : (i :: i :: l).Perm (l ++ [i, i]) :=
      (List.perm_append_comm (l₁ := [i, i]) (l₂ := l) :)
    simp only [hperm.count_eq]

/-- The spatial derivative of `y ↦ ∂_l Φ(t, -y)` in the direction `eᵢ` is `-∂_{i l} Φ(t, -y)`,
away from the pole. -/
theorem fderiv_heatKernelDerivZeroExtension_neg_apply (l : List (Fin d)) {t : ℝ} {y : Vec d}
    (h : 0 < t ∨ t < 0 ∨ 0 < euclideanNorm (-y)) (i : Fin d) :
    fderiv ℝ (fun x : Vec d => heatKernelDerivZeroExtension l (t, -x)) y (PDE.basisVec i) =
      -heatKernelDerivZeroExtension (i :: l) (t, -y) := by
  have hσ : HasFDerivAt (fun x : Vec d => ((t, -x) : ℝ × Vec d))
      ((0 : Vec d →L[ℝ] ℝ).prod (-ContinuousLinearMap.id ℝ (Vec d))) y :=
    (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y).neg
  have h2 := (hasFDerivAt_heatKernelDerivZeroExtension l t (-y) h).comp y hσ
  show fderiv ℝ (heatKernelDerivZeroExtension l ∘ fun x : Vec d => ((t, -x) : ℝ × Vec d)) y
    (PDE.basisVec i) = _
  rw [h2.fderiv]
  simp [heatKernelDerivZeroExtensionFDeriv_apply, PDE.basisVec, Pi.single_apply]

private theorem euclideanCoordSecondDeriv_heatKernelDerivZeroExtension_neg (l : List (Fin d))
    {x : Vec d} {t : ℝ} (h : (x, t) ∈ caloricUnitShiftedDomain d) (i : Fin d) :
    PDE.euclideanCoordSecondDeriv i i (fun y : Vec d => heatKernelDerivZeroExtension l (t, -y))
      x = heatKernelDerivZeroExtension (i :: i :: l) (t, -x) := by
  have hmem : {y : Vec d | (y, t) ∈ caloricUnitShiftedDomain d} ∈ 𝓝 x :=
    (isOpen_caloricUnitShiftedDomain.preimage
      (by fun_prop : Continuous fun y : Vec d => ((y, t) : Vec d × ℝ))).mem_nhds h
  have hev : PDE.euclideanCoordDeriv i (fun y : Vec d => heatKernelDerivZeroExtension l (t, -y))
      =ᶠ[𝓝 x] fun y => -heatKernelDerivZeroExtension (i :: l) (t, -y) := by
    filter_upwards [hmem] with y hy
    exact fderiv_heatKernelDerivZeroExtension_neg_apply l hy i
  show fderiv ℝ (PDE.euclideanCoordDeriv i _) x (PDE.basisVec i) = _
  rw [hev.fderiv_eq, fderiv_fun_neg, neg_apply,
    fderiv_heatKernelDerivZeroExtension_neg_apply (i :: l) h i, neg_neg]

private theorem parTimeDeriv_caloricUnitShiftedHeatKernel (l : List (Fin d)) {x : Vec d}
    {t : ℝ} (h : (x, t) ∈ caloricUnitShiftedDomain d) :
    PDE.parTimeDeriv (caloricUnitShiftedHeatKernel l) (x, t) =
      ∑ i : Fin d, heatKernelDerivZeroExtension (l ++ [i, i]) (t, -x) := by
  have hσ : HasFDerivAt (fun q : Vec d × ℝ => ((q.2, -q.1) : ℝ × Vec d))
      ((ContinuousLinearMap.snd ℝ (Vec d) ℝ).prod (-ContinuousLinearMap.fst ℝ (Vec d) ℝ))
      (x, t) :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst.neg
  have h2 := (hasFDerivAt_heatKernelDerivZeroExtension l t (-x) h).comp (x, t) hσ
  show fderiv ℝ (heatKernelDerivZeroExtension l ∘
    fun q : Vec d × ℝ => ((q.2, -q.1) : ℝ × Vec d)) (x, t) (0, 1) = _
  rw [h2.fderiv]
  simp [heatKernelDerivZeroExtensionFDeriv_apply]

/-- The shifted ordered heat-kernel derivatives are caloric on their smoothness domain. -/
theorem caloricUnitShiftedHeatKernel_caloric (l : List (Fin d)) {q : Vec d × ℝ}
    (hq : q ∈ caloricUnitShiftedDomain d) :
    iteratedFDeriv ℝ 1 (caloricUnitShiftedHeatKernel l) q (fun _ => ((0 : Vec d), (1 : ℝ))) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 (caloricUnitShiftedHeatKernel l) q
        (fun _ => (PDE.basisVec i, (0 : ℝ))) := by
  rcases q with ⟨x, t⟩
  rw [← parTimeDeriv_eq_iteratedFDeriv_one, parTimeDeriv_caloricUnitShiftedHeatKernel l hq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← euclideanCoordSecondDeriv_slice_eq_iteratedFDeriv_two isOpen_caloricUnitShiftedDomain
    (contDiffOn_caloricUnitShiftedHeatKernel l) hq i, ← heatKernelDerivZeroExtension_cons_cons]
  exact (euclideanCoordSecondDeriv_heatKernelDerivZeroExtension_neg l hq i).symm

/-! ## The commutator kernel and the representative -/

/-- A nonzero cutoff coefficient keeps the space-time difference away from the pole. -/
private theorem sub_mem_caloricUnitShiftedDomain_of_coeff_ne_zero {p z : Vec d × ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) {j : Option (Fin d)}
    (hj : caloricUnitCommutatorCoeff z j ≠ 0) : p - z ∈ caloricUnitShiftedDomain d := by
  have hgood : (p - z).2 < 0 ∨ 1 / 4 ≤ (p - z).2 ∨ 1 / 16 ≤ euclideanNorm (-(p - z).1) := by
    simp only [Prod.fst_sub, Prod.snd_sub, neg_sub]
    by_cases hz : z.1 ∈ ball 0 (5 / 8)
    · have hd (i : Fin d) : PDE.euclideanCoordDeriv i caloricUnitSpatialCutoff z.1 = 0 := by
        simpa only [PDE.euclideanCoordDeriv, coordinateDerivative, PDE.basisVec, unitVector] using
          coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i hz
      have hl : PDE.euclideanCoordLaplacian caloricUnitSpatialCutoff z.1 = 0 := by
        unfold PDE.euclideanCoordLaplacian PDE.euclideanCoordSecondDeriv
        apply Finset.sum_eq_zero
        intro i _
        change coordinateDerivative i (coordinateDerivative i caloricUnitSpatialCutoff) z.1 = 0
        exact coordinateDerivative_coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i i hz
      cases j with
      | none =>
        have ht : deriv caloricUnitTimeCutoff z.2 ≠ 0 := by
          intro h0
          apply hj
          simp only [caloricUnitCommutatorCoeff, h0, hl, mul_zero, add_zero]
        by_cases hs : z.2 ≤ p.2
        · exact Or.inr (Or.inl (caloricUnitCutoffNeighborhood_time_derivative_gap hp hs ht))
        · exact Or.inl (sub_neg.mpr (lt_of_not_ge hs))
      | some i =>
        exact (hj (by simp only [caloricUnitCommutatorCoeff, hd, mul_zero])).elim
    · exact Or.inr (Or.inr (caloricUnitCutoffNeighborhood_spatial_gap hp hz))
  rcases hgood with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (lt_of_lt_of_le (by norm_num) h)
  · exact Or.inr (Or.inr (lt_of_lt_of_le (by norm_num) h))

/-- The commutator kernel is caloric in the parameter on the cutoff neighborhood, for every
value of the integration variable. -/
theorem caloricUnitCommutatorKernel_caloric {p : Vec d × ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) (z : Vec d × ℝ) :
    iteratedFDeriv ℝ 1 (fun q => caloricUnitCommutatorKernel q z) p
        (fun _ => ((0 : Vec d), (1 : ℝ))) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 (fun q => caloricUnitCommutatorKernel q z) p
        (fun _ => (PDE.basisVec i, (0 : ℝ))) := by
  simp only [iteratedFDeriv_caloricUnitCommutatorKernel_eq _ hp z,
    sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  by_cases hj : caloricUnitCommutatorCoeff z j = 0
  · rw [hj, zero_mul, zero_mul]
  · rw [caloricUnitShiftedHeatKernel_caloric _
      (sub_mem_caloricUnitShiftedDomain_of_coeff_ne_zero hp hj)]

/-- **The representative is caloric pointwise** (the filled gap of (8.30) used by (8.33)): for an
integrable datum `w` on `Q_1`, `v = caloricUnitCommutatorIntegral w` satisfies `∂ₜ v = Δ v` at
every point of the cutoff neighborhood `B_{9/16} × (-5/16, 1/16)`. -/
theorem caloricUnitCommutatorIntegral_caloric {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) {p : Vec d × ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    PDE.parTimeDeriv (caloricUnitCommutatorIntegral w) p =
      ∑ i : Fin d, PDE.euclideanCoordSecondDeriv i i
        (fun y => caloricUnitCommutatorIntegral w (y, p.2)) p.1 := by
  have hv := contDiffOn_infty_caloricUnitCommutatorIntegral hw
  have happ : ∀ (n : ℕ) (m : Fin n → Vec d × ℝ),
      iteratedFDeriv ℝ n (caloricUnitCommutatorIntegral w) p m =
        ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
          w z * iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p m := by
    intro n m
    rw [iteratedFDeriv_caloricUnitCommutatorIntegral hw n hp]
    rw [ContinuousMultilinearMap.integral_apply
      (integrableOn_smul_iteratedFDeriv_caloricUnitCommutatorKernel hw n hp)]
    simp only [smul_apply, smul_eq_mul]
  have hint : ∀ (n : ℕ) (m : Fin n → Vec d × ℝ),
      Integrable (fun z => w z * iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p m)
        (volume.restrict (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) := by
    intro n m
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Vec d × ℝ) ℝ m).integrable_comp
      (integrableOn_smul_iteratedFDeriv_caloricUnitCommutatorKernel hw n hp)
    simpa only [Function.comp_def, ContinuousMultilinearMap.apply_apply,
      smul_apply, smul_eq_mul] using h
  rw [parTimeDeriv_eq_iteratedFDeriv_one, Finset.sum_congr rfl fun i _ =>
    euclideanCoordSecondDeriv_slice_eq_iteratedFDeriv_two
      (isOpen_caloricUnitCutoffNeighborhood d) hv hp i]
  simp only [happ]
  rw [← integral_finsetSum _ fun i _ => hint 2 _]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [← Finset.mul_sum]
  rw [caloricUnitCommutatorKernel_caloric hp z]

/-- **Lemma 8.11, the unit caloric representative.** For a weak solution `w` of the heat
equation on `Q_1`, the representative `v = caloricUnitCommutatorIntegral w` satisfies
`∂ₜ v = Δ v` at every point of the open cylinder `B_{1/2} × (-1/4, 0)` (indeed of the cutoff
neighborhood), and `v = w` almost everywhere on `Q_{1/2}`. -/
theorem caloricUnitCommutatorIntegral_caloric_of_weakSolution
    (w : PDE.ParH1Function (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
    (hw : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d))
      (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) w) :
    (∀ p ∈ ball (0 : Vec d) (1 / 2) ×ˢ Ioo (-(1 / 4 : ℝ)) 0,
      PDE.parTimeDeriv (caloricUnitCommutatorIntegral w.toFun) p =
        ∑ i : Fin d, PDE.euclideanCoordSecondDeriv i i
          (fun y => caloricUnitCommutatorIntegral w.toFun (y, p.2)) p.1) ∧
    ∀ᵐ p ∂(volume.restrict (ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4 : ℝ)) 0)),
      w.toFun p = caloricUnitCommutatorIntegral w.toFun p := by
  have hw₁ : IntegrableOn w.toFun (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    have h := integrableOn_parH1_ball_time_slab (a := (-1 : ℝ)) (b := 0) w
    have hsubI : Ioc (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 0 := fun _ hs => ⟨hs.1.le, hs.2⟩
    rwa [inter_eq_left.mpr hsubI] at h
  refine ⟨fun p hp => caloricUnitCommutatorIntegral_caloric hw₁
    (mem_caloricUnitCutoffNeighborhood hp.1 ⟨hp.2.1.le, hp.2.2.le⟩),
    ae_eq_caloricUnitCommutatorIntegral_cylinder w hw⟩

end QSH
