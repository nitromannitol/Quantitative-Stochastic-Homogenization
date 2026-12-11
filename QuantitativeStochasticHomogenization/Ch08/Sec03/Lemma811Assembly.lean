import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTaylorBridge
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialInputs
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialWeak
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitWeakAffineEstimate

/-!
# Lemma 8.11 for every `k`

Armstrong–Kuusi–Mourrat, Section 8.3, Exercise 8.10 and Lemma 8.11 (AKM 19722-19762).

* `caloricPolyUnitEstimate`: the unit-cylinder estimate `caloricPolyUnitEstimate_statement d k`
  (the hint of Exercise 8.10, AKM 19733-19735: "Take p to be the kth (parabolic) order Taylor
  polynomial to w at (0, 0) and use a blow-up argument to show that p is a-caloric. Apply (8.30)
  and Taylor's remainder theorem"). The representative of `w` is the commutator integral
  `v = caloricUnitCommutatorIntegral w`, equal to `w` almost everywhere on `Q_{1/2}`
  (`ae_eq_caloricUnitCommutatorIntegral_cylinder`). It is smooth on the cutoff neighborhood with
  the bounds (8.30) (T4 and the bridge,
  `CaloricTaylor.exists_timeDerivIter_slice_bound_caloricUnitCommutatorIntegral`), and it solves
  the heat equation there (`caloricUnitCommutatorIntegral_caloric`). Its parabolic Taylor
  polynomial (T5, `CaloricTaylor.exists_caloricTaylorPolynomial`) is the polynomial `p`.
* `caloricPolyApproximation_unconditional`: (8.33) for every `k`, as printed, by
  `caloricPolyApproximation_of_unit`.
* `lemma_8_11_unconditional` and `lemma_8_11_zero_unconditional`: Lemma 8.11 for every `k`, by
  `lemma_8_11_of_833` and `lemma_8_11_zero'` (the latter a route deviation, erratum 8.11-α0).

Filled gap (AKM 19733-19735): the hint applies the Taylor polynomial to `w` itself and uses that
`w` is caloric. In the formalization `w` is a weak solution and its smooth representative is
`v`, so the heat equation is needed for `v` pointwise, on the whole cutoff neighborhood where T5
uses it. It follows from the kernel. The derivatives of `v` are the integrals of the derivatives
of the kernel (`iteratedFDeriv_caloricUnitCommutatorIntegral`). Each piece of the kernel is an
ordered spatial derivative `∂_l Φ` of the heat kernel, evaluated at the space-time difference
away from the pole. There `∂ₜ ∂_l Φ = ∑ᵢ ∂_{l i i} Φ` and `∂ᵢ² ∂_l Φ = ∂_{i i l} Φ`, which agree
because at positive times `∂_l Φ` depends only on the number of times each index occurs in `l`
(`heatKernelDeriv_eq_prod`).
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Derivatives of order one and two -/

section Derivatives

private theorem differentiableAt_fderiv_of_contDiffOn' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N : Set E} (hN : IsOpen N) {f : E → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f N) {x : E} (hx : x ∈ N) :
    DifferentiableAt ℝ (fderiv ℝ f) x :=
  ((hf.contDiffAt (hN.mem_nhds hx)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt
    (by simp)

/-- The second derivative applied to `(w, v)` is the derivative of `y ↦ Df(y) v` along `w`. -/
private theorem iteratedFDeriv_two_eq_fderiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (v w : E) :
    iteratedFDeriv ℝ 2 f x ![w, v] = fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
  have hc : HasFDerivAt (fun y => fderiv ℝ f y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hf.hasFDerivAt
  rw [iteratedFDeriv_two_apply, hc.fderiv]
  rfl

/-- `∂ₜF(p) = DF(p)(0, 1)`. -/
private theorem parTimeDeriv_eq_iteratedFDeriv_one (F : Vec d × ℝ → ℝ) (p : Vec d × ℝ) :
    PDE.parTimeDeriv F p = iteratedFDeriv ℝ 1 F p ![((0 : Vec d), (1 : ℝ))] := by
  rw [iteratedFDeriv_one_apply]
  rfl

/-- **The second derivative of a spatial slice**: for `F` smooth on an open set containing
`(x, t)`, `∂ᵢ² F(·, t)(x) = D²F(x, t)((eᵢ, 0), (eᵢ, 0))`. -/
private theorem euclideanCoordSecondDeriv_slice_eq {N : Set (Vec d × ℝ)} (hN : IsOpen N)
    {F : Vec d × ℝ → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F N) {x : Vec d} {t : ℝ} (hp : (x, t) ∈ N)
    (i : Fin d) :
    PDE.euclideanCoordSecondDeriv i i (fun y => F (y, t)) x =
      iteratedFDeriv ℝ 2 F (x, t)
        ![((PDE.basisVec i : Vec d), (0 : ℝ)), ((PDE.basisVec i : Vec d), (0 : ℝ))] := by
  have hS : IsOpen {y : Vec d | (y, t) ∈ N} :=
    hN.preimage (continuous_id.prodMk continuous_const)
  have hι : ∀ y : Vec d, HasFDerivAt (fun y : Vec d => ((y, t) : Vec d × ℝ))
      ((ContinuousLinearMap.id ℝ (Vec d)).prod (0 : Vec d →L[ℝ] ℝ)) y := fun y =>
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)
  have hg : ∀ y ∈ {y : Vec d | (y, t) ∈ N},
      fderiv ℝ (fun y' => F (y', t)) y (PDE.basisVec i) =
        fderiv ℝ F (y, t) ((PDE.basisVec i : Vec d), (0 : ℝ)) := by
    intro y hy
    have hFy : DifferentiableAt ℝ F (y, t) :=
      (hF.contDiffAt (hN.mem_nhds (hy : (y, t) ∈ N))).differentiableAt (by simp)
    have h : HasFDerivAt (fun y' => F (y', t))
        ((fderiv ℝ F (y, t)).comp ((ContinuousLinearMap.id ℝ (Vec d)).prod 0)) y :=
      hFy.hasFDerivAt.comp y (hι y)
    rw [h.fderiv]
    rfl
  have hev : (fun y => fderiv ℝ (fun y' => F (y', t)) y (PDE.basisVec i)) =ᶠ[𝓝 x]
      fun y => fderiv ℝ F (y, t) ((PDE.basisVec i : Vec d), (0 : ℝ)) :=
    Filter.eventually_of_mem (hS.mem_nhds (show x ∈ {y : Vec d | (y, t) ∈ N} from hp)) hg
  have hdF := differentiableAt_fderiv_of_contDiffOn' hN hF hp
  have hc : HasFDerivAt (fun q => fderiv ℝ F q ((PDE.basisVec i : Vec d), (0 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℝ ((PDE.basisVec i : Vec d), (0 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ F) (x, t))) (x, t) := by
    have h := (ContinuousLinearMap.apply ℝ ℝ
      ((PDE.basisVec i : Vec d), (0 : ℝ))).hasFDerivAt.comp (x, t) hdF.hasFDerivAt
    exact h
  have hh : HasFDerivAt (fun y => fderiv ℝ F (y, t) ((PDE.basisVec i : Vec d), (0 : ℝ)))
      (((ContinuousLinearMap.apply ℝ ℝ ((PDE.basisVec i : Vec d), (0 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ F) (x, t))).comp
          ((ContinuousLinearMap.id ℝ (Vec d)).prod (0 : Vec d →L[ℝ] ℝ))) x := by
    have h := hc.comp x (hι x)
    exact h
  unfold PDE.euclideanCoordSecondDeriv PDE.euclideanCoordDeriv
  rw [hev.fderiv_eq, hh.fderiv, iteratedFDeriv_two_apply]
  rfl

end Derivatives

/-! ## The heat equation for the pieces of the kernel -/

section ShiftedKernel

/-- The pieces of the kernel depend only on the number of times each index occurs. -/
private theorem caloricUnitShiftedHeatKernel_perm {l l' : List (Fin d)} (h : l.Perm l')
    (q : Vec d × ℝ) : caloricUnitShiftedHeatKernel l q = caloricUnitShiftedHeatKernel l' q := by
  unfold caloricUnitShiftedHeatKernel heatKernelDerivZeroExtension
  split_ifs with ht
  · rw [heatKernelDeriv_eq_prod ht, heatKernelDeriv_eq_prod ht]
    simp_rw [h.count_eq]
  · rfl

private theorem hasFDerivAt_caloricUnitShiftedHeatKernel (l : List (Fin d)) {q : Vec d × ℝ}
    (hq : q ∈ caloricUnitShiftedDomain d) :
    HasFDerivAt (caloricUnitShiftedHeatKernel l)
      ((heatKernelDerivZeroExtensionFDeriv l (q.2, -q.1)).comp
        ((ContinuousLinearMap.snd ℝ (Vec d) ℝ).prod (-(ContinuousLinearMap.fst ℝ (Vec d) ℝ))))
      q := by
  have hT : HasFDerivAt (fun q : Vec d × ℝ => ((q.2, -q.1) : ℝ × Vec d))
      ((ContinuousLinearMap.snd ℝ (Vec d) ℝ).prod (-(ContinuousLinearMap.fst ℝ (Vec d) ℝ))) q :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst.neg
  exact (hasFDerivAt_heatKernelDerivZeroExtension l q.2 (-q.1) hq).comp q hT

private theorem fderiv_caloricUnitShiftedHeatKernel_time (l : List (Fin d)) {q : Vec d × ℝ}
    (hq : q ∈ caloricUnitShiftedDomain d) :
    fderiv ℝ (caloricUnitShiftedHeatKernel l) q ((0 : Vec d), (1 : ℝ)) =
      ∑ i, caloricUnitShiftedHeatKernel (l ++ [i, i]) q := by
  rw [(hasFDerivAt_caloricUnitShiftedHeatKernel l hq).fderiv, ContinuousLinearMap.comp_apply,
    heatKernelDerivZeroExtensionFDeriv_apply]
  simp [caloricUnitShiftedHeatKernel]

private theorem fderiv_caloricUnitShiftedHeatKernel_space (l : List (Fin d)) {q : Vec d × ℝ}
    (hq : q ∈ caloricUnitShiftedDomain d) (i : Fin d) :
    fderiv ℝ (caloricUnitShiftedHeatKernel l) q ((PDE.basisVec i : Vec d), (0 : ℝ)) =
      -caloricUnitShiftedHeatKernel (i :: l) q := by
  rw [(hasFDerivAt_caloricUnitShiftedHeatKernel l hq).fderiv, ContinuousLinearMap.comp_apply,
    heatKernelDerivZeroExtensionFDeriv_apply]
  simp [caloricUnitShiftedHeatKernel, PDE.basisVec, Pi.single_apply]

/-- **Each piece of the kernel solves the heat equation away from the pole**:
`D(∂_l Φ)(q)(0, 1) = ∑ᵢ D²(∂_l Φ)(q)((eᵢ, 0), (eᵢ, 0))`. -/
private theorem caloricUnitShiftedHeatKernel_heat (l : List (Fin d)) {q : Vec d × ℝ}
    (hq : q ∈ caloricUnitShiftedDomain d) :
    iteratedFDeriv ℝ 1 (caloricUnitShiftedHeatKernel l) q ![((0 : Vec d), (1 : ℝ))] =
      ∑ i, iteratedFDeriv ℝ 2 (caloricUnitShiftedHeatKernel l) q
        ![((PDE.basisVec i : Vec d), (0 : ℝ)), ((PDE.basisVec i : Vec d), (0 : ℝ))] := by
  have hD := isOpen_caloricUnitShiftedDomain (d := d)
  rw [iteratedFDeriv_one_apply, Matrix.cons_val_zero,
    fderiv_caloricUnitShiftedHeatKernel_time l hq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_eq_fderiv_apply (differentiableAt_fderiv_of_contDiffOn' hD
    (contDiffOn_caloricUnitShiftedHeatKernel l) hq)]
  have hev : (fun y => fderiv ℝ (caloricUnitShiftedHeatKernel l) y
      ((PDE.basisVec i : Vec d), (0 : ℝ))) =ᶠ[𝓝 q]
      fun y => -caloricUnitShiftedHeatKernel (i :: l) y :=
    Filter.eventually_of_mem (hD.mem_nhds hq) fun y hy =>
      fderiv_caloricUnitShiftedHeatKernel_space l hy i
  have hneg : HasFDerivAt (fun y => -caloricUnitShiftedHeatKernel (i :: l) y)
      (-((heatKernelDerivZeroExtensionFDeriv (i :: l) (q.2, -q.1)).comp
        ((ContinuousLinearMap.snd ℝ (Vec d) ℝ).prod (-(ContinuousLinearMap.fst ℝ (Vec d) ℝ)))))
      q := (hasFDerivAt_caloricUnitShiftedHeatKernel (i :: l) hq).neg
  rw [hev.fderiv_eq, hneg.fderiv, neg_apply,
    ← (hasFDerivAt_caloricUnitShiftedHeatKernel (i :: l) hq).fderiv,
    fderiv_caloricUnitShiftedHeatKernel_space (i :: l) hq i, neg_neg]
  exact caloricUnitShiftedHeatKernel_perm (List.perm_append_comm (l₁ := l) (l₂ := [i, i])) q

/-- A nonzero coefficient keeps the difference away from the pole (as in
`CaloricUnitHigherDerivative`). -/
private theorem sub_mem_caloricUnitShiftedDomain {p z : Vec d × ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) {j : Option (Fin d)}
    (hj : caloricUnitCommutatorCoeff z j ≠ 0) : p - z ∈ caloricUnitShiftedDomain d := by
  have h : (p - z).2 < 0 ∨ 1 / 4 ≤ (p - z).2 ∨ 1 / 16 ≤ euclideanNorm (-(p - z).1) := by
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
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (lt_of_lt_of_le (by norm_num) h)
  · exact Or.inr (Or.inr (lt_of_lt_of_le (by norm_num) h))

/-- **The commutator kernel solves the heat equation in its parameter** on the cutoff
neighborhood, for every integration point. -/
private theorem caloricUnitCommutatorKernel_heat {p : Vec d × ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) (z : Vec d × ℝ) :
    iteratedFDeriv ℝ 1 (fun q => caloricUnitCommutatorKernel q z) p ![((0 : Vec d), (1 : ℝ))] =
      ∑ i, iteratedFDeriv ℝ 2 (fun q => caloricUnitCommutatorKernel q z) p
        ![((PDE.basisVec i : Vec d), (0 : ℝ)), ((PDE.basisVec i : Vec d), (0 : ℝ))] := by
  simp only [iteratedFDeriv_caloricUnitCommutatorKernel_eq _ hp z,
    sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  by_cases hj : caloricUnitCommutatorCoeff z j = 0
  · rw [hj, zero_mul, zero_mul]
  · rw [caloricUnitShiftedHeatKernel_heat _ (sub_mem_caloricUnitShiftedDomain hp hj)]

end ShiftedKernel

/-! ## The heat equation for the commutator integral -/

section Integral

private theorem integrable_smul_iteratedFDeriv_caloricUnitCommutatorKernel
    {w : Vec d × ℝ → ℝ} (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) (n : ℕ)
    {p : Vec d × ℝ} (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    Integrable (fun z => w z • iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p)
      (volume.restrict (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_caloricUnitCommutatorKernel_le d n
  refine (hw.norm.const_mul C).mono' (hw.aestronglyMeasurable.smul
    (stronglyMeasurable_iteratedFDeriv_caloricUnitCommutatorKernel n hp).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
    measurableSet_Ioc)] with z hz
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC p hp z hz) (norm_nonneg _)

private theorem integrable_iteratedFDeriv_caloricUnitCommutatorKernel_apply
    {w : Vec d × ℝ → ℝ} (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) (n : ℕ)
    {p : Vec d × ℝ} (hp : p ∈ caloricUnitCutoffNeighborhood d) (m : Fin n → Vec d × ℝ) :
    Integrable (fun z => w z * iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p m)
      (volume.restrict (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Vec d × ℝ) ℝ m).integrable_comp
    (integrable_smul_iteratedFDeriv_caloricUnitCommutatorKernel hw n hp)

private theorem iteratedFDeriv_caloricUnitCommutatorIntegral_apply
    {w : Vec d × ℝ → ℝ} (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) (n : ℕ)
    {p : Vec d × ℝ} (hp : p ∈ caloricUnitCutoffNeighborhood d) (m : Fin n → Vec d × ℝ) :
    iteratedFDeriv ℝ n (caloricUnitCommutatorIntegral w) p m =
      ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        w z * iteratedFDeriv ℝ n (fun q => caloricUnitCommutatorKernel q z) p m := by
  rw [iteratedFDeriv_caloricUnitCommutatorIntegral hw n hp,
    ContinuousMultilinearMap.integral_apply
      (integrable_smul_iteratedFDeriv_caloricUnitCommutatorKernel hw n hp)]
  rfl

/-- **The commutator integral solves the heat equation on the cutoff neighborhood** (filled
gap, see the module docstring): `∂ₜv = ∑ᵢ ∂ᵢ²v` there, for every datum integrable on `Q_1`. -/
theorem caloricUnitCommutatorIntegral_caloric {w : Vec d × ℝ → ℝ}
    (hw : IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) {p : Vec d × ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) :
    PDE.parTimeDeriv (caloricUnitCommutatorIntegral w) p =
      ∑ i, PDE.euclideanCoordSecondDeriv i i
        (fun y => caloricUnitCommutatorIntegral w (y, p.2)) p.1 := by
  obtain ⟨x, t⟩ := p
  have hN := isOpen_caloricUnitCutoffNeighborhood d
  have hv := contDiffOn_infty_caloricUnitCommutatorIntegral (d := d) hw
  have hR : ∀ i : Fin d, PDE.euclideanCoordSecondDeriv i i
      (fun y => caloricUnitCommutatorIntegral w (y, t)) x =
      ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        w z * iteratedFDeriv ℝ 2 (fun q => caloricUnitCommutatorKernel q z) (x, t)
          ![((PDE.basisVec i : Vec d), (0 : ℝ)), ((PDE.basisVec i : Vec d), (0 : ℝ))] :=
    fun i => (euclideanCoordSecondDeriv_slice_eq hN hv hp i).trans
      (iteratedFDeriv_caloricUnitCommutatorIntegral_apply hw 2 hp _)
  show PDE.parTimeDeriv (caloricUnitCommutatorIntegral w) (x, t) =
    ∑ i, PDE.euclideanCoordSecondDeriv i i (fun y => caloricUnitCommutatorIntegral w (y, t)) x
  rw [parTimeDeriv_eq_iteratedFDeriv_one,
    iteratedFDeriv_caloricUnitCommutatorIntegral_apply hw 1 hp,
    Finset.sum_congr rfl fun i _ => hR i, ← integral_finsetSum _ fun i _ =>
      integrable_iteratedFDeriv_caloricUnitCommutatorKernel_apply hw 2 hp _]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [caloricUnitCommutatorKernel_heat hp z, Finset.mul_sum]

end Integral

/-! ## The unit-cylinder estimate and Lemma 8.11 -/

section Assembly

/-- **(8.33) on the unit cylinder for the heat equation, every `k`**
(`caloricPolyUnitEstimate_statement`; Exercise 8.10, AKM 19722-19735). The commutator integral
`v` of `w` equals `w` almost everywhere on `Q_{1/2}`, is smooth on the cutoff neighborhood with
the bounds (8.30) (T4 and the bridge), and solves the heat equation there
(`caloricUnitCommutatorIntegral_caloric`). Its parabolic Taylor polynomial of order `k` (T5) is
a caloric polynomial of parabolic degree at most `k` with remainder `(k + 2) M s^{k+1}`,
`M = C ∫_{Q_1} |w|`. -/
theorem caloricPolyUnitEstimate (d k : ℕ) : caloricPolyUnitEstimate_statement d k := by
  obtain ⟨C, hC, hT⟩ :=
    CaloricTaylor.exists_timeDerivIter_slice_bound_caloricUnitCommutatorIntegral d k
  refine ⟨((k : ℝ) + 2) * C, by positivity, fun w hw => ?_⟩
  have hi : IntegrableOn w.toFun (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    have h := integrableOn_parH1_ball_time_slab (a := (-1 : ℝ)) (b := 0) w
    have hsubI : Ioc (-1 : ℝ) 0 ⊆ Icc (-1 : ℝ) 0 := fun _ hs => ⟨hs.1.le, hs.2⟩
    rwa [inter_eq_left.mpr hsubI] at h
  obtain ⟨hv, hM⟩ := hT w.toFun hi
  obtain ⟨P, hdeg, hPcal, hrem⟩ := CaloricTaylor.exists_caloricTaylorPolynomial hv
    (fun z hz => caloricUnitCommutatorIntegral_caloric hi hz) hM
  refine ⟨evalSpaceTime P, ⟨⟨P, ?_, fun z => rfl⟩, fun z => ?_⟩, ?_⟩
  · have hf : (fun i : Option (Fin d) => i.elim
        (MvPolynomial.X none ^ 2 : MvPolynomial (Option (Fin d)) ℝ)
        fun j => MvPolynomial.X (some j)) = parabolicSubstitution d := by
      funext i
      cases i <;> rfl
    unfold parabolicDegree
    rw [← hf]
    exact hdeg
  · unfold caloricResidual
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    exact sub_eq_zero.mpr (hPcal z)
  · intro s hs hs₁
    have hsq : s ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith
    have hsub : ball (0 : Vec d) s ×ˢ Ioc (-(s ^ 2)) 0 ⊆
        ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4 : ℝ)) 0 := fun z hz =>
      ⟨ball_subset_ball_of_le hs₁ hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
    have heq := (ae_eq_caloricUnitCommutatorIntegral_cylinder w hw).filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [heq, ae_restrict_mem ((measurableSet_ball_zero (d := d) s).prod
      measurableSet_Ioc)] with z hz hzs
    rw [hz]
    calc _ ≤ ((k : ℝ) + 2) * (C * ∫ x in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w.toFun x|) *
          s ^ (k + 1) := hrem s hs hs₁ z hzs
      _ = _ := by ring

/-- **(8.33) for every `k`, as printed** (`caloricPolyApproximation_statement`, AKM 19725-19735),
for a constant symmetric matrix with `1 ≤ A ≤ Λ`. -/
theorem caloricPolyApproximation_unconditional {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    caloricPolyApproximation_statement d Λ k :=
  caloricPolyApproximation_of_unit hΛ (caloricPolyUnitEstimate d k)

/-- **Lemma 8.11 for every `k` and every `α > 0`** (AKM 19740-19762), without hypotheses:
`lemma_8_11_of_833` with (8.33) from `caloricPolyApproximation_unconditional`. -/
theorem lemma_8_11_unconditional {Λ : ℝ} (hΛ : 1 ≤ Λ) (α : ℝ) (k : ℕ) :
    lemma_8_11_statement d Λ α k :=
  lemma_8_11_of_833 (caloricPolyApproximation_unconditional hΛ k) α

/-- **Lemma 8.11 for every `k` with `α = 0`** (`K ≥ 1`), without hypotheses.
ROUTE DEVIATION (erratum 8.11-α0): by `lemma_8_11_zero'`, the improvement step at the fixed
`θ = ¼` (DEVIATIONS row "Lemma 8.11 at `α = 0`"); the statement is the printed one. -/
theorem lemma_8_11_zero_unconditional {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    lemma_8_11_zero_statement d Λ k :=
  lemma_8_11_zero' (caloricPolyApproximation_unconditional hΛ k)

end Assembly

end QSH
