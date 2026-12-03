import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricOrderedHeatKernelZeroExtensionSmooth

/-!
# Parameter derivatives of the affine heat kernel

The ordered zero-extended heat kernel has the expected parameter derivatives
under the affine change of variables determined by a fixed space-time point.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The derivative of the affine transformation of the parameter. -/
def caloricAffineHeatKernelMap : (Vec d × ℝ) →L[ℝ] (ℝ × Vec d) :=
  (ContinuousLinearMap.snd ℝ (Vec d) ℝ).prod
    (-(ContinuousLinearMap.fst ℝ (Vec d) ℝ))

/-- The joint parameter derivative of the ordered zero-extended heat kernel. -/
theorem hasFDerivAt_heatKernelDerivZeroExtension_affine (l : List (Fin d))
    (p z : Vec d × ℝ)
    (h : (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d) :
    HasFDerivAt (fun p : Vec d × ℝ =>
      heatKernelDerivZeroExtension l (p.2 - z.2, z.1 - p.1))
      ((heatKernelDerivZeroExtensionFDeriv l (p.2 - z.2, z.1 - p.1)).comp
        caloricAffineHeatKernelMap) p := by
  have ha : HasFDerivAt (fun p : Vec d × ℝ => (p.2 - z.2, z.1 - p.1))
      caloricAffineHeatKernelMap p := by
    have htime := (hasFDerivAt_snd : HasFDerivAt Prod.snd
      (ContinuousLinearMap.snd ℝ (Vec d) ℝ) p).sub (hasFDerivAt_const z.2 p)
    have hspace := (hasFDerivAt_const z.1 p).sub (hasFDerivAt_fst : HasFDerivAt Prod.fst
      (ContinuousLinearMap.fst ℝ (Vec d) ℝ) p)
    simpa only [Pi.sub_apply, sub_zero, zero_sub, caloricAffineHeatKernelMap] using
      htime.prodMk hspace
  exact (hasFDerivAt_heatKernelDerivZeroExtension l _ _ h).comp p ha

/-- The time direction yields the sum of second spatial kernel derivatives. -/
theorem fderiv_heatKernelDerivZeroExtension_affine_time (l : List (Fin d))
    (p z : Vec d × ℝ)
    (h : (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d) :
    fderiv ℝ (fun p : Vec d × ℝ =>
      heatKernelDerivZeroExtension l (p.2 - z.2, z.1 - p.1)) p (0, 1) =
      ∑ i : Fin d, heatKernelDerivZeroExtension (l ++ [i, i])
        (p.2 - z.2, z.1 - p.1) := by
  rw [(hasFDerivAt_heatKernelDerivZeroExtension_affine l p z h).fderiv]
  simp only [ContinuousLinearMap.comp_apply, caloricAffineHeatKernelMap,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', neg_apply, neg_zero]
  simp [heatKernelDerivZeroExtensionFDeriv_apply]

/-- The spatial parameter direction introduces a minus sign. -/
theorem fderiv_heatKernelDerivZeroExtension_affine_space (l : List (Fin d))
    (p z : Vec d × ℝ)
    (h : (p.2 - z.2, z.1 - p.1) ∈ heatKernelZeroExtensionDomain d)
    (i : Fin d) :
    fderiv ℝ (fun p : Vec d × ℝ =>
      heatKernelDerivZeroExtension l (p.2 - z.2, z.1 - p.1)) p (PDE.basisVec i, 0) =
      -heatKernelDerivZeroExtension (i :: l) (p.2 - z.2, z.1 - p.1) := by
  rw [(hasFDerivAt_heatKernelDerivZeroExtension_affine l p z h).fderiv]
  change heatKernelDerivZeroExtensionFDeriv l (p.2 - z.2, z.1 - p.1)
    (0, -PDE.basisVec i) = _
  rw [heatKernelDerivZeroExtensionFDeriv_apply, zero_mul, zero_add, Finset.sum_eq_single i]
  · simp [PDE.basisVec_apply]
  · intro j _ hj
    simp [PDE.basisVec_apply, hj]
  · simp

end QSH
