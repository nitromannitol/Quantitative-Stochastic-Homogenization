import QuantitativeStochasticHomogenization.Ch05.Sec05.GaussianTailKernel

/-!
# Theorem 5.32: the potential of a field with Gaussian tails

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32, (5.139) for `F_m` (AKM 15125-15137). Filled gap: (AKM 15134-15137) the
arguments apply to `F_m` with Gaussian tails. The potential `u = u^ā_F` of
`WhiteNoise.constantCoefficientPotential` is, for `F` with Gaussian tails, the sum
`Σᵢ ∫ ∂ᵢΓ_ā(y) Fᵢ(x - y) dy` (`constantCoefficientPotential_eq_sum_kernelConv`); hence it is
smooth and `∂ₖ u_F = u_{∂ₖ F}`, as the external library proves for `F ∈ C_c^∞`.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ} {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

/-- `|∂ᵢΓ_ā(z)| ≤ C |z|^{1-d}`. -/
theorem isRieszBounded_greenGradientKernel (i : Fin d) :
    IsRieszBounded (WhiteNoise.greenGradientKernel a i) := by
  have hK := WhiteNoise.isHomogeneousKernel_greenGradientKernel hd hsym ha i
  obtain ⟨C, hC, hb⟩ := WhiteNoise.exists_abs_le_rpow_of_homogeneous hK.1.continuousOn hK.2
  refine ⟨(measurable_of_continuousOn_compl_singleton 0 hK.1.continuousOn).aestronglyMeasurable,
    C, hC, Eventually.of_forall fun z => ?_⟩
  by_cases hz : z = 0
  · have h0 : WhiteNoise.greenGradientKernel a i 0 = 0 := by
      simp [WhiteNoise.greenGradientKernel, PDE.newtonKernelMat, PDE.matVecMul]
    rw [hz, h0, abs_zero]
    exact mul_nonneg hC (PDE.rieszKernelOne_nonneg _)
  · exact hb z hz

/-- **The potential as a sum of convolutions**: `u_F(x) = Σᵢ ∫ ∂ᵢΓ_ā(y) Fᵢ(x - y) dy`. -/
theorem constantCoefficientPotential_eq_sum_kernelConv {F : Vec d → Vec d}
    (hF : HasGaussianTail F) :
    WhiteNoise.constantCoefficientPotential a F =
      fun x => ∑ i, kernelConv (WhiteNoise.greenGradientKernel a i) (fun y => F y i) x := by
  funext x
  unfold WhiteNoise.constantCoefficientPotential PDE.newtonPotentialMat
  have h := integral_sub_left_eq_self
    (fun y => PDE.vecDot (PDE.newtonKernelMat a (x - y)) (F y)) (volume : Measure (Vec d)) x
  simp only [sub_sub_cancel] at h
  simp only [kernelConv]
  rw [← h, ← integral_finsetSum _ fun i _ => integrable_kernel_mul_sub hd
    (isRieszBounded_greenGradientKernel hd hsym ha i) (hF i) x]
  rfl

/-- **The potential of a field with Gaussian tails is smooth.** -/
theorem contDiff_constantCoefficientPotential_of_hasGaussianTail {F : Vec d → Vec d}
    (hF : HasGaussianTail F) :
    ContDiff ℝ ∞ (WhiteNoise.constantCoefficientPotential a F) := by
  rw [constantCoefficientPotential_eq_sum_kernelConv hd hsym ha hF]
  exact ContDiff.sum fun i _ =>
    contDiff_kernelConv hd (isRieszBounded_greenGradientKernel hd hsym ha i) (hF i)

/-- **`∂ₖ u_F = u_{∂ₖ F}`** for `F` with Gaussian tails. -/
theorem coordinateDerivative_constantCoefficientPotential_of_hasGaussianTail
    {F : Vec d → Vec d} (hF : HasGaussianTail F) (k : Fin d) :
    coordinateDerivative k (WhiteNoise.constantCoefficientPotential a F) =
      WhiteNoise.constantCoefficientPotential a (WhiteNoise.coordDerivField k F) := by
  rw [constantCoefficientPotential_eq_sum_kernelConv hd hsym ha hF,
    constantCoefficientPotential_eq_sum_kernelConv hd hsym ha (hF.coordDerivField k),
    coordinateDerivative_finsetSum _ fun i _ =>
      contDiff_kernelConv hd (isRieszBounded_greenGradientKernel hd hsym ha i) (hF i)]
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordinateDerivative_kernelConv hd (isRieszBounded_greenGradientKernel hd hsym ha i) (hF i)]
  rfl

/-- **Linearity**: `u_{F + G} = u_F + u_G` for fields with Gaussian tails. -/
theorem constantCoefficientPotential_add_of_hasGaussianTail {F G : Vec d → Vec d}
    (hF : HasGaussianTail F) (hG : HasGaussianTail G) :
    WhiteNoise.constantCoefficientPotential a (F + G) =
      WhiteNoise.constantCoefficientPotential a F +
        WhiteNoise.constantCoefficientPotential a G := by
  rw [constantCoefficientPotential_eq_sum_kernelConv hd hsym ha hF,
    constantCoefficientPotential_eq_sum_kernelConv hd hsym ha hG,
    constantCoefficientPotential_eq_sum_kernelConv hd hsym ha (hF.add hG)]
  funext x
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hK := isRieszBounded_greenGradientKernel hd hsym ha i
  unfold kernelConv
  rw [← integral_add (integrable_kernel_mul_sub hd hK (hF i) x)
    (integrable_kernel_mul_sub hd hK (hG i) x)]
  simp only [mul_add]

/-- **Homogeneity**: `u_{c F} = c u_F`. -/
theorem constantCoefficientPotential_smul_of_hasGaussianTail {F : Vec d → Vec d}
    (hF : HasGaussianTail F) (c : ℝ) :
    WhiteNoise.constantCoefficientPotential a (c • F) =
      c • WhiteNoise.constantCoefficientPotential a F := by
  rw [constantCoefficientPotential_eq_sum_kernelConv hd hsym ha hF,
    constantCoefficientPotential_eq_sum_kernelConv hd hsym ha (hF.const_smul c)]
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold kernelConv
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  ring

end QSH
