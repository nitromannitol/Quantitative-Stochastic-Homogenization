import QuantitativeStochasticHomogenization.Ch05.Sec05.GaussianTailPotential
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Annulus

/-!
# Theorem 5.32: the equation `∇·ā∇h = ∇·F` for a field with Gaussian tails

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32, the decomposition (5.139) with `F` replaced by `F_m` (AKM 15134-15137).
Filled gap: (AKM 15134-15137) the arguments apply to `F_m` with Gaussian tails.

For `F` with Gaussian tails, `u = u^ā_F` solves `∇·ā∇u = ∇·F` classically
(`div_mulVec_gradient_constantCoefficientPotential_of_hasGaussianTail`): the cut-off fields
`χ_R F` are in `C_c^∞`, where the equation is known;
`∇·ā∇u_{χ_R F}(x) = Σ ā_{jk} u_{∂ⱼ∂ₖ(χ_R F)}(x)`
converges to `Σ ā_{jk} u_{∂ⱼ∂ₖ F}(x)` by dominated convergence (the derivatives of `χ_R F` have
Gaussian bounds uniform in `R ≥ 1`), and `∇·(χ_R F)(x) = ∇·F(x)` once `R > |x|`.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The cut-off fields `χ_R g` -/

/-- The derivatives of `χ_R = χ(·/R)` are bounded uniformly in `R ≥ 1`. -/
theorem exists_abs_foldr_scaledCutoff_le (l : List (Fin d)) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : Vec d,
      |l.foldr coordinateDerivative (WhiteNoise.scaledCutoff R) z| ≤ S := by
  have hχ : ContDiff ℝ ∞ (WhiteNoise.unitCutoffBump d : Vec d → ℝ) :=
    (WhiteNoise.unitCutoffBump d).contDiff
  obtain ⟨S, hS⟩ := (foldr_coordinateDerivative_contDiff hχ l).continuous
    |>.bounded_above_of_compact_support
    ((WhiteNoise.unitCutoffBump d).hasCompactSupport.mono'
      ((subset_tsupport _).trans (tsupport_foldr_coordinateDerivative_subset _ l)))
  refine ⟨|S|, abs_nonneg _, fun R hR z => ?_⟩
  have hR0 : 0 < R := by linarith
  have e : WhiteNoise.scaledCutoff (d := d) R =
      fun x => (WhiteNoise.unitCutoffBump d : Vec d → ℝ) (R⁻¹ • x) := rfl
  rw [e, foldr_coordinateDerivative_comp_smul hχ, abs_mul, abs_pow, abs_of_pos (inv_pos.2 hR0)]
  have h1 : R⁻¹ ^ l.length ≤ 1 := pow_le_one₀ (inv_nonneg.2 hR0.le) (inv_le_one_of_one_le₀ hR)
  calc R⁻¹ ^ l.length * |l.foldr coordinateDerivative (WhiteNoise.unitCutoffBump d) (R⁻¹ • z)|
      ≤ 1 * |S| := mul_le_mul h1 (((Real.norm_eq_abs _).symm.le.trans (hS _)).trans
        (le_abs_self _)) (abs_nonneg _) zero_le_one
    _ = |S| := one_mul _

/-- **Uniform Gaussian bounds for `χ_R g`**, `R ≥ 1`, by the Leibniz rule. -/
theorem HasGaussianDecay.exists_uniform_cutoff_bound {g : Vec d → ℝ} (hg : HasGaussianDecay g)
    (l : List (Fin d)) :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : Vec d,
      |l.foldr QSH.coordinateDerivative (fun y => WhiteNoise.scaledCutoff R y * g y) z| ≤
        D * Real.exp (-euclideanSq z / D) := by
  obtain ⟨ι, _, A, B, -, -, hL⟩ := WhiteNoise.foldr_coordinateDerivative_mul (d := d) l
  have hχ := fun k => exists_abs_foldr_scaledCutoff_le (d := d) (A k)
  choose S hS0 hS using hχ
  have hgB := fun k => hg.2 (B k)
  choose C hC hCb using hgB
  set Cm : ℝ := ∑ k, C k + 1 with hCmdef
  have hCm : 0 < Cm := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => (hC k).le) one_pos
  have hCk : ∀ k, C k ≤ Cm := fun k => by
    linarith [Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ k)]
  set D : ℝ := ∑ k, S k * C k + Cm with hDdef
  have hSC : 0 ≤ ∑ k, S k * C k := Finset.sum_nonneg fun k _ => mul_nonneg (hS0 k) (hC k).le
  have hD : 0 < D := by linarith
  refine ⟨D, hD, fun R hR z => ?_⟩
  rw [hL _ _ (WhiteNoise.contDiff_scaledCutoff R) hg.1]
  have hterm : ∀ k, |(A k).foldr QSH.coordinateDerivative (WhiteNoise.scaledCutoff R) z *
      (B k).foldr QSH.coordinateDerivative g z| ≤ S k * C k * Real.exp (-euclideanSq z / Cm) :=
    fun k => by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hS k R hR z) ((hCb k z).trans (mul_le_mul_of_nonneg_left
        (exp_neg_euclideanSq_div_mono (hC k) (hCk k) z) (hC k).le)) (abs_nonneg _) (hS0 k)
  calc _ ≤ ∑ k, |(A k).foldr QSH.coordinateDerivative (WhiteNoise.scaledCutoff R) z *
        (B k).foldr QSH.coordinateDerivative g z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, S k * C k * Real.exp (-euclideanSq z / Cm) := Finset.sum_le_sum fun k _ => hterm k
    _ = (∑ k, S k * C k) * Real.exp (-euclideanSq z / Cm) := by rw [Finset.sum_mul]
    _ ≤ D * Real.exp (-euclideanSq z / D) :=
        mul_le_mul (by linarith) (exp_neg_euclideanSq_div_mono hCm (by linarith) z)
          (Real.exp_pos _).le hD.le

/-- `χ_R g = g` near `{|z| < R}`, so all their derivatives agree there. -/
theorem foldr_cutoff_mul_eq {g : Vec d → ℝ} {R : ℝ} (hR : 0 < R) (l : List (Fin d)) :
    ∀ z : Vec d, ‖z‖ < R →
      l.foldr coordinateDerivative (fun y => WhiteNoise.scaledCutoff R y * g y) =ᶠ[𝓝 z]
        l.foldr coordinateDerivative g := by
  have hopen : IsOpen {w : Vec d | ‖w‖ < R} := isOpen_lt continuous_norm continuous_const
  induction l with
  | nil =>
    intro z hz
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp only [List.foldr_nil, WhiteNoise.scaledCutoff_eq_one hR (le_of_lt hw), one_mul]
  | cons j l ih =>
    intro z hz
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp only [List.foldr_cons, coordinateDerivative]
    rw [(ih w hw).fderiv_eq]

/-- `χ_R F` is in `C_c^∞`. -/
theorem contDiff_cutoff_smul {F : Vec d → Vec d} (hF : ContDiff ℝ ∞ F) (R : ℝ) :
    ContDiff ℝ ∞ fun y => WhiteNoise.scaledCutoff R y • F y :=
  (WhiteNoise.contDiff_scaledCutoff R).smul hF

theorem hasCompactSupport_cutoff_smul (F : Vec d → Vec d) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport fun y => WhiteNoise.scaledCutoff R y • F y :=
  (WhiteNoise.hasCompactSupport_scaledCutoff hR).smul_right

/-! ## Dominated convergence of the convolutions -/

/-- `(K ∗ ∂_l(χ_R g))(x) → (K ∗ ∂_l g)(x)` as `R → ∞`. -/
theorem tendsto_kernelConv_foldr_cutoff {K : Vec d → ℝ} (hd : 0 < d) (hK : IsRieszBounded K)
    {g : Vec d → ℝ} (hg : HasGaussianDecay g) (l : List (Fin d)) (x : Vec d) :
    Tendsto (fun R => kernelConv K
        (l.foldr coordinateDerivative (fun y => WhiteNoise.scaledCutoff R y * g y)) x)
      atTop (𝓝 (kernelConv K (l.foldr coordinateDerivative g) x)) := by
  obtain ⟨D, hD, hb⟩ := hg.exists_uniform_cutoff_bound l
  have hc : ∀ R : ℝ, Continuous
      (l.foldr coordinateDerivative (fun y => WhiteNoise.scaledCutoff R y * g y)) := fun R =>
    (foldr_coordinateDerivative_contDiff
      ((WhiteNoise.contDiff_scaledCutoff R).mul hg.1) l).continuous
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => |K y| * (D * Real.exp (-euclideanSq (x - y) / D))) ?_ ?_
    (integrable_abs_kernel_mul_exp hd hK hD x) ?_
  · exact Eventually.of_forall fun R =>
      hK.1.mul ((hc R).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb R hR (x - y)) (abs_nonneg _)
  · refine Eventually.of_forall fun y => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ‖x - y‖] with R hR
    have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg _) hR
    rw [(foldr_cutoff_mul_eq hR0 l (x - y) hR).eq_of_nhds]

/-! ## The equation -/

section Equation

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

/-- `∇·ā∇u_G(x) = Σⱼₖ āⱼₖ Σᵢ (∂ᵢΓ_ā ∗ ∂ⱼ∂ₖGᵢ)(x)` for `G` with Gaussian tails. -/
theorem div_mulVec_gradient_eq_sum_kernelConv {G : Vec d → Vec d} (hG : HasGaussianTail G)
    (x : Vec d) :
    ∑ j, coordinateDerivative j
        (fun y => (a.mulVec (gradient (WhiteNoise.constantCoefficientPotential a G) y)) j) x =
      ∑ j, ∑ k, a j k * ∑ i, kernelConv (WhiteNoise.greenGradientKernel a i)
        ([j, k].foldr coordinateDerivative fun y => G y i) x := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [WhiteNoise.coordinateDerivative_mulVec_gradient
    (contDiff_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hG) j x]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordinateDerivative_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hG k,
    coordinateDerivative_constantCoefficientPotential_of_hasGaussianTail hd hsym ha
      (hG.coordDerivField k) j,
    constantCoefficientPotential_eq_sum_kernelConv hd hsym ha
      ((hG.coordDerivField k).coordDerivField j)]
  rfl

/-- **(5.139) for fields with Gaussian tails: `∇·ā∇u_F = ∇·F` classically.** -/
theorem div_mulVec_gradient_constantCoefficientPotential_of_hasGaussianTail
    {F : Vec d → Vec d} (hF : HasGaussianTail F) (x : Vec d) :
    ∑ j, coordinateDerivative j
        (fun y => (a.mulVec (gradient (WhiteNoise.constantCoefficientPotential a F) y)) j) x =
      ∑ j, coordinateDerivative j (fun y => F y j) x := by
  have hGt : ∀ R : ℝ, 0 < R → HasGaussianTail fun y => WhiteNoise.scaledCutoff R y • F y :=
    fun R hR => hasGaussianTail_of_hasCompactSupport (contDiff_cutoff_smul hF.contDiff R)
      (hasCompactSupport_cutoff_smul F hR)
  have hlim : Tendsto (fun R => ∑ j, ∑ k, a j k * ∑ i, kernelConv
      (WhiteNoise.greenGradientKernel a i)
      ([j, k].foldr coordinateDerivative fun y => WhiteNoise.scaledCutoff R y * F y i) x) atTop
      (𝓝 (∑ j, ∑ k, a j k * ∑ i, kernelConv (WhiteNoise.greenGradientKernel a i)
        ([j, k].foldr coordinateDerivative fun y => F y i) x)) :=
    tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
      (tendsto_finsetSum _ fun i _ => tendsto_kernelConv_foldr_cutoff hd
        (isRieszBounded_greenGradientKernel hd hsym ha i) (hF i) [j, k] x).const_mul _
  have heq : ∀ᶠ R in atTop, (∑ j, ∑ k, a j k * ∑ i, kernelConv
      (WhiteNoise.greenGradientKernel a i)
      ([j, k].foldr coordinateDerivative fun y => WhiteNoise.scaledCutoff R y * F y i) x) =
      ∑ j, coordinateDerivative j (fun y => F y j) x := by
    filter_upwards [eventually_gt_atTop ‖x‖] with R hR
    have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg _) hR
    have h1 := div_mulVec_gradient_eq_sum_kernelConv hd hsym ha (hGt R hR0) x
    have h2 := WhiteNoise.div_mulVec_gradient_constantCoefficientPotential hd hsym ha
      (contDiff_cutoff_smul hF.contDiff R) (hasCompactSupport_cutoff_smul F hR0) x
    refine h1.symm.trans (h2.trans (Finset.sum_congr rfl fun j _ => ?_))
    exact (foldr_cutoff_mul_eq (g := fun y => F y j) hR0 [j] x hR).eq_of_nhds
  rw [div_mulVec_gradient_eq_sum_kernelConv hd hsym ha hF x]
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (heq.mono fun R h => h.symm))

end Equation

end QSH
