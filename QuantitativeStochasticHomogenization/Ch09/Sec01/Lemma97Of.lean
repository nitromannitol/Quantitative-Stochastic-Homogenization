import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma98Kernel
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma95Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Theorem91Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularity
import QuantitativeStochasticHomogenization.AppE.GreenTranslation
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch03.Sec04.HomogenizationDataExistence
import QuantitativeStochasticHomogenization.Ch04.Sec03.ExpectedPeriodicAverages
import QuantitativeStochasticHomogenization.Ch04.Sec03.CellMeanTools
import QuantitativeStochasticHomogenization.Ch06.Sec01.LatticeCellNorms

/-!
# Lemma 9.7 from Lemmas 9.2, 9.3 and the regularity of the solution (9.2): library pieces

Armstrong–Kuusi–Mourrat, Section 9.1, proof of Lemma 9.7 (AKM.txt 22172-22366).

* **Stationarity of `u`** (AKM.txt 22207, 22214: "the function y ↦ u(t, y) is ℤ^d-stationary"),
  `semigroupSolution_translate`: for `z ∈ ℤ^d` and `P`-almost every `a`,
  `u(T_z a, t, x) = u(a, t, x + z)`. It comes from the translation covariance of the Green
  function (`parabolicGreenFunction_translate`), the stationarity of `g`, uniqueness of weak
  gradients and the translation invariance of the Lebesgue measure in (9.2).
* **`y ↦ E[u(t, y)]` is `ℤ^d`-periodic** (AKM.txt 22207),
  `integral_semigroupSolution_add_latticeShift`,
  from the stationarity of `u` and of the law.
* **(9.33)** (AKM.txt 22213-22228), as printed: the equation for `u` is tested with the
  time-independent cutoff `ψ_R = R^{-d}ψ(·/R)`, `ψ ∈ C_c^∞(B_1)` of mass one
  (`PDE.harmonicKernelScaled`), in expectation, and `R → ∞`
  (`integral_mul_harmonicKernelScaled_sub_eq`, `setIntegral_cell_expectation_eq`); the cell mean of
  `E[u(t, ·)]` is then constant in `t > 0` and tends to `0` by Lemma 9.2
  (`setIntegral_cell_expectation_eq_zero`). Filled gaps: the `ψ_R`-averages of a periodic function
  against its cell mean (`exists_abs_integral_mul_harmonicKernelScaled_sub_cell_le`) and the bound
  `O(1/R)` of the flux term (`exists_abs_integral_flux_harmonicKernelScaled_le`).
* **(9.32)** ("arguing as in Exercise 3.24"),
  `abs_integral_expectation_mul_homogenizedHeatKernel_le`.
-/

open MeasureTheory Set Filter
open scoped Topology Interval Matrix

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Stationarity

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- **The `y`-gradient of the Green function of a translated field**: for `t > 0`,
`∇_y P(T_w a)(t, x, y) = ∇_y P(a)(t, w + x, y + w)` for almost every `y`. -/
theorem ae_gradY_translate (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ)
    (w : Vec d) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ∀ᵐ y ∂(volume : Measure (Vec d)),
      DyG (translate w a) t x y = DyG a t (w + x) (y + w) := by
  have hG : G (translate w a) t x = fun y => G a t (w + x) (y + w) := by
    funext y
    rw [parabolicGreenFunction_translate a w (hD.green a) (hD.green (translate w a)) ht x y,
      add_comm w y]
  have h1 := hD.sliceGradY (translate w a) t ht x
  rw [hG] at h1
  have h2 := hasWeakGradient_comp_add (hD.sliceGradY a t ht (w + x)) w
  filter_upwards [HasWeakGradient.ae_eq isOpen_univ h1 h2] with y hy
  exact hy (mem_univ y)

/-- **`u` is `ℤ^d`-stationary** (AKM.txt 22207, 22214): for `z ∈ ℤ^d` and `P`-almost every `a`,
`u(T_z a, t, x) = u(a, t, x + z)` for every `t > 0` and `x`.

Filled gap: the print states the stationarity of `u`; here it is proved from the translation
covariance of the Green function, the stationarity of `g` and the uniqueness of weak gradients. -/
theorem semigroupSolution_translate (hD : IsSemigroupDecayData P g G DxG DyG)
    (z : LatticeIndex d) :
    ∀ᵐ a ∂P, ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      semigroupSolution g DyG (translate (latticeShift z) a) t x =
        semigroupSolution g DyG a t (x + latticeShift z) := by
  filter_upwards [hD.stationary.2 z] with a ha t ht x
  set w := latticeShift z
  unfold semigroupSolution
  congr 1
  calc ∫ y, dot (g (translate w a) y) (DyG (translate w a) t x y)
      = ∫ y, dot (g a (y + w)) (DyG a t (w + x) (y + w)) := by
        refine integral_congr_ae ?_
        filter_upwards [ha, ae_gradY_translate hD a w ht x] with y hy1 hy2
        rw [hy1, hy2]
    _ = ∫ y, dot (g a y) (DyG a t (w + x) y) :=
        integral_add_right_eq_self (fun y => dot (g a y) (DyG a t (w + x) y)) w
    _ = ∫ y, dot (g a y) (DyG a t (x + w) y) := by rw [add_comm w x]

/-- **`y ↦ E[u(t, y)]` is `ℤ^d`-periodic** (AKM.txt 22207). -/
theorem integral_semigroupSolution_add_latticeShift (hD : IsSemigroupDecayData P g G DxG DyG)
    (z : LatticeIndex d) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    ∫ a, semigroupSolution g DyG a t (y + latticeShift z) ∂P =
      ∫ a, semigroupSolution g DyG a t y ∂P := by
  have hmap : Measure.map (translate (latticeShift z)) P = P := hD.law.2.1 z
  calc ∫ a, semigroupSolution g DyG a t (y + latticeShift z) ∂P
      = ∫ a, semigroupSolution g DyG (translate (latticeShift z) a) t y ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [semigroupSolution_translate hD z] with a ha
        exact (ha t ht y).symm
    _ = ∫ a, semigroupSolution g DyG a t y ∂(Measure.map (translate (latticeShift z)) P) :=
        (integral_map (measurable_translateCoefficient _).aemeasurable
          (measurable_semigroupSolution_coefficient hD t y).aestronglyMeasurable).symm
    _ = ∫ a, semigroupSolution g DyG a t y ∂P := by rw [hmap]

end Stationarity

section IdentityKernel

/-- `P̄` for the identity matrix is the heat kernel. -/
theorem homogenizedHeatKernel_one (t : ℝ) (x : Vec d) :
    homogenizedHeatKernel (1 : Mat d) t x = euclideanHeatKernel t x := by
  unfold homogenizedHeatKernel euclideanHeatKernel
  rw [Matrix.det_one, Real.one_rpow, mul_one, inv_one, Matrix.one_mulVec]
  rfl

theorem homogenizedMatrixBounds_one (hΛ : 1 ≤ Λ) : HomogenizedMatrixBounds (1 : Mat d) Λ :=
  fun ξ => by
    rw [Matrix.one_mulVec]
    have h0 : 0 ≤ euclideanSq ξ := by
      unfold euclideanSq dot
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact ⟨le_refl _, by
      have : euclideanSq ξ = dot ξ ξ := rfl
      rw [← this]
      nlinarith⟩

end IdentityKernel

section FluxDecay

/-- **The Gaussian-weighted `L¹` bound with its growth in the width**: from local `L²` bounds on
balls of radius `ρ`, `∫ |D(y)| exp(-β|x - y|²/(4T)) dy ≤ K T^{d/2}` for `T ≥ 1`, with `K`
depending only on `ρ, Mb, β, d`. -/
theorem exists_integral_norm_mul_gaussian_le_rpow {ρ Mb β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Vec d → Vec d, Measurable D →
      (∀ y, ∫⁻ y' in ball y ρ, ENNReal.ofReal (euclideanSq (D y')) ≤ ENNReal.ofReal Mb) →
      ∀ (x : Vec d) (T : ℝ), 1 ≤ T →
        Integrable (fun y => euclideanNorm (D y) * Real.exp (-β * euclideanSq (x - y) / (4 * T))) ∧
          ∫ y, euclideanNorm (D y) * Real.exp (-β * euclideanSq (x - y) / (4 * T)) ≤
            K * T ^ ((d : ℝ) / 2) := by
  set c : ENNReal := volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) *
    ENNReal.ofReal Mb ^ (1 / 2 : ℝ) / volume (ball (0 : Vec d) ρ) with hc
  refine ⟨c.toReal * (Real.exp (β * ρ ^ 2 / 4) * (8 * Real.pi / β) ^ ((d : ℝ) / 2)),
    by positivity, fun D hD hloc x T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨hint, hle⟩ :=
    integrable_norm_mul_gaussian hD hρ hloc x hβ hT0
  refine ⟨hint, hle.trans (le_of_eq_of_le
    (b := c.toReal * (Real.exp (β * ρ ^ 2 / (4 * T)) *
      (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2))) ?_ ?_)⟩
  · have hX : 0 ≤ Real.exp (β * ρ ^ 2 / (4 * T)) *
        (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2) := by positivity
    rw [show volume (ball (0 : Vec d) ρ) ^ (1 / 2 : ℝ) * (ENNReal.ofReal Mb ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (Real.exp (β * ρ ^ 2 / (4 * T)) *
          (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2))) / volume (ball (0 : Vec d) ρ) =
        c * ENNReal.ofReal (Real.exp (β * ρ ^ 2 / (4 * T)) *
          (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2)) by
      rw [hc]
      simp only [div_eq_mul_inv]
      ring, ENNReal.toReal_mul, ENNReal.toReal_ofReal hX]
  · rw [show c.toReal * (Real.exp (β * ρ ^ 2 / 4) * (8 * Real.pi / β) ^ ((d : ℝ) / 2)) *
        T ^ ((d : ℝ) / 2) = c.toReal * (Real.exp (β * ρ ^ 2 / 4) *
          ((8 * Real.pi / β) ^ ((d : ℝ) / 2) * T ^ ((d : ℝ) / 2))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have h1 : Real.exp (β * ρ ^ 2 / (4 * T)) ≤ Real.exp (β * ρ ^ 2 / 4) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
    have h2 : (4 * Real.pi * (T / (β / 2))) ^ ((d : ℝ) / 2) =
        (8 * Real.pi / β) ^ ((d : ℝ) / 2) * T ^ ((d : ℝ) / 2) := by
      rw [← Real.mul_rpow (by positivity) hT0.le]
      congr 1
      field_simp
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)

end FluxDecay

section CellMean

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- `(a, y) ↦ u(a, t, y)` is measurable. -/
theorem measurable_semigroupSolution_prod (hD : IsSemigroupDecayData P g G DxG DyG) (t : ℝ) :
    Measurable (fun p : CoefficientField d Λ × Vec d => semigroupSolution g DyG p.1 t p.2) := by
  have hg : Measurable (fun q : (CoefficientField d Λ × Vec d) × Vec d => g q.1.1 q.2) :=
    hD.stationary.1.comp (measurable_fst.fst.prodMk measurable_snd)
  have hDy : Measurable (fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      DyG q.1.1 t q.1.2 q.2) :=
    hD.measurable_gradY.comp (measurable_fst.fst.prodMk
      (measurable_const.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hdot : Measurable (fun q : (CoefficientField d Λ × Vec d) × Vec d =>
      dot (g q.1.1 q.2) (DyG q.1.1 t q.1.2 q.2)) := by
    simp only [dot]
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hg).mul ((measurable_pi_apply i).comp hDy)
  exact (hdot.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

end CellMean

section CutoffTest

/-! The test function of AKM.txt 22216-22217: `ψ ∈ C_c^∞(B_1)` with mass one and
`ψ_R = R^{-d} ψ(·/R)`; here `ψ = PDE.harmonicKernel` (smooth, nonnegative, supported in `B_1`, mass
one) and `ψ_R = PDE.harmonicKernelScaled R`. -/

private theorem abs_apply_le_euclideanNorm_q (w : Vec d) (i : Fin d) :
    |w i| ≤ euclideanNorm w := by
  unfold euclideanNorm euclideanSq dot
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg (w j))
    (Finset.mem_univ i)

private theorem notMem_euclideanBall_of_le {R : ℝ} (hR : 0 < R) {w : Vec d}
    (hw : R ≤ euclideanNorm w) : w ∉ PDE.euclideanBall (0 : Vec d) R := by
  intro hmem
  have h1 : PDE.vecNormSq (w - 0) < R ^ 2 := hmem
  rw [sub_zero] at h1
  have h3 : euclideanSq w = PDE.vecNormSq w := rfl
  unfold euclideanNorm at hw
  have h2 : R ^ 2 ≤ euclideanSq w := (Real.le_sqrt hR.le (euclideanSq_nonneg' w)).1 hw
  linarith

/-- `ψ_R` vanishes outside `B_R`. -/
theorem harmonicKernelScaled_eq_zero_of_le {R : ℝ} (hR : 0 < R) {w : Vec d}
    (hw : R ≤ euclideanNorm w) : PDE.harmonicKernelScaled R w = 0 := by
  by_contra h
  exact notMem_euclideanBall_of_le hR hw
    (PDE.harmonicKernelScaled_tsupport_subset hR (subset_tsupport _ (Function.mem_support.2 h)))

/-- `∇ψ_R` vanishes outside `B_R`. -/
theorem fderiv_harmonicKernelScaled_eq_zero_of_le {R : ℝ} (hR : 0 < R) {w : Vec d}
    (hw : R ≤ euclideanNorm w) : fderiv ℝ (PDE.harmonicKernelScaled R) w = 0 := by
  by_contra h
  exact notMem_euclideanBall_of_le hR hw (PDE.harmonicKernelScaled_tsupport_subset hR
    (support_fderiv_subset ℝ (Function.mem_support.2 h)))

/-- **`ψ_R` is Lipschitz with constant `L R^{-d-1}`**, `L` the Lipschitz constant of `ψ`. -/
theorem exists_abs_harmonicKernelScaled_sub_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ R : ℝ, 0 < R → ∀ y z : Vec d,
      |PDE.harmonicKernelScaled R y - PDE.harmonicKernelScaled R z| ≤
        L * (R⁻¹ ^ d * R⁻¹) * ‖y - z‖ := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (PDE.harmonicKernel_hasCompactSupport (d := d)) PDE.harmonicKernel_smooth (by simp)
  refine ⟨C, NNReal.coe_nonneg C, fun R hR y z => ?_⟩
  have h := hC.dist_le_mul (R⁻¹ • y) (R⁻¹ • z)
  rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hR)] at h
  unfold PDE.harmonicKernelScaled
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  calc R⁻¹ ^ d * |PDE.harmonicKernel (R⁻¹ • y) - PDE.harmonicKernel (R⁻¹ • z)|
      ≤ R⁻¹ ^ d * (C * (R⁻¹ * ‖y - z‖)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = C * (R⁻¹ ^ d * R⁻¹) * ‖y - z‖ := by ring

/-- The derivatives of the time-independent test `Φ(y, t) = ψ_R(y)`: `∂ₜΦ = 0`, `∇Φ = ∇ψ_R`. -/
theorem parDerivs_harmonicKernelScaled (R : ℝ) (y : Vec d) (τ : ℝ) :
    PDE.parTimeDeriv (fun z : Vec d × ℝ => PDE.harmonicKernelScaled R z.1) (y, τ) = 0 ∧
      ∀ i, PDE.parSpaceGrad (fun z : Vec d × ℝ => PDE.harmonicKernelScaled R z.1) (y, τ) i =
        fderiv ℝ (PDE.harmonicKernelScaled R) y (PDE.basisVec i) := by
  have hψ : Differentiable ℝ (PDE.harmonicKernelScaled (d := d) R) :=
    (PDE.harmonicKernelScaled_smooth R).differentiable (by simp)
  have h : HasFDerivAt (PDE.harmonicKernelScaled (d := d) R ∘ (Prod.fst : Vec d × ℝ → Vec d))
      ((fderiv ℝ (PDE.harmonicKernelScaled R) y).comp
        (ContinuousLinearMap.fst ℝ (Vec d) ℝ)) (y, τ) :=
    (hψ y).hasFDerivAt.comp (y, τ) hasFDerivAt_fst
  have e : (fun z : Vec d × ℝ => PDE.harmonicKernelScaled R z.1) =
      PDE.harmonicKernelScaled (d := d) R ∘ (Prod.fst : Vec d × ℝ → Vec d) := rfl
  refine ⟨?_, fun i => ?_⟩
  · unfold PDE.parTimeDeriv
    rw [e, h.fderiv]
    simp
  · unfold PDE.parSpaceGrad
    rw [e, h.fderiv]
    simp

/-- `|∂ᵢψ_R| ≤ L R^{-d-1}`. -/
theorem abs_parSpaceGrad_harmonicKernelScaled_le {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ R : ℝ, 0 < R → ∀ y z : Vec d,
      |PDE.harmonicKernelScaled R y - PDE.harmonicKernelScaled R z| ≤
        L * (R⁻¹ ^ d * R⁻¹) * ‖y - z‖) {R : ℝ} (hR : 0 < R) (y : Vec d) (τ : ℝ) (i : Fin d) :
    |PDE.parSpaceGrad (fun z : Vec d × ℝ => PDE.harmonicKernelScaled R z.1) (y, τ) i| ≤
      L * (R⁻¹ ^ d * R⁻¹) := by
  rw [(parDerivs_harmonicKernelScaled R y τ).2 i, ← Real.norm_eq_abs]
  have hf : ‖fderiv ℝ (PDE.harmonicKernelScaled R) y‖ ≤ L * (R⁻¹ ^ d * R⁻¹) :=
    norm_fderiv_le_of_lip' ℝ (by positivity) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hLip R hR x y)
  have hb : ‖PDE.basisVec (d := d) i‖ = 1 := by
    unfold PDE.basisVec
    rw [Pi.norm_single, norm_one]
  calc ‖fderiv ℝ (PDE.harmonicKernelScaled R) y (PDE.basisVec i)‖
      ≤ ‖fderiv ℝ (PDE.harmonicKernelScaled R) y‖ * ‖PDE.basisVec (d := d) i‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ L * (R⁻¹ ^ d * R⁻¹) := by rw [hb, mul_one]; exact hf

/-- **The `ψ_R`-average of a bounded `ℤ^d`-periodic function is its cell mean up to `C/R`.**
Filled gap: AKM.txt 22215-22226 passes from `∫ E[u(t, ·)] ψ_R` to the cell integral of the
`ℤ^d`-periodic `E[u(t, ·)]` as `R → ∞` without writing it out. Here: unfolding the integral over the
cells (`hasSum_integral_latticeCell`), periodicity, and the Lipschitz bound of `ψ_R` on each of the
`≤ (7R)^d` cells that meet `B_R` (a Riemann sum for `∫ ψ_R = 1`). -/
theorem exists_abs_integral_mul_harmonicKernelScaled_sub_cell_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, Measurable f → ∀ B : ℝ, (∀ y, |f y| ≤ B) →
      (∀ (n : LatticeIndex d) (y : Vec d), f (y + latticeShift n) = f y) → ∀ R : ℝ, 1 ≤ R →
        |(∫ y, f y * PDE.harmonicKernelScaled R y) -
          ∫ y in latticeCell 1 (0 : LatticeIndex d), f y| ≤ C * B / R := by
  obtain ⟨L, hL, hLip⟩ := exists_abs_harmonicKernelScaled_sub_le (d := d)
  refine ⟨7 ^ d * L, by positivity, fun f hf B hB hper R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set ψ := PDE.harmonicKernelScaled (d := d) R with hψdef
  set Q := latticeCell 1 (0 : LatticeIndex d) with hQdef
  have hψc : Continuous ψ := (PDE.harmonicKernelScaled_smooth R).continuous
  have hψi : Integrable ψ :=
    hψc.integrable_of_hasCompactSupport (PDE.harmonicKernelScaled_hasCompactSupport hR0)
  have hψ0 : ∀ y, 0 ≤ ψ y := PDE.harmonicKernelScaled_nonneg hR0
  have hQm : MeasurableSet Q := measurableSet_latticeCell 1 0
  have hQv : volume Q = 1 := volume_latticeCell_one 0
  have hQfin : volume Q < ⊤ := by rw [hQv]; exact ENNReal.one_lt_top
  have hcQ : ∀ c : ℝ, IntegrableOn (fun _ : Vec d => c) Q := fun c => integrableOn_const hQfin.ne
  have hconst : ∀ c : ℝ, ∫ _x in Q, c = c := fun c => by
    rw [setIntegral_const, Measure.real, hQv, ENNReal.toReal_one, one_smul]
  have hQmem : ∀ x ∈ Q, ∀ i, -(1 / 2 : ℝ) ≤ x i ∧ x i < 1 / 2 := fun x hx i => by
    obtain ⟨h1, h2⟩ := hx i
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_sub, zero_add] at h1 h2
    exact ⟨h1, h2⟩
  -- the cells that meet `B_R`
  set N : ℕ := ⌈R⌉₊ + 1 with hNdef
  set S : Finset (LatticeIndex d) := Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N with hSdef
  have hNR : (N : ℝ) ≤ R + 2 := by
    have := Nat.ceil_lt_add_one hR0.le
    rw [hNdef]
    push_cast
    linarith
  have hRN : R + 1 ≤ (N : ℝ) := by
    have := Nat.le_ceil R
    rw [hNdef]
    push_cast
    linarith
  have hzero : ∀ n ∉ S, ∀ x ∈ Q, ψ (x + latticeShift n) = 0 := by
    intro n hn x hx
    rw [hSdef, Fintype.mem_piFinset] at hn
    push Not at hn
    obtain ⟨i, hi⟩ := hn
    rw [Finset.mem_Icc] at hi
    apply harmonicKernelScaled_eq_zero_of_le hR0
    refine le_trans ?_ (abs_apply_le_euclideanNorm_q _ i)
    obtain ⟨hx1, hx2⟩ := hQmem x hx i
    simp only [Pi.add_apply, latticeShift]
    rcases not_and_or.1 hi with h | h
    · have h' : (n i : ℝ) ≤ -(N : ℝ) - 1 := by exact_mod_cast (by omega : n i ≤ -(N : ℤ) - 1)
      rw [abs_of_neg (by linarith)]
      linarith
    · have h' : (N : ℝ) + 1 ≤ (n i : ℝ) := by exact_mod_cast (by omega : (N : ℤ) + 1 ≤ n i)
      rw [abs_of_pos (by linarith)]
      linarith
  -- unfolding over the cells
  have hfψ : Integrable fun y => f y * ψ y :=
    (hψi.const_mul B).mono' (hf.mul hψc.measurable).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ0 y)]
        exact mul_le_mul_of_nonneg_right (hB y) (hψ0 y))
  have h1 := hasSum_integral_latticeCell hfψ
  simp only [hper] at h1
  have h1' : ∫ y, f y * ψ y = ∑ n ∈ S, ∫ x in Q, f x * ψ (x + latticeShift n) :=
    h1.unique (hasSum_sum_of_ne_finset_zero fun n hn =>
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hzero n hn x hx, mul_zero])
  set c : LatticeIndex d → ℝ := fun n => ∫ x in Q, ψ (x + latticeShift n) with hcdef
  have h2' : (1 : ℝ) = ∑ n ∈ S, c n := by
    have h2 := (hasSum_integral_latticeCell hψi).unique (hasSum_sum_of_ne_finset_zero fun n hn =>
      setIntegral_eq_zero_of_forall_eq_zero fun x hx => hzero n hn x hx)
    rw [PDE.harmonicKernelScaled_integral_eq_one hR0] at h2
    exact h2
  -- the Lipschitz bound on each cell
  have hψn : ∀ n, IntegrableOn (fun x => ψ (x + latticeShift n)) Q := fun n =>
    (hψi.comp_add_right (latticeShift n)).integrableOn
  have hfQ : IntegrableOn f Q :=
    Measure.integrableOn_of_bounded hQfin.ne hf.aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hB y))
  have hpt : ∀ n, ∀ x ∈ Q, |ψ (x + latticeShift n) - c n| ≤ L * (R⁻¹ ^ d * R⁻¹) := by
    intro n x hx
    have hc : ψ (x + latticeShift n) - c n =
        ∫ z in Q, (ψ (x + latticeShift n) - ψ (z + latticeShift n)) := by
      rw [integral_sub (hcQ _) (hψn n), hconst]
    rw [hc]
    calc |∫ z in Q, (ψ (x + latticeShift n) - ψ (z + latticeShift n))|
        ≤ ∫ _z in Q, L * (R⁻¹ ^ d * R⁻¹) := by
          refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
            ((hcQ _).sub (hψn n)).abs (hcQ _) hQm
            fun z hz => ?_)
          refine (hLip R hR0 _ _).trans ?_
          rw [add_sub_add_right_eq_sub]
          have hxz : ‖x - z‖ ≤ 1 := by
            refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
            rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
            obtain ⟨a1, a2⟩ := hQmem x hx i
            obtain ⟨b1, b2⟩ := hQmem z hz i
            constructor <;> linarith
          calc L * (R⁻¹ ^ d * R⁻¹) * ‖x - z‖ ≤ L * (R⁻¹ ^ d * R⁻¹) * 1 :=
                mul_le_mul_of_nonneg_left hxz (by positivity)
            _ = L * (R⁻¹ ^ d * R⁻¹) := mul_one _
      _ = L * (R⁻¹ ^ d * R⁻¹) := hconst _
  have hterm : ∀ n, |(∫ x in Q, f x * ψ (x + latticeShift n)) - (∫ x in Q, f x) * c n| ≤
      B * (L * (R⁻¹ ^ d * R⁻¹)) := by
    intro n
    have hprod : IntegrableOn (fun x => f x * ψ (x + latticeShift n)) Q :=
      ((hψn n).const_mul B).mono'
        (hf.mul (hψc.measurable.comp (measurable_add_const _))).aestronglyMeasurable
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ0 _)]
          exact mul_le_mul_of_nonneg_right (hB y) (hψ0 _))
    rw [← integral_mul_const, ← integral_sub hprod (hfQ.mul_const _)]
    calc |∫ x in Q, (f x * ψ (x + latticeShift n) - f x * c n)|
        ≤ ∫ _x in Q, B * (L * (R⁻¹ ^ d * R⁻¹)) := by
          refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
            (hprod.sub (hfQ.mul_const _)).abs (hcQ _) hQm fun x hx => ?_)
          rw [← mul_sub, abs_mul]
          exact mul_le_mul (hB x) (hpt n x hx) (abs_nonneg _) hB0
      _ = B * (L * (R⁻¹ ^ d * R⁻¹)) := hconst _
  have hsum : (∫ y, f y * ψ y) - ∫ x in Q, f x =
      ∑ n ∈ S, ((∫ x in Q, f x * ψ (x + latticeShift n)) - (∫ x in Q, f x) * c n) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← h2', mul_one, h1']
  have hcard : (S.card : ℝ) ≤ (7 * R) ^ d := by
    have hc1 : (Finset.Icc (-(N : ℤ)) N).card = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega
    rw [hSdef, Fintype.card_piFinset_const, hc1]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  rw [hsum]
  calc |∑ n ∈ S, ((∫ x in Q, f x * ψ (x + latticeShift n)) - (∫ x in Q, f x) * c n)|
      ≤ ∑ n ∈ S, |(∫ x in Q, f x * ψ (x + latticeShift n)) - (∫ x in Q, f x) * c n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S, B * (L * (R⁻¹ ^ d * R⁻¹)) := Finset.sum_le_sum fun n _ => hterm n
    _ = (S.card : ℝ) * (B * (L * (R⁻¹ ^ d * R⁻¹))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (7 * R) ^ d * (B * (L * (R⁻¹ ^ d * R⁻¹))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 7 ^ d * L * B / R := by
        rw [mul_pow, inv_pow]
        field_simp

end CutoffTest

section FluxBound

/-- **The flux term is `O(1/R)`** (AKM.txt 22219-22226): from local `L²` bounds of `D` on balls of
radius `ρ`, `|∫ a D · ∇ψ_R| ≤ K/R` for `R ≥ 1`, with `K` depending only on `d, Λ, ρ, Mb`. Filled
gap: the print states that the limit is zero; the bound is `|∇ψ_R| ≤ L R^{-d-1}` on `B_R` and
`∫_{B_R} |D| ≤ C R^d` from the local `L²` bound (Gaussian weight of width `R`). -/
theorem exists_abs_integral_flux_harmonicKernelScaled_le (hΛ : 0 ≤ Λ) {ρ Mb : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : CoefficientField d Λ) (D : Vec d → Vec d), Measurable D →
      (∀ y, ∫⁻ y' in ball y ρ, ENNReal.ofReal (euclideanSq (D y')) ≤ ENNReal.ofReal Mb) →
      ∀ (R τ : ℝ), 1 ≤ R →
        |∫ y, dot ((a y).mulVec (D y))
          (PDE.parSpaceGrad (fun z : Vec d × ℝ => PDE.harmonicKernelScaled R z.1) (y, τ))| ≤
          K / R := by
  obtain ⟨L, hL, hLip⟩ := exists_abs_harmonicKernelScaled_sub_le (d := d)
  obtain ⟨K₁, hK₁, hK₁b⟩ :=
    exists_integral_norm_mul_gaussian_le_rpow (d := d) (Mb := Mb) hρ one_pos
  refine ⟨d * Λ * L * Real.exp (1 / 4) * K₁, by positivity, fun a D hD hloc R τ hR => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨hint, hle⟩ := hK₁b D hD hloc 0 (R ^ 2) (by nlinarith)
  set G := L * (R⁻¹ ^ d * R⁻¹) with hGdef
  have hG : 0 ≤ G := by positivity
  set W : Vec d → ℝ := fun y => Real.exp (-1 * euclideanSq (0 - y) / (4 * R ^ 2)) with hWdef
  set Φ : Vec d × ℝ → ℝ := fun z => PDE.harmonicKernelScaled R z.1 with hΦdef
  have hnD : ∀ y, 0 ≤ euclideanNorm (D y) := fun y => Real.sqrt_nonneg _
  have hpt : ∀ y, |dot ((a y).mulVec (D y)) (PDE.parSpaceGrad Φ (y, τ))| ≤
      (d * Λ * G * Real.exp (1 / 4)) * (euclideanNorm (D y) * W y) := by
    intro y
    have hrhs : 0 ≤ (d * Λ * G * Real.exp (1 / 4)) * (euclideanNorm (D y) * W y) :=
      mul_nonneg (by positivity) (mul_nonneg (hnD y) (Real.exp_pos _).le)
    by_cases hy : R ≤ euclideanNorm y
    · have h0 : PDE.parSpaceGrad Φ (y, τ) = 0 := funext fun i => by
        rw [(parDerivs_harmonicKernelScaled R y τ).2 i,
          fderiv_harmonicKernelScaled_eq_zero_of_le hR0 hy]
        rfl
      rw [h0]
      unfold dot
      simpa using hrhs
    · push Not at hy
      have hsq : euclideanSq (0 - y) < R ^ 2 := by
        have he : euclideanSq (0 - y) = euclideanSq y := by
          unfold euclideanSq dot
          exact Finset.sum_congr rfl fun i _ => by
            simp only [Pi.sub_apply, Pi.zero_apply, zero_sub]
            ring
        have hy2 : euclideanNorm y ^ 2 = euclideanSq y := by
          unfold euclideanNorm
          exact Real.sq_sqrt (euclideanSq_nonneg' y)
        rw [he, ← hy2]
        exact pow_lt_pow_left₀ hy (Real.sqrt_nonneg _) two_ne_zero
      have hW : 1 ≤ Real.exp (1 / 4) * W y := by
        rw [hWdef, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have h4 : euclideanSq (0 - y) / (4 * R ^ 2) ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        have : -1 * euclideanSq (0 - y) / (4 * R ^ 2) = -(euclideanSq (0 - y) / (4 * R ^ 2)) := by
          ring
        linarith
      have hgi : ∀ i, |PDE.parSpaceGrad Φ (y, τ) i| ≤ G := fun i =>
        abs_parSpaceGrad_harmonicKernelScaled_le hL hLip hR0 y τ i
      calc |dot ((a y).mulVec (D y)) (PDE.parSpaceGrad Φ (y, τ))|
          ≤ ∑ i, |((a y).mulVec (D y)) i| * |PDE.parSpaceGrad Φ (y, τ) i| := by
            unfold dot
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ _i : Fin d, Λ * euclideanNorm (D y) * G :=
            Finset.sum_le_sum fun i _ => mul_le_mul
              ((abs_apply_le_euclideanNorm_q _ i).trans (euclideanNorm_coeff_mulVec_le a hΛ y _))
              (hgi i) (abs_nonneg _) (mul_nonneg hΛ (hnD y))
        _ = d * Λ * G * euclideanNorm (D y) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ d * Λ * G * euclideanNorm (D y) * (Real.exp (1 / 4) * W y) :=
            le_mul_of_one_le_right (mul_nonneg (by positivity) (hnD y)) hW
        _ = (d * Λ * G * Real.exp (1 / 4)) * (euclideanNorm (D y) * W y) := by ring
  have hRd : (R ^ 2) ^ ((d : ℝ) / 2) = R ^ d := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR0.le, ← Real.rpow_natCast R d]
    congr 1
    push_cast
    ring
  calc |∫ y, dot ((a y).mulVec (D y)) (PDE.parSpaceGrad Φ (y, τ))|
      ≤ ∫ y, |dot ((a y).mulVec (D y)) (PDE.parSpaceGrad Φ (y, τ))| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, (d * Λ * G * Real.exp (1 / 4)) * (euclideanNorm (D y) * W y) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
          (hint.const_mul _) (Eventually.of_forall hpt)
    _ = (d * Λ * G * Real.exp (1 / 4)) * ∫ y, euclideanNorm (D y) * W y :=
        integral_const_mul _ _
    _ ≤ (d * Λ * G * Real.exp (1 / 4)) * (K₁ * (R ^ 2) ^ ((d : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = d * Λ * L * Real.exp (1 / 4) * K₁ / R := by
        rw [hRd, hGdef, inv_pow]
        field_simp

end FluxBound

section WeakForm

/-- **The equation tested with the time-independent cutoff `ψ_R`** (AKM.txt 22215-22226): for a
half-space solution `U` with gradient `DU`, bounded by `Cu t^{-1/2}`, and `0 < t₁ < t₂`,
`∫ U(t₂) ψ_R - ∫ U(t₁) ψ_R = ∫_{t₁}^{t₂} ∫ U ∂ₜψ_R - a∇U · ∇ψ_R`, where `∂ₜψ_R = 0`. This is the
equation (9.1) integrated in time against a `C¹` test (`slicePairing_sub_eq_of_isParabolicSolution`,
the weak time derivative of `t ↦ ∫ U(t)Φ(t)`) on the cylinder `B_{R+1} × [t₁, t₂]`. -/
theorem integral_mul_harmonicKernelScaled_sub_eq (a : CoefficientField d Λ) (hΛ : 0 ≤ Λ)
    {U : Vec d × ℝ → ℝ} {DU : Vec d × ℝ → Vec d} (hhalf : IsHalfSpaceParabolicSolution a U DU)
    {Cu : ℝ} (hCu : 0 ≤ Cu) (hUb : ∀ τ : ℝ, 0 < τ → ∀ y, |U (y, τ)| ≤ Cu / Real.sqrt τ)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ < t₂) {R : ℝ} (hR : 0 < R) :
    (∫ y, U (y, t₂) * PDE.harmonicKernelScaled R y) -
        ∫ y, U (y, t₁) * PDE.harmonicKernelScaled R y =
      ∫ τ in t₁..t₂,
        ∫ y, pairingIntegrand a U DU (fun z => PDE.harmonicKernelScaled R z.1) (y, τ) := by
  obtain ⟨w, hwag, hwsol⟩ := hhalf (R + 1) (by linarith) t₁ t₂ ht₁ h12
  set Φ : Vec d × ℝ → ℝ := fun z => PDE.harmonicKernelScaled R z.1 with hΦdef
  have hΦ : ContDiff ℝ 1 Φ :=
    ((PDE.harmonicKernelScaled_smooth R).of_le (by simp)).comp contDiff_fst
  set K : Set (Vec d) := {y | euclideanNorm y ≤ R} with hKdef
  have hK : IsCompact K := isCompact_euclideanNorm_le R
  have hKU : K ⊆ ball (0 : Vec d) (R + 1) := fun y hy => by
    show euclideanNorm (y - 0) < R + 1
    rw [sub_zero]
    have : euclideanNorm y ≤ R := hy
    linarith
  have hψK : ∀ y, y ∉ K → PDE.harmonicKernelScaled R y = 0 := fun y hy =>
    harmonicKernelScaled_eq_zero_of_le hR (le_of_lt (not_le.1 hy))
  have hΦK : ∀ z : Vec d × ℝ, z.1 ∉ K → Φ z = 0 := fun z hz => hψK z.1 hz
  have hM : ∀ z ∈ ball (0 : Vec d) (R + 1) ×ˢ Icc t₁ t₂, |w.toFun z| ≤ Cu / Real.sqrt t₁ := by
    intro z hz
    rw [(hwag z hz).1]
    exact (hUb z.2 (by linarith [hz.2.1]) z.1).trans (div_le_div_of_nonneg_left hCu
      (Real.sqrt_pos.2 ht₁) (Real.sqrt_le_sqrt hz.2.1))
  have hA := slicePairing_sub_eq_of_isParabolicSolution a hΛ h12 w hwsol hM hΦ hK hKU hΦK
    (left_mem_Icc.2 h12.le) (right_mem_Icc.2 h12.le)
  have hL : ∀ t ∈ Icc t₁ t₂, ∫ y, w.toFun (y, t) * Φ (y, t) =
      ∫ y, U (y, t) * PDE.harmonicKernelScaled R y := by
    intro t ht
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : Vec d) (R + 1)
    · simp only [hΦdef]
      rw [(hwag (y, t) ⟨hy, ht⟩).1]
    · have hyK : y ∉ K := fun hk => hy (hKU hk)
      simp only [hΦdef, hψK y hyK, mul_zero]
  have hIeq : ∀ τ ∈ Icc t₁ t₂, ∫ y, pairingIntegrand a w.toFun w.grad Φ (y, τ) =
      ∫ y, pairingIntegrand a U DU Φ (y, τ) := by
    intro τ hτ
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball (0 : Vec d) (R + 1)
    · obtain ⟨h1, h2⟩ := hwag (y, τ) ⟨hy, hτ⟩
      simp only [pairingIntegrand]
      rw [h1, h2]
    · have hyK : y ∉ K := fun hk => hy (hKU hk)
      show pairingIntegrand a w.toFun w.grad Φ (y, τ) = pairingIntegrand a U DU Φ (y, τ)
      rw [pairingIntegrand_eq_zero a _ _ hK.isClosed hΦK (z := (y, τ)) hyK,
        pairingIntegrand_eq_zero a _ _ hK.isClosed hΦK (z := (y, τ)) hyK]
  rw [← hL t₂ (right_mem_Icc.2 h12.le), ← hL t₁ (left_mem_Icc.2 h12.le), hA]
  refine intervalIntegral.integral_congr fun τ hτ => ?_
  rw [uIcc_of_le h12.le] at hτ
  exact hIeq τ hτ

end WeakForm

section CellMeanConstant

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- **The expectation commutes with an integrable average** for a bounded solution (Fubini). -/
theorem integral_expectation_mul_of_integrable (hD : IsSemigroupDecayData P g G DxG DyG)
    {t B : ℝ} (hB : ∀ a y, |semigroupSolution g DyG a t y| ≤ B) {K : Vec d → ℝ}
    (hKm : Measurable K) (hKi : Integrable K) :
    Integrable (fun a => ∫ y, semigroupSolution g DyG a t y * K y) P ∧
      ∫ a, (∫ y, semigroupSolution g DyG a t y * K y) ∂P =
        ∫ y, (∫ a, semigroupSolution g DyG a t y ∂P) * K y := by
  have : IsProbabilityMeasure P := hD.law.1
  have hint : Integrable (fun p : CoefficientField d Λ × Vec d =>
      semigroupSolution g DyG p.1 t p.2 * K p.2) (P.prod volume) := by
    refine ((hKi.norm.const_mul B).comp_snd P).mono'
      ((measurable_semigroupSolution_prod hD t).mul (hKm.comp measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB p.1 p.2) (abs_nonneg _)
  refine ⟨hint.integral_prod_left, ?_⟩
  calc ∫ a, (∫ y, semigroupSolution g DyG a t y * K y) ∂P
      = ∫ y, ∫ a, semigroupSolution g DyG a t y * K y ∂P :=
        integral_integral_swap (f := fun a y => semigroupSolution g DyG a t y * K y) hint
    _ = ∫ y, (∫ a, semigroupSolution g DyG a t y ∂P) * K y :=
        integral_congr_ae (Eventually.of_forall fun y => integral_mul_const _ _)

/-- If `|x| ≤ D / √s` for every `s ≥ 1`, then `x = 0`. -/
theorem eq_zero_of_abs_le_div_sqrt {x D : ℝ} (h : ∀ s : ℝ, 1 ≤ s → |x| ≤ D / Real.sqrt s) :
    x = 0 := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun n : ℕ => D / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp h1).const_mul D
    simpa [div_eq_mul_inv] using this
  have h3 : |x| ≤ 0 := ge_of_tendsto' h2 fun n : ℕ => h _ (by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith)
  exact abs_nonpos_iff.1 h3

/-- **The cell mean of `E[u(t, ·)]` does not depend on `t > 0`** (AKM.txt 22213-22228), as
printed: the equation for `u` tested with the time-independent cutoff `ψ_R = R^{-d}ψ(·/R)`,
`ψ ∈ C_c^∞(B_1)` of mass one (`integral_mul_harmonicKernelScaled_sub_eq`), in expectation,
`∫ E[u(t₂)] ψ_R - ∫ E[u(t₁)] ψ_R = -E ∫_{t₁}^{t₂} ∫ a∇u · ∇ψ_R`, and `R → ∞`. The flux term is
`O(1/R)` by the local `L²` bound of `∇u` (`hloc`, Lemma 9.2) and the averages `∫ E[u(tᵢ)] ψ_R`
tend to the cell means since `E[u(tᵢ, ·)]` is `ℤ^d`-periodic (stationarity of `u`).

Filled gap (the print uses these without writing them out): the passage from the `ψ_R`-averages
of the periodic `E[u(t, ·)]` to its cell mean
(`exists_abs_integral_mul_harmonicKernelScaled_sub_cell_le`, a Riemann sum with rate `C/R`), and
the bound `O(1/R)` of the flux term (`exists_abs_integral_flux_harmonicKernelScaled_le`). -/
theorem setIntegral_cell_expectation_eq (hΛ : 1 ≤ Λ)
    (hD : IsSemigroupDecayData P g G DxG DyG)
    {Du₀ : CoefficientField d Λ → ℝ → Vec d → Vec d}
    (hSG : IsSolutionGradient (semigroupSolution g DyG) Du₀)
    (hhalf : ∀ a, IsHalfSpaceParabolicSolution a (fun z => semigroupSolution g DyG a z.2 z.1)
      (fun z => Du₀ a z.2 z.1))
    {Cu : ℝ} (hCu : 0 ≤ Cu)
    (hUb : ∀ a (t : ℝ), 0 < t → ∀ y, |semigroupSolution g DyG a t y| ≤ Cu / Real.sqrt t)
    {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hloc : ∀ a (τ : ℝ), 0 < τ → ∀ y : Vec d, ∫⁻ y' in ball y (Real.sqrt τ / 6),
      ENNReal.ofReal (euclideanSq (Du₀ a τ y')) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ / 6)) * (Kg / τ) ^ 2))
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ < t₂) :
    ∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t₂ y ∂P =
      ∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t₁ y ∂P := by
  have : IsProbabilityMeasure P := hD.law.1
  have ht₂ : 0 < t₂ := by linarith
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  obtain ⟨Cψ, hCψ, hCψb⟩ := exists_abs_integral_mul_harmonicKernelScaled_sub_cell_le (d := d)
  obtain ⟨K, hK, hKb⟩ := exists_abs_integral_flux_harmonicKernelScaled_le (d := d) hΛ0
    (ρ := Real.sqrt t₁ / 6)
    (Mb := volume.real (ball (0 : Vec d) (Real.sqrt t₂ / 6)) * (Kg / t₁) ^ 2)
    (by have := Real.sqrt_pos.2 ht₁; positivity)
  -- the local `L²` bound on balls of the fixed radius `√t₁/6`, uniformly for `τ ∈ [t₁, t₂]`
  have hloc' : ∀ a (τ : ℝ), t₁ ≤ τ → τ ≤ t₂ → ∀ y : Vec d,
      ∫⁻ y' in ball y (Real.sqrt t₁ / 6), ENNReal.ofReal (euclideanSq (Du₀ a τ y')) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t₂ / 6)) * (Kg / t₁) ^ 2) := by
    intro a τ hτ hτ2 y
    have hτ0 : 0 < τ := by linarith
    have hsub : ball y (Real.sqrt t₁ / 6) ⊆ ball y (Real.sqrt τ / 6) := fun z hz => by
      have h1 : euclideanNorm (z - y) < Real.sqrt t₁ / 6 := hz
      have := Real.sqrt_le_sqrt hτ
      show euclideanNorm (z - y) < Real.sqrt τ / 6
      linarith
    refine (lintegral_mono_set hsub).trans ((hloc a τ hτ0 y).trans (ENNReal.ofReal_le_ofReal ?_))
    have hv : volume.real (ball (0 : Vec d) (Real.sqrt τ / 6)) ≤
        volume.real (ball (0 : Vec d) (Real.sqrt t₂ / 6)) :=
      measureReal_mono (fun z hz => by
        have h1 : euclideanNorm (z - 0) < Real.sqrt τ / 6 := hz
        have := Real.sqrt_le_sqrt hτ2
        show euclideanNorm (z - 0) < Real.sqrt t₂ / 6
        linarith) (volume_ball_ne_top' 0 _)
    have hk : (Kg / τ) ^ 2 ≤ (Kg / t₁) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hKg hτ0.le) (div_le_div_of_nonneg_left hKg ht₁ hτ) 2
    exact mul_le_mul hv hk (sq_nonneg _) measureReal_nonneg
  -- the expectations `f t = E[u(t, ·)]`: measurable, bounded, `ℤ^d`-periodic
  have hfm : ∀ t : ℝ, Measurable fun y => ∫ a, semigroupSolution g DyG a t y ∂P := fun t =>
    ((measurable_semigroupSolution_prod hD t).stronglyMeasurable.integral_prod_left'
      (μ := P)).measurable
  have hfb : ∀ t : ℝ, 0 < t → ∀ y, |∫ a, semigroupSolution g DyG a t y ∂P| ≤ Cu / Real.sqrt t :=
    fun t ht y => by
      have h := norm_integral_le_of_norm_le_const (μ := P) (C := Cu / Real.sqrt t)
        (f := fun a => semigroupSolution g DyG a t y)
        (Eventually.of_forall fun a => (Real.norm_eq_abs _).le.trans (hUb a t ht y))
      simpa using h
  have hfp : ∀ t : ℝ, 0 < t → ∀ (n : LatticeIndex d) (y : Vec d),
      ∫ a, semigroupSolution g DyG a t (y + latticeShift n) ∂P =
        ∫ a, semigroupSolution g DyG a t y ∂P := fun t ht n y =>
    integral_semigroupSolution_add_latticeShift hD n ht y
  set m₂ := ∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t₂ y ∂P
  set m₁ := ∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t₁ y ∂P
  rw [← sub_eq_zero]
  refine eq_zero_of_abs_le_div_sqrt
    (D := Cψ * (Cu / Real.sqrt t₂) + Cψ * (Cu / Real.sqrt t₁) + (t₂ - t₁) * K) fun s hs => ?_
  set R := Real.sqrt s with hRdef
  have hR : 1 ≤ R := Real.one_le_sqrt.2 hs
  have hR0 : 0 < R := by linarith
  set ψ := PDE.harmonicKernelScaled (d := d) R with hψdef
  have hψc : Continuous ψ := (PDE.harmonicKernelScaled_smooth R).continuous
  have hψi : Integrable ψ :=
    hψc.integrable_of_hasCompactSupport (PDE.harmonicKernelScaled_hasCompactSupport hR0)
  -- the equation tested with `ψ_R`, for every `a`, and the bound of the flux term
  have hΔ : ∀ a, |(∫ y, semigroupSolution g DyG a t₂ y * ψ y) -
      ∫ y, semigroupSolution g DyG a t₁ y * ψ y| ≤ (t₂ - t₁) * (K / R) := by
    intro a
    have hid := integral_mul_harmonicKernelScaled_sub_eq a hΛ0 (hhalf a) hCu
      (fun τ hτ y => hUb a τ hτ y) ht₁ h12 hR0
    beta_reduce at hid
    rw [hid]
    have hb : ∀ τ ∈ Ι t₁ t₂, ‖∫ y, pairingIntegrand a (fun z => semigroupSolution g DyG a z.2 z.1)
        (fun z => Du₀ a z.2 z.1) (fun z => ψ z.1) (y, τ)‖ ≤ K / R := by
      intro τ hτ
      rw [uIoc_of_le h12.le] at hτ
      have heq : ∫ y, pairingIntegrand a (fun z => semigroupSolution g DyG a z.2 z.1)
          (fun z => Du₀ a z.2 z.1) (fun z => ψ z.1) (y, τ) =
          -∫ y, dot ((a y).mulVec (Du₀ a τ y))
            (PDE.parSpaceGrad (fun z : Vec d × ℝ => ψ z.1) (y, τ)) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        have hT : PDE.parTimeDeriv (fun z : Vec d × ℝ => ψ z.1) (y, τ) = 0 :=
          (parDerivs_harmonicKernelScaled R y τ).1
        simp only [pairingIntegrand, hT, mul_zero, zero_sub]
      rw [heq, norm_neg, Real.norm_eq_abs]
      exact hKb a (Du₀ a τ) ((hSG.1 a).1.comp (measurable_id.prodMk measurable_const))
        (hloc' a τ hτ.1.le hτ.2) R τ hR
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 h12)] at h
    exact h.trans_eq (mul_comm _ _)
  -- in expectation
  obtain ⟨hI₂, hE₂⟩ := integral_expectation_mul_of_integrable hD (fun a y => hUb a t₂ ht₂ y)
    hψc.measurable hψi
  obtain ⟨hI₁, hE₁⟩ := integral_expectation_mul_of_integrable hD (fun a y => hUb a t₁ ht₁ y)
    hψc.measurable hψi
  have hdiff : |(∫ y, (∫ a, semigroupSolution g DyG a t₂ y ∂P) * ψ y) -
      ∫ y, (∫ a, semigroupSolution g DyG a t₁ y ∂P) * ψ y| ≤ (t₂ - t₁) * (K / R) := by
    rw [← hE₂, ← hE₁, ← integral_sub hI₂ hI₁]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ a, |(∫ y, semigroupSolution g DyG a t₂ y * ψ y) -
          ∫ y, semigroupSolution g DyG a t₁ y * ψ y| ∂P
        ≤ ∫ _a, (t₂ - t₁) * (K / R) ∂P :=
          integral_mono (hI₂.sub hI₁).abs (integrable_const _) hΔ
      _ = (t₂ - t₁) * (K / R) := by simp
  -- the `ψ_R`-averages against the cell means
  have hP₂ := hCψb _ (hfm t₂) _ (hfb t₂ ht₂) (hfp t₂ ht₂) R hR
  have hP₁ := hCψb _ (hfm t₁) _ (hfb t₁ ht₁) (hfp t₁ ht₁) R hR
  have hfin : (Cψ * (Cu / Real.sqrt t₂) + Cψ * (Cu / Real.sqrt t₁) + (t₂ - t₁) * K) / R =
      Cψ * (Cu / Real.sqrt t₂) / R + Cψ * (Cu / Real.sqrt t₁) / R + (t₂ - t₁) * (K / R) := by
    field_simp
  rw [hfin]
  have := abs_sub_le m₂ (∫ y, (∫ a, semigroupSolution g DyG a t₂ y ∂P) * ψ y) m₁
  have := abs_sub_le (∫ y, (∫ a, semigroupSolution g DyG a t₂ y ∂P) * ψ y)
    (∫ y, (∫ a, semigroupSolution g DyG a t₁ y ∂P) * ψ y) m₁
  rw [abs_sub_comm] at hP₂
  linarith

/-- **(9.33)**: the cell mean of `E[u(t, ·)]` vanishes for every `t > 0` (AKM.txt 22213-22233): it
does not depend on `t` (`setIntegral_cell_expectation_eq`) and is at most `C t^{-1/2}`
(Lemma 9.2). -/
theorem setIntegral_cell_expectation_eq_zero (hΛ : 1 ≤ Λ)
    (hD : IsSemigroupDecayData P g G DxG DyG)
    {Du₀ : CoefficientField d Λ → ℝ → Vec d → Vec d}
    (hSG : IsSolutionGradient (semigroupSolution g DyG) Du₀)
    (hhalf : ∀ a, IsHalfSpaceParabolicSolution a (fun z => semigroupSolution g DyG a z.2 z.1)
      (fun z => Du₀ a z.2 z.1))
    {Cu : ℝ} (hCu : 0 ≤ Cu)
    (hUb : ∀ a (t : ℝ), 0 < t → ∀ y, |semigroupSolution g DyG a t y| ≤ Cu / Real.sqrt t)
    {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hloc : ∀ a (τ : ℝ), 0 < τ → ∀ y : Vec d, ∫⁻ y' in ball y (Real.sqrt τ / 6),
      ENNReal.ofReal (euclideanSq (Du₀ a τ y')) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ / 6)) * (Kg / τ) ^ 2))
    {t : ℝ} (ht : 0 < t) :
    ∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t y ∂P = 0 := by
  have : IsProbabilityMeasure P := hD.law.1
  refine eq_zero_of_abs_le_div_sqrt (D := Cu) fun s hs => ?_
  set t' := max t s + 1
  have htt' : t < t' := by have := le_max_left t s; linarith
  have hst' : s ≤ t' := by have := le_max_right t s; linarith
  have ht'0 : 0 < t' := by linarith
  rw [← setIntegral_cell_expectation_eq hΛ hD hSG hhalf hCu hUb hKg hloc ht htt']
  have hb : ∀ y, |∫ a, semigroupSolution g DyG a t' y ∂P| ≤ Cu / Real.sqrt t' := fun y => by
    have h := norm_integral_le_of_norm_le_const (μ := P) (C := Cu / Real.sqrt t')
      (f := fun a => semigroupSolution g DyG a t' y)
      (Eventually.of_forall fun a => (Real.norm_eq_abs _).le.trans (hUb a t' ht'0 y))
    simpa using h
  have hcellfin : volume (latticeCell 1 (0 : LatticeIndex d)) < ⊤ := by
    rw [volume_latticeCell_one]
    exact ENNReal.one_lt_top
  calc |∫ y in latticeCell 1 (0 : LatticeIndex d), ∫ a, semigroupSolution g DyG a t' y ∂P|
      ≤ ∫ y in latticeCell 1 (0 : LatticeIndex d), |∫ a, semigroupSolution g DyG a t' y ∂P| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ _y in latticeCell 1 (0 : LatticeIndex d), Cu / Real.sqrt t' :=
        setIntegral_mono_on (Measure.integrableOn_of_bounded hcellfin.ne
          (((measurable_semigroupSolution_prod hD t').stronglyMeasurable.integral_prod_left'
            (μ := P)).aestronglyMeasurable.norm) (Eventually.of_forall fun y => by
              rw [Real.norm_eq_abs, abs_abs]; exact hb y))
          (integrableOn_const hcellfin.ne) (measurableSet_latticeCell 1 0) fun y _ => hb y
    _ = Cu / Real.sqrt t' := by
        rw [setIntegral_const, Measure.real, volume_latticeCell_one, ENNReal.toReal_one, one_smul]
    _ ≤ Cu / Real.sqrt s :=
        div_le_div_of_nonneg_left hCu (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt hst')

end CellMeanConstant

section Convolution

/-- **`P̄_A(s)` is the convolution of a probability density with `Φ(s/2)`**: in the eigenframe `Q`
of `A` (eigenvalues `λ_k ≥ 1`), `P̄_A(s, x) = ∫ K(x - z) Φ(s/2, z) dz` with
`K(w) = ∏_k Φ₁(sλ_k - s/2, (Q w)_k)`. -/
theorem exists_homogenizedHeatKernel_eq_integral_mul {A : Mat d} (hsymm : A.transpose = A)
    {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {s : ℝ} (hs : 0 < s) :
    ∃ K : Vec d → ℝ, (∀ w, 0 ≤ K w) ∧ Integrable K ∧ ∫ w, K w = 1 ∧ Continuous K ∧
      ∀ x, homogenizedHeatKernel A s x = ∫ z, K (x - z) * euclideanHeatKernel (s / 2) z := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hpos : ∀ k, 0 < lam k := fun k => by linarith [(hlam k).1]
  have he : ∀ k, 0 < s * lam k - s / 2 := fun k => by nlinarith [(hlam k).1]
  have he' : ∀ _k : Fin d, 0 < s / 2 := fun _ => by linarith
  set e : Fin d → ℝ := fun k => s * lam k - s / 2
  have hΦ : ∀ z, euclideanHeatKernel (s / 2) z = anisoKernel (fun _ => s / 2) 0 (Q *ᵥ z) := by
    intro z
    rw [← homogenizedHeatKernel_one]
    exact homogenizedHeatKernel_eq_anisoKernel (A := (1 : Mat d)) (lam := fun _ => 1) hQ
      (fun _ => one_pos) (by simp) (fun v => by funext k; simp) (by linarith) z |>.trans
      (by congr 1; funext k; ring)
  refine ⟨fun w => anisoKernel e 0 (Q *ᵥ w), fun w => ?_, ?_, ?_, ?_, fun x => ?_⟩
  · simp only [anisoKernel, prodFun]
    exact Finset.prod_nonneg fun k _ => by
      simp only [Pi.zero_apply, heatKernel1D_zero, heatKernel1]
      have := he k
      positivity
  · exact ((measurePreserving_mulVec_of_orthogonal hQ).integrable_comp_emb
      (orthogonalHomeomorph hQ).measurableEmbedding).2 (integrable_anisoKernel_zero he)
  · rw [integral_comp_mulVec_of_orthogonal hQ (anisoKernel e 0), integral_anisoKernel_zero he]
  · simp only [anisoKernel, prodFun]
    refine continuous_finsetProd _ fun k _ => ?_
    simp only [Pi.zero_apply, heatKernel1D_zero, heatKernel1]
    fun_prop
  · obtain ⟨g, hg⟩ : ∃ g : Vec d → ℝ, g = fun v => anisoKernel e 0 (Q *ᵥ x - v) *
        anisoKernel (fun _ => s / 2) 0 v := ⟨_, rfl⟩
    have hfun : ∀ z, anisoKernel e 0 (Q *ᵥ (x - z)) * euclideanHeatKernel (s / 2) z =
        g (Q *ᵥ z) := fun z => by
      rw [hΦ, hg, Matrix.mulVec_sub]
    calc homogenizedHeatKernel A s x
        = anisoKernel (fun k => e k + s / 2) 0 (Q *ᵥ x) := by
          rw [homogenizedHeatKernel_eq_anisoKernel hQ hpos hdet hinv hs]
          congr 1
          funext k
          simp only [e]
          ring
      _ = ∫ u, anisoKernel e 0 (Q *ᵥ x - u) * anisoKernel (fun _ => s / 2) 0 u :=
          (integral_anisoKernel_sub_mul_anisoKernel he he' _).symm
      _ = ∫ v, g v := by rw [hg]
      _ = ∫ z, g (Q *ᵥ z) := (integral_comp_mulVec_of_orthogonal hQ g).symm
      _ = ∫ z, anisoKernel e 0 (Q *ᵥ (x - z)) * euclideanHeatKernel (s / 2) z :=
          integral_congr_ae (Eventually.of_forall fun z => (hfun z).symm)

end Convolution

section PeriodicMeanZero

private theorem euclideanHeatKernel_sub_comm (t : ℝ) (x y : Vec d) :
    euclideanHeatKernel t (x - y) = euclideanHeatKernel t (y - x) := by
  have h : euclideanSq (x - y) = euclideanSq (y - x) := by
    unfold euclideanSq dot
    exact Finset.sum_congr rfl fun i _ => by
      rw [show (x - y) i = x i - y i from rfl, show (y - x) i = y i - x i from rfl]
      ring
  unfold euclideanHeatKernel
  rw [h]

/-- **(3.109) for `P̄_A`** (the bound of Exercise 3.24 used in Step 1 of Lemma 9.7): for a bounded,
`ℤ^d`-periodic `F` with cell mean zero, `|∫ F(y) P̄_A(s, x - y) dy|` is at most the periodization
error at the scale `√(s/2)` times the bound of `F`. -/
theorem abs_integral_mul_homogenizedHeatKernel_of_periodic_le {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {F : Vec d → ℝ}
    (hFm : Measurable F) {B : ℝ} (hB : ∀ y, |F y| ≤ B)
    (hper : ∀ (n : LatticeIndex d) (y : Vec d), F (y + latticeShift n) = F y)
    (hmean : ∫ y in latticeCell 1 (0 : LatticeIndex d), F y = 0) {s : ℝ} (hs : 0 < s)
    (x : Vec d) :
    |∫ y, F y * homogenizedHeatKernel A s (x - y)| ≤
      ((1 + thetaError (Real.sqrt (s / 2) ^ 2)) ^ d - 1) * B := by
  obtain ⟨K, hK0, hKi, hK1, hKc, hKeq⟩ := exists_homogenizedHeatKernel_eq_integral_mul hsymm hA hs
  set r := Real.sqrt (s / 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = s / 2 := Real.sq_sqrt (by linarith)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have herr := periodizationError_nonneg (d := d) hr0
  set E := (1 + thetaError (r ^ 2)) ^ d - 1
  -- the heat kernel in the form of `heatKernel`
  have hhk : ∀ w y, euclideanHeatKernel (s / 2) (x - y - w) = heatKernel (x - w) r y := by
    intro w y
    unfold heatKernel
    rw [hr2, euclideanHeatKernel_sub_comm]
    congr 1
    abel
  -- `P̄_A(s, x - y) = ∫ K(w) Φ_{x - w, r}(y) dw`
  have hconv : ∀ y, homogenizedHeatKernel A s (x - y) = ∫ w, K w * heatKernel (x - w) r y := by
    intro y
    rw [hKeq]
    rw [← integral_sub_left_eq_self (fun z => K (x - y - z) * euclideanHeatKernel (s / 2) z)
      volume (x - y)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [sub_sub_cancel]
    rw [← hhk]
  -- measurability and integrability on the product
  have hhkc : Continuous fun p : Vec d × Vec d => heatKernel (x - p.1) r p.2 := by
    unfold heatKernel euclideanHeatKernel euclideanSq dot
    fun_prop
  set f : Vec d × Vec d → ℝ := fun p => K p.1 * (heatKernel (x - p.1) r p.2 * F p.2) with hf
  have hfm : Measurable f :=
    (hKc.measurable.comp measurable_fst).mul (hhkc.measurable.mul (hFm.comp measurable_snd))
  have hfb : ∀ p, ‖f p‖ ≤ B * (K p.1 * heatKernel (x - p.1) r p.2) := fun p => by
    rw [Real.norm_eq_abs, hf]
    simp only
    rw [abs_mul, abs_mul, abs_of_nonneg (hK0 _), abs_of_nonneg (heatKernel_nonneg _ _ _)]
    have := hB p.2
    have h1 := hK0 p.1
    have h2 := heatKernel_nonneg (x - p.1) r p.2
    nlinarith [mul_nonneg h1 h2]
  have hfi : Integrable f (volume.prod volume) := by
    rw [integrable_prod_iff hfm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun w => ?_, ?_⟩
    · refine (((integrable_heatKernel (x - w) hr0).const_mul (K w)).const_mul B).mono'
        (hfm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun y => (hfb (w, y)).trans_eq (by ring))
    · refine (hKi.const_mul B).mono'
        hfm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
      calc ∫ y, ‖f (w, y)‖ ≤ ∫ y, B * (K w * heatKernel (x - w) r y) :=
            integral_mono_of_nonneg (Eventually.of_forall fun y => norm_nonneg _)
              (((integrable_heatKernel (x - w) hr0).const_mul (K w)).const_mul B)
              (Eventually.of_forall fun y => hfb (w, y))
        _ = B * K w := by
            rw [integral_const_mul, integral_const_mul, integral_heatKernel _ hr0, mul_one]
  -- Fubini
  have hswap : ∫ y, F y * homogenizedHeatKernel A s (x - y) =
      ∫ w, K w * ∫ y, heatKernel (x - w) r y * F y := by
    calc ∫ y, F y * homogenizedHeatKernel A s (x - y)
        = ∫ y, ∫ w, f (w, y) := integral_congr_ae (Eventually.of_forall fun y => by
          beta_reduce
          rw [hconv, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun w => ?_)
          simp only [hf]
          ring)
      _ = ∫ w, ∫ y, f (w, y) := (integral_integral_swap (f := fun y w => f (w, y))
          (hfi.swap)).trans rfl
      _ = ∫ w, K w * ∫ y, heatKernel (x - w) r y * F y :=
          integral_congr_ae (Eventually.of_forall fun w => by
            beta_reduce
            exact integral_const_mul (K w) (fun y => heatKernel (x - w) r y * F y))
  -- the inner averages
  have hcellfin : volume (latticeCell 1 (0 : LatticeIndex d)) < ⊤ := by
    rw [volume_latticeCell_one]
    exact ENNReal.one_lt_top
  have hcell : IntegrableOn F (latticeCell 1 (0 : LatticeIndex d)) :=
    Measure.integrableOn_of_bounded hcellfin.ne hFm.aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans (hB y))
  have hinner : ∀ w, |∫ y, heatKernel (x - w) r y * F y| ≤ E * B := fun w => by
    have h := norm_integral_heatKernel_smul_sub_cell_le hFm.aestronglyMeasurable hcell
      (fun n => Eventually.of_forall fun y => hper n y) (x - w) hr0
    simp only [smul_eq_mul, Real.norm_eq_abs, hmean, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ herr)
    calc ∫ y in latticeCell 1 (0 : LatticeIndex d), |F y|
        ≤ ∫ _y in latticeCell 1 (0 : LatticeIndex d), B :=
          setIntegral_mono_on hcell.abs (integrableOn_const hcellfin.ne)
            (measurableSet_latticeCell 1 0) fun y _ => hB y
      _ = B := by
          rw [setIntegral_const, Measure.real, volume_latticeCell_one, ENNReal.toReal_one,
            one_smul]
  rw [hswap]
  calc |∫ w, K w * ∫ y, heatKernel (x - w) r y * F y|
      ≤ ∫ w, |K w * ∫ y, heatKernel (x - w) r y * F y| := abs_integral_le_integral_abs
    _ ≤ ∫ w, K w * (E * B) :=
        integral_mono_of_nonneg (Eventually.of_forall fun w => abs_nonneg _)
          (hKi.mul_const _) (Eventually.of_forall fun w => by
            beta_reduce
            rw [abs_mul, abs_of_nonneg (hK0 w)]
            exact mul_le_mul_of_nonneg_left (hinner w) (hK0 w))
    _ = E * B := by rw [integral_mul_const, hK1, one_mul]

end PeriodicMeanZero

section Step1

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- **(9.32)** (AKM.txt 22202-22212): `|∫ E[u(t, y)] P̄(s, x - y) dy| ≤ C t^{-1/2} err(√(s/2))`,
where `err` is the periodization error (`≤ C r^{-β}` for every `β`).

Filled gap ("arguing as in Exercise 3.24"): `P̄(s)` is a probability density convolved with
`Φ(s/2)` (`exists_homogenizedHeatKernel_eq_integral_mul`) and the isotropic periodization error is
applied to the inner factor; the rate is `err(√(s/2))` in place of the printed `exp(-s/C)`. -/
theorem abs_integral_expectation_mul_homogenizedHeatKernel_le (hΛ : 1 ≤ Λ)
    (hD : IsSemigroupDecayData P g G DxG DyG)
    {Du₀ : CoefficientField d Λ → ℝ → Vec d → Vec d}
    (hSG : IsSolutionGradient (semigroupSolution g DyG) Du₀)
    (hhalf : ∀ a, IsHalfSpaceParabolicSolution a (fun z => semigroupSolution g DyG a z.2 z.1)
      (fun z => Du₀ a z.2 z.1))
    {Cu : ℝ} (hCu : 0 ≤ Cu)
    (hUb : ∀ a (t : ℝ), 0 < t → ∀ y, |semigroupSolution g DyG a t y| ≤ Cu / Real.sqrt t)
    {Kg : ℝ} (hKg : 0 ≤ Kg)
    (hloc : ∀ a (τ : ℝ), 0 < τ → ∀ y : Vec d, ∫⁻ y' in ball y (Real.sqrt τ / 6),
      ENNReal.ofReal (euclideanSq (Du₀ a τ y')) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ / 6)) * (Kg / τ) ^ 2))
    {A : Mat d} (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ')
    {t s : ℝ} (ht : 1 ≤ t) (hs : 0 < s) (x : Vec d) :
    |∫ y, (∫ a, semigroupSolution g DyG a t y ∂P) * homogenizedHeatKernel A s (x - y)| ≤
      ((1 + thetaError (Real.sqrt (s / 2) ^ 2)) ^ d - 1) * (Cu / Real.sqrt t) := by
  have : IsProbabilityMeasure P := hD.law.1
  have ht0 : 0 < t := by linarith
  refine abs_integral_mul_homogenizedHeatKernel_of_periodic_le hsymm hA
    ((measurable_semigroupSolution_prod hD t).stronglyMeasurable.integral_prod_left'
      (μ := P)).measurable (fun y => ?_)
    (fun n y => integral_semigroupSolution_add_latticeShift hD n ht0 y)
    (setIntegral_cell_expectation_eq_zero hΛ hD hSG hhalf hCu hUb hKg hloc ht0) hs x
  have h := norm_integral_le_of_norm_le_const (μ := P) (C := Cu / Real.sqrt t)
    (f := fun a => semigroupSolution g DyG a t y)
    (Eventually.of_forall fun a => (Real.norm_eq_abs _).le.trans (hUb a t ht0 y))
  simpa using h

end Step1

end QSH
