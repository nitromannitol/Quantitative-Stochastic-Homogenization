import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821GreenBar
import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821RegimeLIdentity

/-!
# Corollary 8.21, (8.75), regime L: `Ḡ` is smooth and `ā`-harmonic away from `0`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
(8.49) (AKM 19906-19920) and the proof of (8.75) for large radii (AKM 21418-21432). The print uses
without proof that `Ḡ` is smooth away from the pole and solves `∇ · ā∇Ḡ = 0` there (filled gap):

* `regL_homogenizedEllipticGreen_eq_closedForm` (`d > 2`): `Ḡ(w) = (4π)^{-d/2} (det ā)^{-1/2}
  Γ(d/2 - 1) (4/(w·ā⁻¹w))^{d/2-1}` for `w ≠ 0`, from `Ḡ = ∫_0^∞ P̄(t, ·) dt` and the Gamma
  integral (`integral_rpow_mul_gaussianDecay` with the exponent `α = w·ā⁻¹w/|w|²`);
* `regL_contDiffAt_homogenizedEllipticGreen`: `Ḡ` is `C^∞` near every `w ≠ 0` (closed form);
* `regL_sum_hessian_homogenizedEllipticGreen_eq_zero` (`d > 2`): `∑_{i,j} ā_{ij} ∂_i∂_jḠ(w) = 0` for
  `w ≠ 0`: `∂_i∂_jḠ = ∫_0^∞ ∂_i∂_jP̄ dt` (`coordinateDerivative_two_homogenizedEllipticGreen`), the
  heat equation `∂_tP̄ = ∑ ā_{ij} ∂_i∂_jP̄` (`hasDerivAt_homogenizedHeatKernel_heat`), and
  `P̄(t, w) → 0` as `t → 0⁺` and as `t → ∞` for `w ≠ 0`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The quadratic form `w · ā⁻¹ w` -/

theorem regL_one_le_of_homogenizedMatrixBounds (hd : 0 < d) {A : Mat d} {Λ' : ℝ}
    (hA : HomogenizedMatrixBounds A Λ') : 1 ≤ Λ' := by
  have h := hA (unitVector ⟨0, hd⟩)
  have h1 : euclideanSq (unitVector (⟨0, hd⟩ : Fin d)) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [h1] at h
  linarith [h.1, h.2]

theorem regL_quadForm_pos (hd : 0 < d) {A : Mat d} (hsymm : A.transpose = A) {Λ' : ℝ}
    (hA : HomogenizedMatrixBounds A Λ') {w : Vec d} (hw : 0 < euclideanNorm w) :
    0 < dot w (Matrix.mulVec A⁻¹ w) := by
  obtain ⟨Q, lam, hQ, hlam, -, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hb := (homogenizedKernel_frame_bounds hQ hlam hinv w).1
  have hΛ := regL_one_le_of_homogenizedMatrixBounds hd hA
  have hS : 0 < euclideanSq w := by
    unfold euclideanNorm at hw
    exact Real.sqrt_pos.1 hw
  exact lt_of_lt_of_le (div_pos hS (by linarith)) hb

theorem regL_det_pos {A : Mat d} (hsymm : A.transpose = A) {Λ' : ℝ}
    (hA : HomogenizedMatrixBounds A Λ') : 0 < A.det := by
  obtain ⟨Q, lam, -, hlam, hdet, -⟩ := exists_inverse_eigenframe hsymm hA
  rw [hdet]
  exact Finset.prod_pos fun k _ => lt_of_lt_of_le one_pos (hlam k).1

theorem regL_contDiff_quadForm (A : Mat d) : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec d =>
    dot w (Matrix.mulVec A⁻¹ w)) := by
  unfold dot
  refine ContDiff.sum fun i _ => ?_
  refine (contDiff_apply ℝ ℝ i).mul ?_
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ ℝ j)

/-! ## The closed form of `Ḡ` for `d > 2` -/

/-- The constant of the closed form: `(4π)^{-d/2} (det ā)^{-1/2} Γ(d/2 - 1)`. -/
def regLGreenConst (A : Mat d) : ℝ :=
  (4 * Real.pi) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) * Real.Gamma ((d : ℝ) / 2 - 1)

/-- **The closed form of `Ḡ`** (`d > 2`, `w ≠ 0`): `Ḡ(w) = c (4/(w·ā⁻¹w))^{d/2-1}`. Filled gap
(the print uses `Ḡ` through (8.49) only). -/
theorem regL_homogenizedEllipticGreen_eq_closedForm (hd : 2 < d) {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {w : Vec d}
    (hw : 0 < euclideanNorm w) :
    homogenizedEllipticGreen A w =
      regLGreenConst A * (4 / dot w (Matrix.mulVec A⁻¹ w)) ^ ((d : ℝ) / 2 - 1) := by
  have hd0 : 0 < d := by omega
  have hq := regL_quadForm_pos hd0 hsymm hA hw
  have hS : 0 < euclideanSq w := by
    unfold euclideanNorm at hw
    exact Real.sqrt_pos.1 hw
  set q := dot w (Matrix.mulVec A⁻¹ w) with hqdef
  set α := q / euclideanSq w with hαdef
  have hα : 0 < α := div_pos hq hS
  have hαq : α * euclideanSq w = q := by rw [hαdef]; field_simp
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  have hpt : ∀ t ∈ Ioi (0 : ℝ), homogenizedHeatKernel A t w =
      ((4 * Real.pi) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ))) *
        (t ^ (-(0 : ℝ)) * gaussianDecay α t w) := by
    intro t ht
    have ht' : 0 < t := ht
    unfold homogenizedHeatKernel gaussianDecay
    rw [Real.mul_rpow (by positivity) ht'.le, neg_zero, Real.rpow_zero, hαq]
    ring
  rw [homogenizedEllipticGreen_eq_setIntegral hd, setIntegral_congr_fun measurableSet_Ioi hpt,
    integral_const_mul, (integral_rpow_mul_gaussianDecay (β := 0) hα hw (by linarith)).2, hαq]
  unfold regLGreenConst
  rw [add_zero]
  ring

/-- **`Ḡ` is `C^∞` near every `w ≠ 0`** (`d > 2`), by the closed form. -/
theorem regL_contDiffAt_homogenizedEllipticGreen (hd : 2 < d) {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {w : Vec d}
    (hw : 0 < euclideanNorm w) :
    ContDiffAt ℝ (⊤ : ℕ∞) (homogenizedEllipticGreen A) w := by
  have hd0 : 0 < d := by omega
  have hq := regL_quadForm_pos hd0 hsymm hA hw
  have hopen : IsOpen {w' : Vec d | 0 < euclideanNorm w'} :=
    isOpen_lt continuous_const (by unfold euclideanNorm euclideanSq dot; fun_prop)
  have hloc : (fun w' => regLGreenConst A * (4 / dot w' (Matrix.mulVec A⁻¹ w')) ^
      ((d : ℝ) / 2 - 1)) =ᶠ[𝓝 w]
      homogenizedEllipticGreen A := by
    filter_upwards [hopen.mem_nhds hw] with w' hw'
    exact (regL_homogenizedEllipticGreen_eq_closedForm hd hsymm hA hw').symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ hloc.symm
  refine contDiffAt_const.mul ?_
  refine ContDiffAt.rpow_const_of_ne ?_ (div_pos (by norm_num) hq).ne'
  exact contDiffAt_const.div (regL_contDiff_quadForm A).contDiffAt hq.ne'

/-! ## `Ḡ` is `ā`-harmonic away from `0` -/

private theorem regL_tendsto_gaussianDecay_zero {α : ℝ} (hα : 0 < α) {w : Vec d}
    (hS : 0 < euclideanSq w) :
    Tendsto (fun t => gaussianDecay α t w) (𝓝[>] 0) (𝓝 0) := by
  have hb : 0 < α * euclideanSq w / 4 := by positivity
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) _ hb).comp
    tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [Function.comp, gaussianDecay]
  rw [Real.inv_rpow ht'.le, ← Real.rpow_neg ht'.le]
  congr 2
  · ring
  · field_simp

/-- **`∑_{i,j} ā_{ij} ∂_i∂_jḠ(w) = 0` for `w ≠ 0`** (`d > 2`). Filled gap: by
`∂_i∂_jḠ = ∫_0^∞ ∂_i∂_jP̄ dt`, the heat equation of `P̄` (8.46) and `P̄(t, w) → 0` as `t → 0⁺`,
`t → ∞`. -/
theorem regL_sum_hessian_homogenizedEllipticGreen_eq_zero (hd : 2 < d) {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {w : Vec d}
    (hw : 0 < euclideanNorm w) :
    ∑ i, ∑ j, A i j * coordinateDerivative i (coordinateDerivative j
      (homogenizedEllipticGreen A)) w = 0 := by
  have hd0 : 0 < d := by omega
  have hΛ := regL_one_le_of_homogenizedMatrixBounds hd0 hA
  have hα : Λ'⁻¹ / 2 ∈ Ioo (0 : ℝ) Λ'⁻¹ :=
    ⟨by positivity, by linarith [inv_pos.2 (show (0 : ℝ) < Λ' by linarith)]⟩
  have hS : 0 < euclideanSq w := by
    unfold euclideanNorm at hw
    exact Real.sqrt_pos.1 hw
  have H := fun i j => coordinateDerivative_two_homogenizedEllipticGreen hd hsymm hA hα hw i j
  set f' : ℝ → ℝ := fun t => ∑ i, ∑ j, A i j *
    coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) w with hf'
  have hint : IntegrableOn f' (Ioi 0) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((H i j).1).const_mul (A i j)
  have hsum : ∑ i, ∑ j, A i j * coordinateDerivative i (coordinateDerivative j
      (homogenizedEllipticGreen A)) w = ∫ t in Ioi (0 : ℝ), f' t := by
    rw [hf', integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((H i j).1).const_mul (A i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((H i j).1).const_mul (A i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(H i j).2, integral_const_mul]
  have hdet : IsUnit A.det := (regL_det_pos hsymm hA).ne'.isUnit
  set f : ℝ → ℝ := fun t => homogenizedHeatKernel A t w with hf
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := fun t ht =>
    hasDerivAt_homogenizedHeatKernel_heat hsymm hdet ht w
  obtain ⟨K, hK0, hK⟩ := exists_homogenizedHeatKernel_le_gaussianDecay (d := d) hα
  have hf0 : f 0 = 0 := by
    simp only [hf, homogenizedHeatKernel, mul_zero]
    rw [Real.zero_rpow (by
      have : (0 : ℝ) < d := by exact_mod_cast hd0
      intro h; linarith [show -(d : ℝ) / 2 < 0 by linarith]), zero_mul, zero_mul]
  have hright : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have hg := (regL_tendsto_gaussianDecay_zero hα.1 hS).const_mul K
    rw [mul_zero] at hg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht using (hK A hsymm hA t ht w).1
    · filter_upwards [self_mem_nhdsWithin] with t ht using (hK A hsymm hA t ht w).2
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hf0]
    exact hright
  have htop : Tendsto f atTop (𝓝 0) := by
    have hp : Tendsto (fun t : ℝ => K * t ^ (-((d : ℝ) / 2))) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := (d : ℝ) / 2) (by positivity)).const_mul K
      rwa [mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht using (hK A hsymm hA t ht w).1
    · filter_upwards [eventually_gt_atTop 0] with t ht
      refine (hK A hsymm hA t ht w).2.trans (mul_le_mul_of_nonneg_left ?_ hK0)
      unfold gaussianDecay
      rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring]
      refine mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) ?_
      rw [Real.exp_le_one_iff]
      have : 0 ≤ Λ'⁻¹ / 2 * euclideanSq w / (4 * t) := by positivity
      rw [neg_div]
      linarith
  rw [hsum, integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htop, hf0, sub_zero]

end QSH
