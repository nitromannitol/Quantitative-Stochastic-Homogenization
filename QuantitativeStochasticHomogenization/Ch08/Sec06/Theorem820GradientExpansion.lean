import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820GradientSlope
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma823

/-!
# Theorem 8.20, (8.71), Step 3: the comparison with `∇ₓH`

Armstrong–Kuusi–Mourrat, proof of Theorem 8.20, Step 3 (AKM.txt 21366-21420), for one realization
(plan row G10, part G10c). With `ξ` of (8.94) and the slope bound `|∇P̄(t, x - y) - ξ|`
(`green_slope_le`), on `B_r(x)`:
`‖∇ₓP(t, ·, y) - ∇ₓH(t, ·, y)‖_{L̲²(B_r(x))} ⩽ ‖∇ₓP - (ξ + ∇φ_ξ)‖ + ‖(ξ + ∇φ_ξ) - ∇ₓH‖`, and
pointwise
`(ξ + ∇φ_ξ)(z) - ∇ₓH(t, z, y) = (ξ - ∇P̄(t, z - y)) + ∑ₖ (ξₖ - ∂ₖP̄(t, z - y)) ∇φ_{e_k}(z)
  - ∑ₖ (φ_{e_k}(z) - (φ_{e_k} ∗ Φ(t, ·))(y)) ∇∂ₖP̄(t, z - y)`.
The first two terms are the print's `|∇P̄(t, x - y) - ξ| (1 + sup_e ‖∇φ_e‖)` and
`sup_z |∇P̄(t, x - y) - ∇P̄(t, z - y)| (1 + sup_e ‖∇φ_e‖)`. The last term is part of `∇ₓH`
((8.68), `greenTwoScaleExpansionGrad`) but is left out of the print's display (AKM 21410-21418);
Filled gap: it is bounded by (8.82) (the book's estimate in the proof of Lemma 8.23,
`hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le`) and the Gaussian bound of `∇²P̄`, the
factor `1 + |z - y|/√t` being absorbed by a smaller Gaussian exponent.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Normalized `L²` norms through pointwise bounds -/

/-- The Euclidean norm is at most `√d` times the sup norm. -/
theorem euclideanNorm_le_sqrt_mul_norm_g10 (v : Vec d) :
    euclideanNorm v ≤ Real.sqrt d * ‖v‖ := by
  unfold euclideanNorm euclideanSq dot
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, v i * v i ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm v i
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (v i), abs_mul_abs_self (v i)]
    _ = (d : ℝ) * ‖v‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem continuous_euclideanNorm_g10 : Continuous (fun v : Vec d => euclideanNorm v) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- A vector field with coordinates in `L²` has its Euclidean norm in `L²`. -/
theorem memLp_euclideanNorm_of_eval {U : Set (Vec d)} {F : Vec d → Vec d}
    (hF : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict U)) :
    MemLp (fun z => euclideanNorm (F z)) 2 (volume.restrict U) := by
  have hF' : MemLp F 2 (volume.restrict U) := MemLp.of_eval hF
  refine (hF'.norm.const_mul (Real.sqrt d)).of_le
    (continuous_euclideanNorm_g10.comp_aestronglyMeasurable hF'.aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ euclideanNorm (F z) from Real.sqrt_nonneg _),
    abs_of_nonneg (by positivity)]
  exact euclideanNorm_le_sqrt_mul_norm_g10 (F z)

/-- The normalized `L²` norm of `|F|` is that of `F`. -/
theorem scalarRms_euclideanNorm_g10 (U : Set (Vec d)) (F : Vec d → Vec d) :
    scalarRms volume U (fun z => euclideanNorm (F z)) = vectorRms volume U F := by
  unfold scalarRms vectorRms
  simp_rw [euclideanNorm_sq_hk]

/-- **A pointwise bound by an `L²` function** bounds the normalized `L²` norm. -/
theorem vectorRms_le_scalarRms_of_ae_norm_le {U : Set (Vec d)} {F : Vec d → Vec d}
    {g : Vec d → ℝ} (hg : MemLp g 2 (volume.restrict U))
    (h : ∀ᵐ z ∂(volume.restrict U), euclideanNorm (F z) ≤ g z) :
    vectorRms volume U F ≤ scalarRms volume U g := by
  unfold vectorRms scalarRms
  refine Real.sqrt_le_sqrt ?_
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 measureReal_nonneg)
  refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_) (hg.integrable_sq) ?_
  · show (0 : ℝ) ≤ euclideanSq (F z)
    rw [← euclideanNorm_sq_hk]; positivity
  · filter_upwards [h] with z hz
    rw [← euclideanNorm_sq_hk]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2

/-! ## The homogenized heat kernel -/

private theorem contDiff_three_g10 (A : Mat d) (t : ℝ) :
    ContDiff ℝ 3 (homogenizedHeatKernel A t) :=
  (contDiff_homogenizedHeatKernel A t).of_le le_top

private theorem contDiff_coordinateDerivative_g10 (A : Mat d) (t : ℝ) (k : Fin d) :
    ContDiff ℝ 2 (coordinateDerivative k (homogenizedHeatKernel A t)) :=
  ((contDiff_three_g10 A t).fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

private theorem continuous_gradient_g10 {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (gradient f) :=
  continuous_pi fun i => (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- `|∇∂ₖf| ≤ |∇²f|`. -/
theorem euclideanNorm_gradient_coordinateDerivative_le (f : Vec d → ℝ) (k : Fin d) (w : Vec d) :
    euclideanNorm (gradient (coordinateDerivative k f) w) ≤ hessianNorm f w := by
  unfold euclideanNorm euclideanSq dot hessianNorm gradient
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i, coordinateDerivative i (coordinateDerivative k f) w *
        coordinateDerivative i (coordinateDerivative k f) w
      = ∑ i, coordinateDerivative i (coordinateDerivative k f) w ^ 2 :=
        Finset.sum_congr rfl fun i _ => (sq _).symm
    _ ≤ ∑ i, ∑ j, coordinateDerivative i (coordinateDerivative j f) w ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          Finset.single_le_sum
            (f := fun j => coordinateDerivative i (coordinateDerivative j f) w ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ k)

/-- **The variation of `∇f`**: `‖Df(w') - Df(w)‖ ≤ M ‖w' - w‖` and so
`|∂ₖf(w') - ∂ₖf(w)| ≤ M ‖w' - w‖` when `‖D²f‖ ≤ M` on `[w, w']`. -/
theorem abs_coordinateDerivative_sub_le {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) {w w' : Vec d}
    {M : ℝ} (hM : ∀ p ∈ segment ℝ w w', ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ M) (k : Fin d) :
    |coordinateDerivative k f w' - coordinateDerivative k f w| ≤ M * ‖w' - w‖ := by
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h := (convex_segment w w').norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hdf z) hM (left_mem_segment ℝ w w') (right_mem_segment ℝ w w')
  unfold coordinateDerivative
  rw [show fderiv ℝ f w' (unitVector k) - fderiv ℝ f w (unitVector k) =
    (fderiv ℝ f w' - fderiv ℝ f w) (unitVector k) from rfl, ← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have he : ‖unitVector k‖ ≤ (1 : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    unfold unitVector
    rw [Pi.single_apply]
    split_ifs <;> simp
  calc ‖fderiv ℝ f w' - fderiv ℝ f w‖ * ‖unitVector k‖ ≤ (M * ‖w' - w‖) * 1 :=
        mul_le_mul h he (norm_nonneg _) (by
          have := (norm_nonneg (fderiv ℝ (fderiv ℝ f) w)).trans (hM w (left_mem_segment ℝ w w'))
          positivity)
    _ = M * ‖w' - w‖ := mul_one _

/-! ## The pointwise identity -/

/-- `(ξ + ∇φ_ξ)(z) - ∇ₓH(t, z, y)`, term by term. -/
theorem correctedAffineGrad_sub_greenTwoScaleExpansionGrad {Λ : ℝ}
    {Pr : Measure (CoefficientField d Λ)} (S : HomogenizationData Pr) (a : CoefficientField d Λ)
    (A : Mat d) (ξ : Vec d) (t : ℝ) (z y : Vec d) :
    correctedAffineGrad S a ξ z -
        greenTwoScaleExpansionGrad A (fun e => (S.corrector e).potential a)
          (fun e => (S.corrector e).grad a) t z y =
      (ξ - gradient (homogenizedHeatKernel A t) (z - y)) +
        ∑ k, ((ξ k - coordinateDerivative k (homogenizedHeatKernel A t) (z - y)) •
            (S.corrector (unitVector k)).grad a z -
          ((S.corrector (unitVector k)).potential a z -
              heatKernelConvolution t ((S.corrector (unitVector k)).potential a) y) •
            gradient (coordinateDerivative k (homogenizedHeatKernel A t)) (z - y)) := by
  unfold correctedAffineGrad greenTwoScaleExpansionGrad
  simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

/-! ## The comparison with `∇ₓH` -/

/-- **`‖∇ₓP(t, ·, y) - ∇ₓH(t, ·, y)‖_{L̲²(B_r(x))}`** (AKM 21366-21420), for one realization and
`0 < r ≤ √t`: from (8.94) (`‖∇ₓP - (ξ + ∇φ_ξ)‖_{L̲²(B_r(x))} ≤ B₉₄`), the slope
`|∇P̄(t, x - y) - ξ| ≤ B_s`, the corrector gradients `‖∇φ_{e_k}‖_{L̲²(B_r(x))} ≤ L` (the print's
`sup_e ‖∇φ_e‖_{L²(B_r(x))} ⩽ C`), the Hessian bound `t |∇²P̄(t, ·)| ≤ C_H t^{-d/2} e^{-α₁|·|²/(4t)}`
(`exists_hessianNorm_…`) and (3.94) at `y` above `X_y ≤ √t` (for (8.82)):
`∇ₓP - ∇ₓH ∈ L²(B_r(x))` and
`‖∇ₓP - ∇ₓH‖ ≤ B₉₄ + (B_s + (1 + √d) M r)(1 + d L) + d C₈₂' (√t)^{1-γ'} C_H t⁻¹ (1 + 1/(4ε')) c G`,
with `G = t^{-d/2} e^{-α|x-y|²/(4t)}`, `c = c(d, α, ε)`, `M = d² C_H t⁻¹ c G`,
`C₈₂' = 2|K'|(1 + C_d)` and `α(1 + ε)² ≤ α₁ - 4ε'`. -/
theorem green_gradient_sub_expansion_le {Λ : ℝ} {Pr : Measure (CoefficientField d Λ)}
    (S : HomogenizationData Pr) {a : CoefficientField d Λ}
    {DxP : ℝ → Vec d → Vec d → Vec d} {x y ξ : Vec d}
    {t r B94 Bs L CH α α₁ ε ε' Xy γ' K' : ℝ} (ht : 0 < t) (hr : 0 < r) (hrt : r ≤ Real.sqrt t)
    (hCH0 : 0 ≤ CH) (hα : 0 ≤ α) (hε : 0 < ε) (hε' : 0 < ε')
    (hεα : α * (1 + ε) ^ 2 ≤ α₁ - 4 * ε')
    (hH : ∀ p : Vec d, t * hessianNorm (homogenizedHeatKernel (homogenizedMatrix Pr) t) p ≤
      CH * gaussianDecay α₁ t p)
    (hφc : ∀ k : Fin d, Continuous ((S.corrector (unitVector k)).potential a))
    (hDφm : ∀ (k i : Fin d), MemLp (fun z => (S.corrector (unitVector k)).grad a z i) 2
      (volume.restrict (ball x r)))
    (hDφ : ∀ k : Fin d, vectorRms volume (ball x r) ((S.corrector (unitVector k)).grad a) ≤ L)
    (hoscy : CorrectorOscillationAbove (fun e => (S.corrector e).potential a) y Xy γ' K')
    (hγ' : 0 ≤ γ') (hXy : Xy ≤ Real.sqrt t)
    (h94m : ∀ i, MemLp (fun z => (DxP t z y - correctedAffineGrad S a ξ z) i) 2
      (volume.restrict (ball x r)))
    (h94 : vectorRms volume (ball x r) (fun z => DxP t z y - correctedAffineGrad S a ξ z) ≤ B94)
    (hslope : euclideanNorm
      (gradient (homogenizedHeatKernel (homogenizedMatrix Pr) t) (x - y) - ξ) ≤ Bs) :
    MemLp (fun z => DxP t z y - greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
        (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
      (volume.restrict (ball x r)) ∧
    vectorRms volume (ball x r) (fun z => DxP t z y - greenTwoScaleExpansionGrad
        (homogenizedMatrix Pr) (fun e => (S.corrector e).potential a)
        (fun e => (S.corrector e).grad a) t z y) ≤
      B94 + (Bs + (1 + Real.sqrt d) *
          ((d : ℝ) ^ 2 * CH * t⁻¹ * envelopeConst d α ε * gaussianDecay α t (x - y)) * r) *
          (1 + (d : ℝ) * L) +
        (d : ℝ) * (2 * |K'| * (1 + correctorHeatAverageConst d) * Real.sqrt t ^ (1 - γ') *
          (CH * t⁻¹ * ((1 + 1 / (4 * ε')) *
            (envelopeConst d α ε * gaussianDecay α t (x - y))))) := by
  set A := homogenizedMatrix Pr
  set f := homogenizedHeatKernel A t with hf_def
  set G := gaussianDecay α t (x - y) with hG
  set E := envelopeConst d α ε with hE
  set q := gradient f (x - y) with hq
  set φ : Fin d → Vec d → ℝ := fun k => (S.corrector (unitVector k)).potential a with hφ
  set Dφ : Fin d → Vec d → Vec d := fun k => (S.corrector (unitVector k)).grad a with hDφdef
  set c : Fin d → ℝ := fun k => heatKernelConvolution t (φ k) y with hc
  set M := (d : ℝ) ^ 2 * CH * t⁻¹ * E * G with hM
  set C8 := 2 * |K'| * (1 + correctorHeatAverageConst d) with hC8
  set c3 := C8 * Real.sqrt t ^ (1 - γ') * (CH * t⁻¹ * ((1 + 1 / (4 * ε')) * (E * G))) with hc3
  set b := Bs + (1 + Real.sqrt d) * M * r with hb
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hG0 : 0 ≤ G := gaussianDecay_nonneg ht _
  have hE0 : 0 ≤ E := by rw [hE]; unfold envelopeConst; positivity
  have hti : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hBs0 : 0 ≤ Bs := (Real.sqrt_nonneg _).trans hslope
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hC80 : 0 ≤ C8 := by
    rw [hC8]; have := correctorHeatAverageConst_nonneg (d := d); positivity
  have hc30 : 0 ≤ c3 := by rw [hc3]; positivity
  have hα₁ : α * (1 + ε) ^ 2 ≤ α₁ := by linarith
  have hf2 : ContDiff ℝ 2 f := (contDiff_three_g10 A t).of_le (by norm_num)
  -- the Gaussian shift from `w` to `x - y`
  have hshift : ∀ (β : ℝ), α * (1 + ε) ^ 2 ≤ β → ∀ w : Vec d,
      euclideanNorm (w - (x - y)) ≤ r → gaussianDecay β t w ≤ E * G := by
    intro β hβ w hw
    have h := gaussian_shift_le (y := (0 : Vec d)) (τ := t) hα hε hβ ht (by linarith)
      (by nlinarith [mul_pos hε ht]) (x := x - y) (x' := w) (by
        have : (0 : ℝ) ≤ d * Real.sqrt t := by positivity
        nlinarith)
    simp only [sub_zero] at h
    exact h
  -- the variation of `∇P̄` on `B_r(x)`
  have hvar : ∀ z ∈ ball x r, ∀ k : Fin d,
      |coordinateDerivative k f (z - y) - q k| ≤ M * r := by
    intro z hz k
    have hz' : euclideanNorm (z - x) < r := hz
    have h := abs_coordinateDerivative_sub_le hf2 (w := x - y) (w' := z - y) (M := M)
      (fun p hp => by
        refine (norm_fderiv_fderiv_le_hessianNorm hf2 p).trans ?_
        rw [hM]
        have h1 := hH p
        obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
        have hpw : u • (x - y) + v • (z - y) - (x - y) = v • (z - x) := by
          have : u = 1 - v := by linarith
          rw [this]
          funext i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hsh := hshift α₁ hα₁ (u • (x - y) + v • (z - y)) (by
          rw [hpw, euclideanNorm_smul_abs, abs_of_nonneg hv]
          nlinarith [Real.sqrt_nonneg (euclideanSq (z - x))])
        have hh : hessianNorm f (u • (x - y) + v • (z - y)) ≤ t⁻¹ * (CH * (E * G)) := by
          have h1' := (le_div_iff₀' ht).2 h1
          refine h1'.trans ?_
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsh hCH0) hti
        calc (d : ℝ) ^ 2 * hessianNorm f (u • (x - y) + v • (z - y))
            ≤ (d : ℝ) ^ 2 * (t⁻¹ * (CH * (E * G))) := mul_le_mul_of_nonneg_left hh (by positivity)
          _ = _ := by ring) k
    have hn : ‖z - y - (x - y)‖ ≤ r := by
      rw [show z - y - (x - y) = z - x by abel]
      exact (norm_le_euclideanNorm_g10 _).trans hz'.le
    exact h.trans (mul_le_mul_of_nonneg_left hn hM0)
  -- the slope-type coefficients
  have hcoef : ∀ z ∈ ball x r, ∀ k : Fin d,
      |ξ k - coordinateDerivative k f (z - y)| ≤ b := by
    intro z hz k
    have h1 : |ξ k - q k| ≤ Bs := by
      refine le_trans ?_ hslope
      rw [abs_sub_comm]
      exact Real.abs_le_sqrt (by
        have := sq_apply_le_euclideanSq_hk (q - ξ) k
        simpa using this)
    have h2 := hvar z hz k
    have hd1 : 0 ≤ Real.sqrt d * M * r := by positivity
    calc |ξ k - coordinateDerivative k f (z - y)|
        ≤ |ξ k - q k| + |coordinateDerivative k f (z - y) - q k| := by
          rw [show ξ k - coordinateDerivative k f (z - y) =
            (ξ k - q k) - (coordinateDerivative k f (z - y) - q k) by ring]
          exact abs_sub _ _
      _ ≤ Bs + M * r := add_le_add h1 h2
      _ ≤ b := by
          rw [hb]
          have e : (1 + Real.sqrt d) * M * r = M * r + Real.sqrt d * M * r := by ring
          linarith
  have hvec : ∀ z ∈ ball x r, euclideanNorm (ξ - gradient f (z - y)) ≤ b := by
    intro z hz
    have h1 : euclideanNorm (ξ - q) ≤ Bs := by
      have := euclideanNorm_smul_abs (-1 : ℝ) (q - ξ)
      rw [abs_neg, abs_one, one_mul] at this
      rw [show ξ - q = (-1 : ℝ) • (q - ξ) by
        funext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring, this]
      exact hslope
    have h2 : euclideanNorm (q - gradient f (z - y)) ≤ Real.sqrt d * (M * r) := by
      refine (euclideanNorm_le_sqrt_mul_norm_g10 _).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      rw [Real.norm_eq_abs, Pi.sub_apply, abs_sub_comm]
      exact hvar z hz k
    have h3 := euclideanNorm_add_le (ξ - q) (q - gradient f (z - y))
    rw [show ξ - q + (q - gradient f (z - y)) = ξ - gradient f (z - y) by abel] at h3
    rw [hb]
    have e : (1 + Real.sqrt d) * M * r = M * r + Real.sqrt d * (M * r) := by ring
    have hMr : 0 ≤ M * r := by positivity
    linarith
  -- the heat-average term, by (8.82)
  have h882 : ∀ k : Fin d, ∀ᵐ z ∂(volume.restrict (ball x r)),
      |φ k z - c k| * euclideanNorm (gradient (coordinateDerivative k f) (z - y)) ≤ c3 := by
    intro k
    have h := (hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hγ' hoscy ht hXy k).2
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (measurableSet_ball' x r)] with z hz hzb
    have hz' : euclideanNorm (z - x) < r := hzb
    have hgr : euclideanNorm (gradient (coordinateDerivative k f) (z - y)) ≤
        t⁻¹ * (CH * gaussianDecay α₁ t (z - y)) := by
      refine (euclideanNorm_gradient_coordinateDerivative_le f k (z - y)).trans ?_
      have h1 := (le_div_iff₀' ht).2 (hH (z - y))
      rw [div_eq_inv_mul] at h1
      exact h1
    have habs := one_add_mul_gaussianDecay_le (β := α₁) hε' ht (z - y)
    have hsh := hshift (α₁ - 4 * ε') hεα (z - y) (by
      rw [show z - y - (x - y) = z - x by abel]; exact hz'.le)
    have hgn : 0 ≤ euclideanNorm (gradient (coordinateDerivative k f) (z - y)) :=
      Real.sqrt_nonneg _
    have hg1 : 0 ≤ gaussianDecay α₁ t (z - y) := gaussianDecay_nonneg ht _
    have hq0 : 0 ≤ 1 + euclideanNorm (z - y) / Real.sqrt t := by
      have : 0 ≤ euclideanNorm (z - y) / Real.sqrt t := div_nonneg (Real.sqrt_nonneg _) hst.le
      linarith
    calc |φ k z - c k| * euclideanNorm (gradient (coordinateDerivative k f) (z - y))
        ≤ (C8 * Real.sqrt t ^ (1 - γ') * (1 + euclideanNorm (z - y) / Real.sqrt t)) *
            (t⁻¹ * (CH * gaussianDecay α₁ t (z - y))) :=
          mul_le_mul hz hgr hgn (by positivity)
      _ = C8 * Real.sqrt t ^ (1 - γ') * (CH * t⁻¹ *
            ((1 + euclideanNorm (z - y) / Real.sqrt t) * gaussianDecay α₁ t (z - y))) := by
          ring
      _ ≤ c3 := by
          rw [hc3]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          exact habs.trans (mul_le_mul_of_nonneg_left hsh (by positivity))
  -- the pointwise bound
  set D1 : Vec d → Vec d := fun z => DxP t z y - correctedAffineGrad S a ξ z with hD1
  set g : Vec d → ℝ := fun z => euclideanNorm (D1 z) + b * ∑ k, euclideanNorm (Dφ k z) +
    (b + (d : ℝ) * c3) with hg
  have hptw : ∀ᵐ z ∂(volume.restrict (ball x r)),
      euclideanNorm (DxP t z y - greenTwoScaleExpansionGrad A (fun e => (S.corrector e).potential a)
        (fun e => (S.corrector e).grad a) t z y) ≤ g z := by
    filter_upwards [ae_all_iff.2 h882, ae_restrict_mem (measurableSet_ball' x r)] with z hz hzb
    have hid : DxP t z y - greenTwoScaleExpansionGrad A (fun e => (S.corrector e).potential a)
        (fun e => (S.corrector e).grad a) t z y =
        D1 z + ((ξ - gradient f (z - y)) +
          ∑ k, ((ξ k - coordinateDerivative k f (z - y)) • Dφ k z -
            (φ k z - c k) • gradient (coordinateDerivative k f) (z - y))) := by
      rw [hD1, hDφdef, hφ, hc, hf_def,
        ← correctedAffineGrad_sub_greenTwoScaleExpansionGrad S a A ξ t z y]
      beta_reduce
      exact (sub_add_sub_cancel _ _ _).symm
    rw [hid]
    refine (euclideanNorm_add_le _ _).trans ?_
    rw [hg]
    have hsum : euclideanNorm (∑ k, ((ξ k - coordinateDerivative k f (z - y)) • Dφ k z -
        (φ k z - c k) • gradient (coordinateDerivative k f) (z - y))) ≤
        b * ∑ k, euclideanNorm (Dφ k z) + (d : ℝ) * c3 := by
      have hs : ∀ (s : Finset (Fin d)), euclideanNorm (∑ k ∈ s,
          ((ξ k - coordinateDerivative k f (z - y)) • Dφ k z -
            (φ k z - c k) • gradient (coordinateDerivative k f) (z - y))) ≤
          ∑ k ∈ s, (b * euclideanNorm (Dφ k z) + c3) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          unfold euclideanNorm euclideanSq dot
          simp
        | insert k s hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk]
          refine (euclideanNorm_add_le _ _).trans (add_le_add ?_ ih)
          have e1 : (ξ k - coordinateDerivative k f (z - y)) • Dφ k z -
              (φ k z - c k) • gradient (coordinateDerivative k f) (z - y) =
              (ξ k - coordinateDerivative k f (z - y)) • Dφ k z +
                (-(φ k z - c k)) • gradient (coordinateDerivative k f) (z - y) := by
            rw [neg_smul, sub_eq_add_neg]
          rw [e1]
          refine (euclideanNorm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [euclideanNorm_smul_abs]
            exact mul_le_mul_of_nonneg_right (hcoef z hzb k) (Real.sqrt_nonneg _)
          · rw [euclideanNorm_smul_abs, abs_neg]
            exact hz k
      refine (hs Finset.univ).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 := (euclideanNorm_add_le _ _).trans (add_le_add (hvec z hzb) hsum)
    linarith
  -- `g ∈ L²` and its norm
  have hfin : volume (ball x r) ≠ ⊤ := (volume_ball_lt_top x r).ne
  have : IsFiniteMeasure (volume.restrict (ball x r)) := isFiniteMeasure_restrict.2 hfin
  have hD1m : MemLp (fun z => euclideanNorm (D1 z)) 2 (volume.restrict (ball x r)) :=
    memLp_euclideanNorm_of_eval h94m
  have hDφn : ∀ k, MemLp (fun z => euclideanNorm (Dφ k z)) 2 (volume.restrict (ball x r)) :=
    fun k => memLp_euclideanNorm_of_eval (hDφm k)
  have hsumm : MemLp (fun z => ∑ k, euclideanNorm (Dφ k z)) 2 (volume.restrict (ball x r)) :=
    memLp_finsetSum _ fun k _ => hDφn k
  have hgm : MemLp g 2 (volume.restrict (ball x r)) :=
    (hD1m.add (hsumm.const_mul b)).add (memLp_const _)
  have hgr : scalarRms volume (ball x r) g ≤ B94 + b * ((d : ℝ) * L) + (b + (d : ℝ) * c3) := by
    have h3 : scalarRms volume (ball x r) (fun z => b * ∑ k, euclideanNorm (Dφ k z)) ≤
        b * ((d : ℝ) * L) := by
      have h := scalarRms_finset_sum_le Finset.univ hDφn (fun _ => b)
      rw [show (fun z => b * ∑ k, euclideanNorm (Dφ k z)) =
        fun z => ∑ k, b * euclideanNorm (Dφ k z) by funext z; rw [Finset.mul_sum]]
      refine h.trans ?_
      rw [abs_of_nonneg hb0, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hb0
      calc ∑ k, scalarRms volume (ball x r) (fun z => euclideanNorm (Dφ k z))
          ≤ ∑ _k : Fin d, L := Finset.sum_le_sum fun k _ => by
            rw [scalarRms_euclideanNorm_g10]; exact hDφ k
        _ = (d : ℝ) * L := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 : scalarRms volume (ball x r) (fun _ => b + (d : ℝ) * c3) ≤ b + (d : ℝ) * c3 :=
      scalarRms_le_of_abs_le (by positivity) fun z _ => by
        rw [abs_of_nonneg (by positivity)]
    have h5 : scalarRms volume (ball x r) (fun z => euclideanNorm (D1 z)) ≤ B94 := by
      rw [scalarRms_euclideanNorm_g10]; exact h94
    have h6 := scalarRms_add_le_of_memLp
      (f := fun z => euclideanNorm (D1 z) + b * ∑ k, euclideanNorm (Dφ k z))
      (g := fun _ => b + (d : ℝ) * c3) (hD1m.add (hsumm.const_mul b)) (memLp_const _)
    have h7 := scalarRms_add_le_of_memLp (f := fun z => euclideanNorm (D1 z))
      (g := fun z => b * ∑ k, euclideanNorm (Dφ k z)) hD1m (hsumm.const_mul b)
    exact h6.trans (add_le_add (h7.trans (add_le_add h5 h3)) h4)
  -- `MemLp` of the difference
  have hmeas : AEStronglyMeasurable (fun z => DxP t z y - greenTwoScaleExpansionGrad A
      (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y)
      (volume.restrict (ball x r)) := by
    have hD1a : AEStronglyMeasurable D1 (volume.restrict (ball x r)) :=
      (MemLp.of_eval h94m).aestronglyMeasurable
    have hDφa : ∀ k, AEStronglyMeasurable (Dφ k) (volume.restrict (ball x r)) :=
      fun k => (MemLp.of_eval (hDφm k)).aestronglyMeasurable
    have hcont1 : Continuous fun z => ξ - gradient f (z - y) :=
      continuous_const.sub ((continuous_gradient_g10 hf2).comp
        (continuous_id.sub continuous_const))
    have hcont2 : ∀ k, Continuous fun z => ξ k - coordinateDerivative k f (z - y) := fun k =>
      continuous_const.sub
        (((contDiff_coordinateDerivative_g10 A t k).continuous).comp
          (continuous_id.sub continuous_const))
    have hcont3 : ∀ k, Continuous fun z =>
        (φ k z - c k) • gradient (coordinateDerivative k f) (z - y) := fun k =>
      ((hφc k).sub continuous_const).smul ((continuous_gradient_g10
        (contDiff_coordinateDerivative_g10 A t k)).comp (continuous_id.sub continuous_const))
    have hrest : AEStronglyMeasurable (fun z => (ξ - gradient f (z - y)) +
        ∑ k, ((ξ k - coordinateDerivative k f (z - y)) • Dφ k z -
          (φ k z - c k) • gradient (coordinateDerivative k f) (z - y)))
        (volume.restrict (ball x r)) := by
      refine hcont1.aestronglyMeasurable.add ?_
      refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
      exact ((hcont2 k).aestronglyMeasurable.smul (hDφa k)).sub (hcont3 k).aestronglyMeasurable
    refine (hD1a.add hrest).congr (ae_of_all _ fun z => ?_)
    show D1 z + _ = _
    rw [hD1, hDφdef, hφ, hc, hf_def]
    beta_reduce
    rw [← correctedAffineGrad_sub_greenTwoScaleExpansionGrad S a A ξ t z y]
    exact sub_add_sub_cancel _ _ _
  refine ⟨?_, ?_⟩
  · refine hgm.of_le hmeas ?_
    filter_upwards [hptw] with z hz
    have hz0 : 0 ≤ g z := (Real.sqrt_nonneg _).trans hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz0]
    exact (norm_le_euclideanNorm_g10 _).trans hz
  · refine (vectorRms_le_scalarRms_of_ae_norm_le hgm hptw).trans (hgr.trans (le_of_eq ?_))
    rw [hb, hM, hc3, hE, hG]
    ring

end QSH
