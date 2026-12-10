import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Energy
import QuantitativeStochasticHomogenization.Ch03.Sec03.GrowthIteration
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34

/-!
# The elliptic Step 3: general pieces

Armstrong–Kuusi–Mourrat, the proof of (8.71) (Step 3 of the proof of Theorem 8.20, AKM.txt
21274–21426) and its elliptic repetition for (8.75) (AKM.txt 21443–21445). The pieces here do
not depend on the Green function; they are kept general so that the parabolic Step 3 can use
the same statements:

* `vectorRms_le_caccioppoli_of_solution`: the Caccioppoli inequality in `L̲²` form,
  `‖∇v‖_{L̲²(B_ρ(x))} ⩽ (C/ρ) ‖v - k‖_{L̲²(B_{2ρ}(x))}`, for every weak solution in `B_{2ρ}(x)`
  (the normalized form of `caccioppoli_ball`, as `caccioppoli_rms` for `A₁`);
* `norm_le_scalarRms_dot_sub_ball`: `r ‖η‖ ⩽ K ‖z ↦ η·(z - x)‖_{L̲²(B_r(x))}` (the step "the
  `L̲²` norm of a linear function controls its slope" between (8.94) and the bound on
  `∇P̄ - ξ`);
* `scalarRms_dot_le_affine_ball`: `‖z ↦ η·(z - x)‖_{L̲²(B_r(x))} ⩽ ‖z ↦ η·(z - x) + c‖_{L̲²(B_r(x))}`
  (the constant is removed by the symmetry `z - x ↦ x - z` of the ball);
* `norm_le_of_affine_eq_add`: if `η·(z - x) + c = h₁(z) + h₂(z)` on `B_ρ(x)`, then
  `ρ ‖η‖ ⩽ K (‖h₁‖_{L̲²(B_ρ(x))} + ‖h₂‖_{L̲²(B_ρ(x))})`.
-/

open MeasureTheory Set Filter
open QSH.Lemma415Energy

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Caccioppoli in `L̲²` form** for a weak solution `v` of `-∇·a∇v = 0` in `B_{2ρ}(x)` with
gradient `g`: `‖g‖_{L̲²(B_ρ(x))} ⩽ (64 √(Λ 2^d)/ρ) ‖v - k‖_{L̲²(B_{2ρ}(x))}` for every `k`. -/
theorem vectorRms_le_caccioppoli_of_solution (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) (x : Vec d)
    {ρ : ℝ} (hρ : 0 < ρ) {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : MemLp v 2 (volume.restrict (ball x (2 * ρ))))
    (hg : ∀ i, MemLp (fun z => g z i) 2 (volume.restrict (ball x (2 * ρ))))
    (hw : HasWeakGradient (ball x (2 * ρ)) v g)
    (hdiv : HasWeakDivergence (ball x (2 * ρ)) (fun z => (a z).mulVec (g z)) (fun _ => 0))
    (k : ℝ) :
    vectorRms volume (ball x ρ) g ≤
      caccioppoliRmsConstant d Λ / ρ * scalarRms volume (ball x (2 * ρ)) (fun z => v z - k) := by
  have hc := caccioppoli_ball hΛ a (z := x) hρ (by linarith : ρ < 2 * ρ) hv hg hw hdiv k
  rw [show 2 * ρ - ρ = ρ by ring] at hc
  have hV := volume_real_ball_pos' x hρ
  have hV2 : volume.real (ball x (2 * ρ)) = 2 ^ d * volume.real (ball x ρ) := by
    rw [volume_real_ball_eq_mul x (by positivity : 0 < 2 * ρ), volume_real_ball_eq_mul x hρ,
      mul_pow]
    ring
  have hK0 : 0 ≤ caccioppoliRmsConstant d Λ / ρ :=
    div_nonneg (caccioppoliRmsConstant_nonneg d Λ) hρ.le
  refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (mul_nonneg hK0 (scalarRms_nonneg _ _))
    two_ne_zero).1 ?_
  show vectorRms volume (ball x ρ) g ^ 2 ≤ (caccioppoliRmsConstant d Λ / ρ *
    scalarRms volume (ball x (2 * ρ)) (fun y => v y - k)) ^ 2
  have hΛ2 : 0 ≤ Λ * 2 ^ d := by have : (0 : ℝ) ≤ Λ := by linarith
                                 positivity
  rw [vectorRms_sq_eq, mul_pow, scalarRms_sq_eq, hV2, div_pow, caccioppoliRmsConstant, mul_pow,
    Real.sq_sqrt hΛ2]
  have hI0 : 0 ≤ ∫ y in ball x (2 * ρ), (v y - k) ^ 2 :=
    integral_nonneg fun y => sq_nonneg _
  calc (volume.real (ball x ρ))⁻¹ * ∫ y in ball x ρ, euclideanSq (g y)
      ≤ (volume.real (ball x ρ))⁻¹ *
          (4 * Λ * (32 / ρ) ^ 2 * ∫ y in ball x (2 * ρ), (v y - k) ^ 2) :=
        mul_le_mul_of_nonneg_left hc (inv_nonneg.2 hV.le)
    _ = 64 ^ 2 * (Λ * 2 ^ d) / ρ ^ 2 *
          ((2 ^ d * volume.real (ball x ρ))⁻¹ *
            ∫ y in ball x (2 * ρ), (v y - k) ^ 2) := by
        field_simp
        ring

/-- **The slope of a linear function from its `L̲²` norm**: there is `K` with
`r ‖η‖ ⩽ K ‖z ↦ η·(z - x)‖_{L̲²(B_r(x))}` for every `η`, `x` and `r > 0` (`‖·‖` the sup norm). -/
theorem norm_le_scalarRms_dot_sub_ball :
    ∃ K : ℝ, 0 < K ∧ ∀ (η x : Vec d) (r : ℝ), 0 < r →
      r * ‖η‖ ≤ K * scalarRms volume (ball x r) (fun z => dot η (z - x)) := by
  obtain ⟨K, hK, h⟩ := exists_norm_le_scalarRms_dot (d := d)
  refine ⟨K, hK, fun η x r hr => ?_⟩
  rw [scalarRms_ball_translate x r]
  simp only [add_sub_cancel_right]
  rw [scalarRms_dot_ball η hr]
  calc r * ‖η‖ ≤ r * (K * scalarRms volume (ball 0 1) (fun z => dot η z)) :=
        mul_le_mul_of_nonneg_left (h η) hr.le
    _ = K * (r * scalarRms volume (ball 0 1) (fun z => dot η z)) := by ring

/-! ## Affine functions on a ball -/

private theorem matrixEllipsoid_smul_one_e3 {c : ℝ} (hc : c ≠ 0) (R : ℝ) :
    matrixEllipsoid (c • (1 : Mat d)) R = ball 0 (|c| * R) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : euclideanNorm y < R := by simpa [ball] using hy
    show euclideanNorm (Matrix.toLin' (c • (1 : Mat d)) y - 0) < |c| * R
    rw [sub_zero, Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      euclideanNorm_smul_abs]
    exact mul_lt_mul_of_pos_left hy' (abs_pos.2 hc)
  · intro hx
    have hx' : euclideanNorm x < |c| * R := by simpa [ball] using hx
    refine ⟨c⁻¹ • x, ?_, ?_⟩
    · show euclideanNorm (c⁻¹ • x - 0) < R
      rw [sub_zero, euclideanNorm_smul_abs, abs_inv, inv_mul_lt_iff₀ (abs_pos.2 hc)]
      exact hx'
    · rw [Matrix.toLin'_apply, Matrix.smul_mulVec, Matrix.one_mulVec, smul_inv_smul₀ hc]

private theorem scalarRms_ball_neg_e3 (R : ℝ) (f : Vec d → ℝ) :
    scalarRms volume (ball (0 : Vec d) R) f =
      scalarRms volume (ball (0 : Vec d) R) (fun y => f ((-1 : ℝ) • y)) := by
  have hc : (-1 : ℝ) ≠ 0 := by norm_num
  have hdet : ((-1 : ℝ) • (1 : Mat d)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hc
  have h := matrixEllipsoid_smul_one_e3 (d := d) hc R
  rw [abs_neg, abs_one, one_mul] at h
  rw [← h, scalarRms_matrixEllipsoid_eq hdet]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [h]

private theorem dot_neg_one_smul_e3 (q y : Vec d) : dot q ((-1 : ℝ) • y) = - dot q y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The linear part of an affine function** has no larger `L̲²(B_r(x))` norm:
`‖z ↦ η·(z - x)‖ ⩽ ‖z ↦ η·(z - x) + c‖`. -/
theorem scalarRms_dot_le_affine_ball (η x : Vec d) (r c : ℝ) :
    scalarRms volume (ball x r) (fun z => dot η (z - x)) ≤
      scalarRms volume (ball x r) (fun z => dot η (z - x) + c) := by
  rw [scalarRms_ball_translate x r, scalarRms_ball_translate x r]
  simp only [add_sub_cancel_right]
  have h1 : scalarRms volume (ball (0 : Vec d) r) (fun z => -dot η z + c) =
      scalarRms volume (ball (0 : Vec d) r) (fun z => dot η z + c) := by
    rw [scalarRms_ball_neg_e3 r (fun z => dot η z + c)]
    congr 1
    funext y
    rw [dot_neg_one_smul_e3]
  have e : (fun z => dot η z) =
      fun z => (1 / 2 : ℝ) * (dot η z + c) + (-1 / 2 : ℝ) * (-dot η z + c) := by
    funext z
    ring
  have hm : MemLp (fun z => dot η z + c) 2 (volume.restrict (ball (0 : Vec d) r)) :=
    (memLp_dot_ball η r).add (memLp_const c)
  have hm' : MemLp (fun z => -dot η z + c) 2 (volume.restrict (ball (0 : Vec d) r)) :=
    (memLp_dot_ball η r).neg.add (memLp_const c)
  rw [e]
  refine (scalarRms_add_le (hm.const_mul _) (hm'.const_mul _)).trans ?_
  rw [scalarRms_const_mul, scalarRms_const_mul, h1]
  norm_num
  linarith

/-- **The slope from an affine decomposition** (the step from (8.94) to the bound on `∇P̄ - ξ`
in Step 3): with `K` of `norm_le_scalarRms_dot_sub_ball`, if `η·(z - x) + c = h₁(z) + h₂(z)` for
almost every `z ∈ B_ρ(x)`, then `ρ ‖η‖ ⩽ K (‖h₁‖_{L̲²(B_ρ(x))} + ‖h₂‖_{L̲²(B_ρ(x))})`. -/
theorem norm_le_of_affine_eq_add :
    ∃ K : ℝ, 0 < K ∧ ∀ (η x : Vec d) (ρ c : ℝ) (h₁ h₂ : Vec d → ℝ), 0 < ρ →
      MemLp h₁ 2 (volume.restrict (ball x ρ)) → MemLp h₂ 2 (volume.restrict (ball x ρ)) →
      (∀ᵐ z ∂(volume.restrict (ball x ρ)), dot η (z - x) + c = h₁ z + h₂ z) →
      ρ * ‖η‖ ≤ K * (scalarRms volume (ball x ρ) h₁ + scalarRms volume (ball x ρ) h₂) := by
  obtain ⟨K, hK, h⟩ := norm_le_scalarRms_dot_sub_ball (d := d)
  refine ⟨K, hK, fun η x ρ c h₁ h₂ hρ hm₁ hm₂ hrep => ?_⟩
  refine (h η x ρ hρ).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
  refine (scalarRms_dot_le_affine_ball η x ρ c).trans ?_
  have heq : scalarRms volume (ball x ρ) (fun z => dot η (z - x) + c) =
      scalarRms volume (ball x ρ) (fun z => h₁ z + h₂ z) := by
    unfold scalarRms
    congr 1
    exact average_congr (hrep.mono fun z hz => by simp only; rw [hz])
  rw [heq]
  exact scalarRms_add_le hm₁ hm₂

end QSH
