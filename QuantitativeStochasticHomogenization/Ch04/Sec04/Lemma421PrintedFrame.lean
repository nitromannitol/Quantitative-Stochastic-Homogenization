import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep6
import QuantitativeStochasticHomogenization.Ch04.Sec04.MatchedColumnGaussian
import QuantitativeStochasticHomogenization.Ch04.Sec01.Lemma44

/-!
# Lemma 4.21, Step 6: the columns `∇u_j` span `∇A₁` and satisfy the frame bound

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 4.21, Step 6 (AKM 10461-10473): "Since by (4.88), we have that `r ⩾ Y_γs` implies
`dim(V_r^δ/ℝ) = dim(A₁/ℝ) = d`, we deduce that `T` is within `O_s(C r^{−γ})` of an isometry."

The hypotheses `hspan`, `hmem` and `hlow` of `localizationDistance491_le_of_matched'` for the
columns `G_j = √Φ_r ∇u_j` (`u_j = T(w_j) ∈ A₁`), from two inputs:
* the description of `A₁` of Theorem 3.8 for `k = 1` (`J1Structure`: the gradients of `A₁` are
  the corrected affine gradients, and every corrected affine gradient is one);
* the Gaussian Gram lower bound `m |c|² ≤ ∫_{B_T} Φ_r |∑ c_j ∇u_j|²` (from `heatGram_lower_bound`
  when the `u_j − x_j` are sublinear at scale `r`).

The dimension count `dim(A₁/ℝ) = d` is the linear algebra here: the Gram bound makes the slopes of
the `u_j` linearly independent, hence a basis, so every element of `A₁` is a combination of the
`u_j` (`hspan`); every combination is the gradient of an element of `A₁` (`hmem`); and the frame
bound is `(√m / d) ∑ |c_j| ≤ ‖∑ c_j G_j‖` (`hlow`, by `mul_sum_abs_le_norm_sum_scaledFieldTuple`).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {T r : ℝ}

/-- The corrected affine gradient is linear in the slope. -/
theorem correctedAffineGrad_sum {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (H : HomogenizationData P) (a : CoefficientField d Λ) (c : Vec d) (ξ : Fin d → Vec d)
    (x : Vec d) :
    correctedAffineGrad H a (∑ i, c i • ξ i) x = ∑ i, c i • correctedAffineGrad H a (ξ i) x := by
  unfold correctedAffineGrad
  simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]

theorem correctedAffineGrad_zero {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (H : HomogenizationData P) (a : CoefficientField d Λ) (x : Vec d) :
    correctedAffineGrad H a 0 x = 0 := by
  simp [correctedAffineGrad]

/-- The rescaled gradient of an element of `A₁` whose gradient is, on `B_T`, a combination of the
gradients of the `u_i`, is the same combination of the columns `√Φ_r ∇u_i`. -/
theorem heatTuple_ballGrad_eq_sum {Λ : ℝ} {a : CoefficientField d Λ} (hr : r ≠ 0)
    (w : HarmonicA1 a) (u : Fin d → HarmonicA1 a) (c : Vec d)
    (hw : ∀ᵐ x ∂ballMeasure (0 : Vec d) T, w.grad x = ∑ i, c i • (u i).grad x) :
    heatTuple hr (w.ballGrad 0 T) = ∑ i, c i • heatTuple hr ((u i).ballGrad 0 T) := by
  have h := scaled_ballGrad_eq_sum hr w (fun i => (u i).grad)
    (fun i k => (u i).memLp_grad_ball k) c hw
  have e : heatTuple hr (w.ballGrad 0 T) =
      WithLp.toLp 2 (fun k => scaleLp hr (w.ballGrad 0 T k)) := rfl
  rw [e, h, WithLp.toLp_sum]
  rfl

/-- **The columns `√Φ_r ∇u_j` give the hypotheses `hspan`, `hmem`, `hlow` of Step 6** from the
description of `A₁` (`J1Structure`) and the Gaussian Gram lower bound
`m |c|² ≤ ∫_{B_T} Φ_r |∑ c_j ∇u_j|²`, `m > 0`; the frame constant is `√m / d`. -/
theorem matchedColumns_of_gram {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {H : HomogenizationData P} {a : CoefficientField d Λ} (hJ : J1Structure H a) (hd : 0 < d)
    (hr : r ≠ 0) (u : Fin d → HarmonicA1 a) {m : ℝ} (hm : 0 < m)
    (hgram : ∀ c : Vec d, m * euclideanSq c ≤
      ∫ x in ball (0 : Vec d) T, heatKernel 0 r x * euclideanSq (∑ i, c i • (u i).grad x)) :
    (∀ w : HarmonicA1 a, ∃ c : Vec d,
      heatTuple hr (w.ballGrad 0 T) = ∑ i, c i • heatTuple hr ((u i).ballGrad 0 T)) ∧
    (∀ c : Vec d, ∃ w : HarmonicA1 a,
      heatTuple hr (w.ballGrad 0 T) = ∑ i, c i • heatTuple hr ((u i).ballGrad 0 T)) ∧
    (∀ c : Vec d, Real.sqrt m / d * ∑ i, |c i| ≤
      ‖∑ i, c i • heatTuple hr ((u i).ballGrad 0 T)‖) := by
  -- the slopes of the `u_i`
  choose ξ hξ using fun i => hJ.liouville (u i)
  have hall : ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i, (u i).grad x = correctedAffineGrad H a (ξ i) x :=
    ae_all_iff.2 hξ
  -- a combination of the `u_i` has the combined slope
  have hcomb : ∀ c : Vec d, ∀ᵐ x ∂(volume : Measure (Vec d)),
      ∑ i, c i • (u i).grad x = correctedAffineGrad H a (∑ i, c i • ξ i) x := fun c => by
    filter_upwards [hall] with x hx
    rw [correctedAffineGrad_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]
  -- the slope map `c ↦ ∑ c_i ξ_i` is injective, hence surjective
  let L : Vec d →ₗ[ℝ] Vec d :=
    { toFun := fun c => ∑ i, c i • ξ i
      map_add' := fun c c' => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun t c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun c hc => ?_
    have hc' : ∑ i, c i • ξ i = 0 := hc
    have h0 : ∫ x in ball (0 : Vec d) T, heatKernel 0 r x *
        euclideanSq (∑ i, c i • (u i).grad x) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [ae_restrict_of_ae (hcomb c)] with x hx
      rw [hx, hc', correctedAffineGrad_zero]
      simp [euclideanSq, dot]
    have h1 := hgram c
    rw [h0] at h1
    have h2 : euclideanSq c = 0 :=
      le_antisymm (by nlinarith [zero_le_euclideanSq c]) (zero_le_euclideanSq c)
    funext j
    have h3 : ∑ i, c i ^ 2 = 0 := by rw [← euclideanSq_eq_sum_coord_sq]; exact h2
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (c i))).1 h3 j
      (Finset.mem_univ j)
    simpa using this
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
  refine ⟨fun w => ?_, fun c => ?_, fun c => ?_⟩
  · obtain ⟨η, hη⟩ := hJ.liouville w
    obtain ⟨c, hc⟩ := hsurj η
    have hc' : ∑ i, c i • ξ i = η := hc
    refine ⟨c, heatTuple_ballGrad_eq_sum hr w u c (ae_restrict_of_ae ?_)⟩
    filter_upwards [hη, hcomb c] with x h1 h2
    rw [h1, h2, hc']
  · obtain ⟨w, hw⟩ := hJ.exists_affine (∑ i, c i • ξ i)
    refine ⟨w, heatTuple_ballGrad_eq_sum hr w u c (ae_restrict_of_ae ?_)⟩
    filter_upwards [hcomb c] with x hx
    rw [hw, hx]
  · have hlow := mul_sum_abs_le_norm_sum_scaledFieldTuple (z := (0 : Vec d)) (T := T) hr hd
      (fun i => (u i).grad) (fun i k => (u i).memLp_grad_ball k) hm.le hgram c
    refine hlow.trans ?_
    have e : ∑ i, c i • heatTuple hr ((u i).ballGrad 0 T) =
        WithLp.toLp 2 (∑ i, c i • scaledFieldTuple hr ((u i).grad)
          (fun k => (u i).memLp_grad_ball k)) := by
      rw [WithLp.toLp_sum]
      rfl
    rw [e]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    exact PiLp.norm_apply_le (WithLp.toLp 2 _) k

end QSH
