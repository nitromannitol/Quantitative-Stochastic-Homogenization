import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineEstimate
import QuantitativeStochasticHomogenization.Ch03.Sec03.LinearChangeOfVariables
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicExpansionRoot
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicExpansionBall
import QuantitativeStochasticHomogenization.Ch04.Sec01.BaseExponent
import QuantitativeStochasticHomogenization.Ch04.Sec01.J1HeatSharpBound
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import EllipticRegularity.Parabolic.Rescale.SpatialRestrict
import EllipticRegularity.Parabolic.Rescale.AffineMeasure
import EllipticRegularity.Parabolic.Energy.Slab

/-!
# Affine approximation of caloric functions of a constant symmetric matrix

For a constant symmetric `A` with `1 ≤ A ≤ Λ`, write `A = M Mᵀ`. The linear change of variables
`v (y, t) = w (M y, t)` turns a weak solution of `∂ₜ w - ∇·(A ∇ w) = 0` into a weak solution of the
heat equation on `B_ρ × (-ρ², 0]`, `ρ = r / √Λ`, and the identity-coefficient affine estimate
transfers back to `Q_s`, `s ≤ ρ / 2`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Norm facts for `M Mᵀ = A` with `1 ≤ A ≤ Λ` -/

theorem dot_mulVec_eq_dot_transpose_mulVec (M : Mat d) (x y : Vec d) :
    dot (M.mulVec x) y = dot x (M.transpose.mulVec y) := by
  change dotProduct (M.mulVec x) y = dotProduct x (M.transpose.mulVec y)
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

/-- `|Mᵀ x|² = x · A x` for `A = M Mᵀ`. -/
theorem euclideanSq_transpose_mulVec_eq {M A : Mat d} (hA : M * M.transpose = A) (x : Vec d) :
    euclideanSq (M.transpose.mulVec x) = dot x (A.mulVec x) := by
  unfold euclideanSq
  rw [dot_mulVec_eq_dot_transpose_mulVec M.transpose x (M.transpose.mulVec x),
    Matrix.transpose_transpose, Matrix.mulVec_mulVec, hA]

/-- `|M y|² ≤ Λ |y|²` when `M Mᵀ ≤ Λ`. -/
theorem euclideanSq_mulVec_le_of_mul_transpose {M A : Mat d} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hA : M * M.transpose = A)
    (hb : HomogenizedMatrixBounds A Λ) (y : Vec d) :
    euclideanSq (M.mulVec y) ≤ Λ * euclideanSq y := by
  set x := M.mulVec y with hx
  have h1 : euclideanSq (M.transpose.mulVec x) ≤ Λ * euclideanSq x := by
    rw [euclideanSq_transpose_mulVec_eq hA]; exact (hb x).2
  have h2 : euclideanSq x = dot y (M.transpose.mulVec x) := by
    unfold euclideanSq
    rw [hx, dot_mulVec_eq_dot_transpose_mulVec]
  have h3 := dot_sq_le_euclideanSq_mul y (M.transpose.mulVec x)
  have hs : 0 ≤ euclideanSq x := euclideanSq_nonneg x
  have hq : 0 ≤ euclideanSq y := euclideanSq_nonneg y
  have h4 : euclideanSq x * euclideanSq x ≤ (Λ * euclideanSq y) * euclideanSq x := by
    calc euclideanSq x * euclideanSq x = dot y (M.transpose.mulVec x) ^ 2 := by rw [← h2]; ring
      _ ≤ euclideanSq y * euclideanSq (M.transpose.mulVec x) := h3
      _ ≤ euclideanSq y * (Λ * euclideanSq x) := mul_le_mul_of_nonneg_left h1 hq
      _ = (Λ * euclideanSq y) * euclideanSq x := by ring
  rcases hs.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h4 hpos

/-- `|y|² ≤ |M y|²` when `M Mᵀ ≥ 1`. -/
theorem euclideanSq_le_mulVec {M A : Mat d} {Λ : ℝ} (hdet : M.det ≠ 0)
    (hA : M * M.transpose = A) (hb : HomogenizedMatrixBounds A Λ) (y : Vec d) :
    euclideanSq y ≤ euclideanSq (M.mulVec y) := by
  have hdetT : IsUnit M.transpose.det := by
    rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hdet
  set z := M.transpose⁻¹.mulVec y with hz
  have hzy : M.transpose.mulVec z = y := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  have h1 : euclideanSq z ≤ euclideanSq y := by
    calc euclideanSq z ≤ dot z (A.mulVec z) := (hb z).1
      _ = euclideanSq (M.transpose.mulVec z) := (euclideanSq_transpose_mulVec_eq hA z).symm
      _ = euclideanSq y := by rw [hzy]
  have h2 : euclideanSq y = dot z (M.mulVec y) := by
    have := dot_mulVec_eq_dot_transpose_mulVec M.transpose z y
    rw [Matrix.transpose_transpose, hzy] at this
    exact this
  have h3 := dot_sq_le_euclideanSq_mul z (M.mulVec y)
  have hs : 0 ≤ euclideanSq (M.mulVec y) := euclideanSq_nonneg _
  have hq : 0 ≤ euclideanSq y := euclideanSq_nonneg y
  have h4 : euclideanSq y * euclideanSq y ≤ euclideanSq y * euclideanSq (M.mulVec y) := by
    calc euclideanSq y * euclideanSq y = dot z (M.mulVec y) ^ 2 := by rw [← h2]; ring
      _ ≤ euclideanSq z * euclideanSq (M.mulVec y) := h3
      _ ≤ euclideanSq y * euclideanSq (M.mulVec y) := mul_le_mul_of_nonneg_right h1 hs
  rcases hq.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hs
  · exact le_of_mul_le_mul_left h4 hpos

/-! ### The spatial change of variables `y ↦ M y` -/

theorem matrixCLE_measurableEmbedding (M : Mat d) (hdet : M.det ≠ 0) :
    MeasurableEmbedding (matrixCLE M hdet) :=
  (matrixCLE M hdet).toHomeomorph.measurableEmbedding

theorem map_restrict_matrixCLE (M : Mat d) (hdet : M.det ≠ 0) (S : Set (Vec d)) :
    (volume.restrict S).map (matrixCLE M hdet) =
      ENNReal.ofReal |(M.det)⁻¹| • volume.restrict (matrixCLE M hdet '' S) :=
  map_restrict_matrixMeasurableEquiv hdet S

theorem setIntegral_comp_matrixCLE_of_zero_off (M : Mat d) (hdet : M.det ≠ 0)
    {U V K : Set (Vec d)} (hMV : matrixCLE M hdet '' V ⊆ U) (hK : IsCompact K)
    (hKV : K ⊆ matrixCLE M hdet '' V) {H : Vec d → ℝ} (hH : ∀ x, x ∉ K → H x = 0) :
    ∫ y in V, H (M.mulVec y) = |M.det|⁻¹ * ∫ x in U, H x := by
  have h := PDE.Parabolic.Rescale.integral_comp_of_map_eq_smul
    (matrixCLE_measurableEmbedding M hdet) (map_restrict_matrixCLE M hdet V) H
  rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv,
    PDE.Parabolic.Rescale.setIntegral_eq_of_zero_off hMV hK hKV hH] at h
  exact h

theorem integrableOn_comp_matrixCLE (M : Mat d) (hdet : M.det ≠ 0) {U V : Set (Vec d)}
    (hMV : matrixCLE M hdet '' V ⊆ U) {H : Vec d → ℝ} (hH : IntegrableOn H U) :
    IntegrableOn (fun y => H (M.mulVec y)) V :=
  PDE.Parabolic.Rescale.integrable_comp_of_map_eq_smul (matrixCLE_measurableEmbedding M hdet)
    ENNReal.ofReal_ne_top (map_restrict_matrixCLE M hdet V) (hH.mono_set hMV)

/-- The coordinate derivative of `φ ∘ M⁻¹` pulled back along `M`. -/
theorem fderiv_basisVec_comp_matrixCLE (M : Mat d) (hdet : M.det ≠ 0) {φ' : Vec d → ℝ}
    (hφ' : ContDiff ℝ 1 φ') (i : Fin d) (y : Vec d) :
    fderiv ℝ (fun z => φ' (M.mulVec z)) y (PDE.basisVec i) =
      ∑ j, M j i * fderiv ℝ φ' (M.mulVec y) (PDE.basisVec j) := by
  have hdiff : DifferentiableAt ℝ φ' (matrixCLE M hdet y) :=
    (hφ'.differentiable (by norm_num)).differentiableAt
  have hF : HasFDerivAt (φ' ∘ matrixCLE M hdet)
      ((fderiv ℝ φ' (matrixCLE M hdet y)).comp (matrixCLE M hdet : Vec d →L[ℝ] Vec d)) y :=
    hdiff.hasFDerivAt.comp y (matrixCLE M hdet).hasFDerivAt
  have hvec : M.mulVec (PDE.basisVec i) = ∑ j, M j i • PDE.basisVec j := by
    funext k
    simp [PDE.basisVec, Finset.sum_apply, Pi.single_apply]
  have h1 : fderiv ℝ (fun z => φ' (M.mulVec z)) y =
      (fderiv ℝ φ' (matrixCLE M hdet y)).comp (matrixCLE M hdet : Vec d →L[ℝ] Vec d) :=
    hF.fderiv
  rw [h1]
  change fderiv ℝ φ' (M.mulVec y) (M.mulVec (PDE.basisVec i)) = _
  rw [hvec, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- **Spatial linear change of variables for weak gradients.** -/
theorem hasWeakGradientOn_comp_matrixCLE (M : Mat d) (hdet : M.det ≠ 0) {U V : Set (Vec d)}
    (hMV : matrixCLE M hdet '' V ⊆ U) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict U))
    (hDf : ∀ i, MemLp (fun x => Df x i) 2 (volume.restrict U))
    (h : PDE.HasWeakGradientOn U f Df) :
    PDE.HasWeakGradientOn V (fun y => f (M.mulVec y))
      (fun y => M.transpose.mulVec (Df (M.mulVec y))) := by
  intro i φ hφ hc hsub
  set φ' : Vec d → ℝ := φ ∘ (matrixCLE M hdet).symm with hφ'
  have hφ'smooth : ContDiff ℝ (⊤ : ℕ∞) φ' := hφ.comp (matrixCLE M hdet).symm.contDiff
  have hφ'c : HasCompactSupport φ' :=
    hc.comp_homeomorph (matrixCLE M hdet).symm.toHomeomorph
  have hφ'1 : ContDiff ℝ 1 φ' := hφ'smooth.of_le (by exact_mod_cast le_top)
  have htsub : tsupport φ' ⊆ matrixCLE M hdet '' V := by
    intro x hx
    have hx' : x ∈ (matrixCLE M hdet).symm.toHomeomorph ⁻¹' tsupport φ :=
      (Set.ext_iff.mp (tsupport_comp_eq_preimage φ (matrixCLE M hdet).symm.toHomeomorph) x).mp hx
    exact ⟨(matrixCLE M hdet).symm x, hsub hx', (matrixCLE M hdet).apply_symm_apply x⟩
  have hKc : IsCompact (tsupport φ') := hφ'c.isCompact
  have hcomp : ∀ y, φ' (M.mulVec y) = φ y := fun y => by
    change φ ((matrixCLE M hdet).symm (matrixCLE M hdet y)) = φ y
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hφeq : φ = fun z => φ' (M.mulVec z) := funext fun z => (hcomp z).symm
  have hφ'mem : MemLp φ' 2 (volume.restrict U) :=
    hφ'smooth.continuous.memLp_of_hasCompactSupport hφ'c
  have hdφ'mem : ∀ j, MemLp (fun x => fderiv ℝ φ' x (PDE.basisVec j)) 2 (volume.restrict U) :=
    fun j => ((hφ'smooth.continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport (hφ'c.fderiv_apply ℝ _)
  have hG : ∀ j, IntegrableOn (fun x => f x * fderiv ℝ φ' x (PDE.basisVec j)) U :=
    fun j => hf.integrable_mul (hdφ'mem j)
  have hH : ∀ j, IntegrableOn (fun x => Df x j * φ' x) U :=
    fun j => (hDf j).integrable_mul hφ'mem
  have hGz : ∀ j, ∀ x, x ∉ tsupport φ' →
      f x * fderiv ℝ φ' x (PDE.basisVec j) = 0 := fun j x hx => by
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx]
  have hHz : ∀ j, ∀ x, x ∉ tsupport φ' → Df x j * φ' x = 0 := fun j x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hL : ∫ y in V, f (M.mulVec y) * fderiv ℝ φ y (PDE.basisVec i) =
      ∑ j, M j i * (|M.det|⁻¹ * ∫ x in U, f x * fderiv ℝ φ' x (PDE.basisVec j)) := by
    have hrw : ∀ y, f (M.mulVec y) * fderiv ℝ φ y (PDE.basisVec i) =
        ∑ j, M j i * (f (M.mulVec y) * fderiv ℝ φ' (M.mulVec y) (PDE.basisVec j)) := by
      intro y
      rw [hφeq, fderiv_basisVec_comp_matrixCLE M hdet hφ'1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrw]
    rw [integral_finsetSum _ (fun j _ =>
      (integrableOn_comp_matrixCLE M hdet hMV (hG j)).const_mul (M j i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    congr 1
    exact setIntegral_comp_matrixCLE_of_zero_off M hdet hMV hKc htsub (hGz j)
  have hR : ∫ y in V, (M.transpose.mulVec (Df (M.mulVec y))) i * φ y =
      ∑ j, M j i * (|M.det|⁻¹ * ∫ x in U, Df x j * φ' x) := by
    have hrw : ∀ y, (M.transpose.mulVec (Df (M.mulVec y))) i * φ y =
        ∑ j, M j i * (Df (M.mulVec y) j * φ' (M.mulVec y)) := by
      intro y
      rw [hcomp y, Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp [Matrix.transpose_apply]; ring
    simp_rw [hrw]
    rw [integral_finsetSum _ (fun j _ =>
      (integrableOn_comp_matrixCLE M hdet hMV (hH j)).const_mul (M j i))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]
    congr 1
    exact setIntegral_comp_matrixCLE_of_zero_off M hdet hMV hKc htsub (hHz j)
  have hj : ∀ j, ∫ x in U, f x * fderiv ℝ φ' x (PDE.basisVec j) = -∫ x in U, Df x j * φ' x :=
    fun j => h j φ' hφ'smooth hφ'c (htsub.trans hMV)
  change ∫ y in V, f (M.mulVec y) * fderiv ℝ φ y (PDE.basisVec i) =
    -∫ y in V, (M.transpose.mulVec (Df (M.mulVec y))) i * φ y
  rw [hL, hR]
  simp_rw [hj, mul_neg, Finset.sum_neg_distrib]

/-! ### The space-time change of variables `(y, t) ↦ (M y, t)` -/

/-- The continuous linear equivalence `(y, t) ↦ (M y, t)`. -/
def matrixCylCLE (M : Mat d) (hdet : M.det ≠ 0) : (Vec d × ℝ) ≃L[ℝ] (Vec d × ℝ) :=
  (matrixCLE M hdet).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem matrixCylCLE_apply (M : Mat d) (hdet : M.det ≠ 0) (z : Vec d × ℝ) :
    matrixCylCLE M hdet z = (M.mulVec z.1, z.2) := rfl

theorem matrixCylCLE_measurableEmbedding (M : Mat d) (hdet : M.det ≠ 0) :
    MeasurableEmbedding (matrixCylCLE M hdet) :=
  (matrixCylCLE M hdet).toHomeomorph.measurableEmbedding

theorem map_volume_matrixCylCLE (M : Mat d) (hdet : M.det ≠ 0) :
    (volume : Measure (Vec d × ℝ)).map (matrixCylCLE M hdet) =
      ENNReal.ofReal |(M.det)⁻¹| • volume := by
  have he : (volume : Measure (Vec d)).map (matrixCLE M hdet) =
      ENNReal.ofReal |(M.det)⁻¹| • volume := by
    have h := map_restrict_matrixCLE M hdet univ
    rwa [Measure.restrict_univ, Set.image_univ_of_surjective (matrixCLE M hdet).surjective,
      Measure.restrict_univ] at h
  have hG : (matrixCylCLE M hdet : Vec d × ℝ → Vec d × ℝ) = Prod.map (matrixCLE M hdet) id := rfl
  rw [Measure.volume_eq_prod, hG,
    ← Measure.map_prod_map _ _ (matrixCLE_measurableEmbedding M hdet).measurable measurable_id,
    he, Measure.map_id, Measure.prod_smul_left]

theorem map_restrict_matrixCylCLE (M : Mat d) (hdet : M.det ≠ 0) (S : Set (Vec d × ℝ)) :
    ((volume : Measure (Vec d × ℝ)).restrict S).map (matrixCylCLE M hdet) =
      ENNReal.ofReal |(M.det)⁻¹| • (volume : Measure (Vec d × ℝ)).restrict
        (matrixCylCLE M hdet '' S) := by
  rw [PDE.Parabolic.Rescale.map_restrict_of_embedding (matrixCylCLE_measurableEmbedding M hdet),
    map_volume_matrixCylCLE, Measure.restrict_smul]

theorem matrixCylCLE_image_prod (M : Mat d) (hdet : M.det ≠ 0) (V : Set (Vec d)) (J : Set ℝ) :
    matrixCylCLE M hdet '' (V ×ˢ J) = (matrixCLE M hdet '' V) ×ˢ J := by
  have hG : (matrixCylCLE M hdet : Vec d × ℝ → Vec d × ℝ) = Prod.map (matrixCLE M hdet) id := rfl
  have h := Set.prod_image_image_eq (m₁ := matrixCLE M hdet) (m₂ := (id : ℝ → ℝ)) (s := V)
    (t := J)
  rw [Set.image_id] at h
  exact h.symm

/-- The space-time `L²` transfer along `(y, t) ↦ (M y, t)`. -/
theorem memLp_comp_matrixCylCLE (M : Mat d) (hdet : M.det ≠ 0) {U V : Set (Vec d)} {I J : Set ℝ}
    (hMV : matrixCLE M hdet '' V ⊆ U) (hJI : J ⊆ I) {g : Vec d × ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (U ×ˢ I))) :
    MemLp (fun z => g (matrixCylCLE M hdet z)) 2 (volume.restrict (V ×ˢ J)) := by
  have hsub : matrixCylCLE M hdet '' (V ×ˢ J) ⊆ U ×ˢ I := by
    rw [matrixCylCLE_image_prod]; exact prod_mono hMV hJI
  exact PDE.Parabolic.Rescale.memLp_comp_of_map_eq_smul (matrixCylCLE_measurableEmbedding M hdet)
    ENNReal.ofReal_ne_top (map_restrict_matrixCylCLE M hdet _)
    (hg.mono_measure (Measure.restrict_mono hsub le_rfl))

/-- The parabolic energy function `v (y, t) = w (M y, t)` on `V × J`. -/
def matrixParH1 (M : Mat d) (hdet : M.det ≠ 0) {U V : Set (Vec d)} {I J : Set ℝ}
    (hU : MeasurableSet U) (hMV : matrixCLE M hdet '' V ⊆ U)
    (hJI : J ⊆ I) (w : PDE.ParH1Function U I) : PDE.ParH1Function V J where
  toFun := fun z => w.toFun (matrixCylCLE M hdet z)
  grad := fun z => M.transpose.mulVec (w.grad (matrixCylCLE M hdet z))
  memL2 := memLp_comp_matrixCylCLE M hdet hMV hJI w.memL2
  gradMemL2 i := by
    have hgj : ∀ j, MemLp (fun z => w.grad (matrixCylCLE M hdet z) j) 2
        (volume.restrict (V ×ˢ J)) := fun j =>
      memLp_comp_matrixCylCLE M hdet hMV hJI (w.gradMemL2 j)
    have heq : (fun z => (M.transpose.mulVec (w.grad (matrixCylCLE M hdet z))) i) =
        fun z => ∑ j, M j i * w.grad (matrixCylCLE M hdet z) j := by
      funext z
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [heq]
    exact memLp_finsetSum Finset.univ fun j _ => (hgj j).const_mul (M j i)
  sliceWeakGradient := by
    have hμ : (volume : Measure ℝ).restrict J ≤ (volume : Measure ℝ).restrict I :=
      Measure.restrict_mono hJI le_rfl
    have h1 := PDE.Parabolic.Energy.ae_slice_memLp hU w.memL2
    have h3 := ae_all_iff.2 fun i => PDE.Parabolic.Energy.ae_slice_memLp hU (w.gradMemL2 i)
    filter_upwards [ae_mono hμ h1, ae_mono hμ h3, ae_mono hμ w.sliceWeakGradient]
      with t ht1 ht3 ht4
    exact hasWeakGradientOn_comp_matrixCLE M hdet hMV
      ((memLp_indicator_iff_restrict hU).1 ht1)
      (fun j => (memLp_indicator_iff_restrict hU).1 (ht3 j)) ht4
  sliceL2loc t ht K hK hKV :=
    PDE.Parabolic.Rescale.memLp_comp_of_map_eq_smul (matrixCLE_measurableEmbedding M hdet)
      ENNReal.ofReal_ne_top (map_restrict_matrixCLE M hdet K)
      (w.sliceL2loc t (hJI ht) _ (hK.image (matrixCLE M hdet).continuous)
        ((image_mono hKV).trans hMV))
  weakCont ψ hψ := by
    obtain ⟨hψL2, K, hK, hKV, hK0⟩ := hψ
    set ψ' : Vec d → ℝ := ψ ∘ (matrixCLE M hdet).symm with hψ'
    have hcomp : ∀ y, ψ' (M.mulVec y) = ψ y := fun y => by
      change ψ ((matrixCLE M hdet).symm (matrixCLE M hdet y)) = ψ y
      rw [ContinuousLinearEquiv.symm_apply_apply]
    have hψ'mem : MemLp ψ' 2 (volume.restrict (matrixCLE M hdet '' V)) := by
      refine PDE.Parabolic.Rescale.memLp_of_comp_of_map_eq_smul
        (matrixCLE_measurableEmbedding M hdet)
        (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hdet))).ne'
        ENNReal.ofReal_ne_top (map_restrict_matrixCLE M hdet V) ?_
      have : ψ' ∘ matrixCLE M hdet = ψ := funext hcomp
      rw [this]; exact hψL2
    have hL2c : PDE.IsL2c U ψ' := by
      refine PDE.Parabolic.Rescale.isL2c_mono_set hMV ?_
      refine ⟨hψ'mem, matrixCLE M hdet '' K, hK.image (matrixCLE M hdet).continuous,
        image_mono hKV, fun x hx => ?_⟩
      exact hK0 _ fun hmem => hx ⟨_, hmem, (matrixCLE M hdet).apply_symm_apply x⟩
    have h := (w.weakCont ψ' hL2c).mono hJI
    refine (h.const_smul |M.det|⁻¹).congr fun t _ => ?_
    have hz : ∀ x, x ∉ matrixCLE M hdet '' K → w.toFun (x, t) * ψ' x = 0 := fun x hx => by
      have : ψ' x = 0 := hK0 _ fun hmem => hx ⟨_, hmem, (matrixCLE M hdet).apply_symm_apply x⟩
      simp [this]
    have key := setIntegral_comp_matrixCLE_of_zero_off M hdet hMV
      (hK.image (matrixCLE M hdet).continuous) (image_mono hKV)
      (H := fun x => w.toFun (x, t) * ψ' x) hz
    show ∫ x in V, w.toFun (M.mulVec x, t) * ψ x = |M.det|⁻¹ • ∫ x in U, w.toFun (x, t) * ψ' x
    rw [smul_eq_mul, ← key]
    simp only [hcomp]

/-- The pullback `ψ ∘ (M × id)⁻¹` of a test function on `V × J` to `U × I`. -/
def matrixPullTest (M : Mat d) (hdet : M.det ≠ 0) {U V : Set (Vec d)} {I J : Set ℝ}
    (hMV : matrixCLE M hdet '' V ⊆ U) (hJI : J ⊆ I)
    (ψ : PDE.ParTestFunction V (interior J)) : PDE.ParTestFunction U (interior I) where
  toFun := ψ.toFun ∘ (matrixCylCLE M hdet).symm
  contDiff := ψ.contDiff.comp (matrixCylCLE M hdet).symm.contDiff
  hasCompactSupport :=
    ψ.hasCompactSupport.comp_homeomorph (matrixCylCLE M hdet).symm.toHomeomorph
  tsupport_subset := by
    intro w hw
    have hw' : w ∈ (matrixCylCLE M hdet).symm.toHomeomorph ⁻¹' tsupport ψ.toFun :=
      (Set.ext_iff.mp
        (tsupport_comp_eq_preimage ψ.toFun (matrixCylCLE M hdet).symm.toHomeomorph) w).mp hw
    have hz := ψ.tsupport_subset hw'
    have h1 : matrixCylCLE M hdet ((matrixCylCLE M hdet).symm w) = w :=
      (matrixCylCLE M hdet).apply_symm_apply w
    have h1' : matrixCLE M hdet ((matrixCylCLE M hdet).symm w).1 = w.1 := by
      have := congrArg Prod.fst h1
      exact this
    refine ⟨hMV ⟨((matrixCylCLE M hdet).symm w).1, hz.1, h1'⟩, ?_⟩
    have h2 : ((matrixCylCLE M hdet).symm w).2 = w.2 := by
      have := congrArg Prod.snd h1
      exact this
    rw [← h2]
    exact interior_mono hJI hz.2

theorem tsupport_matrixPullTest_subset (M : Mat d) (hdet : M.det ≠ 0) {U V : Set (Vec d)}
    {I J : Set ℝ} (hMV : matrixCLE M hdet '' V ⊆ U) (hJI : J ⊆ I)
    (ψ : PDE.ParTestFunction V (interior J)) :
    tsupport (matrixPullTest M hdet hMV hJI ψ).toFun ⊆ matrixCylCLE M hdet '' (V ×ˢ J) := by
  intro w hw
  have hw' : w ∈ (matrixCylCLE M hdet).symm.toHomeomorph ⁻¹' tsupport ψ.toFun :=
    (Set.ext_iff.mp
      (tsupport_comp_eq_preimage ψ.toFun (matrixCylCLE M hdet).symm.toHomeomorph) w).mp hw
  have hz := ψ.tsupport_subset hw'
  exact ⟨(matrixCylCLE M hdet).symm w, ⟨hz.1, interior_subset hz.2⟩,
    (matrixCylCLE M hdet).apply_symm_apply w⟩

theorem matrixPullTest_comp (M : Mat d) (hdet : M.det ≠ 0) {U V : Set (Vec d)}
    {I J : Set ℝ} (hMV : matrixCLE M hdet '' V ⊆ U) (hJI : J ⊆ I)
    (ψ : PDE.ParTestFunction V (interior J)) (z : Vec d × ℝ) :
    (matrixPullTest M hdet hMV hJI ψ).toFun (matrixCylCLE M hdet z) = ψ.toFun z := by
  change ψ.toFun ((matrixCylCLE M hdet).symm (matrixCylCLE M hdet z)) = ψ.toFun z
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem parTimeDeriv_comp_matrixCylCLE (M : Mat d) (hdet : M.det ≠ 0) {φ' : Vec d × ℝ → ℝ}
    (hφ' : ContDiff ℝ 1 φ') (z : Vec d × ℝ) :
    PDE.parTimeDeriv (fun z => φ' (matrixCylCLE M hdet z)) z =
      PDE.parTimeDeriv φ' (matrixCylCLE M hdet z) := by
  have hdiff : DifferentiableAt ℝ φ' (matrixCylCLE M hdet z) :=
    (hφ'.differentiable (by norm_num)).differentiableAt
  have hF : HasFDerivAt (φ' ∘ matrixCylCLE M hdet)
      ((fderiv ℝ φ' (matrixCylCLE M hdet z)).comp
        (matrixCylCLE M hdet : Vec d × ℝ →L[ℝ] Vec d × ℝ)) z :=
    hdiff.hasFDerivAt.comp z (matrixCylCLE M hdet).hasFDerivAt
  unfold PDE.parTimeDeriv
  have h1 : fderiv ℝ (fun z => φ' (matrixCylCLE M hdet z)) z = _ := hF.fderiv
  rw [h1]
  have h0 : matrixCylCLE M hdet ((0 : Vec d), (1 : ℝ)) = (0, 1) := by
    rw [matrixCylCLE_apply, Matrix.mulVec_zero]
  change fderiv ℝ φ' (matrixCylCLE M hdet z) (matrixCylCLE M hdet ((0 : Vec d), (1 : ℝ))) = _
  rw [h0]

theorem parSpaceGrad_comp_matrixCylCLE (M : Mat d) (hdet : M.det ≠ 0) {φ' : Vec d × ℝ → ℝ}
    (hφ' : ContDiff ℝ 1 φ') (z : Vec d × ℝ) :
    PDE.parSpaceGrad (fun z => φ' (matrixCylCLE M hdet z)) z =
      M.transpose.mulVec (PDE.parSpaceGrad φ' (matrixCylCLE M hdet z)) := by
  funext i
  have hdiff : DifferentiableAt ℝ φ' (matrixCylCLE M hdet z) :=
    (hφ'.differentiable (by norm_num)).differentiableAt
  have hF : HasFDerivAt (φ' ∘ matrixCylCLE M hdet)
      ((fderiv ℝ φ' (matrixCylCLE M hdet z)).comp
        (matrixCylCLE M hdet : Vec d × ℝ →L[ℝ] Vec d × ℝ)) z :=
    hdiff.hasFDerivAt.comp z (matrixCylCLE M hdet).hasFDerivAt
  have hvec : matrixCylCLE M hdet (PDE.basisVec i, 0) =
      ∑ j, M j i • (PDE.basisVec j, (0 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · funext k
      simp [matrixCylCLE_apply, PDE.basisVec, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [matrixCylCLE_apply, Prod.snd_sum]
  unfold PDE.parSpaceGrad
  have h1 : fderiv ℝ (fun z => φ' (matrixCylCLE M hdet z)) z = _ := hF.fderiv
  rw [h1]
  change fderiv ℝ φ' (matrixCylCLE M hdet z) (matrixCylCLE M hdet (PDE.basisVec i, 0)) = _
  rw [hvec, map_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_smul, smul_eq_mul]

theorem parWeakIntegrand_matrixParH1 {M A : Mat d} (hdet : M.det ≠ 0)
    (hA : M * M.transpose = A) {U V : Set (Vec d)} {I J : Set ℝ} (hU : MeasurableSet U)
    (hMV : matrixCLE M hdet '' V ⊆ U) (hJI : J ⊆ I)
    (w : PDE.ParH1Function U I) {φ' : Vec d × ℝ → ℝ} (hφ' : ContDiff ℝ 1 φ')
    (z : Vec d × ℝ) :
    PDE.parWeakIntegrand (fun _ => (1 : Mat d)) (matrixParH1 M hdet hU hMV hJI w)
        (fun z => φ' (matrixCylCLE M hdet z)) z =
      PDE.parWeakIntegrand (fun _ => A) w φ' (matrixCylCLE M hdet z) := by
  unfold PDE.parWeakIntegrand
  rw [parTimeDeriv_comp_matrixCylCLE M hdet hφ' z, parSpaceGrad_comp_matrixCylCLE M hdet hφ' z]
  have hmat : ∀ x : Vec d, PDE.matVecMul (1 : Mat d) x = x := fun x => by
    funext i
    simp [PDE.matVecMul, Matrix.one_apply]
  have hvd : ∀ x y : Vec d, PDE.vecDot (M.transpose.mulVec x) (M.transpose.mulVec y) =
      PDE.vecDot (PDE.matVecMul A x) y := by
    intro x y
    change dot (M.transpose.mulVec x) (M.transpose.mulVec y) = dot (A.mulVec x) y
    have h := dot_mulVec_eq_dot_transpose_mulVec M (M.transpose.mulVec x) y
    rw [← hA, ← Matrix.mulVec_mulVec]
    exact h.symm
  change -(w.toFun (matrixCylCLE M hdet z) * _) + PDE.vecDot (PDE.matVecMul (1 : Mat d)
    (M.transpose.mulVec (w.grad (matrixCylCLE M hdet z)))) _ = _
  rw [hmat, hvd]

/-- **The linear change of variables for parabolic weak solutions.** -/
theorem isParabolicWeakSolution_matrixParH1 (M A : Mat d) (hdet : M.det ≠ 0)
    (hA : M * M.transpose = A) {U V : Set (Vec d)} {I J : Set ℝ} (hU : MeasurableSet U)
    (hI : MeasurableSet I) (hMV : matrixCLE M hdet '' V ⊆ U)
    (hJI : J ⊆ I) (w : PDE.ParH1Function U I)
    (hw : PDE.IsParabolicWeakSolution (fun _ => A) U I w) :
    PDE.IsParabolicWeakSolution (fun _ => (1 : Mat d)) V J
      (matrixParH1 M hdet hU hMV hJI w) := by
  intro ψ
  set ψ' := matrixPullTest M hdet hMV hJI ψ with hψ'
  have hsub : matrixCylCLE M hdet '' (V ×ˢ J) ⊆ U ×ˢ I := by
    rw [matrixCylCLE_image_prod]; exact prod_mono hMV hJI
  obtain ⟨hint, hzero⟩ := hw ψ'
  have hint0 : IntegrableOn (PDE.parWeakIntegrand (fun _ => A) w ψ'.toFun)
      (matrixCylCLE M hdet '' (V ×ˢ J)) := hint.mono_set hsub
  have hvanish : ∀ x ∈ (U ×ˢ I) \ (matrixCylCLE M hdet '' (V ×ˢ J)),
      PDE.parWeakIntegrand (fun _ => A) w ψ'.toFun x = 0 := fun x hx =>
    PDE.Parabolic.Rescale.parWeakIntegrand_eq_zero_of_notMem_tsupport _ w fun hmem =>
      hx.2 (tsupport_matrixPullTest_subset M hdet hMV hJI ψ hmem)
  have hzero0 : ∫ x in matrixCylCLE M hdet '' (V ×ˢ J),
      PDE.parWeakIntegrand (fun _ => A) w ψ'.toFun x = 0 := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hU.prod hI) hsub hvanish]
    exact hzero
  have hψeq : ψ.toFun = fun z => ψ'.toFun (matrixCylCLE M hdet z) :=
    funext fun z => (matrixPullTest_comp M hdet hMV hJI ψ z).symm
  have hfun : PDE.parWeakIntegrand (fun _ => (1 : Mat d))
      (matrixParH1 M hdet hU hMV hJI w) ψ.toFun =
      fun z => PDE.parWeakIntegrand (fun _ => A) w ψ'.toFun (matrixCylCLE M hdet z) := by
    funext z
    rw [hψeq]
    exact parWeakIntegrand_matrixParH1 hdet hA hU hMV hJI w ψ'.contDiff z
  have hGemb := matrixCylCLE_measurableEmbedding M hdet
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact PDE.Parabolic.Rescale.integrable_comp_of_map_eq_smul hGemb ENNReal.ofReal_ne_top
      (map_restrict_matrixCylCLE M hdet _) hint0
  · have := PDE.Parabolic.Rescale.integral_comp_of_map_eq_smul hGemb
      (map_restrict_matrixCylCLE M hdet (V ×ˢ J))
      (PDE.parWeakIntegrand (fun _ => A) w ψ'.toFun)
    rw [this, hzero0, smul_zero]

/-! ### Ball inclusions, the determinant, and the normalized norm -/

theorem euclideanSq_pos_of_vec_ne_zero {ξ : Vec d} (h : ξ ≠ 0) : 0 < euclideanSq ξ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  unfold euclideanSq dot
  exact lt_of_lt_of_le (mul_self_pos.2 hi) (Finset.single_le_sum
    (f := fun j => ξ j * ξ j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i))

theorem euclideanNorm_mulVec_le_sqrt {M A : Mat d} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hA : M * M.transpose = A) (hb : HomogenizedMatrixBounds A Λ) (y : Vec d) :
    euclideanNorm (M.mulVec y) ≤ Real.sqrt Λ * euclideanNorm y := by
  unfold euclideanNorm
  rw [← Real.sqrt_mul hΛ]
  exact Real.sqrt_le_sqrt (euclideanSq_mulVec_le_of_mul_transpose hΛ hA hb y)

theorem euclideanNorm_le_mulVec {M A : Mat d} {Λ : ℝ} (hdet : M.det ≠ 0)
    (hA : M * M.transpose = A) (hb : HomogenizedMatrixBounds A Λ) (y : Vec d) :
    euclideanNorm y ≤ euclideanNorm (M.mulVec y) := by
  unfold euclideanNorm
  exact Real.sqrt_le_sqrt (euclideanSq_le_mulVec hdet hA hb y)

theorem matrixCLE_image_ball_subset {M A : Mat d} {Λ : ℝ} (hΛ : 1 ≤ Λ) (hdet : M.det ≠ 0)
    (hA : M * M.transpose = A) (hb : HomogenizedMatrixBounds A Λ) (R : ℝ) :
    matrixCLE M hdet '' ball (0 : Vec d) R ⊆ ball 0 (Real.sqrt Λ * R) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_ball_zero_iff'] at hy ⊢
  have ha : 0 < Real.sqrt Λ := Real.sqrt_pos.2 (by linarith)
  exact lt_of_le_of_lt (euclideanNorm_mulVec_le_sqrt (by linarith) hA hb y)
    (mul_lt_mul_of_pos_left hy ha)

theorem ball_subset_matrixCLE_image {M A : Mat d} {Λ : ℝ} (hdet : M.det ≠ 0)
    (hA : M * M.transpose = A) (hb : HomogenizedMatrixBounds A Λ) (R : ℝ) :
    ball (0 : Vec d) R ⊆ matrixCLE M hdet '' ball 0 R := by
  intro x hx
  refine ⟨(matrixCLE M hdet).symm x, ?_, (matrixCLE M hdet).apply_symm_apply x⟩
  rw [mem_ball_zero_iff'] at hx ⊢
  have h := euclideanNorm_le_mulVec hdet hA hb ((matrixCLE M hdet).symm x)
  have h2 : M.mulVec ((matrixCLE M hdet).symm x) = x := (matrixCLE M hdet).apply_symm_apply x
  rw [h2] at h
  exact lt_of_le_of_lt h hx

theorem one_le_abs_det_of_mul_transpose {M A : Mat d} {Λ : ℝ} (hdet : M.det ≠ 0) (hA : M * M.transpose = A)
    (hb : HomogenizedMatrixBounds A Λ) : 1 ≤ |M.det| := by
  have hsub : ball (0 : Vec d) 1 ⊆ matrixEllipsoid M 1 :=
    ball_subset_matrixCLE_image hdet hA hb 1
  have h1 := measure_mono (μ := (volume : Measure (Vec d))) hsub
  rw [volume_matrixEllipsoid] at h1
  have hp := ball_volume_pos_finite d 1 one_pos
  have hp' := hp
  rw [measureReal_def, ENNReal.toReal_pos_iff] at hp'
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp'.2.ne) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [← measureReal_def] at h2
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

/-- Normalized `L²` norm under the change of variables, for a determinant at least one. -/
theorem scalarRms_comp_matrixCylCLE_le (M : Mat d) (hdet : M.det ≠ 0) (hdet1 : 1 ≤ |M.det|)
    {ρ R κ : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hsub : matrixCylCLE M hdet '' parabolicCylinder d ρ ⊆ parabolicCylinder d R)
    (hκ : volume.real (parabolicCylinder d R) = κ * volume.real (parabolicCylinder d ρ))
    {g : Vec d × ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (parabolicCylinder d R))) :
    scalarRms volume (parabolicCylinder d ρ) (fun z => g (matrixCylCLE M hdet z)) ≤
      Real.sqrt κ * scalarRms volume (parabolicCylinder d R) g := by
  have hρpos := volume_real_parabolicCylinder_pos (d := d) hρ
  have hRpos := volume_real_parabolicCylinder_pos (d := d) hR
  have hκpos : 0 < κ := by
    by_contra h
    rw [not_lt] at h
    nlinarith
  have hκ0 : 0 ≤ κ := hκpos.le
  unfold scalarRms
  rw [← Real.sqrt_mul hκ0]
  apply Real.sqrt_le_sqrt
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hint : ∫ z in parabolicCylinder d ρ, g (matrixCylCLE M hdet z) ^ 2 =
      |M.det|⁻¹ * ∫ y in matrixCylCLE M hdet '' parabolicCylinder d ρ, g y ^ 2 := by
    have h := PDE.Parabolic.Rescale.integral_comp_of_map_eq_smul
      (matrixCylCLE_measurableEmbedding M hdet)
      (map_restrict_matrixCylCLE M hdet (parabolicCylinder d ρ)) (fun y => g y ^ 2)
    rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_inv] at h
    exact h
  have hmono : ∫ y in matrixCylCLE M hdet '' parabolicCylinder d ρ, g y ^ 2 ≤
      ∫ y in parabolicCylinder d R, g y ^ 2 :=
    setIntegral_mono_set hg.integrable_sq (ae_of_all _ fun x => sq_nonneg _)
      (ae_of_all _ hsub)
  have hnn : 0 ≤ ∫ y in parabolicCylinder d R, g y ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hdet' : |M.det|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdet1
  have hI : |M.det|⁻¹ * ∫ y in matrixCylCLE M hdet '' parabolicCylinder d ρ, g y ^ 2 ≤
      ∫ y in parabolicCylinder d R, g y ^ 2 := by
    calc _ ≤ |M.det|⁻¹ * ∫ y in parabolicCylinder d R, g y ^ 2 :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 (abs_nonneg _))
      _ ≤ 1 * ∫ y in parabolicCylinder d R, g y ^ 2 := mul_le_mul_of_nonneg_right hdet' hnn
      _ = _ := one_mul _
  have key : (volume.real (parabolicCylinder d ρ))⁻¹ = κ * (volume.real (parabolicCylinder d R))⁻¹ := by
    rw [hκ]; field_simp
  show (volume.real (parabolicCylinder d ρ))⁻¹ *
      ∫ z in parabolicCylinder d ρ, g (matrixCylCLE M hdet z) ^ 2 ≤ _
  rw [hint]
  calc (volume.real (parabolicCylinder d ρ))⁻¹ *
        (|M.det|⁻¹ * ∫ y in matrixCylCLE M hdet '' parabolicCylinder d ρ, g y ^ 2)
      ≤ (volume.real (parabolicCylinder d ρ))⁻¹ * ∫ y in parabolicCylinder d R, g y ^ 2 :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hρpos.le)
    _ = κ * ((volume.real (parabolicCylinder d R))⁻¹ * ∫ y in parabolicCylinder d R, g y ^ 2) := by
        rw [key]; ring

/-- Affine approximation of caloric functions of a constant symmetric matrix `1 ≤ A ≤ Λ` at small
ratios: one affine function approximates the solution on every `Q_s`, `s ≤ θ₀ r`, with error
`C (s/r)²` times the normalized `L²(Q_r)` norm. -/
theorem exists_affine_ae_caloric_const_estimate (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C θ₀ : ℝ, 0 < C ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 2 ∧
      ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (r : ℝ), 0 < r →
      ∀ (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(r ^ 2)) 0)),
      PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) r) (Ioc (-(r ^ 2)) 0) w →
      ∃ (c : ℝ) (L : Vec d →L[ℝ] ℝ), ∀ (s : ℝ), 0 < s → s ≤ θ₀ * r →
        ∀ᵐ p ∂(volume.restrict (parabolicCylinder d s)),
          |w.toFun p - (c + L p.1)| ≤
            C * (s / r) ^ 2 * scalarRms volume (parabolicCylinder d r) w.toFun := by
  obtain ⟨C₀, hC₀, hid⟩ := exists_affine_ae_caloric_identity_estimate d
  set a : ℝ := Real.sqrt Λ with ha
  have ha1 : 1 ≤ a := by
    rw [ha, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hΛ
  have hapos : 0 < a := by linarith
  have hκpos : 0 < Real.sqrt (a ^ (d + 2)) := Real.sqrt_pos.2 (pow_pos hapos _)
  refine ⟨C₀ * a ^ 2 * Real.sqrt (a ^ (d + 2)), 1 / (2 * a), by positivity, by positivity,
    ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  intro A hAs hb r hr w hw
  have hΛ0 : 0 ≤ Λ := by linarith
  have hD : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ (A.mulVec ξ) := fun ξ hξ =>
    lt_of_lt_of_le (euclideanSq_pos_of_vec_ne_zero hξ) (hb ξ).1
  obtain ⟨M, hdet, hMA'⟩ := exists_mul_transpose_eq_symmPart hD
  have hMA : M * M.transpose = A := by
    rw [hMA', hAs, ← two_smul ℝ A, smul_smul]; norm_num
  set ρ : ℝ := r / a with hρdef
  have hρ : 0 < ρ := div_pos hr hapos
  have hρr : ρ ≤ r := div_le_self hr.le ha1
  have hρa : a * ρ = r := by rw [hρdef]; field_simp
  have hMV : matrixCLE M hdet '' ball (0 : Vec d) ρ ⊆ ball 0 r := by
    have h := matrixCLE_image_ball_subset hΛ hdet hMA hb ρ
    rwa [← ha, hρa] at h
  have hJI : Ioc (-(ρ ^ 2)) 0 ⊆ Ioc (-(r ^ 2)) 0 :=
    Ioc_subset_Ioc_left (by nlinarith)
  have hU : MeasurableSet (ball (0 : Vec d) r) := measurableSet_ball' 0 r
  have hvw := isParabolicWeakSolution_matrixParH1 M A hdet hMA hU measurableSet_Ioc
    hMV hJI w hw
  obtain ⟨c, L, hcL⟩ := hid ρ hρ _ hvw
  refine ⟨c, L.comp ((matrixCLE M hdet).symm : Vec d →L[ℝ] Vec d), ?_⟩
  intro s hs hsθ
  have hs2 : s ≤ ρ / 2 := by
    have : 1 / (2 * a) * r = ρ / 2 := by rw [hρdef]; field_simp
    linarith
  have hae := hcL s hs hs2
  have hsub : matrixCylCLE M hdet '' parabolicCylinder d ρ ⊆ parabolicCylinder d r := by
    unfold parabolicCylinder
    rw [matrixCylCLE_image_prod]
    exact prod_mono hMV hJI
  have hκ : volume.real (parabolicCylinder d r) =
      a ^ (d + 2) * volume.real (parabolicCylinder d ρ) := by
    have := volume_real_parabolicCylinder_mul (d := d) (L := a) (r := ρ) hapos
    rwa [hρa] at this
  have hrms := scalarRms_comp_matrixCylCLE_le M hdet (one_le_abs_det_of_mul_transpose hdet hMA hb) hρ hr hsub hκ
    w.memL2
  have hbound : C₀ * (s / ρ) ^ 2 * scalarRms volume (parabolicCylinder d ρ)
      (fun z => w.toFun (matrixCylCLE M hdet z)) ≤
      C₀ * a ^ 2 * Real.sqrt (a ^ (d + 2)) * (s / r) ^ 2 *
        scalarRms volume (parabolicCylinder d r) w.toFun := by
    have hs_ρ : (s / ρ) ^ 2 = a ^ 2 * (s / r) ^ 2 := by rw [hρdef]; field_simp
    calc C₀ * (s / ρ) ^ 2 * scalarRms volume (parabolicCylinder d ρ)
          (fun z => w.toFun (matrixCylCLE M hdet z))
        ≤ C₀ * (s / ρ) ^ 2 * (Real.sqrt (a ^ (d + 2)) *
            scalarRms volume (parabolicCylinder d r) w.toFun) :=
          mul_le_mul_of_nonneg_left hrms (by positivity)
      _ = _ := by rw [hs_ρ]; ring
  have h1 : ∀ᵐ q ∂(volume.restrict (parabolicCylinder d s)),
      |w.toFun (matrixCylCLE M hdet q) -
          (c + (L.comp ((matrixCLE M hdet).symm : Vec d →L[ℝ] Vec d))
            (matrixCylCLE M hdet q).1)| ≤
        C₀ * a ^ 2 * Real.sqrt (a ^ (d + 2)) * (s / r) ^ 2 *
          scalarRms volume (parabolicCylinder d r) w.toFun := by
    filter_upwards [hae] with q hq
    have e1 : (L.comp ((matrixCLE M hdet).symm : Vec d →L[ℝ] Vec d))
        (matrixCylCLE M hdet q).1 = L q.1 := by
      change L ((matrixCLE M hdet).symm (M.mulVec q.1)) = L q.1
      have : M.mulVec q.1 = matrixCLE M hdet q.1 := rfl
      rw [this, ContinuousLinearEquiv.symm_apply_apply]
    rw [e1]
    exact hq.trans hbound
  have hGemb := matrixCylCLE_measurableEmbedding M hdet
  have h2 := (hGemb.ae_map_iff (μ := volume.restrict (parabolicCylinder d s))
    (p := fun y => |w.toFun y - (c + (L.comp ((matrixCLE M hdet).symm :
        Vec d →L[ℝ] Vec d)) y.1)| ≤
      C₀ * a ^ 2 * Real.sqrt (a ^ (d + 2)) * (s / r) ^ 2 *
        scalarRms volume (parabolicCylinder d r) w.toFun)).mpr h1
  rw [map_restrict_matrixCylCLE, Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hdet))).ne'] at h2
  have hQs : parabolicCylinder d s ⊆ matrixCylCLE M hdet '' parabolicCylinder d s := by
    unfold parabolicCylinder
    rw [matrixCylCLE_image_prod]
    exact prod_mono (ball_subset_matrixCLE_image hdet hMA hb s) subset_rfl
  exact ae_mono (Measure.restrict_mono hQs le_rfl) h2

end QSH
