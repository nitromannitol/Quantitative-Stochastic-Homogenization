import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineConstantEstimate
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorCylinderIdentification
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorSecondIntegralDerivative
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorIntegralC1
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCommutatorKernelBound
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPoleSpatialRemainder
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import PDEFoundation.Sobolev.ClassicalOnOpenWeakGradient

/-!
# Section 8.2, (8.16): interior bounds for constant-coefficient caloric functions

Armstrong–Kuusi–Mourrat, Section 8.2, the estimate (8.16) used in the proofs of Lemmas 8.4
and 8.6: a weak solution `u` of `∂ₜu - ∇·(aBar ∇u) = 0` with a constant symmetric matrix
`1 ≤ aBar ≤ Λ` has, on the backward cylinder `Q_r(x₀, t₀) = B_r(x₀) × (t₀ - r², t₀]`, a
representative whose derivatives `∇^k ∂ₜ^l u`, `k ≥ 1`, `k + 2l ≤ 3`, are bounded at the top
center by `C r^{-(k + 2l) + 1}` times the normalized `L²(Q_r)` norm of `∇u`.

The book cites the classical interior estimates ([53, Thm 9 §2.3], AKM 19135-19148). Here they
come from the commutator-integral representation of Section 8.3
(`caloricUnitCommutatorIntegral`), which gives one spatial and one mixed derivative on the unit
cylinder, after the linear change of variables `aBar = M Mᵀ` and the
parabolic rescaling. The higher derivatives come from applying the same bounds to `∂_j u`, which is
again a weak solution (by difference quotients moved onto the test function), so that the right
side is `‖∇u‖` and no parabolic Poincaré inequality is needed.

Main results:

* `exists_caloric_cylinder_representative`: the representative on `Q_ρ(x₀, t₀)` with bounds on its
  value, its spatial derivatives `∂_i`, and the derivatives `∂_j ∂_i`, `∂ₜ ∂_i`, by the `L¹` norm
  of the solution on `B_{√Λ ρ}(x₀) × (t₀ - ρ², t₀]`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### The unit representation -/

/-- The unit commutator integral and its first and mixed derivatives are bounded on the cutoff
neighborhood by the `L¹` norm of the datum on the unit cylinder. -/
theorem exists_caloricUnitCommutatorIntegral_bounds (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Vec d × ℝ → ℝ,
      IntegrableOn w (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) →
      ∀ p ∈ caloricUnitCutoffNeighborhood d,
        |caloricUnitCommutatorIntegral w p| ≤
            C * ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z| ∧
        ‖fderiv ℝ (caloricUnitCommutatorIntegral w) p‖ ≤
            C * ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z| ∧
        ∀ i : Fin d, ‖fderiv ℝ (fun q => fderiv ℝ (caloricUnitCommutatorIntegral w) q
          (PDE.basisVec i, 0)) p‖ ≤ C * ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z| := by
  obtain ⟨C₀, hC₀, hK⟩ := exists_abs_caloricUnitCommutatorKernel_le d
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_fderiv_caloricUnitCommutatorIntegral_le d
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_fderiv_fderiv_caloricUnitCommutatorIntegral_space_le d
  refine ⟨C₀ + C₁ + C₂, by positivity, fun w hw p hp => ?_⟩
  have hI : 0 ≤ ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |w z| :=
    integral_nonneg fun _ => abs_nonneg _
  have e₀ := mul_nonneg hC₀ hI
  have e₁ := mul_nonneg hC₁.le hI
  have e₂ := mul_nonneg hC₂.le hI
  refine ⟨?_, ?_, fun i => ?_⟩
  · have h0 : |caloricUnitCommutatorIntegral w p| ≤
        ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, C₀ * |w z| := by
      unfold caloricUnitCommutatorIntegral
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (ae_of_all _ fun _ => abs_nonneg _) (hw.abs.const_mul C₀) ?_)
      filter_upwards [ae_restrict_mem ((measurableSet_ball_zero (d := d) 1).prod
        measurableSet_Ioc)] with z hz
      rw [abs_mul, mul_comm C₀]
      exact mul_le_mul_of_nonneg_left (hK p hp z hz) (abs_nonneg _)
    rw [integral_const_mul] at h0
    linarith
  · have := (h₁ w hw p hp).2
    linarith
  · have := (h₂ w hw i p hp).2
    linarith

/-! ### Elementary facts -/

/-- A linear form on space-time, evaluated at a spatial vector, in coordinates. -/
theorem clm_apply_spatial_eq_sum (L : Vec d × ℝ →L[ℝ] ℝ) (v : Vec d) :
    L (v, 0) = ∑ k : Fin d, v k * L (PDE.basisVec k, 0) := by
  have hv : ((v, 0) : Vec d × ℝ) = ∑ k : Fin d, v k • ((PDE.basisVec k, 0) : Vec d × ℝ) := by
    refine Prod.ext ?_ ?_
    · funext j
      simp [Prod.fst_sum, Finset.sum_apply, PDE.basisVec, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [hv, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

theorem euclideanNorm_basisVec (i : Fin d) : euclideanNorm (PDE.basisVec i) = 1 := by
  simp [euclideanNorm, euclideanSq, dot, PDE.basisVec, Pi.single_apply]

/-! ### The representative on a cylinder -/

/-- **The caloric representative on `Q_ρ(x₀, t₀)`.** For a constant symmetric `A` with
`1 ≤ A ≤ Λ` and a weak solution `w` of `∂ₜw - ∇·(A∇w) = 0` on `U × I ⊇ B_{√Λ ρ}(x₀) × (t₀ - ρ², t₀]`,
there is `W`, equal to `w` almost everywhere on `Q_{ρ/2}(x₀, t₀)`, `C¹` together with its spatial
derivatives on `B_{9ρ/16}(x₀) × (t₀ - 5ρ²/16, t₀ + ρ²/16)`, with
`|W| ≤ C ρ^{-(d+2)} J`, `|∂_i W| ≤ C ρ^{-(d+3)} J`, `|∂_j ∂_i W| ≤ C ρ^{-(d+4)} J` and
`|∂ₜ ∂_i W| ≤ C ρ^{-(d+5)} J`, `|∂ₜ W| ≤ C ρ^{-(d+4)} J` there, `J = ∫_{B_{√Λ ρ}(x₀) × (t₀ - ρ², t₀]} |w|`. -/
theorem exists_caloric_cylinder_representative (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
    ∀ (U : Set (Vec d)) (I : Set ℝ), MeasurableSet U → MeasurableSet I →
    ∀ w : PDE.ParH1Function U I, PDE.IsParabolicWeakSolution (fun _ => A) U I w →
    ∀ (x₀ : Vec d) (t₀ ρ : ℝ), 0 < ρ → ball x₀ (Real.sqrt Λ * ρ) ⊆ U →
      Ioc (t₀ - ρ ^ 2) t₀ ⊆ I →
    ∃ W : Vec d × ℝ → ℝ,
      (∀ᵐ z ∂(volume.restrict (ball x₀ (ρ / 2) ×ˢ Ioc (t₀ - (ρ / 2) ^ 2) t₀)),
        W z = w.toFun z) ∧
      ContDiffOn ℝ 1 W (ball x₀ (9 / 16 * ρ) ×ˢ Ioo (t₀ - 5 / 16 * ρ ^ 2) (t₀ + ρ ^ 2 / 16)) ∧
      (∀ i : Fin d, ContDiffOn ℝ 1 (fun q => fderiv ℝ W q (PDE.basisVec i, 0))
        (ball x₀ (9 / 16 * ρ) ×ˢ Ioo (t₀ - 5 / 16 * ρ ^ 2) (t₀ + ρ ^ 2 / 16))) ∧
      ∀ q ∈ ball x₀ (9 / 16 * ρ) ×ˢ Ioo (t₀ - 5 / 16 * ρ ^ 2) (t₀ + ρ ^ 2 / 16),
        |W q| ≤ C / ρ ^ (d + 2) *
            ∫ z in ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀, |w.toFun z| ∧
        (∀ i : Fin d, |fderiv ℝ W q (PDE.basisVec i, 0)| ≤ C / ρ ^ (d + 3) *
            ∫ z in ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀, |w.toFun z|) ∧
        (∀ i j : Fin d, |fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) q
            (PDE.basisVec j, 0)| ≤ C / ρ ^ (d + 4) *
            ∫ z in ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀, |w.toFun z|) ∧
        (∀ i : Fin d, |fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) q (0, 1)| ≤
            C / ρ ^ (d + 5) *
            ∫ z in ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀, |w.toFun z|) ∧
        |fderiv ℝ W q (0, 1)| ≤ C / ρ ^ (d + 4) *
            ∫ z in ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀, |w.toFun z| := by
  obtain ⟨C₀, hC₀, hunit⟩ := exists_caloricUnitCommutatorIntegral_bounds d
  refine ⟨(d + 1) * C₀, by positivity, ?_⟩
  intro A hAs hb U I hU hI w hw x₀ t₀ ρ hρ hball hIoc
  have hD : ∀ ξ : Vec d, ξ ≠ 0 → 0 < dot ξ (A.mulVec ξ) := fun ξ hξ =>
    lt_of_lt_of_le (euclideanSq_pos_of_vec_ne_zero hξ) (hb ξ).1
  obtain ⟨M, hdet, hMA'⟩ := exists_mul_transpose_eq_symmPart hD
  have hMA : M * M.transpose = A := by
    rw [hMA', hAs, ← two_smul ℝ A, smul_smul]; norm_num
  set E := matrixCLE M hdet with hE
  set c : Vec d := E.symm x₀ with hc
  have hEsymm : ∀ h : Vec d, euclideanNorm (E.symm h) ≤ euclideanNorm h := by
    intro h
    have := euclideanNorm_le_mulVec hdet hMA hb (E.symm h)
    rwa [show M.mulVec (E.symm h) = h from E.apply_symm_apply h] at this
  have hΛ0 : 0 ≤ Λ := by linarith
  -- the matrix change on `B_ρ(c) × (t₀ - ρ², t₀]` and the rescaling to the unit cylinder
  have hMV' : E '' PDE.euclideanBall c ρ ⊆ ball x₀ (Real.sqrt Λ * ρ) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' : euclideanNorm (y - c) < ρ :=
      (PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hρ).1 hy
    show euclideanNorm (E y - x₀) < Real.sqrt Λ * ρ
    have he : E y - x₀ = M.mulVec (y - c) := by
      rw [Matrix.mulVec_sub, show M.mulVec c = x₀ from E.apply_symm_apply x₀]; rfl
    rw [he]
    calc _ ≤ Real.sqrt Λ * euclideanNorm (y - c) :=
          euclideanNorm_mulVec_le_sqrt hΛ0 hMA hb _
      _ < _ := mul_lt_mul_of_pos_left hy' (Real.sqrt_pos.2 (by linarith))
  have hMV : E '' PDE.euclideanBall c ρ ⊆ U := hMV'.trans hball
  set v₁ := matrixParH1 M hdet hU hMV hIoc w with hv₁def
  have hv₁ := isParabolicWeakSolution_matrixParH1 M A hdet hMA hU hI hMV hIoc w hw
  set v₂ := PDE.Parabolic.Rescale.rescaleParH1 c hρ t₀ subset_rfl v₁ with hv₂def
  have hv₂ : PDE.IsParabolicWeakSolution (fun _ => (1 : Mat d))
      (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) v₂ :=
    PDE.Parabolic.Rescale.isParabolicWeakSolution_rescale (fun _ => (1 : Mat d)) c hρ t₀
      measurableSet_Ioc subset_rfl v₁ hv₁
  have hB1 : PDE.euclideanBall (0 : Vec d) 1 = ball (0 : Vec d) 1 := by
    ext x; exact PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos
  obtain ⟨v₃, hv₃fun, hv₃⟩ : ∃ v₃ : PDE.ParH1Function (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0),
      v₃.toFun = v₂.toFun ∧ PDE.IsParabolicWeakSolution (fun _ => (1 : Mat d))
        (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) v₃ := by
    rw [← hB1]; exact ⟨v₂, rfl, hv₂⟩
  have hv₂fun : ∀ z : Vec d × ℝ, v₂.toFun z = w.toFun (E (c + ρ • z.1), t₀ + ρ ^ 2 * z.2) :=
    fun z => rfl
  have hint3 : IntegrableOn v₃.toFun (ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    have h := integrableOn_parH1_ball_time_slab (a := (-1 : ℝ)) (b := 0) v₃
    rwa [inter_eq_left.mpr (Ioc_subset_Icc_self : Ioc (-1 : ℝ) 0 ⊆ Icc (-1) 0)] at h
  set V := caloricUnitCommutatorIntegral v₃.toFun with hVdef
  -- the `L¹` norm on the unit cylinder
  set Jw := ∫ z in ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀, |w.toFun z| with hJw
  have hJw0 : 0 ≤ Jw := integral_nonneg fun _ => abs_nonneg _
  have hIv : ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |v₃.toFun z| ≤ Jw / ρ ^ (d + 2) := by
    have h1 : ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |v₃.toFun z| =
        (ρ ^ (d + 2))⁻¹ * ∫ y in PDE.euclideanBall c ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀, |v₁.toFun y| := by
      rw [hv₃fun, ← hB1]
      have := PDE.Parabolic.Rescale.integral_comp_of_map_eq_smul
        (PDE.Parabolic.Rescale.cylMap_measurableEmbedding c hρ t₀)
        (PDE.Parabolic.Rescale.map_restrict_unitCylinder c hρ t₀) (fun y => |v₁.toFun y|)
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg hρ.le _)), smul_eq_mul] at this
      exact this
    have h2 : ∫ y in PDE.euclideanBall c ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀, |v₁.toFun y| ≤ Jw := by
      have := PDE.Parabolic.Rescale.integral_comp_of_map_eq_smul
        (matrixCylCLE_measurableEmbedding M hdet)
        (map_restrict_matrixCylCLE M hdet (PDE.euclideanBall c ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀))
        (fun y => |w.toFun y|)
      rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul] at this
      change ∫ y in PDE.euclideanBall c ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀,
        |w.toFun (matrixCylCLE M hdet y)| ≤ Jw
      rw [this]
      have hsub : matrixCylCLE M hdet '' (PDE.euclideanBall c ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀) ⊆
          ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀ := by
        rw [matrixCylCLE_image_prod]; exact prod_mono hMV' subset_rfl
      have hfin : volume (ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀) ≠ ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]
        exact ENNReal.mul_ne_top (volume_ball_lt_top x₀ _).ne ENNReal.ofReal_ne_top
      have hwint : IntegrableOn w.toFun (ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀) := by
        have : Fact (volume (ball x₀ (Real.sqrt Λ * ρ) ×ˢ Ioc (t₀ - ρ ^ 2) t₀) < ⊤) :=
          ⟨lt_top_iff_ne_top.2 hfin⟩
        exact (w.memL2.mono_measure (Measure.restrict_mono (prod_mono hball hIoc)
          le_rfl)).integrable one_le_two
      have hmono := setIntegral_mono_set hwint.abs (ae_of_all _ fun z => abs_nonneg (w.toFun z))
        (ae_of_all _ hsub)
      have hdet1 := one_le_abs_det_of_mul_transpose hdet hMA hb
      have hinv : |(M.det)⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hdet1
      have hnn : 0 ≤ ∫ y in matrixCylCLE M hdet '' (PDE.euclideanBall c ρ ×ˢ
          Ioc (t₀ - ρ ^ 2) t₀), |w.toFun y| := integral_nonneg fun _ => abs_nonneg _
      calc _ ≤ 1 * ∫ y in matrixCylCLE M hdet '' (PDE.euclideanBall c ρ ×ˢ
              Ioc (t₀ - ρ ^ 2) t₀), |w.toFun y| := mul_le_mul_of_nonneg_right hinv hnn
        _ ≤ Jw := by rw [one_mul]; exact hmono
    rw [h1, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (pow_nonneg hρ.le _))
  -- the inverse chart
  set Linv : (Vec d × ℝ) →L[ℝ] (Vec d × ℝ) :=
    (ρ⁻¹ • (E.symm : Vec d →L[ℝ] Vec d)).prodMap ((ρ ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    with hLinvdef
  have hLinv : ∀ h : Vec d × ℝ, Linv h = (ρ⁻¹ • E.symm h.1, (ρ ^ 2)⁻¹ * h.2) := fun h => rfl
  set Ψ : Vec d × ℝ → Vec d × ℝ := fun q => Linv (q - (x₀, t₀)) with hΨdef
  have hΨ : ∀ q : Vec d × ℝ, Ψ q = (ρ⁻¹ • E.symm (q.1 - x₀), (ρ ^ 2)⁻¹ * (q.2 - t₀)) :=
    fun q => hLinv _
  have hΦΨ : ∀ q : Vec d × ℝ, (E (c + ρ • (Ψ q).1), t₀ + ρ ^ 2 * (Ψ q).2) = q := by
    intro q
    rw [hΨ q]
    refine Prod.ext ?_ ?_
    · show E (E.symm x₀ + ρ • ρ⁻¹ • E.symm (q.1 - x₀)) = q.1
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, ← map_add, add_sub_cancel,
        E.apply_symm_apply]
    · show t₀ + ρ ^ 2 * ((ρ ^ 2)⁻¹ * (q.2 - t₀)) = q.2
      field_simp
      ring
  have hΨd : ∀ q, HasFDerivAt Ψ Linv q := fun q => by
    have h := Linv.hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const (x₀, t₀))
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have hΨcd : ContDiff ℝ 1 Ψ := Linv.contDiff.comp (contDiff_id.sub contDiff_const)
  have hΨspace : ∀ q : Vec d × ℝ, ∀ s : ℝ, euclideanNorm (q.1 - x₀) < s * ρ →
      (Ψ q).1 ∈ ball (0 : Vec d) s := by
    intro q s hq
    rw [hΨ q]
    show euclideanNorm (ρ⁻¹ • E.symm (q.1 - x₀) - 0) < s
    rw [sub_zero, euclideanNorm_smul_abs, abs_inv, abs_of_pos hρ, inv_mul_lt_iff₀ hρ]
    linarith [hEsymm (q.1 - x₀)]
  have hΨtime : ∀ q : Vec d × ℝ, (Ψ q).2 = (q.2 - t₀) / ρ ^ 2 := by
    intro q; rw [hΨ q]; ring
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  set O := ball x₀ (9 / 16 * ρ) ×ˢ Ioo (t₀ - 5 / 16 * ρ ^ 2) (t₀ + ρ ^ 2 / 16) with hOdef
  have hΨO : ∀ q ∈ O, Ψ q ∈ caloricUnitCutoffNeighborhood d := by
    intro q hq
    refine ⟨?_, ?_, ?_⟩
    · exact hΨspace q (9 / 16) (by
        have h : euclideanNorm (q.1 - x₀) < 9 / 16 * ρ := hq.1
        linarith)
    · rw [hΨtime, lt_div_iff₀ hρ2]; linarith [hq.2.1]
    · rw [hΨtime, div_lt_iff₀ hρ2]; linarith [hq.2.2]
  have hOopen : IsOpen O := by
    rw [hOdef]
    exact (isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const).prod isOpen_Ioo
  -- almost everywhere identification
  have hrep := ae_eq_caloricUnitCommutatorIntegral_cylinder v₃ hv₃
  have hT : MeasurableSet (ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4 : ℝ)) 0) :=
    (measurableSet_ball' 0 _).prod measurableSet_Ioc
  have hnull : volume {p : Vec d × ℝ | p ∈ ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 4 : ℝ)) 0 ∧
      v₃.toFun p ≠ V p} = 0 := by
    have h := (ae_restrict_iff' hT).1 hrep
    rw [ae_iff] at h
    simpa only [not_imp] using h
  have hΦdiff : Differentiable ℝ (fun z : Vec d × ℝ => (E (c + ρ • z.1), t₀ + ρ ^ 2 * z.2)) :=
    ((E : Vec d →L[ℝ] Vec d).differentiable.comp
      ((differentiable_const c).add (differentiable_fst.const_smul ρ))).prodMk
      ((differentiable_const t₀).add (differentiable_snd.const_mul _))
  have : (volume : Measure (Vec d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have himg := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    hΦdiff.differentiableOn hnull
  -- derivatives
  have hVd : ∀ p ∈ caloricUnitCutoffNeighborhood d, HasFDerivAt V (fderiv ℝ V p) p :=
    fun p hp => (hasFDerivAt_caloricUnitCommutatorIntegral hint3 hp).differentiableAt.hasFDerivAt
  have hWd : ∀ q ∈ O, HasFDerivAt (fun q => V (Ψ q)) ((fderiv ℝ V (Ψ q)).comp Linv) q :=
    fun q hq => (hVd _ (hΨO q hq)).comp q (hΨd q)
  set y : Fin d → Vec d := fun i => ρ⁻¹ • E.symm (PDE.basisVec i) with hydef
  have hLe : ∀ i : Fin d, Linv (PDE.basisVec i, 0) = (y i, 0) := fun i => by
    rw [hLinv]; simp [hydef]
  have hy : ∀ i k : Fin d, |y i k| ≤ ρ⁻¹ := by
    intro i k
    have h1 : |y i k| ≤ ‖y i‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y i) k
    refine h1.trans ((norm_le_euclideanNorm _).trans ?_)
    rw [hydef]; dsimp only
    rw [euclideanNorm_smul_abs, abs_inv, abs_of_pos hρ]
    calc ρ⁻¹ * euclideanNorm (E.symm (PDE.basisVec i)) ≤ ρ⁻¹ * 1 := by
          gcongr; exact (hEsymm _).trans (euclideanNorm_basisVec i).le
      _ = ρ⁻¹ := mul_one _
  have hyn : ∀ i, ‖((y i, 0) : Vec d × ℝ)‖ ≤ ρ⁻¹ := fun i =>
    norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (inv_nonneg.2 hρ.le)).2 fun k => by
      rw [Real.norm_eq_abs]; exact hy i k, by simpa using inv_nonneg.2 hρ.le⟩
  have hLt : ‖Linv ((0 : Vec d), (1 : ℝ))‖ ≤ (ρ ^ 2)⁻¹ := by
    rw [hLinv]
    refine norm_prod_le_iff.2 ⟨?_, ?_⟩
    · simp only [map_zero, smul_zero, norm_zero]; positivity
    · rw [mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ2)]
  set G : Fin d → Vec d × ℝ → ℝ :=
    fun i p => ∑ k : Fin d, y i k * fderiv ℝ V p (PDE.basisVec k, 0) with hGdef
  have hDW : ∀ i, ∀ q ∈ O, fderiv ℝ (fun q => V (Ψ q)) q (PDE.basisVec i, 0) = G i (Ψ q) := by
    intro i q hq
    rw [(hWd q hq).fderiv, ContinuousLinearMap.comp_apply, hLe, clm_apply_spatial_eq_sum]
  have hGc : ∀ i, ContDiffOn ℝ 1 (G i) (caloricUnitCutoffNeighborhood d) := fun i =>
    ContDiffOn.sum fun k _ =>
      contDiffOn_const.mul (contDiffOn_fderiv_caloricUnitCommutatorIntegral_space hint3 k)
  have hGd : ∀ i, ∀ p ∈ caloricUnitCutoffNeighborhood d, HasFDerivAt (G i)
      (∑ k : Fin d, y i k • fderiv ℝ (fun q => fderiv ℝ V q (PDE.basisVec k, 0)) p) p :=
    fun i p hp => HasFDerivAt.fun_sum fun k _ =>
      ((hasFDerivAt_fderiv_caloricUnitCommutatorIntegral_space hint3 k
        hp).differentiableAt.hasFDerivAt).const_mul (y i k)
  set Iv := ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |v₃.toFun z| with hIvdef
  have hIv0 : 0 ≤ Iv := integral_nonneg fun _ => abs_nonneg _
  have hGn : ∀ i, ∀ p ∈ caloricUnitCutoffNeighborhood d,
      ‖∑ k : Fin d, y i k • fderiv ℝ (fun q => fderiv ℝ V q (PDE.basisVec k, 0)) p‖ ≤
        d * (ρ⁻¹ * (C₀ * Iv)) := by
    intro i p hp
    refine (norm_sum_le _ _).trans ?_
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin d)),
        ‖y i k • fderiv ℝ (fun q => fderiv ℝ V q (PDE.basisVec k, 0)) p‖ ≤
          ρ⁻¹ * (C₀ * Iv) := fun k _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hy i k) ((hunit _ hint3 p hp).2.2 k) (norm_nonneg _)
        (inv_nonneg.2 hρ.le)
    refine (Finset.sum_le_sum hk).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDWd : ∀ i, ∀ q ∈ O,
      HasFDerivAt (fun q => fderiv ℝ (fun q => V (Ψ q)) q (PDE.basisVec i, 0))
        ((∑ k : Fin d, y i k • fderiv ℝ (fun q => fderiv ℝ V q (PDE.basisVec k, 0))
          (Ψ q)).comp Linv) q := by
    intro i q hq
    refine ((hGd i _ (hΨO q hq)).comp q (hΨd q)).congr_of_eventuallyEq ?_
    filter_upwards [hOopen.mem_nhds hq] with q' hq'
    exact hDW i q' hq'
  have key : ∀ (k n : ℕ), d + 2 + k = n → ∀ a : ℝ, a ≤ (d : ℝ) + 1 →
      a * C₀ * (Jw / ρ ^ (d + 2)) * (ρ⁻¹) ^ k ≤ (d + 1) * C₀ / ρ ^ n * Jw := by
    intro k n hn a ha
    subst hn
    have hpk : 0 < ρ ^ (d + 2 + k) := pow_pos hρ _
    have e : a * C₀ * (Jw / ρ ^ (d + 2)) * (ρ⁻¹) ^ k = a * C₀ * Jw / ρ ^ (d + 2 + k) := by
      rw [inv_pow, pow_add]; field_simp; ring
    rw [e, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hpk.le
    have := mul_nonneg hC₀.le hJw0
    nlinarith
  have hCI : C₀ * Iv ≤ C₀ * (Jw / ρ ^ (d + 2)) := mul_le_mul_of_nonneg_left hIv hC₀.le
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨fun q => V (Ψ q), ?_, ?_, ?_, ?_⟩
  · have hS₁ : MeasurableSet (ball x₀ (ρ / 2) ×ˢ Ioc (t₀ - (ρ / 2) ^ 2) t₀) :=
      (measurableSet_ball' x₀ _).prod measurableSet_Ioc
    refine (ae_restrict_iff' hS₁).2 (ae_iff.2 (measure_mono_null ?_ himg))
    intro q hq
    simp only [mem_ofPred_eq, not_imp] at hq
    obtain ⟨hqS, hqne⟩ := hq
    refine ⟨Ψ q, ⟨⟨hΨspace q (1 / 2) ?_, ?_, ?_⟩, ?_⟩, hΦΨ q⟩
    · have h : euclideanNorm (q.1 - x₀) < ρ / 2 := hqS.1
      linarith
    · rw [hΨtime, lt_div_iff₀ hρ2]; linarith [hqS.2.1]
    · rw [hΨtime]; exact div_nonpos_of_nonpos_of_nonneg (by linarith [hqS.2.2]) hρ2.le
    · intro heq
      apply hqne
      show V (Ψ q) = w.toFun q
      rw [← heq, hv₃fun, hv₂fun, hΦΨ q]
  · exact (contDiffOn_caloricUnitCommutatorIntegral hint3).comp hΨcd.contDiffOn
      (fun q hq => hΨO q hq)
  · exact fun i => ((hGc i).comp hΨcd.contDiffOn (fun q hq => hΨO q hq)).congr
      (fun q hq => hDW i q hq)
  · intro q hq
    have hΨq := hΨO q hq
    obtain ⟨b0, b1, -⟩ := hunit v₃.toFun hint3 (Ψ q) hΨq
    refine ⟨?_, fun i => ?_, fun i j => ?_, fun i => ?_, ?_⟩
    · calc |V (Ψ q)| ≤ 1 * C₀ * (Jw / ρ ^ (d + 2)) * (ρ⁻¹) ^ 0 := by
            rw [pow_zero, mul_one, one_mul]; exact b0.trans hCI
        _ ≤ _ := key 0 (d + 2) rfl 1 (by linarith)
    · rw [(hWd q hq).fderiv, ContinuousLinearMap.comp_apply, hLe]
      have h1 := (fderiv ℝ V (Ψ q)).le_opNorm (y i, 0)
      rw [Real.norm_eq_abs] at h1
      calc _ ≤ ‖fderiv ℝ V (Ψ q)‖ * ‖((y i, 0) : Vec d × ℝ)‖ := h1
        _ ≤ (C₀ * Iv) * ρ⁻¹ := mul_le_mul b1 (hyn i) (norm_nonneg _) (by positivity)
        _ ≤ 1 * C₀ * (Jw / ρ ^ (d + 2)) * (ρ⁻¹) ^ 1 := by
            rw [one_mul, pow_one]
            exact mul_le_mul_of_nonneg_right hCI (inv_nonneg.2 hρ.le)
        _ ≤ _ := key 1 (d + 3) (by ring) 1 (by linarith)
    · rw [(hDWd i q hq).fderiv, ContinuousLinearMap.comp_apply, hLe]
      set S := ∑ k : Fin d, y i k • fderiv ℝ (fun q => fderiv ℝ V q (PDE.basisVec k, 0)) (Ψ q)
      have h1 := S.le_opNorm (y j, 0)
      rw [Real.norm_eq_abs] at h1
      calc _ ≤ ‖S‖ * ‖((y j, 0) : Vec d × ℝ)‖ := h1
        _ ≤ (d * (ρ⁻¹ * (C₀ * Iv))) * ρ⁻¹ :=
            mul_le_mul (hGn i _ hΨq) (hyn j) (norm_nonneg _) (by positivity)
        _ ≤ d * C₀ * (Jw / ρ ^ (d + 2)) * (ρ⁻¹) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hCI hd0
            calc _ = (d * (C₀ * Iv)) * (ρ⁻¹) ^ 2 := by ring
              _ ≤ (d * (C₀ * (Jw / ρ ^ (d + 2)))) * (ρ⁻¹) ^ 2 :=
                  mul_le_mul_of_nonneg_right this (by positivity)
              _ = _ := by ring
        _ ≤ _ := key 2 (d + 4) (by ring) d (by linarith)
    · rw [(hDWd i q hq).fderiv, ContinuousLinearMap.comp_apply]
      set S := ∑ k : Fin d, y i k • fderiv ℝ (fun q => fderiv ℝ V q (PDE.basisVec k, 0)) (Ψ q)
      have h1 := S.le_opNorm (Linv ((0 : Vec d), (1 : ℝ)))
      rw [Real.norm_eq_abs] at h1
      calc _ ≤ ‖S‖ * ‖Linv ((0 : Vec d), (1 : ℝ))‖ := h1
        _ ≤ (d * (ρ⁻¹ * (C₀ * Iv))) * (ρ ^ 2)⁻¹ :=
            mul_le_mul (hGn i _ hΨq) hLt (norm_nonneg _) (by positivity)
        _ ≤ d * C₀ * (Jw / ρ ^ (d + 2)) * (ρ⁻¹) ^ 3 := by
            have := mul_le_mul_of_nonneg_left hCI hd0
            calc _ = (d * (C₀ * Iv)) * (ρ⁻¹) ^ 3 := by rw [← inv_pow]; ring
              _ ≤ (d * (C₀ * (Jw / ρ ^ (d + 2)))) * (ρ⁻¹) ^ 3 :=
                  mul_le_mul_of_nonneg_right this (by positivity)
              _ = _ := by ring
        _ ≤ _ := key 3 (d + 5) (by ring) d (by linarith)
    · rw [(hWd q hq).fderiv, ContinuousLinearMap.comp_apply]
      have h1 := (fderiv ℝ V (Ψ q)).le_opNorm (Linv ((0 : Vec d), (1 : ℝ)))
      rw [Real.norm_eq_abs] at h1
      calc _ ≤ ‖fderiv ℝ V (Ψ q)‖ * ‖Linv ((0 : Vec d), (1 : ℝ))‖ := h1
        _ ≤ (C₀ * Iv) * (ρ ^ 2)⁻¹ := mul_le_mul b1 hLt (norm_nonneg _) (by positivity)
        _ ≤ 1 * C₀ * (Jw / ρ ^ (d + 2)) * (ρ⁻¹) ^ 2 := by
            rw [one_mul, ← inv_pow]
            exact mul_le_mul_of_nonneg_right hCI (by positivity)
        _ ≤ _ := key 2 (d + 4) (by ring) 1 (by linarith)

/-! ### Symmetry of the spatial second derivatives -/

/-- If `W` and its spatial derivatives `∂_k W` are differentiable on an open set, then
`∂_j ∂_i W = ∂_i ∂_j W` there. -/
theorem fderiv_spatialDeriv_comm {W : Vec d × ℝ → ℝ} {O : Set (Vec d × ℝ)} (hO : IsOpen O)
    (hW : ∀ q ∈ O, DifferentiableAt ℝ W q)
    (hDW : ∀ k : Fin d, ∀ q ∈ O,
      DifferentiableAt ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) q)
    {p : Vec d × ℝ} (hp : p ∈ O) (i j : Fin d) :
    fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec i, 0)) p (PDE.basisVec j, 0) =
      fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec j, 0)) p (PDE.basisVec i, 0) := by
  have hι : ∀ y : Vec d, HasFDerivAt (fun y : Vec d => (y, p.2))
      (ContinuousLinearMap.inl ℝ (Vec d) ℝ) y := fun y => hasFDerivAt_prodMk_left y p.2
  have hOt : (fun y : Vec d => (y, p.2)) ⁻¹' O ∈ 𝓝 p.1 :=
    (hO.preimage (continuous_id.prodMk continuous_const)).mem_nhds hp
  set f' : Vec d → Vec d →L[ℝ] ℝ := fun y => ∑ k : Fin d,
    fderiv ℝ W (y, p.2) (PDE.basisVec k, 0) • (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ)
    with hf'
  have hf : ∀ᶠ y in 𝓝 p.1, HasFDerivAt (fun y => W (y, p.2)) (f' y) y := by
    filter_upwards [hOt] with y hy
    have h := (hW _ hy).hasFDerivAt.comp y (hι y)
    have e : f' y = (fderiv ℝ W (y, p.2)).comp (ContinuousLinearMap.inl ℝ (Vec d) ℝ) := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        clm_apply_spatial_eq_sum, hf', _root_.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by
        rw [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          mul_comm]
    rw [e]
    exact h
  have hx : HasFDerivAt f' (∑ k : Fin d,
      ((fderiv ℝ (fun q => fderiv ℝ W q (PDE.basisVec k, 0)) p).comp
        (ContinuousLinearMap.inl ℝ (Vec d) ℝ)).smulRight
          (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ)) p.1 :=
    HasFDerivAt.fun_sum fun k _ =>
      ((hDW k p hp).hasFDerivAt.comp p.1 (hι p.1)).smul_const
        (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ)
  have hsym := second_derivative_symmetric_of_eventually hf hx (PDE.basisVec j) (PDE.basisVec i)
  simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, PDE.basisVec_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at hsym
  exact hsym

/-! ### The spatial gradient of a representative -/

/-- A function that is `C¹` near `B × J` and equal almost everywhere there to a parabolic energy
function `w` has the gradient of `w` as its classical spatial gradient almost everywhere there. -/
theorem ae_parSpaceGrad_eq_grad {U : Set (Vec d)} {I : Set ℝ} (hU : MeasurableSet U)
    (w : PDE.ParH1Function U I) {B : Set (Vec d)} {J : Set ℝ} (hB : IsOpen B) (hBU : B ⊆ U)
    (hJ : MeasurableSet J) (hJI : J ⊆ I) {O : Set (Vec d × ℝ)} (hO : IsOpen O)
    (hBJ : B ×ˢ J ⊆ O) {W : Vec d × ℝ → ℝ} (hW : ContDiffOn ℝ 1 W O)
    (hWw : ∀ᵐ z ∂(volume.restrict (B ×ˢ J)), W z = w.toFun z) :
    ∀ᵐ z ∂(volume.restrict (B ×ˢ J)), PDE.parSpaceGrad W z = w.grad z := by
  set μ : Measure (Vec d) := volume.restrict B
  set ν : Measure ℝ := volume.restrict J
  have hprod : μ.prod ν = volume.restrict (B ×ˢ J) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hswap : ∀ {p : Vec d × ℝ → Prop}, (∀ᵐ z ∂(μ.prod ν), p z) →
      ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, p (x, t) := fun h =>
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)
  have h1 : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, W (x, t) = w.toFun (x, t) := hswap (by rw [hprod]; exact hWw)
  have h2 : ∀ᵐ t ∂ν, PDE.HasWeakGradientOn U (PDE.parSlice w.toFun t)
      (PDE.parSlice w.grad t) := ae_mono (Measure.restrict_mono hJI le_rfl) w.sliceWeakGradient
  have h3 : ∀ᵐ t ∂ν, ∀ i : Fin d, MemLp (U.indicator fun y => w.grad (y, t) i) 2 volume := by
    rw [ae_all_iff]; intro i
    exact ae_mono (Measure.restrict_mono hJI le_rfl)
      (PDE.Parabolic.Energy.ae_slice_memLp (g := fun z => w.grad z i) hU (w.gradMemL2 i))
  have hslice : ∀ᵐ t ∂ν, ∀ i : Fin d, ∀ᵐ x ∂μ,
      PDE.parSpaceGrad W (x, t) i = w.grad (x, t) i := by
    filter_upwards [ae_restrict_mem hJ, h1, h2, h3] with t ht h1t h2t h3t
    intro i
    have hsl : ContDiffOn ℝ 1 (fun x => W (x, t)) B :=
      hW.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x hx => hBJ ⟨hx, ht⟩)
    have hcl := PDE.HasWeakGradientOn.of_contDiffOn hB hsl i
    have hrough : PDE.HasWeakPartialDerivOn B i (fun x => W (x, t))
        (fun x => w.grad (x, t) i) := by
      intro φ hφ hφc hφs
      have h := (PDE.HasWeakGradientOn.restrict hB hBU h2t) i φ hφ hφc hφs
      refine (integral_congr_ae ?_).trans h
      filter_upwards [h1t] with x hx
      simp only [PDE.parSlice, hx]
    have hloc1 : LocallyIntegrableOn
        (fun x => PDE.classicalGradient (fun x => W (x, t)) x i) B volume := by
      have hc : ContinuousOn (fun x => PDE.classicalGradient (fun x => W (x, t)) x i) B :=
        (hsl.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const
      exact hc.locallyIntegrableOn hB.measurableSet
    have hloc2 : LocallyIntegrableOn (fun x => w.grad (x, t) i) B volume := by
      have hm : MemLp (fun x => w.grad (x, t) i) 2 (volume.restrict B) :=
        ((memLp_indicator_iff_restrict hU).1 (h3t i)).mono_measure
          (Measure.restrict_mono hBU le_rfl)
      exact locallyIntegrableOn_of_locallyIntegrable_restrict (hm.locallyIntegrable (by norm_num))
    have hae := PDE.HasWeakPartialDerivOn.ae_eq hB hloc1 hloc2 hcl hrough
    filter_upwards [hae, ae_restrict_mem hB.measurableSet] with x hx hxB
    rw [← hx]
    have hd : DifferentiableAt ℝ W (x, t) :=
      (hW.differentiableOn one_ne_zero _ (hBJ ⟨hxB, ht⟩)).differentiableAt
        (hO.mem_nhds (hBJ ⟨hxB, ht⟩))
    have hfd := (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv
    simp only [PDE.classicalGradient_apply]
    rw [show (fun x => W (x, t)) = W ∘ fun x => (x, t) from rfl, hfd]
    rfl
  rw [← hprod]
  have hall : ∀ i : Fin d, ∀ᵐ z ∂(μ.prod ν), PDE.parSpaceGrad W z i = w.grad z i := by
    intro i
    have hgm : AEStronglyMeasurable (fun z => w.grad z i) (μ.prod ν) := by
      rw [hprod]
      exact ((w.gradMemL2 i).mono_measure
        (Measure.restrict_mono (prod_mono hBU hJI) le_rfl)).aestronglyMeasurable
    have hmk : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, w.grad (x, t) i = hgm.mk _ (x, t) := hswap hgm.ae_eq_mk
    have hmeas : MeasurableSet {z : Vec d × ℝ | PDE.parSpaceGrad W z i = hgm.mk _ z} :=
      measurableSet_eq_fun (measurable_fderiv_apply_const ℝ W (PDE.basisVec i, 0))
        hgm.stronglyMeasurable_mk.measurable
    have hmain : ∀ᵐ z ∂(μ.prod ν), PDE.parSpaceGrad W z i = hgm.mk _ z := by
      refine (Measure.ae_prod_iff_ae_ae hmeas).2 ((Measure.ae_ae_comm hmeas).2 ?_)
      filter_upwards [hslice, hmk] with t ht hmt
      filter_upwards [ht i, hmt] with x hx hmx
      rw [hx, hmx]
    filter_upwards [hmain, hgm.ae_eq_mk] with z hz1 hz2
    rw [hz1, hz2]
  filter_upwards [ae_all_iff.2 hall] with z hz
  funext i
  exact hz i

/-! ### The weak equation for the representative -/

/-- The weak equation of `w` holds for a representative `W` with its classical gradient, against
`C¹` tests supported in a set `P` where `W = w` and `∇W = ∇w` almost everywhere. -/
theorem integral_representative_weakIntegrand_eq_zero {A : Mat d} {U : Set (Vec d)}
    {I : Set ℝ} (w : PDE.ParH1Function U I)
    (hw : PDE.IsParabolicWeakSolution (fun _ => A) U I w) {P : Set (Vec d × ℝ)}
    (hPU : P ⊆ U ×ˢ interior I) {W : Vec d × ℝ → ℝ}
    (hWw : ∀ᵐ z ∂(volume.restrict P), W z = w.toFun z)
    (hgrad : ∀ᵐ z ∂(volume.restrict P), PDE.parSpaceGrad W z = w.grad z)
    {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφP : tsupport φ ⊆ P) :
    ∫ z, (-(W z * PDE.parTimeDeriv φ z) +
      PDE.vecDot (PDE.matVecMul A (PDE.parSpaceGrad W z)) (PDE.parSpaceGrad φ z)) = 0 := by
  obtain ⟨-, hzero⟩ := hw ⟨φ, hφ, hφc, hφP.trans hPU⟩
  have hvanishW : ∀ z, z ∉ P → (-(W z * PDE.parTimeDeriv φ z) +
      PDE.vecDot (PDE.matVecMul A (PDE.parSpaceGrad W z)) (PDE.parSpaceGrad φ z)) = 0 := by
    intro z hz
    have h0 : fderiv ℝ φ z = 0 := by
      by_contra h
      exact hz (hφP (support_fderiv_subset ℝ (Function.mem_support.2 h)))
    simp [PDE.parTimeDeriv, PDE.parSpaceGrad, h0, PDE.vecDot]
  have hvanish : ∀ z, z ∉ P → PDE.parWeakIntegrand (fun _ => A) w φ z = 0 := fun z hz =>
    PDE.Parabolic.Rescale.parWeakIntegrand_eq_zero_of_notMem_tsupport _ w fun h => hz (hφP h)
  have hvanish' : ∀ z, z ∉ U ×ˢ I → PDE.parWeakIntegrand (fun _ => A) w φ z = 0 :=
    fun z hz => hvanish z fun h => hz ⟨(hPU h).1, interior_subset (hPU h).2⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvanishW]
  change ∫ z in U ×ˢ I, PDE.parWeakIntegrand (fun _ => A) w φ z = 0 at hzero
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvanish',
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish] at hzero
  rw [← hzero]
  refine integral_congr_ae ?_
  filter_upwards [hWw, hgrad] with z h1 h2
  simp only [PDE.parWeakIntegrand, h1, h2]

end QSH
