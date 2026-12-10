import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821

/-!
# Section 8.6: Corollary 8.21, the derivatives of `Ḡ` as time integrals

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
(8.49) (AKM.txt 19906–19911) and the passage from (8.71) to (8.75) in the proof of Corollary 8.21
(AKM.txt 21436–21443), which integrates (8.71) in time. That passage uses, for `d > 2` and
`w ≠ 0`,

`∂_kḠ(w) = ∫_0^∞ ∂_kP̄(t, w) dt` and `∂_i∂_kḠ(w) = ∫_0^∞ ∂_i∂_kP̄(t, w) dt`,

which the print does not state (filled gap: differentiation under the integral, with the
Gaussian bounds of `∇P̄` and `∇²P̄` of `HomogenizedHeatKernel.lean` as dominating functions on a
neighbourhood of `w`).

* `hasFDerivAt_setIntegral_Ioi_of_integrable`: the general step, for a family `f(t, ·)` of
  differentiable functions with `t ↦ f(t, w)` integrable and
  `|∂_kf(t, w)| ⩽ K₁ t^{-γ₁} gaussianDecay α t w`; `hasFDerivAt_setIntegral_Ioi_of_gaussian`, the
  same with `|f(t, w)| ⩽ K₀ t^{-γ₀} gaussianDecay α t w` for the integrability.
* `coordinateDerivative_homogenizedEllipticGreen` and
  `coordinateDerivative_two_homogenizedEllipticGreen`: the two identities above.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanSq_nonneg_c821g (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem euclideanNorm_sq_c821g (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg_c821g x)

private theorem euclideanNorm_eq_norm_c821g (x : Vec d) :
    euclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold euclideanNorm euclideanSq dot
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq]

private theorem euclideanNorm_sub_le_c821g (x y : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  rw [euclideanNorm_eq_norm_c821g, euclideanNorm_eq_norm_c821g, euclideanNorm_eq_norm_c821g,
    WithLp.toLp_sub]
  exact norm_sub_le _ _

private theorem continuous_euclideanNorm_c821g : Continuous (fun z : Vec d => euclideanNorm z) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-! ## Linear forms on `ℝ^d` -/

/-- A linear form on `ℝ^d` is `h ↦ ∑_k L(e_k) h_k`. -/
theorem clm_eq_sum_unitVector (L : Vec d →L[ℝ] ℝ) :
    L = ∑ k : Fin d, L (unitVector k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k := by
  refine ContinuousLinearMap.ext fun h => ?_
  have hv : h = ∑ k : Fin d, h k • (unitVector k : Vec d) := by
    ext i
    simp [unitVector, Finset.sum_apply, Pi.single_apply]
  rw [sum_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, mul_comm]

/-- `‖L‖ ⩽ ∑_k |L(e_k)|` (the sup norm on `ℝ^d`). -/
theorem norm_clm_le_sum_unitVector (L : Vec d →L[ℝ] ℝ) : ‖L‖ ≤ ∑ k : Fin d, |L (unitVector k)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun k _ => abs_nonneg _)
    fun h => ?_
  conv_lhs => rw [clm_eq_sum_unitVector L]
  rw [sum_apply, Finset.sum_mul, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := norm_le_pi_norm h k
  rwa [Real.norm_eq_abs] at this

/-! ## Measurability in time of a coordinate derivative -/

/-- **`t ↦ ∂_kg(t, w)` is measurable** on `(0, ∞)` when `t ↦ g(t, w')` is for every `w'` and
`g(t, ·)` is differentiable: it is the limit of the difference quotients `(n + 1)(g(t, w +
e_k/(n + 1)) - g(t, w))`. -/
theorem aestronglyMeasurable_coordinateDerivative_time {g : ℝ → Vec d → ℝ}
    (hg : ∀ w, AEStronglyMeasurable (fun t => g t w) (volume.restrict (Ioi (0 : ℝ))))
    (hdiff : ∀ t : ℝ, 0 < t → Differentiable ℝ (g t)) (k : Fin d) (w : Vec d) :
    AEStronglyMeasurable (fun t => coordinateDerivative k (g t) w) (volume.restrict (Ioi 0)) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun (n : ℕ) t => ((n : ℝ) + 1) * (g t (w + ((n : ℝ) + 1)⁻¹ • unitVector k) - g t w))
    (fun n => ((hg _).sub (hg w)).const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have hd : HasDerivAt (fun s : ℝ => g t (w + s • unitVector k))
      (coordinateDerivative k (g t) w) 0 := by
    have hline : HasDerivAt (fun s : ℝ => w + s • (unitVector k : Vec d)) (unitVector k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector k : Vec d)).const_add w
    have h := (hdiff t ht (w + (0 : ℝ) • unitVector k)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    rw [zero_smul, add_zero] at h
    exact h
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
  have hn : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    · simp only [mem_compl_iff, mem_singleton_iff]
      exact inv_ne_zero (by positivity)
  refine (hs.comp hn).congr fun n => ?_
  simp [inv_inv, smul_eq_mul]

/-! ## Differentiation under the time integral -/

/-- **Differentiation under `∫_0^∞`**: for `w ≠ 0` and a family `f(t, ·)` of differentiable
functions, measurable in `t`, with `t ↦ f(t, w)` integrable on `(0, ∞)` and
`|∂_kf(t, w')| ⩽ K₁ t^{-γ₁} gaussianDecay α t w'` (`d/2 + γ₁ - 1 > 0`), the function
`w' ↦ ∫_0^∞ f(t, w') dt` is differentiable at `w` and `∂_k ∫_0^∞ f(t, ·) dt = ∫_0^∞ ∂_kf(t, ·) dt`
there. On `|w' - w| < |w|/2`, `gaussianDecay α t w' ⩽ gaussianDecay (α/4) t w` dominates. -/
theorem hasFDerivAt_setIntegral_Ioi_of_integrable {f : ℝ → Vec d → ℝ}
    (hfm : ∀ w, AEStronglyMeasurable (fun t => f t w) (volume.restrict (Ioi (0 : ℝ))))
    (hdiff : ∀ t : ℝ, 0 < t → Differentiable ℝ (f t))
    {α γ₁ K₁ : ℝ} (hα : 0 < α) (hK₁ : 0 ≤ K₁) (hγ₁ : 0 < (d : ℝ) / 2 + γ₁ - 1)
    (h1 : ∀ t : ℝ, 0 < t → ∀ w (k : Fin d),
      |coordinateDerivative k (f t) w| ≤ K₁ * (t ^ (-γ₁) * gaussianDecay α t w))
    {w : Vec d} (hw : 0 < euclideanNorm w) (hFi : IntegrableOn (fun t => f t w) (Ioi 0)) :
    HasFDerivAt (fun w' => ∫ t in Ioi (0 : ℝ), f t w')
        (∫ t in Ioi (0 : ℝ), fderiv ℝ (f t) w) w ∧
      ∀ k : Fin d, IntegrableOn (fun t => coordinateDerivative k (f t) w) (Ioi 0) ∧
        coordinateDerivative k (fun w' => ∫ t in Ioi (0 : ℝ), f t w') w =
          ∫ t in Ioi (0 : ℝ), coordinateDerivative k (f t) w := by
  set s : Set (Vec d) := {w' | euclideanNorm (w' - w) < euclideanNorm w / 2} with hsdef
  have hs : s ∈ 𝓝 w := by
    refine (isOpen_lt (continuous_euclideanNorm_c821g.comp (continuous_id.sub continuous_const))
      continuous_const).mem_nhds ?_
    show euclideanNorm (w - w) < euclideanNorm w / 2
    have h0' : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    rw [sub_self, h0']
    linarith
  have hdec : ∀ t : ℝ, 0 < t → ∀ w' ∈ s, gaussianDecay α t w' ≤ gaussianDecay (α / 4) t w := by
    intro t ht w' hw'
    have h1' : euclideanNorm w ≤ euclideanNorm w' + euclideanNorm (w' - w) := by
      have := euclideanNorm_sub_le_c821g w' (w' - w)
      rwa [sub_sub_cancel] at this
    have h2 : euclideanNorm w / 2 ≤ euclideanNorm w' := by
      have : euclideanNorm (w' - w) < euclideanNorm w / 2 := hw'
      linarith
    have hS : euclideanSq w / 4 ≤ euclideanSq w' := by
      rw [← euclideanNorm_sq_c821g w, ← euclideanNorm_sq_c821g w']
      nlinarith [hw.le]
    unfold gaussianDecay
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg ht.le _)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith
  have hα4 : 0 < α / 4 := by positivity
  have hbi : IntegrableOn (fun t => (d : ℝ) * K₁ * (t ^ (-γ₁) * gaussianDecay (α / 4) t w))
      (Ioi 0) :=
    (integral_rpow_mul_gaussianDecay (β := γ₁) hα4 hw hγ₁).1.const_mul _
  have hb : ∀ t : ℝ, 0 < t → ∀ x ∈ s,
      ‖fderiv ℝ (f t) x‖ ≤ (d : ℝ) * K₁ * (t ^ (-γ₁) * gaussianDecay (α / 4) t w) := by
    intro t ht x hx
    refine (norm_clm_le_sum_unitVector _).trans ?_
    have hk : ∀ k : Fin d, |fderiv ℝ (f t) x (unitVector k)| ≤
        K₁ * (t ^ (-γ₁) * gaussianDecay (α / 4) t w) := fun k =>
      (h1 t ht x k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hdec t ht x hx) (Real.rpow_nonneg ht.le _)) hK₁)
    refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hF'm : AEStronglyMeasurable (fun t => fderiv ℝ (f t) w) (volume.restrict (Ioi 0)) := by
    have e : (fun t => fderiv ℝ (f t) w) = fun t => ∑ k : Fin d,
        coordinateDerivative k (f t) w •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k :=
      funext fun t => clm_eq_sum_unitVector _
    rw [e]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (aestronglyMeasurable_coordinateDerivative_time hfm hdiff k w).smul_const _
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ s,
      ‖fderiv ℝ (f t) x‖ ≤ (d : ℝ) * K₁ * (t ^ (-γ₁) * gaussianDecay (α / 4) t w) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht x hx => hb t ht x hx)
  have hdiff' : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x ∈ s,
      HasFDerivAt (fun w' => f t w') (fderiv ℝ (f t) x) x :=
    (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht x _ => (hdiff t ht x).hasFDerivAt)
  have H := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun w' t => f t w') hs
    (Eventually.of_forall hfm) hFi hF'm hbound hbi hdiff'
  have hF'i : Integrable (fun t => fderiv ℝ (f t) w) (volume.restrict (Ioi 0)) :=
    Integrable.mono' hbi hF'm (hbound.mono fun t ht => ht w (mem_of_mem_nhds hs))
  refine ⟨H, fun k => ⟨?_, ?_⟩⟩
  · refine Integrable.mono'
      ((integral_rpow_mul_gaussianDecay (β := γ₁) hα hw hγ₁).1.const_mul K₁)
      (aestronglyMeasurable_coordinateDerivative_time hfm hdiff k w)
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    rw [Real.norm_eq_abs]
    exact h1 t ht w k
  · show fderiv ℝ (fun w' => ∫ t in Ioi (0 : ℝ), f t w') w (unitVector k) = _
    rw [H.fderiv, ContinuousLinearMap.integral_apply hF'i]
    rfl

/-- **Differentiation under `∫_0^∞`**, with `|f(t, w')| ⩽ K₀ t^{-γ₀} gaussianDecay α t w'` for the
integrability (`hasFDerivAt_setIntegral_Ioi_of_integrable`). -/
theorem hasFDerivAt_setIntegral_Ioi_of_gaussian {f : ℝ → Vec d → ℝ}
    (hfm : ∀ w, AEStronglyMeasurable (fun t => f t w) (volume.restrict (Ioi (0 : ℝ))))
    (hdiff : ∀ t : ℝ, 0 < t → Differentiable ℝ (f t))
    {α γ₀ γ₁ K₀ K₁ : ℝ} (hα : 0 < α) (hK₁ : 0 ≤ K₁)
    (hγ₀ : 0 < (d : ℝ) / 2 + γ₀ - 1) (hγ₁ : 0 < (d : ℝ) / 2 + γ₁ - 1)
    (h0 : ∀ t : ℝ, 0 < t → ∀ w, |f t w| ≤ K₀ * (t ^ (-γ₀) * gaussianDecay α t w))
    (h1 : ∀ t : ℝ, 0 < t → ∀ w (k : Fin d),
      |coordinateDerivative k (f t) w| ≤ K₁ * (t ^ (-γ₁) * gaussianDecay α t w))
    {w : Vec d} (hw : 0 < euclideanNorm w) :
    IntegrableOn (fun t => f t w) (Ioi 0) ∧
      HasFDerivAt (fun w' => ∫ t in Ioi (0 : ℝ), f t w')
        (∫ t in Ioi (0 : ℝ), fderiv ℝ (f t) w) w ∧
      ∀ k : Fin d, IntegrableOn (fun t => coordinateDerivative k (f t) w) (Ioi 0) ∧
        coordinateDerivative k (fun w' => ∫ t in Ioi (0 : ℝ), f t w') w =
          ∫ t in Ioi (0 : ℝ), coordinateDerivative k (f t) w := by
  have hFi : IntegrableOn (fun t => f t w) (Ioi 0) := by
    refine Integrable.mono' ((integral_rpow_mul_gaussianDecay (β := γ₀) hα hw hγ₀).1.const_mul K₀)
      (hfm w) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_))
    rw [Real.norm_eq_abs]
    exact h0 t ht w
  exact ⟨hFi, hasFDerivAt_setIntegral_Ioi_of_integrable hfm hdiff hα hK₁ hγ₁ h1 hw hFi⟩

/-! ## The derivatives of `Ḡ` -/

/-- `Ḡ(w) = ∫_0^∞ P̄(t, w) dt` for `d > 2` ((8.49) at the pole `0`). -/
theorem homogenizedEllipticGreen_eq_setIntegral (hd : 2 < d) (A : Mat d) (w : Vec d) :
    homogenizedEllipticGreen A w = ∫ t in Ioi (0 : ℝ), homogenizedHeatKernel A t w := by
  unfold homogenizedEllipticGreen ellipticGreenOf
  rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
  simp only [sub_zero]

private theorem abs_le_of_sqrt_mul_le {t a b : ℝ} (ht : 0 < t) (h : Real.sqrt t * |a| ≤ b) :
    |a| ≤ t ^ (-(1 / 2 : ℝ)) * b := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, inv_mul_eq_div, le_div_iff₀ hst, mul_comm]
  exact h

/-- **`∂_kḠ(w) = ∫_0^∞ ∂_kP̄(t, w) dt`** for `d > 2`, `w ≠ 0` (filled gap: differentiation under
the integral, `hasFDerivAt_setIntegral_Ioi_of_gaussian` with the bounds of `P̄` and `∇P̄`). -/
theorem coordinateDerivative_homogenizedEllipticGreen (hd : 2 < d) {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {w : Vec d} (hw : 0 < euclideanNorm w) (k : Fin d) :
    IntegrableOn (fun t => coordinateDerivative k (homogenizedHeatKernel A t) w) (Ioi 0) ∧
      coordinateDerivative k (homogenizedEllipticGreen A) w =
        ∫ t in Ioi (0 : ℝ), coordinateDerivative k (homogenizedHeatKernel A t) w := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨Kb, -, hb⟩ := exists_homogenizedHeatKernel_le_gaussianDecay (d := d) hα
  obtain ⟨C₁, hC₁, hD⟩ := exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hα
  have h0 : ∀ t : ℝ, 0 < t → ∀ w', |homogenizedHeatKernel A t w'| ≤
      Kb * (t ^ (-(0 : ℝ)) * gaussianDecay α t w') := by
    intro t ht w'
    rw [neg_zero, Real.rpow_zero, one_mul, abs_of_nonneg (hb A hsymm hA t ht w').1]
    exact (hb A hsymm hA t ht w').2
  have h1 : ∀ t : ℝ, 0 < t → ∀ w' (i : Fin d),
      |coordinateDerivative i (homogenizedHeatKernel A t) w'| ≤
        C₁ * (t ^ (-(1 / 2 : ℝ)) * gaussianDecay α t w') := by
    intro t ht w' i
    refine (abs_le_of_sqrt_mul_le ht (hD A hsymm hA t ht w' i)).trans (le_of_eq ?_)
    ring
  have H := hasFDerivAt_setIntegral_Ioi_of_gaussian (f := fun t w' => homogenizedHeatKernel A t w')
    (fun w' => (measurable_homogenizedHeatKernel_time A w').aestronglyMeasurable)
    (fun t _ => (contDiff_homogenizedHeatKernel A t).differentiable (by simp)) hα.1 hC₁
    (by linarith) (by linarith) h0 h1 hw
  have hG : homogenizedEllipticGreen A = fun w' => ∫ t in Ioi (0 : ℝ), homogenizedHeatKernel A t w' :=
    funext (homogenizedEllipticGreen_eq_setIntegral hd A)
  rw [hG]
  exact H.2.2 k

/-- **`∂_i∂_kḠ(w) = ∫_0^∞ ∂_i∂_kP̄(t, w) dt`** for `d > 2`, `w ≠ 0` (filled gap: the identity of
`coordinateDerivative_homogenizedEllipticGreen` holds on the open set `{w' ≠ 0}`, then
`hasFDerivAt_setIntegral_Ioi_of_gaussian` with the bounds of `∇P̄` and `∇²P̄`). -/
theorem coordinateDerivative_two_homogenizedEllipticGreen (hd : 2 < d) {A : Mat d}
    (hsymm : A.transpose = A) {Λ' : ℝ} (hA : HomogenizedMatrixBounds A Λ') {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ'⁻¹) {w : Vec d} (hw : 0 < euclideanNorm w) (i k : Fin d) :
    IntegrableOn (fun t => coordinateDerivative i
        (coordinateDerivative k (homogenizedHeatKernel A t)) w) (Ioi 0) ∧
      coordinateDerivative i (coordinateDerivative k (homogenizedEllipticGreen A)) w =
        ∫ t in Ioi (0 : ℝ), coordinateDerivative i
          (coordinateDerivative k (homogenizedHeatKernel A t)) w := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C₁, hC₁, hD⟩ := exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hα
  obtain ⟨C₂, hC₂, hD2⟩ := exists_coordinateDerivative_two_homogenizedHeatKernel_le_gaussianDecay
    (d := d) hα
  have hsm : ∀ t : ℝ, Differentiable ℝ (homogenizedHeatKernel A t) := fun t =>
    (contDiff_homogenizedHeatKernel A t).differentiable (by simp)
  have hdk : ∀ t : ℝ, Differentiable ℝ (coordinateDerivative k (homogenizedHeatKernel A t)) :=
    fun t => (((contDiff_homogenizedHeatKernel A t).fderiv_right (m := 1) (by simp)).clm_apply
      contDiff_const).differentiable (by simp)
  have h0 : ∀ t : ℝ, 0 < t → ∀ w',
      |coordinateDerivative k (homogenizedHeatKernel A t) w'| ≤
        C₁ * (t ^ (-(1 / 2 : ℝ)) * gaussianDecay α t w') := by
    intro t ht w'
    refine (abs_le_of_sqrt_mul_le ht (hD A hsymm hA t ht w' k)).trans (le_of_eq ?_)
    ring
  have h1 : ∀ t : ℝ, 0 < t → ∀ w' (j : Fin d),
      |coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t)) w'| ≤
        C₂ * (t ^ (-(1 : ℝ)) * gaussianDecay α t w') := by
    intro t ht w' j
    have h := hD2 A hsymm hA t ht w' j k
    rw [Real.rpow_neg_one]
    rw [← mul_assoc, mul_comm C₂, mul_assoc, inv_mul_eq_div, le_div_iff₀ ht, mul_comm]
    exact h
  have H := hasFDerivAt_setIntegral_Ioi_of_gaussian
    (f := fun t w' => coordinateDerivative k (homogenizedHeatKernel A t) w')
    (fun w' => aestronglyMeasurable_coordinateDerivative_time
      (fun w'' => (measurable_homogenizedHeatKernel_time A w'').aestronglyMeasurable)
      (fun t _ => hsm t) k w')
    (fun t _ => hdk t) hα.1 hC₂ (by linarith) (by linarith) h0 h1 hw
  have hloc : coordinateDerivative k (homogenizedEllipticGreen A) =ᶠ[𝓝 w]
      fun w' => ∫ t in Ioi (0 : ℝ), coordinateDerivative k (homogenizedHeatKernel A t) w' := by
    filter_upwards [(isOpen_lt continuous_const continuous_euclideanNorm_c821g).mem_nhds hw]
      with w' hw'
    exact (coordinateDerivative_homogenizedEllipticGreen hd hsymm hA hα hw' k).2
  refine ⟨(H.2.2 i).1, ?_⟩
  show fderiv ℝ (coordinateDerivative k (homogenizedEllipticGreen A)) w (unitVector i) = _
  rw [hloc.fderiv_eq]
  exact (H.2.2 i).2

end QSH
