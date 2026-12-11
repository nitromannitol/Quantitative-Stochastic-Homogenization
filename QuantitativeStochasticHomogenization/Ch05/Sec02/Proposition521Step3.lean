import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Green
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521CellMajorant
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Mesh

/-!
# Proposition 5.21, Step 3: the test norms on the annulus with the radius explicit

Armstrong–Kuusi–Mourrat, proof of Proposition 5.21, Step 3 (AKM 13456-13497). The increment
`(χ_{2r} − χ_r)∇(u_{x,t} − u_{y,t})` is measured in `W^{d,1}` on the annulus `r ≤ |z| ≤ 4r`,
`r ≥ 4`, and the constant must not depend on `r`: the derivatives of order `k` are
`O(r^{−(d+k)})` there and the volume is `O(r^d)`.

The library's `exists_smoothSobolevOneNorm_le` hides the dependence on the support radius. At the
integral exponent `d` of (5.55) the test norm has no fractional part, and this file records:

* `smoothSobolevOneNorm_natCast_le_of_foldr_le`: `‖f‖_{W^{n,1}} ≤ (n + 1)^d (2R)^d B` for `f`
  supported in the cube `{‖x‖ ≤ R}` with all derivatives of order `≤ n` bounded by `B`;
* `exists_abs_foldr_annulusGradient_le`: the derivatives of order `m` of `(χ_{2r} − χ_r) ∂ᵢu` are
  `≤ C r^{−d−m} ‖F‖₁`;
* `exists_vecSmoothSobolevOneNorm_annulus_le`: `‖(χ_{2r} − χ_r) P_ā F‖_{W^{d,1}} ≤ C ‖F‖₁`;
* `exists_abs_annulusGradientField_le`: with (5.55), `|W((χ_{2r} − χ_r) P_ā G)| ≤ C Y ‖G‖₁`;
* `exists_abs_annulusGradientField_cutoffHeat_le_mesh`: the first display after the Green bounds,
  the supremum over `x` by the supremum over the mesh `t r^{−d/2} ℤ^d` plus `C Y r^{−d/2}`;
* `exists_integral_euclideanNorm_cutoffHeatVecTest_sub_le`: the printed `L¹` increment
  `‖χ [Φ(t, · − y) − Φ(t, · − x)]‖₁ ≤ C t^{−1/2} |x − y|`.
* `exists_norm_iteratedFDeriv_euclideanCutoff_le`: `‖∇^m χ_r‖ ≤ C r^{−m}`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal ContDiff

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- **The `W^{n,1}` norm with the volume explicit.** For an integer exponent `n` and a test `f`
supported in the cube `{‖x‖ ≤ R}` whose coordinate derivatives of order `≤ n` are bounded by `B`,
`‖f‖_{W^{n,1}} ≤ (n + 1)^d (2R)^d B`. -/
theorem smoothSobolevOneNorm_natCast_le_of_foldr_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (f : NoiseTest d)
    (hfR : tsupport (f : Vec d → ℝ) ⊆ Metric.closedBall 0 R) {B : ℝ} (hB : 0 ≤ B)
    (hfB : ∀ l : List (Fin d), l.length ≤ n → ∀ x,
      |l.foldr coordinateDerivative (f : Vec d → ℝ) x| ≤ B) :
    smoothSobolevOneNorm (n : ℝ≥0) f ≤ ENNReal.ofReal ((n + 1) ^ d * ((2 * R) ^ d * B)) := by
  have hm : ⌊((n : ℝ≥0) : ℝ)⌋₊ = n := by simp
  have hβ : ((n : ℝ≥0) : ℝ) - (⌊((n : ℝ≥0) : ℝ)⌋₊ : ℝ) = 0 := by rw [hm]; simp
  set K : Set (Vec d) := Metric.closedBall 0 R
  have hKm : MeasurableSet K := measurableSet_closedBall
  have hvol : volume K = ENNReal.ofReal ((2 * R) ^ d) := by
    rw [Real.volume_pi_closedBall _ hR, Fintype.card_fin]
  have hf : ContDiff ℝ ∞ (f : Vec d → ℝ) := f.contDiff
  have hvan : ∀ (l : List (Fin d)) x, x ∉ K → l.foldr coordinateDerivative (f : Vec d → ℝ) x = 0 :=
    fun l x hx => image_eq_zero_of_notMem_tsupport fun h =>
      hx (hfR (tsupport_foldr_coordinateDerivative_subset _ l h))
  have hL1 : ∀ {m : ℕ} (w : Fin d → Fin (m + 1)), ∑ j, (w j).val ≤ n →
      eLpNorm (multiIndexDerivative w (f : Vec d → ℝ)) 1 volume ≤
        ENNReal.ofReal ((2 * R) ^ d * B) := by
    intro m w hw
    have hlen : (multiIndexList w).length ≤ n := by rw [length_multiIndexList]; exact hw
    rw [eLpNorm_one_eq_lintegral_enorm (by
      exact (foldr_coordinateDerivative_contDiff hf
        (multiIndexList w)).continuous.aestronglyMeasurable :
        AEStronglyMeasurable (multiIndexDerivative w (f : Vec d → ℝ)) volume)]
    calc ∫⁻ x, ‖multiIndexDerivative w (f : Vec d → ℝ) x‖ₑ
        ≤ ∫⁻ x, K.indicator (fun _ => ENNReal.ofReal B) x := lintegral_mono fun x => by
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx, ← ofReal_norm, Real.norm_eq_abs]
            exact ENNReal.ofReal_le_ofReal (hfB (multiIndexList w) hlen x)
          · rw [Set.indicator_of_notMem hx]
            have : multiIndexDerivative w (f : Vec d → ℝ) x = 0 := hvan (multiIndexList w) x hx
            simp [this]
      _ = ENNReal.ofReal B * volume K := by rw [lintegral_indicator_const hKm]
      _ = ENNReal.ofReal ((2 * R) ^ d * B) := by
          rw [hvol, ← ENNReal.ofReal_mul hB, mul_comm]
  simp only [smoothSobolevOneNorm, hβ, ite_true, add_zero]
  calc _ ≤ ∑ _w : Fin d → Fin (⌊((n : ℝ≥0) : ℝ)⌋₊ + 1), ENNReal.ofReal ((2 * R) ^ d * B) := by
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs with hw
        · exact hL1 w (hw.trans hm.le)
        · exact zero_le
    _ = ENNReal.ofReal ((n + 1) ^ d * ((2 * R) ^ d * B)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, hm, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ d)]
        congr 1
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl

/-- **The derivatives of the cutoff `χ_r`**: `‖∇^m χ_r(x)‖ ≤ C r^{−m}` with `C = C(m, d)`. -/
theorem exists_norm_iteratedFDeriv_euclideanCutoff_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ x : Vec d,
      ‖iteratedFDeriv ℝ m (euclideanCutoff (d := d) r) x‖ ≤ C * r⁻¹ ^ m := by
  set E : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((EuclideanSpace.equiv (Fin d) ℝ).symm : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hb : ContDiff ℝ ∞ (euclideanCutoffBump d) := (euclideanCutoffBump d).contDiff
  obtain ⟨M, hM⟩ := ((hb.continuous_iteratedFDeriv (m := m) (by simp)).norm
    ).bounded_above_of_compact_support
    ((euclideanCutoffBump d).hasCompactSupport.iteratedFDeriv m).norm
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * ‖E‖ ^ m, by positivity, fun r hr x => ?_⟩
  set L : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d) := r⁻¹ • E
  have hfun : euclideanCutoff (d := d) r = (euclideanCutoffBump d) ∘ L := by
    funext y
    simp [euclideanCutoff, L, E, map_smul]
  rw [hfun, L.iteratedFDeriv_comp_right hb x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hL : ‖L‖ ≤ r⁻¹ * ‖E‖ := by
    refine (norm_smul_le r⁻¹ E).trans_eq ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ‖iteratedFDeriv ℝ m (euclideanCutoffBump d) (L x)‖ * ‖L‖ ^ m
      ≤ M * (r⁻¹ * ‖E‖) ^ m := by
        have := hM (L x)
        rw [norm_norm] at this
        exact mul_le_mul this (pow_le_pow_left₀ (norm_nonneg _) hL m) (by positivity) hM0
    _ = M * ‖E‖ ^ m * r⁻¹ ^ m := by ring

/-! ## The `L¹` norm of `χ [Φ(t, · − y) − Φ(t, · − x)] e_j` -/

theorem euclideanNorm_pi_single (j : Fin d) (c : ℝ) :
    euclideanNorm (Pi.single j c : Vec d) = |c| := by
  have h : euclideanSq (Pi.single j c : Vec d) = c ^ 2 := by
    simp [euclideanSq, dot, Pi.single_apply, sq]
  rw [euclideanNorm, h, Real.sqrt_sq_eq_abs]

theorem tsupport_cutoffHeatVecTest_sub_subset (t : ℝ) (x y : Vec d) (j k : Fin d) :
    tsupport ((cutoffHeatVecTest t y j - cutoffHeatVecTest t x j) k : Vec d → ℝ) ⊆
      {z | euclideanNorm z ≤ 2} := by
  refine closure_minimal (fun z hz => ?_)
    (isClosed_le continuous_euclideanNorm_on_vec continuous_const)
  by_contra h
  apply hz
  have h0 : euclideanCutoff 1 z = 0 :=
    euclideanCutoff_eq_zero one_pos (by
      have h' : 2 < euclideanNorm z := lt_of_not_ge h
      linarith)
  by_cases hk : k = j
  · subst hk
    simp [cutoffHeatVecTest, cutoffHeatTest_apply, h0]
  · simp [cutoffHeatVecTest, hk]

/-! ## The printed `L¹` increment `‖χ [Φ(t, · − y) − Φ(t, · − x)]‖₁ ≤ C t^{−1/2} |x − y|` -/

theorem multiIndexList_single (k : Fin d) :
    multiIndexList (Pi.single k (1 : Fin 2) : Fin d → Fin 2) = [k] := by
  have hlen : (multiIndexList (Pi.single k (1 : Fin 2) : Fin d → Fin 2)).length = 1 := by
    rw [length_multiIndexList]
    simp [Pi.single_apply, apply_ite]
  have hmem : ∀ j ∈ multiIndexList (Pi.single k (1 : Fin 2) : Fin d → Fin 2), j = k := by
    intro j hj
    simp only [multiIndexList, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_replicate] at hj
    obtain ⟨a, ha, rfl⟩ := hj
    by_contra h
    apply ha
    simp [h]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hlen
  rw [ha] at hmem ⊢
  rw [hmem a (by simp)]

/-- `‖∂ₖ Φ(t, ·)‖_{L¹} = C t^{−1/2}` and `∂ₖ Φ(t, ·)` is integrable. -/
theorem exists_integral_abs_coordinateDerivative_euclideanHeatKernel :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ k : Fin d,
      Integrable (coordinateDerivative k (euclideanHeatKernel (d := d) t)) ∧
      ∫ z, |coordinateDerivative k (euclideanHeatKernel (d := d) t) z| ≤
        C * t ^ (-(1 : ℝ) / 2) := by
  have e : ∀ (t : ℝ) (k : Fin d), coordinateDerivative k (euclideanHeatKernel (d := d) t) =
      multiIndexDerivative (Pi.single k (1 : Fin 2) : Fin d → Fin 2)
        (euclideanHeatKernel (d := d) t) := fun t k => by
    change _ = (multiIndexList (Pi.single k (1 : Fin 2) : Fin d → Fin 2)).foldr
      coordinateDerivative _
    rw [multiIndexList_single]
    rfl
  set c : Fin d → ℝ := fun k =>
    ∏ i, heatDerivConst ((Pi.single k (1 : Fin 2) : Fin d → Fin 2) i).val
  have hc0 : ∀ k, 0 ≤ c k := fun k => Finset.prod_nonneg fun i _ => heatDerivConst_nonneg _
  refine ⟨∑ k, c k, Finset.sum_nonneg fun k _ => hc0 k, fun t ht k => ⟨?_, ?_⟩⟩
  · rw [e]
    exact integrable_multiIndexDerivative_euclideanHeatKernel ht _
  · rw [e, integral_abs_multiIndexDerivative_euclideanHeatKernel_eq ht]
    have hs : (∑ i, ((Pi.single k (1 : Fin 2) : Fin d → Fin 2) i).val : ℕ) = 1 := by
      simp [Pi.single_apply, apply_ite]
    rw [hs, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := c) (fun k _ => hc0 k)
      (Finset.mem_univ k)) (Real.rpow_nonneg ht.le _)

/-- **The `L¹` increment of the translated heat kernel**:
`∫ |Φ(t, z − y) − Φ(t, z − x)| dz ≤ d C t^{−1/2} ‖x − y‖`, by the fundamental theorem of calculus
on the segment and Tonelli. -/
theorem exists_integral_abs_euclideanHeatKernel_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
      ∫ z, |euclideanHeatKernel t (z - y) - euclideanHeatKernel t (z - x)| ≤
        C * (t ^ (-(1 : ℝ) / 2) * ‖x - y‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_abs_coordinateDerivative_euclideanHeatKernel (d := d)
  refine ⟨d * C, by positivity, fun t ht x y => ?_⟩
  set Φ : Vec d → ℝ := euclideanHeatKernel (d := d) t
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := contDiff_euclideanHeatKernel_top t
  set v : Vec d := x - y
  set D : Vec d → ℝ := fun w => ∑ k, |coordinateDerivative k Φ w|
  have hDc : Continuous D := continuous_finsetSum _ fun k _ => (by
    simpa using (foldr_coordinateDerivative_contDiff hΦ [k]).continuous.abs)
  have hD0 : ∀ w, 0 ≤ D w := fun w => Finset.sum_nonneg fun k _ => abs_nonneg _
  have hDint : Integrable D := integrable_finsetSum _ fun k _ => (hC t ht k).1.abs
  have hDI : ∫ w, D w ≤ d * (C * t ^ (-(1 : ℝ) / 2)) := by
    rw [integral_finsetSum _ fun k _ => (hC t ht k).1.abs]
    calc ∑ k, ∫ w, |coordinateDerivative k Φ w| ≤ ∑ _k : Fin d, C * t ^ (-(1 : ℝ) / 2) :=
          Finset.sum_le_sum fun k _ => (hC t ht k).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the derivative along the segment `s ↦ z − x + s v`
  have hfd : ∀ w (u : Vec d), |fderiv ℝ Φ w u| ≤ D w * ‖u‖ := fun w u => by
    have hu : u = ∑ k, u k • unitVector (d := d) k := by
      funext i
      simp [Finset.sum_apply, unitVector, Pi.single_apply]
    rw [hu, map_sum]
    simp only [map_smul, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul, mul_comm]
    have : |u k| ≤ ‖∑ k, u k • unitVector (d := d) k‖ := by
      rw [← hu]; exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm u k)
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have hpt : ∀ z, |Φ (z - y) - Φ (z - x)| ≤ ∫ s in (0 : ℝ)..1, D (z - x + s • v) * ‖v‖ := by
    intro z
    have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Φ (z - x + s • v))
        (fderiv ℝ Φ (z - x + s • v) v) s := fun s => by
      have h1 : HasDerivAt (fun s : ℝ => z - x + s • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add (z - x)
      exact ((hΦ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s h1
    have hcont : Continuous fun s : ℝ => fderiv ℝ Φ (z - x + s • v) v :=
      ((hΦ.continuous_fderiv (by simp)).comp (continuous_const.add
        (continuous_id.smul continuous_const))).clm_apply continuous_const
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable 0 1)
    have e1 : z - x + (1 : ℝ) • v = z - y := by simp [v]
    have e0 : z - x + (0 : ℝ) • v = z - x := by simp
    simp only [e1, e0] at hFTC
    rw [← hFTC]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one (hcont.abs.intervalIntegrable 0 1)
      ((hDc.comp (continuous_const.add (continuous_id.smul continuous_const))).mul
        continuous_const |>.intervalIntegrable 0 1) fun s _ => hfd _ _
  -- Tonelli
  have hmeas : Measurable fun p : Vec d × ℝ => ENNReal.ofReal (D (p.1 - x + p.2 • v) * ‖v‖) :=
    ENNReal.measurable_ofReal.comp ((hDc.comp ((continuous_fst.sub continuous_const).add
      (continuous_snd.smul continuous_const))).mul continuous_const).measurable
  have hlin : ∀ z, ENNReal.ofReal (∫ s in (0 : ℝ)..1, D (z - x + s • v) * ‖v‖) =
      ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (D (z - x + s • v) * ‖v‖) := fun z => by
    rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal]
    · exact (((hDc.comp (continuous_const.add (continuous_id.smul continuous_const))).mul
        continuous_const).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · exact Eventually.of_forall fun s => mul_nonneg (hD0 _) (norm_nonneg _)
  have hshift : ∀ s : ℝ, ∫⁻ z, ENNReal.ofReal (D (z - x + s • v) * ‖v‖) =
      ENNReal.ofReal ((∫ w, D w) * ‖v‖) := fun s => by
    have : (fun z => ENNReal.ofReal (D (z - x + s • v) * ‖v‖)) =
        fun z => (fun w => ENNReal.ofReal (D w * ‖v‖)) (z + (s • v - x)) := by
      funext z; congr 2; abel_nf
    rw [this, lintegral_add_right_eq_self (fun w => ENNReal.ofReal (D w * ‖v‖)),
      ← ofReal_integral_eq_lintegral_ofReal (hDint.mul_const _)
        (Eventually.of_forall fun w => mul_nonneg (hD0 _) (norm_nonneg _)), integral_mul_const]
  have hfint : Integrable fun z => |Φ (z - y) - Φ (z - x)| :=
    (((integrable_euclideanHeatKernel ht).comp_sub_right y).sub
      ((integrable_euclideanHeatKernel ht).comp_sub_right x)).abs
  have hle : ENNReal.ofReal (∫ z, |Φ (z - y) - Φ (z - x)|) ≤
      ENNReal.ofReal ((∫ w, D w) * ‖v‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfint (Eventually.of_forall fun z => abs_nonneg _)]
    calc ∫⁻ z, ENNReal.ofReal |Φ (z - y) - Φ (z - x)|
        ≤ ∫⁻ z, ∫⁻ s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (D (z - x + s • v) * ‖v‖) :=
          lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (hpt z)).trans_eq (hlin z)
      _ = ∫⁻ s in Set.Ioc (0 : ℝ) 1, ∫⁻ z, ENNReal.ofReal (D (z - x + s • v) * ‖v‖) :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ = ∫⁻ _s in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal ((∫ w, D w) * ‖v‖) := by
          simp_rw [hshift]
      _ = ENNReal.ofReal ((∫ w, D w) * ‖v‖) := by
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  have h := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (integral_nonneg hD0) (norm_nonneg _))).1 hle
  calc ∫ z, |Φ (z - y) - Φ (z - x)| ≤ (∫ w, D w) * ‖v‖ := h
    _ ≤ d * (C * t ^ (-(1 : ℝ) / 2)) * ‖v‖ := mul_le_mul_of_nonneg_right hDI (norm_nonneg _)
    _ = _ := by ring

/-- **The `L¹` increment of the test** (AKM 13462-13470, the second inequality):
`‖χ [Φ(t, · − y) − Φ(t, · − x)] e_j‖_{L¹} ≤ C t^{−1/2} |x − y|`. -/
theorem exists_integral_euclideanNorm_cutoffHeatVecTest_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ (x y : Vec d) (j : Fin d),
      ∫ z, euclideanNorm (fun k => (cutoffHeatVecTest t y j - cutoffHeatVecTest t x j) k z) ≤
        C * (t ^ (-(1 : ℝ) / 2) * ‖x - y‖) := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_abs_euclideanHeatKernel_sub_le (d := d)
  refine ⟨C, hC0, fun t ht x y j => ?_⟩
  set g : NoiseTest d := cutoffHeatTest t y - cutoffHeatTest t x
  have hpt : ∀ z, euclideanNorm (fun k => (cutoffHeatVecTest t y j - cutoffHeatVecTest t x j) k z)
      = |g z| := fun z => by
    have e : (fun k => (cutoffHeatVecTest t y j - cutoffHeatVecTest t x j) k z) =
        (Pi.single j (g z) : Vec d) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [cutoffHeatVecTest, g]
      · simp [cutoffHeatVecTest, g, hk]
    rw [e, euclideanNorm_pi_single]
  have hg : ∀ z, |g z| ≤ |euclideanHeatKernel t (z - y) - euclideanHeatKernel t (z - x)| :=
    fun z => by
      have e : g z = euclideanCutoff 1 z *
          (euclideanHeatKernel t (z - y) - euclideanHeatKernel t (z - x)) := by
        simp only [g, FunLike.coe_sub, Pi.sub_apply, cutoffHeatTest_apply]
        ring
      rw [e, abs_mul, abs_of_nonneg (euclideanCutoff_nonneg 1 z)]
      exact mul_le_of_le_one_left (abs_nonneg _) (euclideanCutoff_le_one 1 z)
  have hint : Integrable fun z => |g z| :=
    (g.continuous.abs).integrable_of_hasCompactSupport g.hasCompactSupport.abs
  have hfint : Integrable fun z =>
      |euclideanHeatKernel (d := d) t (z - y) - euclideanHeatKernel t (z - x)| :=
    (((integrable_euclideanHeatKernel ht).comp_sub_right y).sub
      ((integrable_euclideanHeatKernel ht).comp_sub_right x)).abs
  simp_rw [hpt]
  exact (integral_mono hint hfint hg).trans (hC t ht x y)

section Annulus

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

/-- **The derivatives of `(χ_{2r} − χ_r) ∂ᵢu` on the annulus** (AKM 13462-13470 with the
cutoff): for `F` supported in `B₂`, `u = u_F` and `r ≥ 4`, every coordinate derivative of order `m`
of `(χ_{2r} − χ_r) ∂ᵢu` is at most `C r^{−d−m} ‖F‖₁`, `C = C(m, d, ā)`. -/
theorem exists_abs_foldr_annulusGradient_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Vec d → Vec d, ContDiff ℝ (⊤ : ℕ∞) F → HasCompactSupport F →
      (∀ y, F y ≠ 0 → euclideanNorm y ≤ 2) → ∀ r : ℝ, 4 ≤ r → ∀ (i : Fin d) (l : List (Fin d)),
        l.length = m → ∀ z : Vec d,
          |l.foldr coordinateDerivative (fun z => (euclideanCutoff (2 * r) z -
            euclideanCutoff r z) * coordinateDerivative i (constantCoefficientPotential a F) z) z| ≤
            C * r ^ (-(d : ℝ) - m) * ∫ y, euclideanNorm (F y) := by
  choose Cχ hCχ0 hCχ using fun k : ℕ => exists_norm_iteratedFDeriv_euclideanCutoff_le (d := d) k
  choose CG hCG0 hCG using fun l' : List (Fin d) =>
    exists_abs_foldr_constantCoefficientPotential_le hd hsym ha l'
  set S : Finset (List (Fin d)) := (List.finite_length_le (Fin d) (m + 1)).toFinset
  set G : ℝ := ∑ l' ∈ S, CG l'
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun l' _ => hCG0 l'
  have hGle : ∀ l' : List (Fin d), l'.length ≤ m + 1 → CG l' ≤ G := fun l' hl' =>
    Finset.single_le_sum (f := CG) (fun l' _ => hCG0 l')
      ((List.finite_length_le (Fin d) (m + 1)).mem_toFinset.2 hl')
  refine ⟨∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (2 * Cχ k) * ((d : ℝ) ^ (m - k) * G),
    Finset.sum_nonneg fun k _ => by have := hCχ0 k; positivity,
    fun F hF hFc hF2 r hr i l hl z => ?_⟩
  have hr0 : 0 < r := by linarith
  set u := constantCoefficientPotential a F
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_constantCoefficientPotential hd hsym ha hF hFc
  have hdu : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i u) := by
    simpa using foldr_coordinateDerivative_contDiff hu [i]
  have hχ : ∀ ρ : ℝ, ContDiff ℝ (⊤ : ℕ∞) (euclideanCutoff (d := d) ρ) := contDiff_euclideanCutoff
  set g : Vec d → ℝ := fun z => (euclideanCutoff (2 * r) z - euclideanCutoff r z) *
    coordinateDerivative i u z
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := ((hχ _).sub (hχ _)).mul hdu
  set N : ℝ := ∫ y, euclideanNorm (F y)
  have hN : 0 ≤ N := integral_nonneg fun _ => PDE.vecEuclideanNorm_nonneg _
  refine (abs_foldr_le_norm_iteratedFDeriv l hg z).trans ?_
  rw [hl]
  by_cases hz : euclideanNorm z < r
  · -- inside `B_r` both cutoffs are `1`: `g` vanishes near `z`
    have hev : g =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_euclideanNorm_on_vec continuous_const).mem_nhds hz]
        with z' hz'
      simp only [g, euclideanCutoff_eq_one hr0 (le_of_lt hz'),
        euclideanCutoff_eq_one (by linarith : (0 : ℝ) < 2 * r)
          (by linarith : euclideanNorm z' ≤ 2 * r), sub_self, zero_mul]
    rw [(hev.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply,
      norm_zero]
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range (m + 1)) =>
      (by have := hCχ0 k; positivity :
        (0 : ℝ) ≤ (m.choose k : ℝ) * (2 * Cχ k) * ((d : ℝ) ^ (m - k) * G))
    positivity
  rw [not_lt] at hz
  have hzpos : 0 < euclideanNorm z := lt_of_lt_of_le hr0 hz
  -- the Green factor
  have hgreen : ∀ n ≤ m, ‖iteratedFDeriv ℝ n (coordinateDerivative i u) z‖ ≤
      (d : ℝ) ^ n * (G * r ^ (-(d : ℝ) - n) * N) := fun n hn => by
    refine norm_iteratedFDeriv_le_of_foldr_le n hdu z fun l' hl' => ?_
    have e : l'.foldr coordinateDerivative (coordinateDerivative i u) =
        (l' ++ [i]).foldr coordinateDerivative u := by
      rw [List.foldr_append]
      rfl
    rw [e]
    have hlen : (l' ++ [i]).length = n + 1 := by simp [hl']
    refine (hCG (l' ++ [i]) F hF.continuous hFc 2 two_pos hF2 z (by linarith)).trans ?_
    rw [hlen]
    have hexp : (1 : ℝ) - d - ((n + 1 : ℕ) : ℝ) = -(d : ℝ) - n := by push_cast; ring
    rw [hexp]
    have h1 : euclideanNorm z ^ (-(d : ℝ) - n) ≤ r ^ (-(d : ℝ) - n) :=
      Real.rpow_le_rpow_of_nonpos hr0 hz (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith)
    have h2 := hGle (l' ++ [i]) (by rw [hlen]; omega)
    have h3 : 0 ≤ euclideanNorm z ^ (-(d : ℝ) - n) := Real.rpow_nonneg hzpos.le _
    exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 h3 hG0) hN
  -- the cutoff factor
  have hcut : ∀ k, ‖iteratedFDeriv ℝ k (fun z => euclideanCutoff (d := d) (2 * r) z -
      euclideanCutoff r z) z‖ ≤ 2 * Cχ k * r⁻¹ ^ k := fun k => by
    change ‖iteratedFDeriv ℝ k (euclideanCutoff (d := d) (2 * r) - euclideanCutoff r) z‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((hχ _).contDiffAt.of_le (by simp))
      ((hχ _).contDiffAt.of_le (by simp))]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hCχ k (2 * r) (by linarith) z
    have h2 := hCχ k r hr0 z
    have h3 : (2 * r)⁻¹ ^ k ≤ r⁻¹ ^ k := pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hr0 (by linarith)) k
    have h4 := mul_le_mul_of_nonneg_left h3 (hCχ0 k)
    linarith
  refine (norm_iteratedFDeriv_mul_le ((hχ _).sub (hχ _)) hdu z (by simp)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hpow : r⁻¹ ^ k * r ^ (-(d : ℝ) - ((m - k : ℕ) : ℝ)) = r ^ (-(d : ℝ) - m) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hr0.le, ← Real.rpow_add hr0,
      Nat.cast_sub hkm]
    ring_nf
  have hc0 := hCχ0 k
  calc (m.choose k : ℝ) * ‖iteratedFDeriv ℝ k (fun z => euclideanCutoff (d := d) (2 * r) z -
        euclideanCutoff r z) z‖ * ‖iteratedFDeriv ℝ (m - k) (coordinateDerivative i u) z‖
      ≤ (m.choose k : ℝ) * (2 * Cχ k * r⁻¹ ^ k) *
          ((d : ℝ) ^ (m - k) * (G * r ^ (-(d : ℝ) - ((m - k : ℕ) : ℝ)) * N)) := by
        gcongr
        · exact hcut k
        · exact hgreen (m - k) (Nat.sub_le m k)
    _ = (m.choose k : ℝ) * (2 * Cχ k) * ((d : ℝ) ^ (m - k) * G) *
          (r⁻¹ ^ k * r ^ (-(d : ℝ) - ((m - k : ℕ) : ℝ))) * N := by ring
    _ = (m.choose k : ℝ) * (2 * Cχ k) * ((d : ℝ) ^ (m - k) * G) * r ^ (-(d : ℝ) - m) * N := by
        rw [hpow]

/-- **The `W^{d,1}` norm of the annulus increment** (AKM 13471-13476, "Combining this with
(5.55)"): for a vector test `F` supported in the Euclidean ball `B̄₂` and `r ≥ 4`,
`‖(χ_{2r} − χ_r) P_ā F‖_{W^{d,1}} ≤ C ‖F‖₁` with `C = C(d, ā)` independent of `r`; the test is
supported in `{‖z‖ ≤ 4r}`. -/
theorem exists_vecSmoothSobolevOneNorm_annulus_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : Fin d → NoiseTest d,
      (∀ k, tsupport (F k : Vec d → ℝ) ⊆ {y | euclideanNorm y ≤ 2}) → ∀ r : ℝ, ∀ hr : 4 ≤ r,
        (∀ i, tsupport ((cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < 2 * r) F -
          cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < r) F) i : Vec d → ℝ) ⊆
            Metric.closedBall 0 (4 * r)) ∧
        vecSmoothSobolevOneNorm (d : ℝ≥0) (cutoffProjection hd hsym ha
          (by linarith : (0 : ℝ) < 2 * r) F - cutoffProjection hd hsym ha
            (by linarith : (0 : ℝ) < r) F) ≤
          ENNReal.ofReal (C * ∫ y, euclideanNorm (fun k => F k y)) := by
  choose Cm hCm0 hCm using fun m : ℕ => exists_abs_foldr_annulusGradient_le hd hsym ha (d := d) m
  set C' : ℝ := ∑ m ∈ Finset.range (d + 1), Cm m
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun m _ => hCm0 m
  refine ⟨d * (((d : ℝ) + 1) ^ d * ((8 : ℝ) ^ d * C')), by positivity, fun F hF r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := by linarith
  have hr1 : (1 : ℝ) ≤ r := by linarith
  set Fv : Vec d → Vec d := fun y k => F k y
  have hFv : ContDiff ℝ (⊤ : ℕ∞) Fv := contDiff_pi.2 fun k => (F k).contDiff
  have hFvc : HasCompactSupport Fv :=
    HasCompactSupport.intro (Finset.univ.isCompact_biUnion fun k _ =>
      (F k).hasCompactSupport.isCompact) fun y hy => funext fun k =>
        image_eq_zero_of_notMem_tsupport (f := (F k : Vec d → ℝ)) fun h =>
          hy (Set.mem_iUnion₂.2 ⟨k, Finset.mem_univ k, h⟩)
  have hF2 : ∀ y, Fv y ≠ 0 → euclideanNorm y ≤ 2 := fun y hy => by
    by_contra h
    apply hy
    funext k
    exact image_eq_zero_of_notMem_tsupport (f := (F k : Vec d → ℝ)) fun hk => h (hF k hk)
  set N : ℝ := ∫ y, euclideanNorm (Fv y)
  have hN : 0 ≤ N := integral_nonneg fun _ => PDE.vecEuclideanNorm_nonneg _
  set u := constantCoefficientPotential a Fv
  set T := cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < 2 * r) F -
    cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < r) F
  have hT : ∀ i, (T i : Vec d → ℝ) = fun z => (euclideanCutoff (2 * r) z - euclideanCutoff r z) *
      coordinateDerivative i u z := fun i => by
    funext z
    simp only [T, Pi.sub_apply, FunLike.coe_sub, cutoffProjection_apply]
    ring
  have hsupp : ∀ i, tsupport (T i : Vec d → ℝ) ⊆ Metric.closedBall 0 (4 * r) := fun i => by
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (norm_le_euclideanNorm z).trans ?_
    by_contra h
    push Not at h
    apply hz
    rw [hT i]
    simp only [euclideanCutoff_eq_zero (by linarith : (0 : ℝ) < 2 * r)
        (by linarith : 2 * (2 * r) ≤ euclideanNorm z),
      euclideanCutoff_eq_zero hr0 (by linarith : 2 * r ≤ euclideanNorm z), sub_self, zero_mul]
  refine ⟨hsupp, ?_⟩
  -- the derivative bound `B = C' r^{-d} ‖F‖₁` of every order `≤ d`
  set B : ℝ := C' * r ^ (-(d : ℝ)) * N
  have hB : 0 ≤ B := by positivity
  have hder : ∀ i (l : List (Fin d)), l.length ≤ d → ∀ z,
      |l.foldr coordinateDerivative (T i : Vec d → ℝ) z| ≤ B := fun i l hl z => by
    rw [hT i]
    refine (hCm l.length Fv hFv hFvc hF2 r hr i l rfl z).trans ?_
    have h1 : r ^ (-(d : ℝ) - l.length) ≤ r ^ (-(d : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by
        have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
        linarith)
    have h2 : Cm l.length ≤ C' := Finset.single_le_sum (f := Cm) (fun m _ => hCm0 m)
      (Finset.mem_range.2 (by omega))
    have h3 : 0 ≤ r ^ (-(d : ℝ) - l.length) := Real.rpow_nonneg hr0.le _
    exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 h3 hC'0) hN
  have hcomp : ∀ i, smoothSobolevOneNorm (d : ℝ≥0) (T i) ≤
      ENNReal.ofReal (((d : ℝ) + 1) ^ d * ((8 : ℝ) ^ d * C') * N) := fun i => by
    refine (smoothSobolevOneNorm_natCast_le_of_foldr_le d (by linarith) (T i) (hsupp i) hB
      (hder i)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hrr : r ^ d * r ^ (-(d : ℝ)) = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
    calc ((d : ℝ) + 1) ^ d * ((2 * (4 * r)) ^ d * B)
        = ((d : ℝ) + 1) ^ d * ((8 : ℝ) ^ d * C') * N * (r ^ d * r ^ (-(d : ℝ))) := by
          have h8 : (2 : ℝ) ^ d * 4 ^ d = 8 ^ d := by rw [← mul_pow]; norm_num
          simp only [B, mul_pow]
          rw [← h8]
          ring
      _ = _ := by rw [hrr, mul_one]
  calc vecSmoothSobolevOneNorm (d : ℝ≥0) T
      = ∑ i, smoothSobolevOneNorm (d : ℝ≥0) (T i) := rfl
    _ ≤ ∑ _i : Fin d, ENNReal.ofReal (((d : ℝ) + 1) ^ d * ((8 : ℝ) ^ d * C') * N) :=
        Finset.sum_le_sum fun i _ => hcomp i
    _ = ENNReal.ofReal (d * (((d : ℝ) + 1) ^ d * ((8 : ℝ) ^ d * C')) * N) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        ring_nf

/-- **The annulus field** `W((χ_{2r} − χ_r) P_ā f) = ∇_{2r}(f) − ∇_r(f)` (AKM 13471-13476). -/
def annulusGradientField {r : ℝ} (hr : 0 < r) (w : VecNoiseSample d) (f : Fin d → NoiseTest d) :
    ℝ :=
  cutoffGradientField hd hsym ha (mul_pos two_pos hr) w f - cutoffGradientField hd hsym ha hr w f

/-- **(5.55) applied to the annulus increment**: for `W` and `Y` as in (5.55) on `B_{4r}`
(`annulus_majorant`) and every vector test `G` supported in `B̄₂`,
`|W((χ_{2r} − χ_r) P_ā G)| ≤ C Y ‖G‖₁`, `C = C(d, ā)`. -/
theorem exists_abs_annulusGradientField_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : VecNoiseSample d) (Y r : ℝ) (hr : 4 ≤ r),
      (∀ f : Fin d → NoiseTest d, (∀ i, tsupport (f i : Vec d → ℝ) ⊆ Metric.closedBall 0 (4 * r)) →
        |vecPairing w f| ≤ Y * (vecSmoothSobolevOneNorm (d : ℝ≥0) f).toReal) →
      ∀ G : Fin d → NoiseTest d, (∀ k, tsupport (G k : Vec d → ℝ) ⊆ {y | euclideanNorm y ≤ 2}) →
        |annulusGradientField hd hsym ha (by linarith : (0 : ℝ) < r) w G| ≤
          C * max Y 0 * ∫ y, euclideanNorm (fun k => G k y) := by
  obtain ⟨C, hC0, hC⟩ := exists_vecSmoothSobolevOneNorm_annulus_le hd hsym ha (d := d)
  refine ⟨C, hC0, fun w Y r hr hY G hG => ?_⟩
  obtain ⟨hsupp, hnorm⟩ := hC G hG r hr
  have hN : 0 ≤ ∫ y, euclideanNorm (fun k => G k y) :=
    integral_nonneg fun _ => PDE.vecEuclideanNorm_nonneg _
  have e : annulusGradientField hd hsym ha (by linarith : (0 : ℝ) < r) w G =
      vecPairing w (cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < 2 * r) G -
        cutoffProjection hd hsym ha (by linarith : (0 : ℝ) < r) G) := by
    rw [vecPairing_sub]
    rfl
  rw [e]
  refine (hY _ hsupp).trans ?_
  have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hnorm
  calc Y * (vecSmoothSobolevOneNorm (d : ℝ≥0) _).toReal
      ≤ max Y 0 * (vecSmoothSobolevOneNorm (d : ℝ≥0) _).toReal :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) ENNReal.toReal_nonneg
    _ ≤ max Y 0 * (C * ∫ y, euclideanNorm (fun k => G k y)) :=
        mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = _ := by ring

/-- **The first display of AKM 13476-13480 ((5.57) with the mesh)**: with the mesh `δ ℤ^d`,
`δ = t r^{−d/2}` (ruling R3 item 4), for `W`, `Y` as in (5.55), every
`t ∈ (0, 1]` and direction `j`, if the values on the mesh are bounded, then
`|W((χ_{2r} − χ_r) P_ā(χ Φ(t, · − x) e_j))| ≤ sup_{mesh} |…| + C Y r^{−d/2}` for every `x`.

Filled gap (ruling R3 item 4): the print replaces `sup_x` by the supremum over the mesh `tℤ^d`;
the mesh `t r^{−d/2} ℤ^d` makes the error `O₂(C r^{−d/2} log^{1/2} r)` of (5.57). -/
theorem exists_abs_annulusGradientField_cutoffHeat_le_mesh :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : VecNoiseSample d) (Y r : ℝ) (hr : 4 ≤ r),
      (∀ f : Fin d → NoiseTest d, (∀ i, tsupport (f i : Vec d → ℝ) ⊆ Metric.closedBall 0 (4 * r)) →
        |vecPairing w f| ≤ Y * (vecSmoothSobolevOneNorm (d : ℝ≥0) f).toReal) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ j : Fin d,
        BddAbove (range fun k : LatticeIndex d =>
          |annulusGradientField hd hsym ha (by linarith : (0 : ℝ) < r) w (cutoffHeatVecTest t
            ((t * r ^ (-(d : ℝ) / 2)) • latticeShift k) j)|) →
        ∀ x : Vec d,
          |annulusGradientField hd hsym ha (by linarith : (0 : ℝ) < r) w
            (cutoffHeatVecTest t x j)| ≤
            (⨆ k : LatticeIndex d,
              |annulusGradientField hd hsym ha (by linarith : (0 : ℝ) < r) w (cutoffHeatVecTest t
                ((t * r ^ (-(d : ℝ) / 2)) • latticeShift k) j)|) +
              C * max Y 0 * r ^ (-(d : ℝ) / 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_annulusGradientField_le hd hsym ha (d := d)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_integral_euclideanNorm_cutoffHeatVecTest_sub_le (d := d)
  refine ⟨C₁ * C₂, by positivity, fun w Y r hr hY t ht ht1 j hbdd x => ?_⟩
  have hr0 : (0 : ℝ) < r := by linarith
  set δ : ℝ := t * r ^ (-(d : ℝ) / 2)
  have hδ : 0 < δ := mul_pos ht (Real.rpow_pos_of_pos hr0 _)
  obtain ⟨k, hk⟩ := exists_norm_sub_smul_latticeShift_le hδ x
  set A : Vec d → ℝ := fun z =>
    annulusGradientField hd hsym ha (by linarith : (0 : ℝ) < r) w (cutoffHeatVecTest t z j)
  -- the increment between `x` and the mesh point
  have hinc : |A x - A (δ • latticeShift k)| ≤ C₁ * C₂ * max Y 0 * r ^ (-(d : ℝ) / 2) := by
    have hlin : A x - A (δ • latticeShift k) = annulusGradientField hd hsym ha
        (by linarith : (0 : ℝ) < r) w
        (cutoffHeatVecTest t x j - cutoffHeatVecTest t (δ • latticeShift k) j) := by
      simp only [A, annulusGradientField, cutoffGradientField, map_sub, vecPairing_sub]
      ring
    rw [hlin]
    refine (hC₁ w Y r hr hY _ fun k' =>
      tsupport_cutoffHeatVecTest_sub_subset t _ x j k').trans ?_
    have hI := hC₂ t ht (δ • latticeShift k) x j
    have hmesh : t ^ (-(1 : ℝ) / 2) * ‖δ • latticeShift k - x‖ ≤ r ^ (-(d : ℝ) / 2) := by
      rw [norm_sub_rev]
      have htM : t ^ (-(1 : ℝ) / 2) * t ≤ 1 := by
        rw [show t ^ (-(1 : ℝ) / 2) * t = t ^ (-(1 : ℝ) / 2 + 1) by
          rw [Real.rpow_add ht, Real.rpow_one]]
        exact Real.rpow_le_one ht.le ht1 (by norm_num)
      calc t ^ (-(1 : ℝ) / 2) * ‖x - δ • latticeShift k‖
          ≤ t ^ (-(1 : ℝ) / 2) * δ :=
            mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg ht.le _)
        _ = (t ^ (-(1 : ℝ) / 2) * t) * r ^ (-(d : ℝ) / 2) := by simp only [δ]; ring
        _ ≤ 1 * r ^ (-(d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right htM (Real.rpow_nonneg hr0.le _)
        _ = _ := one_mul _
    have hY0 : 0 ≤ C₁ * max Y 0 := mul_nonneg hC₁0 (le_max_right _ _)
    calc C₁ * max Y 0 * ∫ y, euclideanNorm (fun k' =>
          (cutoffHeatVecTest t x j - cutoffHeatVecTest t (δ • latticeShift k) j) k' y)
        ≤ C₁ * max Y 0 * (C₂ * (t ^ (-(1 : ℝ) / 2) * ‖δ • latticeShift k - x‖)) :=
          mul_le_mul_of_nonneg_left hI hY0
      _ ≤ C₁ * max Y 0 * (C₂ * r ^ (-(d : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmesh hC₂0) hY0
      _ = _ := by ring
  have hle : |A (δ • latticeShift k)| ≤ ⨆ k : LatticeIndex d, |A (δ • latticeShift k)| :=
    le_ciSup hbdd k
  have := abs_sub_abs_le_abs_sub (A x) (A (δ • latticeShift k))
  change |A x| ≤ (⨆ k : LatticeIndex d, |A (δ • latticeShift k)|) +
    C₁ * C₂ * max Y 0 * r ^ (-(d : ℝ) / 2)
  linarith

end Annulus

end QSH.WhiteNoise
