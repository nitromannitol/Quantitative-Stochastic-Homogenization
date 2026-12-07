import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseGlobalField

/-!
# The Haar white noise as a random distribution

Proposition 5.14 asserts that the limit `W` of Steps 1–2 is a random element of the space of
distributions. On the event of `globalWhiteNoise_ae` at the integer order `d`, the linear map
`f ↦ W(f)` obeys, for tests supported in a compact `K ⊆ {‖x‖ ≤ R}`,
`|W(f)| ≤ C (∑_{z} M(ξ ∘ σ_z)) ‖f‖_{W^{d,1}} ≤ C' ∑_{|w| ≤ d} sup |∂^w f|`, so it is continuous on
each `𝓓_K` and `TestFunction.mkCLM` gives a distribution. Off a measurable null set the sample is
`0`. Every evaluation `ξ ↦ W(ξ)(f)` is measurable, so `ξ ↦ W(ξ)` is measurable for the
evaluation σ-algebra `noiseSigma`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## The test norm of integer order and the sup norms of derivatives -/

/-- The list of coordinates of a multi-index, each repeated with its multiplicity. -/
def multiIndexList {m : ℕ} (w : Fin d → Fin (m + 1)) : List (Fin d) :=
  (List.finRange d).flatMap fun j => List.replicate (w j).val j

theorem multiIndexDerivative_eq_foldrLineDeriv {m : ℕ} (w : Fin d → Fin (m + 1))
    (f : NoiseTest d) :
    multiIndexDerivative w (f : Vec d → ℝ) = ⇑(foldrLineDeriv (multiIndexList w) f) := by
  rw [coe_foldrLineDeriv]
  rfl

/-- Derivatives of a test do not enlarge its support. -/
theorem tsupport_foldrLineDeriv_subset (l : List (Fin d)) (f : NoiseTest d) :
    tsupport (foldrLineDeriv l f : Vec d → ℝ) ⊆ tsupport (f : Vec d → ℝ) := by
  rw [coe_foldrLineDeriv]
  induction l with
  | nil => exact subset_rfl
  | cons i l ih =>
    refine (closure_mono ?_).trans (isClosed_tsupport _).closure_subset
    intro x hx
    rw [List.foldr_cons, Function.mem_support] at hx
    by_contra hxs
    apply hx
    have h0 : fderiv ℝ (l.foldr pderiv ⇑f) x = 0 :=
      fderiv_of_notMem_tsupport ℝ fun h => hxs (ih h)
    simp [pderiv, h0]

/-- The sum over multi-indices `w` with entries `≤ m` of `sup |∂^w f|`, a continuous function on
the test functions. -/
def testSupSum (m : ℕ) (f : NoiseTest d) : ℝ :=
  ∑ w : Fin d → Fin (m + 1),
    ‖TestFunction.toBoundedContinuousFunctionCLM ℝ (foldrLineDeriv (multiIndexList w) f)‖

theorem continuous_testSupSum (m : ℕ) : Continuous (testSupSum (d := d) m) :=
  continuous_finsetSum _ fun w _ => continuous_norm.comp
    ((TestFunction.toBoundedContinuousFunctionCLM ℝ).continuous.comp
      (foldrLineDeriv (multiIndexList w)).continuous)

theorem testSupSum_nonneg (m : ℕ) (f : NoiseTest d) : 0 ≤ testSupSum m f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem testSupSum_zero (m : ℕ) : testSupSum (d := d) m 0 = 0 := by
  rw [testSupSum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [map_zero, map_zero, norm_zero]

/-- `‖h‖_{L¹} ≤ |B_R| sup |h|` for `h` supported in `B_R`. -/
theorem eLpNorm_one_le_of_support_subset {h : Vec d → ℝ} (hm : AEStronglyMeasurable h volume)
    {R B : ℝ} (hh : Function.support h ⊆ Metric.closedBall 0 R) (hB : ∀ x, ‖h x‖ ≤ B) :
    eLpNorm h 1 volume ≤ volume (Metric.closedBall (0 : Vec d) R) * ENNReal.ofReal B := by
  rw [← eLpNorm_restrict_eq_of_support_subset hm hh]
  refine (eLpNorm_le_of_ae_bound hm.restrict (Eventually.of_forall hB)).trans_eq ?_
  rw [Measure.restrict_apply_univ]
  simp

/-- **The test norm of integer order `d` by sup norms of derivatives**: for tests supported in
`B_R`, `‖f‖_{W^{d,1}} ≤ |B_R| ∑_w sup |∂^w f|`. -/
theorem smoothSobolevOneNorm_natCast_le (f : NoiseTest d) {R : ℝ}
    (hf : ∀ y ∈ tsupport (f : Vec d → ℝ), ‖y‖ ≤ R) :
    smoothSobolevOneNorm (d : ℝ≥0) f ≤ volume (Metric.closedBall (0 : Vec d) R) *
      ENNReal.ofReal (testSupSum (⌊((d : ℝ≥0) : ℝ)⌋₊) f) := by
  have hβ : ((d : ℝ≥0) : ℝ) - (⌊((d : ℝ≥0) : ℝ)⌋₊ : ℝ) = 0 := by simp
  simp only [smoothSobolevOneNorm, hβ, ite_true, add_zero]
  rw [testSupSum, ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs
  · rw [multiIndexDerivative_eq_foldrLineDeriv]
    refine eLpNorm_one_le_of_support_subset
      (foldrLineDeriv (multiIndexList w) f).continuous.aestronglyMeasurable ?_ fun x => ?_
    · intro x hx
      have h := hf x (tsupport_foldrLineDeriv_subset _ f (subset_tsupport _ hx))
      rwa [Metric.mem_closedBall, dist_zero_right]
    · exact BoundedContinuousFunction.norm_coe_le_norm
        (TestFunction.toBoundedContinuousFunctionCLM ℝ (foldrLineDeriv (multiIndexList w) f)) x
  · exact bot_le

/-! ## Measurability of the pairings -/

theorem measurable_cellHaarPairing (N : ℕ) (z : Fin d → ℤ) (f : NoiseTest d) :
    Measurable fun ξ => cellHaarPairing d N z ξ f := by
  simp only [cellHaarPairing, integral_cellHaarInitial_mul, Function.comp_apply]
  exact ((measurable_pi_apply _).mul_const _).add
    (Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun p _ =>
      Finset.measurable_sum _ fun m _ => (measurable_pi_apply _).mul_const _)

theorem measurable_cellWhiteNoise (z : Fin d → ℤ) (f : NoiseTest d) :
    Measurable fun ξ => cellWhiteNoise d z ξ f :=
  (StronglyMeasurable.limUnder fun N =>
    (measurable_cellHaarPairing N z f).stronglyMeasurable).measurable

theorem measurable_globalWhiteNoise (f : NoiseTest d) :
    Measurable fun ξ => globalWhiteNoise d ξ f := by
  obtain ⟨R, -, hR⟩ := exists_norm_le_of_mem_tsupport f
  have h : (fun ξ => globalWhiteNoise d ξ f) = fun ξ => ∑ z ∈ cellBox R, cellWhiteNoise d z ξ f :=
    funext fun ξ => globalWhiteNoise_eq_sum fun x hx => hR x (subset_tsupport _ hx)
  rw [h]
  exact Finset.measurable_sum _ fun z _ => measurable_cellWhiteNoise z f

/-! ## The distribution -/

/-- A compact set lies in a closed ball about the origin. -/
theorem exists_norm_le_of_compacts (K : TopologicalSpace.Compacts (Vec d)) :
    ∃ R : ℝ, ∀ y ∈ (K : Set (Vec d)), ‖y‖ ≤ R := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Vec d)).1 K.isCompact.isBounded
  exact ⟨R, fun y hy => by simpa using hR hy⟩

/-- **The Haar white noise is a random distribution** (Proposition 5.14). For `d ≥ 1` there is a
measurable map `ξ ↦ W(ξ)` into the distributions such that almost surely `W(ξ)(f) = W(f)`, the
limit of the Haar pairings, for every test `f`. -/
theorem exists_measurable_noiseSample (hd : 0 < d) :
    ∃ W : (DyadicHaarGlobalIndex d → ℝ) → NoiseSample d, Measurable W ∧
      ∀ᵐ ξ ∂gaussSeq (DyadicHaarGlobalIndex d), ∀ f : NoiseTest d,
        W ξ f = globalWhiteNoise d ξ f := by
  classical
  have hdd : (d : ℝ) / 2 < ((d : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_natCast]
    exact half_lt_self (Nat.cast_pos.mpr hd)
  have hd0 : 0 < ((d : ℝ≥0) : ℝ) := lt_of_le_of_lt (by positivity) hdd
  obtain ⟨C, hC, h⟩ := globalWhiteNoise_ae hd hdd
  obtain ⟨G, hGae, hGm, hgood⟩ := h.exists_measurable_mem
  -- the distribution on the good event
  have hcont : ∀ ξ ∈ G, ∀ (K : TopologicalSpace.Compacts (Vec d))
      (hK : (K : Set (Vec d)) ⊆ (⊤ : TopologicalSpace.Opens (Vec d))),
      Continuous (globalWhiteNoise d ξ ∘ TestFunction.ofSupportedIn (n := ⊤) hK) := by
    intro ξ hξ K hK
    obtain ⟨hlim, hlin, hbd⟩ := hgood ξ hξ
    obtain ⟨R, hR⟩ := exists_norm_le_of_compacts K
    set m := ⌊((d : ℝ≥0) : ℝ)⌋₊
    set ι := TestFunction.ofSupportedInCLM ℝ (n := ⊤) (F := ℝ) hK
    set S := ∑ z ∈ cellBox R,
      unitCubeWhiteNoiseMajorant d ((d : ℝ≥0) : ℝ) (ξ ∘ dyadicHaarShift d z)
    set V := (volume (Metric.closedBall (0 : Vec d) R)).toReal
    have hsupp : ∀ g, ∀ y ∈ tsupport (ι g : Vec d → ℝ), ‖y‖ ≤ R := fun g y hy =>
      hR y (g.tsupport_subset hy)
    have hS : 0 ≤ S := Finset.sum_nonneg fun z _ => add_nonneg (abs_nonneg _)
      (tsum_nonneg fun n => unitCubeHeatHaarTimeIntegralMajorant_nonneg d n hd0 _)
    have hCS : 0 ≤ C * S := mul_nonneg hC.le hS
    have hbound : ∀ g, ‖globalWhiteNoise d ξ (ι g)‖ ≤ C * S * V * testSupSum m (ι g) := by
      intro g
      have hfin := smoothSobolevOneNorm_natCast_ne_top d (ι g)
      have h1 := hbd (ι g) (hsupp g) hfin
      have h2 := smoothSobolevOneNorm_natCast_le (ι g) (hsupp g)
      have hV : volume (Metric.closedBall (0 : Vec d) R) ≠ ⊤ := measure_closedBall_lt_top.ne
      have h3 : (smoothSobolevOneNorm (d : ℝ≥0) (ι g)).toReal ≤ V * testSupSum m (ι g) := by
        refine ENNReal.toReal_le_of_le_ofReal
          (mul_nonneg ENNReal.toReal_nonneg (testSupSum_nonneg m (ι g))) ?_
        rwa [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hV]
      rw [Real.norm_eq_abs, mul_assoc (C * S)]
      exact h1.trans (mul_le_mul_of_nonneg_left h3 hCS)
    let F := AddMonoidHom.mk' (fun g => globalWhiteNoise d ξ (ι g)) fun g g' => by
      show globalWhiteNoise d ξ (ι (g + g')) = _
      rw [map_add]
      exact (hlin _ _ 1).1
    have hF : Continuous F := by
      refine continuous_of_tendsto_nhds_zero F ?_
      have ha : Tendsto (fun g => C * S * V * testSupSum m (ι g)) (𝓝 0) (𝓝 0) := by
        have := ((continuous_testSupSum m).comp ι.continuous).tendsto 0
        simpa [testSupSum_zero] using this.const_mul (C * S * V)
      exact squeeze_zero_norm hbound ha
    exact hF
  let W : (DyadicHaarGlobalIndex d → ℝ) → NoiseSample d := fun ξ =>
    if hξ : ξ ∈ G then
      TestFunction.mkCLM ℝ (globalWhiteNoise d ξ) (fun f g => ((hgood ξ hξ).2.1 f g 1).1)
        (fun a f => ((hgood ξ hξ).2.1 f f a).2) (hcont ξ hξ)
    else 0
  have hWf : ∀ f : NoiseTest d, ∀ ξ, W ξ f = if ξ ∈ G then globalWhiteNoise d ξ f else 0 := by
    intro f ξ
    by_cases hξ : ξ ∈ G
    · simp only [W, hξ, ↓reduceDIte, ↓reduceIte]
      rfl
    · simp [W, hξ]
  have hmeas : ∀ f : NoiseTest d, Measurable fun ξ => W ξ f := by
    intro f
    simp only [hWf f]
    exact Measurable.ite hGm (measurable_globalWhiteNoise f) measurable_const
  refine ⟨W, ?_, ?_⟩
  · rw [measurable_iff_comap_le]
    change MeasurableSpace.comap W (noiseSigma d) ≤ _
    rw [noiseSigma, MeasurableSpace.comap_iSup, iSup_le_iff]
    intro f
    rw [MeasurableSpace.comap_comp]
    exact (hmeas f).comap_le
  · filter_upwards [hGae] with ξ hξ f
    simp [hWf f, hξ]

end QSH.WhiteNoise
