import QuantitativeStochasticHomogenization.AppB.TraceLiftShift

/-!
# Boundedness of the local chart lift

The shear's first-order bound and the measure-preserving orthogonal
change of coordinates control the full Sobolev norm. Smooth multiplication
and the agreement of the chart and the domain on the cutoff's support
then give a bounded operator on the original domain. The same estimate
applies to differences of functions and gradients.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Matrix
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

/-- Pullback of a weak gradient by the chart flattening map. -/
def traceChartTransportGrad (Q : Mat (n+1)) (i : Fin (n+1))
    (γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ)
    (g : Vec (n+1) → Vec (n+1)) (x : Vec (n+1)) : Vec (n+1) :=
  Qᵀ *ᵥ ((shearMatrix i (fun y => -γ y) (Q *ᵥ x))ᵀ *ᵥ g (chartFlatten Q i γ x))

theorem traceChartTransportGrad_sub (Q : Mat (n+1)) (i : Fin (n+1))
    (γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ) (g h : Vec (n+1) → Vec (n+1)) :
    traceChartTransportGrad Q i γ (g-h) =
      traceChartTransportGrad Q i γ g - traceChartTransportGrad Q i γ h := by
  funext x
  simp [traceChartTransportGrad, Pi.sub_apply, Matrix.mulVec_sub]

/-- Norm bound for the chart pullback, in the full Sobolev pair norm. -/
theorem w1pPairNorm_comp_chartFlatten_le {Q : Mat (n+1)}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (p : ℝ)
    {f : Vec (n+1) → ℝ} {g : Vec (n+1) → Vec (n+1)}
    (hf : AEStronglyMeasurable f (volume.restrict (traceFlatHalf i)))
    (hg : AEStronglyMeasurable g (volume.restrict (traceFlatHalf i))) :
    PDE.w1pPairNorm (chartRegion Q i γ) p (f ∘ chartFlatten Q i γ)
      (traceChartTransportGrad Q i γ g) ≤
    ENNReal.ofReal (Real.sqrt (2*(1+(n+1 : ℕ)*(L : ℝ)^2))) *
      PDE.w1pPairNorm (traceFlatHalf i) p f g := by
  have hγneg : LipschitzWith L (fun y => -γ y) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa only [dist_neg_neg] using hγ.dist_le_mul x y
  let T := chartShear i (fun y => -γ y)
  let R := fun x : Vec (n+1) => Q *ᵥ x
  let V := T ⁻¹' traceFlatHalf i
  have hVm : MeasurableSet V :=
    (continuous_chartShear hγneg.continuous).measurable (isOpen_traceFlatHalf i).measurableSet
  have hrot : MeasurePreserving R (volume.restrict (chartRegion Q i γ)) (volume.restrict V) := by
    have h := (measurePreserving_mulVec_of_mem_orthogonalGroup hQ).restrict_preimage hVm
    change MeasurePreserving R (volume.restrict (chartFlatten Q i γ ⁻¹' traceFlatHalf i))
      (volume.restrict V) at h
    rw [chartFlatten_preimage_traceFlatHalf] at h
    exact h
  have hshear := (measurePreserving_chartShear (i := i) hγneg.continuous.measurable).restrict_preimage_emb
    (measurableEmbedding_chartShear hγneg.continuous) (traceFlatHalf i)
  have hflat : MeasurePreserving (chartFlatten Q i γ) (volume.restrict (chartRegion Q i γ))
      (volume.restrict (traceFlatHalf i)) := hshear.comp hrot
  have hv : eLpNorm (f ∘ chartFlatten Q i γ) (ENNReal.ofReal p)
      (volume.restrict (chartRegion Q i γ)) = eLpNorm f (ENNReal.ofReal p) (volume.restrict (traceFlatHalf i)) :=
    eLpNorm_comp_measurePreserving hf hflat
  let G := fun y => (shearMatrix i (fun y => -γ y) y)ᵀ *ᵥ g (T y)
  have hGm : AEStronglyMeasurable G (volume.restrict V) :=
    aestronglyMeasurable_shearGradient hγneg (traceFlatHalf i) hg
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).1 hQ
  have hnorm : (fun x => PDE.vecEuclideanNorm (traceChartTransportGrad Q i γ g x)) =
      (fun y => PDE.vecEuclideanNorm (G y)) ∘ R := by
    funext x
    dsimp [traceChartTransportGrad,G,R,T,chartFlatten]
    rw [← euclideanNorm_eq_vecEuclideanNorm, LipschitzChart.euclideanNorm_mulVec_of_mem_orthogonalGroup hQt,
      euclideanNorm_eq_vecEuclideanNorm]
  have hgrad : eLpNorm (fun x => PDE.vecEuclideanNorm (traceChartTransportGrad Q i γ g x))
      (ENNReal.ofReal p) (volume.restrict (chartRegion Q i γ)) ≤
      ENNReal.ofReal (Real.sqrt (2*(1+(n+1 : ℕ)*(L : ℝ)^2))) *
        eLpNorm (fun x => PDE.vecEuclideanNorm (g x)) (ENNReal.ofReal p) (volume.restrict (traceFlatHalf i)) := by
    rw [hnorm, eLpNorm_comp_measurePreserving (PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hGm) hrot]
    exact eLpNorm_shearGradient_le hγneg (traceFlatHalf i) (ENNReal.ofReal p) hg
  have hC : 1 ≤ Real.sqrt (2*(1+(n+1 : ℕ)*(L : ℝ)^2)) := by
    have h : 1 ≤ 2*(1+(n+1 : ℕ)*(L : ℝ)^2) := by
      have hn : 0 ≤ ((n+1 : ℕ) : ℝ)*(L : ℝ)^2 := by positivity
      linarith
    simpa using Real.sqrt_le_sqrt h
  unfold PDE.w1pPairNorm
  rw [hv,mul_add]
  exact add_le_add (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hC)) hgrad

/-- A bounded ambient cutoff transports the same Sobolev norm estimate
to the original domain, without a geometric condition on the function
outside the chart. -/
theorem w1pPairNorm_cutoff_chart_le {U V N : Set (Vec (n+1))}
    (hU : IsOpen U) (hV : IsOpen V) (hN : IsOpen N) (hUV : U ∩ N = V ∩ N)
    {θ : Vec (n+1) → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hθc : HasCompactSupport θ) (hθN : tsupport θ ⊆ N)
    {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {f : Vec (n+1) → ℝ} {g : Vec (n+1) → Vec (n+1)},
      IsW1p V (ENNReal.ofReal p) f g →
      IsW1p U (ENNReal.ofReal p) (fun x => θ x*f x)
        (fun x => θ x • g x + f x • gradient θ x) ∧
      PDE.w1pPairNorm U p (fun x => θ x*f x)
        (fun x => θ x • g x + f x • gradient θ x) ≤
        C * PDE.w1pPairNorm V p f g := by
  obtain ⟨M,hM,hθb⟩ := exists_abs_le_of_hasCompactSupport hθ.continuous hθc
  have hθg : Continuous fun x => euclideanNorm (gradient θ x) := by
    exact euclideanNorm_continuous.comp
      (continuous_pi fun i => (contDiff_top_coordinateDerivative hθ i).continuous)
  have hgK : HasCompactSupport (fun x => euclideanNorm (gradient θ x)) := by
    refine hθc.of_isClosed_subset (isClosed_tsupport _) ?_
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro x hx
    by_contra hnot
    have hzero : gradient θ x = 0 := by
      funext i
      simp [gradient,coordinateDerivative,fderiv_of_notMem_tsupport ℝ hnot]
    exact hx (by simp [hzero,euclideanNorm,euclideanSq,dot])
  obtain ⟨B,hB,hBθ⟩ := exists_abs_le_of_hasCompactSupport hθg hgK
  refine ⟨(M+B).toNNReal, fun {f g} hf => ?_⟩
  let v := fun x => θ x*f x
  let G := fun x => θ x • g x + f x • gradient θ x
  have hv : IsW1p V (ENNReal.ofReal p) v G := hf.smooth_mul hθ hθc
  have hv0 (x : Vec (n+1)) (hx : x ∉ tsupport θ) : v x = 0 := by simp [v,image_eq_zero_of_notMem_tsupport hx]
  have hG0 (x : Vec (n+1)) (hx : x ∉ tsupport θ) : G x = 0 := by
    have he : gradient θ x = 0 := by funext j; simp [gradient,coordinateDerivative,fderiv_of_notMem_tsupport ℝ hx]
    simp [G,image_eq_zero_of_notMem_tsupport hx,he]
  have hU' := hv.extend_from_open_chart hU hV hN hUV (ENNReal.one_le_ofReal.2 hp.le) hθc hθN hv0 hG0
  refine ⟨hU',?_⟩
  have hvn : eLpNorm v (ENNReal.ofReal p) (volume.restrict U) ≤
      ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) (volume.restrict V) := by
    have he : eLpNorm v (ENNReal.ofReal p) (volume.restrict U) =
        eLpNorm v (ENNReal.ofReal p) (volume.restrict (U ∩ N)) := by
      rw [inter_comm U N, ← Measure.restrict_restrict hN.measurableSet,
        ← eLpNorm_indicator_eq_eLpNorm_restrict hN.measurableSet]
      refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ N
      · simp [hx]
      · simp [hx,hv0 x (fun h => hx (hθN h))]
    rw [he,hUV]
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans ?_
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul hv.1.aestronglyMeasurable ?_ _
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,Real.norm_eq_abs,show v x=θ x*f x from rfl,abs_mul]
      exact mul_le_mul_of_nonneg_right (hθb x) (abs_nonneg _)
  have hGnorm : eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (ENNReal.ofReal p) (volume.restrict U) =
      eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (ENNReal.ofReal p) (volume.restrict (U ∩ N)) := by
    rw [inter_comm U N, ← Measure.restrict_restrict hN.measurableSet,
      ← eLpNorm_indicator_eq_eLpNorm_restrict hN.measurableSet]
    refine eLpNorm_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ N
    · simp [hx]
    · simp [hx,hG0 x (fun h => hx (hθN h)),PDE.vecEuclideanNorm_eq_zero_iff.2 rfl]
  -- The norm of the product-gradient on V is bounded by the two factors.
  have hGbd (x : Vec (n+1)) : PDE.vecEuclideanNorm (G x) ≤
      M * PDE.vecEuclideanNorm (g x) + B * |f x| := by
    calc PDE.vecEuclideanNorm (G x) ≤
        PDE.vecEuclideanNorm (θ x • g x) + PDE.vecEuclideanNorm (f x • gradient θ x) :=
      PDE.vecEuclideanNorm_add_le _ _
      _ = |θ x| * PDE.vecEuclideanNorm (g x) + |f x| * PDE.vecEuclideanNorm (gradient θ x) := by
        rw [PDE.vecEuclideanNorm_smul, PDE.vecEuclideanNorm_smul]
      _ ≤ _ := by
        rw [mul_comm B]
        refine add_le_add (mul_le_mul_of_nonneg_right (hθb x) (PDE.vecEuclideanNorm_nonneg _)) ?_
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        simpa [← euclideanNorm_eq_vecEuclideanNorm, abs_of_nonneg (zero_le_euclideanNorm _)] using hBθ x
  have hgm := PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hf.2.1.aestronglyMeasurable
  have hfm := continuous_abs.comp_aestronglyMeasurable hf.1.aestronglyMeasurable
  have hMgm := hgm.const_mul M
  have hBfm := hfm.const_mul B
  have hgrad : eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (ENNReal.ofReal p) (volume.restrict V) ≤
      ENNReal.ofReal M * eLpNorm (fun x => PDE.vecEuclideanNorm (g x)) (ENNReal.ofReal p) (volume.restrict V) +
      ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) (volume.restrict V) := by
    refine (eLpNorm_mono_real (g := fun x => M*PDE.vecEuclideanNorm (g x)+B*|f x|)
      (PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hv.2.1.aestronglyMeasurable) fun x => ?_).trans ?_
    · rw [Real.norm_eq_abs,abs_of_nonneg (PDE.vecEuclideanNorm_nonneg _)]
      exact hGbd x
    · change eLpNorm ((fun x => M*PDE.vecEuclideanNorm (g x)) + (fun x => B*|f x|))
        (ENNReal.ofReal p) (volume.restrict V) ≤ _
      refine (eLpNorm_add_le (ENNReal.one_le_ofReal.2 hp.le)).trans ?_
      apply add_le_add
      · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hMgm (Eventually.of_forall fun x => ?_) _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM, Real.norm_eq_abs]
      · refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hBfm (Eventually.of_forall fun x => ?_) _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hB, abs_abs, Real.norm_eq_abs]
  -- The preceding extension proof already supplied membership; combine the estimates.
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (add_nonneg hM hB)]
  unfold PDE.w1pPairNorm
  rw [hGnorm,hUV]
  have hG : eLpNorm (fun x => PDE.vecEuclideanNorm (G x)) (ENNReal.ofReal p)
      (volume.restrict (V ∩ N)) ≤
      ENNReal.ofReal M * eLpNorm (fun x => PDE.vecEuclideanNorm (g x)) (ENNReal.ofReal p) (volume.restrict V) +
      ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) (volume.restrict V) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono (show V ∩ N ⊆ V from inter_subset_left) le_rfl)).trans hgrad
  calc _ ≤ ENNReal.ofReal M * eLpNorm f (ENNReal.ofReal p) (volume.restrict V) +
      (ENNReal.ofReal M * eLpNorm (fun x => PDE.vecEuclideanNorm (g x)) (ENNReal.ofReal p) (volume.restrict V) +
      ENNReal.ofReal B * eLpNorm f (ENNReal.ofReal p) (volume.restrict V)) := add_le_add hvn hG
    _ ≤ _ := by
      rw [ENNReal.ofReal_add hM hB,add_mul,mul_add,mul_add]
      calc
        _ ≤ _ + ENNReal.ofReal B * eLpNorm (fun x => PDE.vecEuclideanNorm (g x)) (ENNReal.ofReal p) (volume.restrict V) :=
          le_self_add
        _ = _ := by ring

end QSH
