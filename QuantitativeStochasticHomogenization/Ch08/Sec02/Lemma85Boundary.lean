import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma85
import QuantitativeStochasticHomogenization.Ch08.Sec02.DirichletZero

/-!
# Section 8.2: the expansion agrees with `u` near the parabolic boundary

Armstrong–Kuusi–Mourrat, Section 8.2, the first sentence of the proof of Lemma 8.5
(AKM 19327): `u^ε - w^ε ∈ H¹_par,⊔(I × U)`. For the part `u - w^ε` the print gives no
argument. The expansion (8.14) (AKM 19091-19095) is `w^ε = u + ε η ∑_k ∂_{x_k}u φ̃^ε_{e_k}`,
and the cutoff (8.15) (AKM 19099-19106) has `η ≡ 0` in `(I × U) \ (I_r × U_r)` (AKM 19103):
`w^ε = u` at the points of `U × I` within `r` of `∂U` or with `t ≤ t₀ + r²`.

Filled gap (AKM 19327, with (8.15) at AKM 19103), with the compact set
`K = {x : dist(x, Uᶜ) ≥ r} ⊆ U`:

1. `w = u` almost everywhere on `(U \ K) × I` and on `U × (t₀, min (t₀ + r²) t₁)`;
2. the weak gradients agree almost everywhere on `(U \ K) × I`: at almost every time the slice
   of `u - w` vanishes on the open set `U \ K`, so its weak gradient vanishes there
   (`ae_eq_zero_of_hasWeakGradient_of_ae_eq_zero`), and Tonelli's theorem gives the statement
   on `(U \ K) × I` (`ae_eq_zero_of_ae_ae_slice`);
3. `isParabolicDirichletZero_sub_of_ae_eq_zero_off_compact`.

Then `lemma_8_5`: Lemma 8.5 from the global Meyers estimate (8.17).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Weak gradients of functions vanishing on an open set -/

/-- **A function vanishing on an open set has weak gradient zero there**: if `g` is the weak
gradient of `f` in `U`, `V ⊆ U` is open and `f = 0` almost everywhere on `V`, then `g = 0`
almost everywhere on `V`. For a test function `ψ` supported in `V`, `∫_U f ∂_iψ = 0`, so
`∫ ψ g_i = 0`, and `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` applies. Part of the
filled gap at AKM 19327. -/
theorem ae_eq_zero_of_hasWeakGradient_of_ae_eq_zero {U V : Set (Vec d)} (hV : IsOpen V)
    (hVU : V ⊆ U) {f : Vec d → ℝ} {g : Vec d → Vec d} (hfg : HasWeakGradient U f g)
    (hf0 : ∀ᵐ x ∂(volume.restrict V), f x = 0) :
    ∀ᵐ x ∂(volume.restrict V), g x = 0 := by
  have hf0' : ∀ᵐ x ∂volume, x ∈ V → f x = 0 := (ae_restrict_iff' hV.measurableSet).1 hf0
  have hi : ∀ i : Fin d, ∀ᵐ x ∂(volume.restrict V), g x i = 0 := by
    intro i
    obtain ⟨-, hgi, hint⟩ := hfg i
    refine (ae_restrict_iff' hV.measurableSet).2
      (hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hgi.mono_set hVU) ?_)
    intro ψ hψ hψc hψV
    have hψU : IsSpatialTest U ψ :=
      ⟨hψ.of_le le_rfl, hψc, hψV.trans hVU⟩
    have h1 : ∫ x in U, f x * coordinateDerivative i ψ x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae hf0'] with x hx
      by_cases hxV : x ∈ V
      · simp [hx hxV]
      · have hxs : x ∉ tsupport ψ := fun h => hxV (hψV h)
        simp [coordinateDerivative, fderiv_of_notMem_tsupport (𝕜 := ℝ) hxs]
    have h2 : ∫ x in U, g x i * ψ x = 0 := by
      have h := hint ψ hψU
      rw [h1] at h
      exact neg_eq_zero.mp h.symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => ?_]
    · refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans h2
      show ψ x • g x i = g x i * ψ x
      rw [smul_eq_mul, mul_comm]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hVU (hψV h)), zero_smul]
  filter_upwards [ae_all_iff.2 hi] with x hx
  funext i
  exact hx i

/-! ## From the slices to the cylinder -/

private theorem restrict_prod_l85b (V : Set (Vec d)) (I : Set ℝ) :
    volume.restrict (V ×ˢ I) = (volume.restrict V).prod (volume.restrict I) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- Almost everywhere on `V × I` gives, at almost every time of `I`, almost everywhere on `V`. -/
private theorem ae_ae_slice_of_ae_l85b {V : Set (Vec d)} {I : Set ℝ} {P : Vec d × ℝ → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (Vec d × ℝ)).restrict (V ×ˢ I), P z) :
    ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict V), P (x, t) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  have h' := (Measure.measurePreserving_swap (μ := volume.restrict I)
    (ν := volume.restrict V)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h'

/-- **Vanishing on the slices gives vanishing on the cylinder**: a function `h` on `V × I`,
measurable for the restricted measure, with `h(·, t) = 0` almost everywhere on `V` at almost
every time of `I`, vanishes almost everywhere on `V × I` (Tonelli's theorem for `|h|`). -/
theorem ae_eq_zero_of_ae_ae_slice {V : Set (Vec d)} {I : Set ℝ} {h : Vec d × ℝ → ℝ}
    (hm : AEStronglyMeasurable h (volume.restrict (V ×ˢ I)))
    (h0 : ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict V), h (x, t) = 0) :
    ∀ᵐ z ∂(volume.restrict (V ×ˢ I)), h z = 0 := by
  have hl : ∫⁻ z, ‖h z‖ₑ ∂(volume.restrict (V ×ˢ I)) = 0 := by
    have hm' := hm.enorm
    rw [restrict_prod_l85b] at hm' ⊢
    rw [lintegral_prod_symm _ hm']
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [h0] with t ht
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ht] with x hx
    simp [hx]
  filter_upwards [(lintegral_eq_zero_iff' hm.enorm).1 hl] with z hz
  simpa using hz

/-! ## The membership `u - w^ε ∈ H¹_par,⊔(I × U)` -/

/-- **The expansion agrees with `u` near the parabolic boundary** (AKM 19327, the part
`u - w^ε` of `u^ε - w^ε ∈ H¹_par,⊔(I × U)`; the expansion (8.14) at AKM 19091-19095, the
cutoff (8.15) at AKM 19099-19106). Filled gap: the print asserts the membership. With
`K = {x : dist(x, Uᶜ) ≥ r}`, a compact subset of `U`, the cutoff vanishes on `(U \ K) × I`
and for `t ≤ t₀ + r²` (AKM 19103), where `w = u` almost everywhere (item 1); the weak
gradients agree almost everywhere on `(U \ K) × I` (item 2, by
`ae_eq_zero_of_hasWeakGradient_of_ae_eq_zero` on the slices and `ae_eq_zero_of_ae_ae_slice`);
then `isParabolicDirichletZero_sub_of_ae_eq_zero_off_compact` (item 3). -/
theorem expansion_parabolicDirichletZero : expansion_parabolicDirichletZero_statement := by
  intro d hd U hUL hUsub t₀ t₁ ht₀ ht₀₁ ht₁ Kc hKc0 φ ε hε hε2 r hεr hr1 η hη u w hw
  have hU : IsOpen U := hUL.1
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUsub
  have hr : 0 < r := hε.trans_le hεr
  -- the compact set `K = {dist(·, Uᶜ) ≥ r} ⊆ U`
  obtain ⟨K, hKdef⟩ : ∃ K : Set (Vec d), K = {x | r ≤ Metric.infDist x Uᶜ} := ⟨_, rfl⟩
  have hmemK : ∀ x, x ∈ K ↔ r ≤ Metric.infDist x Uᶜ := fun x => by
    rw [hKdef]
    exact Iff.rfl
  have hKc : IsClosed K := by
    rw [hKdef]
    exact isClosed_le continuous_const (Metric.continuous_infDist_pt _)
  have hKU : K ⊆ U := fun x hx => by
    by_contra hxU
    have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem (show x ∈ Uᶜ from hxU)
    have hx' := (hmemK x).1 hx
    linarith
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKc (hUb.subset hKU)
  -- the cutoff vanishes near the parabolic boundary (AKM 19103)
  have hη0 : ∀ z ∈ U ×ˢ Ioo t₀ t₁, (z.1 ∉ K ∨ z.2 ≤ t₀ + r ^ 2) → η z = 0 := by
    intro z hz hor
    refine hη.2.2.2.1 z hz fun hmem => ?_
    rcases hmem with ⟨⟨-, hlt⟩, htr, -⟩
    rcases hor with hzK | hzt
    · exact hzK ((hmemK _).2 hlt.le)
    · linarith
  have hexp : ∀ z, η z = 0 →
      parabolicTwoScaleExpansion ε η u.toFun u.grad φ z = u.toFun z := by
    intro z hz
    simp [parabolicTwoScaleExpansion, hz]
  -- item 1: `w = u` on `(U \ K) × I` and on `U × (t₀, s)`, `s = min (t₀ + r²) t₁`
  have hsubV : (U \ K) ×ˢ Ioo t₀ t₁ ⊆ U ×ˢ Ioo t₀ t₁ := prod_mono sdiff_subset subset_rfl
  have hVm : MeasurableSet ((U \ K) ×ˢ Ioo t₀ t₁) :=
    (hU.measurableSet.diff hKc.measurableSet).prod measurableSet_Ioo
  have hfun : ∀ᵐ z ∂(volume.restrict ((U \ K) ×ˢ Ioo t₀ t₁)), u.toFun z = w.toFun z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubV hw, ae_restrict_mem hVm]
      with z hz hzV
    rw [hz, hexp z (hη0 z ⟨hzV.1.1, hzV.2⟩ (Or.inl hzV.1.2))]
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min (t₀ + r ^ 2) t₁ := ⟨_, rfl⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hs : t₀ < s := by
    rw [hsdef]
    exact lt_min (by linarith) ht₀₁
  have hst : s ≤ t₁ := by
    rw [hsdef]
    exact min_le_right _ _
  have hsr : s ≤ t₀ + r ^ 2 := by
    rw [hsdef]
    exact min_le_left _ _
  have hinit : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ s)), u.toFun z = w.toFun z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (prod_mono subset_rfl (Ioo_subset_Ioo_right hst)) hw,
      ae_restrict_mem (hU.measurableSet.prod measurableSet_Ioo)] with z hz hzs
    have hz2 : z.2 < s := hzs.2.2
    rw [hz, hexp z (hη0 z ⟨hzs.1, hzs.2.1, hz2.trans_le hst⟩
      (Or.inr (hz2.trans_le hsr).le))]
  -- item 2: the weak gradients agree on `(U \ K) × I`
  have hV : IsOpen (U \ K) := hU.sdiff hKc
  have hwg : ∀ v : PDE.ParH1Function U (Ioo t₀ t₁), ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)),
      HasWeakGradient U (PDE.parSlice v.toFun t) (PDE.parSlice v.grad t) := fun v => by
    filter_upwards [ae_slice_memLp_restrict hU.measurableSet v.memL2,
      ae_all_iff.2 fun i => ae_slice_memLp_restrict hU.measurableSet (v.gradMemL2 i),
      v.sliceWeakGradient] with t ht hg hwt
    refine fun i => ⟨?_, ?_, fun ψ hψ => ?_⟩
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        (ht.locallyIntegrable (by norm_num))
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hg i).locallyIntegrable (by norm_num))
    · simpa only [coordinateDerivative, unitVector, PDE.basisVec] using
        hwt i ψ hψ.1 hψ.2.1 hψ.2.2
  have hgs : ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)), ∀ᵐ x ∂(volume.restrict (U \ K)),
      PDE.parSlice u.grad t x - PDE.parSlice w.grad t x = 0 := by
    filter_upwards [hwg u, hwg w, ae_ae_slice_of_ae_l85b hfun] with t hut hwt hft
    exact ae_eq_zero_of_hasWeakGradient_of_ae_eq_zero hV sdiff_subset
      (hasWeakGradient_sub hut hwt) (hft.mono fun x hx => sub_eq_zero.2 hx)
  have hgrad : ∀ᵐ z ∂(volume.restrict ((U \ K) ×ˢ Ioo t₀ t₁)), u.grad z = w.grad z := by
    have hi : ∀ i : Fin d, ∀ᵐ z ∂(volume.restrict ((U \ K) ×ˢ Ioo t₀ t₁)),
        u.grad z i - w.grad z i = 0 := fun i =>
      ae_eq_zero_of_ae_ae_slice
        (((u.gradMemL2 i).sub (w.gradMemL2 i)).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono hsubV le_rfl))
        (hgs.mono fun t ht => ht.mono fun x hx => congrFun hx i)
    filter_upwards [ae_all_iff.2 hi] with z hz
    funext i
    exact sub_eq_zero.1 (hz i)
  -- item 3
  exact isParabolicDirichletZero_sub_of_ae_eq_zero_off_compact hU hK hKU hs hst u w
    (by filter_upwards [hfun, hgrad] with z h1 h2 using ⟨h1, h2⟩) hinit

/-! ## Lemma 8.5 from the global Meyers estimate -/

/-- **Lemma 8.5** (AKM 19319-19360) from the global Meyers estimate (8.17):
`lemma_8_5_of_inputs` with the membership `u - w^ε ∈ H¹_par,⊔(I × U)` of AKM 19327 proved
(`expansion_parabolicDirichletZero`). -/
theorem lemma_8_5 (h3 : meyers_8_17_statement) : lemma_8_5_statement :=
  lemma_8_5_of_inputs h3 expansion_parabolicDirichletZero

end QSH
