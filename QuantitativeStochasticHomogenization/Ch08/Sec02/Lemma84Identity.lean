import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Scaling
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallDirichlet
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound
import QuantitativeStochasticHomogenization.AppB.C11Flattening
import QuantitativeStochasticHomogenization.AppB.H2Energy
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData

/-!
# Section 8.2, Lemma 8.4: the equation of the two-scale expansion in weak form

Armstrong–Kuusi–Mourrat, Section 8.2, proof of Lemma 8.4 (the identity for
`(∂ₜ - ∇·a^ε∇)w^ε`). Let `u` solve `∂ₜu - ∇·aBar∇u = 0` weakly in `I × U` and let `w` be equal
almost everywhere to the two-scale expansion (8.14)
`w = u + ε η ∑_k ∂_ku φ̃^ε_{e_k}`, with the correctors `φ̃^ε_{e_k}` of mean zero on `□₀`.
The products `ψ_k = η ∂_ku` are taken in the form of functions `ψ_k` which are `C¹` in `I × U` and
equal to `η ∂_ku` almost everywhere; for a caloric `u` they are given by the interior regularity
(8.16). Writing `Φ_k = ε φ̃^ε_{e_k}`, the gradient of `w` is
`∇w = ∇u + ∑_k (ψ_k ∇φ_{e_k}(·/ε) + Φ_k ∇ψ_k)` (`ae_grad_eq_lemma84Gradient`), and
`∂ₜw - ∇·(a(·/ε)∇w + F) = g` weakly in `I × U` (`lemma84_weak_identity`), with
`g = ∑_k (Φ_k ∂ₜψ_k - ∇ψ_k · (a(·/ε)(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k))` and
`F = -(1 - η)(a(·/ε) - aBar)∇u - ∑_k Φ_k a(·/ε)∇ψ_k`: this is the book's identity, the source `g`
collecting the terms which are not divergences.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The terms of the identity -/

/-- `Φ_k = ε φ̃^ε_{e_k}`, the rescaled corrector of mean zero on `□₀`, times `ε`. -/
def lemma84Corrector (ε : ℝ) (φ : Vec d → Vec d → ℝ) (k : Fin d) (x : Vec d) : ℝ :=
  ε * cubeNormalizedCorrector ε (φ (unitVector k)) x

/-- The gradient `∇u + ∑_k (ψ_k ∇φ_{e_k}(·/ε) + Φ_k ∇ψ_k)` of the expansion. -/
def lemma84Gradient (ε : ℝ) (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d)
    (ψ : Fin d → Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d) (z : Vec d × ℝ) : Vec d :=
  Du z + ∑ k : Fin d, (ψ k z • Dφ (unitVector k) (ε⁻¹ • z.1) +
    lemma84Corrector ε φ k z.1 • PDE.parSpaceGrad (ψ k) z)

/-- The field `a(·/ε)(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k`, weakly divergence free in `ℝ^d`. -/
def lemma84Flux {Λ : ℝ} (a : CoefficientField d Λ) (aBar : Mat d) (ε : ℝ)
    (Dφ : Vec d → Vec d → Vec d) (k : Fin d) (x : Vec d) : Vec d :=
  (a (ε⁻¹ • x)).mulVec (unitVector k + Dφ (unitVector k) (ε⁻¹ • x)) - aBar.mulVec (unitVector k)

/-- The source `g = ∑_k (Φ_k ∂ₜψ_k - ∇ψ_k · (a(·/ε)(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k))`. -/
def lemma84Source {Λ : ℝ} (a : CoefficientField d Λ) (aBar : Mat d) (ε : ℝ)
    (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) (ψ : Fin d → Vec d × ℝ → ℝ)
    (z : Vec d × ℝ) : ℝ :=
  ∑ k : Fin d, (lemma84Corrector ε φ k z.1 * PDE.parTimeDeriv (ψ k) z -
    dot (lemma84Flux a aBar ε Dφ k z.1) (PDE.parSpaceGrad (ψ k) z))

/-- The field `F = -(1 - η)(a(·/ε) - aBar)∇u - ∑_k Φ_k a(·/ε)∇ψ_k`. -/
def lemma84Field {Λ : ℝ} (a : CoefficientField d Λ) (aBar : Mat d) (ε : ℝ)
    (φ : Vec d → Vec d → ℝ) (η : Vec d × ℝ → ℝ) (ψ : Fin d → Vec d × ℝ → ℝ)
    (Du : Vec d × ℝ → Vec d) (z : Vec d × ℝ) : Vec d :=
  -((1 - η z) • ((a (ε⁻¹ • z.1)).mulVec (Du z) - aBar.mulVec (Du z))) -
    ∑ k : Fin d, lemma84Corrector ε φ k z.1 • (a (ε⁻¹ • z.1)).mulVec (PDE.parSpaceGrad (ψ k) z)

/-! ## Calculus helpers -/

/-- A function `C¹` on an open set times a `C¹` function supported in it is `C¹`. -/
private theorem contDiff_mul_of_contDiffOn_l84 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {O : Set E} (hO : IsOpen O) {g h : E → ℝ} (hg : ContDiffOn ℝ 1 g O)
    (hh : ContDiff ℝ 1 h) (hs : tsupport h ⊆ O) : ContDiff ℝ 1 (fun z => g z * h z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ O
  · exact (hg.contDiffAt (hO.mem_nhds hz)).mul hh.contDiffAt
  · have hz' : z ∉ tsupport h := fun h' => hz (hs h')
    rw [notMem_tsupport_iff_eventuallyEq] at hz'
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hz'.mono fun y hy => by
      simp only [Pi.zero_apply] at hy
      simp [hy])

/-- A function continuous on an open set times a continuous function supported in it is
continuous. -/
private theorem continuous_mul_of_continuousOn_l84 {E : Type*} [TopologicalSpace E]
    {O : Set E} (hO : IsOpen O) {g h : E → ℝ} (hg : ContinuousOn g O)
    (hh : Continuous h) (hs : tsupport h ⊆ O) : Continuous (fun z => g z * h z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ O
  · exact (hg.continuousAt (hO.mem_nhds hz)).mul hh.continuousAt
  · have hz' : z ∉ tsupport h := fun h' => hz (hs h')
    rw [notMem_tsupport_iff_eventuallyEq] at hz'
    have hev : (fun y => g y * h y) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := hz'.mono fun y hy => by
      simp only [Pi.zero_apply] at hy
      simp [hy]
    exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm

/-- The derivative of `g h` for `g` `C¹` on an open set containing the support of `h`, at every
point. -/
private theorem fderiv_mul_apply_l84 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {O : Set E} (hO : IsOpen O) {g h : E → ℝ} (hg : ContDiffOn ℝ 1 g O)
    (hh : ContDiff ℝ 1 h) (hs : tsupport h ⊆ O) (z v : E) :
    fderiv ℝ (fun y => g y * h y) z v = g z * fderiv ℝ h z v + h z * fderiv ℝ g z v := by
  by_cases hz : z ∈ O
  · have hgd : DifferentiableAt ℝ g z :=
      (hg.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
    have hd := hgd.hasFDerivAt.mul (hh.differentiable one_ne_zero z).hasFDerivAt
    rw [show (fun y => g y * h y) = g * h from rfl, hd.fderiv]
    simp [smul_eq_mul]
  · have hz' : z ∉ tsupport h := fun h' => hz (hs h')
    have h1 : z ∉ tsupport (fun y => g y * h y) := fun h' => hz' (tsupport_mul_subset_right h')
    rw [fderiv_of_notMem_tsupport ℝ h1, fderiv_of_notMem_tsupport ℝ hz',
      image_eq_zero_of_notMem_tsupport hz']
    simp

/-- The coordinate derivative of a slice is the spatial derivative. -/
private theorem coordinateDerivative_slice_l84 {Ψ : Vec d × ℝ → ℝ} {x : Vec d} {t : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ (x, t)) (i : Fin d) :
    coordinateDerivative i (fun y => Ψ (y, t)) x = PDE.parSpaceGrad Ψ (x, t) i := by
  have hc : HasFDerivAt (fun y : Vec d => Ψ (y, t))
      ((fderiv ℝ Ψ (x, t)).comp (ContinuousLinearMap.inl ℝ (Vec d) ℝ)) x :=
    hΨ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)
  simp only [coordinateDerivative, PDE.parSpaceGrad, hc.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply]
  rfl

/-- The time derivative of a slice. -/
private theorem hasDerivAt_slice_time_l84 {Ψ : Vec d × ℝ → ℝ} {x : Vec d} {t : ℝ}
    (hΨ : DifferentiableAt ℝ Ψ (x, t)) :
    HasDerivAt (fun s => Ψ (x, s)) (PDE.parTimeDeriv Ψ (x, t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : Vec d), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  exact hΨ.hasFDerivAt.comp_hasDerivAt t h1

/-- `dot` is linear in the first slot under scalars. -/
private theorem dot_smul_left_l84 (c : ℝ) (v w : Vec d) : dot (c • v) w = c * dot v w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A matrix applied to `v` is `∑_k v_k M e_k`. -/
private theorem mulVec_eq_sum_l84 (M : Mat d) (v : Vec d) :
    M.mulVec v = ∑ k : Fin d, v k • M.mulVec (unitVector k) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    unitVector, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## Integrability -/

/-- `f(x) c(x, t)` is integrable for `f ∈ L¹_loc(ℝ^d)` and a bounded measurable `c` vanishing off a
compact set. -/
private theorem integrable_fst_mul_l84 {f : Vec d → ℝ} (hf : LocallyIntegrable f volume)
    {c : Vec d × ℝ → ℝ} (hc : AEStronglyMeasurable c volume) {M : ℝ} (hM : ∀ z, |c z| ≤ M)
    {K : Set (Vec d × ℝ)} (hK : IsCompact K) (h0 : ∀ z ∉ K, c z = 0) :
    Integrable (fun z => f z.1 * c z) volume := by
  set K₁ := Prod.fst '' K
  set K₂ := Prod.snd '' K
  have hK₁ : IsCompact K₁ := hK.image continuous_fst
  have hK₂ : IsCompact K₂ := hK.image continuous_snd
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hi₁ : Integrable (K₁.indicator fun x => |f x|) volume :=
    (show IntegrableOn (fun x => |f x|) K₁ volume from
      (hf.integrableOn_isCompact hK₁).abs).integrable_indicator hK₁.measurableSet
  have hi₂ : Integrable (K₂.indicator fun _ => (1 : ℝ)) volume :=
    (integrableOn_const (hK₂.measure_lt_top.ne)).integrable_indicator hK₂.measurableSet
  have hprod : Integrable (fun z : Vec d × ℝ =>
      M * (K₁.indicator (fun x => |f x|) z.1 * K₂.indicator (fun _ => (1 : ℝ)) z.2)) volume := by
    rw [Measure.volume_eq_prod]
    exact (hi₁.mul_prod hi₂).const_mul M
  refine hprod.mono' ((hf.aestronglyMeasurable.comp_fst).mul hc) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hz : z ∈ K
  · have h1 : z.1 ∈ K₁ := ⟨z, hz, rfl⟩
    have h2 : z.2 ∈ K₂ := ⟨z, hz, rfl⟩
    rw [indicator_of_mem h1, indicator_of_mem h2, mul_one, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM z) (abs_nonneg _)
  · rw [h0 z hz, abs_zero, mul_zero]
    have : 0 ≤ K₁.indicator (fun x => |f x|) z.1 := indicator_nonneg (fun _ _ => abs_nonneg _) _
    have : 0 ≤ K₂.indicator (fun _ => (1 : ℝ)) z.2 := indicator_nonneg (fun _ _ => zero_le_one) _
    positivity

/-- A continuous function with compact support is bounded. -/
private theorem exists_abs_le_of_continuous_l84 {c : Vec d × ℝ → ℝ} (hc : Continuous c)
    (hcs : HasCompactSupport c) : ∃ M, ∀ z, |c z| ≤ M := by
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨M, fun z => by simpa [Real.norm_eq_abs] using hM z⟩

/-- `f(x) c(x, t)` is integrable for `f ∈ L¹_loc(ℝ^d)` and `c` continuous with compact support. -/
private theorem integrable_fst_mul_continuous_l84 {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) {c : Vec d × ℝ → ℝ} (hc : Continuous c)
    (hcs : HasCompactSupport c) : Integrable (fun z => f z.1 * c z) volume := by
  obtain ⟨M, hM⟩ := exists_abs_le_of_continuous_l84 hc hcs
  exact integrable_fst_mul_l84 hf hc.aestronglyMeasurable hM hcs
    (fun z hz => image_eq_zero_of_notMem_tsupport hz)

/-- Composition with `x ↦ ε⁻¹ x` preserves local integrability on `ℝ^d`. -/
private theorem locallyIntegrable_comp_inv_smul_l84 {f : Vec d → ℝ}
    (hf : LocallyIntegrable f volume) {ε : ℝ} (hε : 0 < ε) :
    LocallyIntegrable (fun x => f (ε⁻¹ • x)) volume := by
  have h := LocallyIntegrableOn.comp_smul_preimage (inv_pos.2 hε)
    (hf.locallyIntegrableOn Set.univ)
  rw [← locallyIntegrableOn_univ]
  simpa using h

/-- `f c` is integrable for `f ∈ L¹_loc(ℝ^d)` and `c` continuous with compact support. -/
private theorem integrable_mul_continuous_l84 {f : Vec d → ℝ} (hf : LocallyIntegrable f volume)
    {c : Vec d → ℝ} (hc : Continuous c) (hcs : HasCompactSupport c) :
    Integrable (fun x => f x * c x) volume :=
  ((hf.integrableOn_isCompact hcs).mul_continuousOn hc.continuousOn hcs).integrable_of_forall_notMem_eq_zero
    fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

private theorem dot_unitVector_left_l84 (i : Fin d) (v : Vec d) : dot (unitVector i) v = v i := by
  simp [dot, unitVector, Pi.single_apply]

/-- The weak derivative identity of a function of `H¹_loc(ℝ^d)` for `C¹` tests. -/
private theorem integral_mul_coordinateDerivative_l84 {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hf : HasWeakGradient Set.univ f g) (i : Fin d) {χ : Vec d → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) :
    ∫ x, f x * coordinateDerivative i χ x = -∫ x, g x i * χ x := by
  have hdiv : HasWeakDivergence Set.univ (fun x => f x • unitVector i) (fun x => g x i) := by
    refine ⟨fun j => ?_, (hf i).2.1, fun ψ hψ => ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul] using
        (hf i).1.mul_continuousOn (continuousOn_const (c := unitVector i j))
          isOpen_univ.isLocallyClosed
    · have h := (hf i).2.2 ψ hψ
      simpa only [dot_smul_left_l84, dot_unitVector_left_l84, gradient] using h
  have h := hdiv.integral_of_contDiff_one isOpen_univ hχ hc (subset_univ _)
  simpa only [Measure.restrict_univ, dot_smul_left_l84, dot_unitVector_left_l84, gradient] using h

/-- `Φ_k = ε φ̃^ε_{e_k}` has weak gradient `∇φ_{e_k}(·/ε)` in `ℝ^d`. -/
theorem hasWeakGradient_lemma84Corrector {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) (k : Fin d) :
    HasWeakGradient Set.univ (lemma84Corrector ε φ k) (fun x => Dφ (unitVector k) (ε⁻¹ • x)) := by
  have h1 := hasWeakGradient_sub_const Set.univ
    (hasWeakGradient_mul_comp_inv_smul (hφ k).1.2 (hφ k).1.locallyIntegrableOn hε)
    (ε * ⨍ y in triadicCube d 0, φ (unitVector k) (ε⁻¹ • y))
  have e : lemma84Corrector ε φ k = fun x => ε * φ (unitVector k) (ε⁻¹ • x) -
      ε * ⨍ y in triadicCube d 0, φ (unitVector k) (ε⁻¹ • y) := by
    funext x
    simp only [lemma84Corrector, cubeNormalizedCorrector]
    ring
  rw [e]
  exact h1

/-- **The product rule on a slice**: for `ψ` `C¹` in `U × J`, `t ∈ J` and `f ∈ H¹_loc(ℝ^d)`,
`∇(ψ(·, t) f) = ψ(·, t) ∇f + f ∇ₓψ(·, t)` weakly in `U`. -/
private theorem hasWeakGradient_slice_mul_l84 {U : Set (Vec d)} (hU : IsOpen U) {J : Set ℝ}
    (hJ : IsOpen J) {ψ : Vec d × ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ (U ×ˢ J)) {t : ℝ} (ht : t ∈ J)
    {f : Vec d → ℝ} {g : Vec d → Vec d} (hf : HasWeakGradient Set.univ f g) :
    HasWeakGradient U (fun x => ψ (x, t) * f x)
      (fun x => ψ (x, t) • g x + f x • PDE.parSpaceGrad ψ (x, t)) := by
  have hO : IsOpen (U ×ˢ J) := hU.prod hJ
  have hsl : ContDiffOn ℝ 1 (fun y => ψ (y, t)) U :=
    hψ.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun y hy => ⟨hy, ht⟩)
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ ψ (x, t) := fun x hx =>
    (hψ.contDiffAt (hO.mem_nhds ⟨hx, ht⟩)).differentiableAt one_ne_zero
  have hgrad : ∀ i : Fin d, ContinuousOn (fun x => PDE.parSpaceGrad ψ (x, t) i) U := by
    intro i
    have h1 : ContinuousOn (fun z => fderiv ℝ ψ z (PDE.basisVec i, (0 : ℝ))) (U ×ˢ J) :=
      (hψ.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
    exact h1.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => ⟨hy, ht⟩)
  intro i
  refine ⟨((hf i).1.mono_set (subset_univ U)).continuousOn_mul hsl.continuousOn
    hU.isLocallyClosed, ?_, fun χ hχ => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (((hf i).2.1.mono_set (subset_univ U)).continuousOn_mul hsl.continuousOn
      hU.isLocallyClosed).add (((hf i).1.mono_set (subset_univ U)).mul_continuousOn (hgrad i)
      hU.isLocallyClosed)
  · have hχ1 : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
    set θ : Vec d → ℝ := fun x => ψ (x, t) * χ x with hθdef
    have hθ : ContDiff ℝ 1 θ := contDiff_mul_of_contDiffOn_l84 hU hsl hχ1 hχ.2.2
    have hθc : HasCompactSupport θ := hχ.2.1.mul_left
    have hχ0 : ∀ x ∉ U, χ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hχ.2.2 h)
    have hdθ : ∀ x, coordinateDerivative i θ x =
        ψ (x, t) * coordinateDerivative i χ x + χ x * PDE.parSpaceGrad ψ (x, t) i := by
      intro x
      have h := fderiv_mul_apply_l84 hU hsl hχ1 hχ.2.2 x (unitVector i)
      simp only [coordinateDerivative, hθdef]
      rw [h]
      by_cases hx : x ∈ U
      · rw [← coordinateDerivative_slice_l84 (hdiff x hx) i]
        rfl
      · rw [hχ0 x hx]
        ring
    have hW := integral_mul_coordinateDerivative_l84 hf i hθ hθc
    have hc1 : Continuous fun x => PDE.parSpaceGrad ψ (x, t) i * χ x :=
      continuous_mul_of_continuousOn_l84 hU (hgrad i) hχ1.continuous hχ.2.2
    have hcs1 : HasCompactSupport fun x => PDE.parSpaceGrad ψ (x, t) i * χ x := hχ.2.1.mul_left
    have hfl : LocallyIntegrable f volume := locallyIntegrableOn_univ.1 (hf i).1
    have hI1 : Integrable (fun x => f x * coordinateDerivative i θ x) volume := by
      refine integrable_mul_continuous_l84 hfl ?_ ?_
      · exact (hθ.continuous_fderiv one_ne_zero).clm_apply continuous_const
      · exact hθc.fderiv_apply (𝕜 := ℝ) _
    have hI2 : Integrable (fun x => f x * (PDE.parSpaceGrad ψ (x, t) i * χ x)) volume :=
      integrable_mul_continuous_l84 hfl hc1 hcs1
    have hL : ∫ x in U, ψ (x, t) * f x * coordinateDerivative i χ x =
        ∫ x, ψ (x, t) * f x * coordinateDerivative i χ x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : coordinateDerivative i χ x = 0 := by
        simp only [coordinateDerivative]
        rw [fderiv_of_notMem_tsupport ℝ fun h => hx (hχ.2.2 h)]
        rfl
      rw [this, mul_zero]
    have hR : ∫ x in U, (ψ (x, t) • g x + f x • PDE.parSpaceGrad ψ (x, t)) i * χ x =
        ∫ x, (ψ (x, t) • g x + f x • PDE.parSpaceGrad ψ (x, t)) i * χ x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [hχ0 x hx, mul_zero]
    rw [hL, hR]
    have e1 : (fun x => ψ (x, t) * f x * coordinateDerivative i χ x) =
        fun x => f x * coordinateDerivative i θ x - f x * (PDE.parSpaceGrad ψ (x, t) i * χ x) := by
      funext x
      rw [hdθ x]
      ring
    have e2 : (fun x => (ψ (x, t) • g x + f x • PDE.parSpaceGrad ψ (x, t)) i * χ x) =
        fun x => g x i * θ x + f x * (PDE.parSpaceGrad ψ (x, t) i * χ x) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hθdef]
      ring
    have hI3 : Integrable (fun x => g x i * θ x) volume :=
      integrable_mul_continuous_l84 (locallyIntegrableOn_univ.1 (hf i).2.1) hθ.continuous hθc
    rw [e1, e2, integral_sub hI1 hI2, integral_add hI3 hI2, hW]
    ring

/-! ## Slices -/

private theorem volume_restrict_prod_l84 (U : Set (Vec d)) (I : Set ℝ) :
    volume.restrict (U ×ˢ I) = (volume.restrict U).prod (volume.restrict I) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

/-- Slices of an almost-everywhere statement on `U × I` hold for almost every time. -/
private theorem ae_ae_slice_l84 {U : Set (Vec d)} {I : Set ℝ} {p : Vec d × ℝ → Prop}
    (h : ∀ᵐ z ∂(volume.restrict (U ×ˢ I)), p z) :
    ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict U), p (x, t) := by
  rw [volume_restrict_prod_l84] at h
  have h2 : ∀ᵐ w ∂((volume.restrict I).prod (volume.restrict U)), p w.swap :=
    (Measure.measurePreserving_swap (μ := volume.restrict I)
      (ν := volume.restrict U)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h2

/-- Almost every slice to almost everywhere on `U × I`. -/
private theorem ae_of_ae_slice_l84 {U : Set (Vec d)} {I : Set ℝ} {f g : Vec d × ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (U ×ˢ I)))
    (hg : AEStronglyMeasurable g (volume.restrict (U ×ˢ I)))
    (h : ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict U), f (x, t) = g (x, t)) :
    ∀ᵐ z ∂(volume.restrict (U ×ˢ I)), f z = g z := by
  obtain ⟨f', hf'm, hff'⟩ := hf
  obtain ⟨g', hg'm, hgg'⟩ := hg
  have hm : MeasurableSet {z : Vec d × ℝ | f' z = g' z} :=
    measurableSet_eq_fun hf'm.measurable hg'm.measurable
  have h1 := ae_ae_slice_l84 hff'
  have h2 := ae_ae_slice_l84 hgg'
  have h3 : ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict U), f' (x, t) = g' (x, t) := by
    filter_upwards [h, h1, h2] with t ht ht1 ht2
    filter_upwards [ht, ht1, ht2] with x hx hx1 hx2
    rw [← hx1, ← hx2, hx]
  have h4 : ∀ᵐ z ∂(volume.restrict (U ×ˢ I)), f' z = g' z := by
    rw [volume_restrict_prod_l84, Measure.ae_prod_iff_ae_ae hm]
    exact (Measure.ae_ae_comm (p := fun x t => f' (x, t) = g' (x, t)) hm).2 h3
  filter_upwards [h4, hff', hgg'] with z hz hz1 hz2
  rw [hz1, hz2, hz]

/-- The slices of a function of `L²(U × I)` are locally integrable in `U` at almost every time. -/
private theorem ae_locallyIntegrableOn_slice_l84 {U : Set (Vec d)} (hU : IsOpen U) {I : Set ℝ}
    {G : Vec d × ℝ → ℝ} (hG : MemLp G 2 (volume.restrict (U ×ˢ I))) :
    ∀ᵐ t ∂(volume.restrict I), LocallyIntegrableOn (fun x => G (x, t)) U volume := by
  obtain ⟨G', hG'm, hGG'⟩ := hG.aestronglyMeasurable
  have hG' : MemLp G' 2 (volume.restrict (U ×ˢ I)) := hG.ae_eq hGG'
  have hsq : Integrable (fun z => G' z ^ 2) ((volume.restrict U).prod (volume.restrict I)) := by
    rw [← volume_restrict_prod_l84]
    exact (memLp_two_iff_integrable_sq hG'.aestronglyMeasurable).1 hG'
  filter_upwards [hsq.prod_left_ae, ae_ae_slice_l84 hGG'] with t ht ht2
  have hsm : AEStronglyMeasurable (fun x => G' (x, t)) (volume.restrict U) :=
    (hG'm.comp_measurable measurable_prodMk_right).aestronglyMeasurable
  have hL2 : MemLp (fun x => G (x, t)) 2 (volume.restrict U) :=
    ((memLp_two_iff_integrable_sq hsm).2 ht).ae_eq (ht2.mono fun x hx => hx.symm)
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact ((hL2.mono_measure (Measure.restrict_mono hKU le_rfl)).integrable one_le_two)

/-- The slices of a function of `H¹_par` at times of `I` are locally integrable in `U`. -/
private theorem locallyIntegrableOn_slice_l84 {U : Set (Vec d)} (hU : IsOpen U) {I : Set ℝ}
    (v : PDE.ParH1Function U I) {t : ℝ} (ht : t ∈ I) :
    LocallyIntegrableOn (fun x => v.toFun (x, t)) U volume := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact (v.sliceL2loc t ht K hK hKU).integrable one_le_two

/-! ## The gradient of the expansion -/

/-- `w = u + ∑_k ψ_k Φ_k` almost everywhere. -/
private theorem ae_toFun_eq_l84 {U : Set (Vec d)} {t₀ t₁ ε : ℝ} {φ : Vec d → Vec d → ℝ}
    {η : Vec d × ℝ → ℝ} {ψ : Fin d → Vec d × ℝ → ℝ} (u w : PDE.ParH1Function U (Ioo t₀ t₁))
    (hψu : ∀ k, ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), ψ k z = η z * u.grad z k)
    (hw : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) :
    ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = u.toFun z + ∑ k : Fin d, ψ k z * lemma84Corrector ε φ k z.1 := by
  filter_upwards [hw, ae_all_iff.2 hψu] with z hz hk
  rw [hz]
  simp only [parabolicTwoScaleExpansion, lemma84Corrector, hk, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The gradient of the two-scale expansion.** If `ψ_k` is `C¹` in `U × I` and equal to
`η ∂_ku` almost everywhere, and `w` equals the expansion (8.14) almost everywhere, then
`∇w = ∇u + ∑_k (ψ_k ∇φ_{e_k}(·/ε) + Φ_k ∇ψ_k)` almost everywhere in `U × I`. -/
theorem ae_grad_eq_lemma84Gradient {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    {η : Vec d × ℝ → ℝ} {ψ : Fin d → Vec d × ℝ → ℝ}
    (hψ : ∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁)) (u w : PDE.ParH1Function U (Ioo t₀ t₁))
    (hψu : ∀ k, ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), ψ k z = η z * u.grad z k)
    (hw : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z) :
    ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), w.grad z = lemma84Gradient ε φ Dφ ψ u.grad z := by
  have hw' := ae_toFun_eq_l84 u w hψu hw
  set V := U ×ˢ Ioo t₀ t₁
  have hVm : MeasurableSet V := hU.measurableSet.prod measurableSet_Ioo
  have hC := fun k => hasWeakGradient_lemma84Corrector hφ hε k
  -- the slices
  have hslice : ∀ᵐ t ∂(volume.restrict (Ioo t₀ t₁)), ∀ᵐ x ∂(volume.restrict U),
      w.grad (x, t) = lemma84Gradient ε φ Dφ ψ u.grad (x, t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, w.sliceWeakGradient, u.sliceWeakGradient,
      ae_all_iff.2 fun i => ae_locallyIntegrableOn_slice_l84 hU (w.gradMemL2 i),
      ae_all_iff.2 fun i => ae_locallyIntegrableOn_slice_l84 hU (u.gradMemL2 i),
      ae_ae_slice_l84 hw'] with t ht hwt hut hwl hul hwe
    have hwG : HasWeakGradient U (fun x => w.toFun (x, t)) (fun x => w.grad (x, t)) :=
      hasWeakGradient_of_pdeHasWeakGradientOn hwt (locallyIntegrableOn_slice_l84 hU w ht) hwl
    have huG : HasWeakGradient U (fun x => u.toFun (x, t)) (fun x => u.grad (x, t)) :=
      hasWeakGradient_of_pdeHasWeakGradientOn hut (locallyIntegrableOn_slice_l84 hU u ht) hul
    have hsum := hasWeakGradient_finset_sum_const_mul (U := U) Finset.univ (fun _ => (1 : ℝ))
      (fun k _ => hasWeakGradient_slice_mul_l84 hU isOpen_Ioo (hψ k) ht (hC k))
    have hcand := hasWeakGradient_add huG hsum
    have hcand' : HasWeakGradient U (fun x => w.toFun (x, t))
        (fun x => lemma84Gradient ε φ Dφ ψ u.grad (x, t)) := by
      refine hasWeakGradient_congr_ae hU hcand ?_ (ae_of_all _ fun x => ?_)
      · filter_upwards [hwe] with x hx
        rw [hx]
        simp only [one_mul]
      · simp only [one_smul, lemma84Gradient]
    exact hasWeakGradient_ae_eq_of_isOpen hU hwG hcand'
  -- measurability of the components
  have hmeasC : ∀ k, AEStronglyMeasurable (fun z : Vec d × ℝ => lemma84Corrector ε φ k z.1)
      (volume.restrict V) := by
    intro k
    have h1 : AEStronglyMeasurable (lemma84Corrector ε φ k) volume :=
      (locallyIntegrableOn_univ.1 (hC k k).1).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z : Vec d × ℝ => lemma84Corrector ε φ k z.1)
        ((volume : Measure (Vec d)).prod (volume : Measure ℝ)) := h1.comp_fst
    rw [← Measure.volume_eq_prod] at h2
    exact h2.restrict
  have hmeasD : ∀ k i, AEStronglyMeasurable (fun z : Vec d × ℝ => Dφ (unitVector k) (ε⁻¹ • z.1) i)
      (volume.restrict V) := by
    intro k i
    have h1 : AEStronglyMeasurable (fun x => Dφ (unitVector k) (ε⁻¹ • x) i) volume :=
      (locallyIntegrableOn_univ.1 (hC k i).2.1).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z : Vec d × ℝ => Dφ (unitVector k) (ε⁻¹ • z.1) i)
        ((volume : Measure (Vec d)).prod (volume : Measure ℝ)) := h1.comp_fst
    rw [← Measure.volume_eq_prod] at h2
    exact h2.restrict
  have hcomp : ∀ i : Fin d, ∀ᵐ z ∂(volume.restrict V),
      w.grad z i = lemma84Gradient ε φ Dφ ψ u.grad z i := by
    intro i
    refine ae_of_ae_slice_l84 (w.gradMemL2 i).aestronglyMeasurable ?_ ?_
    · have e : (fun z => lemma84Gradient ε φ Dφ ψ u.grad z i) = fun z => u.grad z i +
          ∑ k : Fin d, (ψ k z * Dφ (unitVector k) (ε⁻¹ • z.1) i +
            lemma84Corrector ε φ k z.1 * PDE.parSpaceGrad (ψ k) z i) := by
        funext z
        simp [lemma84Gradient, Finset.sum_apply]
      rw [e]
      refine (u.gradMemL2 i).aestronglyMeasurable.add (Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_)
      exact (((hψ k).continuousOn.aestronglyMeasurable hVm).mul (hmeasD k i)).add
        ((hmeasC k).mul (measurable_fderiv_apply_const ℝ (ψ k) _).aestronglyMeasurable.restrict)
    · filter_upwards [hslice] with t ht
      filter_upwards [ht] with x hx
      rw [hx]
  filter_upwards [ae_all_iff.2 hcomp] with z hz
  funext i
  exact hz i

/-! ## The weak identity -/

private theorem dot_add_left_l84 (v w x : Vec d) : dot (v + w) x = dot v x + dot w x := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem dot_sum_left_l84 {ι : Type*} (s : Finset ι) (v : ι → Vec d) (x : Vec d) :
    dot (∑ k ∈ s, v k) x = ∑ k ∈ s, dot (v k) x := by
  simp only [dot, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private theorem dot_lin_right_l84 (v x y : Vec d) (b c : ℝ) :
    dot v (fun i => b * x i + c * y i) = b * dot v x + c * dot v y := by
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The algebra of the identity, for sums over any finite set. -/
private theorem identity_algebra_l84 {ι : Type*} (s : Finset ι) (u T φ c : ℝ)
    (ψ Φ P XD XΨ : ι → ℝ) :
    -((u + ∑ k ∈ s, ψ k * Φ k) * T) + (c + ∑ k ∈ s, ψ k * XD k) =
      -(u * T) + c + ∑ k ∈ s, ((ψ k * XD k + φ * XΨ k) - Φ k * (ψ k * T + φ * P k)) +
        (∑ k ∈ s, (Φ k * P k - XΨ k)) * φ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    ring
  · intro k s hk ih
    simp only [Finset.sum_insert hk]
    linear_combination ih

/-- The field `a(·/ε)(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k` is weakly divergence free in `ℝ^d`. -/
theorem hasWeakDivergence_lemma84Flux {Λ : ℝ} {a : CoefficientField d Λ} (aBar : Mat d)
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) (k : Fin d) :
    HasWeakDivergence Set.univ (lemma84Flux a aBar ε Dφ k) (fun _ => 0) := by
  have h1 := hasWeakDivergence_const_smul (hasWeakDivergence_smul_comp_inv_smul (hφ k).2 hε) ε⁻¹
  have h2 := HasWeakDivergence.sub h1 (hasWeakDivergence_const_field (aBar.mulVec (unitVector k)))
  have e : lemma84Flux a aBar ε Dφ k = fun x => ε⁻¹ • ε • (a (ε⁻¹ • x)).mulVec
      (unitVector k + Dφ (unitVector k) (ε⁻¹ • x)) - aBar.mulVec (unitVector k) := by
    funext x
    simp only [lemma84Flux, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  rw [e]
  simpa only [mul_zero, sub_zero] using h2

/-- **The weak form of the equation of the expansion.** Let `u` solve `∂ₜu = ∇·aBar∇u` weakly in
`I × U`, `ψ_k` be `C¹` in `I × U` and equal to `η ∂_ku` almost everywhere, and `w` equal the
expansion (8.14) almost everywhere. Then `∂ₜw - ∇·(a(·/ε)∇w + F) = g` weakly in `I × U`, with
`F = lemma84Field` and `g = lemma84Source`: for every test function `ζ`,
`∫ (-w ∂ₜζ + (a(·/ε)∇w + F) · ∇ζ) = ∫ g ζ`. -/
theorem lemma84_weak_identity {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)} (hU : IsOpen U) {t₀ t₁ : ℝ}
    {η : Vec d × ℝ → ℝ} {ψ : Fin d → Vec d × ℝ → ℝ}
    (hψ : ∀ k, ContDiffOn ℝ 1 (ψ k) (U ×ˢ Ioo t₀ t₁)) (u w : PDE.ParH1Function U (Ioo t₀ t₁))
    (hu : IsParabolicFluxSolution U (Ioo t₀ t₁) u (fun z => aBar.mulVec (u.grad z)))
    (hψu : ∀ k, ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)), ψ k z = η z * u.grad z k)
    (hw : ∀ᵐ z ∂(volume.restrict (U ×ˢ Ioo t₀ t₁)),
      w.toFun z = parabolicTwoScaleExpansion ε η u.toFun u.grad φ z)
    (ζ : PDE.ParTestFunction U (interior (Ioo t₀ t₁))) :
    IntegrableOn (fun z => -(w.toFun z * PDE.parTimeDeriv ζ.toFun z) +
      dot ((a (ε⁻¹ • z.1)).mulVec (w.grad z) + lemma84Field a aBar ε φ η ψ u.grad z)
        (PDE.parSpaceGrad ζ.toFun z)) (U ×ˢ Ioo t₀ t₁) ∧
    ∫ z in U ×ˢ Ioo t₀ t₁, (-(w.toFun z * PDE.parTimeDeriv ζ.toFun z) +
      dot ((a (ε⁻¹ • z.1)).mulVec (w.grad z) + lemma84Field a aBar ε φ η ψ u.grad z)
        (PDE.parSpaceGrad ζ.toFun z)) =
      ∫ z in U ×ˢ Ioo t₀ t₁, lemma84Source a aBar ε φ Dφ ψ z * ζ.toFun z := by
  have hwe := ae_toFun_eq_l84 u w hψu hw
  have hge := ae_grad_eq_lemma84Gradient hφ hε hU hψ u w hψu hw
  have hB0 := hu ζ
  set V := U ×ˢ Ioo t₀ t₁ with hVdef
  have hVo : IsOpen V := hU.prod isOpen_Ioo
  have hsupp : tsupport ζ.toFun ⊆ V :=
    ζ.tsupport_subset.trans (subset_of_eq (by rw [interior_Ioo]))
  have hζ1 : ContDiff ℝ 1 ζ.toFun := ζ.contDiff
  set θ : Fin d → Vec d × ℝ → ℝ := fun k z => ψ k z * ζ.toFun z with hθdef
  have hθ : ∀ k, ContDiff ℝ 1 (θ k) := fun k =>
    contDiff_mul_of_contDiffOn_l84 hVo (hψ k) hζ1 hsupp
  have hθc : ∀ k, HasCompactSupport (θ k) := fun k => ζ.hasCompactSupport.mul_left
  have hdθ : ∀ k z v, fderiv ℝ (θ k) z v =
      ψ k z * fderiv ℝ ζ.toFun z v + ζ.toFun z * fderiv ℝ (ψ k) z v :=
    fun k z v => fderiv_mul_apply_l84 hVo (hψ k) hζ1 hsupp z v
  have hX := fun k => hasWeakDivergence_lemma84Flux aBar hφ hε k
  have hXl : ∀ k i, LocallyIntegrable (fun x => lemma84Flux a aBar ε Dφ k x i) volume :=
    fun k i => locallyIntegrableOn_univ.1 ((hX k).1 i)
  have hC := fun k => hasWeakGradient_lemma84Corrector hφ hε k
  have hCl : ∀ k, LocallyIntegrable (lemma84Corrector ε φ k) volume := fun k =>
    locallyIntegrableOn_univ.1 (hC k k).1
  -- derivatives of `θ_k`: continuous with compact support
  have hgθ : ∀ k i, Continuous fun z => PDE.parSpaceGrad (θ k) z i := fun k i =>
    ((hθ k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgθc : ∀ k i, HasCompactSupport fun z => PDE.parSpaceGrad (θ k) z i := fun k i =>
    (hθc k).fderiv_apply (𝕜 := ℝ) _
  have htθ : ∀ k, Continuous fun z => PDE.parTimeDeriv (θ k) z := fun k =>
    ((hθ k).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have htθc : ∀ k, HasCompactSupport fun z => PDE.parTimeDeriv (θ k) z := fun k =>
    (hθc k).fderiv_apply (𝕜 := ℝ) _
  -- the terms `B_k = X_k · ∇θ_k - Φ_k ∂ₜθ_k`
  set B : Fin d → Vec d × ℝ → ℝ := fun k z => dot (lemma84Flux a aBar ε Dφ k z.1)
    (PDE.parSpaceGrad (θ k) z) - lemma84Corrector ε φ k z.1 * PDE.parTimeDeriv (θ k) z
    with hBdef
  have hB1 : ∀ k, Integrable (fun z => dot (lemma84Flux a aBar ε Dφ k z.1)
      (PDE.parSpaceGrad (θ k) z)) volume := fun k => by
    simp only [dot]
    exact integrable_finsetSum _ fun i _ =>
      integrable_fst_mul_continuous_l84 (hXl k i) (hgθ k i) (hgθc k i)
  have hB2 : ∀ k, Integrable (fun z => lemma84Corrector ε φ k z.1 *
      PDE.parTimeDeriv (θ k) z) volume := fun k =>
    integrable_fst_mul_continuous_l84 (hCl k) (htθ k) (htθc k)
  have hBint : ∀ k, Integrable (B k) volume := fun k => (hB1 k).sub (hB2 k)
  have hBzero : ∀ k, ∫ z, B k z = 0 := by
    intro k
    have h1 : ∫ z, dot (lemma84Flux a aBar ε Dφ k z.1) (PDE.parSpaceGrad (θ k) z) = 0 := by
      have hi := hB1 k
      rw [Measure.volume_eq_prod] at hi ⊢
      rw [integral_prod_symm _ hi]
      refine integral_eq_zero_of_ae (ae_of_all _ fun t => ?_)
      have hsl : ContDiff ℝ 1 (fun y => θ k (y, t)) :=
        (hθ k).comp (contDiff_id.prodMk contDiff_const)
      have hslc : HasCompactSupport (fun y => θ k (y, t)) := by
        refine HasCompactSupport.intro ((hθc k).isCompact.image continuous_fst) fun y hy => ?_
        exact image_eq_zero_of_notMem_tsupport fun h => hy ⟨(y, t), h, rfl⟩
      have h := (hX k).integral_of_contDiff_one isOpen_univ hsl hslc (subset_univ _)
      simp only [Measure.restrict_univ, zero_mul, integral_zero, neg_zero] at h
      dsimp only [Pi.zero_apply]
      rw [← h]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      show dot _ _ = dot _ _
      congr 1
      funext i
      exact (coordinateDerivative_slice_l84 ((hθ k).differentiable one_ne_zero _) i).symm
    have h2 : ∫ z, lemma84Corrector ε φ k z.1 * PDE.parTimeDeriv (θ k) z = 0 := by
      have hi := hB2 k
      rw [Measure.volume_eq_prod] at hi ⊢
      rw [integral_prod _ hi]
      refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
      dsimp only [Pi.zero_apply]
      rw [integral_const_mul]
      have hsc : Continuous fun s => PDE.parTimeDeriv (θ k) (x, s) :=
        (htθ k).comp (continuous_const.prodMk continuous_id)
      have hscs : HasCompactSupport fun s => PDE.parTimeDeriv (θ k) (x, s) := by
        refine HasCompactSupport.intro ((htθc k).isCompact.image continuous_snd) fun s hs => ?_
        exact image_eq_zero_of_notMem_tsupport fun h => hs ⟨(x, s), h, rfl⟩
      have hs0 : HasCompactSupport fun s => θ k (x, s) := by
        refine HasCompactSupport.intro ((hθc k).isCompact.image continuous_snd) fun s hs => ?_
        exact image_eq_zero_of_notMem_tsupport fun h => hs ⟨(x, s), h, rfl⟩
      rw [integral_eq_zero_of_hasDerivAt_of_integrable
        (fun s => hasDerivAt_slice_time_l84 ((hθ k).differentiable one_ne_zero _))
        (hsc.integrable_of_hasCompactSupport hscs)
        (((hθ k).continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          hs0), mul_zero]
    simp only [hBdef]
    rw [integral_sub (hB1 k) (hB2 k), h1, h2, sub_zero]
  have hBout : ∀ k, ∀ z ∉ V, B k z = 0 := by
    intro k z hz
    have hz' : z ∉ tsupport (θ k) := fun h => hz (hsupp (tsupport_mul_subset_right h))
    have h0 : PDE.parSpaceGrad (θ k) z = 0 := by
      funext i
      simp [PDE.parSpaceGrad, fderiv_of_notMem_tsupport ℝ hz']
    have ht0 : PDE.parTimeDeriv (θ k) z = 0 := by
      simp [PDE.parTimeDeriv, fderiv_of_notMem_tsupport ℝ hz']
    simp only [hBdef, h0, ht0, mul_zero, sub_zero]
    simp [dot]
  -- the source term
  have hPc : ∀ k, ContinuousOn (fun z => PDE.parTimeDeriv (ψ k) z) V := fun k =>
    ((hψ k).continuousOn_fderiv_of_isOpen hVo le_rfl).clm_apply continuousOn_const
  have hGc : ∀ k i, ContinuousOn (fun z => PDE.parSpaceGrad (ψ k) z i) V := fun k i =>
    ((hψ k).continuousOn_fderiv_of_isOpen hVo le_rfl).clm_apply continuousOn_const
  have hgint : Integrable (fun z => lemma84Source a aBar ε φ Dφ ψ z * ζ.toFun z) volume := by
    have e : (fun z => lemma84Source a aBar ε φ Dφ ψ z * ζ.toFun z) = fun z =>
        ∑ k : Fin d, (lemma84Corrector ε φ k z.1 * (PDE.parTimeDeriv (ψ k) z * ζ.toFun z) -
          ∑ i : Fin d, lemma84Flux a aBar ε Dφ k z.1 i *
            (PDE.parSpaceGrad (ψ k) z i * ζ.toFun z)) := by
      funext z
      simp only [lemma84Source, Finset.sum_mul, dot]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sub_mul, Finset.sum_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    refine integrable_finsetSum _ fun k _ => Integrable.sub ?_ ?_
    · exact integrable_fst_mul_continuous_l84 (hCl k)
        (continuous_mul_of_continuousOn_l84 hVo (hPc k) hζ1.continuous hsupp)
        ζ.hasCompactSupport.mul_left
    · exact integrable_finsetSum _ fun i _ => integrable_fst_mul_continuous_l84 (hXl k i)
        (continuous_mul_of_continuousOn_l84 hVo (hGc k i) hζ1.continuous hsupp)
        ζ.hasCompactSupport.mul_left
  -- the pointwise identity
  have hae : (fun z => -(w.toFun z * PDE.parTimeDeriv ζ.toFun z) +
      dot ((a (ε⁻¹ • z.1)).mulVec (w.grad z) + lemma84Field a aBar ε φ η ψ u.grad z)
        (PDE.parSpaceGrad ζ.toFun z)) =ᵐ[volume.restrict V] fun z =>
      (-(u.toFun z * PDE.parTimeDeriv ζ.toFun z) + dot (aBar.mulVec (u.grad z))
        (PDE.parSpaceGrad ζ.toFun z)) + ∑ k : Fin d, B k z +
        lemma84Source a aBar ε φ Dφ ψ z * ζ.toFun z := by
    filter_upwards [hwe, hge, ae_all_iff.2 hψu] with z h1 h2 h3
    set A := a (ε⁻¹ • z.1)
    have hF : A.mulVec (lemma84Gradient ε φ Dφ ψ u.grad z) + lemma84Field a aBar ε φ η ψ u.grad z =
        aBar.mulVec (u.grad z) + ∑ k : Fin d, ψ k z • lemma84Flux a aBar ε Dφ k z.1 := by
      funext i
      have key : η z * ((A.mulVec (u.grad z)) i - (aBar.mulVec (u.grad z)) i) =
          ∑ k : Fin d, ψ k z * ((A.mulVec (unitVector k)) i - (aBar.mulVec (unitVector k)) i) := by
        rw [mulVec_eq_sum_l84 A (u.grad z), mulVec_eq_sum_l84 aBar (u.grad z)]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
          Finset.mul_sum, h3]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp only [lemma84Gradient, lemma84Field, lemma84Flux, Matrix.mulVec_add, Matrix.mulVec_sum,
        Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib]
      have hR : ∑ k : Fin d, ψ k z * ((A.mulVec (unitVector k)) i +
            (A.mulVec (Dφ (unitVector k) (ε⁻¹ • z.1))) i - (aBar.mulVec (unitVector k)) i) =
          ∑ k : Fin d, ψ k z * ((A.mulVec (unitVector k)) i - (aBar.mulVec (unitVector k)) i) +
            ∑ k : Fin d, ψ k z * (A.mulVec (Dφ (unitVector k) (ε⁻¹ • z.1))) i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hR, ← key]
      ring
    have hgθz : ∀ k, PDE.parSpaceGrad (θ k) z = fun i => ψ k z * PDE.parSpaceGrad ζ.toFun z i +
        ζ.toFun z * PDE.parSpaceGrad (ψ k) z i := fun k => by
      funext i
      exact hdθ k z _
    have htθz : ∀ k, PDE.parTimeDeriv (θ k) z = ψ k z * PDE.parTimeDeriv ζ.toFun z +
        ζ.toFun z * PDE.parTimeDeriv (ψ k) z := fun k => hdθ k z _
    simp only [hBdef]
    rw [h1, h2, hF, dot_add_left_l84, dot_sum_left_l84]
    simp only [dot_smul_left_l84, hgθz, htθz, dot_lin_right_l84, lemma84Source]
    exact identity_algebra_l84 Finset.univ _ _ _ _ _ _ _ _ _
  have hRint : IntegrableOn (fun z =>
      (-(u.toFun z * PDE.parTimeDeriv ζ.toFun z) + dot (aBar.mulVec (u.grad z))
        (PDE.parSpaceGrad ζ.toFun z)) + ∑ k : Fin d, B k z +
        lemma84Source a aBar ε φ Dφ ψ z * ζ.toFun z) V :=
    (hB0.1.add (integrable_finsetSum _ fun k _ => (hBint k).integrableOn)).add hgint.integrableOn
  refine ⟨hRint.congr hae.symm, ?_⟩
  have hB0' : IntegrableOn (fun z => -(u.toFun z * PDE.parTimeDeriv ζ.toFun z) +
      dot (aBar.mulVec (u.grad z)) (PDE.parSpaceGrad ζ.toFun z)) V := hB0.1
  have hB0z : ∫ z in V, (-(u.toFun z * PDE.parTimeDeriv ζ.toFun z) +
      dot (aBar.mulVec (u.grad z)) (PDE.parSpaceGrad ζ.toFun z)) = 0 := hB0.2
  have hS : IntegrableOn (fun z => ∑ k : Fin d, B k z) V :=
    integrable_finsetSum _ fun k _ => (hBint k).integrableOn
  have hS2 : IntegrableOn (fun z => (-(u.toFun z * PDE.parTimeDeriv ζ.toFun z) +
      dot (aBar.mulVec (u.grad z)) (PDE.parSpaceGrad ζ.toFun z)) + ∑ k : Fin d, B k z) V :=
    hB0'.add hS
  rw [integral_congr_ae hae, integral_add hS2 hgint.integrableOn, integral_add hB0' hS, hB0z,
    integral_finsetSum _ fun k _ => (hBint k).integrableOn]
  rw [Finset.sum_eq_zero fun k _ => by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hBout k), hBzero k]]
  ring

end QSH
