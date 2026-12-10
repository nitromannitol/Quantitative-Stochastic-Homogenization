import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorParabolicCaccioppoli
import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements

/-!
# The parabolic dilation `(x, t) ↦ (r x, r² t)` of energy functions and weak solutions

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, proof of Theorem 8.7 (AKM.txt 19589; the proof of Proposition 3.2, AKM.txt 5434–5457,
transposed). The proof works at the unit scale after the dilation `(x, t) ↦ (x/R, t/R²)` and
carries the homogenized solution back to the scale `R`.

Filled gap: a library tool, no printed step is replaced. The regularity library's
`rescaleParH1` maps a ball `B_r(c)` onto the unit ball only. Here, for `r > 0` and sets `U`,
`V = r⁻¹ U`, the function `v(x, t) = u(r x, r² t)` with gradient `r (∇u)(r x, r² t)` is an energy
function on `V × (t₀, t₁]` whenever `u` is one on `U × I` with `(r² t₀, r² t₁] ⊆ I`
(`dilateParH1`); a weak solution of `∂ₜu = ∇·G` goes to a weak solution of
`∂ₜv = ∇·(r G(r x, r² t))` (`isParabolicFluxSolution_dilateParH1`), and the normalized norms are
invariant (`spaceTimeMeanLpNorm_comp_cylMap`, `scalarRms_comp_cylMap`). The weak formulation on
the closed top time `(t₀, t₁]` follows from that on `(t₀, t₁)`
(`isParabolicFluxSolution_Ioc_of_Ioo`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

open PDE.Parabolic.Rescale

variable {d : ℕ}

/-! ## The maps -/

/-- The image of `r⁻¹ U` under `x ↦ r x` is `U`. -/
theorem spaceMap_zero_image_of_inv_smul {r : ℝ} (hr : 0 < r) {U V : Set (Vec d)}
    (hV : r⁻¹ • U = V) : spaceMap 0 r '' V = U := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← hV, Set.mem_inv_smul_set_iff₀ hr.ne'] at hy
    simpa [spaceMap_apply] using hy
  · intro hx
    refine ⟨r⁻¹ • x, ?_, ?_⟩
    · rw [← hV, Set.mem_inv_smul_set_iff₀ hr.ne', smul_inv_smul₀ hr.ne']
      exact hx
    · simp [spaceMap_apply, smul_inv_smul₀ hr.ne']

/-- The image of `(t₀, t₁]` under `t ↦ r² t`. -/
theorem timeMap_zero_image_Ioc {r : ℝ} (hr : 0 < r) (t₀ t₁ : ℝ) :
    timeMap 0 r '' Ioc t₀ t₁ = Ioc (r ^ 2 * t₀) (r ^ 2 * t₁) := by
  rw [timeMap_image_Ioc_eq 0 hr, zero_add, zero_add]

/-- The change of variables for `(x, t) ↦ (r x, r² t)` from `V × (t₀, t₁]` to
`U × (r² t₀, r² t₁]`. -/
theorem map_restrict_cylMap_zero {r : ℝ} (hr : 0 < r) {U V : Set (Vec d)} (hV : r⁻¹ • U = V)
    (t₀ t₁ : ℝ) :
    ((volume : Measure (Vec d × ℝ)).restrict (V ×ˢ Ioc t₀ t₁)).map (cylMap 0 r 0) =
      ENNReal.ofReal ((r ^ (d + 2))⁻¹) •
        (volume : Measure (Vec d × ℝ)).restrict (U ×ˢ Ioc (r ^ 2 * t₀) (r ^ 2 * t₁)) := by
  rw [map_restrict_cylMap 0 hr 0, cylMap_image_prod, spaceMap_zero_image_of_inv_smul hr hV,
    timeMap_zero_image_Ioc hr]

/-- A weak gradient under the dilation `x ↦ r x`. -/
theorem hasWeakGradientOn_comp_smul {r : ℝ} (hr : 0 < r) {U : Set (Vec d)} {f : Vec d → ℝ}
    {Df : Vec d → Vec d} (h : PDE.HasWeakGradientOn U f Df) :
    PDE.HasWeakGradientOn (r⁻¹ • U) (fun y => f (r • y)) (fun y => r • Df (r • y)) := by
  intro i
  have h2 := hasWeakPartialDerivOn_const_mul ((h.dilate_of_pos (inv_pos.2 hr)) i) r
  have hf : (fun y : Vec d => f (r • y)) = fun y => r * (r⁻¹ * f ((r⁻¹)⁻¹ • y)) := by
    funext y
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, inv_inv]
  have hg : (fun y : Vec d => (r • Df (r • y)) i) = fun y => r * Df ((r⁻¹)⁻¹ • y) i := by
    funext y
    rw [inv_inv]
    rfl
  rw [hf, hg]
  exact h2

/-- `L²_c` test functions under the dilation: `ψ ∈ L²_c(r⁻¹ U)` gives `ψ(r⁻¹ ·) ∈ L²_c(U)`. -/
theorem isL2c_comp_inv_smul {r : ℝ} (hr : 0 < r) {U V : Set (Vec d)} (hV : r⁻¹ • U = V)
    {ψ : Vec d → ℝ} (hψ : PDE.IsL2c V ψ) : PDE.IsL2c U (fun x => ψ (r⁻¹ • x)) := by
  obtain ⟨hL2, K, hK, hKV, hK0⟩ := hψ
  have hcomp : (fun x : Vec d => ψ (r⁻¹ • x)) ∘ spaceMap 0 r = ψ := by
    funext y
    simp [spaceMap_apply, hr.ne']
  refine ⟨?_, spaceMap 0 r '' K, hK.image (continuous_spaceMap 0 r), ?_, ?_⟩
  · refine memLp_of_comp_of_map_eq_smul (spaceMap_measurableEmbedding 0 hr)
      (ofReal_inv_pow_ne_zero hr d) ENNReal.ofReal_ne_top
      (by rw [map_restrict_spaceMap 0 hr, spaceMap_zero_image_of_inv_smul hr hV]) ?_
    rw [hcomp]
    exact hL2
  · rw [← spaceMap_zero_image_of_inv_smul hr hV]
    exact image_mono hKV
  · intro x hx
    by_contra hne
    apply hx
    refine ⟨r⁻¹ • x, ?_, ?_⟩
    · by_contra hxK
      exact hne (hK0 _ hxK)
    · simp [spaceMap_apply, hr.ne']

/-! ## The dilated energy function -/

/-- Filled gap (library tool, see the module docstring): **the parabolic dilation**
`v(x, t) = u(r x, r² t)` with spatial gradient `r (∇u)(r x, r² t)`, from `U × I` to
`r⁻¹ U × (t₀, t₁]` when `(r² t₀, r² t₁] ⊆ I`. -/
def dilateParH1 {r : ℝ} (hr : 0 < r) {U V : Set (Vec d)} (hV : r⁻¹ • U = V) {I : Set ℝ}
    {t₀ t₁ : ℝ} (hI : Ioc (r ^ 2 * t₀) (r ^ 2 * t₁) ⊆ I) (u : PDE.ParH1Function U I) :
    PDE.ParH1Function V (Ioc t₀ t₁) where
  toFun := fun z => u.toFun (cylMap 0 r 0 z)
  grad := fun z => r • u.grad (cylMap 0 r 0 z)
  memL2 := memLp_comp_of_map_eq_smul (cylMap_measurableEmbedding 0 hr 0)
    ENNReal.ofReal_ne_top (map_restrict_cylMap_zero hr hV t₀ t₁)
    (u.memL2.mono_measure (Measure.restrict_mono (prod_mono subset_rfl hI) le_rfl))
  gradMemL2 i := (memLp_comp_of_map_eq_smul (cylMap_measurableEmbedding 0 hr 0)
    ENNReal.ofReal_ne_top (map_restrict_cylMap_zero hr hV t₀ t₁)
    ((u.gradMemL2 i).mono_measure
      (Measure.restrict_mono (prod_mono subset_rfl hI) le_rfl))).const_mul r
  sliceWeakGradient := by
    have hae : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc (r ^ 2 * t₀) (r ^ 2 * t₁))),
        PDE.HasWeakGradientOn U (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t) :=
      ae_mono (Measure.restrict_mono hI le_rfl) u.sliceWeakGradient
    have h : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioc t₀ t₁)),
        PDE.HasWeakGradientOn U (PDE.parSlice u.toFun (timeMap 0 r s))
          (PDE.parSlice u.grad (timeMap 0 r s)) :=
      ae_comp_of_map_eq_smul (timeMap_measurableEmbedding 0 hr)
        (by rw [map_restrict_timeMap 0 hr, timeMap_zero_image_Ioc hr t₀ t₁]) hae
    filter_upwards [h] with s hs
    have e1 : PDE.parSlice (fun z => u.toFun (cylMap 0 r 0 z)) s =
        fun y => PDE.parSlice u.toFun (timeMap 0 r s) (r • y) := by
      funext y; simp [PDE.parSlice, cylMap_apply, timeMap_apply]
    have e2 : PDE.parSlice (fun z => r • u.grad (cylMap 0 r 0 z)) s =
        fun y => r • PDE.parSlice u.grad (timeMap 0 r s) (r • y) := by
      funext y; simp [PDE.parSlice, cylMap_apply, timeMap_apply]
    rw [e1, e2, ← hV]
    exact hasWeakGradientOn_comp_smul hr hs
  sliceL2loc t ht K hK hKV := by
    have htI : timeMap 0 r t ∈ I := by
      apply hI
      rw [← timeMap_zero_image_Ioc hr]
      exact mem_image_of_mem _ ht
    have hsub : spaceMap 0 r '' K ⊆ U := by
      rw [← spaceMap_zero_image_of_inv_smul hr hV]
      exact image_mono hKV
    exact memLp_comp_of_map_eq_smul (spaceMap_measurableEmbedding 0 hr)
      ENNReal.ofReal_ne_top (map_restrict_spaceMap 0 hr K)
      (u.sliceL2loc _ htI _ (hK.image (continuous_spaceMap 0 r)) hsub)
  weakCont ψ hψ := by
    have h := u.weakCont _ (isL2c_comp_inv_smul hr hV hψ)
    have hmaps : MapsTo (timeMap 0 r) (Ioc t₀ t₁) I := by
      intro t ht
      apply hI
      rw [← timeMap_zero_image_Ioc hr]
      exact mem_image_of_mem _ ht
    have hc := (h.comp (continuous_timeMap 0 r).continuousOn hmaps).const_smul
      (ENNReal.ofReal ((r ^ d)⁻¹)).toReal
    refine hc.congr fun s _ => ?_
    have hmap : ((volume : Measure (Vec d)).restrict V).map (spaceMap 0 r) =
        ENNReal.ofReal ((r ^ d)⁻¹) • (volume : Measure (Vec d)).restrict U := by
      rw [map_restrict_spaceMap 0 hr, spaceMap_zero_image_of_inv_smul hr hV]
    have key := integral_comp_of_map_eq_smul (spaceMap_measurableEmbedding 0 hr) hmap
      (fun y => u.toFun (y, timeMap 0 r s) * ψ (r⁻¹ • y))
    have hpt : ∀ x : Vec d, u.toFun (spaceMap 0 r x, timeMap 0 r s) *
        ψ (r⁻¹ • spaceMap 0 r x) = u.toFun (spaceMap 0 r x, timeMap 0 r s) * ψ x := by
      intro x
      simp [spaceMap_apply, hr.ne']
    simp only [hpt] at key
    exact key

theorem dilateParH1_toFun {r : ℝ} (hr : 0 < r) {U V : Set (Vec d)} (hV : r⁻¹ • U = V)
    {I : Set ℝ} {t₀ t₁ : ℝ} (hI : Ioc (r ^ 2 * t₀) (r ^ 2 * t₁) ⊆ I)
    (u : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    (dilateParH1 hr hV hI u).toFun z = u.toFun (cylMap 0 r 0 z) := rfl

theorem dilateParH1_grad {r : ℝ} (hr : 0 < r) {U V : Set (Vec d)} (hV : r⁻¹ • U = V)
    {I : Set ℝ} {t₀ t₁ : ℝ} (hI : Ioc (r ^ 2 * t₀) (r ^ 2 * t₁) ⊆ I)
    (u : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    (dilateParH1 hr hV hI u).grad z = r • u.grad (cylMap 0 r 0 z) := rfl

/-! ## Weak solutions under the dilation -/

/-- `(r x, r² t)` inverted: `cylInv 0 r 0 ∘ cylMap 0 r 0 = id`. -/
theorem cylInv_cylMap_zero {r : ℝ} (hr : 0 < r) (z : Vec d × ℝ) :
    cylInv 0 r 0 (cylMap 0 r 0 z) = z :=
  (cylHomeo (0 : Vec d) hr 0).injective (cylMap_cylInv 0 hr 0 (cylMap 0 r 0 z))

/-- The support of a pulled-back test function. -/
theorem tsupport_comp_cylInv_zero_subset {r : ℝ} (hr : 0 < r) {U V : Set (Vec d)}
    (hV : r⁻¹ • U = V) {t₀ t₁ : ℝ}
    (φ : PDE.ParTestFunction V (interior (Ioc t₀ t₁))) :
    tsupport (φ.toFun ∘ cylInv 0 r 0) ⊆ U ×ˢ Ioo (r ^ 2 * t₀) (r ^ 2 * t₁) := by
  have : φ.toFun ∘ cylInv 0 r 0 = φ.toFun ∘ ⇑(cylHomeo (0 : Vec d) hr 0).symm := by
    funext w; simp [cylHomeo_symm_apply]
  rw [this, tsupport_comp_eq_preimage]
  intro w hw
  have hz := φ.tsupport_subset hw
  set z := (cylHomeo (0 : Vec d) hr 0).symm w with hzdef
  have hwz : w = cylMap 0 r 0 z := by
    rw [← cylHomeo_apply 0 hr 0, hzdef, Homeomorph.apply_symm_apply]
  obtain ⟨hz1, hz2⟩ := hz
  rw [interior_Ioc] at hz2
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  rw [hwz, cylMap_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hV, Set.mem_inv_smul_set_iff₀ hr.ne'] at hz1
    simpa using hz1
  · simp only [zero_add]
    exact mul_lt_mul_of_pos_left hz2.1 hr2
  · simp only [zero_add]
    exact mul_lt_mul_of_pos_left hz2.2 hr2

/-- Pull a test function on `r⁻¹ U × (t₀, t₁)` back to `U × interior I`. -/
def pullbackTestZero {r : ℝ} (hr : 0 < r) {U V : Set (Vec d)} (hV : r⁻¹ • U = V) {I : Set ℝ}
    {t₀ t₁ : ℝ} (hI : Ioc (r ^ 2 * t₀) (r ^ 2 * t₁) ⊆ I)
    (φ : PDE.ParTestFunction V (interior (Ioc t₀ t₁))) :
    PDE.ParTestFunction U (interior I) where
  toFun := φ.toFun ∘ cylInv 0 r 0
  contDiff := φ.contDiff.comp (contDiff_cylInv 0 r 0)
  hasCompactSupport := by
    have : φ.toFun ∘ cylInv 0 r 0 = φ.toFun ∘ ⇑(cylHomeo (0 : Vec d) hr 0).symm := by
      funext w; simp [cylHomeo_symm_apply]
    rw [this]
    exact φ.hasCompactSupport.comp_homeomorph _
  tsupport_subset := by
    intro w hw
    obtain ⟨h1, h2⟩ := tsupport_comp_cylInv_zero_subset hr hV φ hw
    refine ⟨h1, ?_⟩
    have hIoo : Ioo (r ^ 2 * t₀) (r ^ 2 * t₁) ⊆ interior I :=
      isOpen_Ioo.subset_interior_iff.2 (fun t ht => hI ⟨ht.1, ht.2.le⟩)
    exact hIoo h2

/-- Filled gap (library tool, see the module docstring): **weak solutions under the parabolic
dilation**: if `∂ₜu = ∇·G` weakly in `U × I`, then
`v(x, t) = u(r x, r² t)` solves `∂ₜv = ∇·(r G(r x, r² t))` weakly in `r⁻¹ U × (t₀, t₁]`. -/
theorem isParabolicFluxSolution_dilateParH1 {r : ℝ} (hr : 0 < r) {U V : Set (Vec d)}
    (hV : r⁻¹ • U = V) (hU : MeasurableSet U) {I : Set ℝ} (hIm : MeasurableSet I) {t₀ t₁ : ℝ}
    (hI : Ioc (r ^ 2 * t₀) (r ^ 2 * t₁) ⊆ I) {u : PDE.ParH1Function U I}
    {G : Vec d × ℝ → Vec d} (hu : IsParabolicFluxSolution U I u G) :
    IsParabolicFluxSolution V (Ioc t₀ t₁) (dilateParH1 hr hV hI u)
      (fun z => r • G (cylMap 0 r 0 z)) := by
  intro φ
  set φ' := pullbackTestZero hr hV hI φ with hφ'
  have hcomp : φ'.toFun ∘ cylMap 0 r 0 = φ.toFun := by
    funext z
    simp [hφ', pullbackTestZero, cylInv_cylMap_zero hr z]
  obtain ⟨hint, hzero⟩ := hu φ'
  set g : Vec d × ℝ → ℝ := fun w => -(u.toFun w * PDE.parTimeDeriv φ'.toFun w) +
      dot (G w) (PDE.parSpaceGrad φ'.toFun w) with hg
  have hsub : U ×ˢ Ioc (r ^ 2 * t₀) (r ^ 2 * t₁) ⊆ U ×ˢ I := prod_mono subset_rfl hI
  have hvanish : ∀ w ∈ (U ×ˢ I) \ (U ×ˢ Ioc (r ^ 2 * t₀) (r ^ 2 * t₁)), g w = 0 := by
    intro w hw
    have hns : w ∉ tsupport φ'.toFun := fun hmem => by
      have h := tsupport_comp_cylInv_zero_subset hr hV φ hmem
      exact hw.2 ⟨h.1, h.2.1, h.2.2.le⟩
    have h0 : fderiv ℝ φ'.toFun w = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hns
    simp [hg, PDE.parTimeDeriv, PDE.parSpaceGrad, h0, dot]
  have hint0 : IntegrableOn g (U ×ˢ Ioc (r ^ 2 * t₀) (r ^ 2 * t₁)) := hint.mono_set hsub
  have hzero0 : ∫ w in U ×ˢ Ioc (r ^ 2 * t₀) (r ^ 2 * t₁), g w = 0 := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hU.prod hIm) hsub hvanish]
    exact hzero
  have hkey : ∀ (f w : Vec d) (U T : ℝ),
      -(U * (r ^ 2 * T)) + dot (r • f) (r • w) = r ^ 2 * (-(U * T) + dot f w) := by
    intro f w U T
    have h1 : dot (r • f) (r • w) = r ^ 2 * dot f w := by
      unfold dot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    ring
  have hpt : ∀ z : Vec d × ℝ,
      -((dilateParH1 hr hV hI u).toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot (r • G (cylMap 0 r 0 z)) (PDE.parSpaceGrad φ.toFun z) =
      r ^ 2 * g (cylMap 0 r 0 z) := by
    intro z
    rw [← hcomp, parTimeDeriv_comp_cylMap 0 r 0 φ'.contDiff z,
      parSpaceGrad_comp_cylMap 0 r 0 φ'.contDiff z]
    exact hkey (G (cylMap 0 r 0 z)) (PDE.parSpaceGrad φ'.toFun (cylMap 0 r 0 z))
      (u.toFun (cylMap 0 r 0 z)) (PDE.parTimeDeriv φ'.toFun (cylMap 0 r 0 z))
  have hF := cylMap_measurableEmbedding (0 : Vec d) hr 0
  have hmap := map_restrict_cylMap_zero hr hV t₀ t₁
  have hVm : MeasurableSet V := by
    rw [← hV]; exact hU.const_smul₀ r⁻¹
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.congr_fun
      ((integrable_comp_of_map_eq_smul hF ENNReal.ofReal_ne_top hmap hint0).const_mul (r ^ 2))
      (fun z _ => (hpt z).symm) (hVm.prod measurableSet_Ioc)
  · refine (integral_congr_ae (Eventually.of_forall hpt)).trans ?_
    rw [integral_const_mul, integral_comp_of_map_eq_smul hF hmap g, hzero0]
    simp

/-- Filled gap (library tool, see the module docstring): **the top time.** A weak solution of
`∂ₜw = ∇·G` on `U × (t₀, t₁)` is one on `U × (t₀, t₁]` for every energy function that agrees with
it off the slice `t = t₁` (the test functions are supported in `U × (t₀, t₁)`). -/
theorem isParabolicFluxSolution_Ioc_of_Ioo {U : Set (Vec d)} (hU : MeasurableSet U)
    {t₀ t₁ : ℝ} {w : PDE.ParH1Function U (Ioo t₀ t₁)} {w' : PDE.ParH1Function U (Ioc t₀ t₁)}
    (hw' : ∀ z : Vec d × ℝ, z.2 ≠ t₁ → w'.toFun z = w.toFun z) {G : Vec d × ℝ → Vec d}
    (hw : IsParabolicFluxSolution U (Ioo t₀ t₁) w G) :
    IsParabolicFluxSolution U (Ioc t₀ t₁) w' G := by
  intro φ
  let φ₀ : PDE.ParTestFunction U (interior (Ioo t₀ t₁)) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, by
      rw [interior_Ioo]; simpa [interior_Ioc] using φ.tsupport_subset⟩
  obtain ⟨hint, hzero⟩ := hw φ₀
  have hμt : (volume : Measure ℝ).restrict (Ioc t₀ t₁) = volume.restrict (Ioo t₀ t₁) :=
    (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
  have hμ : (volume : Measure (Vec d × ℝ)).restrict (U ×ˢ Ioc t₀ t₁) =
      volume.restrict (U ×ˢ Ioo t₀ t₁) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict, hμt]
  have hcongr : EqOn (fun z => -(w'.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot (G z) (PDE.parSpaceGrad φ.toFun z))
      (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot (G z) (PDE.parSpaceGrad φ.toFun z)) (U ×ˢ Ioo t₀ t₁) := fun z hz => by
    simp only [hw' z (ne_of_lt hz.2.2)]
  have hm : MeasurableSet (U ×ˢ Ioo t₀ t₁) := hU.prod measurableSet_Ioo
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, hμ]
    exact (integrableOn_congr_fun hcongr hm).2 hint
  · rw [hμ]
    exact (setIntegral_congr_fun hm hcongr).trans hzero

/-! ## Normalized norms under the dilation -/

/-- The normalized measure on `S` is carried to the normalized measure on its image. -/
theorem map_normalized_restrict_cylMap {r : ℝ} (hr : 0 < r) (S : Set (Vec d × ℝ)) :
    ((volume S)⁻¹ • (volume : Measure (Vec d × ℝ)).restrict S).map (cylMap 0 r 0) =
      (volume (cylMap 0 r 0 '' S))⁻¹ • (volume : Measure (Vec d × ℝ)).restrict
        (cylMap 0 r 0 '' S) := by
  have hF := cylMap_measurableEmbedding (0 : Vec d) hr 0
  have hmap := map_restrict_cylMap (0 : Vec d) hr 0 S
  set c : ℝ≥0∞ := ENNReal.ofReal ((r ^ (d + 2))⁻¹) with hc
  have hc0 : c ≠ 0 := ofReal_inv_pow_ne_zero hr (d + 2)
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvol : volume S = c * volume (cylMap 0 r 0 '' S) := by
    have h := congrArg (fun μ : Measure (Vec d × ℝ) => μ univ) hmap
    simp only [Measure.map_apply hF.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at h
    exact h
  rw [Measure.map_smul, hmap, smul_smul, hvol, ENNReal.mul_inv (Or.inl hc0) (Or.inl hct),
    mul_right_comm, ENNReal.inv_mul_cancel hc0 hct, one_mul]
  exact hF.measurable.aemeasurable

/-- The normalized `L^p` norm is invariant under the parabolic dilation. -/
theorem spaceTimeMeanLpNorm_comp_cylMap {E : Type*} [NormedAddCommGroup E] {r : ℝ} (hr : 0 < r)
    (S : Set (Vec d × ℝ)) (p : ℝ≥0∞) (g : Vec d × ℝ → E) :
    spaceTimeMeanLpNorm S p (fun z => g (cylMap 0 r 0 z)) =
      spaceTimeMeanLpNorm (cylMap 0 r 0 '' S) p g := by
  show eLpNorm (g ∘ cylMap 0 r 0) p ((volume S)⁻¹ • volume.restrict S) =
    eLpNorm g p ((volume (cylMap 0 r 0 '' S))⁻¹ • volume.restrict (cylMap 0 r 0 '' S))
  rw [← (cylMap_measurableEmbedding (0 : Vec d) hr 0).eLpNorm_map_measure,
    map_normalized_restrict_cylMap hr S]

/-- The normalized `L²` norm is invariant under the parabolic dilation. -/
theorem scalarRms_comp_cylMap {r : ℝ} (hr : 0 < r) (S : Set (Vec d × ℝ))
    (g : Vec d × ℝ → ℝ) :
    scalarRms volume S (fun z => g (cylMap 0 r 0 z)) =
      scalarRms volume (cylMap 0 r 0 '' S) g := by
  unfold scalarRms
  congr 1
  simp only [MeasureTheory.average, Measure.restrict_apply_univ]
  rw [← map_normalized_restrict_cylMap hr S,
    (cylMap_measurableEmbedding (0 : Vec d) hr 0).integral_map]

end QSH
