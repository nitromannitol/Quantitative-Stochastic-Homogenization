import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersLocal
import QuantitativeStochasticHomogenization.Ch08.Sec01.CaccioppoliEnergy
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers
import QuantitativeStochasticHomogenization.Ch04.Sec04.CoordinateMinimizerCoercivity
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Approx
import EllipticRegularity.Parabolic.Rescale.Affine
import EllipticRegularity.Parabolic.NashLower.Restrict

/-!
# The energy inequality of Lemma 8.1 on the cylinders `Q_{2r}(x, t)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.1, Lemma 8.1, used inside a larger cylinder: for a weak solution of
`∂ₜu - ∇·(a∇u) = ∇·F` in `U × I` with `Q_{2r}(x, t) = B_{2r}(x) × (t - 4r², t] ⊆ U × I`, every
constant `c` and every `s ∈ (t - r², t]`,
`∫_{B_r(x)} (u(s) - c)² + ∫_{t-r²}^s ∫_{B_r(x)} |∇u|² ≤ C r⁻² ∫_{Q_{2r}(x,t)} (u - c)² + C ∫_{Q_{2r}(x,t)} |F|²`
with `C(d, Λ)`.

The library form of Lemma 8.1 (`parabolicCaccioppoli_energy`) is stated on the centred cylinders
`Q_{2r}`. Filled gap (a library lemma, no printed step is replaced): the solution is restricted to
`B_{2r}(x) × I`, carried to the unit cylinder by the parabolic map
`Φ(y, τ) = (x + 2r y, t + 4r² τ)` (`rescaleParH1` of the regularity library, with the coefficient
field `y ↦ a(x + 2r y)` and the right side `2r F ∘ Φ`), the constant is subtracted
(`subConstParH1`), Lemma 8.1 is applied at radius `1/2`, the `H⁻¹` norm of the right side is
bounded by its `L²` norm (`negativeSobolevOneNorm_two_zero_le`), and the integrals are carried
back by the change of variables `Φ`.

`parabolicCaccioppoli_energy_cylinderIoc` is the same inequality on `B_r(x) × (t₁, t₂]` with
`r² ≤ t₂ - t₁ ≤ 2r²` and right side on `B_{2r}(x) × (t₁ - 3r², t₂]`: the form for the cylinders
`C_ρ(z) ∩ {t ≤ 0}`, closed at the top, from two backward cylinders.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

open PDE.Parabolic.Rescale

variable {d : ℕ}

/-! ## Changes of variables and restrictions -/

/-- The coefficient field `y ↦ a(x + ρ y)`. -/
def dilateCoefficientField {Λ : ℝ} (x : Vec d) {ρ : ℝ} (hρ : 0 < ρ)
    (a : CoefficientField d Λ) : CoefficientField d Λ where
  field := fun y => a.field (x + ρ • y)
  locally_integrable := fun i j => by
    have hmap : Measure.map ⇑((Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft x))
        (volume : Measure (Vec d)) = ENNReal.ofReal ((ρ ^ d)⁻¹) • volume :=
      map_spaceMap_volume x hρ
    have hf : LocallyIntegrable (fun y => a.field y i j)
        (Measure.map ⇑((Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft x))
          (volume : Measure (Vec d))) := by
      rw [hmap]
      refine locallyIntegrable_iff.2 fun K hK => ?_
      rw [IntegrableOn, Measure.restrict_smul]
      exact ((a.locally_integrable i j).integrableOn_isCompact hK).smul_measure
        ENNReal.ofReal_ne_top
    exact (locallyIntegrable_map_homeomorph _).1 hf
  symmetric := fun y => a.symmetric (x + ρ • y)
  elliptic := fun y ξ => a.elliptic (x + ρ • y) ξ

/-- A weak solution of `∂ₜu = ∇·G` restricts to every sub-cylinder `V × J ⊆ U × I`. -/
theorem isParabolicFluxSolution_restrict {U V : Set (Vec d)} {I J : Set ℝ} (hVU : V ⊆ U)
    (hJI : J ⊆ I) {u : PDE.ParH1Function U I} {G : Vec d × ℝ → Vec d}
    (hu : IsParabolicFluxSolution U I u G) :
    IsParabolicFluxSolution V J (PDE.Parabolic.NashLower.restrictParH1 hVU hJI u) G := by
  intro φ
  let φ' : PDE.ParTestFunction U (interior I) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport,
      φ.tsupport_subset.trans (prod_mono hVU (interior_mono hJI))⟩
  obtain ⟨hint, hzero⟩ := hu φ'
  have hsub : V ×ˢ J ⊆ U ×ˢ I := prod_mono hVU hJI
  refine ⟨hint.mono_set hsub, ?_⟩
  have hKm : MeasurableSet (tsupport φ.toFun) := (isClosed_tsupport _).measurableSet
  have hKS : tsupport φ.toFun ⊆ V ×ˢ J :=
    φ.tsupport_subset.trans (prod_mono subset_rfl interior_subset)
  have heq := PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off'
    (μ := (volume : Measure (Vec d × ℝ))) hsub hKm hKS
    (F := fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot (G z) (PDE.parSpaceGrad φ.toFun z))
    (fun z hz => by
      have h0 : fderiv ℝ φ.toFun z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
      simp [PDE.parTimeDeriv, PDE.parSpaceGrad, h0, dot])
  exact heq.trans hzero

/-- **Parabolic rescaling of a weak solution of (8.6)**: if `u` solves `∂ₜu - ∇·(a∇u) = ∇·F` in
`B_ρ(x) × I` with `(t - ρ², t] ⊆ I`, then `u ∘ Φ`, `Φ(y, τ) = (x + ρ y, t + ρ² τ)`, solves
`∂ₜv - ∇·(a(x + ρ ·)∇v) = ∇·(ρ F ∘ Φ)` in `B_1 × (-1, 0]`. -/
theorem isParabolicSolution_rescale {Λ : ℝ} (a : CoefficientField d Λ) (x : Vec d) {ρ : ℝ}
    (hρ : 0 < ρ) (t : ℝ) {I : Set ℝ} (hIm : MeasurableSet I) (hI : Ioc (t - ρ ^ 2) t ⊆ I)
    (u : PDE.ParH1Function (PDE.euclideanBall x ρ) I) (F : Vec d × ℝ → Vec d)
    (hu : IsParabolicSolution a (PDE.euclideanBall x ρ) I u F) :
    IsParabolicSolution (dilateCoefficientField x hρ a) (PDE.euclideanBall 0 1) (Ioc (-1) 0)
      (rescaleParH1 x hρ t hI u) (fun z => ρ • F (cylMap x ρ t z)) := by
  intro φ
  set φ' := pullbackTest x hρ t hI φ with hφ'
  have hcomp : φ'.toFun ∘ cylMap x ρ t = φ.toFun := pullbackTest_comp_cylMap x hρ t hI φ
  obtain ⟨hint, hzero⟩ := hu φ'
  set g : Vec d × ℝ → ℝ := fun w => -(u.toFun w * PDE.parTimeDeriv φ'.toFun w) +
      dot ((a w.1).mulVec (u.grad w) + F w) (PDE.parSpaceGrad φ'.toFun w) with hg
  have hBm : MeasurableSet (PDE.euclideanBall x ρ) :=
    (PDE.isOpen_euclideanBall x ρ).measurableSet
  have hsub : PDE.euclideanBall x ρ ×ˢ Ioc (t - ρ ^ 2) t ⊆ PDE.euclideanBall x ρ ×ˢ I :=
    prod_mono subset_rfl hI
  have hvanish : ∀ w ∈ (PDE.euclideanBall x ρ ×ˢ I) \
      (PDE.euclideanBall x ρ ×ˢ Ioc (t - ρ ^ 2) t), g w = 0 := by
    intro w hw
    have hns : w ∉ tsupport φ'.toFun := fun hmem =>
      hw.2 (tsupport_pullbackTest_subset x hρ t hI φ hmem)
    have h0 : fderiv ℝ φ'.toFun w = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hns
    simp [hg, PDE.parTimeDeriv, PDE.parSpaceGrad, h0, dot]
  have hint0 : IntegrableOn g (PDE.euclideanBall x ρ ×ˢ Ioc (t - ρ ^ 2) t) := hint.mono_set hsub
  have hzero0 : ∫ w in PDE.euclideanBall x ρ ×ˢ Ioc (t - ρ ^ 2) t, g w = 0 := by
    rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hBm.prod hIm) hsub hvanish]
    exact hzero
  have hkey : ∀ (A : Mat d) (v f w : Vec d) (U T : ℝ),
      -(U * (ρ ^ 2 * T)) + dot (A.mulVec (ρ • v) + ρ • f) (ρ • w) =
        ρ ^ 2 * (-(U * T) + dot (A.mulVec v + f) w) := by
    intro A v f w U T
    have h1 : dot (A.mulVec (ρ • v) + ρ • f) (ρ • w) = ρ ^ 2 * dot (A.mulVec v + f) w := by
      unfold dot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    ring
  have hpt : ∀ z : Vec d × ℝ,
      -((rescaleParH1 x hρ t hI u).toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot (((dilateCoefficientField x hρ a) z.1).mulVec ((rescaleParH1 x hρ t hI u).grad z) +
          ρ • F (cylMap x ρ t z)) (PDE.parSpaceGrad φ.toFun z) =
      ρ ^ 2 * g (cylMap x ρ t z) := by
    intro z
    rw [← hcomp, parTimeDeriv_comp_cylMap x ρ t φ'.contDiff z,
      parSpaceGrad_comp_cylMap x ρ t φ'.contDiff z]
    exact hkey (a (cylMap x ρ t z).1) (u.grad (cylMap x ρ t z)) (F (cylMap x ρ t z))
      (PDE.parSpaceGrad φ'.toFun (cylMap x ρ t z)) (u.toFun (cylMap x ρ t z))
      (PDE.parTimeDeriv φ'.toFun (cylMap x ρ t z))
  have hF := cylMap_measurableEmbedding x hρ t
  have hmap := map_restrict_unitCylinder x hρ t
  refine ⟨?_, ?_⟩
  · refine IntegrableOn.congr_fun
      ((integrable_comp_of_map_eq_smul hF ENNReal.ofReal_ne_top hmap hint0).const_mul (ρ ^ 2))
      (fun z _ => (hpt z).symm)
      ((PDE.isOpen_euclideanBall (0 : Vec d) 1).measurableSet.prod measurableSet_Ioc)
  · refine (integral_congr_ae (Eventually.of_forall hpt)).trans ?_
    rw [integral_const_mul, integral_comp_of_map_eq_smul hF hmap g, hzero0]
    simp

/-! ## Elementary identities -/

/-- `|G|²` is integrable when the coordinates of `G` are in `L²`. -/
theorem integrable_euclideanSq_of_coord {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : α → Vec d} (hG : ∀ i, MemLp (fun z => G z i) 2 μ) :
    Integrable (fun z => euclideanSq (G z)) μ := by
  have h : (fun z => euclideanSq (G z)) = fun z => ∑ i, G z i ^ 2 := by
    funext z
    unfold euclideanSq dot
    simp only [sq]
  rw [h]
  exact integrable_finsetSum _ fun i _ => (hG i).integrable_sq

/-- `‖|g|‖²_{L̲²(U)} = |U|⁻¹ ∫_U |g|²`. -/
theorem eLpMeanNormOn_two_euclideanNorm_sq {U : Set (Vec d)} {g : Vec d → Vec d}
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U)) :
    PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x)) ^ 2 =
      (volume U)⁻¹ * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (g x)) := by
  rw [eLpMeanNormOn_two_eq_lintegral (memLp_euclideanNorm_of_coord hg).aestronglyMeasurable]
  have e : (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, e, ENNReal.rpow_one]
  congr 1
  refine lintegral_congr fun x => ?_
  have hn : 0 ≤ euclideanNorm (g x) := Real.sqrt_nonneg _
  rw [Real.enorm_of_nonneg hn, ENNReal.ofReal_rpow_of_nonneg hn (by norm_num), Real.rpow_two]
  exact congrArg ENNReal.ofReal (Real.sq_sqrt (euclideanSq_nonneg _))

/-- The image of a time interval under `τ ↦ T₀ + ρ² τ`. -/
theorem timeMap_image_Ioc_eq (T₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (α β : ℝ) :
    timeMap T₀ ρ '' Ioc α β = Ioc (T₀ + ρ ^ 2 * α) (T₀ + ρ ^ 2 * β) := by
  have hr2 : 0 < ρ ^ 2 := pow_pos hρ 2
  ext w
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    rw [timeMap_apply]
    exact ⟨by nlinarith [mul_lt_mul_of_pos_left h1 hr2],
      by nlinarith [mul_le_mul_of_nonneg_left h2 hr2.le]⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(w - T₀) / ρ ^ 2, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hr2]
      linarith
    · rw [div_le_iff₀ hr2]
      linarith
    · rw [timeMap_apply, mul_div_cancel₀ _ hr2.ne']
      ring

/-- The `L²` bound of the time integral of the `H⁻¹(B_1)` norms of the slices of `G`:
`∫_{-1}^0 ‖∇·G(τ)‖²_{H̲⁻¹(B_1)} dτ ≤ |B_1|⁻¹ ∫_{B_1 × (-1, 0]} |G|²`. -/
theorem lintegral_negativeSobolevOneNorm_sq_le {G : Vec d × ℝ → Vec d}
    (hG : ∀ i, MemLp (fun z => G z i) 2
      (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0))) :
    ∫⁻ τ in Ioc (-1 : ℝ) 0, negativeSobolevOneNorm 2 (PDE.euclideanBall (0 : Vec d) 1)
        (fun _ => 0) (fun y => G (y, τ)) ^ 2 ≤
      (volume (PDE.euclideanBall (0 : Vec d) 1))⁻¹ *
        ENNReal.ofReal (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
          euclideanSq (G z)) := by
  set B := PDE.euclideanBall (0 : Vec d) 1 with hBdef
  set J := Ioc (-1 : ℝ) 0 with hJdef
  have hBm : MeasurableSet B := (PDE.isOpen_euclideanBall (0 : Vec d) 1).measurableSet
  have hpos := PDE.volume_euclideanBall_toReal_pos (0 : Vec d) one_pos
  have hV0 : volume B ≠ 0 := (ENNReal.toReal_pos_iff.1 hpos).1.ne'
  have hsl : ∀ᵐ τ ∂(volume.restrict J), ∀ i,
      MemLp (fun y => G (y, τ) i) 2 (volume.restrict B) := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [PDE.Parabolic.Energy.ae_slice_memLp hBm (hG i)] with τ hτ
    exact (memLp_indicator_iff_restrict hBm).1 hτ
  have hint := integrable_euclideanSq_of_coord hG
  have hμ : (volume.restrict B).prod (volume.restrict J) = volume.restrict (B ×ˢ J) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hfm : AEMeasurable (fun z => ENNReal.ofReal (euclideanSq (G z)))
      ((volume.restrict B).prod (volume.restrict J)) := by
    rw [hμ]
    exact ENNReal.measurable_ofReal.comp_aemeasurable hint.aestronglyMeasurable.aemeasurable
  calc ∫⁻ τ in J, negativeSobolevOneNorm 2 B (fun _ => 0) (fun y => G (y, τ)) ^ 2
      ≤ ∫⁻ τ in J, (volume B)⁻¹ * ∫⁻ y in B, ENNReal.ofReal (euclideanSq (G (y, τ))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hsl] with τ hτ
        have h1 := negativeSobolevOneNorm_two_zero_le hV0 hτ
        calc negativeSobolevOneNorm 2 B (fun _ => 0) (fun y => G (y, τ)) ^ 2
            ≤ PDE.eLpMeanNormOn B 2 (fun y => euclideanNorm (G (y, τ))) ^ 2 := by gcongr
          _ = _ := eLpMeanNormOn_two_euclideanNorm_sq hτ
    _ = (volume B)⁻¹ * ∫⁻ τ in J, ∫⁻ y in B, ENNReal.ofReal (euclideanSq (G (y, τ))) :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hV0)
    _ = (volume B)⁻¹ * ∫⁻ z in B ×ˢ J, ENNReal.ofReal (euclideanSq (G z)) := by
        rw [← hμ, lintegral_prod_symm _ hfm]
    _ = (volume B)⁻¹ * ENNReal.ofReal (∫ z in B ×ˢ J, euclideanSq (G z)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun z => euclideanSq_nonneg _)]

/-! ## Lemma 8.1 on `Q_{2r}(x, t)` -/

/-- **The energy inequality of Lemma 8.1 on `Q_{2r}(x, t)`.** There is `C(d, Λ)` such that, for
a weak solution of `∂ₜu - ∇·(a∇u) = ∇·F` in `U × I` (`I` measurable) with
`Q_{2r}(x, t) = B_{2r}(x) × (t - 4r², t] ⊆ U × I` and `F ∈ L²(Q_{2r}(x, t))`, every constant `c`
and every `s ∈ (t - r², t]`, the four integrals below exist and
`∫_{B_r(x)} (u(s) - c)² + ∫_{t-r²}^s ∫_{B_r(x)} |∇u|²
  ≤ C r⁻² ∫_{Q_{2r}(x,t)} (u - c)² + C ∫_{Q_{2r}(x,t)} |F|²`. -/
theorem parabolicCaccioppoli_energy_cylinderAt {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (U : Set (Vec d)) (I : Set ℝ),
      MeasurableSet I → ∀ (u : PDE.ParH1Function U I) (F : Vec d × ℝ → Vec d),
      IsParabolicSolution a U I u F →
      ∀ (x : Vec d) (t r : ℝ), 0 < r → ball x (2 * r) ⊆ U → Ioc (t - (2 * r) ^ 2) t ⊆ I →
      (∀ i, MemLp (fun z => F z i) 2 (volume.restrict (parabolicCylinderAt x t (2 * r)))) →
      ∀ (c : ℝ), ∀ s ∈ Ioc (t - r ^ 2) t,
        IntegrableOn (fun y => (u.toFun (y, s) - c) ^ 2) (ball x r) ∧
        IntegrableOn (fun z => euclideanSq (u.grad z)) (ball x r ×ˢ Ioc (t - r ^ 2) s) ∧
        IntegrableOn (fun z => (u.toFun z - c) ^ 2) (parabolicCylinderAt x t (2 * r)) ∧
        IntegrableOn (fun z => euclideanSq (F z)) (parabolicCylinderAt x t (2 * r)) ∧
        (∫ y in ball x r, (u.toFun (y, s) - c) ^ 2) +
            ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) s, euclideanSq (u.grad z) ≤
          C * (r ^ 2)⁻¹ * (∫ z in parabolicCylinderAt x t (2 * r), (u.toFun z - c) ^ 2) +
            C * ∫ z in parabolicCylinderAt x t (2 * r), euclideanSq (F z) := by
  obtain ⟨C₀, hC₀, hcac⟩ := parabolicCaccioppoli_energy (d := d) hΛ hd
  refine ⟨C₀, hC₀, ?_⟩
  intro a U I hIm u F hsol x t r hr hU hI hF c s hs
  set ρ := 2 * r with hρdef
  have hρ : 0 < ρ := by rw [hρdef]; linarith
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have hρr : ρ ^ 2 = 4 * r ^ 2 := by rw [hρdef]; ring
  have hBx : ball x ρ = PDE.euclideanBall x ρ := ball_eq_euclideanBall x hρ
  have hBr : ball x r = PDE.euclideanBall x r := ball_eq_euclideanBall x hr
  have hVU : PDE.euclideanBall x ρ ⊆ U := by rw [← hBx]; exact hU
  have hrρ : ball x r ⊆ ball x ρ := fun y (hy : euclideanNorm (y - x) < r) =>
    show euclideanNorm (y - x) < ρ by rw [hρdef]; linarith
  have hQρ : parabolicCylinderAt x t ρ = PDE.euclideanBall x ρ ×ˢ Ioc (t - ρ ^ 2) t := by
    unfold parabolicCylinderAt
    rw [hBx]
  have hsI : s ∈ I := hI ⟨by rw [hρr]; nlinarith [hs.1, sq_nonneg r], hs.2⟩
  have hk0 : 0 ≤ (ρ ^ d)⁻¹ := (inv_pos.mpr (pow_pos hρ d)).le
  have hk2 : 0 ≤ (ρ ^ (d + 2))⁻¹ := (inv_pos.mpr (pow_pos hρ (d + 2))).le
  /- the four integrals exist -/
  have hintA : IntegrableOn (fun y => (u.toFun (y, s) - c) ^ 2) (ball x r) := by
    have hK : IsCompact (PDE.euclideanClosedBall x r) := PDE.isCompact_euclideanClosedBall x hr.le
    have hKU : PDE.euclideanClosedBall x r ⊆ U :=
      (PDE.euclideanClosedBall_subset_euclideanBall hr.le (by rw [hρdef]; linarith)).trans hVU
    have hm := u.sliceL2loc s hsI _ hK hKU
    have hsub : ball x r ⊆ PDE.euclideanClosedBall x r := by
      rw [hBr]
      exact PDE.euclideanBall_subset_euclideanClosedBall x r
    have hm' : MemLp (fun y => u.toFun (y, s)) 2 (volume.restrict (ball x r)) :=
      hm.mono_measure (Measure.restrict_mono hsub le_rfl)
    have : IsFiniteMeasure (volume.restrict (ball x r)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top_of_pos x hr)
    exact (hm'.sub (memLp_const c)).integrable_sq
  have hsubB : ball x r ×ˢ Ioc (t - r ^ 2) s ⊆ U ×ˢ I :=
    prod_mono (hrρ.trans hU) fun w hw =>
      hI ⟨by rw [hρr]; nlinarith [hw.1, sq_nonneg r], hw.2.trans hs.2⟩
  have hintB : IntegrableOn (fun z => euclideanSq (u.grad z)) (ball x r ×ˢ Ioc (t - r ^ 2) s) :=
    integrable_euclideanSq_of_coord fun i =>
      (u.gradMemL2 i).mono_measure (Measure.restrict_mono hsubB le_rfl)
  have hintS : IntegrableOn (fun z => (u.toFun z - c) ^ 2) (parabolicCylinderAt x t ρ) := by
    have hsubQ : parabolicCylinderAt x t ρ ⊆ U ×ˢ I := prod_mono hU hI
    have : IsFiniteMeasure (volume.restrict (parabolicCylinderAt x t ρ)) := by
      refine isFiniteMeasure_restrict.mpr ?_
      unfold parabolicCylinderAt
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top (volume_ball_ne_top_of_pos x hρ) (by simp [Real.volume_Ioc])
    exact ((u.memL2.mono_measure (Measure.restrict_mono hsubQ le_rfl)).sub
      (memLp_const c)).integrable_sq
  have hintF : IntegrableOn (fun z => euclideanSq (F z)) (parabolicCylinderAt x t ρ) :=
    integrable_euclideanSq_of_coord hF
  refine ⟨hintA, hintB, hintS, hintF, ?_⟩
  /- the rescaled solution on the unit cylinder -/
  have hI' : Ioc (t - ρ ^ 2) t ⊆ I := hI
  set u₁ := PDE.Parabolic.NashLower.restrictParH1 hVU (subset_refl I) u with hu₁
  have hsol₁ : IsParabolicSolution a (PDE.euclideanBall x ρ) I u₁ F :=
    isParabolicFluxSolution_restrict hVU (subset_refl I) hsol
  set u₀ := rescaleParH1 x hρ t hI' u₁ with hu₀
  set a' := dilateCoefficientField x hρ a with ha'
  set F' : Vec d × ℝ → Vec d := fun z => ρ • F (cylMap x ρ t z) with hF'def
  have hsol₀ : IsParabolicSolution a' (PDE.euclideanBall 0 1) (Ioc (-1) 0) u₀ F' :=
    isParabolicSolution_rescale a x hρ t hIm hI' u₁ F hsol₁
  have hB1 : ball (0 : Vec d) (2 * (1 / 2)) = PDE.euclideanBall 0 1 := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    exact ball_eq_euclideanBall 0 one_pos
  have hJ1 : Ioc (-(2 * (1 / 2 : ℝ)) ^ 2) 0 = Ioc (-1) 0 := by norm_num
  have hQ1 : parabolicCylinder d (2 * (1 / 2)) = PDE.euclideanBall 0 1 ×ˢ Ioc (-1) 0 := by
    unfold parabolicCylinder
    rw [hB1, hJ1]
  set ũ := PDE.Parabolic.NashLower.restrictParH1 hB1.subset hJ1.subset u₀ with hũ
  have hsolũ : IsParabolicSolution a' (ball (0 : Vec d) (2 * (1 / 2)))
      (Ioc (-(2 * (1 / 2 : ℝ)) ^ 2) 0) ũ F' :=
    isParabolicFluxSolution_restrict hB1.subset hJ1.subset hsol₀
  have hIt : volume (Ioc (-(2 * (1 / 2 : ℝ)) ^ 2) 0) ≠ ⊤ := by simp [Real.volume_Ioc]
  set uc := subConstParH1 (measurableSet_ball' 0 _) (volume_ball_ne_top_of_pos 0 (by norm_num))
    hIt ũ c with huc
  have hsolc : IsParabolicSolution a' (ball (0 : Vec d) (2 * (1 / 2)))
      (Ioc (-(2 * (1 / 2 : ℝ)) ^ 2) 0) uc F' :=
    isParabolicFluxSolution_subConstParH1 _ _ _ hsolũ c
  have hF'1 : ∀ i, MemLp (fun z => F' z i) 2
      (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) := fun i => by
    have h' : MemLp (fun z => F z i) 2
        (volume.restrict (PDE.euclideanBall x ρ ×ˢ Ioc (t - ρ ^ 2) t)) := by
      rw [← hQρ]
      exact hF i
    exact (memLp_comp_of_map_eq_smul (cylMap_measurableEmbedding x hρ t) ENNReal.ofReal_ne_top
      (map_restrict_unitCylinder x hρ t) h').const_mul ρ
  have hF'c : ∀ i, MemLp (fun z => F' z i) 2
      (volume.restrict (parabolicCylinder d (2 * (1 / 2)))) := by
    rw [hQ1]
    exact hF'1
  /- the time of the slice -/
  set τ := (s - t) / ρ ^ 2 with hτdef
  have hτ : τ ∈ Ioc (-(1 / 2 : ℝ) ^ 2) 0 := by
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (by linarith [hs.2]) hρ2.le⟩
    rw [hτdef, lt_div_iff₀ hρ2, hρr]
    nlinarith [hs.1]
  have hsτ : t + ρ ^ 2 * τ = s := by
    rw [hτdef, mul_div_cancel₀ _ hρ2.ne']
    ring
  have hc := hcac a' (1 / 2) (by norm_num) uc F' hF'c hsolc τ hτ
  /- the four integrals of the unit cylinder in the original variables -/
  have hsp : ∀ R : ℝ, spaceMap x ρ '' PDE.euclideanBall 0 R = PDE.euclideanBall x (ρ * R) := by
    intro R
    rw [spaceMap_image_euclideanBall x 0 hρ]
    congr 1
    simp [spaceMap_apply]
  have hA : (∫ y in ball (0 : Vec d) (1 / 2), uc.toFun (y, τ) ^ 2) =
      (ρ ^ d)⁻¹ * ∫ y in ball x r, (u.toFun (y, s) - c) ^ 2 := by
    have hmapA : (volume.restrict (ball (0 : Vec d) (1 / 2))).map (spaceMap x ρ) =
        ENNReal.ofReal ((ρ ^ d)⁻¹) • volume.restrict (ball x r) := by
      rw [map_restrict_spaceMap x hρ, ball_eq_euclideanBall 0 (by norm_num : (0 : ℝ) < 1 / 2),
        hsp, hBr, show ρ * (1 / 2) = r by rw [hρdef]; ring]
    have h1 : (fun y => uc.toFun (y, τ) ^ 2) =
        fun y => (fun y' => (u.toFun (y', s) - c) ^ 2) (spaceMap x ρ y) := by
      funext y
      show (u.toFun (x + ρ • y, t + ρ ^ 2 * τ) - c) ^ 2 = (u.toFun (x + ρ • y, s) - c) ^ 2
      rw [hsτ]
    rw [h1]
    refine (integral_comp_of_map_eq_smul (spaceMap_measurableEmbedding x hρ) hmapA
      (fun y' => (u.toFun (y', s) - c) ^ 2)).trans ?_
    rw [ENNReal.toReal_ofReal hk0, smul_eq_mul]
  have hB : (∫ z in ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 2 : ℝ) ^ 2) τ,
      euclideanSq (uc.grad z)) =
      (ρ ^ (d + 2))⁻¹ * (ρ ^ 2 * ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) s, euclideanSq (u.grad z)) := by
    have hmapB : (volume.restrict (ball (0 : Vec d) (1 / 2) ×ˢ Ioc (-(1 / 2 : ℝ) ^ 2) τ)).map
        (cylMap x ρ t) =
        ENNReal.ofReal ((ρ ^ (d + 2))⁻¹) • volume.restrict (ball x r ×ˢ Ioc (t - r ^ 2) s) := by
      rw [map_restrict_cylMap x hρ t, cylMap_image_prod,
        ball_eq_euclideanBall 0 (by norm_num : (0 : ℝ) < 1 / 2), hsp, hBr,
        show ρ * (1 / 2) = r by rw [hρdef]; ring, timeMap_image_Ioc_eq t hρ, hsτ,
        show t + ρ ^ 2 * -(1 / 2) ^ 2 = t - r ^ 2 by rw [hρr]; ring]
    have h1 : (fun z => euclideanSq (uc.grad z)) =
        fun z => (fun w => ρ ^ 2 * euclideanSq (u.grad w)) (cylMap x ρ t z) := by
      funext z
      exact euclideanSq_smul_eq ρ (u.grad (cylMap x ρ t z))
    rw [h1]
    refine (integral_comp_of_map_eq_smul (cylMap_measurableEmbedding x hρ t) hmapB
      (fun w => ρ ^ 2 * euclideanSq (u.grad w))).trans ?_
    rw [ENNReal.toReal_ofReal hk2, smul_eq_mul, integral_const_mul]
  have hS : (∫ z in parabolicCylinder d (2 * (1 / 2)), uc.toFun z ^ 2) =
      (ρ ^ (d + 2))⁻¹ * ∫ z in parabolicCylinderAt x t ρ, (u.toFun z - c) ^ 2 := by
    rw [hQ1]
    refine (integral_comp_of_map_eq_smul (cylMap_measurableEmbedding x hρ t)
      (map_restrict_unitCylinder x hρ t) (fun w => (u.toFun w - c) ^ 2)).trans ?_
    rw [hQρ, ENNReal.toReal_ofReal hk2, smul_eq_mul]
  have hSF : (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, euclideanSq (F' z)) =
      (ρ ^ (d + 2))⁻¹ * (ρ ^ 2 * ∫ z in parabolicCylinderAt x t ρ, euclideanSq (F z)) := by
    have h1 : (fun z => euclideanSq (F' z)) =
        fun z => (fun w => ρ ^ 2 * euclideanSq (F w)) (cylMap x ρ t z) := by
      funext z
      exact euclideanSq_smul_eq ρ (F (cylMap x ρ t z))
    rw [h1]
    refine (integral_comp_of_map_eq_smul (cylMap_measurableEmbedding x hρ t)
      (map_restrict_unitCylinder x hρ t) (fun w => ρ ^ 2 * euclideanSq (F w))).trans ?_
    rw [hQρ, ENNReal.toReal_ofReal hk2, smul_eq_mul, integral_const_mul]
  /- the right side: `H⁻¹ ≤ L²` -/
  have hpos := PDE.volume_euclideanBall_toReal_pos (0 : Vec d) one_pos
  have hV0 : volume (PDE.euclideanBall (0 : Vec d) 1) ≠ 0 := (ENNReal.toReal_pos_iff.1 hpos).1.ne'
  have hVt : volume (PDE.euclideanBall (0 : Vec d) 1) ≠ ⊤ := (ENNReal.toReal_pos_iff.1 hpos).2.ne
  have hL : ENNReal.ofReal (C₀ * volume.real (ball (0 : Vec d) (2 * (1 / 2)))) *
      ∫⁻ τ' in Ioc (-(2 * (1 / 2 : ℝ)) ^ 2) 0, negativeSobolevOneNorm 2
        (ball (0 : Vec d) (2 * (1 / 2))) (fun _ => 0) (fun y => F' (y, τ')) ^ 2 ≤
      ENNReal.ofReal (C₀ * ∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        euclideanSq (F' z)) := by
    rw [hB1, hJ1]
    have hSF0 : 0 ≤ ∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        euclideanSq (F' z) := integral_nonneg fun z => euclideanSq_nonneg _
    calc ENNReal.ofReal (C₀ * volume.real (PDE.euclideanBall (0 : Vec d) 1)) *
          ∫⁻ τ' in Ioc (-1 : ℝ) 0, negativeSobolevOneNorm 2 (PDE.euclideanBall (0 : Vec d) 1)
            (fun _ => 0) (fun y => F' (y, τ')) ^ 2
        ≤ ENNReal.ofReal (C₀ * volume.real (PDE.euclideanBall (0 : Vec d) 1)) *
          ((volume (PDE.euclideanBall (0 : Vec d) 1))⁻¹ *
            ENNReal.ofReal (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
              euclideanSq (F' z))) := by
          gcongr
          exact lintegral_negativeSobolevOneNorm_sq_le hF'1
      _ = _ := by
          rw [ENNReal.ofReal_mul hC₀.le, measureReal_def, ENNReal.ofReal_toReal hVt, mul_assoc,
            ← mul_assoc (volume _), ENNReal.mul_inv_cancel hV0 hVt, one_mul,
            ← ENNReal.ofReal_mul hC₀.le]
  /- the inequality on the unit cylinder, in real numbers -/
  set A₀ := ∫ y in ball x r, (u.toFun (y, s) - c) ^ 2 with hA₀
  set B₀ := ∫ z in ball x r ×ˢ Ioc (t - r ^ 2) s, euclideanSq (u.grad z) with hB₀
  set S₀ := ∫ z in parabolicCylinderAt x t ρ, (u.toFun z - c) ^ 2 with hS₀
  set SF₀ := ∫ z in parabolicCylinderAt x t ρ, euclideanSq (F z) with hSF₀
  have hS₀0 : 0 ≤ S₀ := integral_nonneg fun z => sq_nonneg _
  have hSF₀0 : 0 ≤ SF₀ := integral_nonneg fun z => euclideanSq_nonneg _
  rw [hA, hB, hS] at hc
  rw [hSF] at hL
  have hk : 0 < (ρ ^ d)⁻¹ := inv_pos.mpr (pow_pos hρ d)
  have hp : 0 ≤ C₀ * ((1 / 2 : ℝ) ^ 2)⁻¹ * ((ρ ^ (d + 2))⁻¹ * S₀) :=
    mul_nonneg (mul_nonneg hC₀.le (by norm_num)) (mul_nonneg hk2 hS₀0)
  have hq : 0 ≤ C₀ * ((ρ ^ (d + 2))⁻¹ * (ρ ^ 2 * SF₀)) :=
    mul_nonneg hC₀.le (mul_nonneg hk2 (mul_nonneg hρ2.le hSF₀0))
  have hreal : (ρ ^ d)⁻¹ * A₀ + (ρ ^ (d + 2))⁻¹ * (ρ ^ 2 * B₀) ≤
      C₀ * ((1 / 2 : ℝ) ^ 2)⁻¹ * ((ρ ^ (d + 2))⁻¹ * S₀) +
        C₀ * ((ρ ^ (d + 2))⁻¹ * (ρ ^ 2 * SF₀)) :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg hp hq)).1 (by
    rw [ENNReal.ofReal_add hp hq]
    exact hc.trans (add_le_add le_rfl hL))
  have e1 : (ρ ^ (d + 2))⁻¹ = (ρ ^ d)⁻¹ * (ρ ^ 2)⁻¹ := by rw [pow_add, mul_inv]
  have e2 : (ρ ^ 2)⁻¹ * ρ ^ 2 = 1 := inv_mul_cancel₀ hρ2.ne'
  have e3 : ((1 / 2 : ℝ) ^ 2)⁻¹ * (ρ ^ 2)⁻¹ = (r ^ 2)⁻¹ := by
    rw [hρr, mul_inv, ← mul_assoc]
    norm_num
  have hfin : (ρ ^ d)⁻¹ * (A₀ + B₀) ≤ (ρ ^ d)⁻¹ * (C₀ * (r ^ 2)⁻¹ * S₀ + C₀ * SF₀) := by
    calc (ρ ^ d)⁻¹ * (A₀ + B₀) = (ρ ^ d)⁻¹ * A₀ + (ρ ^ (d + 2))⁻¹ * (ρ ^ 2 * B₀) := by
          rw [e1, mul_add, mul_assoc (ρ ^ d)⁻¹, ← mul_assoc (ρ ^ 2)⁻¹, e2, one_mul]
      _ ≤ _ := hreal
      _ = (ρ ^ d)⁻¹ * (C₀ * (r ^ 2)⁻¹ * S₀ + C₀ * SF₀) := by
          rw [e1, ← e3]
          have : (ρ ^ 2)⁻¹ * (ρ ^ 2 * SF₀) = SF₀ := by rw [← mul_assoc, e2, one_mul]
          calc C₀ * ((1 / 2 : ℝ) ^ 2)⁻¹ * ((ρ ^ d)⁻¹ * (ρ ^ 2)⁻¹ * S₀) +
                C₀ * ((ρ ^ d)⁻¹ * (ρ ^ 2)⁻¹ * (ρ ^ 2 * SF₀))
              = (ρ ^ d)⁻¹ * (C₀ * (((1 / 2 : ℝ) ^ 2)⁻¹ * (ρ ^ 2)⁻¹) * S₀ +
                  C₀ * ((ρ ^ 2)⁻¹ * (ρ ^ 2 * SF₀))) := by ring
            _ = _ := by rw [this]
  exact le_of_mul_le_mul_left hfin hk

/-! ## Cylinders `B_r(x) × (t₁, t₂]` with `r² ≤ t₂ - t₁ ≤ 2r²` -/

/-- **Lemma 8.1 on the cylinders `B_r(x) × (t₁, t₂]` with `r² ≤ t₂ - t₁ ≤ 2r²`**, for `u - c`
and the heterogeneous field `a`: for every `s ∈ (t₁, t₂]`,
`∫_{B_r(x)} (u(s) - c)² + ∫_{t₁}^s ∫_{B_r(x)} |∇u|² ≤ C r⁻² ∫_D (u - c)² + C ∫_D |F|²` with
`D = B_{2r}(x) × (t₁ - 3r², t₂]` and `C(d, Λ)`.

This is the form used on the cylinders `C_ρ(z) ∩ {t ≤ 0}`, which are closed at the top and
whose height lies in `[ρ², 2ρ²]`. With `C_ρ(z) = B_ρ(x₀) × (t₀ - ρ², t₀ + ρ²)` and
`t₂ = min(t₀ + ρ², 0)`, the region `D` lies in `C_{2ρ}(z) ∩ {t ≤ 0}`. Proof:
`parabolicCaccioppoli_energy_cylinderAt` on the two backward cylinders `Q_{2r}(x, t₁ + r²)` and
`Q_{2r}(x, t₂)`, both inside `D`, whose inner cylinders cover `B_r(x) × (t₁, t₂]`. -/
theorem parabolicCaccioppoli_energy_cylinderIoc {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (U : Set (Vec d)) (I : Set ℝ),
      MeasurableSet I → ∀ (u : PDE.ParH1Function U I) (F : Vec d × ℝ → Vec d),
      IsParabolicSolution a U I u F →
      ∀ (x : Vec d) (r t₁ t₂ : ℝ), 0 < r → r ^ 2 ≤ t₂ - t₁ → t₂ - t₁ ≤ 2 * r ^ 2 →
      ball x (2 * r) ⊆ U → Ioc (t₁ - 3 * r ^ 2) t₂ ⊆ I →
      (∀ i, MemLp (fun z => F z i) 2
        (volume.restrict (ball x (2 * r) ×ˢ Ioc (t₁ - 3 * r ^ 2) t₂))) →
      ∀ (c : ℝ), ∀ s ∈ Ioc t₁ t₂,
        IntegrableOn (fun y => (u.toFun (y, s) - c) ^ 2) (ball x r) ∧
        IntegrableOn (fun z => euclideanSq (u.grad z)) (ball x r ×ˢ Ioc t₁ s) ∧
        IntegrableOn (fun z => (u.toFun z - c) ^ 2) (ball x (2 * r) ×ˢ Ioc (t₁ - 3 * r ^ 2) t₂) ∧
        IntegrableOn (fun z => euclideanSq (F z)) (ball x (2 * r) ×ˢ Ioc (t₁ - 3 * r ^ 2) t₂) ∧
        (∫ y in ball x r, (u.toFun (y, s) - c) ^ 2) +
            ∫ z in ball x r ×ˢ Ioc t₁ s, euclideanSq (u.grad z) ≤
          C * (r ^ 2)⁻¹ *
              (∫ z in ball x (2 * r) ×ˢ Ioc (t₁ - 3 * r ^ 2) t₂, (u.toFun z - c) ^ 2) +
            C * ∫ z in ball x (2 * r) ×ˢ Ioc (t₁ - 3 * r ^ 2) t₂, euclideanSq (F z) := by
  obtain ⟨C₀, hC₀, hmain⟩ := parabolicCaccioppoli_energy_cylinderAt (d := d) hΛ hd
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro a U I hIm u F hu x r t₁ t₂ hr hL₁ hL₂ hU hIt hF c s hs
  set D := ball x (2 * r) ×ˢ Ioc (t₁ - 3 * r ^ 2) t₂ with hD
  set τ := t₁ + r ^ 2 with hτ
  have h4 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
  have hr2 : 0 < r ^ 2 := by positivity
  -- the two backward cylinders and their inclusions in `D`
  have hQ₁D : parabolicCylinderAt x τ (2 * r) ⊆ D := by
    unfold parabolicCylinderAt
    exact prod_mono subset_rfl (Ioc_subset_Ioc (by rw [h4]; linarith) (by linarith))
  have hQ₂D : parabolicCylinderAt x t₂ (2 * r) ⊆ D := by
    unfold parabolicCylinderAt
    exact prod_mono subset_rfl (Ioc_subset_Ioc (by rw [h4]; linarith) le_rfl)
  have hDQ : D ⊆ parabolicCylinderAt x τ (2 * r) ∪ parabolicCylinderAt x t₂ (2 * r) := by
    rintro ⟨y, σ⟩ ⟨hy, hσ₁, hσ₂⟩
    unfold parabolicCylinderAt
    rcases le_or_gt σ τ with h | h
    · exact Or.inl ⟨hy, by rw [h4]; linarith, h⟩
    · exact Or.inr ⟨hy, by rw [h4]; linarith, hσ₂⟩
  have hI₁ : Ioc (τ - (2 * r) ^ 2) τ ⊆ I :=
    (Ioc_subset_Ioc (by rw [h4]; linarith) (by linarith)).trans hIt
  have hI₂ : Ioc (t₂ - (2 * r) ^ 2) t₂ ⊆ I :=
    (Ioc_subset_Ioc (by rw [h4]; linarith) le_rfl).trans hIt
  have hF₁ : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict (parabolicCylinderAt x τ (2 * r))) :=
    fun i => (hF i).mono_measure (Measure.restrict_mono hQ₁D le_rfl)
  have hF₂ : ∀ i, MemLp (fun z => F z i) 2 (volume.restrict (parabolicCylinderAt x t₂ (2 * r))) :=
    fun i => (hF i).mono_measure (Measure.restrict_mono hQ₂D le_rfl)
  have hτmem : τ ∈ Ioc (τ - r ^ 2) τ := ⟨by linarith, le_rfl⟩
  obtain ⟨-, hg₁, hS₁, hSF₁, hb₁⟩ := hmain a U I hIm u F hu x τ r hr hU hI₁ hF₁ c τ hτmem
  have hτr : τ - r ^ 2 = t₁ := by rw [hτ]; ring
  rw [hτr] at hg₁ hb₁
  -- integrability on `D`
  have hSD : IntegrableOn (fun z => (u.toFun z - c) ^ 2) D := by
    have hs₂ : t₂ ∈ Ioc (t₂ - r ^ 2) t₂ := ⟨by linarith, le_rfl⟩
    obtain ⟨-, -, hS₂, -, -⟩ := hmain a U I hIm u F hu x t₂ r hr hU hI₂ hF₂ c t₂ hs₂
    exact (hS₁.union hS₂).mono_set hDQ
  have hSFD : IntegrableOn (fun z => euclideanSq (F z)) D := by
    have hs₂ : t₂ ∈ Ioc (t₂ - r ^ 2) t₂ := ⟨by linarith, le_rfl⟩
    obtain ⟨-, -, -, hSF₂, -⟩ := hmain a U I hIm u F hu x t₂ r hr hU hI₂ hF₂ c t₂ hs₂
    exact (hSF₁.union hSF₂).mono_set hDQ
  -- monotonicity of the right side in the domain
  have hmonoS : ∀ Q ⊆ D, ∫ z in Q, (u.toFun z - c) ^ 2 ≤ ∫ z in D, (u.toFun z - c) ^ 2 :=
    fun Q hQ => setIntegral_mono_set hSD (Eventually.of_forall fun _ => sq_nonneg _)
      hQ.eventuallyLE
  have hmonoF : ∀ Q ⊆ D, ∫ z in Q, euclideanSq (F z) ≤ ∫ z in D, euclideanSq (F z) :=
    fun Q hQ => setIntegral_mono_set hSFD (Eventually.of_forall fun _ => euclideanSq_nonneg _)
      hQ.eventuallyLE
  have hrinv : 0 ≤ C₀ * (r ^ 2)⁻¹ := by positivity
  have hSD0 : 0 ≤ ∫ z in D, (u.toFun z - c) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hSFD0 : 0 ≤ ∫ z in D, euclideanSq (F z) := integral_nonneg fun _ => euclideanSq_nonneg _
  have hslice0 : 0 ≤ ∫ y in ball x r, (u.toFun (y, τ) - c) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have hb₁' : ∫ z in ball x r ×ˢ Ioc t₁ τ, euclideanSq (u.grad z) ≤
      C₀ * (r ^ 2)⁻¹ * (∫ z in D, (u.toFun z - c) ^ 2) + C₀ * ∫ z in D, euclideanSq (F z) := by
    have h1 := hmonoS _ hQ₁D
    have h2 := hmonoF _ hQ₁D
    linarith [hb₁, hslice0, mul_le_mul_of_nonneg_left h1 hrinv,
      mul_le_mul_of_nonneg_left h2 hC₀.le]
  rcases le_or_gt s τ with hsτ | hsτ
  · -- `s ≤ t₁ + r²`: the first cylinder
    have hsm : s ∈ Ioc (τ - r ^ 2) τ := ⟨by rw [hτr]; exact hs.1, hsτ⟩
    obtain ⟨hsl, hg, -, -, hb⟩ := hmain a U I hIm u F hu x τ r hr hU hI₁ hF₁ c s hsm
    rw [hτr] at hg hb
    refine ⟨hsl, hg, hSD, hSFD, ?_⟩
    have h1 := hmonoS _ hQ₁D
    have h2 := hmonoF _ hQ₁D
    linarith [hb, mul_nonneg hrinv hSD0, mul_nonneg hC₀.le hSFD0,
      mul_le_mul_of_nonneg_left h1 hrinv, mul_le_mul_of_nonneg_left h2 hC₀.le]
  · -- `s > t₁ + r²`: the second cylinder, and the first one up to its top time
    have hsm : s ∈ Ioc (t₂ - r ^ 2) t₂ := ⟨by linarith, hs.2⟩
    obtain ⟨hsl, hg₂, -, -, hb₂⟩ := hmain a U I hIm u F hu x t₂ r hr hU hI₂ hF₂ c s hsm
    have hsplit : ball x r ×ˢ Ioc t₁ s = ball x r ×ˢ Ioc t₁ τ ∪ ball x r ×ˢ Ioc τ s := by
      rw [← prod_union, Ioc_union_Ioc_eq_Ioc (by linarith) hsτ.le]
    have hsub : ball x r ×ˢ Ioc τ s ⊆ ball x r ×ˢ Ioc (t₂ - r ^ 2) s :=
      prod_mono subset_rfl (Ioc_subset_Ioc (by linarith) le_rfl)
    have hdisj : Disjoint (ball x r ×ˢ Ioc t₁ τ) (ball x r ×ˢ Ioc τ s) :=
      Set.disjoint_prod.mpr (Or.inr (Set.disjoint_left.mpr fun σ h₁ h₂ =>
        absurd h₁.2 (not_le.mpr h₂.1)))
    have hmeas : MeasurableSet (ball x r ×ˢ Ioc τ s) :=
      (measurableSet_ball' x r).prod measurableSet_Ioc
    have hg : IntegrableOn (fun z => euclideanSq (u.grad z)) (ball x r ×ˢ Ioc t₁ s) := by
      rw [hsplit]; exact hg₁.union (hg₂.mono_set hsub)
    refine ⟨hsl, hg, hSD, hSFD, ?_⟩
    have hgrad : ∫ z in ball x r ×ˢ Ioc t₁ s, euclideanSq (u.grad z) ≤
        (∫ z in ball x r ×ˢ Ioc t₁ τ, euclideanSq (u.grad z)) +
          ∫ z in ball x r ×ˢ Ioc (t₂ - r ^ 2) s, euclideanSq (u.grad z) := by
      rw [hsplit, setIntegral_union hdisj hmeas hg₁ (hg₂.mono_set hsub)]
      exact add_le_add le_rfl (setIntegral_mono_set hg₂
        (Eventually.of_forall fun _ => euclideanSq_nonneg _) hsub.eventuallyLE)
    have h1 := hmonoS _ hQ₂D
    have h2 := hmonoF _ hQ₂D
    linarith [hgrad, hb₂, hb₁', mul_le_mul_of_nonneg_left h1 hrinv,
      mul_le_mul_of_nonneg_left h2 hC₀.le]

end QSH
