import QuantitativeStochasticHomogenization.Ch08.Sec01.Lemma81
import QuantitativeStochasticHomogenization.Ch08.Sec01.Lemma82
import QuantitativeStochasticHomogenization.AppE.GreenTranslation
import QuantitativeStochasticHomogenization.AppE.LemmaE7Steps
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Translate
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification

/-!
# Lemmas 8.1 and 8.2 at a general centre

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.5 uses Lemmas 8.1 and 8.2 on the cylinders `Q_r(t₀, x₀) = (t₀ - r², t₀) × B_r(x₀)`
(the centres `(t, x)` of (8.51)-(8.53) and Lemma 8.19). The library states both lemmas at the
centre `(0, 0)` (`lemma_8_1`, `lemma_8_2`); the book applies them at other centres without comment,
the equation being invariant under translations in space and time, with the coefficient field
translated (`translate x₀ a = a(x₀ + ·)`, the action (0.9)).

* `parH1Translate`: the translate `(x, s) ↦ u(x₀ + x, s + t₀)` of `u ∈ H¹_par(I × U)`;
* `isParabolicFluxSolution_translate`, `isParabolicSolution_translate`: translates of solutions
  are solutions of the translated equation;
* `negativeSobolevOneNorm_comp_add`: the normalized `H⁻¹` norm is translation invariant;
* `lemma_8_1_at`, `lemma_8_2_at`: Lemmas 8.1 and 8.2 at the centre `(t₀, x₀)`, with the norms on
  the backward cylinders `backwardCylinder x₀ t₀ r` and the constants of `lemma_8_1`, `lemma_8_2`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The space-time translation -/

/-- The space-time translation `(x, s) ↦ (x₀ + x, s + t₀)`. -/
def spaceTimeShift (x₀ : Vec d) (t₀ : ℝ) (z : Vec d × ℝ) : Vec d × ℝ := (x₀ + z.1, z.2 + t₀)

/-- The space-time translation as a measurable equivalence. -/
def spaceTimeShiftEquiv (x₀ : Vec d) (t₀ : ℝ) : Vec d × ℝ ≃ᵐ Vec d × ℝ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.addLeft x₀) (MeasurableEquiv.addRight t₀)

theorem measurableEmbedding_spaceTimeShift (x₀ : Vec d) (t₀ : ℝ) :
    MeasurableEmbedding (spaceTimeShift x₀ t₀) :=
  (spaceTimeShiftEquiv x₀ t₀).measurableEmbedding

theorem measurePreserving_spaceTimeShift (x₀ : Vec d) (t₀ : ℝ) :
    MeasurePreserving (spaceTimeShift x₀ t₀) volume volume :=
  (measurePreserving_add_left volume x₀).prod (measurePreserving_add_right volume t₀)

theorem preimage_spaceTimeShift_prod (x₀ : Vec d) (t₀ : ℝ) (U : Set (Vec d)) (I : Set ℝ) :
    spaceTimeShift x₀ t₀ ⁻¹' (U ×ˢ I) = ((x₀ + ·) ⁻¹' U) ×ˢ ((· + t₀) ⁻¹' I) := rfl

theorem preimage_add_left_ball_self (x₀ : Vec d) (R : ℝ) : (x₀ + ·) ⁻¹' ball x₀ R = ball 0 R := by
  ext x
  simp [ball]

theorem preimage_add_const_Ioc_top (t₀ S : ℝ) : (· + t₀) ⁻¹' Ioc (t₀ - S) t₀ = Ioc (-S) 0 := by
  ext s
  simp only [mem_preimage, mem_Ioc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The translate of the cylinder `B_ρ(x₀) × (t₀ - S, t₀]` is `B_ρ × (-S, 0]`. -/
theorem preimage_spaceTimeShift_cylinder (x₀ : Vec d) (t₀ ρ S : ℝ) :
    spaceTimeShift x₀ t₀ ⁻¹' (ball x₀ ρ ×ˢ Ioc (t₀ - S) t₀) = ball 0 ρ ×ˢ Ioc (-S) 0 := by
  rw [preimage_spaceTimeShift_prod, preimage_add_left_ball_self, preimage_add_const_Ioc_top]

/-- Averages are invariant under the space-time translation. -/
theorem setAverage_comp_spaceTimeShift (x₀ : Vec d) (t₀ : ℝ) (S : Set (Vec d × ℝ))
    (f : Vec d × ℝ → ℝ) :
    ⨍ z in spaceTimeShift x₀ t₀ ⁻¹' S, f (spaceTimeShift x₀ t₀ z) = ⨍ z in S, f z := by
  rw [setAverage_eq, setAverage_eq,
    (measurePreserving_spaceTimeShift x₀ t₀).setIntegral_preimage_emb
      (measurableEmbedding_spaceTimeShift x₀ t₀),
    measureReal_def, measureReal_def,
    (measurePreserving_spaceTimeShift x₀ t₀).measure_preimage_emb
      (measurableEmbedding_spaceTimeShift x₀ t₀)]

/-- Spatial averages are invariant under translation. -/
theorem setAverage_comp_add_left (z : Vec d) (U : Set (Vec d)) (g : Vec d → ℝ) :
    ⨍ x in (z + ·) ⁻¹' U, g (z + x) = ⨍ y in U, g y := by
  rw [setAverage_eq, setAverage_eq,
    (measurePreserving_add_left volume z).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft z).measurableEmbedding,
    measureReal_def, measureReal_def,
    (measurePreserving_add_left volume z).measure_preimage_emb
      (MeasurableEquiv.addLeft z).measurableEmbedding]

/-- On `A × (a, b]` and `A × (a, b)` the restricted measures agree. -/
theorem restrict_prod_Ioc_eq_Ioo (A : Set (Vec d)) (a b : ℝ) :
    (volume : Measure (Vec d × ℝ)).restrict (A ×ˢ Ioc a b) = volume.restrict (A ×ˢ Ioo a b) :=
  Measure.restrict_congr_set (Measure.set_prod_ae_eq (ae_eq_refl A) Ioo_ae_eq_Ioc.symm)

theorem scalarRms_cylinder_translate (x₀ : Vec d) (t₀ ρ : ℝ) (f : Vec d × ℝ → ℝ) :
    scalarRms volume (parabolicCylinder d ρ) (fun z => f (spaceTimeShift x₀ t₀ z)) =
      scalarRms volume (backwardCylinder x₀ t₀ ρ) f := by
  have h := congrArg Real.sqrt (setAverage_comp_spaceTimeShift x₀ t₀
    (ball x₀ ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀) fun z => f z ^ 2)
  rw [preimage_spaceTimeShift_cylinder] at h
  unfold scalarRms parabolicCylinder backwardCylinder
  rw [← restrict_prod_Ioc_eq_Ioo]
  exact h

theorem vectorRms_cylinder_translate (x₀ : Vec d) (t₀ ρ : ℝ) (f : Vec d × ℝ → Vec d) :
    vectorRms volume (parabolicCylinder d ρ) (fun z => f (spaceTimeShift x₀ t₀ z)) =
      vectorRms volume (backwardCylinder x₀ t₀ ρ) f := by
  have h := congrArg Real.sqrt (setAverage_comp_spaceTimeShift x₀ t₀
    (ball x₀ ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀) fun z => euclideanSq (f z))
  rw [preimage_spaceTimeShift_cylinder] at h
  unfold vectorRms parabolicCylinder backwardCylinder
  rw [← restrict_prod_Ioc_eq_Ioo]
  exact h

theorem vectorRms_ball_translate (x₀ : Vec d) (R : ℝ) (f : Vec d → Vec d) :
    vectorRms volume (ball 0 R) (fun x => f (x₀ + x)) = vectorRms volume (ball x₀ R) f := by
  have h := congrArg Real.sqrt (setAverage_comp_add_left x₀ (ball x₀ R) fun y => euclideanSq (f y))
  rw [preimage_add_left_ball_self] at h
  exact h

/-! ## Translates of solutions -/

/-- **The space-time translate** `(x, s) ↦ u(x₀ + x, s + t₀)` of `u ∈ H¹_par(I × U)`, an element of
`H¹_par((I - t₀) × (U - x₀))`. -/
def parH1Translate (x₀ : Vec d) (t₀ : ℝ) {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ}
    (hI : MeasurableSet I) (u : PDE.ParH1Function U I) :
    PDE.ParH1Function ((x₀ + ·) ⁻¹' U) ((· + t₀) ⁻¹' I) :=
  E7.shiftParH1 t₀ (parH1SpaceShift x₀ hU hI u)

theorem parH1Translate_toFun (x₀ : Vec d) (t₀ : ℝ) {U : Set (Vec d)} (hU : MeasurableSet U)
    {I : Set ℝ} (hI : MeasurableSet I) (u : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    (parH1Translate x₀ t₀ hU hI u).toFun z = u.toFun (spaceTimeShift x₀ t₀ z) := rfl

theorem parH1Translate_grad (x₀ : Vec d) (t₀ : ℝ) {U : Set (Vec d)} (hU : MeasurableSet U)
    {I : Set ℝ} (hI : MeasurableSet I) (u : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    (parH1Translate x₀ t₀ hU hI u).grad z = u.grad (spaceTimeShift x₀ t₀ z) := rfl

/-- **The translate of a weak solution of `∂ₜu = ∇·G`** solves `∂ₜũ = ∇·G̃` with the translated
flux `G̃ = G(x₀ + ·, · + t₀)`. -/
theorem isParabolicFluxSolution_translate (x₀ : Vec d) (t₀ : ℝ) {U : Set (Vec d)}
    (hU : MeasurableSet U) {I : Set ℝ} (hI : MeasurableSet I) {u : PDE.ParH1Function U I}
    {G : Vec d × ℝ → Vec d} (hu : IsParabolicFluxSolution U I u G) :
    IsParabolicFluxSolution ((x₀ + ·) ⁻¹' U) ((· + t₀) ⁻¹' I) (parH1Translate x₀ t₀ hU hI u)
      (fun z => G (spaceTimeShift x₀ t₀ z)) := by
  intro φ
  set c : Vec d × ℝ := (-x₀, -t₀) with hc
  have hsc : ∀ z, spaceTimeShift x₀ t₀ z + c = z := fun z =>
    Prod.ext (show x₀ + z.1 + -x₀ = z.1 by abel) (show z.2 + t₀ + -t₀ = z.2 by ring)
  set ψ : Vec d × ℝ → ℝ := fun z => φ.toFun (z + c) with hψ
  have hψc : HasCompactSupport ψ := φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight c)
  have hψs : tsupport ψ ⊆ U ×ˢ interior I := by
    intro z hz
    have hz' : z + c ∈ tsupport φ.toFun := by
      have h := tsupport_comp_eq_preimage φ.toFun (Homeomorph.addRight c)
      have : z ∈ tsupport (φ.toFun ∘ Homeomorph.addRight c) := hz
      rw [h] at this
      exact this
    obtain ⟨h1, h2⟩ := φ.tsupport_subset hz'
    refine ⟨?_, ?_⟩
    · have h1' : x₀ + (z.1 + -x₀) ∈ U := h1
      have e : x₀ + (z.1 + -x₀) = z.1 := by abel
      rwa [e] at h1'
    · have h3 : (z + c).2 ∈ (Homeomorph.addRight t₀) ⁻¹' interior I := by
        rw [Homeomorph.preimage_interior]; exact h2
      have h4 : z.2 + -t₀ + t₀ ∈ interior I := h3
      rwa [neg_add_cancel_right] at h4
  let φ' : PDE.ParTestFunction U (interior I) :=
    ⟨ψ, φ.contDiff.comp (contDiff_id.add contDiff_const), hψc, hψs⟩
  have hT : ∀ z, PDE.parTimeDeriv ψ (spaceTimeShift x₀ t₀ z) = PDE.parTimeDeriv φ.toFun z :=
    fun z => by
      simp only [PDE.parTimeDeriv, hψ]
      rw [fderiv_comp_add_right (f := φ.toFun) c, hsc]
  have hS : ∀ z, PDE.parSpaceGrad ψ (spaceTimeShift x₀ t₀ z) = PDE.parSpaceGrad φ.toFun z :=
    fun z => by
      funext i
      simp only [PDE.parSpaceGrad, hψ]
      rw [fderiv_comp_add_right (f := φ.toFun) c, hsc]
  obtain ⟨hi, he⟩ := hu φ'
  set g : Vec d × ℝ → ℝ := fun z => -(u.toFun z * PDE.parTimeDeriv ψ z) +
    dot (G z) (PDE.parSpaceGrad ψ z) with hg
  have hgg : (fun z => -((parH1Translate x₀ t₀ hU hI u).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot (G (spaceTimeShift x₀ t₀ z)) (PDE.parSpaceGrad φ.toFun z)) =
      g ∘ spaceTimeShift x₀ t₀ := by
    funext z
    simp only [hg, Function.comp, hT, hS]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hgg, ← preimage_spaceTimeShift_prod]
    exact ((measurePreserving_spaceTimeShift x₀ t₀).integrableOn_comp_preimage
      (measurableEmbedding_spaceTimeShift x₀ t₀)).2 hi
  · rw [hgg, ← preimage_spaceTimeShift_prod]
    exact ((measurePreserving_spaceTimeShift x₀ t₀).setIntegral_preimage_emb
      (measurableEmbedding_spaceTimeShift x₀ t₀) g _).trans he

/-- **The translate of a weak solution of (8.6)** `∂ₜu - ∇·(a∇u) = ∇·F` solves the translated
equation, with the coefficient field `translate x₀ a = a(x₀ + ·)` and `F(x₀ + ·, · + t₀)`. -/
theorem isParabolicSolution_translate {Λ : ℝ} (a : CoefficientField d Λ) (x₀ : Vec d) (t₀ : ℝ)
    {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ} (hI : MeasurableSet I)
    {u : PDE.ParH1Function U I} {F : Vec d × ℝ → Vec d} (hu : IsParabolicSolution a U I u F) :
    IsParabolicSolution (translate x₀ a) ((x₀ + ·) ⁻¹' U) ((· + t₀) ⁻¹' I)
      (parH1Translate x₀ t₀ hU hI u) (fun z => F (spaceTimeShift x₀ t₀ z)) :=
  isParabolicFluxSolution_translate x₀ t₀ hU hI hu

/-- A solution on `B_R(x₀) × (t₀ - S, t₀]` translates to a solution on `B_R × (-S, 0]`. -/
theorem exists_translate_solution {Λ : ℝ} (a : CoefficientField d Λ) (x₀ : Vec d) (t₀ R S : ℝ)
    (u : PDE.ParH1Function (ball x₀ R) (Ioc (t₀ - S) t₀)) (F : Vec d × ℝ → Vec d)
    (hu : IsParabolicSolution a (ball x₀ R) (Ioc (t₀ - S) t₀) u F) :
    ∃ v : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-S) 0),
      (∀ z, v.toFun z = u.toFun (spaceTimeShift x₀ t₀ z)) ∧
      (∀ z, v.grad z = u.grad (spaceTimeShift x₀ t₀ z)) ∧
      IsParabolicSolution (translate x₀ a) (ball 0 R) (Ioc (-S) 0) v
        (fun z => F (spaceTimeShift x₀ t₀ z)) := by
  rw [← preimage_add_left_ball_self x₀ R, ← preimage_add_const_Ioc_top t₀ S]
  exact ⟨parH1Translate x₀ t₀ (measurableSet_ball' x₀ R) measurableSet_Ioc u, fun _ => rfl,
    fun _ => rfl, isParabolicSolution_translate a x₀ t₀ _ _ hu⟩

/-! ## Translation invariance of the normalized `H⁻¹` norm -/

theorem negativeSobolevOneNorm_comp_add_le (z : Vec d) (p : ℝ) (U : Set (Vec d))
    (f : Vec d → ℝ) (F : Vec d → Vec d) :
    negativeSobolevOneNorm p ((z + ·) ⁻¹' U) (fun x => f (z + x)) (fun x => F (z + x)) ≤
      negativeSobolevOneNorm p U f F := by
  refine iSup_le fun ⟨ψ, hψ, hψ1⟩ => ?_
  set χ : Vec d → ℝ := fun y => ψ (-z + y) with hχ
  have hgrad : ∀ i y, coordinateDerivative i χ y = coordinateDerivative i ψ (-z + y) :=
    fun i y => by
      simp only [coordinateDerivative, hχ]
      rw [fderiv_comp_add_left (f := ψ) (-z)]
  have hχT : IsSpatialTest U χ := by
    refine ⟨hψ.1.comp (contDiff_const.add contDiff_id),
      hψ.2.1.comp_homeomorph (Homeomorph.addLeft (-z)), fun y hy => ?_⟩
    have h := tsupport_comp_eq_preimage ψ (Homeomorph.addLeft (-z))
    have hy' : y ∈ tsupport (ψ ∘ Homeomorph.addLeft (-z)) := hy
    rw [h] at hy'
    have h1 : z + (-z + y) ∈ U := hψ.2.2 hy'
    rwa [add_neg_cancel_left] at h1
  have hset : PDE.translateSet z ((z + ·) ⁻¹' U) = U := by
    ext x
    rw [PDE.mem_translateSet_iff_sub_mem]
    simp
  have hmean : ∀ (q : ℝ≥0∞) (h : Vec d → ℝ), Continuous h →
      PDE.eLpMeanNormOn U q (fun y => h (-z + y)) = PDE.eLpMeanNormOn ((z + ·) ⁻¹' U) q h :=
    fun q h hc => by
      have := PDE.eLpMeanNormOn_comp_subRight_translateSet z ((z + ·) ⁻¹' U) q h
        hc.aestronglyMeasurable
      rw [hset] at this
      simpa only [sub_eq_neg_add] using this
  have hnorm : ∀ q : ℝ≥0∞,
      sobolevOneTestNorm q U χ = sobolevOneTestNorm q ((z + ·) ⁻¹' U) ψ := fun q => by
    unfold sobolevOneTestNorm
    have hdχ : ∀ i, coordinateDerivative i χ = fun y => coordinateDerivative i ψ (-z + y) :=
      fun i => funext (hgrad i)
    simp_rw [hdχ]
    rw [measure_preimage_add, hmean q ψ hψ.1.continuous]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmean q _ (continuous_coordinateDerivative (hψ.1.of_le (by simp)) i)]
  have hpair : distributionPairing U f F χ =
      distributionPairing ((z + ·) ⁻¹' U) (fun x => f (z + x)) (fun x => F (z + x)) ψ := by
    unfold distributionPairing
    rw [← setAverage_comp_add_left z U]
    congr 1
    funext x
    have e1 : χ (z + x) = ψ x := by simp [hχ]
    have e2 : gradient χ (z + x) = gradient ψ x := by
      funext i
      simp only [gradient, hgrad, neg_add_cancel_left]
    rw [e1, e2]
  refine le_iSup_of_le ⟨χ, hχT, by rw [hnorm]; exact hψ1⟩ (le_of_eq ?_)
  rw [hpair]

/-- **The normalized `H⁻¹` norm is translation invariant.** -/
theorem negativeSobolevOneNorm_comp_add (z : Vec d) (p : ℝ) (U : Set (Vec d))
    (f : Vec d → ℝ) (F : Vec d → Vec d) :
    negativeSobolevOneNorm p ((z + ·) ⁻¹' U) (fun x => f (z + x)) (fun x => F (z + x)) =
      negativeSobolevOneNorm p U f F := by
  refine le_antisymm (negativeSobolevOneNorm_comp_add_le z p U f F) ?_
  have h := negativeSobolevOneNorm_comp_add_le (-z) p ((z + ·) ⁻¹' U) (fun x => f (z + x))
    (fun x => F (z + x))
  have hU : (-z + ·) ⁻¹' ((z + ·) ⁻¹' U) = U := by
    ext x
    simp
  simp only [add_neg_cancel_left] at h
  rwa [hU] at h

/-- The norm of `L²(I; H⁻¹(U))` is invariant under the space-time translation. -/
theorem timeNegativeSobolevNorm_translate (x₀ : Vec d) (t₀ R S : ℝ) (F : Vec d × ℝ → Vec d) :
    timeNegativeSobolevNorm (Ioc (-S) 0) (ball 0 R) (fun z => F (spaceTimeShift x₀ t₀ z)) =
      timeNegativeSobolevNorm (Ioc (t₀ - S) t₀) (ball x₀ R) F := by
  unfold timeNegativeSobolevNorm
  have hvol : volume (Ioc (-S) (0 : ℝ)) = volume (Ioc (t₀ - S) t₀) := by
    rw [Real.volume_Ioc, Real.volume_Ioc]
    congr 1
    ring
  have hslice : ∀ t : ℝ, negativeSobolevOneNorm 2 (ball 0 R) (fun _ => 0)
      (fun x => F (spaceTimeShift x₀ t₀ (x, t))) =
      negativeSobolevOneNorm 2 (ball x₀ R) (fun _ => 0) (fun x => F (x, t + t₀)) := fun t => by
    rw [← preimage_add_left_ball_self x₀ R]
    exact negativeSobolevOneNorm_comp_add x₀ 2 (ball x₀ R) (fun _ => 0) (fun x => F (x, t + t₀))
  have hint : ∫⁻ t in Ioc (-S) 0, negativeSobolevOneNorm 2 (ball 0 R) (fun _ => 0)
      (fun x => F (spaceTimeShift x₀ t₀ (x, t))) ^ 2 =
      ∫⁻ t in Ioc (t₀ - S) t₀,
        negativeSobolevOneNorm 2 (ball x₀ R) (fun _ => 0) (fun x => F (x, t)) ^ 2 := by
    simp_rw [hslice]
    rw [← preimage_add_const_Ioc_top t₀ S]
    exact (measurePreserving_add_right volume t₀).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight t₀)
      (fun t => negativeSobolevOneNorm 2 (ball x₀ R) (fun _ => 0) (fun x => F (x, t)) ^ 2) _
  rw [hvol, hint]

/-! ## Lemmas 8.1 and 8.2 at the centre `(t₀, x₀)` -/

/-- **Lemma 8.1 at the centre `(t₀, x₀)`** (the constant `C(d, Λ)` of `lemma_8_1`). For `r > 0`,
`u ∈ H¹_par(B_{2r}(x₀) × (t₀ - 4r², t₀])` and `u* = ∇·F` with `∂ₜu - ∇·(a∇u) = u*` there:
(8.8) `‖∇u‖_{L̲²(Q_r(t₀,x₀))} ≤ C r⁻¹ ‖u‖_{L̲²(Q_{2r}(t₀,x₀))} + C ‖u*‖_{L̲²(H̲⁻¹)}`, and (8.9) (as
corrected in `lemma_8_1`) for every `s ∈ (t₀ - r², t₀]`. -/
theorem lemma_8_1_at {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (x₀ : Vec d) (t₀ r : ℝ), 0 < r →
      ∀ (u : PDE.ParH1Function (ball x₀ (2 * r)) (Ioc (t₀ - (2 * r) ^ 2) t₀))
        (F : Vec d × ℝ → Vec d),
      (∀ i, MemLp (fun z => F z i) 2
        (volume.restrict (ball x₀ (2 * r) ×ˢ Ioc (t₀ - (2 * r) ^ 2) t₀))) →
      IsParabolicSolution a (ball x₀ (2 * r)) (Ioc (t₀ - (2 * r) ^ 2) t₀) u F →
      ENNReal.ofReal (vectorRms volume (backwardCylinder x₀ t₀ r) u.grad) ≤
          ENNReal.ofReal (C * r⁻¹ * scalarRms volume (backwardCylinder x₀ t₀ (2 * r)) u.toFun) +
            ENNReal.ofReal C *
              timeNegativeSobolevNorm (Ioc (t₀ - (2 * r) ^ 2) t₀) (ball x₀ (2 * r)) F ∧
        ∀ s ∈ Ioc (t₀ - r ^ 2) t₀,
          ENNReal.ofReal (scalarRms volume (ball x₀ r) fun x => u.toFun (x, s)) ≤
            ENNReal.ofReal (C * r * vectorRms volume (backwardCylinder x₀ t₀ (2 * r)) u.grad) +
              ENNReal.ofReal (C * scalarRms volume (backwardCylinder x₀ t₀ (2 * r)) u.toFun) +
              ENNReal.ofReal (C * r) *
                timeNegativeSobolevNorm (Ioc (t₀ - (2 * r) ^ 2) t₀) (ball x₀ (2 * r)) F := by
  obtain ⟨C, hC, h81⟩ := lemma_8_1 (d := d) hΛ hd
  refine ⟨C, hC, fun a x₀ t₀ r hr u F hF hu => ?_⟩
  obtain ⟨v, hvf, hvg, hv⟩ := exists_translate_solution a x₀ t₀ (2 * r) ((2 * r) ^ 2) u F hu
  have hF' : ∀ i, MemLp (fun z => F (spaceTimeShift x₀ t₀ z) i) 2
      (volume.restrict (parabolicCylinder d (2 * r))) := fun i => by
    have := (hF i).comp_measurePreserving
      ((measurePreserving_spaceTimeShift x₀ t₀).restrict_preimage
        ((measurableSet_ball' x₀ (2 * r)).prod measurableSet_Ioc))
    rwa [preimage_spaceTimeShift_cylinder] at this
  have h := h81 (translate x₀ a) r hr v (fun z => F (spaceTimeShift x₀ t₀ z)) hF' hv
  have hvf' : v.toFun = fun z => u.toFun (spaceTimeShift x₀ t₀ z) := funext hvf
  have hvg' : v.grad = fun z => u.grad (spaceTimeShift x₀ t₀ z) := funext hvg
  rw [hvf', hvg', vectorRms_cylinder_translate, scalarRms_cylinder_translate,
    vectorRms_cylinder_translate, timeNegativeSobolevNorm_translate] at h
  refine ⟨h.1, fun s hs => ?_⟩
  have hs' : s - t₀ ∈ Ioc (-r ^ 2) (0 : ℝ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2 := h.2 (s - t₀) hs'
  have e : scalarRms volume (ball (0 : Vec d) r)
      (fun x => u.toFun (spaceTimeShift x₀ t₀ (x, s - t₀))) =
      scalarRms volume (ball x₀ r) fun x => u.toFun (x, s) := by
    simp only [spaceTimeShift, sub_add_cancel]
    exact scalarRms_translate_ball x₀ r fun x => u.toFun (x, s)
  rwa [e] at h2

/-- **Lemma 8.2 at the centre `(t₀, x₀)`** (the constant `C(d, Λ)` of `lemma_8_2`): for every
time-independent coefficient field `a`, every `R > 0` and every solution
`u ∈ H¹_par(B_{2R}(x₀) × (t₀ - 4R², t₀])` of `∂ₜu - ∇·(a∇u) = 0`,
`‖∇u(t, ·)‖_{L̲²(B_R(x₀))} ≤ C ‖∇u‖_{L̲²(Q_{2R}(t₀,x₀))}` for almost every `t ∈ (t₀ - R², t₀]`. -/
theorem lemma_8_2_at (d : ℕ) (Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (x₀ : Vec d) (t₀ R : ℝ), 0 < R →
      ∀ u : PDE.ParH1Function (ball x₀ (2 * R)) (Ioc (t₀ - (2 * R) ^ 2) t₀),
        IsParabolicSolution a (ball x₀ (2 * R)) (Ioc (t₀ - (2 * R) ^ 2) t₀) u (fun _ => 0) →
          ∀ᵐ t ∂(volume.restrict (Ioc (t₀ - R ^ 2) t₀)),
            vectorRms volume (ball x₀ R) (fun x => u.grad (x, t)) ≤
              C * vectorRms volume (backwardCylinder x₀ t₀ (2 * R)) u.grad := by
  obtain ⟨C, hC, h82⟩ := lemma_8_2 d Λ
  refine ⟨C, hC, fun a x₀ t₀ R hR u hu => ?_⟩
  obtain ⟨v, -, hvg, hv⟩ :=
    exists_translate_solution a x₀ t₀ (2 * R) ((2 * R) ^ 2) u (fun _ => 0) hu
  have h := h82 (translate x₀ a) R hR v hv
  have hvg' : v.grad = fun z => u.grad (spaceTimeShift x₀ t₀ z) := funext hvg
  have hmp : MeasurePreserving (fun t : ℝ => t + -t₀) (volume.restrict (Ioc (t₀ - R ^ 2) t₀))
      (volume.restrict (Ioc (-R ^ 2) 0)) := by
    have hpre : (· + -t₀) ⁻¹' Ioc (-R ^ 2) (0 : ℝ) = Ioc (t₀ - R ^ 2) t₀ := by
      ext s
      simp only [mem_preimage, mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have := (measurePreserving_add_right (volume : Measure ℝ) (-t₀)).restrict_preimage
      (measurableSet_Ioc (a := -R ^ 2) (b := (0 : ℝ)))
    rwa [hpre] at this
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with t ht
  rw [hvg', vectorRms_cylinder_translate] at ht
  have e : vectorRms volume (ball (0 : Vec d) R)
      (fun x => u.grad (spaceTimeShift x₀ t₀ (x, t + -t₀))) =
      vectorRms volume (ball x₀ R) fun x => u.grad (x, t) := by
    simp only [spaceTimeShift, neg_add_cancel_right]
    exact vectorRms_ball_translate x₀ R fun x => u.grad (x, t)
  rwa [e] at ht

end QSH
