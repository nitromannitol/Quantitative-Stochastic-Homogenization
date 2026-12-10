import QuantitativeStochasticHomogenization.AppE.GreenSemigroup
import QuantitativeStochasticHomogenization.AppE.GreenUniqueness
import EllipticRegularity.Parabolic.NashLower.Restrict
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# Translation covariance of the parabolic Green function

`parabolicGreenFunction_translate`: if `P` is a parabolic Green function of `a` and `P'` one of the
translated field `T_z a = a(z + ·)` (`translate`), then `P'(t, x, y) = P(t, z + x, z + y)` for every
`t > 0` and all `x, y`. This is a LIBRARY theorem (no numbered result of the book). Filled gap:
the proof of Lemma 9.7 uses, without proof, that `y ↦ E[u(t, y)]` is `ℤ^d`-periodic (AKM.txt 22210)
and that `y ↦ u(t, y)` is `ℤ^d`-stationary (AKM.txt 22221); both rest on this covariance of the
Green function under the translations (0.9) of the coefficient field.

Proof: `(t, x, y) ↦ P(t, z + x, z + y)`, with the shifted gradients, satisfies every clause of
`IsParabolicGreenFunction (T_z a)`; then `parabolicGreenFunction_unique`. For the equations (E.1),
(E.2): a solution on `B_{R + |z|} × [t₀, t₁]` restricts to `B_R(z) × [t₀, t₁]`
(`PDE.Parabolic.NashLower.restrictParH1`), and its spatial translate `w ↦ v(z + w)` is a solution of
the translated equation on `B_R × [t₀, t₁]` (`parH1SpaceShift`,
`isParabolicSolution_parH1SpaceShift`).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

section SpaceShift

/-- The spatial translation `(x, τ) ↦ (z + x, τ)` preserves the Lebesgue measure. -/
theorem measurePreserving_spaceShift (z : Vec d) :
    MeasurePreserving (fun w : Vec d × ℝ => (z + w.1, w.2)) volume volume :=
  (measurePreserving_add_left volume z).prod (MeasurePreserving.id volume)

/-- The spatial translation as a measurable equivalence. -/
def spaceShiftEquiv (z : Vec d) : Vec d × ℝ ≃ᵐ Vec d × ℝ :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.addLeft z) (MeasurableEquiv.refl _)

theorem spaceShiftEquiv_apply (z : Vec d) (w : Vec d × ℝ) :
    spaceShiftEquiv z w = (z + w.1, w.2) := rfl

theorem measurableEmbedding_spaceShift (z : Vec d) :
    MeasurableEmbedding (fun w : Vec d × ℝ => (z + w.1, w.2)) :=
  (spaceShiftEquiv z).measurableEmbedding

theorem preimage_spaceShift (z : Vec d) (U : Set (Vec d)) (I : Set ℝ) :
    (fun w : Vec d × ℝ => (z + w.1, w.2)) ⁻¹' (U ×ˢ I) = ((z + ·) ⁻¹' U) ×ˢ I := by
  ext w
  simp

/-- Restriction of `x ↦ z + x` from `(z + ·)⁻¹' U` to `U`, measure preserving. -/
theorem measurePreserving_addLeft_restrict (z : Vec d) {U : Set (Vec d)} (hU : MeasurableSet U) :
    MeasurePreserving (fun x : Vec d => z + x) (volume.restrict ((z + ·) ⁻¹' U))
      (volume.restrict U) :=
  (measurePreserving_add_left volume z).restrict_preimage hU

/-- A spatial translate of a function of `L²_c(U)`. -/
theorem isL2c_comp_neg_add {U : Set (Vec d)} (hU : MeasurableSet U) (z : Vec d)
    {ψ : Vec d → ℝ} (hψ : PDE.IsL2c ((z + ·) ⁻¹' U) ψ) :
    PDE.IsL2c U (fun x => ψ (-z + x)) := by
  obtain ⟨hL2, K, hK, hKU, hK0⟩ := hψ
  refine ⟨?_, (z + ·) '' K, hK.image (continuous_const.add continuous_id), ?_, ?_⟩
  · have hmp : MeasurePreserving (fun x : Vec d => -z + x) (volume.restrict U)
        (volume.restrict ((z + ·) ⁻¹' U)) := by
      have := (measurePreserving_add_left (volume : Measure (Vec d)) (-z)).restrict_preimage
        (measurableSet_preimage (measurable_const_add z) hU)
      convert this using 2
      ext x
      simp
    exact hL2.comp_measurePreserving hmp
  · rintro _ ⟨x, hx, rfl⟩
    exact hKU hx
  · intro x hx
    apply hK0
    intro hxK
    exact hx ⟨-z + x, hxK, by simp⟩

/-- The spatial translate `(x, τ) ↦ u(z + x, τ)` of a function of `H¹_par(I × U)`, an element of
`H¹_par(I × ((z + ·)⁻¹' U))`. -/
def parH1SpaceShift (z : Vec d) {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ}
    (hI : MeasurableSet I) (u : PDE.ParH1Function U I) :
    PDE.ParH1Function ((z + ·) ⁻¹' U) I where
  toFun w := u.toFun (z + w.1, w.2)
  grad w := u.grad (z + w.1, w.2)
  memL2 := by
    have := u.memL2.comp_measurePreserving
      ((measurePreserving_spaceShift (d := d) z).restrict_preimage (hU.prod hI))
    rwa [preimage_spaceShift] at this
  gradMemL2 i := by
    have := (u.gradMemL2 i).comp_measurePreserving
      ((measurePreserving_spaceShift (d := d) z).restrict_preimage (hU.prod hI))
    rwa [preimage_spaceShift] at this
  sliceWeakGradient := by
    filter_upwards [u.sliceWeakGradient] with τ hτ
    have h := hτ.translate (-z)
    have hset : PDE.translateSet (-z) U = (z + ·) ⁻¹' U := by
      ext x
      rw [PDE.mem_translateSet_iff_sub_mem]
      simp [sub_eq_add_neg, add_comm]
    rw [hset] at h
    convert h using 2 with x x
    · simp [PDE.parSlice, sub_eq_add_neg, add_comm]
    · simp [PDE.parSlice, sub_eq_add_neg, add_comm]
  sliceL2loc τ hτ K hK hKU := by
    have hK' : IsCompact ((z + ·) '' K) := hK.image (continuous_const.add continuous_id)
    have hsub : (z + ·) '' K ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩
      exact hKU hx
    have h := u.sliceL2loc τ hτ _ hK' hsub
    have hpre : (z + ·) ⁻¹' ((z + ·) '' K) = K := by
      ext x
      simp
    have hmp := (measurePreserving_add_left (volume : Measure (Vec d)) z).restrict_preimage
      hK'.measurableSet
    rw [hpre] at hmp
    exact h.comp_measurePreserving hmp
  weakCont ψ hψ := by
    have hc := u.weakCont _ (isL2c_comp_neg_add hU z hψ)
    have heq : (fun τ => ∫ x in (z + ·) ⁻¹' U, u.toFun (z + x, τ) * ψ x) =
        fun τ => ∫ x in U, u.toFun (x, τ) * ψ (-z + x) := by
      funext τ
      have := (measurePreserving_add_left (volume : Measure (Vec d)) z).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft z).measurableEmbedding (fun x => u.toFun (x, τ) * ψ (-z + x)) U
      simpa using this
    simpa [heq] using hc

theorem parH1SpaceShift_toFun (z : Vec d) {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ}
    (hI : MeasurableSet I) (u : PDE.ParH1Function U I) (w : Vec d × ℝ) :
    (parH1SpaceShift z hU hI u).toFun w = u.toFun (z + w.1, w.2) := rfl

theorem parH1SpaceShift_grad (z : Vec d) {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ}
    (hI : MeasurableSet I) (u : PDE.ParH1Function U I) (w : Vec d × ℝ) :
    (parH1SpaceShift z hU hI u).grad w = u.grad (z + w.1, w.2) := rfl

/-- **The spatial translate of a weak solution** of `(∂ₜ - ∇·a∇)u = 0` in `I × U` is a weak
solution of the translated equation `(∂ₜ - ∇·(T_z a)∇)ũ = 0` in `I × ((z + ·)⁻¹' U)`. -/
theorem isParabolicSolution_parH1SpaceShift {Λ : ℝ} (a : CoefficientField d Λ) (z : Vec d)
    {U : Set (Vec d)} (hU : MeasurableSet U) {I : Set ℝ} (hI : MeasurableSet I)
    {u : PDE.ParH1Function U I} (hu : IsParabolicSolution a U I u (fun _ => 0)) :
    IsParabolicSolution (translate z a) ((z + ·) ⁻¹' U) I (parH1SpaceShift z hU hI u)
      (fun _ => 0) := by
  intro φ
  set c : Vec d × ℝ := (-z, 0) with hc
  have hfun : (fun w : Vec d × ℝ => φ.toFun (-z + w.1, w.2)) = fun w => φ.toFun (w + c) := by
    funext w
    congr 1
    ext <;> simp [hc, add_comm]
  have hsupp : tsupport (fun w : Vec d × ℝ => φ.toFun (-z + w.1, w.2)) ⊆ U ×ˢ interior I := by
    rw [hfun, show (fun w => φ.toFun (w + c)) = φ.toFun ∘ (Homeomorph.addRight c) from rfl,
      tsupport_comp_eq_preimage]
    intro w hw
    have h1 := φ.tsupport_subset hw
    simp only [Homeomorph.coe_addRight, mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add, hc,
      add_zero] at h1
    refine ⟨?_, h1.2⟩
    have := h1.1
    simpa [add_comm, add_assoc] using this
  let ψ : PDE.ParTestFunction U (interior I) :=
    { toFun := fun w => φ.toFun (-z + w.1, w.2)
      contDiff := φ.contDiff.comp (by fun_prop)
      hasCompactSupport := by
        rw [hfun, show (fun w => φ.toFun (w + c)) = φ.toFun ∘ (Homeomorph.addRight c) from rfl]
        exact φ.hasCompactSupport.comp_homeomorph _
      tsupport_subset := hsupp }
  obtain ⟨hint, h0⟩ := hu ψ
  have hder : ∀ w : Vec d × ℝ, fderiv ℝ ψ.toFun (z + w.1, w.2) = fderiv ℝ φ.toFun w := by
    intro w
    show fderiv ℝ (fun v : Vec d × ℝ => φ.toFun (-z + v.1, v.2)) (z + w.1, w.2) = _
    rw [hfun, fderiv_comp_add_right]
    congr 1
    ext <;> simp [hc]
  set F : Vec d × ℝ → ℝ := fun w => -(u.toFun w * PDE.parTimeDeriv ψ.toFun w) +
    dot ((a w.1).mulVec (u.grad w) + (fun _ => (0 : Vec d)) w) (PDE.parSpaceGrad ψ.toFun w) with hF
  have heq : ∀ w : Vec d × ℝ,
      -((parH1SpaceShift z hU hI u).toFun w * PDE.parTimeDeriv φ.toFun w) +
        dot (((translate z a) w.1).mulVec ((parH1SpaceShift z hU hI u).grad w) +
          (fun _ => (0 : Vec d)) w) (PDE.parSpaceGrad φ.toFun w) = F (z + w.1, w.2) := by
    intro w
    simp only [hF]
    unfold PDE.parTimeDeriv PDE.parSpaceGrad
    simp only [hder, parH1SpaceShift_toFun, parH1SpaceShift_grad]
    rfl
  have hmp := measurePreserving_spaceShift (d := d) z
  have hemb := measurableEmbedding_spaceShift (d := d) z
  have hS := preimage_spaceShift z U I
  refine ⟨?_, ?_⟩
  · have := (hmp.integrableOn_comp_preimage hemb).2 hint
    rw [hS] at this
    exact this.congr_fun (fun w _ => (heq w).symm)
      ((measurableSet_preimage (measurable_const_add z) hU).prod hI)
  · have := hmp.setIntegral_preimage_emb hemb F (U ×ˢ I)
    rw [hS] at this
    simp_rw [heq]
    rw [this, h0]

end SpaceShift

section Green

variable {Λ : ℝ}

/-- **A spatial translate of a solution in `(0, ∞) × ℝ^d`**: if `(∂ₜ - ∇·a∇)v = 0` in
`(0, ∞) × ℝ^d`, then `w ↦ v(z + w.1, w.2)` solves the equation of `T_z a`. On `B_R × [t₀, t₁]`:
restrict the solution on `B_{R + |z|} × [t₀, t₁]` to `B_R(z) × [t₀, t₁]` and translate. -/
theorem isHalfSpaceParabolicSolution_translate (a : CoefficientField d Λ) (z : Vec d)
    {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d} (hv : IsHalfSpaceParabolicSolution a v Dv) :
    IsHalfSpaceParabolicSolution (translate z a) (fun w => v (z + w.1, w.2))
      (fun w => Dv (z + w.1, w.2)) := by
  intro R hR t₀ t₁ ht₀ ht₀₁
  have hz : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _
  obtain ⟨u, hu, hsol⟩ := hv (R + euclideanNorm z) (by linarith) t₀ t₁ ht₀ ht₀₁
  -- `B_R(z) ⊆ B_{R + |z|}`
  have hsub : ball z R ⊆ ball (0 : Vec d) (R + euclideanNorm z) := by
    intro x hx
    have hx' : euclideanNorm (x - z) < R := hx
    show euclideanNorm (x - 0) < R + euclideanNorm z
    calc euclideanNorm (x - 0) = euclideanNorm ((x - z) + z) := by rw [sub_zero, sub_add_cancel]
      _ ≤ euclideanNorm (x - z) + euclideanNorm z := euclideanNorm_add_le _ _
      _ < R + euclideanNorm z := by linarith
  -- `(z + ·)⁻¹' B_R(z) = B_R`
  have hball : (z + ·) ⁻¹' ball z R = ball (0 : Vec d) R := by
    ext x
    show euclideanNorm (z + x - z) < R ↔ euclideanNorm (x - 0) < R
    rw [add_sub_cancel_left, sub_zero]
  have hmeas : MeasurableSet (ball z R) := by
    rw [ball_eq_euclideanBall z hR]
    exact PDE.measurableSet_euclideanBall z R
  -- the restriction to `B_R(z) × [t₀, t₁]` is a solution
  have hsol₁ : IsParabolicSolution a (ball z R) (Icc t₀ t₁)
      (PDE.Parabolic.NashLower.restrictParH1 hsub (subset_refl (Icc t₀ t₁)) u) (fun _ => 0) := by
    intro φ
    obtain ⟨hint, hzero⟩ := PDE.Parabolic.NashLower.isParabolicWeakSolution_restrict hsub
      (subset_refl _) (isParabolicWeakSolution_of_isParabolicSolution a hsol) φ
    have hfun : ∀ w : PDE.ParH1Function (ball z R) (Icc t₀ t₁),
        PDE.parWeakIntegrand (fun p : Vec d × ℝ => a p.1) w φ.toFun =
          fun p => -(w.toFun p * PDE.parTimeDeriv φ.toFun p) +
            dot ((a p.1).mulVec (w.grad p) + (fun _ => (0 : Vec d)) p)
              (PDE.parSpaceGrad φ.toFun p) := by
      intro w
      funext p
      simp only [PDE.parWeakIntegrand, add_zero]
      rfl
    rw [hfun] at hint hzero
    exact ⟨hint, hzero⟩
  -- its spatial translate is a solution of the translated equation on `B_R × [t₀, t₁]`
  rw [← hball]
  refine ⟨parH1SpaceShift z hmeas measurableSet_Icc
      (PDE.Parabolic.NashLower.restrictParH1 hsub (subset_refl (Icc t₀ t₁)) u),
    fun w hw => hu (z + w.1, w.2) ⟨hsub (show z + w.1 ∈ ball z R from hw.1), hw.2⟩,
    isParabolicSolution_parH1SpaceShift a z hmeas measurableSet_Icc hsol₁⟩

/-- **A spatial translate of an initial Dirac trace**: `v(0, ·) = δ_{z + y}` gives
`v(0, z + ·) = δ_y`. -/
theorem hasInitialDirac_translate (z y : Vec d) {v : Vec d × ℝ → ℝ}
    (hv : HasInitialDirac v (z + y)) : HasInitialDirac (fun w => v (z + w.1, w.2)) y := by
  intro φ hφ hc
  have h := hv (fun x => φ (-z + x)) (hφ.comp (continuous_const.add continuous_id))
    (hc.comp_homeomorph (Homeomorph.addLeft (-z)))
  simp only [neg_add_cancel_left] at h
  refine Tendsto.congr (fun t => ?_) h
  have := integral_add_left_eq_self (μ := volume) (fun x => v (x, t) * φ (-z + x)) z
  simp only [neg_add_cancel_left] at this
  exact this.symm

/-- **The translate of a parabolic Green function**: if `P` is a parabolic Green function of `a`,
then `(t, x, y) ↦ P(t, z + x, z + y)` (with the translated gradients) is one of `T_z a`. -/
theorem isParabolicGreenFunction_translate (a : CoefficientField d Λ) (z : Vec d)
    {P : ℝ → Vec d → Vec d → ℝ} {DxP DyP : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DxP DyP) :
    IsParabolicGreenFunction (translate z a) (fun t x y => P t (z + x) (z + y))
      (fun t x y => DxP t (z + x) (z + y)) (fun t x y => DyP t (z + x) (z + y)) where
  continuousOn := by
    refine hP.continuousOn.comp
      (f := fun p : ℝ × Vec d × Vec d => (p.1, z + p.2.1, z + p.2.2))
      (Continuous.continuousOn (by fun_prop)) ?_
    intro p hp
    exact ⟨hp.1, mem_univ _⟩
  nonneg t ht x y := hP.nonneg t ht _ _
  solves_fst y := isHalfSpaceParabolicSolution_translate a z (hP.solves_fst (z + y))
  initial_fst y := hasInitialDirac_translate z y (hP.initial_fst (z + y))
  solves_snd x := isHalfSpaceParabolicSolution_translate a z (hP.solves_snd (z + x))
  initial_snd x := hasInitialDirac_translate z x (hP.initial_snd (z + x))
  symm t ht x y := hP.symm t ht _ _
  mass_fst t ht y :=
    (lintegral_add_left_eq_self (μ := volume) (fun x => ENNReal.ofReal |P t x (z + y)|)
      z).trans (hP.mass_fst t ht _)
  mass_snd t ht x :=
    (lintegral_add_left_eq_self (μ := volume) (fun y => ENNReal.ofReal |P t (z + x) y|)
      z).trans (hP.mass_snd t ht _)

/-- **Translation covariance of the parabolic Green function** (library theorem): if `P` is a
parabolic Green function of `a` and `P'` one of `T_z a = a(z + ·)`, then
`P'(t, x, y) = P(t, z + x, z + y)` for every `t > 0` and all `x, y`. Filled gap: the book uses it
without proof for the `ℤ^d`-periodicity of `y ↦ E[u(t, y)]` (AKM.txt 22210) and the
`ℤ^d`-stationarity of `y ↦ u(t, y)` (AKM.txt 22221) in the proof of Lemma 9.7. Proof: the
translate of `P` is a Green function of `T_z a` (`isParabolicGreenFunction_translate`), and the
Green function is unique (`parabolicGreenFunction_unique`). -/
theorem parabolicGreenFunction_translate (a : CoefficientField d Λ) (z : Vec d)
    {P P' : ℝ → Vec d → Vec d → ℝ} {DxP DyP DxP' DyP' : ℝ → Vec d → Vec d → Vec d}
    (hP : IsParabolicGreenFunction a P DxP DyP)
    (hP' : IsParabolicGreenFunction (translate z a) P' DxP' DyP') {t : ℝ} (ht : 0 < t)
    (x y : Vec d) : P' t x y = P t (z + x) (z + y) :=
  parabolicGreenFunction_unique d Λ (translate z a) P' _ DxP' DyP' _ _ hP'
    (isParabolicGreenFunction_translate a z hP) t ht x y

end Green

end QSH
