import QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions

/-!
# Time translates of parabolic solutions

For the assembly of the interior parabolic Meyers estimate: the time translate
`(x, t) ↦ u(x, t + c)` of `u ∈ H¹_par(U × I)` is in `H¹_par(U × J)` with `J = I - c`, and the time
translate of a weak solution of `∂ₜu = ∇·G` in `U × I` is a weak solution of
`∂ₜv = ∇·G(·, · + c)` in `U × J`. The coefficient fields of Section 8.1 do not depend on time, so
the translate of a solution of `∂ₜu - ∇·(a∇u) = ∇·F` solves the same equation with `F(·, · + c)`.
This is the general form of `parH1Shift` (`AppE/GreenSemigroup.lean`, `U = ℝ^d`, `I` closed).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The time translation `(x, t) ↦ (x, t + c)` preserves the Lebesgue measure. -/
theorem measurePreserving_timeShift' (c : ℝ) :
    MeasurePreserving (fun z : Vec d × ℝ => (z.1, z.2 + c)) volume volume :=
  (MeasurePreserving.id volume).prod (measurePreserving_add_right volume c)

theorem measurableEmbedding_timeShift' (c : ℝ) :
    MeasurableEmbedding (fun z : Vec d × ℝ => (z.1, z.2 + c)) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Vec d))
    (MeasurableEquiv.addRight c)).measurableEmbedding

theorem preimage_timeShift_prod (c : ℝ) (U : Set (Vec d)) (I : Set ℝ) :
    (fun z : Vec d × ℝ => (z.1, z.2 + c)) ⁻¹' (U ×ˢ I) = U ×ˢ ((fun t => t + c) ⁻¹' I) := by
  ext z
  simp

/-- The time translate `(x, t) ↦ u(x, t + c)` of `u ∈ H¹_par(U × I)`, in `H¹_par(U × (I - c))`. -/
def parH1TimeShift (c : ℝ) {U : Set (Vec d)} {I : Set ℝ} (hU : MeasurableSet U)
    (hI : MeasurableSet I) (u : PDE.ParH1Function U I) :
    PDE.ParH1Function U ((fun t => t + c) ⁻¹' I) where
  toFun z := u.toFun (z.1, z.2 + c)
  grad z := u.grad (z.1, z.2 + c)
  memL2 := by
    have := u.memL2.comp_measurePreserving
      ((measurePreserving_timeShift' (d := d) c).restrict_preimage (hU.prod hI))
    rwa [preimage_timeShift_prod] at this
  gradMemL2 i := by
    have := (u.gradMemL2 i).comp_measurePreserving
      ((measurePreserving_timeShift' (d := d) c).restrict_preimage (hU.prod hI))
    rwa [preimage_timeShift_prod] at this
  sliceWeakGradient := by
    have hmt : MeasurePreserving (fun τ : ℝ => τ + c)
        (volume.restrict ((fun t => t + c) ⁻¹' I)) (volume.restrict I) :=
      (measurePreserving_add_right (volume : Measure ℝ) c).restrict_preimage hI
    exact hmt.quasiMeasurePreserving.ae u.sliceWeakGradient
  sliceL2loc τ hτ K hK hKU := u.sliceL2loc (τ + c) hτ K hK hKU
  weakCont ψ hψ :=
    (u.weakCont ψ hψ).comp (continuous_id.add continuous_const).continuousOn fun _ hτ => hτ

theorem parH1TimeShift_toFun (c : ℝ) {U : Set (Vec d)} {I : Set ℝ} (hU : MeasurableSet U)
    (hI : MeasurableSet I) (u : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    (parH1TimeShift c hU hI u).toFun z = u.toFun (z.1, z.2 + c) := rfl

theorem parH1TimeShift_grad (c : ℝ) {U : Set (Vec d)} {I : Set ℝ} (hU : MeasurableSet U)
    (hI : MeasurableSet I) (u : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    (parH1TimeShift c hU hI u).grad z = u.grad (z.1, z.2 + c) := rfl

/-- **The time translate of a weak solution** of `∂ₜu = ∇·G` in `U × I` solves
`∂ₜv = ∇·G(·, · + c)` in `U × (I - c)`. -/
theorem isParabolicFluxSolution_timeShift (c : ℝ) {U : Set (Vec d)} {I : Set ℝ}
    (hU : MeasurableSet U) (hI : MeasurableSet I) {u : PDE.ParH1Function U I}
    {G : Vec d × ℝ → Vec d} (hu : IsParabolicFluxSolution U I u G) :
    IsParabolicFluxSolution U ((fun t => t + c) ⁻¹' I) (parH1TimeShift c hU hI u)
      (fun z => G (z.1, z.2 + c)) := by
  intro φ
  set e : Vec d × ℝ := ((0 : Vec d), -c) with he
  have hfun : (fun w : Vec d × ℝ => φ.toFun (w.1, w.2 - c)) = fun w => φ.toFun (w + e) := by
    funext w
    congr 1
    ext <;> simp [he, sub_eq_add_neg]
  have hint : interior ((fun t : ℝ => t + c) ⁻¹' I) = (fun t : ℝ => t + c) ⁻¹' interior I :=
    ((Homeomorph.addRight c).preimage_interior I).symm
  have hsupp : tsupport (fun w : Vec d × ℝ => φ.toFun (w.1, w.2 - c)) ⊆ U ×ˢ interior I := by
    rw [hfun, show (fun w => φ.toFun (w + e)) = φ.toFun ∘ (Homeomorph.addRight e) from rfl,
      tsupport_comp_eq_preimage]
    intro w hw
    have h1 := φ.tsupport_subset hw
    rw [hint] at h1
    simp only [Homeomorph.coe_addRight, mem_preimage, mem_prod, Prod.fst_add, Prod.snd_add,
      he, add_zero] at h1
    refine ⟨h1.1, ?_⟩
    have h2 := h1.2
    rwa [show w.2 + -c + c = w.2 by ring] at h2
  let ψ : PDE.ParTestFunction U (interior I) :=
    { toFun := fun w => φ.toFun (w.1, w.2 - c)
      contDiff := φ.contDiff.comp (by fun_prop)
      hasCompactSupport := by
        rw [hfun, show (fun w => φ.toFun (w + e)) = φ.toFun ∘ (Homeomorph.addRight e) from rfl]
        exact φ.hasCompactSupport.comp_homeomorph _
      tsupport_subset := hsupp }
  obtain ⟨hI1, h0⟩ := hu ψ
  have hder : ∀ z : Vec d × ℝ, fderiv ℝ ψ.toFun (z.1, z.2 + c) = fderiv ℝ φ.toFun z := by
    intro z
    show fderiv ℝ (fun w : Vec d × ℝ => φ.toFun (w.1, w.2 - c)) (z.1, z.2 + c) = _
    rw [hfun, fderiv_comp_add_right]
    congr 1
    ext <;> simp [he]
  have heq : ∀ z : Vec d × ℝ,
      -((parH1TimeShift c hU hI u).toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot (G (z.1, z.2 + c)) (PDE.parSpaceGrad φ.toFun z) =
      (fun w : Vec d × ℝ => -(u.toFun w * PDE.parTimeDeriv ψ.toFun w) +
        dot (G w) (PDE.parSpaceGrad ψ.toFun w)) (z.1, z.2 + c) := by
    intro z
    unfold PDE.parTimeDeriv PDE.parSpaceGrad
    simp only [hder, parH1TimeShift_toFun]
  have hmp := measurePreserving_timeShift' (d := d) c
  have hemb := measurableEmbedding_timeShift' (d := d) c
  have hS := preimage_timeShift_prod (d := d) c U I
  refine ⟨?_, ?_⟩
  · have := (hmp.integrableOn_comp_preimage hemb).2 hI1
    rw [hS] at this
    exact this.congr_fun (fun z _ => (heq z).symm) (hU.prod (measurableSet_preimage
      (measurable_id.add_const c) hI))
  · have := hmp.setIntegral_preimage_emb hemb
      (fun w : Vec d × ℝ => -(u.toFun w * PDE.parTimeDeriv ψ.toFun w) +
        dot (G w) (PDE.parSpaceGrad ψ.toFun w)) (U ×ˢ I)
    rw [hS] at this
    simp_rw [heq]
    rw [this, h0]

/-- The time translate of a solution of `∂ₜu - ∇·(a∇u) = ∇·F` solves the same equation with
`F(·, · + c)` (the coefficient field does not depend on time). -/
theorem isParabolicSolution_timeShift {Λ : ℝ} (a : CoefficientField d Λ) (c : ℝ)
    {U : Set (Vec d)} {I : Set ℝ} (hU : MeasurableSet U) (hI : MeasurableSet I)
    {u : PDE.ParH1Function U I} {F : Vec d × ℝ → Vec d} (hu : IsParabolicSolution a U I u F) :
    IsParabolicSolution a U ((fun t => t + c) ⁻¹' I) (parH1TimeShift c hU hI u)
      (fun z => F (z.1, z.2 + c)) :=
  isParabolicFluxSolution_timeShift c hU hI hu

end QSH
