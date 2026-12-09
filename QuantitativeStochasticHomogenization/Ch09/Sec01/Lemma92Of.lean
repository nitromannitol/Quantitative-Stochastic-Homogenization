import QuantitativeStochasticHomogenization.AppE.GreenTranslation
import QuantitativeStochasticHomogenization.AppE.GreenBoundsOfE1
import QuantitativeStochasticHomogenization.Ch08.Sec01.Lemma81
import QuantitativeStochasticHomogenization.Ch08.Sec01.Lemma82
import QuantitativeStochasticHomogenization.Ch09.Sec01.Statements

/-!
# Lemma 9.2 from Proposition E.1: the printed steps

Lemma 9.2 (AKM.txt 21661-21665), proof AKM.txt 21667-21678. Printed step proved; inputs open
(Proposition E.1, Lemmas 8.1, 8.2 as in the library).

Library pieces (no numbered result of the book):
* `parH1TimeShiftOn`, `isParabolicSolution_parH1TimeShiftOn`: the time translate of a function of
  `H¹_par` on `U × [ε + h, T + h]`, and of a weak solution (the coefficient field does not depend on
  time);
* `exists_cylinder_of_isHalfSpaceParabolicSolution`: a solution in `(0, ∞) × ℝ^d`, translated in
  space and time, is a solution on the centred cylinder `B_ρ × (-ρ², 0]` of Lemma 8.2, for every
  centre `(t₀, x₀)` with `ρ² < t₀`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

section TimeShift

theorem preimage_timeShift_prod (h ε T : ℝ) (U : Set (Vec d)) :
    (fun z : Vec d × ℝ => (z.1, z.2 + h)) ⁻¹' (U ×ˢ Icc (ε + h) (T + h)) = U ×ˢ Icc ε T := by
  ext z
  simp

/-- The time translate `(x, τ) ↦ u(x, τ + h)` of a function of `H¹_par(U × [ε + h, T + h])`. -/
def parH1TimeShiftOn {U : Set (Vec d)} (hU : MeasurableSet U) {ε T : ℝ} (h : ℝ)
    (u : PDE.ParH1Function U (Icc (ε + h) (T + h))) : PDE.ParH1Function U (Icc ε T) where
  toFun z := u.toFun (z.1, z.2 + h)
  grad z := u.grad (z.1, z.2 + h)
  memL2 := by
    have := u.memL2.comp_measurePreserving ((measurePreserving_timeShift (d := d) h).restrict_preimage
      (hU.prod measurableSet_Icc))
    rwa [preimage_timeShift_prod] at this
  gradMemL2 i := by
    have := (u.gradMemL2 i).comp_measurePreserving
      ((measurePreserving_timeShift (d := d) h).restrict_preimage (hU.prod measurableSet_Icc))
    rwa [preimage_timeShift_prod] at this
  sliceWeakGradient := by
    have hmt : MeasurePreserving (fun τ : ℝ => τ + h) (volume.restrict (Icc ε T))
        (volume.restrict (Icc (ε + h) (T + h))) := by
      have := (measurePreserving_add_right (volume : Measure ℝ) h).restrict_preimage
        (measurableSet_Icc (a := ε + h) (b := T + h))
      rwa [preimage_add_const_Icc, add_sub_cancel_right, add_sub_cancel_right] at this
    exact hmt.quasiMeasurePreserving.ae u.sliceWeakGradient
  sliceL2loc τ hτ K hK hKU :=
    u.sliceL2loc (τ + h) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ K hK hKU
  weakCont ψ hψ :=
    (u.weakCont ψ hψ).comp (continuous_id.add continuous_const).continuousOn
      fun τ (hτ : τ ∈ Icc ε T) =>
        show τ + h ∈ Icc (ε + h) (T + h) from ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

theorem parH1TimeShiftOn_toFun {U : Set (Vec d)} (hU : MeasurableSet U) {ε T : ℝ} (h : ℝ)
    (u : PDE.ParH1Function U (Icc (ε + h) (T + h))) (z : Vec d × ℝ) :
    (parH1TimeShiftOn hU h u).toFun z = u.toFun (z.1, z.2 + h) := rfl

theorem parH1TimeShiftOn_grad {U : Set (Vec d)} (hU : MeasurableSet U) {ε T : ℝ} (h : ℝ)
    (u : PDE.ParH1Function U (Icc (ε + h) (T + h))) (z : Vec d × ℝ) :
    (parH1TimeShiftOn hU h u).grad z = u.grad (z.1, z.2 + h) := rfl

/-- **The time translate of a weak solution** of `(∂ₜ - ∇·a∇)u = 0` (the coefficient field does
not depend on time) is a weak solution. -/
theorem isParabolicSolution_parH1TimeShiftOn {Λ : ℝ} (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hU : MeasurableSet U) {ε T h : ℝ}
    {u : PDE.ParH1Function U (Icc (ε + h) (T + h))}
    (hu : IsParabolicSolution a U (Icc (ε + h) (T + h)) u (fun _ => 0)) :
    IsParabolicSolution a U (Icc ε T) (parH1TimeShiftOn hU h u) (fun _ => 0) := by
  intro φ
  set c : Vec d × ℝ := ((0 : Vec d), -h) with hc
  have hfun : (fun w : Vec d × ℝ => φ.toFun (w.1, w.2 - h)) = fun w => φ.toFun (w + c) := by
    funext w
    congr 1
    ext <;> simp [hc, sub_eq_add_neg]
  have hsupp : tsupport (fun w : Vec d × ℝ => φ.toFun (w.1, w.2 - h)) ⊆
      U ×ˢ interior (Icc (ε + h) (T + h)) := by
    rw [hfun, show (fun w => φ.toFun (w + c)) = φ.toFun ∘ (Homeomorph.addRight c) from rfl,
      tsupport_comp_eq_preimage]
    intro w hw
    have h1 := φ.tsupport_subset hw
    rw [interior_Icc] at h1 ⊢
    simp only [Homeomorph.coe_addRight, Prod.snd_add, Prod.fst_add, hc, mem_Ioo, mem_prod,
      add_zero] at h1
    exact ⟨h1.1, by linarith [h1.2.1], by linarith [h1.2.2]⟩
  let ψ : PDE.ParTestFunction U (interior (Icc (ε + h) (T + h))) :=
    { toFun := fun w => φ.toFun (w.1, w.2 - h)
      contDiff := φ.contDiff.comp (by fun_prop)
      hasCompactSupport := by
        rw [hfun, show (fun w => φ.toFun (w + c)) = φ.toFun ∘ (Homeomorph.addRight c) from rfl]
        exact φ.hasCompactSupport.comp_homeomorph _
      tsupport_subset := hsupp }
  obtain ⟨hI, h0⟩ := hu ψ
  have hder : ∀ z : Vec d × ℝ, fderiv ℝ ψ.toFun (z.1, z.2 + h) = fderiv ℝ φ.toFun z := by
    intro z
    show fderiv ℝ (fun w : Vec d × ℝ => φ.toFun (w.1, w.2 - h)) (z.1, z.2 + h) = _
    rw [hfun, fderiv_comp_add_right]
    congr 1
    ext <;> simp [hc]
  set F : Vec d × ℝ → ℝ := fun z => -(u.toFun z * PDE.parTimeDeriv ψ.toFun z) +
      dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) (PDE.parSpaceGrad ψ.toFun z)
    with hF
  have heq : ∀ z : Vec d × ℝ,
      -((parH1TimeShiftOn hU h u).toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec ((parH1TimeShiftOn hU h u).grad z) + (fun _ => (0 : Vec d)) z)
          (PDE.parSpaceGrad φ.toFun z) = F (z.1, z.2 + h) := by
    intro z
    simp only [hF, PDE.parTimeDeriv, PDE.parSpaceGrad, hder, parH1TimeShiftOn_toFun,
      parH1TimeShiftOn_grad]
  have hmp := measurePreserving_timeShift (d := d) h
  have hemb : MeasurableEmbedding (fun z : Vec d × ℝ => (z.1, z.2 + h)) :=
    (timeShiftEquiv h).measurableEmbedding
  have hS := preimage_timeShift_prod (d := d) h ε T U
  refine ⟨?_, ?_⟩
  · have := (hmp.integrableOn_comp_preimage hemb).2 hI
    rw [hS] at this
    exact this.congr_fun (fun z _ => (heq z).symm) (hU.prod measurableSet_Icc)
  · have := hmp.setIntegral_preimage_emb hemb F (U ×ˢ Icc (ε + h) (T + h))
    rw [hS] at this
    simp_rw [heq]
    rw [this, h0]

end TimeShift

section Cylinder

variable {Λ : ℝ}

/-- **A solution in `(0, ∞) × ℝ^d` on the centred cylinder of Lemma 8.2**: for `ρ > 0`,
`ρ² < t₀` and `x₀ ∈ ℝ^d`, `(x, s) ↦ v(x₀ + x, t₀ + s)` with gradient `Dv(x₀ + x, t₀ + s)` is (the
representative of) a weak solution of the equation of the translated field `T_{x₀} a` in
`B_ρ × (-ρ², 0]`. -/
theorem exists_cylinder_of_isHalfSpaceParabolicSolution (a : CoefficientField d Λ)
    {v : Vec d × ℝ → ℝ} {Dv : Vec d × ℝ → Vec d} (hv : IsHalfSpaceParabolicSolution a v Dv)
    (x₀ : Vec d) {t₀ ρ : ℝ} (hρ : 0 < ρ) (hρt : ρ ^ 2 < t₀) :
    ∃ u : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-ρ ^ 2) 0),
      (∀ w ∈ ball (0 : Vec d) ρ ×ˢ Icc (-ρ ^ 2) 0,
        u.toFun w = v (x₀ + w.1, w.2 + t₀) ∧ u.grad w = Dv (x₀ + w.1, w.2 + t₀)) ∧
      IsParabolicSolution (translate x₀ a) (ball 0 ρ) (Ioc (-ρ ^ 2) 0) u (fun _ => 0) := by
  have hv' := isHalfSpaceParabolicSolution_translate a x₀ hv
  obtain ⟨u₁, hu₁, hs₁⟩ := hv' ρ hρ (-ρ ^ 2 + t₀) (0 + t₀) (by linarith) (by nlinarith)
  have hB : MeasurableSet (ball (0 : Vec d) ρ) := by
    rw [ball_eq_euclideanBall 0 hρ]
    exact PDE.measurableSet_euclideanBall 0 ρ
  set u₂ := parH1TimeShiftOn hB t₀ u₁
  have hs₂ := isParabolicSolution_parH1TimeShiftOn (translate x₀ a) hB hs₁
  refine ⟨PDE.Parabolic.NashLower.restrictParH1 (subset_refl _) Ioc_subset_Icc_self u₂,
    fun w hw => ?_, ?_⟩
  · have hw' : (w.1, w.2 + t₀) ∈ ball (0 : Vec d) ρ ×ˢ Icc (-ρ ^ 2 + t₀) (0 + t₀) :=
      ⟨hw.1, by linarith [hw.2.1], by linarith [hw.2.2]⟩
    exact hu₁ _ hw'
  · intro φ
    obtain ⟨hint, hzero⟩ := PDE.Parabolic.NashLower.isParabolicWeakSolution_restrict
      (subset_refl _) Ioc_subset_Icc_self
      (isParabolicWeakSolution_of_isParabolicSolution (translate x₀ a) hs₂) φ
    have hfun : ∀ w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-ρ ^ 2) 0),
        PDE.parWeakIntegrand (fun p : Vec d × ℝ => translate x₀ a p.1) w φ.toFun =
          fun p => -(w.toFun p * PDE.parTimeDeriv φ.toFun p) +
            dot ((translate x₀ a p.1).mulVec (w.grad p) + (fun _ => (0 : Vec d)) p)
              (PDE.parSpaceGrad φ.toFun p) := by
      intro w
      funext p
      simp only [PDE.parWeakIntegrand, add_zero]
      rfl
    rw [hfun] at hint hzero
    exact ⟨hint, hzero⟩

end Cylinder

end QSH
