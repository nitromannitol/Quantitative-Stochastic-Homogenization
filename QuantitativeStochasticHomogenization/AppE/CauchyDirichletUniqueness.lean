import QuantitativeStochasticHomogenization.AppE.CauchyDirichletTrace
import QuantitativeStochasticHomogenization.AppE.CauchyDirichletDissipation

/-!
# The Cauchy–Dirichlet problem on `(0, T) × B_R`: uniqueness

Library lemmas (no book statement) for the existence input of Lemma E.8, Step 1 (AKM.txt
30656–30667), card 4 of the route of `AppE/CauchyDirichletMollified.lean`. Two solutions of
`(∂ₜ - ∇·a∇)u = 0` on `(0, T) × B_R` with slices in `H¹₀(B_R)` for almost every time and the same
initial value agree: at every time almost everywhere in `B_R`, and their gradients almost
everywhere in `B_R × (0, T)` (`ballSolution_unique`). The difference of two energy functions
(`parH1Sub`) solves the equation; the `L²` bound `lintegral_sq_le_initial` and the dissipation
bound `integral_flux_grad_le_initial` of the difference vanish.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH.CauchyDirichlet

open QSH.MaximumPrinciple

variable {d : ℕ} {Λ : ℝ}

/-- The difference of two energy functions on `U × I`, for `U` measurable of finite measure. -/
def parH1Sub {U : Set (Vec d)} (hU : MeasurableSet U) (hUf : volume U < ⊤) {I : Set ℝ}
    (u v : PDE.ParH1Function U I) : PDE.ParH1Function U I where
  toFun := u.toFun - v.toFun
  grad := u.grad - v.grad
  memL2 := u.memL2.sub v.memL2
  gradMemL2 i := (u.gradMemL2 i).sub (v.gradMemL2 i)
  sliceWeakGradient := by
    have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUf.ne
    have hsl : ∀ {g : Vec d × ℝ → ℝ}, MemLp g 2 (volume.restrict (U ×ˢ I)) →
        ∀ᵐ t ∂(volume.restrict I), LocallyIntegrable (fun x => g (x, t))
          (PDE.volumeOn U) := fun hg => by
      filter_upwards [PDE.Parabolic.Energy.ae_slice_memLp hU hg] with t ht
      have h := (memLp_indicator_iff_restrict hU).1 ht
      exact (h.integrable (by norm_num)).locallyIntegrable
    have huG : ∀ i : Fin d, ∀ᵐ t ∂(volume.restrict I),
        LocallyIntegrable (fun x => u.grad (x, t) i) (PDE.volumeOn U) := fun i =>
      hsl (g := fun z => u.grad z i) (u.gradMemL2 i)
    have hvG : ∀ i : Fin d, ∀ᵐ t ∂(volume.restrict I),
        LocallyIntegrable (fun x => v.grad (x, t) i) (PDE.volumeOn U) := fun i =>
      hsl (g := fun z => v.grad z i) (v.gradMemL2 i)
    filter_upwards [u.sliceWeakGradient, v.sliceWeakGradient, hsl u.memL2, hsl v.memL2,
      ae_all_iff.2 huG, ae_all_iff.2 hvG] with t huW hvW huV hvV huGt hvGt
    exact PDE.HasWeakGradientOn.sub huW hvW huV hvV huGt hvGt
  sliceL2loc t ht K hK hKU := (u.sliceL2loc t ht K hK hKU).sub (v.sliceL2loc t ht K hK hKU)
  weakCont ψ hψ := by
    obtain ⟨hψL2, K, hKc, hKU, hψ0⟩ := hψ
    have hψK : MemLp ψ 2 (volume.restrict K) :=
      hψL2.mono_measure (Measure.restrict_mono hKU le_rfl)
    refine ((u.weakCont ψ ⟨hψL2, K, hKc, hKU, hψ0⟩).sub
      (v.weakCont ψ ⟨hψL2, K, hKc, hKU, hψ0⟩)).congr fun t ht => ?_
    have hint : ∀ w : PDE.ParH1Function U I,
        IntegrableOn (fun x => w.toFun (x, t) * ψ x) U := fun w => by
      have hK : IntegrableOn (fun x => w.toFun (x, t) * ψ x) K :=
        PDE.integrableOn_mul_of_memL2On (w.sliceL2loc t ht K hKc hKU) hψK
      exact hK.of_forall_sdiff_eq_zero hU fun x hx => by simp [hψ0 x hx.2]
    simp only [Pi.sub_apply, sub_mul]
    exact integral_sub (hint u) (hint v)

theorem parH1Sub_toFun {U : Set (Vec d)} (hU : MeasurableSet U) (hUf : volume U < ⊤)
    {I : Set ℝ} (u v : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    (parH1Sub hU hUf u v).toFun z = u.toFun z - v.toFun z := rfl

theorem parH1Sub_grad {U : Set (Vec d)} (hU : MeasurableSet U) (hUf : volume U < ⊤)
    {I : Set ℝ} (u v : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    (parH1Sub hU hUf u v).grad z = u.grad z - v.grad z := rfl

theorem dot_sub_left (x y z : Vec d) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The difference of two solutions of `(∂ₜ - ∇·a∇)u = 0` is a solution. -/
theorem isParabolicSolution_parH1Sub (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : MeasurableSet U) (hUf : volume U < ⊤) {I : Set ℝ} {u v : PDE.ParH1Function U I}
    (hu : IsParabolicSolution a U I u (fun _ => 0))
    (hv : IsParabolicSolution a U I v (fun _ => 0)) :
    IsParabolicSolution a U I (parH1Sub hU hUf u v) (fun _ => 0) := by
  intro φ
  obtain ⟨hi1, he1⟩ := hu φ
  obtain ⟨hi2, he2⟩ := hv φ
  have e : ∀ z, -((parH1Sub hU hUf u v).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec ((parH1Sub hU hUf u v).grad z) + (fun _ => (0 : Vec d)) z)
        (PDE.parSpaceGrad φ.toFun z) =
      (-(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z)
          (PDE.parSpaceGrad φ.toFun z)) -
      (-(v.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (v.grad z) + (fun _ => (0 : Vec d)) z)
          (PDE.parSpaceGrad φ.toFun z)) := fun z => by
    simp only [parH1Sub_toFun, parH1Sub_grad, add_zero, Matrix.mulVec_sub, dot_sub_left]
    ring
  refine ⟨Integrable.congr (hi1.sub hi2) (Eventually.of_forall fun z => (e z).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall e), integral_sub hi1 hi2, he1, he2, sub_self]

/-- A vector with `|ξ|² = 0` is `0`. -/
theorem eq_zero_of_euclideanSq_eq_zero {ξ : Vec d} (h : euclideanSq ξ = 0) : ξ = 0 := by
  unfold euclideanSq dot at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (ξ i)).1 h
  funext i
  exact mul_self_eq_zero.1 (h' i (Finset.mem_univ i))

/-- `a∇u·∇u ≥ |∇u|²` in the library's form. -/
theorem euclideanSq_le_vecDot_flux (a : CoefficientField d Λ) {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    euclideanSq (u.grad z) ≤ PDE.vecDot (flux a u z) (u.grad z) := by
  have h := (a.elliptic z.1 (u.grad z)).1
  have e : PDE.vecDot (flux a u z) (u.grad z) = dot (u.grad z) ((a z.1).mulVec (u.grad z)) := by
    simp only [flux, PDE.vecDot, PDE.matVecMul, dot, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e]
  exact h

/-- **Uniqueness for the Cauchy–Dirichlet problem on a ball**: two solutions of
`(∂ₜ - ∇·a∇)u = 0` on `(0, T) × B_R` with slices in `H¹₀(B_R)` for almost every time and equal
initial values agree at every time almost everywhere in `B_R`, and their gradients agree almost
everywhere in `B_R × (0, T)`. -/
theorem ballSolution_unique (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ} (hR : 0 < R)
    {T : ℝ} {u v : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T)}
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0))
    (hv : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) v (fun _ => 0))
    (hHu : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    (hHv : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice v.toFun τ) (PDE.parSlice v.grad τ))
    (h0 : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), u.toFun (x, 0) = v.toFun (x, 0)) :
    (∀ t ∈ Icc 0 T, ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)),
      u.toFun (x, t) = v.toFun (x, t)) ∧
    ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 T)), u.grad z = v.grad z := by
  have hBm : MeasurableSet (ball (0 : Vec d) R) := (isOpen_ball_zero R).measurableSet
  set w := parH1Sub hBm (volume_ball_zero_lt_top R) u v with hwdef
  have hw : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) w (fun _ => 0) :=
    isParabolicSolution_parH1Sub a hBm (volume_ball_zero_lt_top R) hu hv
  have hHw : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice w.toFun τ) (PDE.parSlice w.grad τ) := by
    filter_upwards [hHu, hHv] with τ h1 h2
    exact h1.sub h2
  have hw0 : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), w.toFun (x, 0) ^ 2 = 0 := by
    filter_upwards [h0] with x hx
    rw [hwdef, parH1Sub_toFun, hx, sub_self]
    ring
  have hinit : IntegrableOn (fun x => w.toFun (x, 0) ^ 2) (ball (0 : Vec d) R) :=
    (integrable_zero _ _ _).congr (by filter_upwards [hw0] with x hx; exact hx.symm)
  have hI0 : ∫ x in ball (0 : Vec d) R, w.toFun (x, 0) ^ 2 = 0 := integral_eq_zero_of_ae hw0
  constructor
  · intro t ht
    have hL := lintegral_sq_le_initial hΛ a hR w hw hHw hinit ht
    rw [hI0, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hL
    have hm := aestronglyMeasurable_slice_ball hR w ht
    rw [lintegral_eq_zero_iff' (hm.aemeasurable.pow_const 2).ennreal_ofReal] at hL
    filter_upwards [hL] with x hx
    have hx' : ENNReal.ofReal (w.toFun (x, t) ^ 2) = 0 := hx
    have h2 : w.toFun (x, t) = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (ENNReal.ofReal_eq_zero.1 hx')
        (sq_nonneg _))
    rw [hwdef, parH1Sub_toFun, sub_eq_zero] at h2
    exact h2
  · rcases le_or_gt 0 T with hT | hT
    swap
    · rw [Ioo_eq_empty (by linarith), prod_empty, Measure.restrict_empty]
      simp
    have hD := integral_flux_grad_le_initial hΛ a hR w hw hHw hinit (t := T) ⟨hT, le_rfl⟩
    rw [hI0] at hD
    have hμT : volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 T) ≤
        volume.restrict (ball (0 : Vec d) R ×ˢ Icc 0 T) :=
      Measure.restrict_mono (Set.prod_mono subset_rfl Ioo_subset_Icc_self) le_rfl
    have hfgI : Integrable (fun z => PDE.vecDot (flux a w z) (w.grad z))
        (volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 T)) :=
      integrable_vecDot (fun i => (QSH.MaximumPrinciple.memLp_flux hΛ a w i).mono_measure hμT)
        (fun i => (w.gradMemL2 i).mono_measure hμT)
    have hnn : 0 ≤ᵐ[volume.restrict (ball (0 : Vec d) R ×ˢ Ioo 0 T)]
        fun z => PDE.vecDot (flux a w z) (w.grad z) :=
      Eventually.of_forall fun z => vecDot_flux_grad_nonneg a w z
    have hzero : ∫ z in ball (0 : Vec d) R ×ˢ Ioo 0 T, PDE.vecDot (flux a w z) (w.grad z) = 0 :=
      le_antisymm (by linarith) (integral_nonneg_of_ae hnn)
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hfgI).1 hzero
    filter_upwards [hae] with z hz
    have hz' : PDE.vecDot (flux a w z) (w.grad z) = 0 := hz
    have h1 := euclideanSq_le_vecDot_flux a w z
    rw [hz'] at h1
    have hsq : euclideanSq (w.grad z) = 0 := le_antisymm h1 (euclideanSq_nonneg_mp _)
    have hg := eq_zero_of_euclideanSq_eq_zero hsq
    rw [hwdef, parH1Sub_grad, sub_eq_zero] at hg
    exact hg

end QSH.CauchyDirichlet
