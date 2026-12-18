import QuantitativeStochasticHomogenization.AppE.ClassicalParabolicSolution
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricBackwardKernel
import QuantitativeStochasticHomogenization.AppD.HeatEquation
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses

/-!
# The standard heat kernel is the Green function of the identity (`Λ = 1`)

`heatKernelIsGreen : heatKernelIsGreen_statement d`: for every coefficient field `a` with
`Λ = 1` (each is the identity, `coefficientField_one_eq`), `Φ(t, x - y)` satisfies (E.1)–(E.4)
with continuity (`IsParabolicGreenFunction`), with the classical gradients.

* (E.1), (E.2): `W_y(x, t) = Φ(t, x - y)` (`forwardHeatKernel`) is `C^∞` for `t > 0` and solves
  `∂ₜW = ΔW` there (`forwardHeatKernel_heat`, from `hasDerivAt_euclideanHeatKernel_heat`), hence is
  a weak solution on every cylinder (`isHalfSpaceParabolicSolution_of_classical`); the initial
  values are the Gaussian approximate identity `tendsto_heatSmooth_zero`.
* (E.3): `Φ(t, x - y) = Φ(t, y - x)`; (E.4): `∫ Φ(t, ·) = 1` (`integral_euclideanHeatKernel`).
-/

open MeasureTheory Set Filter
open scoped Topology Convolution

noncomputable section

namespace QSH

open Lemma918Bridges

variable {d : ℕ}

/-- The heat kernel with pole `y` as a space-time function: `W_y(x, t) = Φ(t, x - y)`. -/
def forwardHeatKernel (y : Vec d) (z : Vec d × ℝ) : ℝ :=
  euclideanHeatKernel z.2 (z.1 - y)

/-- The heat kernel is smooth at positive times. -/
theorem contDiffAt_forwardHeatKernel (y : Vec d) (z : Vec d × ℝ) (hz : 0 < z.2) :
    ContDiffAt ℝ (⊤ : ℕ∞) (forwardHeatKernel y) z := by
  have hbase : 4 * Real.pi * z.2 ≠ 0 := by positivity
  have hden : 4 * z.2 ≠ 0 := by positivity
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec d × ℝ => euclideanSq (w.1 - y)) z := by
    unfold euclideanSq dot
    fun_prop
  have hpow : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Vec d × ℝ => (4 * Real.pi * w.2) ^ (-(d : ℝ) / 2)) z :=
    (show ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec d × ℝ => 4 * Real.pi * w.2) z by
      fun_prop).rpow_const_of_ne hbase
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : Vec d × ℝ => Real.exp (-(euclideanSq (w.1 - y)) / (4 * w.2))) z := by
    apply ContDiffAt.exp
    exact hs.neg.div (by fun_prop) hden
  exact hpow.mul hexp

/-- The heat kernel is `C²` on `ℝ^d × (0, ∞)`. -/
theorem contDiffOn_forwardHeatKernel (y : Vec d) :
    ContDiffOn ℝ 2 (forwardHeatKernel y) (univ ×ˢ Ioi 0) := fun z hz =>
  ((contDiffAt_forwardHeatKernel y z hz.2).of_le (by simp)).contDiffWithinAt

private theorem spaceGrad_slice_hk {f : Vec d × ℝ → ℝ} {y : Vec d} {s : ℝ}
    (hf : DifferentiableAt ℝ f (y, s)) (i : Fin d) :
    PDE.parSpaceGrad f (y, s) i = fderiv ℝ (fun v => f (v, s)) y (unitVector i) := by
  have hpair : HasFDerivAt (fun v : Vec d => ((v, s) : Vec d × ℝ))
      ((ContinuousLinearMap.id ℝ (Vec d)).prod 0) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  change PDE.parSpaceGrad f (y, s) i = fderiv ℝ (f ∘ fun v : Vec d => (v, s)) y (unitVector i)
  rw [(hf.hasFDerivAt.comp y hpair).fderiv]
  simp [PDE.parSpaceGrad, unitVector, PDE.basisVec]

private theorem forwardHeatKernel_time (y x : Vec d) {t : ℝ} (ht : 0 < t) :
    PDE.parTimeDeriv (forwardHeatKernel y) (x, t) =
      coordLaplacianFderiv (euclideanHeatKernel t) (x - y) := by
  have hψ := contDiffAt_forwardHeatKernel y (x, t) ht
  have hpair : HasDerivAt (fun r : ℝ => (x, r)) (0, 1) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hc := (hψ.differentiableAt (by simp)).hasFDerivAt.comp t hpair
  have hslice : HasDerivAt (fun r : ℝ => forwardHeatKernel y (x, r))
      (PDE.parTimeDeriv (forwardHeatKernel y) (x, t)) t := by
    simpa [Function.comp_def, PDE.parTimeDeriv] using hc.hasDerivAt
  exact hslice.unique (hasDerivAt_euclideanHeatKernel_heat (x - y) ht)

private theorem forwardHeatKernel_laplacian (y x : Vec d) {t : ℝ} (ht : 0 < t) :
    (∑ i : Fin d, PDE.parSpaceGrad (fun w => PDE.parSpaceGrad (forwardHeatKernel y) w i)
      (x, t) i) = coordLaplacianFderiv (euclideanHeatKernel t) (x - y) := by
  let ψ := forwardHeatKernel y
  have hψ (v : Vec d) : ContDiffAt ℝ (⊤ : ℕ∞) ψ (v, t) := contDiffAt_forwardHeatKernel y (v, t) ht
  have hg (i : Fin d) : DifferentiableAt ℝ (fun w => PDE.parSpaceGrad ψ w i) (x, t) :=
    (((hψ x).fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have he (i : Fin d) : (fun v : Vec d => PDE.parSpaceGrad ψ (v, t) i) =
      (fun v => fderiv ℝ (fun u => ψ (u, t)) v (unitVector i)) := by
    funext v
    exact spaceGrad_slice_hk ((hψ v).differentiableAt (by simp)) i
  calc
    _ = coordLaplacianFderiv (fun v => ψ (v, t)) x := by
      unfold coordLaplacianFderiv
      apply Finset.sum_congr rfl
      intro i _
      rw [spaceGrad_slice_hk (hg i) i, he i]
    _ = _ := coordLaplacian_comp_sub (euclideanHeatKernel t) y x

/-- **The heat equation** `∂ₜW_y = ∑ᵢ ∂ᵢ (Id ∇W_y)ᵢ` at positive times. -/
theorem forwardHeatKernel_heat (y : Vec d) (z : Vec d × ℝ) (hz : 0 < z.2) :
    PDE.parTimeDeriv (forwardHeatKernel y) z = ∑ i, PDE.parSpaceGrad
      (fun w => PDE.matVecMul (1 : Mat d) (PDE.parSpaceGrad (forwardHeatKernel y) w) i) z i := by
  obtain ⟨x, t⟩ := z
  have h1 : ∀ i : Fin d, (fun w => PDE.matVecMul (1 : Mat d)
      (PDE.parSpaceGrad (forwardHeatKernel y) w) i) =
      fun w => PDE.parSpaceGrad (forwardHeatKernel y) w i := fun i => by
    funext w
    simp [PDE.matVecMul, Matrix.one_apply]
  simp only [h1]
  rw [forwardHeatKernel_time y x hz, forwardHeatKernel_laplacian y x hz]

private theorem euclideanHeatKernel_sub_comm (t : ℝ) (x y : Vec d) :
    euclideanHeatKernel t (x - y) = euclideanHeatKernel t (y - x) := by
  have hsq : euclideanSq (x - y) = euclideanSq (y - x) := by
    simp only [euclideanSq, dot, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [euclideanHeatKernel, hsq]

private theorem hasInitialDirac_forwardHeatKernel (y : Vec d) :
    HasInitialDirac (forwardHeatKernel y) y := by
  intro φ hφ hcφ
  refine (tendsto_heatSmooth_zero hφ hcφ y).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [heatSmooth, convolution_eq_swap, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [forwardHeatKernel, euclideanHeatKernel_sub_comm t y x])

private theorem lintegral_forwardHeatKernel {t : ℝ} (ht : 0 < t) (y : Vec d) :
    ∫⁻ x, ENNReal.ofReal |euclideanHeatKernel t (x - y)| = 1 := by
  have hint : Integrable (euclideanHeatKernel t : Vec d → ℝ) :=
    Integrable.of_integral_ne_zero (by rw [integral_euclideanHeatKernel ht]; exact one_ne_zero)
  have hint' : Integrable fun x => euclideanHeatKernel t (x - y) := hint.comp_sub_right y
  have habs : ∀ x, |euclideanHeatKernel t (x - y)| = euclideanHeatKernel t (x - y) :=
    fun x => abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)
  simp only [habs]
  rw [← ofReal_integral_eq_lintegral_ofReal hint'
      (Eventually.of_forall fun x => euclideanHeatKernel_nonneg ht.le _),
    integral_sub_right_eq_self (fun x => euclideanHeatKernel t x) y,
    integral_euclideanHeatKernel ht, ENNReal.ofReal_one]

/-- **The standard heat kernel is the Green function of the identity** (`Λ = 1`):
`heatKernelIsGreen_statement d`, with `∇ₓP(t, x, y) = ∇W_y(x, t)` and `∇_yP(t, x, y) = ∇W_x(y, t)`
the classical gradients. -/
theorem heatKernelIsGreen : heatKernelIsGreen_statement d := by
  intro a
  have ha : ∀ x, a x = (1 : Mat d) := coefficientField_one_eq a
  have hsol : ∀ y : Vec d, IsHalfSpaceParabolicSolution a (forwardHeatKernel y)
      (PDE.parSpaceGrad (forwardHeatKernel y)) := fun y =>
    isHalfSpaceParabolicSolution_of_classical a ha (contDiffOn_forwardHeatKernel y)
      fun z hz => forwardHeatKernel_heat y z hz.2
  have hsnd : ∀ x : Vec d, (fun z : Vec d × ℝ => euclideanHeatKernel z.2 (x - z.1)) =
      forwardHeatKernel x := fun x => funext fun z => euclideanHeatKernel_sub_comm z.2 x z.1
  refine ⟨fun t x y => PDE.parSpaceGrad (forwardHeatKernel y) (x, t),
    fun t x y => PDE.parSpaceGrad (forwardHeatKernel x) (y, t),
    ⟨fun p hp => ?_, fun t ht x y => euclideanHeatKernel_nonneg ht.le _,
      fun y => hsol y, fun y => hasInitialDirac_forwardHeatKernel y, fun x => ?_, fun x => ?_,
      fun t _ x y => euclideanHeatKernel_sub_comm t x y,
      fun t ht y => lintegral_forwardHeatKernel ht y, fun t ht x => ?_⟩⟩
  · have hp1 : 0 < p.1 := hp.1
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun q : ℝ × Vec d × Vec d => (4 * Real.pi * q.1) ^ (-(d : ℝ) / 2)) p :=
      ((by fun_prop : Continuous fun q : ℝ × Vec d × Vec d =>
        4 * Real.pi * q.1).continuousAt).rpow_const (Or.inl (by positivity))
    have hs : Continuous fun q : ℝ × Vec d × Vec d => euclideanSq (q.2.1 - q.2.2) := by
      unfold euclideanSq dot
      fun_prop
    have h2 : ContinuousAt
        (fun q : ℝ × Vec d × Vec d => Real.exp (-(euclideanSq (q.2.1 - q.2.2)) / (4 * q.1))) p :=
      Real.continuous_exp.continuousAt.comp (hs.continuousAt.neg.div
        (by fun_prop : Continuous fun q : ℝ × Vec d × Vec d => 4 * q.1).continuousAt
        (by positivity))
    exact h1.mul h2
  · show IsHalfSpaceParabolicSolution a (fun z => euclideanHeatKernel z.2 (x - z.1))
      (fun z => PDE.parSpaceGrad (forwardHeatKernel x) (z.1, z.2))
    rw [hsnd x]
    exact hsol x
  · show HasInitialDirac (fun z => euclideanHeatKernel z.2 (x - z.1)) x
    rw [hsnd x]
    exact hasInitialDirac_forwardHeatKernel x
  · calc ∫⁻ y, ENNReal.ofReal |euclideanHeatKernel t (x - y)|
        = ∫⁻ y, ENNReal.ofReal |euclideanHeatKernel t (y - x)| :=
          lintegral_congr fun y => by rw [euclideanHeatKernel_sub_comm t x y]
      _ = 1 := lintegral_forwardHeatKernel ht x

/-- **(8.76) for the identity**: for `Λ = 1`, (8.76) holds with `Y ≡ 0` (`greenScale_8_76_one` with
`heatKernelIsGreen`). -/
theorem greenScale_8_76_one_proved : ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Ioo (0 : ℝ) d,
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ C : ℝ → ℝ, (∀ α, 0 < C α) ∧
      ∀ (P : Measure (CoefficientField d 1)) (G : CoefficientField d 1 → ℝ → Vec d → Vec d → ℝ)
        (DxG DyG : CoefficientField d 1 → ℝ → Vec d → Vec d → Vec d),
        IsGreenFunctionData P G DxG DyG →
        ∃ Y : Vec d → CoefficientField d 1 → ℝ,
          Measurable (fun p : Vec d × CoefficientField d 1 => Y p.1 p.2) ∧
          (∀ a, Continuous (fun y => Y y a)) ∧ (∀ y, OsBound P (Y y) τ C₀) ∧
          ∀ α ∈ Ioo (0 : ℝ) (1 : ℝ)⁻¹, ∀ᵐ a ∂P, ∀ (x y : Vec d) (t : ℝ), 0 < t →
            min (Y x a) (Y y a) ≤ Real.sqrt t →
            |G a t x y - homogenizedHeatKernel (homogenizedMatrix P) t (x - y)| ≤
              C α * t ^ (-δ * ((d : ℝ) - τ)) * t ^ (-(d : ℝ) / 2) *
                Real.exp (-α * euclideanSq (x - y) / (4 * t)) :=
  greenScale_8_76_one heatKernelIsGreen

end QSH
