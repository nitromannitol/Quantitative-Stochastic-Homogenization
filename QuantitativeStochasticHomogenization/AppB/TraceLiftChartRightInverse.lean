import QuantitativeStochasticHomogenization.AppB.TraceLiftContinuous
import PDEFoundation.Sobolev.Trace.Extension.ExtBesov

/-!
# Linear local Lipschitz trace right inverse

Each chart lift uses the same linear flat convolution. The representative
gradient is extended by zero outside the domain so the local operator
is linear as a map of native Sobolev representatives.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

/-- The flat localized data of a Besov boundary function are in Lp even
when the function is given by an a.e.-measurable representative. -/
theorem memLp_localizedTracePullback_of_isBesov
    {U N : Set (Vec (n+1))} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (hN : IsOpen N) {Q : Mat (n+1)} (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (hUN : U ∩ N = chartRegion Q i γ ∩ N)
    {ζ : Vec (n+1) → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζK : HasCompactSupport ζ)
    (hζN : tsupport ζ ⊆ N) {p : ℝ} (hp : 1 < p) {g : Vec (n+1) → ℝ}
    (hg : PDE.IsBesov U (1-1/p) p g) :
    let Φ := levelGraph Q i γ 0
    let A := Φ ⁻¹' (frontier U ∩ N)
    MemLp (localizedTracePullback Φ A (ζ ∘ Φ) g) (ENNReal.ofReal p) volume := by
  obtain ⟨C,hC⟩ := exists_flatBoundaryData_energy_of_lipschitzChart hU hUb hN hQ hγ hUN hζ hζK hζN hp
  let g' := hg.1.mk g
  have he : g =ᵐ[PDE.boundarySurfaceMeasure U] g' := hg.1.ae_eq_mk
  have hnorm : PDE.besovNorm U (1-1/p) p g = PDE.besovNorm U (1-1/p) p g' := by
    unfold PDE.besovNorm
    rw [eLpNorm_congr_ae he, gagliardoSeminorm_eq, gagliardoSeminorm_eq, gagInt_congr_ae he]
  have hg' : PDE.IsBesov U (1-1/p) p g' := ⟨hg.1.measurable_mk.aemeasurable, hnorm ▸ hg.2⟩
  exact (hC g' hg.1.measurable_mk hg').1.ae_eq (localizedTracePullback_congr_ae hN hQ hγ (ζ := ζ) he).symm

/-- The local chart right inverse is linear on the Besov class. Its
gradient representative is zero outside the domain. -/
theorem exists_traceChartRightInverse
    {U N : Set (Vec (n+1))} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (hN : IsOpen N) {Q : Mat (n+1)} (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) (hUN : U ∩ N = chartRegion Q i γ ∩ N)
    {ζ θ : Vec (n+1) → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζK : HasCompactSupport ζ) (hζN : tsupport ζ ⊆ N)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθK : HasCompactSupport θ) (hθN : tsupport θ ⊆ N)
    (hθ1 : ∀ x ∈ tsupport ζ, θ x = 1) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ (C : ℝ≥0) (E : (Vec (n+1) → ℝ) → PDE.W1pFunction U (ENNReal.ofReal p)),
      (∀ g h, PDE.IsBesov U (1-1/p) p g → PDE.IsBesov U (1-1/p) p h → E (g+h) = E g+E h) ∧
      (∀ (a : ℝ) g, PDE.IsBesov U (1-1/p) p g → E (a • g) = a • E g) ∧
      ∀ g, PDE.IsBesov U (1-1/p) p g →
        PDE.IsTraceOf U p (E g) (fun x => ζ x*g x) ∧
        PDE.w1pNorm U p (E g) ≤ C * PDE.besovNorm U (1-1/p) p g ∧
        (ContDiff ℝ 1 g → ∃ (K : ℝ≥0) (v : Vec (n+1) → ℝ), LipschitzWith K v ∧
          EqOn v (E g).toFun U ∧ EqOn v (fun x => ζ x*g x) (frontier U)) := by
  classical
  have := finite_boundarySurfaceMeasure_of_lipschitzDomain hU hUb
  let Φ := levelGraph Q i γ 0
  let A := Φ ⁻¹' (frontier U ∩ N)
  let w := fun g => localizedTracePullback Φ A (ζ ∘ Φ) g
  let f := fun g => traceFlatModel i (w g)
  let v := fun g => traceLocalLift Q i γ θ (f g)
  let G := fun g => traceLocalLiftGrad Q i γ θ (f g) (gradient (f g))
  obtain ⟨C,hC⟩ := exists_traceLocalModel_bound_ae hU hUb hN hQ hγ hUN hζ hζK hζN hθ hθK hθN hθ1 hp
  have hW (g : Vec (n+1) → ℝ) (hg : PDE.IsBesov U (1-1/p) p g) : IsW1p U (ENNReal.ofReal p) (v g) (G g) :=
    Classical.choose (hC g hg)
  have hI (g : Vec (n+1) → ℝ) : G g =ᵐ[volume.restrict U] U.indicator (G g) := by
    filter_upwards [ae_restrict_mem hU.1.measurableSet] with x hx
    simp [hx]
  have hWu (g : Vec (n+1) → ℝ) (hg : PDE.IsBesov U (1-1/p) p g) :
      IsW1p U (ENNReal.ofReal p) (v g) (U.indicator (G g)) :=
    (hW g hg).congr_ae (EventuallyEq.refl _ _) (hI g)
  let E : (Vec (n+1) → ℝ) → PDE.W1pFunction U (ENNReal.ofReal p) :=
    fun g => if hg : PDE.IsBesov U (1-1/p) p g then (hWu g hg).toW1pFunction else 0
  have hEeq (g : Vec (n+1) → ℝ) (hg : PDE.IsBesov U (1-1/p) p g) :
      E g = (hWu g hg).toW1pFunction :=
    dite_eq_left hg
  have hEv (g : Vec (n+1) → ℝ) (hg : PDE.IsBesov U (1-1/p) p g) :
      (E g).toFun = v g :=
    congrArg PDE.W1pFunction.toFun (hEeq g hg)
  have hEG (g : Vec (n+1) → ℝ) (hg : PDE.IsBesov U (1-1/p) p g) :
      (E g).grad = U.indicator (G g) :=
    congrArg PDE.W1pFunction.grad (hEeq g hg)
  have hmem (g : Vec (n+1) → ℝ) (hg : PDE.IsBesov U (1-1/p) p g) :
      MemLp (w g) (ENNReal.ofReal p) volume :=
    memLp_localizedTracePullback_of_isBesov hU hUb hN hQ hγ hUN
      (hζ.of_le (by exact_mod_cast le_top)) hζK hζN hp hg
  have hzero (g : Vec (n+1) → ℝ) (x : Vec (n+1)) (hx : x ∉ N) : G g x = 0 := by
    have hx' : x ∉ tsupport θ := fun h => hx (hθN h)
    have hD : gradient θ x = 0 := by
      funext k
      simp [gradient,coordinateDerivative,fderiv_of_notMem_tsupport ℝ hx']
    simp [G,traceLocalLiftGrad,image_eq_zero_of_notMem_tsupport hx',hD]
  have hdiff (g : Vec (n+1) → ℝ) (hg : PDE.IsBesov U (1-1/p) p g)
      {x : Vec (n+1)} (hx : x ∈ U ∩ N) :
      DifferentiableAt ℝ (f g) (chartFlatten Q i γ x) := by
    have hx' : chartFlatten Q i γ x ∈ traceFlatHalf i := by
      rw [← mem_preimage, chartFlatten_preimage_traceFlatHalf]
      exact (show x ∈ chartRegion Q i γ ∩ N from hUN ▸ hx).1
    exact ((traceFlatModel_contDiffOn i hp (hmem g hg)).differentiableOn one_ne_zero
      _ hx').differentiableAt ((isOpen_traceFlatHalf i).mem_nhds hx')
  refine ⟨C,E,?_,?_,?_⟩
  · intro g h hg hh
    have hgh := PDE.TraceLane.IsBesov.add hp hg hh
    have hw : w (g+h) = w g+w h := by
      funext x
      by_cases hx : x ∈ A <;> simp [w, localizedTracePullback,hx,mul_add]
    have hf : f (g+h) = f g+f h := by
      unfold f traceFlatModel
      rw [hw, modelExt_add hp _ _ (hmem g hg) (hmem h hh)]
      rfl
    apply PDE.W1pFunction.ext
    · rw [PDE.W1pFunction.add_toFun,hEv _ hgh,hEv _ hg,hEv _ hh]
      funext x
      simp [v,traceLocalLift,hf,mul_add]
    · rw [PDE.W1pFunction.add_grad,hEG _ hgh,hEG _ hg,hEG _ hh]
      funext x
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx]
        by_cases hxN : x ∈ N
        · have hD : gradient (f (g+h)) (chartFlatten Q i γ x) =
              gradient (f g) (chartFlatten Q i γ x) + gradient (f h) (chartFlatten Q i γ x) := by
            funext k
            simp [gradient,coordinateDerivative,hf,fderiv_add (hdiff g hg ⟨hx,hxN⟩) (hdiff h hh ⟨hx,hxN⟩)]
          have hD' : gradient (f g+f h) (chartFlatten Q i γ x) =
              gradient (f g) (chartFlatten Q i γ x) + gradient (f h) (chartFlatten Q i γ x) := hf ▸ hD
          simp only [G, traceLocalLiftGrad, traceChartTransportGrad, hf, Pi.add_apply, hD',
            Matrix.mulVec_add, smul_add, add_smul]
          abel
        · simp [hzero _ _ hxN]
      · simp [hx]
  · intro a g hg
    have hag := PDE.TraceLane.IsBesov.smul hp a hg
    have hw : w (a • g) = a • w g := by
      funext x
      by_cases hx : x ∈ A <;> simp [w, localizedTracePullback,hx,mul_left_comm]
    have hf : f (a • g) = a • f g := by
      unfold f traceFlatModel
      rw [hw,modelExt_smul]
      rfl
    apply PDE.W1pFunction.ext
    · rw [PDE.W1pFunction.smul_toFun, hEv _ hag,hEv _ hg]
      funext x
      simp [v,traceLocalLift,hf,mul_left_comm]
    · rw [PDE.W1pFunction.smul_grad,hEG _ hag,hEG _ hg]
      funext x
      by_cases hx : x ∈ U
      · simp only [indicator_of_mem hx]
        by_cases hxN : x ∈ N
        · have hD : gradient (f (a • g)) (chartFlatten Q i γ x) =
              a • gradient (f g) (chartFlatten Q i γ x) := by
            funext k
            simp [gradient,coordinateDerivative,hf,fderiv_const_smul (hdiff g hg ⟨hx,hxN⟩)]
          have hD' : gradient (a • f g) (chartFlatten Q i γ x) =
              a • gradient (f g) (chartFlatten Q i γ x) := hf ▸ hD
          simp only [G,traceLocalLiftGrad, traceChartTransportGrad,hf, Pi.smul_apply, hD',
            Matrix.mulVec_smul, smul_add, smul_smul, smul_eq_mul]
          rw [mul_comm a (θ x)]
        · simp [hzero _ _ hxN]
      · simp [hx]
  · intro g hg
    obtain ⟨ht,hb⟩ := Classical.choose_spec (hC g hg)
    rw [hEeq g hg]
    refine ⟨isTraceOf_congr_interior ht (EventuallyEq.refl _ _) (hI g),?_,?_⟩
    · have he : PDE.w1pNorm U p (hWu g hg).toW1pFunction =
          PDE.w1pNorm U p (hW g hg).toW1pFunction :=
        w1pPairNorm_congr_ae (EventuallyEq.refl _ _) (hI g).symm
      rw [he]
      exact hb
    · intro hgc
      exact exists_lipschitzRepresentative_traceLocalModel hU hN hQ hγ hUN hζ hζK hζN
        hθ hθK hθN hθ1 hgc

end QSH
