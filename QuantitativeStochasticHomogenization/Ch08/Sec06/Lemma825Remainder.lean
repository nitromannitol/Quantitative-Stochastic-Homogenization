import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma825Expansion
import QuantitativeStochasticHomogenization.Ch08.Sec01.FluxSourceEnergy
import QuantitativeStochasticHomogenization.Ch08.Sec02.ResidualRepresentative
import EllipticRegularity.Parabolic.NashLower.Restrict

/-!
# Lemma 8.25: the equation (8.86) for `w = H - Q - v`

Armstrong–Kuusi–Mourrat, Section 8.6, the proof of Lemma 8.25 (AKM.txt 20958–20994). On a slab
`B_R × [s, T]` with `1 ≤ s`, let `U_Q` and `U_v` be the energy solutions of the Cauchy problems
for `Q` and `v` (`exists_cauchySolution_greenInitialValueApprox`,
`exists_cauchySolution_greenCorrectorInitialError`). Then
`w = H - U_Q - U_v ∈ H¹_par(B_R × [s, T])` (`greenRemainderParH1`) and, by Lemma 8.24
(`lemma824_weak_identity`) minus the weak equations of `U_Q` and `U_v`, `w` solves (8.86)
`∂ₜw = ∇·(a∇w + F) + f` weakly, with `F = greenExpansionFlux` and `f = greenExpansionSource`
(`isParabolicFluxSourceSolution_greenRemainder`).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}

/-- **`w = H - U_Q - U_v` on `B_R × [s, T]`** for elements `U_Q`, `U_v` of
`H¹_par(ℝ^d × [s, T])`. -/
def greenRemainderParH1 (hsymm : aBar.transpose = aBar) (cd : CorrectorData a aBar) (y : Vec d)
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s)
    (UQ Uv : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T)) :
    PDE.ParH1Function (ball (0 : Vec d) R) (Icc s T) :=
  parH1Sub (parH1Sub (greenTwoScaleExpansionParH1 hsymm cd y hφ hR hs)
    (PDE.Parabolic.NashLower.restrictParH1 (subset_univ _) subset_rfl UQ))
    (PDE.Parabolic.NashLower.restrictParH1 (subset_univ _) subset_rfl Uv)

theorem greenRemainderParH1_toFun (hsymm : aBar.transpose = aBar) (cd : CorrectorData a aBar)
    (y : Vec d) (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s)
    (UQ Uv : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T)) (z : Vec d × ℝ) :
    (greenRemainderParH1 hsymm cd y hφ hR hs UQ Uv).toFun z =
      greenTwoScaleExpansion aBar cd.φ z.2 z.1 y - UQ.toFun z - Uv.toFun z := rfl

theorem greenRemainderParH1_grad (hsymm : aBar.transpose = aBar) (cd : CorrectorData a aBar)
    (y : Vec d) (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs : 0 < s)
    (UQ Uv : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T)) (z : Vec d × ℝ) :
    (greenRemainderParH1 hsymm cd y hφ hR hs UQ Uv).grad z =
      greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ z.2 z.1 y - UQ.grad z - Uv.grad z := rfl

/-- The weak-formulation integrand of the parabolic library in the notation of `Front`. -/
theorem parWeakIntegrand_eq_dot (A : Vec d × ℝ → Mat d) {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) (φ : Vec d × ℝ → ℝ) (z : Vec d × ℝ) :
    PDE.parWeakIntegrand A u φ z =
      -(u.toFun z * PDE.parTimeDeriv φ z) + dot ((A z).mulVec (u.grad z)) (PDE.parSpaceGrad φ z) :=
  rfl

/-- **(8.86): `w = H - U_Q - U_v` solves `∂ₜw = ∇·(a∇w + F) + f` weakly on `B_R × [s, T]`**
for `1 ≤ s`, with `F = greenExpansionFlux` and `f = greenExpansionSource`, when `U_Q` and `U_v`
solve `∂ₜu = ∇·(a∇u)` weakly on `ℝ^d × [s, T]`: Lemma 8.24 minus the two weak equations. -/
theorem isParabolicFluxSourceSolution_greenRemainder (hsymm : aBar.transpose = aBar)
    (hdet : IsUnit aBar.det) (cd : CorrectorData a aBar) (y : Vec d)
    (hφ : ∀ t : ℝ, 0 < t → ∀ k : Fin d, HasHeatAverage (cd.φ (unitVector k)) t y)
    {R s T : ℝ} (hR : 0 < R) (hs1 : 1 ≤ s)
    {UQ Uv : PDE.ParH1Function (univ : Set (Vec d)) (Icc s T)}
    (hQ : PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1) univ (Icc s T) UQ)
    (hv : PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1) univ (Icc s T) Uv) :
    IsParabolicFluxSourceSolution (ball (0 : Vec d) R) (Icc s T)
      (greenRemainderParH1 hsymm cd y hφ hR (zero_lt_one.trans_le hs1) UQ Uv)
      (fun z => (a z.1).mulVec
          ((greenRemainderParH1 hsymm cd y hφ hR (zero_lt_one.trans_le hs1) UQ Uv).grad z) +
        greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y)
      (fun z => greenExpansionSource aBar cd.φ z.2 z.1 y) := by
  intro χ
  beta_reduce
  set S : Set (Vec d × ℝ) := ball (0 : Vec d) R ×ˢ Icc s T with hSdef
  have hsub : tsupport χ.toFun ⊆ S := χ.tsupport_subset.trans
    (prod_mono subset_rfl interior_subset)
  -- `χ` as a test function of Lemma 8.24
  let ψ : PDE.ParTestFunction (univ : Set (Vec d)) (Ioi (1 : ℝ)) :=
    ⟨χ.toFun, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset.trans (prod_mono (subset_univ _)
      (by rw [interior_Icc]; exact fun t ht => lt_of_le_of_lt hs1 ht.1))⟩
  obtain ⟨hHi, hH0⟩ := lemma824_weak_identity hsymm hdet cd y hφ ψ
  -- the weak equations of `U_Q` and `U_v` on the slab
  obtain ⟨hQi, hQ0⟩ := PDE.Parabolic.NashLower.isParabolicWeakSolution_restrict
    (subset_univ (ball (0 : Vec d) R)) subset_rfl hQ χ
  obtain ⟨hvi, hv0⟩ := PDE.Parabolic.NashLower.isParabolicWeakSolution_restrict
    (subset_univ (ball (0 : Vec d) R)) subset_rfl hv χ
  set HI : Vec d × ℝ → ℝ := fun z => -(greenTwoScaleExpansion aBar cd.φ z.2 z.1 y *
      PDE.parTimeDeriv χ.toFun z) +
    dot ((a z.1).mulVec (greenTwoScaleExpansionGrad aBar cd.φ cd.Dφ z.2 z.1 y) +
      greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y) (PDE.parSpaceGrad χ.toFun z) -
    greenExpansionSource aBar cd.φ z.2 z.1 y * χ.toFun z with hHIdef
  set QI := PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1)
    (PDE.Parabolic.NashLower.restrictParH1 (subset_univ (ball (0 : Vec d) R)) subset_rfl UQ)
    χ.toFun with hQIdef
  set VI := PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1)
    (PDE.Parabolic.NashLower.restrictParH1 (subset_univ (ball (0 : Vec d) R)) subset_rfl Uv)
    χ.toFun with hVIdef
  have key : ∀ z, -((greenRemainderParH1 hsymm cd y hφ hR (zero_lt_one.trans_le hs1) UQ Uv).toFun
        z * PDE.parTimeDeriv χ.toFun z) +
      dot ((a z.1).mulVec
          ((greenRemainderParH1 hsymm cd y hφ hR (zero_lt_one.trans_le hs1) UQ Uv).grad z) +
        greenExpansionFlux a aBar cd.φ cd.S z.2 z.1 y) (PDE.parSpaceGrad χ.toFun z) -
      greenExpansionSource aBar cd.φ z.2 z.1 y * χ.toFun z = HI z - QI z - VI z := by
    intro z
    simp only [hHIdef, hQIdef, hVIdef, parWeakIntegrand_eq_dot, greenRemainderParH1_toFun,
      greenRemainderParH1_grad, PDE.Parabolic.NashLower.restrictParH1_toFun,
      PDE.Parabolic.NashLower.restrictParH1_grad, Matrix.mulVec_sub, dot,
      Pi.add_apply, Pi.sub_apply, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hHS : IntegrableOn HI S := hHi.integrableOn
  have hint : IntegrableOn (fun z => HI z - QI z - VI z) S := (hHS.sub hQi).sub hvi
  have hSm : MeasurableSet S := measurableSet_slab_l825h R s T
  refine ⟨hint.congr_fun (fun z _ => (key z).symm) hSm, ?_⟩
  -- the integrand of Lemma 8.24 vanishes off the support of `χ`
  have hHzero : ∫ z in S, HI z = 0 := by
    have hoff : ∀ z, z ∉ tsupport χ.toFun → HI z = 0 := by
      intro z hz
      have h0 : fderiv ℝ χ.toFun z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
      have h1 : χ.toFun z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hHIdef, PDE.parTimeDeriv, PDE.parSpaceGrad, h0, h1, dot]
    rw [PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off' (subset_univ S)
      (isClosed_tsupport _).measurableSet hsub hoff, setIntegral_univ]
    exact hH0
  refine (setIntegral_congr_fun hSm fun z _ => key z).trans ?_
  have e1 : ∫ z in S, HI z - QI z - VI z = (∫ z in S, HI z - QI z) - ∫ z in S, VI z :=
    integral_sub (hHS.sub hQi) hvi
  have e2 : ∫ z in S, HI z - QI z = (∫ z in S, HI z) - ∫ z in S, QI z := integral_sub hHS hQi
  rw [e1, e2, hHzero, hQ0, hv0]
  ring

end QSH
