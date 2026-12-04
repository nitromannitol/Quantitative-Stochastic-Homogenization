import QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import EllipticRegularity.Parabolic.WeakSlice.Product
import PDEFoundation.Sobolev.ClassicalLaplacian

/-!
# Integration by parts for parabolic weak gradients

Space-time integration by parts for coordinate weak gradients and smooth tests.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem parSpaceGrad_slice {ψ : Vec d × ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Vec d) (t : ℝ) (i : Fin d) :
    PDE.euclideanCoordDeriv i (fun y => ψ (y, t)) x = PDE.parSpaceGrad ψ (x, t) i := by
  have h1 := ((hψ.differentiable (by simp) (x, t)).hasFDerivAt)
  have h2 : HasFDerivAt (fun y : Vec d => ((y, t) : Vec d × ℝ))
      ((ContinuousLinearMap.id ℝ (Vec d)).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  change fderiv ℝ (ψ ∘ fun y : Vec d => (y, t)) x (PDE.basisVec i) = _
  rw [(h1.comp x h2).fderiv]
  simp [PDE.parSpaceGrad]

/-- A coordinate weak gradient can be integrated by parts against a smooth
space-time test supported spatially in the domain. -/
theorem integral_parSpaceGrad_eq_neg {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) (ψ : Vec d × ℝ → ℝ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U ×ˢ (Set.univ : Set ℝ)) (j : Fin d) :
    IntegrableOn (fun z => u.toFun z * PDE.parSpaceGrad ψ z j) (U ×ˢ I) ∧
    IntegrableOn (fun z => u.grad z j * ψ z) (U ×ˢ I) ∧
    (∫ z in U ×ˢ I, u.toFun z * PDE.parSpaceGrad ψ z j) =
      -(∫ z in U ×ˢ I, u.grad z j * ψ z) := by
  have hψd : Continuous (fun z => PDE.parSpaceGrad ψ z j) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψdc : HasCompactSupport (fun z => PDE.parSpaceGrad ψ z j) :=
    hψc.fderiv_apply (𝕜 := ℝ) (PDE.basisVec j, 0)
  have hleft : IntegrableOn (fun z => u.toFun z * PDE.parSpaceGrad ψ z j) (U ×ˢ I) :=
    u.memL2.integrable_mul ((hψd.memLp_of_hasCompactSupport (p := 2) hψdc).restrict _)
  have hright : IntegrableOn (fun z => u.grad z j * ψ z) (U ×ˢ I) :=
    (u.gradMemL2 j).integrable_mul ((hψ.continuous.memLp_of_hasCompactSupport (p := 2) hψc).restrict _)
  refine ⟨hleft, hright, ?_⟩
  rw [(PDE.Parabolic.WeakSlice.integral_prod_slices hleft).2,
    (PDE.Parabolic.WeakSlice.integral_prod_slices hright).2, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [u.sliceWeakGradient] with t ht
  have hemb : Topology.IsClosedEmbedding (fun x : Vec d => (x, t)) := by
    have h : Isometry (fun x : Vec d => (x, t)) := by
      intro x y
      simp [Prod.edist_eq]
    exact h.isClosedEmbedding
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => ψ (x, t)) :=
    hψ.comp (contDiff_id.prodMk contDiff_const)
  have hcompact : HasCompactSupport (fun x : Vec d => ψ (x, t)) :=
    hψc.comp_isClosedEmbedding hemb
  have hsupp : tsupport (fun x : Vec d => ψ (x, t)) ⊆ U := by
    intro x hx
    have hx' : (x, t) ∈ tsupport ψ :=
      tsupport_comp_subset_preimage ψ hemb.continuous hx
    exact (hψU hx').1
  have hw := ht j (fun x => ψ (x, t)) hsmooth hcompact hsupp
  have hslice (x : Vec d) :
      fderiv ℝ (fun y => ψ (y, t)) x (PDE.basisVec j) = PDE.parSpaceGrad ψ (x, t) j :=
    parSpaceGrad_slice hψ x t j
  simpa only [PDE.parSlice, PDE.euclideanCoordDeriv, hslice] using hw


private theorem parSpaceGrad_smooth {ψ : Vec d × ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => PDE.parSpaceGrad ψ z i) := by
  exact (hψ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const

private theorem parSpaceGrad_support {ψ : Vec d × ℝ → ℝ} (i : Fin d) :
    tsupport (fun z => PDE.parSpaceGrad ψ z i) ⊆ tsupport ψ :=
  tsupport_fderiv_apply_subset ℝ (PDE.basisVec i, 0)

/-- The constant coefficient parabolic equation in adjoint distributional form. -/
theorem integral_constant_caloric_adjoint {U : Set (Vec d)} {I : Set ℝ}
    (A : PDE.Mat d) (u : PDE.ParH1Function U I)
    (hu : PDE.IsParabolicWeakSolution (fun _ => A) U I u)
    (φ : Vec d × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ U ×ˢ interior I) :
    IntegrableOn (fun z => u.toFun z * (PDE.parTimeDeriv φ z +
      ∑ i : Fin d, ∑ j : Fin d, A i j *
        PDE.parSpaceGrad (fun w => PDE.parSpaceGrad φ w i) z j)) (U ×ˢ I) ∧
    (∫ z in U ×ˢ I, u.toFun z * (PDE.parTimeDeriv φ z +
      ∑ i : Fin d, ∑ j : Fin d, A i j *
        PDE.parSpaceGrad (fun w => PDE.parSpaceGrad φ w i) z j)) = 0 := by
  let ψ : PDE.ParTestFunction U (interior I) := ⟨φ, hφ.of_le (by simp), hφc, hφs⟩
  have hψs : ∀ i : Fin d, tsupport (fun z => PDE.parSpaceGrad φ z i) ⊆ U ×ˢ (Set.univ : Set ℝ) := by
    intro i
    exact (parSpaceGrad_support i).trans (hφs.trans (prod_mono subset_rfl (subset_univ _)))
  have hψc : ∀ i : Fin d, HasCompactSupport (fun z => PDE.parSpaceGrad φ z i) := by
    intro i
    exact hφc.fderiv_apply (𝕜 := ℝ) (PDE.basisVec i, 0)
  have hibp := fun i j : Fin d => integral_parSpaceGrad_eq_neg u
    (fun z => PDE.parSpaceGrad φ z i) (parSpaceGrad_smooth hφ i) (hψc i) (hψs i) j
  have htime : IntegrableOn (fun z => u.toFun z * PDE.parTimeDeriv φ z) (U ×ˢ I) := by
    have hc : Continuous (PDE.parTimeDeriv φ) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcc : HasCompactSupport (PDE.parTimeDeriv φ) :=
      hφc.fderiv_apply (𝕜 := ℝ) (0, 1)
    exact u.memL2.integrable_mul ((hc.memLp_of_hasCompactSupport (p := 2) hcc).restrict _)
  have hleft : ∀ i j : Fin d, IntegrableOn (fun z =>
      A i j * (u.toFun z * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad φ w i) z j))
      (U ×ˢ I) := fun i j => ((hibp i j).1).const_mul _
  have hright : ∀ i j : Fin d, IntegrableOn (fun z =>
      A i j * (u.grad z j * PDE.parSpaceGrad φ z i)) (U ×ˢ I) :=
    fun i j => ((hibp i j).2.1).const_mul _
  have hspatial : IntegrableOn (fun z => ∑ i : Fin d, ∑ j : Fin d,
      A i j * (u.toFun z * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad φ w i) z j))
      (U ×ˢ I) := integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => hleft i j
  have hflux : IntegrableOn (fun z => ∑ i : Fin d, ∑ j : Fin d,
      A i j * (u.grad z j * PDE.parSpaceGrad φ z i)) (U ×ˢ I) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hright i j
  have hsplitL : (∫ z in U ×ˢ I, ∑ i : Fin d, ∑ j : Fin d,
      A i j * (u.toFun z * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad φ w i) z j)) =
      ∑ i : Fin d, ∑ j : Fin d, A i j *
        ∫ z in U ×ˢ I, u.toFun z * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad φ w i) z j := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hleft i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hleft i j)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have hsplitR : (∫ z in U ×ˢ I, ∑ i : Fin d, ∑ j : Fin d,
      A i j * (u.grad z j * PDE.parSpaceGrad φ z i)) =
      ∑ i : Fin d, ∑ j : Fin d, A i j *
        ∫ z in U ×ˢ I, u.grad z j * PDE.parSpaceGrad φ z i := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hright i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hright i j)]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  have heq : (∫ z in U ×ˢ I, ∑ i : Fin d, ∑ j : Fin d,
      A i j * (u.toFun z * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad φ w i) z j)) =
      -(∫ z in U ×ˢ I, ∑ i : Fin d, ∑ j : Fin d,
        A i j * (u.grad z j * PDE.parSpaceGrad φ z i)) := by
    rw [hsplitL, hsplitR, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hibp i j).2.2]
    ring
  have hweak := (hu ψ).2
  have hweak' : (∫ z in U ×ˢ I, -(u.toFun z * PDE.parTimeDeriv φ z) +
      ∑ i : Fin d, ∑ j : Fin d, A i j * (u.grad z j * PDE.parSpaceGrad φ z i)) = 0 := by
    convert hweak using 1
    apply integral_congr_ae
    filter_upwards with z
    simp only [PDE.parWeakIntegrand, PDE.vecDot, PDE.matVecMul, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    exact Finset.sum_congr rfl fun j _ => by ring
  change (∫ z in U ×ˢ I, ((-(fun z => u.toFun z * PDE.parTimeDeriv φ z)) +
    (fun z => ∑ i : Fin d, ∑ j : Fin d, A i j *
      (u.grad z j * PDE.parSpaceGrad φ z i))) z) = 0 at hweak'
  rw [integral_add' htime.neg hflux, integral_neg'] at hweak'
  have hpt : (fun z => u.toFun z * (PDE.parTimeDeriv φ z +
      ∑ i : Fin d, ∑ j : Fin d, A i j *
        PDE.parSpaceGrad (fun w => PDE.parSpaceGrad φ w i) z j)) =
      (fun z => u.toFun z * PDE.parTimeDeriv φ z +
        ∑ i : Fin d, ∑ j : Fin d, A i j *
          (u.toFun z * PDE.parSpaceGrad (fun w => PDE.parSpaceGrad φ w i) z j)) := by
    funext z
    simp only [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hpt]
  refine ⟨htime.add hspatial, ?_⟩
  rw [integral_add htime hspatial, heq]
  linarith

end QSH
