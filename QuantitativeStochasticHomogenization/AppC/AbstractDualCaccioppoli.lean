import QuantitativeStochasticHomogenization.AppB.LocalZeroBoundaryDualNorm
import QuantitativeStochasticHomogenization.AppC.LipschitzCaccioppoli
import QuantitativeStochasticHomogenization.Ch03.Sec03.EllipticRepresentative

/-!
# Caccioppoli estimates for zero-boundary dual data

The global and boundary-local estimates apply to an arbitrary continuous
functional on the zero-boundary Sobolev graph.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Lemma C.8 for an arbitrary zero-boundary Sobolev dual element. -/
theorem lemma_C_8_zeroBoundaryDual {Λ : ℝ} (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d)
      (L : PDE.H10Graph hU.1 →L[ℝ] ℝ), H01 U u g →
      (∀ φ : PDE.WeakTestFunction U,
        (∫ x in U, dot ((a x).mulVec (g x)) (gradient φ.toFun x)) =
          L (PDE.smoothCompactlySupportedH1GraphToH10Graph hU.1 φ)) →
      ENNReal.ofReal (vectorRms volume U g) ≤
          ENNReal.ofReal C * zeroBoundaryDualLocalNorm hU.1 (Subset.rfl) L ∧
        ∀ z ∈ frontier U, ∀ r : ℝ, 0 < r →
          ENNReal.ofReal (vectorRms volume (ball z (r / 2) ∩ U) g) ≤
            ENNReal.ofReal C * (ENNReal.ofReal (r⁻¹ * scalarRms volume (ball z r ∩ U) u) +
              zeroBoundaryDualLocalNorm hU.1 (inter_subset_right : ball z r ∩ U ⊆ U) L) := by
  obtain ⟨C, hC, hestimate⟩ := lemma_C_8 hΛ hU hUb
  refine ⟨C, hC, ?_⟩
  intro a u g L hu heq
  obtain ⟨f, F, hf, hF, hrep⟩ := exists_zeroBoundary_dual_representation hU.1 L
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUb.measure_lt_top.ne
  have hflux : ∀ i, MemLp (fun x => (a x).mulVec (g x) i) 2 (volume.restrict U) := by
    have hEll := isEllipticFieldOn_ellipticFieldOf hΛ a hU.1.measurableSet
    have h := PDE.memVectorL2On_matVecMul_of_isEllipticFieldOn hEll (f := g)
      (fun i => hu.2.1.eval i)
    intro i
    refine (h i).ae_eq ?_
    filter_upwards [ae_restrict_of_ae (ellipticFieldOf_ae_eq hΛ a)] with x hx
    change ((ellipticFieldOf a x).mulVec (g x)) i = _
    rw [hx]
  have hlocflux : ∀ i, LocallyIntegrableOn (fun x => (a x).mulVec (g x) i) U volume :=
    fun i => IntegrableOn.locallyIntegrableOn ((hflux i).integrable (by norm_num))
  have hlocF : ∀ i, LocallyIntegrableOn (fun x => F x i) U volume :=
    fun i => IntegrableOn.locallyIntegrableOn ((hF i).integrable (by norm_num))
  have hlocf : LocallyIntegrableOn f U volume :=
    IntegrableOn.locallyIntegrableOn (hf.integrable (by norm_num))
  have hdiv : HasWeakDivergence U (fun x => (a x).mulVec (g x) + F x) (fun x => -f x) := by
    refine ⟨fun i => (hlocflux i).add (hlocF i), hlocf.neg, ?_⟩
    intro ψ hψ
    let φ : PDE.WeakTestFunction U := ⟨ψ, hψ.1, hψ.2.1, hψ.2.2⟩
    have hint : ∀ {G : Vec d → Vec d},
        (∀ i, LocallyIntegrableOn (fun x => G x i) U volume) →
        IntegrableOn (fun x => dot (G x) (gradient ψ x)) U volume := by
      intro G hG
      unfold dot
      exact integrable_finsetSum _ fun i _ =>
        integrableOn_mul_spatialTest (hG i) (isSpatialTest_coordinateDerivative hψ i)
    have hif : IntegrableOn (fun x => f x * ψ x) U volume :=
      integrableOn_mul_spatialTest hlocf hψ
    have he := heq φ
    rw [hrep φ, integral_sub hif (hint hlocF)] at he
    have hsplit : (fun x => dot ((a x).mulVec (g x) + F x) (gradient ψ x)) =
        fun x => dot ((a x).mulVec (g x)) (gradient ψ x) + dot (F x) (gradient ψ x) := by
      funext x
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hsplit, integral_add (hint hlocflux) (hint hlocF)]
    simp only [neg_mul, integral_neg, neg_neg]
    change (∫ x in U, dot ((a x).mulVec (g x)) (gradient ψ x)) = _ at he
    linarith
  obtain ⟨hglobal, hlocal⟩ := hestimate a u g f F hu hf hF hdiv
  constructor
  · rw [zeroBoundaryDualLocalNorm_eq hU.1 Subset.rfl L f F hrep]
    exact hglobal
  · intro z hz r hr
    rw [zeroBoundaryDualLocalNorm_eq hU.1 inter_subset_right L f F hrep]
    exact hlocal z hz r hr

end QSH
