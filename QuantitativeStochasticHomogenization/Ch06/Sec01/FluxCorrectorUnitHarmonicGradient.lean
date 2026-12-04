import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitEllipticity
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof
import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicGrowth
import QuantitativeStochasticHomogenization.Ch03.Sec04.UncenteredSublinearity
import QuantitativeStochasticHomogenization.Ch01.Sec05.HomogenizedInterior

/-!
# Corrector gradients at unit ellipticity

A sublinear corrector for a unit-elliptic coefficient field has zero gradient almost everywhere.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- At unit ellipticity, the gradient of a corrector of any slope vanishes almost everywhere. -/
theorem Corrector.ae_grad_eq_zero_of_unit_ellipticity (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} {e : Vec d} (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)), φ.grad a x = 0 := by
  classical
  filter_upwards [φ.weak_gradient, φ.locally_square_integrable, φ.harmonic, φ.sublinear]
    with a hw hloc hharm hsub
  have hdiv : HasWeakDivergence Set.univ (φ.grad a) (fun _ => 0) := by
    have h := hasWeakDivergence_add hharm (hasWeakDivergence_const (-e))
    refine h.congr_ae ?_ (Eventually.of_forall fun _ => by simp)
    exact Eventually.of_forall fun x => by
      simp only [a.eq_one_of_unit_ellipticity x, Matrix.one_mulVec]
      abel
  have hballs : ∀ R : ℝ, 0 < R → IsL2HarmonicOn 1 (ball 0 R) (φ.potential a) := by
    intro R hR
    refine ⟨(hloc R hR).1, φ.grad a, memLp_pi_iff.mp (hloc R hR).2,
      hw.mono_univ, ?_⟩
    simpa only [Matrix.one_mulVec] using
      (hdiv.mono_univ : HasWeakDivergence (ball 0 R) (φ.grad a) (fun _ => 0))
  have hgrowth : φ.potential a ∈ growthHarmonicSpace 1 0 := by
    refine ⟨hballs, ?_⟩
    simpa only [zero_add, pow_one, scalarRms] using
      sublinear_uncentered_of_centered (φ.potential a) (fun R hR => (hloc R hR).1) hsub
  have hbound : HomogenizedMatrixBounds (1 : Mat d) 1 := by
    intro ξ
    simp only [Matrix.one_mulVec, one_mul, euclideanSq, le_refl, and_self]
  obtain ⟨p, hp, hφp⟩ := exists_harmonicPoly_ae_of_growth hd (by norm_num : (1 : ℝ) ≤ 1)
    0 (A := (1 : Mat d)) (by simp) hbound hgrowth
  obtain ⟨⟨Q, hQ, hQe⟩, -⟩ := hp
  have hQC : Q = MvPolynomial.C (Q.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ)
  have hpconst : p = fun _ => Q.coeff 0 := by
    funext x
    calc
      p x = MvPolynomial.eval x Q := hQe x
      _ = MvPolynomial.eval x (MvPolynomial.C (Q.coeff 0)) := congrArg (MvPolynomial.eval x) hQC
      _ = Q.coeff 0 := MvPolynomial.eval_C (f := x) _
  have hconst : ∀ᵐ x ∂(volume.restrict (Set.univ : Set (Vec d))),
      (fun _ : Vec d => Q.coeff 0) x = φ.potential a x := by
    rw [Measure.restrict_univ]
    filter_upwards [hφp] with x hx
    rw [hpconst] at hx
    exact hx.symm
  have hgrad := TwoScale.ae_gradient_eq_of_ae_eq isOpen_univ hw
    (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Vec d => Q.coeff 0)) hconst
  rw [Measure.restrict_univ] at hgrad
  filter_upwards [hgrad] with x hx
  funext i
  have hi := congrFun hx i
  simpa only [gradient, coordinateDerivative, fderiv_const_apply, zero_apply,
    Pi.zero_apply] using hi.symm

end QSH
