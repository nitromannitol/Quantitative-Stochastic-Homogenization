import QuantitativeStochasticHomogenization.AppE.CauchyDirichletAssembly
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The Cauchy–Dirichlet problem on `U`: the initial trace

Library lemmas (no book statement) for the existence input of Lemma E.8, Step 1 (AKM.txt
30656–30667), first piece of card 4 of the route of `AppE/CauchyDirichletMollified.lean`: the
value at `t = s` of the every-time representative of `exists_domain_parH1_solution` is the datum
`f`, almost everywhere in `U`.

* `ae_eq_of_integral_mul_eq`: two functions integrable on the compacts of an open `U`, with the same
  pairings with the `C¹` tests of `U`, agree almost everywhere in `U` (Mathlib's
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
* `exists_domain_parH1_solution_initial`: `exists_domain_parH1_solution` with `w(·, s) = f` almost
  everywhere in `U`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace QSH.CauchyDirichlet

open PDE (ParCoeffField IsParabolicCoeff)

variable {d : ℕ}

/-- The product of a test of `U` with a function integrable on the compacts of `U` is
integrable. -/
theorem integrable_mul_of_isDomainTest {U : Set (Vec d)} {ψ g : Vec d → ℝ}
    (hψ : IsDomainTest U ψ) (hg : ∀ K : Set (Vec d), IsCompact K → K ⊆ U → IntegrableOn g K) :
    Integrable (fun x => ψ x * g x) := by
  have hK : IsCompact (tsupport ψ) := hψ.2.1
  rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport ψ)
    fun x hx => subset_tsupport ψ (left_ne_zero_of_mul hx)]
  exact (hg _ hK hψ.2.2).continuousOn_mul hψ.1.continuous.continuousOn hK

/-- **The fundamental lemma on an open set**, for the `C¹` tests of `U`: two functions integrable
on the compacts of `U` with the same pairings with these tests agree almost everywhere in `U`. -/
theorem ae_eq_of_integral_mul_eq {U : Set (Vec d)} (hU : IsOpen U) {g h : Vec d → ℝ}
    (hg : ∀ K : Set (Vec d), IsCompact K → K ⊆ U → IntegrableOn g K)
    (hh : ∀ K : Set (Vec d), IsCompact K → K ⊆ U → IntegrableOn h K)
    (heq : ∀ ψ : Vec d → ℝ, IsDomainTest U ψ → ∫ x, g x * ψ x = ∫ x, h x * ψ x) :
    g =ᵐ[volume.restrict U] h := by
  have hloc : LocallyIntegrableOn (g - h) U volume :=
    (locallyIntegrableOn_iff hU.isLocallyClosed).2 fun K hKU hK =>
      (hg K hK hKU).sub (hh K hK hKU)
  have h0 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hc hs => by
    have ht : IsDomainTest U ψ := ⟨hψ.of_le (by exact_mod_cast le_top), hc, hs⟩
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub (integrable_mul_of_isDomainTest ht hg) (integrable_mul_of_isDomainTest ht hh),
      sub_eq_zero]
    simpa only [mul_comm] using heq ψ ht
  rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [h0] with x hx hxU
  exact sub_eq_zero.1 (hx hxU)

/-- **The solution of the Cauchy–Dirichlet problem on `U` with its initial value**:
`exists_domain_parH1_solution`, with `w(·, s) = f` almost everywhere in `U`. -/
theorem exists_domain_parH1_solution_initial {U : Set (Vec d)} (hU : IsOpen U)
    (hUf : volume U ≠ ⊤) {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) :
    ∃ w : PDE.ParH1Function U (Icc s T),
      (fun x => w.toFun (x, s)) =ᵐ[volume.restrict U] f ∧
      (∀ᵐ t ∂(volume.restrict (Icc s T)),
        H01 U (PDE.parSlice w.toFun t) (PDE.parSlice w.grad t)) ∧
      ∀ φ : PDE.ParTestFunction U (interior (Icc s T)),
        IntegrableOn (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (PDE.matVecMul (A z) (w.grad z)) (PDE.parSpaceGrad φ.toFun z))
          (U ×ˢ Icc s T) ∧
        ∫ z in U ×ˢ Icc s T, (-(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (PDE.matVecMul (A z) (w.grad z)) (PDE.parSpaceGrad φ.toFun z)) = 0 := by
  obtain ⟨w, hinit, hH01, heq⟩ := exists_domain_parH1_solution hU hUf hsT ha f hf
  refine ⟨w, ?_, hH01, heq⟩
  have hs : s ∈ Icc s T := ⟨le_rfl, hsT.le⟩
  refine ae_eq_of_integral_mul_eq hU (fun K hK hKU => ?_) (fun K hK _ => ?_) hinit
  · have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact (w.sliceL2loc s hs K hK hKU).integrable (by norm_num)
  · have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact (hf.restrict K).integrable (by norm_num)

end QSH.CauchyDirichlet
