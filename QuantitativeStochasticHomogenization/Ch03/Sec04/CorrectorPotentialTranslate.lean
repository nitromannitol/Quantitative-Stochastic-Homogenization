import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroWeakGradientConstant
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestCorrectorTranslation

/-!
# The translated corrector potential

`ℤ^d`-stationarity of the corrector gradient `∇φ_e` gives, almost surely, a constant
`κ = κ(a)` with `φ_e(τ_v a) = φ_e(a)(· + v) − κ` almost everywhere, for every lattice vector `v`
(`Corrector.stationary` and `ae_eq_const_of_zero_weak_gradient`, as in the proof of Theorem 4.1,
`Corrector.isStationaryRandomField_stationaryPotential`).

* `CorrectorRepresentation.corrector_ae_exists_potential_translate`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-- **The translated potential** (`ℤ^d`-stationarity of `∇φ_e`): almost surely,
`φ_e(τ_v a) = φ_e(a)(· + v) − κ` almost everywhere, for a constant `κ = κ(a)`. -/
theorem corrector_ae_exists_potential_translate (hd : 0 < d) {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) {e : Vec d} (φ : Corrector P e) (z : LatticeIndex d) :
    ∀ᵐ a ∂P, ∃ κ : ℝ, φ.potential (translate (latticeShift z) a) =ᵐ[volume]
      fun x => φ.potential a (x + latticeShift z) - κ := by
  set v := latticeShift z with hv
  have hT : MeasurePreserving (translate v) P P := ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  have hq := hT.quasiMeasurePreserving
  filter_upwards [φ.stationary z, φ.weak_gradient, hq.ae φ.weak_gradient] with a hstat hw hwT
  have hleft : HasWeakGradient Set.univ (fun x => φ.potential a (x + v))
      (φ.grad (translate v a)) := by
    have h1 : HasWeakGradient Set.univ (fun x => φ.potential a (x + v))
        (fun x => φ.grad a (x + v)) := by
      simpa only [add_comm] using hw.comp_add_left v
    refine hasWeakGradient_congr_ae isOpen_univ h1 (ae_eq_refl _) ?_
    rw [Measure.restrict_univ]
    exact hstat
  have hwf := hasWeakGradient_sub hleft hwT
  have hloc : LocallyIntegrable
      (fun x => φ.potential a (x + v) - φ.potential (translate v a) x) volume :=
    locallyIntegrableOn_univ.mp (hwf ⟨0, hd⟩).1
  obtain ⟨κ, hκ⟩ := ae_eq_const_of_zero_weak_gradient hloc (fun l ψ hψ => by
    have h := (hwf l).2.2 ψ hψ
    simpa only [Measure.restrict_univ, Pi.sub_apply, sub_self, zero_mul, integral_zero,
      neg_zero] using h)
  refine ⟨κ, ?_⟩
  filter_upwards [hκ] with x hx
  have h : φ.potential a (x + v) - φ.potential (translate v a) x = κ := hx
  linarith

end CorrectorRepresentation

end QSH
