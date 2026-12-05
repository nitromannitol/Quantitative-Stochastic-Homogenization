import QuantitativeStochasticHomogenization.Ch11.Sec03.Stationarity
import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletBoundaryScaling

/-!
# Rescaling of Lagrangians

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10: the oscillating Lagrangian `(p, x) ↦ L(p, x / ε)` is again a
Lagrangian, so that the unit-scale results apply at every scale `ε`.

* `Lagrangian.rescale L c`: the Lagrangian `(p, x) ↦ L(p, c x)`, `c ≠ 0`.
* `Lagrangian.rescale_apply`, `Lagrangian.flux_rescale`: its value and its flux.
* `Lagrangian.mu_rescale`: `μ(c⁻¹ Q, p)` for the rescaled Lagrangian is `μ(Q, p)` for `L`.
* `Lagrangian.IsMinimizer.rescale`: if `v` is the minimizer on `Q`, then `x ↦ c⁻¹ v(c x)` is the
  minimizer on `c⁻¹ Q` for the rescaled Lagrangian.
-/

open MeasureTheory
open scoped Pointwise

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

namespace Lagrangian

/-- **The rescaled Lagrangian** `(p, x) ↦ L(p, c x)`, `c ≠ 0`; for `c = ε⁻¹` this is the
oscillating Lagrangian `L(p, x/ε)` of Section 11.4. -/
def rescale (L : Lagrangian d Λ K) (c : ℝ) (hc : c ≠ 0) : Lagrangian d Λ K where
  toFun p x := L.toFun p (c • x)
  measurable := L.measurable.comp (measurable_fst.prodMk (measurable_snd.const_smul c))
  flux_le p := (Measure.quasiMeasurePreserving_smul volume hc).ae (L.flux_le p)
  quarter_le_midpoint p₁ p₂ x := L.quarter_le_midpoint p₁ p₂ (c • x)
  midpoint_le p₁ p₂ x := L.midpoint_le p₁ p₂ (c • x)
  growth_lower p x := L.growth_lower p (c • x)
  growth_upper p x := L.growth_upper p (c • x)

/-- The rescaled Lagrangian evaluated at `(p, x)` is `L` evaluated at `(p, c x)`. -/
theorem rescale_apply (L : Lagrangian d Λ K) {c : ℝ} (hc : c ≠ 0) (p x : Vec d) :
    (L.rescale c hc).toFun p x = L.toFun p (c • x) :=
  rfl

/-- The flux of the rescaled Lagrangian at `(p, x)` is the flux of `L` at `(p, c x)`. -/
theorem flux_rescale (L : Lagrangian d Λ K) {c : ℝ} (hc : c ≠ 0) (p x : Vec d) :
    (L.rescale c hc).flux p x = L.flux p (c • x) :=
  rfl

private theorem measurableSet_inv_smul_aux {c : ℝ} (hc : 0 < c) {Q : Set (Vec d)}
    (hQm : MeasurableSet Q) : MeasurableSet (c⁻¹ • Q) :=
  hQm.const_smul_of_ne_zero (inv_pos.mpr hc).ne'

private theorem volume_inv_smul_aux {c : ℝ} {Q : Set (Vec d)}
    (hQt : volume Q ≠ ⊤) : volume (c⁻¹ • Q) ≠ ⊤ := by
  rw [Measure.addHaar_smul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQt

private theorem H01.rescale_aux {c : ℝ} (hc : 0 < c) {Q : Set (Vec d)} (hQm : MeasurableSet Q)
    (hQt : volume Q ≠ ⊤) {u : Vec d → ℝ} {g : Vec d → Vec d} (h : H01 Q u g) :
    H01 (c⁻¹ • Q) (fun x => c⁻¹ * u (c • x)) (fun x => g (c • x)) :=
  H01.comp_smul_inv (measurableSet_inv_smul_aux hc hQm) (volume_inv_smul_aux hQt) hc
    (by rwa [smul_inv_smul₀ hc.ne'])

private theorem H01.rescale_inv_aux {c : ℝ} (hc : 0 < c) {Q : Set (Vec d)}
    (hQm : MeasurableSet Q) (hQt : volume Q ≠ ⊤) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (h : H01 (c⁻¹ • Q) u g) :
    H01 Q (fun x => c * u (c⁻¹ • x)) (fun x => g (c⁻¹ • x)) := by
  have := H01.comp_smul_inv hQm hQt (inv_pos.mpr hc) h
  simpa only [inv_inv] using this

private theorem setAverage_rescale_aux {c : ℝ} (hc : 0 < c) (Q : Set (Vec d)) (F : Vec d → ℝ) :
    ⨍ x in c⁻¹ • Q, F (c • x) = ⨍ y in Q, F y := by
  have := TwoScale.setAverage_smul_eq hc (c⁻¹ • Q) F
  rw [smul_inv_smul₀ hc.ne'] at this
  exact this.symm

/-- `μ` of the rescaled Lagrangian on `c⁻¹ Q` is `μ` of `L` on `Q`. -/
theorem mu_rescale (L : Lagrangian d Λ K) {c : ℝ} (hc : 0 < c) {Q : Set (Vec d)}
    (hQm : MeasurableSet Q) (hQt : volume Q ≠ ⊤) (p : Vec d) :
    (L.rescale c hc.ne').mu (c⁻¹ • Q) p = L.mu Q p := by
  unfold mu
  congr 1
  ext E
  constructor
  · rintro ⟨u, g, h, rfl⟩
    refine ⟨fun y => c * u (c⁻¹ • y), fun y => g (c⁻¹ • y),
      H01.rescale_inv_aux hc hQm hQt h, ?_⟩
    have := setAverage_rescale_aux hc Q (fun y => L.toFun (p + g (c⁻¹ • y)) y)
    simp only [inv_smul_smul₀ hc.ne'] at this
    exact this
  · rintro ⟨u, g, h, rfl⟩
    refine ⟨fun x => c⁻¹ * u (c • x), fun x => g (c • x), H01.rescale_aux hc hQm hQt h, ?_⟩
    exact (setAverage_rescale_aux hc Q (fun y => L.toFun (p + g y) y)).symm

/-- Minimizers rescale: `x ↦ c⁻¹ v (c x)` minimizes `μ(c⁻¹ Q, p)` for the rescaled Lagrangian. -/
theorem IsMinimizer.rescale {L : Lagrangian d Λ K} {c : ℝ} (hc : 0 < c) {Q : Set (Vec d)}
    (hQm : MeasurableSet Q) (hQt : volume Q ≠ ⊤) {p : Vec d} {v : Vec d → ℝ}
    {g : Vec d → Vec d} (hv : L.IsMinimizer Q p v g) :
    (L.rescale c hc.ne').IsMinimizer (c⁻¹ • Q) p (fun x => c⁻¹ * v (c • x))
      (fun x => g (c • x)) := by
  refine ⟨(H01.rescale_aux hc hQm hQt hv.1).congr (fun x => ?_) (fun x => rfl), ?_⟩
  · have hdot : dot p (c • x) = c * dot p x := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [hdot, mul_sub, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  · rw [mu_rescale L hc hQm hQt p, ← hv.2]
    exact setAverage_rescale_aux hc Q (fun y => L.toFun (g y) y)

end Lagrangian

end QSH
