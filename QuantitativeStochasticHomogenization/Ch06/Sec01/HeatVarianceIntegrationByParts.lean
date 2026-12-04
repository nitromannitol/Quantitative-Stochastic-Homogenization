import QuantitativeStochasticHomogenization.AppD.HeatEnergyIdentity
import QuantitativeStochasticHomogenization.AppD.HeatSemigroupDerivatives

/-!
# Gaussian weighted integration by parts for heat flow

Coordinate integration by parts for the heat smoothing of a smooth compactly supported function,
with a translated Gaussian weight.
-/

open MeasureTheory Filter
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem integrable_weighted_heatSmooth_mul {t : ℝ} (ht : 0 < t)
    {f g K : Vec d → ℝ} (hf : IsSmoothCompact f) (hg : IsSmoothCompact g)
    (hK : Continuous K) {C : ℝ} (hC : ∀ x, |K x| ≤ C) :
    Integrable (fun x => K x * (heatSmooth t f x * heatSmooth t g x)) := by
  have h := integrable_kconv_mul (measurable_euclideanHeatKernel t)
    (lintegral_enorm_euclideanHeatKernel_ne_top ht) hf hg
  exact h.bdd_mul hK.aestronglyMeasurable (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hC x)

private theorem coordinateDerivative_mul' {f g : Vec d → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (j : Fin d) (x : Vec d) :
    coordinateDerivative j (fun y => f y * g y) x =
      f x * coordinateDerivative j g x + g x * coordinateDerivative j f x := by
  unfold coordinateDerivative
  show fderiv ℝ (f * g) x (unitVector j) = _
  rw [((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]

/-- Integration by parts with the translated heat kernel as weight. -/
theorem integral_heatKernel_mul_heatSmooth_coordDerivative_sq {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) (z : Vec d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) (j : Fin d) :
    (∫ x, heatKernel z r x * (heatSmooth t ψ x *
        heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x)) =
      -(∫ x, heatKernel z r x * (heatSmooth t (coordinateDerivative j ψ) x ^ 2)) -
        ∫ x, coordinateDerivative j (heatKernel z r) x *
          (heatSmooth t ψ x * heatSmooth t (coordinateDerivative j ψ) x) := by
  let K : Vec d → ℝ := heatKernel z r
  let U : Vec d → ℝ := heatSmooth t ψ
  let V : Vec d → ℝ := heatSmooth t (coordinateDerivative j ψ)
  let W : Vec d → ℝ := heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ))
  have hs := hψ.coordinateDerivative j
  have hss := hs.coordinateDerivative j
  have hkc : ContDiff ℝ ∞ K := by
    change ContDiff ℝ ∞ (fun x => euclideanHeatKernel (r ^ 2) (x - z))
    exact (contDiff_euclideanHeatKernel _).comp (contDiff_id.sub contDiff_const)
  have hkdc := contDiff_coordinateDerivative hkc j
  obtain ⟨C, -, hC⟩ := abs_foldr_euclideanHeatKernel_le (d := d) (sq_pos_of_pos hr) []
  obtain ⟨D, -, hD⟩ := abs_foldr_euclideanHeatKernel_le (d := d) (sq_pos_of_pos hr) [j]
  have hKb : ∀ x, |K x| ≤ C := fun x => hC (x - z)
  have hKd : coordinateDerivative j K = fun x =>
      coordinateDerivative j (euclideanHeatKernel (r ^ 2)) (x - z) := by
    change coordinateDerivative j (fun x => euclideanHeatKernel (r ^ 2) (x - z)) = _
    simpa only [List.foldr_cons, List.foldr_nil] using
      (foldr_comp_sub [j] (euclideanHeatKernel (d := d) (r ^ 2)) z)
  have hKdb : ∀ x, |coordinateDerivative j K x| ≤ D := by
    intro x
    rw [hKd]
    exact hD (x - z)
  have hloc := (integrable_euclideanHeatKernel (d := d) ht).locallyIntegrable
  have hUd : Differentiable ℝ U := differentiable_kconv hloc hψ
  have hVd : Differentiable ℝ V := differentiable_kconv hloc hs
  have hUder : coordinateDerivative j U = V := coordinateDerivative_heatSmooth ht hψ.1 hψ.2 j
  have hVder : coordinateDerivative j V = W := coordinateDerivative_heatSmooth ht hs.1 hs.2 j
  have hi₁ : Integrable (fun x => coordinateDerivative j K x * (U x * V x)) :=
    integrable_weighted_heatSmooth_mul ht hψ hs hkdc.continuous hKdb
  have hi₂ : Integrable (fun x => K x * (V x * V x)) :=
    integrable_weighted_heatSmooth_mul ht hs hs hkc.continuous hKb
  have hi₃ : Integrable (fun x => K x * (U x * W x)) :=
    integrable_weighted_heatSmooth_mul ht hψ hss hkc.continuous hKb
  have hi₄ : Integrable (fun x => K x * (U x * V x)) :=
    integrable_weighted_heatSmooth_mul ht hψ hs hkc.continuous hKb
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun x => K x * U x) (g := V) (v := unitVector j)
    (by
      simpa only [show ∀ x, fderiv ℝ (fun y => K y * U y) x (unitVector j) =
          K x * V x + U x * coordinateDerivative j K x from fun x => by
            change coordinateDerivative j (fun y => K y * U y) x = _
            rw [coordinateDerivative_mul' (hkc.differentiable (by simp)) hUd, hUder]]
        using (hi₂.add hi₁).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring))
    (by simpa only [show ∀ x, fderiv ℝ V x (unitVector j) = W x from fun x =>
        congrFun hVder x] using hi₃.congr (Eventually.of_forall fun x => by ring))
    (by simpa only using hi₄.congr (Eventually.of_forall fun x => by ring))
    (fun x _ => ((hkc.differentiable (by simp)) x).mul (hUd x)) (fun x _ => hVd x)
  simp only [show ∀ x, fderiv ℝ V x (unitVector j) = W x from fun x => congrFun hVder x,
    show ∀ x, fderiv ℝ (fun y => K y * U y) x (unitVector j) =
      K x * V x + U x * coordinateDerivative j K x from fun x => by
        change coordinateDerivative j (fun y => K y * U y) x = _
        rw [coordinateDerivative_mul' (hkc.differentiable (by simp)) hUd, hUder]] at hibp
  have heq : (fun x => (K x * V x + U x * coordinateDerivative j K x) * V x) =
      fun x => K x * (V x * V x) + coordinateDerivative j K x * (U x * V x) := by
    funext x
    ring
  rw [heq, integral_add hi₂ hi₁] at hibp
  simp only [mul_assoc] at hibp
  change (∫ x, K x * (U x * W x)) =
    -(∫ x, K x * (V x ^ 2)) - ∫ x, coordinateDerivative j K x * (U x * V x)
  simpa only [sq, neg_add, sub_eq_add_neg, mul_assoc] using hibp


/-- The second derivative of a Gaussian weight can be transferred onto the square of the flow. -/
theorem integral_heatKernel_coordDerivative_sq_mul_heatSmooth_sq {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) (z : Vec d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) (j : Fin d) :
    (∫ x, coordinateDerivative j (coordinateDerivative j (heatKernel z r)) x *
        heatSmooth t ψ x ^ 2) =
      -2 * ∫ x, coordinateDerivative j (heatKernel z r) x *
        (heatSmooth t ψ x * heatSmooth t (coordinateDerivative j ψ) x) := by
  let K : Vec d → ℝ := heatKernel z r
  let U : Vec d → ℝ := heatSmooth t ψ
  let V : Vec d → ℝ := heatSmooth t (coordinateDerivative j ψ)
  have hs := hψ.coordinateDerivative j
  have hkc : ContDiff ℝ ∞ K := by
    change ContDiff ℝ ∞ (fun x => euclideanHeatKernel (r ^ 2) (x - z))
    exact (contDiff_euclideanHeatKernel _).comp (contDiff_id.sub contDiff_const)
  have hkdc := contDiff_coordinateDerivative hkc j
  have hkddc := contDiff_coordinateDerivative hkdc j
  obtain ⟨D, -, hD⟩ := abs_foldr_euclideanHeatKernel_le (d := d) (sq_pos_of_pos hr) [j]
  obtain ⟨E, -, hE⟩ := abs_foldr_euclideanHeatKernel_le (d := d) (sq_pos_of_pos hr) [j, j]
  have hKd : coordinateDerivative j K = fun x =>
      coordinateDerivative j (euclideanHeatKernel (r ^ 2)) (x - z) := by
    change coordinateDerivative j (fun x => euclideanHeatKernel (r ^ 2) (x - z)) = _
    simpa only [List.foldr_cons, List.foldr_nil] using
      (foldr_comp_sub [j] (euclideanHeatKernel (d := d) (r ^ 2)) z)
  have hKdd : coordinateDerivative j (coordinateDerivative j K) = fun x =>
      coordinateDerivative j (coordinateDerivative j (euclideanHeatKernel (r ^ 2))) (x - z) := by
    change coordinateDerivative j (coordinateDerivative j
      (fun x => euclideanHeatKernel (r ^ 2) (x - z))) = _
    simpa only [List.foldr_cons, List.foldr_nil] using
      (foldr_comp_sub [j, j] (euclideanHeatKernel (d := d) (r ^ 2)) z)
  have hKdb : ∀ x, |coordinateDerivative j K x| ≤ D := by
    intro x
    rw [hKd]
    exact hD (x - z)
  have hKddb : ∀ x, |coordinateDerivative j (coordinateDerivative j K) x| ≤ E := by
    intro x
    rw [hKdd]
    exact hE (x - z)
  have hUd : Differentiable ℝ U := differentiable_kconv
    (integrable_euclideanHeatKernel (d := d) ht).locallyIntegrable hψ
  have hUder : coordinateDerivative j U = V := coordinateDerivative_heatSmooth ht hψ.1 hψ.2 j
  have hi₁ : Integrable (fun x => coordinateDerivative j (coordinateDerivative j K) x * (U x * U x)) :=
    integrable_weighted_heatSmooth_mul ht hψ hψ hkddc.continuous hKddb
  have hi₂ : Integrable (fun x => coordinateDerivative j K x * (U x * V x)) :=
    integrable_weighted_heatSmooth_mul ht hψ hs hkdc.continuous hKdb
  have hi₃ : Integrable (fun x => coordinateDerivative j K x * (U x * U x)) :=
    integrable_weighted_heatSmooth_mul ht hψ hψ hkdc.continuous hKdb
  have hU2 : ∀ x, fderiv ℝ (fun y => U y * U y) x (unitVector j) = 2 * (U x * V x) := by
    intro x
    change coordinateDerivative j (fun y => U y * U y) x = _
    rw [coordinateDerivative_mul' hUd hUd, hUder]
    ring
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := coordinateDerivative j K) (g := fun x => U x * U x) (v := unitVector j)
    (by
      change Integrable (fun x => coordinateDerivative j (coordinateDerivative j K) x *
        (U x * U x))
      exact hi₁)
    (by
      simpa only [hU2] using (hi₂.const_mul 2).congr (Eventually.of_forall fun x => by ring))
    hi₃
    (fun x _ => (hkdc.differentiable (by simp)) x) (fun x _ => (hUd x).mul (hUd x))
  simp only [hU2] at hibp
  have heq : (fun x => coordinateDerivative j K x * (2 * (U x * V x))) =
      fun x => 2 * (coordinateDerivative j K x * (U x * V x)) := by
    funext x
    ring
  rw [heq, integral_const_mul] at hibp
  change 2 * (∫ x, coordinateDerivative j K x * (U x * V x)) =
    -(∫ x, coordinateDerivative j (coordinateDerivative j K) x * (U x * U x)) at hibp
  change (∫ x, coordinateDerivative j (coordinateDerivative j K) x * U x ^ 2) =
    -2 * ∫ x, coordinateDerivative j K x * (U x * V x)
  simp only [sq]
  linarith


/-- Cancellation of the two Laplacian terms in the Gaussian-weighted energy identity. -/
theorem integral_heatKernel_heatSmooth_variance_cancel {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) (z : Vec d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) (j : Fin d) :
    (∫ x, coordinateDerivative j (coordinateDerivative j (heatKernel z r)) x *
        heatSmooth t ψ x ^ 2) -
      2 * (∫ x, heatKernel z r x * (heatSmooth t ψ x *
        heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x)) =
      2 * ∫ x, heatKernel z r x * heatSmooth t (coordinateDerivative j ψ) x ^ 2 := by
  have h₁ := integral_heatKernel_mul_heatSmooth_coordDerivative_sq ht hr z hψ j
  have h₂ := integral_heatKernel_coordDerivative_sq_mul_heatSmooth_sq ht hr z hψ j
  linarith


/-- The coordinate cancellations sum to the squared spatial gradient. -/
theorem sum_integral_heatKernel_heatSmooth_variance_cancel {t r : ℝ} (ht : 0 < t)
    (hr : 0 < r) (z : Vec d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    (∑ j : Fin d, ((∫ x, coordinateDerivative j (coordinateDerivative j (heatKernel z r)) x *
        heatSmooth t ψ x ^ 2) -
      2 * (∫ x, heatKernel z r x * (heatSmooth t ψ x *
        heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x)))) =
      2 * ∑ j : Fin d, ∫ x, heatKernel z r x *
        heatSmooth t (coordinateDerivative j ψ) x ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ =>
    integral_heatKernel_heatSmooth_variance_cancel ht hr z hψ j

end QSH
