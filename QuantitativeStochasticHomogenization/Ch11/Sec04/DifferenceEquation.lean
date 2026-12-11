import QuantitativeStochasticHomogenization.Ch11.Sec04.Lemma1112Meyers
import QuantitativeStochasticHomogenization.Ch04.Sec04.SlopeFromObservation
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds

/-!
# The equation satisfied by a difference quotient of a solution

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of (11.75).

If `u` is a weak solution of `-∇·D L̄(∇u) = 0` in an open set `U` with weak gradient `g`, and
`h` is a vector such that `x + h ∈ U` for every `x` in an open subset `V ⊆ U`, then both `u` and
the translate `u(· + h)` solve the equation in `V`. Subtracting, the difference
`w = u(· + h) - u` satisfies `∇·(D L̄(∇u(· + h)) - D L̄(∇u)) = 0`. The map `D L̄` is monotone and
Lipschitz, so the pointwise linearization `linearizationMatrix` with `ξ = ∇w` and
`b = D L̄(∇u(· + h)) - D L̄(∇u)` turns this into the linear equation `∇·(a ∇w) = 0` for a
symmetric uniformly elliptic coefficient field `a`.

* `hasWeakDivergence_comp_add_of_subset`: translation of a weak divergence between open sets.
* `linearizationFieldOf`: the coefficient field `x ↦ linearizationMatrix Λ₀ (ξ x) (b x)`.
* `linearizationFieldOf_mulVec`: this field applied to `ξ x` equals `2 • b x`.
* `euclideanSq_sub_le_dot_effFlux_sub`, `euclideanNorm_effFlux_sub_le_mul`: monotonicity and
  Lipschitz bounds for `D L̄` at an arbitrary base point.
* `exists_coefficientField_weakDivergence_sub_comp_add`: the linear equation for the difference.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Translation of a weak divergence.** Let `U` and `V` be open and let `x + w ∈ U` for every
`x ∈ V`. If `F` has weak divergence `k` in `U`, then `x ↦ F (x + w)` has weak divergence
`x ↦ k (x + w)` in `V`. -/
theorem hasWeakDivergence_comp_add_of_subset {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpen V)
    {w : Vec d} (hVU : ∀ x ∈ V, x + w ∈ U) {F : Vec d → Vec d} {k : Vec d → ℝ}
    (H : HasWeakDivergence U F k) :
    HasWeakDivergence V (fun x => F (x + w)) (fun x => k (x + w)) := by
  have hmp : MeasurePreserving (fun x : Vec d => x + w) volume volume :=
    measurePreserving_add_right volume w
  have hemb : MeasurableEmbedding (fun x : Vec d => x + w) :=
    (Homeomorph.addRight w).measurableEmbedding
  have hloc : ∀ {f : Vec d → ℝ}, LocallyIntegrableOn f U volume →
      LocallyIntegrableOn (fun x => f (x + w)) V volume := fun {f} hf => by
    rw [locallyIntegrableOn_iff hV.isLocallyClosed]
    intro K hKV hK
    have hKU : (fun x : Vec d => x + w) '' K ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩
      exact hVU x (hKV hx)
    have h1 : IntegrableOn f ((fun x : Vec d => x + w) '' K) volume :=
      ((locallyIntegrableOn_iff hU.isLocallyClosed).1 hf) _ hKU
        (hK.image (continuous_id.add continuous_const))
    have e : (fun x : Vec d => x + w) ⁻¹' ((fun x : Vec d => x + w) '' K) = K :=
      (Homeomorph.addRight w).injective.preimage_image K
    rw [← e] at *
    exact (hmp.integrableOn_comp_preimage hemb).2 h1
  refine ⟨fun i => hloc (H.1 i), hloc H.2.1, fun φ hφ => ?_⟩
  have htest : IsSpatialTest U (fun u => φ (u + -w)) := by
    refine ⟨hφ.1.comp (contDiff_id.add contDiff_const),
      hφ.2.1.comp_homeomorph (Homeomorph.addRight (-w)), ?_⟩
    have e := tsupport_comp_eq_preimage φ (Homeomorph.addRight (-w))
    change tsupport (φ ∘ (Homeomorph.addRight (-w))) ⊆ _
    rw [e]
    intro u hu
    have hu' : u + -w ∈ V := hφ.2.2 hu
    simpa using hVU _ hu'
  have h1 := H.2.2 _ htest
  rw [setIntegral_dot_gradient_eq_integral _ htest,
    setIntegral_mul_spatialTest_eq_integral _ htest] at h1
  have hgrad : ∀ u, gradient (fun u => φ (u + -w)) u = gradient φ (u + -w) := fun u => by
    funext i
    exact coordinateDerivative_comp_add i φ (-w) u
  simp only [hgrad] at h1
  have e1 := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
    (fun u => dot (F u) (gradient φ (u + -w))) w
  have e2 := integral_add_right_eq_self (μ := (volume : Measure (Vec d)))
    (fun u => k u * φ (u + -w)) w
  simp only [add_neg_cancel_right] at e1 e2
  rw [setIntegral_dot_gradient_eq_integral _ hφ, setIntegral_mul_spatialTest_eq_integral _ hφ,
    e1, e2, h1]

private theorem locallyIntegrable_of_abs_le' {f : Vec d → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) : LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa using hM x)

/-- **The coefficient field** `x ↦ A(ξ(x), b(x))` for measurable `ξ, b` with `b(x)·ξ(x) ≥ |ξ(x)|²`
and `|b(x)| ≤ Λ₀|ξ(x)|`: it is symmetric, measurable, and uniformly elliptic with constant
`(2Λ₀+1)²`. -/
def linearizationFieldOf {Λ₀ : ℝ} (hΛ : 1 ≤ Λ₀) {ξ b : Vec d → Vec d} (hξ : Measurable ξ)
    (hb : Measurable b) (h1 : ∀ x, euclideanSq (ξ x) ≤ dot (b x) (ξ x))
    (h2 : ∀ x, euclideanNorm (b x) ≤ Λ₀ * euclideanNorm (ξ x)) :
    CoefficientField d ((2 * Λ₀ + 1) ^ 2) where
  field x := linearizationMatrix Λ₀ (ξ x) (b x)
  locally_integrable i j :=
    locallyIntegrable_of_abs_le'
      ((measurable_linearizationMatrix_apply Λ₀ i j).comp (hξ.prodMk hb))
      (fun x => abs_linearizationMatrix_apply_le hΛ (h1 x) (h2 x) i j)
  symmetric _ := linearizationMatrix_transpose Λ₀ _ _
  elliptic x η := linearizationMatrix_elliptic hΛ (h1 x) (h2 x) η

/-- The coefficient field `linearizationFieldOf` maps `ξ(x)` to `2 b(x)`. -/
theorem linearizationFieldOf_mulVec {Λ₀ : ℝ} (hΛ : 1 ≤ Λ₀) {ξ b : Vec d → Vec d}
    (hξ : Measurable ξ) (hb : Measurable b) (h1 : ∀ x, euclideanSq (ξ x) ≤ dot (b x) (ξ x))
    (h2 : ∀ x, euclideanNorm (b x) ≤ Λ₀ * euclideanNorm (ξ x)) (x : Vec d) :
    (linearizationFieldOf hΛ hξ hb h1 h2 x).mulVec (ξ x) = (2 : ℝ) • b x :=
  linearizationMatrix_mulVec (h1 x) (h2 x)

section Flux

variable {Λ K : ℝ} [NeZero d] {P : Measure (Lagrangian d Λ K)}

/-- Monotonicity of `D L̄` at an arbitrary base point: `(D L̄(q) - D L̄(p))·(q - p) ≥ |q - p|²`. -/
theorem euclideanSq_sub_le_dot_effFlux_sub (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P)
    (p q : Vec d) : euclideanSq (q - p) ≤ dot (effFlux P q - effFlux P p) (q - p) := by
  have h1 := (effLagrangian_quadratic_bounds hK hP p q).1
  have h2 := (effLagrangian_quadratic_bounds hK hP q p).1
  have e2 : euclideanSq (p - q) = euclideanSq (q - p) := by
    simp only [euclideanSq, dot, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e4 : dot (p - q) (gradient (effLagrangian P) q) =
      - dot (q - p) (gradient (effLagrangian P) q) := by
    simp only [dot, Pi.sub_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e5 : dot (effFlux P q - effFlux P p) (q - p) =
      dot (q - p) (gradient (effLagrangian P) q) - dot (q - p) (gradient (effLagrangian P) p) := by
    simp only [effFlux, dot, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2, e4] at h2
  rw [e5]
  linarith

/-- Lipschitz bound for `D L̄` at an arbitrary base point: `|D L̄(q) - D L̄(p)| ≤ Λ² |q - p|`. -/
theorem euclideanNorm_effFlux_sub_le_mul (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P)
    (p q : Vec d) : euclideanNorm (effFlux P q - effFlux P p) ≤ Λ ^ 2 * euclideanNorm (q - p) :=
  euclideanNorm_gradient_effLagrangian_sub_le hK hP q p

end Flux

/-- **The linear equation for a difference (proof of (11.75)).** Let `U` and `V` be open with
`V ⊆ U` and `x + h ∈ U` for `x ∈ V`. If `g` is the weak gradient of a weak solution of
`-∇·D L̄(∇u) = 0` in `U`, then there is a symmetric uniformly elliptic coefficient field `a` with
`∇·(a (g(· + h) - g)) = 0` weakly in `V`. -/
theorem exists_coefficientField_weakDivergence_sub_comp_add [NeZero d] {Λ K : ℝ} (hK : 1 ≤ K)
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P)
    {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpen V) (hVsub : V ⊆ U) (h : Vec d)
    (hVU : ∀ x ∈ V, x + h ∈ U) {g : Vec d → Vec d}
    (hg : AEStronglyMeasurable g (volume.restrict U))
    (hdiv : HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0)) :
    ∃ a : CoefficientField d ((2 * max (Λ ^ 2) 1 + 1) ^ 2),
      HasWeakDivergence V (fun x => (a x).mulVec (g (x + h) - g x)) (fun _ => 0) := by
  set G : Vec d → Vec d := hg.mk g with hGdef
  have hGm : Measurable G := hg.stronglyMeasurable_mk.measurable
  have hcont : Continuous (effFlux P) := continuous_gradient_effLagrangian hK hP
  have hΛ₀ : 1 ≤ max (Λ ^ 2) 1 := le_max_right _ _
  set ξ : Vec d → Vec d := fun x => G (x + h) - G x with hξdef
  set b : Vec d → Vec d := fun x => effFlux P (G (x + h)) - effFlux P (G x) with hbdef
  have hGh : Measurable fun x => G (x + h) := hGm.comp (measurable_add_const h)
  have hξ : Measurable ξ := hGh.sub hGm
  have hb : Measurable b := (hcont.measurable.comp hGh).sub (hcont.measurable.comp hGm)
  have h1 : ∀ x, euclideanSq (ξ x) ≤ dot (b x) (ξ x) := fun x =>
    euclideanSq_sub_le_dot_effFlux_sub hK hP (G x) (G (x + h))
  have h2 : ∀ x, euclideanNorm (b x) ≤ max (Λ ^ 2) 1 * euclideanNorm (ξ x) := fun x =>
    (euclideanNorm_effFlux_sub_le_mul hK hP (G x) (G (x + h))).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  refine ⟨linearizationFieldOf hΛ₀ hξ hb h1 h2, ?_⟩
  have hshift : HasWeakDivergence V (fun x => effFlux P (g (x + h))) (fun _ => 0) :=
    hasWeakDivergence_comp_add_of_subset hU hV hVU hdiv
  have hdivV : HasWeakDivergence V (fun x => effFlux P (g x)) (fun _ => 0) :=
    hasWeakDivergence_mono_set hVsub hdiv
  have hsub := hasWeakDivergence_sub hshift hdivV
  have hsm := hasWeakDivergence_const_smul hsub 2
  simp only [sub_self, mul_zero] at hsm
  refine hsm.congr_ae_restrict hV ?_
  have hae : ∀ᵐ u ∂(volume : Measure (Vec d)), u ∈ U → g u = G u :=
    (ae_restrict_iff' hU.measurableSet).1 hg.ae_eq_mk
  have hae' : ∀ᵐ x ∂(volume : Measure (Vec d)), x + h ∈ U → g (x + h) = G (x + h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hae
  rw [ae_restrict_iff' hV.measurableSet]
  filter_upwards [hae, hae'] with x hx hx'
  intro hxV
  rw [hx' (hVU x hxV), hx (hVsub hxV)]
  exact (linearizationFieldOf_mulVec hΛ₀ hξ hb h1 h2 x).symm

end QSH
