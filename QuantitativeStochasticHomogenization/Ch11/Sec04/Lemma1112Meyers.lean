import QuantitativeStochasticHomogenization.Ch11.Sec04.LinearizationMatrix
import QuantitativeStochasticHomogenization.Ch11.Sec04.SlopeContinuity
import QuantitativeStochasticHomogenization.Ch11.Sec04.EffectiveFlux
import QuantitativeStochasticHomogenization.AppC.LipschitzMeyersFunction
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoli
import QuantitativeStochasticHomogenization.Ch01.Sec05.ConvexMeyers
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine

/-!
# The global Meyers estimate for minimizers of the effective Lagrangian

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, Lemma 11.12, equation (11.74).

Let `u ∈ f + H¹₀(U)` be a minimizer of the effective Lagrangian `L̄` in a bounded Lipschitz
domain `U`, with weak gradient `g`. Then `∇·D L̄(g) = 0` weakly, and since `L̄` does not depend on
`x`, the constant `D L̄(0)` has zero weak divergence, so `b(ξ) = D L̄(ξ) - D L̄(0)` satisfies
`∇·b(g) = 0`. The map `b` is monotone, `b(ξ)·ξ ≥ |ξ|²`, and Lipschitz, `|b(ξ)| ≤ Λ²|ξ|`, because
`L̄` is uniformly convex with a Lipschitz derivative. The symmetric matrix `A(ξ)` with
`A(ξ) ξ = 2 b(ξ)` and `|η|² ≤ η·A(ξ)η ≤ (2Λ₀+1)²|η|²` (`linearizationMatrix`) turns this into the
linear equation `∇·(A(g(x)) ∇u) = 0` with a measurable uniformly elliptic coefficient field.

For an exponent `2 + δ` with `δ ∈ (0, δ₀]`, the global Meyers estimate of Theorem C.7 for
the linear equation gives `‖∇u‖_{L^{2+δ}(U)} ≤ C ‖∇f‖_{L^{2+δ}(U)}`. For `δ = 0` the energy
estimate (C.17) applied to `u - f ∈ H¹₀(U)`, which solves the equation with right side
`∇·(A ∇f)`, gives the same bound.

* `HasWeakDivergence.congr_ae_restrict`: a weak divergence is unchanged when the field is
  modified on a null subset of an open set.
* `exists_coefficientField_weakDivergence`: a monotone Lipschitz map with divergence-free
  composition gives a divergence-free linear equation with an elliptic coefficient field.
* `effFlux_sub_apply_ge`, `euclideanNorm_effFlux_sub_le`: the monotonicity and Lipschitz bounds
  for `D L̄(ξ) - D L̄(0)`.
* `lemma_11_12_meyers`: the estimate (11.74).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A weak divergence on an open set is unchanged when the field is modified on a null subset
of that set. -/
theorem HasWeakDivergence.congr_ae_restrict {U : Set (Vec d)} (hU : IsOpen U) {F F' : Vec d → Vec d}
    {h : Vec d → ℝ} (H : HasWeakDivergence U F h)
    (hF : ∀ᵐ x ∂(volume.restrict U), F x = F' x) : HasWeakDivergence U F' h := by
  refine ⟨fun i => locallyIntegrableOn_congr_ae hU (H.1 i) ?_, H.2.1, fun ψ hψ => ?_⟩
  · filter_upwards [hF] with x hx
    rw [hx]
  · rw [← H.2.2 ψ hψ]
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    rw [hx]

/-- **Linearization of a monotone map.** Let `B` be measurable with `B(ξ)·ξ ≥ |ξ|²` and
`|B(ξ)| ≤ Λ₀ |ξ|`. If `∇·B(g) = 0` weakly in an open set `U` and `g` is almost everywhere
measurable on `U`, then there is a uniformly elliptic symmetric coefficient field `a` with
`∇·(a g) = 0` weakly in `U`: namely `a g = 2 B(g)` almost everywhere. -/
theorem exists_coefficientField_weakDivergence {Λ₀ : ℝ} (hΛ : 1 ≤ Λ₀) {B : Vec d → Vec d}
    (hB : Measurable B) (h1 : ∀ ξ, euclideanSq ξ ≤ dot (B ξ) ξ)
    (h2 : ∀ ξ, euclideanNorm (B ξ) ≤ Λ₀ * euclideanNorm ξ) {U : Set (Vec d)} (hU : IsOpen U)
    {g : Vec d → Vec d} (hg : AEStronglyMeasurable g (volume.restrict U))
    (hdiv : HasWeakDivergence U (fun x => B (g x)) (fun _ => 0)) :
    ∃ a : CoefficientField d ((2 * Λ₀ + 1) ^ 2),
      HasWeakDivergence U (fun x => (a x).mulVec (g x)) (fun _ => 0) := by
  have hGm : Measurable (hg.mk g) := hg.stronglyMeasurable_mk.measurable
  refine ⟨linearizationField hΛ hGm hB h1 h2, ?_⟩
  have hdiv2 := hasWeakDivergence_const_smul hdiv 2
  simp only [mul_zero] at hdiv2
  refine hdiv2.congr_ae_restrict hU ?_
  filter_upwards [hg.ae_eq_mk] with x hx
  show (2 : ℝ) • B (g x) =
    (linearizationMatrix Λ₀ (hg.mk g x) (B (hg.mk g x))).mulVec (g x)
  rw [hx, linearizationMatrix_mulVec (h1 _) (h2 _)]

section Flux

variable {Λ K : ℝ} [NeZero d] {P : Measure (Lagrangian d Λ K)}

/-- Monotonicity of `D L̄`: `(D L̄(ξ) - D L̄(0))·ξ ≥ |ξ|²`. -/
theorem effFlux_sub_apply_ge (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (ξ : Vec d) :
    euclideanSq ξ ≤ dot (effFlux P ξ - effFlux P 0) ξ := by
  have h1 := (effLagrangian_quadratic_bounds hK hP 0 ξ).1
  have h2 := (effLagrangian_quadratic_bounds hK hP ξ 0).1
  have e1 : euclideanSq (ξ - 0) = euclideanSq ξ := by simp
  have e2 : euclideanSq (0 - ξ) = euclideanSq ξ := by
    simp [euclideanSq, dot]
  have e3 : dot (ξ - 0) (gradient (effLagrangian P) 0) = dot ξ (gradient (effLagrangian P) 0) := by
    simp
  have e4 : dot (0 - ξ) (gradient (effLagrangian P) ξ) =
      - dot ξ (gradient (effLagrangian P) ξ) := by
    simp [dot]
  have e5 : dot (effFlux P ξ - effFlux P 0) ξ =
      dot ξ (gradient (effLagrangian P) ξ) - dot ξ (gradient (effLagrangian P) 0) := by
    simp only [effFlux, dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e1, e3] at h1
  rw [e2, e4] at h2
  rw [e5]
  linarith

/-- Lipschitz bound for `D L̄`: `|D L̄(ξ) - D L̄(0)| ≤ Λ² |ξ|`. -/
theorem euclideanNorm_effFlux_sub_le (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (ξ : Vec d) :
    euclideanNorm (effFlux P ξ - effFlux P 0) ≤ Λ ^ 2 * euclideanNorm ξ := by
  have h := euclideanNorm_gradient_effLagrangian_sub_le hK hP ξ 0
  simpa [effFlux] using h

end Flux

/-- A bounded set lies in a ball `B_R` centered at the origin. -/
theorem exists_subset_ball_zero {U : Set (Vec d)} (hUb : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 < R ∧ U ⊆ ball 0 R := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
  refine ⟨d * max R 0 + 1, by positivity, fun x hx => ?_⟩
  have hx' : ‖x‖ ≤ max R 0 := (by simpa using hR hx : ‖x‖ ≤ R).trans (le_max_left _ _)
  change euclideanNorm (x - 0) < _
  rw [sub_zero]
  have := euclideanNorm_le_mul_norm x
  have : (d : ℝ) * ‖x‖ ≤ d * max R 0 := mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg d)
  linarith

/-- **Lemma 11.12 (i), (11.74)**: the global Meyers estimate for minimizers of the effective
Lagrangian `L̄`. For every bounded Lipschitz domain `U ⊆ ℝᵈ` there are `δ₀(U, d, Λ) > 0` and
`C(U, d, Λ) < ∞` such that, for every `δ ∈ [0, δ₀]` and `f ∈ W^{1,2+δ}(U)`, if `u ∈ f + H¹₀(U)`
is an `L̄`-minimizer in `U`, then `‖∇u‖_{L^{2+δ}(U)} ≤ C ‖∇f‖_{L^{2+δ}(U)}`.

Interpretations:
* An `L̄`-minimizer in `U` is a weak solution of `-∇·D L̄(∇u) = 0` in `U`:
  `HasWeakDivergence U (effFlux P ∘ g) 0`, with `g` the weak gradient of `u` and
  `D L̄ = effFlux P`.
* The constants depend on `U, d, Λ` only and are chosen before `K` and the law `P`; `2 ≤ d` is
  the standing assumption.
* The `L^{2+δ}` norms are normalized (`PDE.eLpMeanNormOn`); `U` being fixed before the
  constants, the normalization is immaterial. The inequality lives in `ℝ≥0∞`.

Proof: with `b(ξ) = D L̄(ξ) - D L̄(0)` one has `∇·b(∇u) = 0`, and `b(∇u) = ½ A ∇u` for the
symmetric uniformly elliptic field `A = linearizationMatrix`. Then Theorem C.7 gives the estimate
for `δ > 0`, and the energy estimate (C.17) gives it for `δ = 0`. -/
theorem lemma_11_12_meyers (hd : 2 ≤ d) {Λ : ℝ} :
    ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
      ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ∀ (f : Vec d → ℝ) (F : Vec d → Vec d),
      IsW1p U (ENNReal.ofReal (2 + δ)) f F →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H01 U (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0) →
        PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (g x)) ≤
          ENNReal.ofReal C *
            PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) := by
  intro U hU hUb
  have : NeZero d := ⟨by omega⟩
  have hUo : IsOpen U := hU.1
  have hU0 : volume U ≠ 0 := (hU.1.measure_pos volume hU.2.1.nonempty).ne'
  obtain ⟨R, hR, hUR⟩ := exists_subset_ball_zero hUb
  set Λ₀ : ℝ := max (Λ ^ 2) 1 with hΛ₀def
  have hΛ₀ : 1 ≤ Λ₀ := le_max_right _ _
  set Λ₁ : ℝ := (2 * Λ₀ + 1) ^ 2 with hΛ₁def
  have hΛ₁ : 1 ≤ Λ₁ := by nlinarith
  have hΛ₁0 : 0 ≤ Λ₁ := by linarith
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hC7⟩ :=
    theorem_C_7_isW1p_of_isLipschitzDomain hd hΛ₁ hU hR hUR
  obtain ⟨C₂, hC₂, hE⟩ := lemma_C_8_energy hΛ₁ hUo hUb hU0
  refine ⟨δ₁, C₁ + C₂ * Λ₁ + 1, hδ₁, by positivity, ?_⟩
  intro K hK P hP δ hδ0 hδle f F hF u g hu hdiv
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  -- the linearized equation
  set B : Vec d → Vec d := fun ξ => effFlux P ξ - effFlux P 0 with hBdef
  have hBcont : Continuous B :=
    (continuous_gradient_effLagrangian hK hP).sub continuous_const
  have hB1 : ∀ ξ, euclideanSq ξ ≤ dot (B ξ) ξ := effFlux_sub_apply_ge hK hP
  have hB2 : ∀ ξ, euclideanNorm (B ξ) ≤ Λ₀ * euclideanNorm ξ := fun ξ =>
    (euclideanNorm_effFlux_sub_le hK hP ξ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hdivB : HasWeakDivergence U (fun x => B (g x)) (fun _ => 0) := by
    have h := hasWeakDivergence_add hdiv
      ((hasWeakDivergence_const_field (-effFlux P 0)).mono_univ (U := U))
    have e : (fun x => B (g x)) = fun x => effFlux P (g x) + -effFlux P 0 := by
      funext x
      simp only [hBdef, sub_eq_add_neg]
    rw [e]
    simpa using h
  have hgm : AEStronglyMeasurable g (volume.restrict U) := by
    have h := hu.2.1.aestronglyMeasurable.add hF.2.1.aestronglyMeasurable
    have e : ((fun x => g x - F x) + F) = g := by
      funext x
      simp
    rwa [e] at h
  obtain ⟨a, ha⟩ := exists_coefficientField_weakDivergence hΛ₀ hBcont.measurable hB1 hB2 hUo
    hgm hdivB
  rcases hδ0.eq_or_lt with hδ | hδ
  · -- the energy estimate
    subst hδ
    have h2 : ENNReal.ofReal (2 + 0 : ℝ) = 2 := by simp
    have h2' : ENNReal.ofReal (2 : ℝ) = 2 := by simp
    rw [h2] at hF ⊢
    have hFm : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U) := fun i => hF.2.1.eval i
    have hAF : ∀ i, MemLp (fun x => (a x).mulVec (F x) i) 2 (volume.restrict U) :=
      memLp_coefficient_mulVec_apply_of_coord hΛ₁0 a hFm
    have hdivE : HasWeakDivergence U
        (fun x => (a x).mulVec ((fun x => g x - F x) x) + (a x).mulVec (F x))
        (fun x => -(fun _ => (0 : ℝ)) x) := by
      have e : (fun x => (a x).mulVec ((fun x => g x - F x) x) + (a x).mulVec (F x)) =
          fun x => (a x).mulVec (g x) := by
        funext x
        simp only [Matrix.mulVec_sub, sub_add_cancel]
      rw [e]
      simpa using ha
    have hmain := hE a (fun x => u x - f x) (fun x => g x - F x) (fun _ => 0)
      (fun x => (a x).mulVec (F x)) hu (MemLp.zero : MemLp (0 : Vec d → ℝ) 2 _) hAF hdivE
    have hneg := negativeSobolevOneNorm_zero_le hU0 (s := 2) one_lt_two
      (H := fun x => (a x).mulVec (F x)) (by rw [h2']; exact hAF)
    rw [h2'] at hneg
    have hnAF : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm ((a x).mulVec (F x))) ≤
        ENNReal.ofReal Λ₁ * PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (F x)) := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ (Eventually.of_forall fun x => ?_) _
      · exact (memLp_euclideanNorm_of_coord hAF).aestronglyMeasurable.smul_measure _
      · rw [norm_euclideanNorm, norm_euclideanNorm]
        exact euclideanNorm_coefficient_mulVec_le a hΛ₁0 x (F x)
    have hgF : ∀ i, MemLp (fun x => g x i - F x i) 2 (volume.restrict U) :=
      fun i => MemLp.eval hu.2.1 i
    have hgm2 : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i => by
      have e : (fun x => g x i) = (fun x => g x i - F x i) + fun x => F x i := by
        funext x
        simp
      rw [e]
      exact (hgF i).add (hFm i)
    have htri : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x)) ≤
        PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x - F x)) +
          PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (F x)) := by
      refine (eLpNorm_mono_real (g := (fun x => euclideanNorm (g x - F x)) +
        fun x => euclideanNorm (F x)) ?_ fun x => ?_).trans (eLpNorm_add_le one_le_two)
      · exact (memLp_euclideanNorm_of_coord hgm2).aestronglyMeasurable.smul_measure _
      · rw [norm_euclideanNorm]
        have := euclideanNorm_sub_le_add (g x) (F x) 0
        simp only [sub_zero] at this
        exact this
    have hrms : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x - F x)) =
        ENNReal.ofReal (vectorRms volume U (fun x => g x - F x)) :=
      eLpMeanNormOn_two_euclideanNorm_eq hU0 (G := fun x => g x - F x) hgF
    set X := PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (F x)) with hX
    have hconst : ENNReal.ofReal C₂ * ENNReal.ofReal Λ₁ + 1 ≤
        ENNReal.ofReal (C₁ + C₂ * Λ₁ + 1) := by
      rw [← ENNReal.ofReal_mul hC₂.le, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (mul_nonneg hC₂.le hΛ₁0) zero_le_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x))
        ≤ ENNReal.ofReal (vectorRms volume U (fun x => g x - F x)) + X := by
          rw [← hrms]; exact htri
      _ ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal Λ₁ * X) + X := by
          gcongr
          exact hmain.trans (mul_le_mul' le_rfl (hneg.trans hnAF))
      _ = (ENNReal.ofReal C₂ * ENNReal.ofReal Λ₁ + 1) * X := by ring
      _ ≤ ENNReal.ofReal (C₁ + C₂ * Λ₁ + 1) * X := mul_le_mul' hconst le_rfl
  · -- the Meyers estimate of Theorem C.7
    have hp : (2 : ℝ) < 2 + δ := by linarith
    have hdivA : HasWeakDivergence U (fun x => (a x).mulVec (g x) + (fun _ => (0 : Vec d)) x)
        (fun x => -(fun _ => (0 : ℝ)) x) := by simpa using ha
    have hmain := hC7 (2 + δ) hp a u f g F (fun _ => 0) (fun _ => 0) hF hu
      (MemLp.zero : MemLp (0 : Vec d → ℝ) 2 _)
      (fun _ => MemLp.zero)
      (by rw [negativeSobolevOneNorm_zero_zero]; exact ENNReal.zero_ne_top) hdivA
    rw [min_eq_right (by linarith), negativeSobolevOneNorm_zero_zero, add_zero] at hmain
    refine hmain.2.trans (mul_le_mul' ?_ le_rfl)
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg hC₂.le hΛ₁0])

end QSH
