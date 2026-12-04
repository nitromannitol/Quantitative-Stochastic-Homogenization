import QuantitativeStochasticHomogenization.Ch11.Sec04.EffectiveFlux
import QuantitativeStochasticHomogenization.Ch11.Sec04.MinimizerNormMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec04.SlopeContinuity

/-!
# Measurability and finiteness of the deviation of the minimizers

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, Lemma 11.11: for every `m` and every choice of minimizers
`v(·, □_m, p)` of `μ(□_m, p)`, `p ∈ B_M`, the random variable
`Z = 3^{-m} sup_{p ∈ B_M} (‖∇v(·, □_m, p) - p‖_{Ĥ⁻¹(□_m)}
  + ‖D_pL(∇v(·, □_m, p), ·) - D L̄(p)‖_{Ĥ⁻¹(□_m)})`
of (11.70) is measurable, and it is bounded by `C (K + M)` with `C` depending only on `d` and `Λ`.

* `measurable_deviationSup`: `Z` is measurable, with values in `[0, ∞]`.
* `measurable_toReal_deviationSup`: the real random variable `Z.toReal` is measurable.
* `exists_deviationSup_le`: `Z ≤ C (K + M)` for a constant `C(d, Λ)`; in particular `Z < ∞`.

The proof of measurability extends the integrand outside the ball by zero (the minimizers are
only given for `p ∈ B_M`) and applies the measurability of a supremum over the ball of a family
that is continuous in the slope.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- **The random variable of (11.70)**, for a family `(v, g)` of minimizers. -/
def deviationSup (P : Measure (Lagrangian d Λ K)) (M : ℝ) (m : ℕ)
    (g : Lagrangian d Λ K → Vec d → Vec d → Vec d) (L : Lagrangian d Λ K) : ENNReal :=
  ENNReal.ofReal (((3 : ℝ) ^ m)⁻¹) *
    ⨆ p : originBall d M,
      (vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g L p x - p) +
        vectorHatNegativeSobolevNorm (triadicCube d m)
          (fun x => L.flux (g L p x) x - effFlux P p))

/-- **Measurability of the random variable of (11.70).** -/
theorem measurable_deviationSup [NeZero d] (hK : 1 ≤ K) {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (M : ℝ) (m : ℕ)
    {v : Lagrangian d Λ K → Vec d → Vec d → ℝ}
    {g : Lagrangian d Λ K → Vec d → Vec d → Vec d}
    (hv : ∀ L : Lagrangian d Λ K, ∀ p ∈ originBall d M,
      L.IsMinimizer (triadicCube d m) p (v L p) (g L p)) :
    Measurable (deviationSup P M m g) := by
  classical
  let Φ : Lagrangian d Λ K → Vec d → ENNReal := fun L p =>
    if p ∈ originBall d M then
      vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g L p x - p) +
        vectorHatNegativeSobolevNorm (triadicCube d m)
          (fun x => L.flux (g L p x) x - effFlux P p)
    else 0
  have hmeas : ∀ p, Measurable fun L => Φ L p := fun p => by
    by_cases hp : p ∈ originBall d M
    · simp only [Φ, hp, ↓reduceIte]
      have hv' : ∀ L : Lagrangian d Λ K,
          L.IsMinimizer (triadicCube d m) p (v L p) (g L p) := fun L => hv L p hp
      exact (measurable_vectorHatNegativeSobolevNorm_triadicCube_sub_of_isMinimizer m p hv').add
        (measurable_vectorHatNegativeSobolevNorm_triadicCube_flux_sub_of_isMinimizer m p
          (effFlux P p) hv')
    · simp only [Φ, hp, ↓reduceIte]
      exact measurable_const
  have hcont : ∀ L, ContinuousOn (Φ L) (originBall d M) := fun L => by
    have h := Lagrangian.continuousOn_negativeNormSum L m
      (G := effFlux P) (continuous_gradient_effLagrangian hK hP).continuousOn (hv L)
    exact h.congr fun p hp => by simp only [Φ, hp, ↓reduceIte]
  have hsup := measurable_iSup_originBall_of_continuousOn hmeas hcont
  have : deviationSup P M m g = fun L =>
      ENNReal.ofReal (((3 : ℝ) ^ m)⁻¹) * ⨆ p : originBall d M, Φ L p := by
    funext L
    simp only [deviationSup, Φ]
    congr 1
    refine iSup_congr fun p => ?_
    simp only [p.2, ↓reduceIte]
  rw [this]
  exact hsup.const_mul _

/-- **Measurability of the real random variable of (11.70).** -/
theorem measurable_toReal_deviationSup [NeZero d] (hK : 1 ≤ K) {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (M : ℝ) (m : ℕ)
    {v : Lagrangian d Λ K → Vec d → Vec d → ℝ}
    {g : Lagrangian d Λ K → Vec d → Vec d → Vec d}
    (hv : ∀ L : Lagrangian d Λ K, ∀ p ∈ originBall d M,
      L.IsMinimizer (triadicCube d m) p (v L p) (g L p)) :
    Measurable fun L => (deviationSup P M m g L).toReal :=
  (measurable_deviationSup hK hP M m hv).ennreal_toReal

/-- **Finiteness of the random variable of (11.70), with a bound.** There is `C(d, Λ) ≥ 0` such
that, for every `K ≥ 1`, every law `P`, every `M > 0`, `m` and every family of minimizers,
`3^{-m} sup_{p ∈ B_M} (...) ≤ C (K + M)`; in particular it is finite. -/
theorem exists_deviationSup_le [NeZero d] (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : ℝ}, 1 ≤ K → ∀ {P : Measure (Lagrangian d Λ K)},
      LagrangianLawHypotheses P → ∀ {M : ℝ}, 0 < M → ∀ (m : ℕ)
      {v : Lagrangian d Λ K → Vec d → Vec d → ℝ}
      {g : Lagrangian d Λ K → Vec d → Vec d → Vec d},
      (∀ L : Lagrangian d Λ K, ∀ p ∈ originBall d M,
        L.IsMinimizer (triadicCube d m) p (v L p) (g L p)) →
      ∀ L : Lagrangian d Λ K, deviationSup P M m g L ≤ ENNReal.ofReal (C * (K + M)) := by
  obtain ⟨C₀, hC₀, hfin⟩ := Lagrangian.IsMinimizer.negativeNormSum_le (d := d) Λ
  refine ⟨C₀ * (1 + 2 * Λ ^ 2), by positivity, fun {K} hK {P} hP {M} hM m {v} {g} hv L => ?_⟩
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  unfold deviationSup
  have hsup : (⨆ p : originBall d M,
      (vectorHatNegativeSobolevNorm (triadicCube d m) (fun x => g L p x - p) +
        vectorHatNegativeSobolevNorm (triadicCube d m)
          (fun x => L.flux (g L p x) x - effFlux P p))) ≤
      ENNReal.ofReal (C₀ * (3 : ℝ) ^ m * ((1 + 2 * Λ ^ 2) * (K + M))) := by
    refine iSup_le fun p => (hfin L m p (effFlux P p) (v L p) (g L p) (hv L p p.2)).trans ?_
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hp : euclideanNorm p.1 < M := p.2
    have hc := euclideanNorm_gradient_effLagrangian_le hK hP p.1
    have hsq : (0 : ℝ) ≤ Λ ^ 2 := sq_nonneg Λ
    have hp0 : 0 ≤ euclideanNorm p.1 := Real.sqrt_nonneg _
    have hc' : euclideanNorm (effFlux P p.1) ≤ Λ ^ 2 * (euclideanNorm p.1 + 2 * K) := hc
    nlinarith [mul_le_mul_of_nonneg_left hp.le hsq]
  calc ENNReal.ofReal (((3 : ℝ) ^ m)⁻¹) * _
      ≤ ENNReal.ofReal (((3 : ℝ) ^ m)⁻¹) *
          ENNReal.ofReal (C₀ * (3 : ℝ) ^ m * ((1 + 2 * Λ ^ 2) * (K + M))) :=
        by gcongr
    _ = ENNReal.ofReal (C₀ * (1 + 2 * Λ ^ 2) * (K + M)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

end QSH
