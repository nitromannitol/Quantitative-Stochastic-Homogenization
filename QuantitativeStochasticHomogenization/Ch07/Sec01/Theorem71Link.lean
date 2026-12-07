import QuantitativeStochasticHomogenization.Ch07.Sec01.LipschitzScale
import QuantitativeStochasticHomogenization.Ch11.Sec05.Rescaling
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity

/-!
# Theorem 7.1: the two inputs of the stochastic link

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 7.1 and the proof of (7.5).

The deterministic statements of Section 7.1 (`theorem_7_1_maximal_statement`,
`theorem_7_1_mollified_statement`) take a coefficient field and a scale function above which the
Lipschitz estimate of Theorem 3.3 holds (`LipschitzEstimateAbove`). Theorem 7.1 applies them to
the coefficient field `a^ε = a(·/ε)` with the scale `ε X(·/ε)`, where `X` is the scale of
Remark 3.13. This file gives the two inputs of that application.

* **Rescaling.** If the Lipschitz estimate holds for `a` above `ρ` with constant `C`, it holds for
  `a(·/ε)` above `ε ρ(·/ε)` with the same constant: a solution `u` in `B_R(x)` for `a(·/ε)` gives
  the solution `ε⁻¹ u(ε ·)` in `B_{R/ε}(x/ε)` for `a`, and the normalized `L²` norms of both sides
  of (3.17)-(3.18) scale by the same factor. The scale `ε X(·/ε)` is at least `ε`, positive and
  2-Lipschitz when `X ≥ 1` is 2-Lipschitz.
* **The random factor of (7.5).** For the scale `X` of Remark 3.13 with exponent `s d / 2`, the
  Hölder factor `‖X(·/ε)^d‖_{L̲^m(B_{1/2})}` of the proof of (7.5) is finite almost surely and is
  `O_{s/2}(C)` with `C` depending only on `(s, m, d, CX)`. The proof is the book's: `X(x)^d` is
  `O_{s/2}(CX^d)` at every `x`, and Lemma A.4 is applied to the average of `X(·/ε)^{dm}` over
  `B_{1/2}`, in the general form `exists_osBound_rpow_integral_rpow`: if `Z(x) ≤ O_σ(θ)` for every
  `x` and `μ` is a probability measure, then `(∫ Z^m dμ)^{1/m} ≤ O_σ(C(σ, m) θ)`.

## Main results

* `LipschitzEstimateAbove.rescale`, `LipschitzEstimateAbove.rescaledCoefficientField`;
* `rescaledScale_pos`, `le_rescaledScale`, `abs_rescaledScale_sub_le`, `rescaledScale_div_pow`;
* `exists_osBound_rpow_integral_rpow` (Lemma A.4 for `L^m` averages);
* `exists_osBound_normalizedLqNorm_rescaledScale` (the random factor of (7.5)).
-/

open MeasureTheory
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Rescaling of the Lipschitz estimate -/

section Rescaling

/-- The dilation by `ε > 0` of the preimage of a set under the dilation is the set. -/
private theorem smul_setOf_smul_mem {ε : ℝ} (hε : 0 < ε) (S : Set (Vec d)) :
    ε • {y : Vec d | ε • y ∈ S} = S := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hε.ne']
  change ε • ε⁻¹ • x ∈ S ↔ _
  rw [smul_inv_smul₀ hε.ne']

/-- The preimage of `B_t(x)` under `y ↦ ε y` is `B_{t/ε}(x/ε)`. -/
theorem setOf_smul_mem_ball {ε : ℝ} (hε : 0 < ε) (x : Vec d) (t : ℝ) :
    {y : Vec d | ε • y ∈ ball x t} = ball (ε⁻¹ • x) (ε⁻¹ * t) := by
  ext y
  change euclideanNorm (ε • y - x) < t ↔ euclideanNorm (y - ε⁻¹ • x) < ε⁻¹ * t
  have e : ε • y - x = ε • (y - ε⁻¹ • x) := by
    rw [smul_sub, smul_inv_smul₀ hε.ne']
  rw [e, euclideanNorm_smul_of_zero_le ε hε.le, lt_inv_mul_iff₀ hε]

/-- `‖ε⁻¹ h(ε ·)‖_{L̲²(W)} = ε⁻¹ ‖h‖_{L̲²(εW)}`. -/
private theorem scalarRms_inv_mul_comp_smul {ε : ℝ} (hε : 0 < ε) (W : Set (Vec d))
    (h : Vec d → ℝ) :
    scalarRms volume W (fun y => ε⁻¹ * h (ε • y)) = ε⁻¹ * scalarRms volume (ε • W) h := by
  calc scalarRms volume W (fun y => ε⁻¹ * h (ε • y))
      = |ε⁻¹| * scalarRms volume W (fun y => h (ε • y)) :=
        TwoScale.scalarRms_const_mul W ε⁻¹ (fun y => h (ε • y))
    _ = ε⁻¹ * scalarRms volume (ε • W) h := by
        rw [TwoScale.scalarRms_comp_smul hε, abs_of_pos (inv_pos.2 hε)]

/-- The oscillation `‖v - (v)_W‖_{L̲²(W)}` of `v = ε⁻¹ u(ε ·)` is `ε⁻¹` times that of `u` on `εW`. -/
private theorem scalarRms_inv_mul_comp_smul_sub_average {ε : ℝ} (hε : 0 < ε) (W : Set (Vec d))
    (u : Vec d → ℝ) :
    scalarRms volume W (fun y => ε⁻¹ * u (ε • y) - ⨍ z in W, ε⁻¹ * u (ε • z)) =
      ε⁻¹ * scalarRms volume (ε • W) (fun y => u y - ⨍ z in ε • W, u z) := by
  have hM : ⨍ z in W, ε⁻¹ * u (ε • z) = ε⁻¹ * ⨍ z in ε • W, u z := by
    rw [TwoScale.setAverage_const_mul', TwoScale.setAverage_smul_eq hε W u]
  rw [hM]
  have e : (fun y => ε⁻¹ * u (ε • y) - ε⁻¹ * ⨍ z in ε • W, u z) =
      fun y => ε⁻¹ * (fun x => u x - ⨍ z in ε • W, u z) (ε • y) := by
    funext y
    ring
  rw [e]
  exact scalarRms_inv_mul_comp_smul hε W (fun x => u x - ⨍ z in ε • W, u z)

/-- **Rescaling of the Lipschitz estimate**: if the estimate (3.17)-(3.18) holds for `a` above the
scale `ρ` with constant `C`, then for `ε > 0` it holds for `a(·/ε)` above `ε ρ(·/ε)` with the same
constant. A solution `u` in `B_R(x)` for `a(·/ε)` gives the solution `ε⁻¹ u(ε ·)` in
`B_{R/ε}(x/ε)` for `a`, and both sides of (3.17)-(3.18) scale by `ε⁻¹`. -/
theorem LipschitzEstimateAbove.rescale {a : Vec d → Mat d} {ρ : Vec d → ℝ} {C : ℝ}
    (h : LipschitzEstimateAbove a ρ C) {ε : ℝ} (hε : 0 < ε) :
    LipschitzEstimateAbove (fun x => a (ε⁻¹ • x)) (fun x => ε * ρ (ε⁻¹ • x)) C := by
  intro x R hR u g hu hg hgrad hdiv r hr hρr hrR
  have hR0 : 0 < R := hr.trans_le hrR
  have hpre := setOf_smul_mem_ball hε x
  have hsm : ∀ t, ε • ball (ε⁻¹ • x) (ε⁻¹ * t) = ball x t := fun t => by
    rw [← hpre t]
    exact smul_setOf_smul_mem hε _
  -- the rescaled solution
  obtain ⟨hu₀, hg₀, hgrad₀⟩ := H1.comp_smul_left hε (S := ball x R) ⟨hu, MemLp.of_eval hg, hgrad⟩
  rw [hpre R] at hu₀ hg₀ hgrad₀
  have hdiv₀ := HasWeakDivergence.comp_smul_left hε hdiv
  rw [hpre R] at hdiv₀
  have hdiv₁ : HasWeakDivergence (ball (ε⁻¹ • x) (ε⁻¹ * R))
      (fun y => (a y).mulVec (g (ε • y))) (fun _ => 0) := by
    simpa only [inv_smul_smul₀ hε.ne'] using hdiv₀
  obtain ⟨k1, k2⟩ := h (ε⁻¹ • x) (ε⁻¹ * R) ((le_inv_mul_iff₀ hε).2 hR)
    (fun y => ε⁻¹ * u (ε • y)) (fun y => g (ε • y)) hu₀ (fun i => hg₀.eval i) hgrad₀ hdiv₁
    (ε⁻¹ * r) (by positivity) ((le_inv_mul_iff₀ hε).2 hρr)
    (mul_le_mul_of_nonneg_left hrR (inv_nonneg.2 hε.le))
  -- back to the original scale
  have e1 : ∀ t, scalarRms volume (ball (ε⁻¹ • x) (ε⁻¹ * t))
      (fun y => ε⁻¹ * u (ε • y) - ⨍ z in ball (ε⁻¹ • x) (ε⁻¹ * t), ε⁻¹ * u (ε • z)) =
      ε⁻¹ * scalarRms volume (ball x t) (fun y => u y - ⨍ z in ball x t, u z) := fun t => by
    rw [scalarRms_inv_mul_comp_smul_sub_average hε, hsm]
  have e2 : ∀ t, scalarRms volume (ball (ε⁻¹ • x) (ε⁻¹ * t)) (fun y => ε⁻¹ * u (ε • y)) =
      ε⁻¹ * scalarRms volume (ball x t) u := fun t => by
    rw [scalarRms_inv_mul_comp_smul hε, hsm]
  have k1' : 1 / (ε⁻¹ * r) *
        (ε⁻¹ * scalarRms volume (ball x r) (fun y => u y - ⨍ z in ball x r, u z)) ≤
      C / (ε⁻¹ * R) *
        (ε⁻¹ * scalarRms volume (ball x R) (fun y => u y - ⨍ z in ball x R, u z)) := by
    rw [← e1 r, ← e1 R]
    exact k1
  have k2' : ε⁻¹ * scalarRms volume (ball x r) u ≤ C * (ε⁻¹ * scalarRms volume (ball x R) u) := by
    rw [← e2 r, ← e2 R]
    exact k2
  refine ⟨?_, ?_⟩
  · have f1 : ∀ B : ℝ, 1 / (ε⁻¹ * r) * (ε⁻¹ * B) = 1 / r * B := fun B => by
      field_simp
    have f2 : ∀ B : ℝ, C / (ε⁻¹ * R) * (ε⁻¹ * B) = C / R * B := fun B => by
      field_simp
    rw [f1, f2] at k1'
    exact k1'
  · rw [mul_left_comm] at k2'
    exact le_of_mul_le_mul_left k2' (inv_pos.2 hε)

/-- **Rescaling of the Lipschitz estimate**, for the coefficient field `a^ε = a(·/ε)`
(`rescaledCoefficientField`). -/
theorem LipschitzEstimateAbove.rescaledCoefficientField {a : CoefficientField d Λ}
    {ρ : Vec d → ℝ} {C : ℝ} (h : LipschitzEstimateAbove a.field ρ C) {ε : ℝ} (hε : 0 < ε) :
    LipschitzEstimateAbove (QSH.rescaledCoefficientField a hε.ne').field
      (fun x => ε * ρ (ε⁻¹ • x)) C :=
  h.rescale hε

/-- The scale `ε X(·/ε)` is positive when `X` is. -/
theorem rescaledScale_pos {X : Vec d → ℝ} (hX : ∀ x, 0 < X x) {ε : ℝ} (hε : 0 < ε) (x : Vec d) :
    0 < ε * X (ε⁻¹ • x) :=
  mul_pos hε (hX _)

/-- The scale `ε X(·/ε)` is at least `ε` when `X ≥ 1`. -/
theorem le_rescaledScale {X : Vec d → ℝ} (hX : ∀ x, 1 ≤ X x) {ε : ℝ} (hε : 0 < ε) (x : Vec d) :
    ε ≤ ε * X (ε⁻¹ • x) :=
  le_mul_of_one_le_right hε.le (hX _)

/-- The scale `ε X(·/ε)` is 2-Lipschitz when `X` is, (3.84). -/
theorem abs_rescaledScale_sub_le {X : Vec d → ℝ}
    (hX : ∀ x y, |X x - X y| ≤ 2 * euclideanNorm (x - y)) {ε : ℝ} (hε : 0 < ε) (x y : Vec d) :
    |ε * X (ε⁻¹ • x) - ε * X (ε⁻¹ • y)| ≤ 2 * euclideanNorm (x - y) := by
  rw [← mul_sub, abs_mul, abs_of_pos hε]
  have h1 := hX (ε⁻¹ • x) (ε⁻¹ • y)
  rw [← smul_sub, euclideanNorm_smul_of_zero_le _ (inv_nonneg.2 hε.le)] at h1
  calc ε * |X (ε⁻¹ • x) - X (ε⁻¹ • y)| ≤ ε * (2 * (ε⁻¹ * euclideanNorm (x - y))) :=
        mul_le_mul_of_nonneg_left h1 hε.le
    _ = 2 * euclideanNorm (x - y) := by
        field_simp

/-- For the scale `ρ = ε X(·/ε)`, the factor `(ρ/ε)^d` of (7.5) is `X(·/ε)^d`. -/
theorem rescaledScale_div_pow (X : Vec d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun x => ENNReal.ofReal ((ε * X (ε⁻¹ • x) / ε) ^ d)) =
      fun x => ENNReal.ofReal (X (ε⁻¹ • x) ^ d) := by
  funext x
  rw [mul_div_cancel_left₀ _ hε.ne']

end Rescaling

/-! ## Lemma A.4 for `L^m` averages and the random factor of (7.5) -/

section RandomFactor

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- From `I ≤ O_{σ/m}(K θ^m)` to `I^{1/m} ≤ O_σ(K^{1/m} θ)`, for `I ≥ 0`. -/
private theorem osBound_rpow_one_div_of_osBound {I : Ω → ℝ} {σ m K θ : ℝ} (hI0 : ∀ ω, 0 ≤ I ω)
    (h : OsBound P I (σ / m) (K * θ ^ m)) (hK : 0 < K) (hθ : 0 < θ) (hm : 0 < m) :
    OsBound P (fun ω => I ω ^ (1 / m)) σ (K ^ (1 / m) * θ) := by
  have h1 := h.rpow hI0 (one_div_pos.2 hm)
  have e1 : σ / m / (1 / m) = σ := by
    field_simp
  have e2 : (K * θ ^ m) ^ (1 / m) = K ^ (1 / m) * θ := by
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg hθ.le _), ← Real.rpow_mul hθ.le,
      mul_one_div_cancel hm.ne', Real.rpow_one]
  rwa [e1, e2] at h1

/-- The common part of the two cases of `exists_osBound_rpow_integral_rpow`. -/
private theorem osBound_rpow_integral_aux {σ m : ℝ} (hm : 0 < m) {E : Type*} [MeasurableSpace E]
    (P : Measure Ω) (μ : Measure E) [IsProbabilityMeasure μ] (Z : E → Ω → ℝ) (θ : ℝ)
    (hZm : Measurable (Function.uncurry Z)) (hZ0 : ∀ x ω, 0 ≤ Z x ω)
    (hZ : ∀ x, OsBound P (Z x) σ θ) :
    0 < θ ∧ Measurable (Function.uncurry fun x ω => Z x ω ^ m) ∧
      (∀ x ω, 0 ≤ Z x ω ^ m) ∧ (∀ x, OsBound P (fun ω => Z x ω ^ m) (σ / m) (θ ^ m)) ∧
      ∫ _x, θ ^ m ∂μ = θ ^ m := by
  obtain ⟨x₀⟩ : Nonempty E := by
    by_contra hE
    rw [not_nonempty_iff] at hE
    have h1 := measure_univ (μ := μ)
    rw [Measure.eq_zero_of_isEmpty μ] at h1
    simp at h1
  refine ⟨(hZ x₀).scale_pos, hZm.pow_const m, fun x ω => Real.rpow_nonneg (hZ0 x ω) m,
    fun x => (hZ x).rpow (hZ0 x) hm, ?_⟩
  simp

/-- **Lemma A.4 for `L^m` averages**: for `σ > 0` and `m > 0` there is `C(σ, m)` such that, for
every probability space, every probability measure `μ` and every jointly measurable family of
nonnegative random variables `Z(x) ≤ O_σ(θ)`, the function `x ↦ Z(x)^m` is almost surely
`μ`-integrable and `(∫ Z^m dμ)^{1/m} ≤ O_σ(C θ)`. The proof applies Lemma A.4
(`osBound_integral`, `osBound_integral_of_lt_one`) to `Z^m ≤ O_{σ/m}(θ^m)` and takes the power
`1/m`. -/
theorem exists_osBound_rpow_integral_rpow (σ m : ℝ) (hσ : 0 < σ) (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
      [IsProbabilityMeasure P] (μ : Measure E) [IsProbabilityMeasure μ] (Z : E → Ω → ℝ) (θ : ℝ),
      Measurable (Function.uncurry Z) → (∀ x ω, 0 ≤ Z x ω) → (∀ x, OsBound P (Z x) σ θ) →
        (∀ᵐ ω ∂P, Integrable (fun x => Z x ω ^ m) μ) ∧
          OsBound P (fun ω => (∫ x, Z x ω ^ m ∂μ) ^ (1 / m)) σ (C * θ) := by
  have hτ0 : 0 < σ / m := div_pos hσ hm
  by_cases hτ : σ / m < 1
  · set K : ℝ := (1 + (1 - σ / m) / (σ / m * Real.log 2)) ^ (σ / m)⁻¹ with hKdef
    have hK : 0 < K := by
      have hb : 0 < 1 + (1 - σ / m) / (σ / m * Real.log 2) := by
        have : 0 < (1 - σ / m) / (σ / m * Real.log 2) :=
          div_pos (by linarith) (mul_pos hτ0 (Real.log_pos one_lt_two))
        linarith
      exact Real.rpow_pos_of_pos hb _
    refine ⟨K ^ (1 / m), Real.rpow_pos_of_pos hK _, ?_⟩
    intro Ω E _ _ P _ μ _ Z θ hZm hZ0 hZ
    obtain ⟨hθ, hm', hm0, hmZ, hint⟩ := osBound_rpow_integral_aux hm P μ Z θ hZm hZ0 hZ
    have hA := osBound_integral_of_lt_one (P := P) (μ := μ) (θ := fun _ => θ ^ m) hτ hm' hm0
      measurable_const (integrable_const _) (by rw [hint]; exact Real.rpow_pos_of_pos hθ m) hmZ
    rw [hint] at hA
    refine ⟨hA.1, osBound_rpow_one_div_of_osBound (fun ω => integral_nonneg fun x => hm0 x ω)
      hA.2 hK hθ hm⟩
  · refine ⟨1, one_pos, ?_⟩
    intro Ω E _ _ P _ μ _ Z θ hZm hZ0 hZ
    obtain ⟨hθ, hm', hm0, hmZ, hint⟩ := osBound_rpow_integral_aux hm P μ Z θ hZm hZ0 hZ
    have hA := osBound_integral (P := P) (μ := μ) (θ := fun _ => θ ^ m) (not_lt.1 hτ) hm' hm0
      measurable_const (integrable_const _) (by rw [hint]; exact Real.rpow_pos_of_pos hθ m) hmZ
    rw [hint, ← one_mul (θ ^ m)] at hA
    have h1 := osBound_rpow_one_div_of_osBound (fun ω => integral_nonneg fun x => hm0 x ω)
      hA.2 one_pos hθ hm
    rw [Real.one_rpow] at h1
    exact ⟨hA.1, h1⟩

/-- The normalized average over a ball of finite positive measure, as a probability measure. -/
private theorem isProbabilityMeasure_normalized_ball {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure ((volume (ball (0 : Vec d) r))⁻¹ • volume.restrict (ball (0 : Vec d) r)) :=
  ⟨by
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (volume_ball_pos 0 hr).ne' (volume_ball_ne_top' 0 r)]⟩

/-- **The random factor of (7.5)**: for `s > 0` and `m > 0` there is `C'(s, m, d, CX)` such that,
for every probability measure `P` on coefficient fields and every scale `X` of Remark 3.13 with
exponent `s d / 2` (`IsLipschitzScale P (s d / 2) CX CL X`), and every `ε > 0`, the Hölder factor
`Y₀(ε) = ‖X(·/ε)^d‖_{L̲^m(B_{1/2})}` of the proof of (7.5) is measurable, finite almost surely, and
`Y₀(ε) ≤ O_{s/2}(C')`. The proof is the book's: `X(x) ≤ O_{sd/2}(CX)` gives
`X(x)^d ≤ O_{s/2}(CX^d)` at every `x`, and Lemma A.4 for `L^m` averages
(`exists_osBound_rpow_integral_rpow`) over the normalized measure of `B_{1/2}`. -/
theorem exists_osBound_normalizedLqNorm_rescaledScale (d : ℕ) (s m CX : ℝ) (hs : 0 < s)
    (hm : 0 < m) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (Λ CL : ℝ) (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P]
      (X : CoefficientField d Λ → Vec d → ℝ), IsLipschitzScale P (s * d / 2) CX CL X →
      ∀ ε : ℝ, 0 < ε →
        Measurable (fun a => (normalizedLqNorm (ball (0 : Vec d) (1 / 2)) m
          (fun x => ENNReal.ofReal (X a (ε⁻¹ • x) ^ d))).toReal) ∧
        (∀ᵐ a ∂P, normalizedLqNorm (ball (0 : Vec d) (1 / 2)) m
            (fun x => ENNReal.ofReal (X a (ε⁻¹ • x) ^ d)) ≠ ∞ ∧
          ENNReal.ofReal (normalizedLqNorm (ball (0 : Vec d) (1 / 2)) m
            (fun x => ENNReal.ofReal (X a (ε⁻¹ • x) ^ d))).toReal =
            normalizedLqNorm (ball (0 : Vec d) (1 / 2)) m
              (fun x => ENNReal.ofReal (X a (ε⁻¹ • x) ^ d))) ∧
        OsBound P (fun a => (normalizedLqNorm (ball (0 : Vec d) (1 / 2)) m
          (fun x => ENNReal.ofReal (X a (ε⁻¹ • x) ^ d))).toReal) (s / 2) C' := by
  obtain ⟨C, hC, hgen⟩ := exists_osBound_rpow_integral_rpow (s / 2) m (by positivity) hm
  by_cases hCX : 0 < CX
  swap
  · exact ⟨1, one_pos, fun Λ CL P _ X hX _ _ => (hCX (hX.2.1 0).scale_pos).elim⟩
  refine ⟨C * CX ^ d, by positivity, ?_⟩
  intro Λ CL P _ X hX ε hε
  obtain ⟨hXm, hXos, hX1, -, -⟩ := hX
  have hd : (0 : ℝ) < d := by
    have h1 := (hXos 0).exponent_pos
    by_contra h2
    have h3 : (d : ℝ) ≤ 0 := not_lt.1 h2
    nlinarith
  have hX0 : ∀ a y, 0 ≤ X a y := fun a y => zero_le_one.trans (hX1 a y)
  set B : Set (Vec d) := ball (0 : Vec d) (1 / 2) with hB
  set μ : Measure (Vec d) := (volume B)⁻¹ • volume.restrict B with hμ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_normalized_ball (by norm_num)
  have hZm : Measurable (Function.uncurry fun (x : Vec d) (a : CoefficientField d Λ) =>
      X a (ε⁻¹ • x) ^ d) :=
    (hXm.comp (measurable_snd.prodMk (measurable_fst.const_smul ε⁻¹))).pow_const d
  have hZ0 : ∀ (x : Vec d) a, 0 ≤ X a (ε⁻¹ • x) ^ d := fun x a => pow_nonneg (hX0 a _) d
  have hZ : ∀ x : Vec d, OsBound P (fun a => X a (ε⁻¹ • x) ^ d) (s / 2) (CX ^ d) := by
    intro x
    have h1 := (hXos (ε⁻¹ • x)).rpow (fun a => hX0 a _) hd
    have e : s * d / 2 / d = s / 2 := by
      field_simp
    rw [e, Real.rpow_natCast] at h1
    simpa only [Real.rpow_natCast] using h1
  obtain ⟨hint, hos⟩ := hgen P μ (fun x a => X a (ε⁻¹ • x) ^ d) (CX ^ d) hZm hZ0 hZ
  -- the normalized norm as a power of an integral against `μ`
  have key : ∀ a, normalizedLqNorm B m (fun x => ENNReal.ofReal (X a (ε⁻¹ • x) ^ d)) =
      (∫⁻ x, ENNReal.ofReal ((X a (ε⁻¹ • x) ^ d) ^ m) ∂μ) ^ (1 / m) := by
    intro a
    unfold normalizedLqNorm
    rw [hμ, lintegral_smul_measure, smul_eq_mul]
    congr 2
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hZ0 x a) hm.le]
  have hmeas : ∀ a, AEStronglyMeasurable (fun x => (X a (ε⁻¹ • x) ^ d) ^ m) μ := fun a =>
    ((hZm.comp (measurable_id.prodMk measurable_const)).pow_const m).aestronglyMeasurable
  have key2 : ∀ a, (normalizedLqNorm B m (fun x => ENNReal.ofReal (X a (ε⁻¹ • x) ^ d))).toReal =
      (∫ x, (X a (ε⁻¹ • x) ^ d) ^ m ∂μ) ^ (1 / m) := by
    intro a
    rw [key, ← ENNReal.toReal_rpow, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => Real.rpow_nonneg (hZ0 x a) m) (hmeas a)]
  have hfun : (fun a => (normalizedLqNorm B m
      (fun x => ENNReal.ofReal (X a (ε⁻¹ • x) ^ d))).toReal) =
      fun a => (∫ x, (X a (ε⁻¹ • x) ^ d) ^ m ∂μ) ^ (1 / m) := funext key2
  have hos' : OsBound P (fun a => (normalizedLqNorm B m
      (fun x => ENNReal.ofReal (X a (ε⁻¹ • x) ^ d))).toReal) (s / 2) (C * CX ^ d) := by
    rw [hfun]
    exact hos
  refine ⟨hos'.1, ?_, hos'⟩
  filter_upwards [hint] with a ha
  have hne : normalizedLqNorm B m (fun x => ENNReal.ofReal (X a (ε⁻¹ • x) ^ d)) ≠ ∞ := by
    rw [key]
    exact ENNReal.rpow_ne_top_of_nonneg (one_div_pos.2 hm).le ha.lintegral_lt_top.ne
  exact ⟨hne, ENNReal.ofReal_toReal hne⟩

end RandomFactor

end QSH
