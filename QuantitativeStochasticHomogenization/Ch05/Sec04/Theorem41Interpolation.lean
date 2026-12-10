import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.Ch06.Sec01.LocalCorrectorGradient
import QuantitativeStochasticHomogenization.Ch04.Opening.Theorem41
import QuantitativeStochasticHomogenization.Ch04.Sec03.ExpectedCommutatorDecay
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxGaussianAverage
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientGaussianEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientLatticeCellTail
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Corrector

/-!
# Theorem 4.1, Step 2: the interpolation behind (4.132)

In dimensions `d > 2` the proof of Theorem 4.1 interpolates, by Lemma A.3, between the uniform
bound `|∫ Φ_{x,r} ∇φ_e| ≤ O_{s̄}(C)` coming from (3.87) and the decay (4.2),
`|∫ Φ_{x,r} ∇φ_e| ≤ O_{s₁}(C r^{-d/2})` for `s₁ < 2`. This file records that step for an
arbitrary nonnegative random variable, the uniform bound, and (4.132) for the corrector
(`theorem_4_1_grad_decay`).

* `OsBound.interpolate`: Lemma A.3 (ii) applied to `X = X^t X^{1-t}`.
* `OsBound.interpolate_rpow_neg_div`: the form used for (4.132). The decay `r^{-d/s̄}` of the
  printed (4.132) is reached for every `s < s̄² / (2 (s̄ - 1))`, a number in `(2, s̄)`; with
  `t = 2/s̄`, Lemma A.3 (ii) gives the exponent `(t/s₁ + (1 - t)/s̄)⁻¹`, which stays below
  `s̄² / (2 (s̄ - 1))` for `s₁ < 2`.

The uniform bound itself, `|∫ Φ_{x,r} ∇φ_e| ≤ O_{2+ε}(C)` for every centre `x`, every `r ≥ 1`
and every `|e| ≤ 1`, is `osBound_integral_heatKernel_corrector_grad`: by (3.87) on the ball
`B_{d+1}` (`exists_corrector_gradient_all_radii_bound`) and the `ℤ^d`-stationarity of `∇φ_e`,
the gradient on every unit lattice cell `z + □` is bounded by `W ∘ T_z` with `W ≤ O_{2+ε}(C)`;
the mask `Φ_{x,r}` is bounded on each cell by a summable Gaussian weight, and Lemma A.4 for
series sums the cells.
-/

open MeasureTheory

universe u

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma A.3 (ii) as an interpolation**: if `0 ≤ X`, `X ≤ O_{s₁}(θ₁)` and `X ≤ O_{s₂}(θ₂)`,
then for every `t ∈ (0, 1)`, writing `X = X^t X^{1-t}`,
`X ≤ O_σ(θ₁^t θ₂^{1-t})` with `σ = (s₁/t)(s₂/(1-t)) / (s₁/t + s₂/(1-t))`, that is
`1/σ = t/s₁ + (1-t)/s₂`. -/
theorem OsBound.interpolate {X : Ω → ℝ} {s₁ s₂ θ₁ θ₂ t : ℝ} (h₁ : OsBound P X s₁ θ₁)
    (h₂ : OsBound P X s₂ θ₂) (hX0 : ∀ ω, 0 ≤ X ω) (ht0 : 0 < t) (ht1 : t < 1) :
    OsBound P X (s₁ / t * (s₂ / (1 - t)) / (s₁ / t + s₂ / (1 - t)))
      (θ₁ ^ t * θ₂ ^ (1 - t)) := by
  have h := (h₁.rpow hX0 ht0).mul (h₂.rpow hX0 (sub_pos.2 ht1))
    (fun ω => Real.rpow_nonneg (hX0 ω) _) (fun ω => Real.rpow_nonneg (hX0 ω) _)
  refine h.of_le h₁.1 fun ω => le_of_eq ?_
  rw [← Real.rpow_add' (hX0 ω) (by norm_num), add_sub_cancel, Real.rpow_one]

/-- **The interpolation of (4.132)** (Theorem 4.1, Step 2, `d > 2`): for `s̄ > 2` and
`0 < s < s̄² / (2 (s̄ - 1))` there is `s₁ ∈ (0, 2)` such that, for every nonnegative `X`, every
`r ≥ 1` and every real `d`, `X ≤ O_{s₁}(C₁ r^{-d/2})` (the form of (4.2)) and `X ≤ O_{s̄}(C₀)`
(the form of the uniform bound from (3.87)) give, by Lemma A.3 (ii) with `t = 2/s̄`,
`X ≤ O_s(C r^{-d/s̄})` with `C = (2e - 1)^{1/s} C₁^{2/s̄} C₀^{1 - 2/s̄}`, the decay of (4.132).
The exponent `s₁` depends only on `s̄` and `s`, not on the probability space. -/
theorem OsBound.interpolate_rpow_neg_div {sbar s : ℝ} (hsbar : 2 < sbar) (hs : 0 < s)
    (hss : s < sbar ^ 2 / (2 * (sbar - 1))) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ < 2 ∧ ∀ {Ω' : Type u} [MeasurableSpace Ω'] {Q : Measure Ω'}
      [IsProbabilityMeasure Q] {X : Ω' → ℝ} {d r C₀ C₁ : ℝ},
      (∀ ω, 0 ≤ X ω) → 1 ≤ r →
      OsBound Q X s₁ (C₁ * r ^ (-d / 2)) → OsBound Q X sbar C₀ →
      OsBound Q X s ((2 * Real.exp 1 - 1) ^ s⁻¹ * C₁ ^ (2 / sbar) * C₀ ^ (1 - 2 / sbar) *
        r ^ (-d / sbar)) := by
  have hsb0 : 0 < sbar := by linarith
  set t : ℝ := 2 / sbar with ht
  have ht0 : 0 < t := div_pos two_pos hsb0
  have ht1 : t < 1 := (div_lt_one hsb0).2 hsbar
  set m : ℝ := 1 / s - (1 - t) / sbar with hm
  -- `t / 2 < m` is the condition `s < s̄² / (2 (s̄ - 1))`.
  have hmt : t / 2 < m := by
    have h1 : 0 < 2 * (sbar - 1) := by linarith
    rw [lt_div_iff₀ h1] at hss
    rw [hm, ht, lt_sub_iff_add_lt, lt_div_iff₀ hs]
    field_simp
    nlinarith
  have hm0 : 0 < m := lt_trans (by positivity) hmt
  set s₁ : ℝ := (t / m + 2) / 2 with hs₁
  have htm : t / m < 2 := by
    rw [div_lt_iff₀ hm0]
    linarith
  have hs₁0 : 0 < s₁ := by positivity
  have hs₁2 : s₁ < 2 := by rw [hs₁]; linarith
  refine ⟨s₁, hs₁0, hs₁2, ?_⟩
  intro Ω' _ Q _ X d r C₀ C₁ hX0 hr h₁ h₂
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hC₁ : 0 < C₁ := by
    have := h₁.scale_pos
    exact pos_of_mul_pos_left this (Real.rpow_pos_of_pos hr0 _).le
  have hC₀ : 0 < C₀ := h₂.scale_pos
  have hI := h₁.interpolate h₂ hX0 ht0 ht1
  -- The exponent of the interpolation is at least `s`.
  have hσ : s ≤ s₁ / t * (sbar / (1 - t)) / (s₁ / t + sbar / (1 - t)) := by
    have h1t : 0 < 1 - t := sub_pos.2 ht1
    have hA : 0 < s₁ / t := div_pos hs₁0 ht0
    have hB : 0 < sbar / (1 - t) := div_pos hsb0 h1t
    have heq : s₁ / t * (sbar / (1 - t)) / (s₁ / t + sbar / (1 - t)) =
        (t / s₁ + (1 - t) / sbar)⁻¹ := by
      field_simp
      ring
    have hsum : t / s₁ + (1 - t) / sbar ≤ 1 / s := by
      have hts : t / s₁ ≤ m := by
        rw [div_le_iff₀ hs₁0, hs₁]
        have : t = t / m * m := by field_simp
        nlinarith
      rw [hm] at hts
      linarith
    have hpos : 0 < t / s₁ + (1 - t) / sbar := by positivity
    rw [heq, ← one_div, le_div_iff₀ hpos]
    rw [le_div_iff₀ hs] at hsum
    linarith
  have hJ := hI.mono_exponent hs hσ
  refine hJ.mono_scale (le_of_eq ?_)
  rw [Real.mul_rpow hC₁.le (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le,
    show -d / 2 * t = -d / sbar by rw [ht]; field_simp]
  ring

/-! ## The uniform bound from (3.87) -/

section Uniform

open Filter Set

/-- Lattice stationarity of `∇φ_e` carries its normalized `L²` norms on balls centred at lattice
points to the balls centred at the origin, for the translated coefficient field. -/
theorem Corrector.vectorRms_grad_ball_stationary {d : ℕ} {K : ℝ}
    {P : Measure (CoefficientField d K)} {e : Vec d} (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ (z : LatticeIndex d) (ρ : ℝ),
      vectorRms volume (ball (latticeShift z) ρ) (φ.grad a) =
        vectorRms volume (ball 0 ρ) (φ.grad (translate (latticeShift z) a)) := by
  filter_upwards [ae_all_iff.mpr (fun z => φ.stationary z)] with a ha
  intro z ρ
  have havg :
      (⨍ x in ball 0 ρ, euclideanSq (φ.grad a (latticeShift z + x))) =
        ⨍ x in ball 0 ρ, euclideanSq (φ.grad (translate (latticeShift z) a) x) := by
    rw [setAverage_eq, setAverage_eq]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (ha z)] with x hx
    rw [add_comm, hx]
  have hshift := setAverage_ball_add (c := latticeShift z) (z := latticeShift z)
    (z' := 0) (by simp) ρ (fun x => euclideanSq (φ.grad a x))
  unfold vectorRms
  rw [← hshift, havg]

private theorem latticeCell_one_subset_ball {d : ℕ} (z : LatticeIndex d) :
    latticeCell 1 z ⊆ ball (latticeShift z) ((d : ℝ) + 1) := by
  intro x hx
  rw [latticeCell_one_eq_translate_unitCell] at hx
  have hcoord (i : Fin d) : |(x - latticeShift z) i| ≤ 1 := by
    have hi : (x - latticeShift z) i ∈ Set.Ico (-(1 : ℝ) / 2) (1 / 2) :=
      hx i (Set.mem_univ i)
    apply abs_le.mpr
    constructor <;> linarith [hi.1, hi.2]
  change euclideanNorm (x - latticeShift z) < (d : ℝ) + 1
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have h0 : euclideanNorm (x - latticeShift z) = 0 := by
      simp [euclideanNorm, euclideanSq, dot]
    rw [h0]
    norm_num
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : Real.sqrt (d : ℝ) ≤ d := Real.sqrt_le_self_iff.mpr (Or.inr hd1)
  calc
    euclideanNorm (x - latticeShift z) ≤ Real.sqrt (d : ℝ) * 1 :=
      euclideanNorm_le_sqrt_mul_of_abs_le hcoord
    _ < (d : ℝ) + 1 := by linarith

/-- **(3.87) on unit lattice cells**: a common majorant `W`, with `W ∘ T_z ≤ O_{2+ε}(C)` for every
`z ∈ ℤ^d`, of the unnormalized `L²` norms `‖∇φ_e‖_{L²(z + □)}` on all unit lattice cells, for
every unit `e` and every corrector `φ_e`. From (3.87) on `B_{d+1}`
(`exists_corrector_gradient_all_radii_bound`) and the stationarity of `∇φ_e`. -/
theorem exists_corrector_grad_lattice_cell_tail (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∃ W : CoefficientField d K → ℝ,
        (∀ a, 0 ≤ W a) ∧
        (∀ z : LatticeIndex d,
          OsBound P (fun a => W (translate (latticeShift z) a)) (2 + ε) C) ∧
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ ψ : Corrector P e, ∀ᵐ a ∂P,
          ∀ z : LatticeIndex d,
            IntegrableOn (fun x => euclideanSq (ψ.grad a x)) (latticeCell 1 z) ∧
            Real.sqrt (∫ x in latticeCell 1 z, euclideanSq (ψ.grad a x)) ≤
              W (translate (latticeShift z) a) := by
  obtain ⟨ε, C, hε, hC, hball⟩ := exists_corrector_gradient_all_radii_bound d hd K hK
  let ρ : ℝ := (d : ℝ) + 1
  let V : ℝ := Real.sqrt (volume (ball (0 : Vec d) ρ)).toReal
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : 1 ≤ ρ := by dsimp [ρ]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hV : 0 < V := by
    dsimp [V]
    exact Real.sqrt_pos.mpr
      (ENNReal.toReal_pos (volume_ball_ne_zero' 0 hρ) (volume_ball_ne_top' 0 ρ))
  refine ⟨ε, V * C, hε, mul_pos hV hC, ?_⟩
  intro P hP
  obtain ⟨S⟩ := homogenizationDataExists d hd K hK P hP
  obtain ⟨Y, hY, hYb⟩ := hball P hP
  have hT (z : LatticeIndex d) :
      MeasurePreserving (translate (latticeShift z)) P P :=
    ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  let i₀ : Fin d := ⟨0, by omega⟩
  have hunit : euclideanNorm (unitVector i₀ : Vec d) = 1 := by
    change Real.sqrt (dotProduct (Pi.single i₀ (1 : ℝ)) (Pi.single i₀ 1)) = 1
    rw [single_dotProduct, Pi.single_eq_same, one_mul, Real.sqrt_one]
  have hY0 : ∀ᵐ a ∂P, 0 ≤ Y a := (hYb _ hunit (S.corrector (unitVector i₀))).mono
    fun a ha => (Real.sqrt_nonneg _).trans (ha 1 le_rfl)
  have hYp : OsBound P (fun a => max (Y a) 0) (2 + ε) C :=
    hY.of_le_ae (hY.1.max measurable_const)
      (hY0.mono fun a ha => (max_eq_left ha).le)
  refine ⟨fun a => V * max (Y a) 0, fun a => mul_nonneg hV.le (le_max_right _ _),
    fun z => (hYp.comp_measurePreserving (hT z)).const_mul hV, ?_⟩
  intro e he ψ
  have hshifted : ∀ᵐ a ∂P, ∀ z : LatticeIndex d,
      vectorRms volume (ball 0 ρ) (ψ.grad (translate (latticeShift z) a)) ≤
        Y (translate (latticeShift z) a) :=
    ae_all_iff.mpr fun z => (hT z).quasiMeasurePreserving.ae
      ((hYb e he ψ).mono fun a ha => ha ρ hρ1)
  filter_upwards [ψ.vectorRms_grad_ball_stationary, hshifted, ψ.locally_square_integrable]
    with a hstationary hbound hlocal
  intro z
  let R : ℝ := euclideanNorm (latticeShift z) + ρ + 1
  have hR : 0 < R := by
    dsimp [R]
    have := Real.sqrt_nonneg (euclideanSq (latticeShift z))
    change 0 ≤ euclideanNorm (latticeShift z) at this
    linarith
  have hsubR : ball (latticeShift z) ρ ⊆ ball 0 R := by
    apply ball_subset_ball_of_add_le
    simp only [sub_zero]
    dsimp [R]
    linarith
  have hsub : latticeCell 1 z ⊆ ball (latticeShift z) ρ := latticeCell_one_subset_ball z
  have hint : IntegrableOn (fun x => euclideanSq (ψ.grad a x))
      (ball (latticeShift z) ρ) volume :=
    integrable_euclideanSq_of_memLp
      ((hlocal R hR).2.mono_measure ((volume : Measure (Vec d)).restrict_mono_set hsubR))
  refine ⟨hint.mono_set hsub, ?_⟩
  have hle : (∫ x in latticeCell 1 z, euclideanSq (ψ.grad a x)) ≤
      ∫ x in ball (latticeShift z) ρ, euclideanSq (ψ.grad a x) :=
    setIntegral_mono_set hint (Eventually.of_forall fun x => euclideanSq_nonneg _)
      hsub.eventuallyLE
  have hvol : (volume (ball (latticeShift z) ρ)).toReal =
      (volume (ball (0 : Vec d) ρ)).toReal := by
    rw [volume_ball_add (c := latticeShift z) (z := latticeShift z) (z' := 0)
      (by simp) ρ]
  have hvpos : 0 < (volume (ball (latticeShift z) ρ)).toReal := by
    rw [hvol]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 hρ) (volume_ball_ne_top' 0 ρ)
  have heq : Real.sqrt (∫ x in ball (latticeShift z) ρ, euclideanSq (ψ.grad a x)) =
      V * vectorRms volume (ball (latticeShift z) ρ) (ψ.grad a) := by
    dsimp [V]
    rw [← hvol, vectorRms, setAverage_eq, smul_eq_mul, measureReal_def,
      ← Real.sqrt_mul hvpos.le, ← mul_assoc, mul_inv_cancel₀ hvpos.ne', one_mul]
  calc
    Real.sqrt (∫ x in latticeCell 1 z, euclideanSq (ψ.grad a x)) ≤
        Real.sqrt (∫ x in ball (latticeShift z) ρ, euclideanSq (ψ.grad a x)) :=
      Real.sqrt_le_sqrt hle
    _ = V * vectorRms volume (ball (latticeShift z) ρ) (ψ.grad a) := heq
    _ = V * vectorRms volume (ball 0 ρ) (ψ.grad (translate (latticeShift z) a)) := by
      rw [hstationary z ρ]
    _ ≤ V * max (Y (translate (latticeShift z) a)) 0 :=
      mul_le_mul_of_nonneg_left ((hbound z).trans (le_max_left _ _)) hV.le

/-- **The uniform bound of the interpolation (4.132)** (Theorem 4.1, Step 2): from (3.87), for
every admissible law, every `e` with `|e| ≤ 1`, every first-order corrector `φ_e`, every centre
`x` and every `r ≥ 1`, `|∫ Φ_{x,r} ∇φ_e| ≤ O_{2+ε}(C)`, with `ε` and `C` depending only on
`(d, Λ)`. -/
theorem osBound_integral_heatKernel_corrector_grad (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ e : Vec d, euclideanNorm e ≤ 1 → ∀ (φ : Corrector P e) (x : Vec d) (r : ℝ), 1 ≤ r →
        OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • φ.grad a y)) (2 + ε) C := by
  obtain ⟨ε, C, hε, hC, htail⟩ := exists_corrector_grad_lattice_cell_tail d hd K hK
  refine ⟨ε, ((d : ℝ) + 1) * (gaussianLatticeCellSumBound d * C), hε,
    mul_pos (by positivity) (mul_pos (gaussianLatticeCellSumBound_pos d) hC), ?_⟩
  intro P hP e he φ x r hr
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨S⟩ := homogenizationDataExists d hd K hK P hP
  obtain ⟨W, hW0, hW, hcell⟩ := htail P hP
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  -- `e = |e| ê` with `ê` a unit vector.
  let i₀ : Fin d := ⟨0, by omega⟩
  let c : ℝ := euclideanNorm e
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  obtain ⟨ê, hê, hdecomp⟩ : ∃ ê : Vec d, euclideanNorm ê = 1 ∧ e = c • ê := by
    by_cases he0 : e = 0
    · refine ⟨unitVector i₀, ?_, ?_⟩
      · change Real.sqrt (dotProduct (Pi.single i₀ (1 : ℝ)) (Pi.single i₀ 1)) = 1
        rw [single_dotProduct, Pi.single_eq_same, one_mul, Real.sqrt_one]
      · have : c = 0 := by simp [c, he0, euclideanNorm, euclideanSq, dot]
        rw [this, zero_smul, he0]
    · have hcpos : 0 < c := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 he0
        refine Real.sqrt_pos.2 ?_
        have h : 0 < e i * e i := mul_self_pos.2 hi
        exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun j => e j * e j)
          (fun j _ => mul_self_nonneg (e j)) (Finset.mem_univ i))
      refine ⟨c⁻¹ • e, ?_, ?_⟩
      · rw [euclideanNorm_smul_abs, abs_of_pos (inv_pos.2 hcpos)]
        exact inv_mul_cancel₀ hcpos.ne'
      · rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  let ψ := S.linearize.corrector ê
  have hlin : ∀ a y, (S.linearize.corrector e).grad a y = c • ψ.grad a y := by
    intro a y
    rw [HomogenizationData.linearize_grad, HomogenizationData.linearize_grad, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, show e i = c * ê i from congrFun hdecomp i]
  -- The cellwise bound, summed against the Gaussian weights.
  have hwpos (z : LatticeIndex d) : 0 < gaussianLatticeCellWeight x r z := by
    unfold gaussianLatticeCellWeight
    exact mul_pos (gaussianLatticeCellFactor_pos d)
      (heatKernel_pos x (show 0 < 2 * r by positivity) (latticeShift z))
  have hscales : Summable (fun z => gaussianLatticeCellWeight x r z * C) :=
    (summable_gaussianLatticeCellWeight x hr0).mul_right C
  have hscalespos : 0 < ∑' z, gaussianLatticeCellWeight x r z * C :=
    hscales.tsum_pos (fun z => (mul_pos (hwpos z) hC).le) 0 (mul_pos (hwpos 0) hC)
  have hseries := osBound_tsum_of_summable_scale (P := P)
    (X := fun z a => gaussianLatticeCellWeight x r z * W (translate (latticeShift z) a))
    (θ := fun z => gaussianLatticeCellWeight x r z * C)
    (s := 2 + ε) (by linarith)
    (fun z a => mul_nonneg (hwpos z).le (hW0 _)) hscales hscalespos
    (fun z => (hW z).const_mul (hwpos z))
  have hpoint : ∀ᵐ a ∂P,
      Integrable (fun y => heatKernel x r y * euclideanNorm (ψ.grad a y)) ∧
      (∫ y, heatKernel x r y * euclideanNorm (ψ.grad a y)) ≤
        ∑' z, gaussianLatticeCellWeight x r z * W (translate (latticeShift z) a) := by
    filter_upwards [hseries.1, hcell ê hê ψ] with a ha hc
    have hgm : Measurable (ψ.grad a) :=
      ψ.measurable_grad.comp (measurable_const.prodMk measurable_id)
    have hfi (z : LatticeIndex d) :
        IntegrableOn (fun y => euclideanNorm (ψ.grad a y)) (latticeCell 1 z) ∧
          (∫ y in latticeCell 1 z, euclideanNorm (ψ.grad a y)) ≤
            W (translate (latticeShift z) a) := by
      obtain ⟨hi, hb⟩ := integral_euclideanNorm_latticeCell_le hgm z (hc z).1
      exact ⟨hi, hb.trans (hc z).2⟩
    exact integrable_heatKernel_mul_and_integral_le_tsum x hr
      (measurable_euclideanNorm.comp hgm) (fun y => Real.sqrt_nonneg _)
      (fun z => W (translate (latticeShift z) a)) (fun z => hW0 _)
      (fun z => (hfi z).1) (fun z => (hfi z).2) ha
  -- Transfer to `φ` by uniqueness of the corrector gradient.
  have hfinal : ∀ᵐ a ∂P, euclideanNorm (∫ y, heatKernel x r y • φ.grad a y) ≤
      ((d : ℝ) + 1) *
        ∑' z, gaussianLatticeCellWeight x r z * W (translate (latticeShift z) a) := by
    filter_upwards [hpoint, Corrector.ae_grad_eq hd hK.le hP φ (S.linearize.corrector e)]
      with a ha hgrad
    refine (euclideanNorm_integral_heatKernel_smul_le x r).trans
      (mul_le_mul_of_nonneg_left ((integral_mono_of_nonneg
        (Eventually.of_forall fun y => mul_nonneg (heatKernel_nonneg _ _ _) (norm_nonneg _))
        ha.1 ?_).trans ha.2) (by positivity))
    filter_upwards [hgrad] with y hy
    refine mul_le_mul_of_nonneg_left ?_ (heatKernel_nonneg _ _ _)
    rw [hy, hlin]
    refine (norm_le_euclideanNorm _).trans ?_
    rw [euclideanNorm_smul_abs, abs_of_nonneg hc0]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) he
  apply ((hseries.2.const_mul (show (0 : ℝ) < (d : ℝ) + 1 by positivity)).of_le_ae
    (measurable_euclideanNorm_integral_heatKernel_grad φ x r) hfinal).mono_scale
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    (∑' z, gaussianLatticeCellWeight x r z * C) =
        (∑' z, gaussianLatticeCellWeight x r z) * C := by rw [tsum_mul_right]
    _ ≤ gaussianLatticeCellSumBound d * C :=
      mul_le_mul_of_nonneg_right (tsum_gaussianLatticeCellWeight_le x hr) hC.le

end Uniform

/-! ## (4.132) for the corrector -/

section Decay

variable {d : ℕ} {Λ : ℝ}

/-- **(4.132)** (Theorem 4.1, Step 2, `d ≥ 3`, in the approved range of exponents): there is
`ε ∈ (0, ½)` such that, with `s̄ = 2 + ε`, for every `s ∈ (0, s̄² / (2 (s̄ - 1)))` there is
`C(s, d, Λ)` with `|∫ Φ_{x,r} ∇φ_e| ≤ O_s(C r^{-d/s̄})` for every admissible law, every
`e ∈ B₁`, every first-order corrector `φ_e` (for instance `S.corrector e` for a homogenization
datum `S`), every centre `x` and every `r ≥ 1`. This is Lemma A.3 (ii)
(`OsBound.interpolate_rpow_neg_div`) between (4.2) (`theorem_4_1_gradient`, at the exponent
`s₁ < 2` it asks for) and the uniform bound from (3.87)
(`osBound_integral_heatKernel_corrector_grad`, at the smaller exponent `2 + ε`). -/
theorem theorem_4_1_grad_decay (hd : 3 ≤ d) (hΛ : 1 < Λ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < (2 + ε) ^ 2 / (2 * (2 + ε - 1)) →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ (φ : Corrector P e) (x : Vec d) (r : ℝ), 1 ≤ r →
        OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • φ.grad a y)) s
          (C * r ^ (-(d : ℝ) / (2 + ε))) := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨ε₀, C₀, hε₀, hC₀, hU⟩ := osBound_integral_heatKernel_corrector_grad d hd2 Λ hΛ
  set ε : ℝ := min ε₀ (1 / 4)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hεε₀ : ε ≤ ε₀ := min_le_left _ _
  refine ⟨ε, hε, (min_le_right _ _).trans_lt (by norm_num), fun s hs hss => ?_⟩
  obtain ⟨s₁, hs₁0, hs₁2, hI⟩ :=
    OsBound.interpolate_rpow_neg_div (by linarith : 2 < 2 + ε) hs hss
  obtain ⟨C₁, hC₁, hG⟩ := theorem_4_1_gradient hd2 hΛ hs₁0 hs₁2
  have he1 : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨(2 * Real.exp 1 - 1) ^ s⁻¹ * C₁ ^ (2 / (2 + ε)) *
      ((2 * Real.exp 1 - 1) ^ (2 + ε)⁻¹ * C₀) ^ (1 - 2 / (2 + ε)),
    mul_pos (mul_pos (Real.rpow_pos_of_pos he1 _) (Real.rpow_pos_of_pos hC₁ _))
      (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos he1 _) hC₀) _),
    fun P hP e he φ x r hr => ?_⟩
  have := hP.1
  obtain ⟨S⟩ := homogenizationDataExists d hd2 Λ hΛ P hP
  have hm := measurable_euclideanNorm_integral_heatKernel_grad φ x r
  have h₁ : OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • φ.grad a y)) s₁
      (C₁ * r ^ (-(d : ℝ) / 2)) := by
    refine ((hG P hP S e he x r hr).2.of_le_ae hm.aemeasurable ?_).osBound_of_measurable hm
    filter_upwards [Corrector.ae_grad_eq hd2 hΛ.le hP φ (S.corrector e)] with a ha
    exact (congrArg euclideanNorm (integral_congr_ae (ha.mono fun y hy => by
      simp only [hy]))).le
  have h₂ := (hU P hP e he.le φ x r hr).mono_exponent (by linarith : (0 : ℝ) < 2 + ε)
    (by linarith : 2 + ε ≤ 2 + ε₀)
  exact hI (fun a => euclideanNorm_nonneg _) hr h₁ h₂

end Decay

end QSH
