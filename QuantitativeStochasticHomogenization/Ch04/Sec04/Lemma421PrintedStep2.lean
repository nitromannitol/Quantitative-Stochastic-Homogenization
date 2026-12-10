import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421Printed
import QuantitativeStochasticHomogenization.Ch04.Sec04.HeatSmoothWeakGradient
import QuantitativeStochasticHomogenization.Ch04.Sec03.GaussianJensen
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Jensen
import QuantitativeStochasticHomogenization.Ch04.Sec04.SmoothedObservationOs
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound
import QuantitativeStochasticHomogenization.Ch04.Sec04LocalizationEstimates
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianSublinearity
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses
import QuantitativeStochasticHomogenization.Ch03.Sec03.KernelSmoothing

/-!
# Lemma 4.21 by the printed route: Step 2

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21, Step 2 ((4.94)-(4.98), p. 158-159).

* `lintegral_tail_le_of_growth`: the second term on the right of (4.93) for `v_j - ℓ_{e_j}`. The
  book bounds `‖v_j - ℓ_{e_j}‖²_{L̲²(B_{tS})} ≤ C (tS)²` for `t ≥ 1` by (4.27) and then
  `∫_{T/S}^∞ t^{d+1} exp(-t²/C) ‖v_j - ℓ_{e_j}‖²_{L̲²(B_{tS})} dt`
  `≤ C S² (T/S)^{d+3} exp(-(T/S)²/C)`.
  Here the growth hypothesis is `∫_{B_{tS}} f² ≤ A (tS)^{d+2}` (the normalized form up to `|B_1|`),
  and the bound is `M A S² exp(-τ²/(2C))` at `τ = T/S`, from
  `exp(-t²/C) ≤ exp(-τ²/(2C)) exp(-t²/(2C))` for `t ≥ τ` and the finite moment
  `M = ∫_0^∞ t^{d+3} exp(-t²/(2C)) dt`; it implies the printed bound.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The tail term of Step 2 of the proof of Lemma 4.21** (p. 159): if
`∫_{B_{tS}} f² ≤ A (tS)^{d+2}` for `t > τ`, then
`∫_τ^∞ t^{d+1} exp(-t²/C) (tS)^{-d} ∫_{B_{tS}} f² dt ≤ M A S² exp(-τ²/(2C))` with `M(d, C)`. The
inner integral is any `F(t)` with that bound. -/
theorem lintegral_tail_le_of_growth {C : ℝ} (hC : 0 < C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (S A τ : ℝ), 0 < S → 0 ≤ A → 0 ≤ τ → ∀ F : ℝ → ℝ≥0∞,
      (∀ t, τ < t → F t ≤ ENNReal.ofReal (A * (t * S) ^ (d + 2))) →
      ∫⁻ t in Ioi τ, ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / C) *
          (t * S) ^ (-(d : ℝ))) * F t ≤
        ENNReal.ofReal (M * A * S ^ 2 * Real.exp (-τ ^ 2 / (2 * C))) := by
  set b : ℝ := 1 / (2 * C) with hbdef
  have hb : 0 < b := by positivity
  have hint : IntegrableOn (fun t : ℝ => t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hb (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
  set M : ℝ := ∫ t in Ioi (0 : ℝ), t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2) with hMdef
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have ht0 : 0 < t := ht
    positivity
  refine ⟨M, hM, fun S A τ hS hA hτ F hF => ?_⟩
  set K : ℝ := A * S ^ 2 * Real.exp (-τ ^ 2 / (2 * C)) with hKdef
  have hK : 0 ≤ K := by positivity
  calc ∫⁻ t in Ioi τ, ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / C) *
          (t * S) ^ (-(d : ℝ))) * F t
      ≤ ∫⁻ t in Ioi τ, ENNReal.ofReal (K * (t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := lt_of_le_of_lt hτ ht
        have htS : 0 < t * S := mul_pos ht0 hS
        have hW : 0 ≤ t ^ (d + 1) * Real.exp (-t ^ 2 / C) * (t * S) ^ (-(d : ℝ)) := by positivity
        refine (mul_le_mul_of_nonneg_left (hF t ht) zero_le).trans ?_
        rw [← ENNReal.ofReal_mul hW]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : (t * S) ^ (-(d : ℝ)) * (t * S) ^ (d + 2) = (t * S) ^ 2 := by
          rw [← Real.rpow_natCast (t * S) (d + 2), ← Real.rpow_add htS,
            show (-(d : ℝ)) + ((d + 2 : ℕ) : ℝ) = 2 by push_cast; ring, Real.rpow_two]
        have e2 : t ^ ((d : ℝ) + 3) = t ^ (d + 1) * t ^ 2 := by
          rw [show (d : ℝ) + 3 = ((d + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          ring
        have e3 : Real.exp (-t ^ 2 / C) =
            Real.exp (-t ^ 2 / (2 * C)) * Real.exp (-b * t ^ 2) := by
          rw [← Real.exp_add, hbdef]
          congr 1
          field_simp
          ring
        have e4 : Real.exp (-t ^ 2 / (2 * C)) ≤ Real.exp (-τ ^ 2 / (2 * C)) := by
          refine Real.exp_le_exp.mpr ?_
          have htτ : τ < t := ht
          have h1 : τ ^ 2 ≤ t ^ 2 := by nlinarith
          have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * C)
          rw [neg_div, neg_div]
          linarith
        have hX : 0 ≤ A * S ^ 2 * (t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2)) := by positivity
        calc t ^ (d + 1) * Real.exp (-t ^ 2 / C) * (t * S) ^ (-(d : ℝ)) * (A * (t * S) ^ (d + 2))
            = t ^ (d + 1) * Real.exp (-t ^ 2 / C) * A *
                ((t * S) ^ (-(d : ℝ)) * (t * S) ^ (d + 2)) := by ring
          _ = A * S ^ 2 * (t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2)) *
                Real.exp (-t ^ 2 / (2 * C)) := by
              rw [e1, e3, e2]
              ring
          _ ≤ A * S ^ 2 * (t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2)) *
                Real.exp (-τ ^ 2 / (2 * C)) := mul_le_mul_of_nonneg_left e4 hX
          _ = K * (t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2)) := by rw [hKdef]; ring
    _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (K * (t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2))) :=
        lintegral_mono_set (Ioi_subset_Ioi hτ)
    _ = ENNReal.ofReal (K * M) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul K)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => by
            have ht0 : 0 < t := ht
            positivity)), integral_const_mul]
    _ = _ := by rw [hKdef]; ring_nf

/-! ## The first term of (4.97) -/

private theorem euclideanSq_nonneg_421 (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem euclideanSq_add_le_421 (a b : Vec d) :
    euclideanSq (a + b) ≤ 2 * euclideanSq a + 2 * euclideanSq b := by
  simp only [euclideanSq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - b i)]

/-- A continuous function is in `L²` of every ball. -/
private theorem memLp_ball_of_continuous_421 {E : Type*} [NormedAddCommGroup E] {f : Vec d → E}
    (hf : Continuous f) (z : Vec d) (R : ℝ) {p : ℝ≥0∞} :
    MemLp f p (volume.restrict (ball z R)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall z R).exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (volume.restrict (ball z R)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' z R)
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' (measurableSet_ball z R)).2 (Eventually.of_forall fun y hy =>
      hC y (ball_subset_closedBall z R hy)))

/-- **The Poincaré inequality for the heat smoothing** (first display of the proof of (4.97)):
if `(Φ(t) ∗ F)_{B_R} = 0`, then `∫_{B_R} (Φ(t) ∗ F)² ≤ (2^{d+1} R)² ∫_{B_R} |Φ(t) ∗ ∇F|²`. -/
theorem integral_ball_heatSmooth_sq_le_poincare {F : Vec d → ℝ} {G : Vec d → Vec d}
    (H : HeatCalculusData F G) {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (hmean : ⨍ x in ball 0 R, heatSmooth t F x = 0) :
    ∫ x in ball 0 R, heatSmooth t F x ^ 2 ≤
      ((2 ^ d * 2) * R) ^ 2 *
        ∫ x in ball 0 R, euclideanSq (fun j => heatSmooth t (fun y => G y j) x) := by
  have hc : Continuous (heatSmooth t F) := (H.differentiable_heatSmooth ht).continuous
  have hgc : Continuous (fun x j => heatSmooth t (fun y => G y j) x) :=
    continuous_pi fun j => H.continuous_heatSmooth_grad ht j
  have h := ballPoincare_sqrt_integral (0 : Vec d) hR (memLp_ball_of_continuous_421 hc 0 R)
    (memLp_ball_of_continuous_421 hgc 0 R) (H.hasWeakGradient_heatSmooth ht _)
  simp only [hmean, sub_zero, sq_abs] at h
  have hA : 0 ≤ ∫ x in ball 0 R, heatSmooth t F x ^ 2 :=
    setIntegral_nonneg (measurableSet_ball 0 R) fun _ _ => sq_nonneg _
  have hB : 0 ≤ ∫ x in ball 0 R, euclideanSq (fun j => heatSmooth t (fun y => G y j) x) :=
    setIntegral_nonneg (measurableSet_ball 0 R) fun _ _ => euclideanSq_nonneg_421 _
  calc ∫ x in ball 0 R, heatSmooth t F x ^ 2
      = Real.sqrt (∫ x in ball 0 R, heatSmooth t F x ^ 2) ^ 2 := (Real.sq_sqrt hA).symm
    _ ≤ ((2 ^ d * 2) * R * Real.sqrt
          (∫ x in ball 0 R, euclideanSq (fun j => heatSmooth t (fun y => G y j) x))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hB]

/-- **Comparison of heat kernels**: for `|y| < S/θ` and `2σ² ≤ 1`,
`Φ_{y,σS} ≤ 2^{d/2} e^{1/(4σ²θ²)} (2σ²)^{-d/2} Φ_{0,S}`. -/
theorem heatKernel_le_mul_heatKernel_zero {σ θ S : ℝ} (hσ : 0 < σ) (hσ2 : 2 * σ ^ 2 ≤ 1)
    (hθ : 0 < θ) (hS : 0 < S) {y : Vec d} (hy : y ∈ ball (0 : Vec d) (S / θ)) (x : Vec d) :
    heatKernel y (σ * S) x ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (4 * σ ^ 2 * θ ^ 2)) *
      (1 / (2 * σ ^ 2)) ^ ((d : ℝ) / 2) * heatKernel 0 S x := by
  have hσS : 0 < σ * S := mul_pos hσ hS
  have h1 := heatKernel_le_shift y 0 x hσS
  have hy2 : euclideanSq (y - 0) / (4 * (σ * S) ^ 2) ≤ 1 / (4 * σ ^ 2 * θ ^ 2) := by
    have hyn : euclideanNorm (y - 0) < S / θ := hy
    have hsq : euclideanSq (y - 0) ≤ (S / θ) ^ 2 := by
      rw [euclideanSq_eq_euclideanNorm_sq]
      exact pow_le_pow_left₀ (by unfold euclideanNorm; positivity) hyn.le 2
    calc euclideanSq (y - 0) / (4 * (σ * S) ^ 2) ≤ (S / θ) ^ 2 / (4 * (σ * S) ^ 2) :=
          div_le_div_of_nonneg_right hsq (by positivity)
      _ = 1 / (4 * σ ^ 2 * θ ^ 2) := by field_simp
  have h2 : heatKernel 0 (Real.sqrt 2 * (σ * S)) x ≤
      (1 / (2 * σ ^ 2)) ^ ((d : ℝ) / 2) * heatKernel 0 S x := by
    have hs : 0 < (Real.sqrt 2 * (σ * S)) ^ 2 := by positivity
    have hsq : (Real.sqrt 2 * (σ * S)) ^ 2 = 2 * σ ^ 2 * S ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hle : (Real.sqrt 2 * (σ * S)) ^ 2 ≤ S ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg S]
    have h := euclideanHeatKernel_le_mul (d := d) hs hle (x - 0)
    have hr : S ^ 2 / (Real.sqrt 2 * (σ * S)) ^ 2 = 1 / (2 * σ ^ 2) := by
      rw [hsq]; field_simp
    unfold heatKernel
    rwa [hr] at h
  have hK0 := heatKernel_nonneg (0 : Vec d) (Real.sqrt 2 * (σ * S)) x
  calc heatKernel y (σ * S) x
      ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (euclideanSq (y - 0) / (4 * (σ * S) ^ 2)) *
          heatKernel 0 (Real.sqrt 2 * (σ * S)) x := h1
    _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (4 * σ ^ 2 * θ ^ 2)) *
          ((1 / (2 * σ ^ 2)) ^ ((d : ℝ) / 2) * heatKernel 0 S x) := by
        gcongr
    _ = _ := by ring

/-- **A lower bound for the heat kernel on `B_{S/θ}`**: for `2σ² ≤ 1` and `|y| < S/θ`,
`1 ≤ (4πS²)^{d/2} e^{1/(2θ²)} Φ_{0,√(S² - (σS)²)}(y)`. -/
theorem one_le_mul_heatKernel_sqrt {σ θ S : ℝ} (hσ2 : 2 * σ ^ 2 ≤ 1) (hθ : 0 < θ) (hS : 0 < S)
    {y : Vec d} (hy : y ∈ ball (0 : Vec d) (S / θ)) :
    1 ≤ (4 * Real.pi * S ^ 2) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * θ ^ 2)) *
      heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y := by
  set S' := Real.sqrt (S ^ 2 - (σ * S) ^ 2) with hS'
  have hS'2 : S' ^ 2 = S ^ 2 - (σ * S) ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg S])
  have hlo : S ^ 2 / 2 ≤ S' ^ 2 := by rw [hS'2]; nlinarith [sq_nonneg S]
  have hhi : S' ^ 2 ≤ S ^ 2 := by rw [hS'2]; nlinarith [sq_nonneg (σ * S)]
  have hS'0 : 0 < S' ^ 2 := lt_of_lt_of_le (by positivity) hlo
  rw [heatKernel_eq, heatKernelPeak]
  have hpk : (4 * Real.pi * S ^ 2) ^ (-(d : ℝ) / 2) ≤ (4 * Real.pi * S' ^ 2) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
      (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
  have hex : Real.exp (-(1 / (2 * θ ^ 2))) ≤ Real.exp (-euclideanSq (y - 0) / (4 * S' ^ 2)) := by
    refine Real.exp_le_exp.mpr ?_
    have hyn : euclideanNorm (y - 0) < S / θ := hy
    have hsq : euclideanSq (y - 0) ≤ (S / θ) ^ 2 := by
      rw [euclideanSq_eq_euclideanNorm_sq]
      exact pow_le_pow_left₀ (by unfold euclideanNorm; positivity) hyn.le 2
    have h1 : euclideanSq (y - 0) / (4 * S' ^ 2) ≤ (S / θ) ^ 2 / (4 * (S ^ 2 / 2)) :=
      div_le_div₀ (by positivity) hsq (by positivity) (by linarith)
    have h2 : (S / θ) ^ 2 / (4 * (S ^ 2 / 2)) = 1 / (2 * θ ^ 2) := by field_simp; ring
    rw [neg_div]
    linarith
  have hP : 0 < (4 * Real.pi * S ^ 2) ^ ((d : ℝ) / 2) := by positivity
  have hinv :
      (4 * Real.pi * S ^ 2) ^ ((d : ℝ) / 2) * (4 * Real.pi * S ^ 2) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  have hee : Real.exp (1 / (2 * θ ^ 2)) * Real.exp (-(1 / (2 * θ ^ 2))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc (1 : ℝ) = ((4 * Real.pi * S ^ 2) ^ ((d : ℝ) / 2) * (4 * Real.pi * S ^ 2) ^ (-(d : ℝ) / 2)) *
        (Real.exp (1 / (2 * θ ^ 2)) * Real.exp (-(1 / (2 * θ ^ 2)))) := by rw [hinv, hee, one_mul]
    _ = (4 * Real.pi * S ^ 2) ^ ((d : ℝ) / 2) * Real.exp (1 / (2 * θ ^ 2)) *
        ((4 * Real.pi * S ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (2 * θ ^ 2)))) := by ring
    _ ≤ _ := by
        gcongr

/-- `(4πS²)^{d/2} = (4π)^{d/2} S^d`. -/
private theorem rpow_four_pi_sq {S : ℝ} (hS : 0 < S) :
    (4 * Real.pi * S ^ 2) ^ ((d : ℝ) / 2) = (4 * Real.pi) ^ ((d : ℝ) / 2) * S ^ d := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast S 2,
    ← Real.rpow_mul hS.le, show ((2 : ℕ) : ℝ) * ((d : ℝ) / 2) = d by push_cast; ring,
    Real.rpow_natCast]

/-- **The first term of (4.97)** (p. 158): Poincaré on `B_{S/θ}` for `Φ_{σS} ∗ F` (normalized by
(4.96)), then `∇F = A + (∇F - A)` with Jensen and `Φ_{y,σS} ≤ C Φ_{0,S}` for the first part and
`1 ≤ C S^d Φ_{0,√(S² - (σS)²)}` on `B_{S/θ}` for the second:
`⨍_{B_{S/θ}} |Φ_{σS} ∗ F|² ≤ C S² (‖A‖²_{L²(Φ_S)} + ‖Φ_{σS} ∗ (∇F - A)‖²_{L²(Φ_{√(S²-(σS)²)})})`.
In the proof `A = ∇v_j - ∇φ̄_{e_j}` (Lemma 4.17) and `∇F - A = ∇φ_{e_j}` (Lemma 4.16). -/
theorem first_term_4_97 {σ θ : ℝ} (hσ : 0 < σ) (hσ2 : 2 * σ ^ 2 ≤ 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ (F : Vec d → ℝ) (G A : Vec d → Vec d),
      HeatCalculusData F G →
      (⨍ x in ball 0 (S / θ), heatSmooth ((σ * S) ^ 2) F x = 0) →
      AEStronglyMeasurable A volume →
      Integrable (fun x => heatKernel 0 S x * euclideanSq (A x)) →
      Integrable (fun y => heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y *
          euclideanSq (∫ x, heatKernel y (σ * S) x • (G x - A x))) →
      ⨍ y in ball 0 (S / θ), heatSmooth ((σ * S) ^ 2) F y ^ 2 ≤
        C * S ^ 2 * ((∫ x, heatKernel 0 S x * euclideanSq (A x)) +
          ∫ y, heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y *
            euclideanSq (∫ x, heatKernel y (σ * S) x • (G x - A x))) := by
  set K : ℝ := 2 ^ d * 2 with hK
  set C₁ : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (4 * σ ^ 2 * θ ^ 2)) *
    (1 / (2 * σ ^ 2)) ^ ((d : ℝ) / 2) with hC₁
  set V₁ : ℝ := volume.real (ball (0 : Vec d) 1) with hV₁
  have hV₁0 : 0 < V₁ := by
    rw [hV₁, measureReal_def]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' 0 1)
  set E : ℝ := Real.exp (1 / (2 * θ ^ 2)) with hE
  set C₂ : ℝ := (4 * Real.pi) ^ ((d : ℝ) / 2) * E * θ ^ d / V₁ with hC₂
  have hC₁0 : 0 < C₁ := by positivity
  have hC₂0 : 0 < C₂ := by positivity
  refine ⟨K ^ 2 / θ ^ 2 * 2 * (C₁ + C₂), by positivity, ?_⟩
  intro S hS F G A H hmean hAm hA hB
  set R : ℝ := S / θ with hRdef
  have hR : 0 < R := by positivity
  have hσS : 0 < σ * S := mul_pos hσ hS
  have ht : 0 < (σ * S) ^ 2 := by positivity
  set S' : ℝ := Real.sqrt (S ^ 2 - (σ * S) ^ 2) with hS'
  set X₁ : ℝ := ∫ x, heatKernel 0 S x * euclideanSq (A x) with hX₁
  set b : Vec d → Vec d := fun y => ∫ x, heatKernel y (σ * S) x • (G x - A x) with hb
  set X₂ : ℝ := ∫ y, heatKernel 0 S' y * euclideanSq (b y) with hX₂
  have hX₁0 : 0 ≤ X₁ := integral_nonneg fun x =>
    mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg_421 _)
  have hX₂0 : 0 ≤ X₂ := integral_nonneg fun x =>
    mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg_421 _)
  -- the gradient of `Φ_{σS} ∗ F`
  set g : Vec d → Vec d := fun x j => heatSmooth ((σ * S) ^ 2) (fun y => G y j) x with hg
  have hgrad : ∀ x, g x = ∫ z, heatKernel x (σ * S) z • G z := fun x => by
    rw [← H.gradient_heatAverage hσS x, H.gradient_heatSmooth ht]
  -- the pointwise bound on `B_R`
  have hpt : ∀ y ∈ ball (0 : Vec d) R,
      euclideanSq (g y) ≤ 2 * (C₁ * X₁) + 2 * ((4 * Real.pi * S ^ 2) ^ ((d : ℝ) / 2) * E *
        (heatKernel 0 S' y * euclideanSq (b y))) := by
    intro y hy
    have hcomp := heatKernel_le_mul_heatKernel_zero (d := d) hσ hσ2 hθ hS hy
    have hAy : Integrable fun z => heatKernel y (σ * S) z * euclideanSq (A z) := by
      refine (hA.const_mul C₁).mono' ((heatKernel_aestronglyMeasurable y (σ * S)).mul
        ((continuous_euclideanSq (d := d)).comp_aestronglyMeasurable hAm))
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _ _)
        (euclideanSq_nonneg_421 _)), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcomp z) (euclideanSq_nonneg_421 _)
    have hAi : Integrable fun z => heatKernel y (σ * S) z • A z :=
      integrable_heatKernel_smul_of_euclideanSq y hσS hAm hAy
    have hGi := H.integrable_heatKernel_smul_grad y hσS
    have hsplit : g y = (∫ z, heatKernel y (σ * S) z • A z) + b y := by
      rw [hgrad, hb, ← integral_add hAi ((hGi.sub hAi).congr
        (Eventually.of_forall fun z => by simp only [Pi.sub_apply, smul_sub]))]
      congr 1
      funext z
      rw [smul_sub]
      abel
    have hJ : euclideanSq (∫ z, heatKernel y (σ * S) z • A z) ≤ C₁ * X₁ := by
      refine (euclideanSq_integral_heatKernel_le y hσS hAi hAy).trans ?_
      rw [hX₁, ← integral_const_mul]
      refine integral_mono hAy (hA.const_mul C₁) fun z => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcomp z) (euclideanSq_nonneg_421 _)
    have hlow := one_le_mul_heatKernel_sqrt (d := d) (σ := σ) hσ2 hθ hS hy
    have hbb : euclideanSq (b y) ≤ (4 * Real.pi * S ^ 2) ^ ((d : ℝ) / 2) * E *
        (heatKernel 0 S' y * euclideanSq (b y)) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (euclideanSq_nonneg_421 _) hlow
    rw [hsplit]
    refine (euclideanSq_add_le_421 _ _).trans ?_
    linarith
  -- integrate over `B_R`
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 R)
  have hgc : Continuous g := continuous_pi fun j => H.continuous_heatSmooth_grad ht j
  have hgi : IntegrableOn (fun y => euclideanSq (g y)) (ball 0 R) :=
    memLp_one_iff_integrable.mp
      (memLp_ball_of_continuous_421 ((continuous_euclideanSq (d := d)).comp hgc) 0 R)
  set D : ℝ := (4 * Real.pi * S ^ 2) ^ ((d : ℝ) / 2) * E with hD
  have hD0 : 0 ≤ D := by positivity
  have hvol : volume.real (ball (0 : Vec d) R) = R ^ d * V₁ := volume_real_ball_eq_pow_mul 0 hR
  have hvol0 : 0 < volume.real (ball (0 : Vec d) R) := by rw [hvol]; positivity
  have hint : ∫ y in ball 0 R, euclideanSq (g y) ≤
      2 * (C₁ * X₁) * volume.real (ball (0 : Vec d) R) + 2 * D * X₂ := by
    have hBi : IntegrableOn (fun y => heatKernel 0 S' y * euclideanSq (b y)) (ball 0 R) :=
      hB.integrableOn
    calc ∫ y in ball 0 R, euclideanSq (g y)
        ≤ ∫ y in ball 0 R, (2 * (C₁ * X₁) + 2 * (D * (heatKernel 0 S' y * euclideanSq (b y)))) :=
          setIntegral_mono_on hgi ((integrable_const _).add ((hBi.const_mul _).const_mul _))
            (measurableSet_ball 0 R) fun y hy => by
              simpa only [hD, mul_assoc] using hpt y hy
      _ = 2 * (C₁ * X₁) * volume.real (ball (0 : Vec d) R) +
            2 * D * ∫ y in ball 0 R, heatKernel 0 S' y * euclideanSq (b y) := by
          rw [integral_add (integrable_const _) ((hBi.const_mul _).const_mul _), setIntegral_const,
            integral_const_mul, integral_const_mul, smul_eq_mul]
          ring
      _ ≤ _ := by
          gcongr
          exact setIntegral_le_integral hB (Eventually.of_forall fun y =>
            mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg_421 _))
  have hP := integral_ball_heatSmooth_sq_le_poincare H ht hR hmean
  rw [setAverage_eq, smul_eq_mul]
  have hDv : D / volume.real (ball (0 : Vec d) R) = C₂ := by
    rw [hvol, hD, rpow_four_pi_sq hS, hC₂, hRdef, div_pow]
    field_simp
  calc (volume.real (ball (0 : Vec d) R))⁻¹ * ∫ y in ball 0 R, heatSmooth ((σ * S) ^ 2) F y ^ 2
      ≤ (volume.real (ball (0 : Vec d) R))⁻¹ * ((K * R) ^ 2 *
          (2 * (C₁ * X₁) * volume.real (ball (0 : Vec d) R) + 2 * D * X₂)) := by
        gcongr
        exact hP.trans (mul_le_mul_of_nonneg_left hint (by positivity))
    _ = (K * R) ^ 2 * (2 * (C₁ * X₁) + 2 * (D / volume.real (ball (0 : Vec d) R)) * X₂) := by
        field_simp
    _ = K ^ 2 / θ ^ 2 * S ^ 2 * (2 * (C₁ * X₁) + 2 * C₂ * X₂) := by
        rw [hDv, hRdef]; field_simp
    _ ≤ K ^ 2 / θ ^ 2 * 2 * (C₁ + C₂) * S ^ 2 * (X₁ + X₂) := by
        have h0 : 0 ≤ K ^ 2 / θ ^ 2 * S ^ 2 := by positivity
        have h1 : 2 * (C₁ * X₁) + 2 * C₂ * X₂ ≤ 2 * (C₁ + C₂) * (X₁ + X₂) := by
          nlinarith [mul_nonneg hC₁0.le hX₂0, mul_nonneg hC₂0.le hX₁0]
        calc K ^ 2 / θ ^ 2 * S ^ 2 * (2 * (C₁ * X₁) + 2 * C₂ * X₂)
            ≤ K ^ 2 / θ ^ 2 * S ^ 2 * (2 * (C₁ + C₂) * (X₁ + X₂)) :=
              mul_le_mul_of_nonneg_left h1 h0
          _ = _ := by ring

/-! ## (4.97): the deterministic assembly -/

/-- `(B)⁻¹ ∫⁻_B g = ofReal(⨍_B g)` for `g ≥ 0` integrable on `B`. -/
private theorem ofReal_setAverage_eq_421 {s : Set (Vec d)} (hs0 : volume s ≠ 0)
    (hst : volume s ≠ ⊤) {g : Vec d → ℝ} (hg : ∀ y, 0 ≤ g y) (hi : IntegrableOn g s) :
    ENNReal.ofReal (⨍ y in s, g y) = (volume s)⁻¹ * ∫⁻ y in s, ENNReal.ofReal (g y) := by
  rw [setAverage_eq, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.2 measureReal_nonneg),
    measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hs0 hst),
    ENNReal.ofReal_toReal hst, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg)]

/-- `ofReal(⨍_B g) ≤ (B)⁻¹ ∫⁻_B g` for `g ≥ 0` (the left side is `0` if `g` is not integrable). -/
private theorem ofReal_setAverage_le_421 {s : Set (Vec d)} (hs0 : volume s ≠ 0)
    (hst : volume s ≠ ⊤) {g : Vec d → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ENNReal.ofReal (⨍ y in s, g y) ≤ (volume s)⁻¹ * ∫⁻ y in s, ENNReal.ofReal (g y) := by
  by_cases hi : IntegrableOn g s
  · exact (ofReal_setAverage_eq_421 hs0 hst hg hi).le
  · rw [setAverage_eq, integral_undef hi, smul_zero, ENNReal.ofReal_zero]
    exact zero_le

/-- **(4.97), deterministic form** (p. 158-159): for `F = v_j - ℓ_{e_j} + c` with the heat
calculus, normalized by (4.96), with `∫_{B_{tS}} F² ≤ M₀ (tS)^{d+2}` for `t > T/S` ((4.27)),
`I[F]^{1/2} ≤ C S (‖A‖_{L²(Φ_S)} + ‖Φ_{σS} ∗ (∇F - A)‖_{L²(Φ_{√(S²-(σS)²)})}`
`+ M₀^{1/2} e^{-(T/S)²/C})`,
where `I = localizationObjective 0 T S σ θ`. -/
theorem estimate_4_97_det {σ θ : ℝ} (hσ : 0 < σ) (hσ2 : 2 * σ ^ 2 ≤ 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S T : ℝ, 0 < S → 0 < T → ∀ (F : Vec d → ℝ) (G A : Vec d → Vec d)
      (M₀ : ℝ), 0 ≤ M₀ → HeatCalculusData F G →
      (⨍ x in ball 0 (S / θ), heatSmooth ((σ * S) ^ 2) F x = 0) →
      AEStronglyMeasurable A volume →
      Integrable (fun x => heatKernel 0 S x * euclideanSq (A x)) →
      Integrable (fun y => heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y *
          euclideanSq (∫ x, heatKernel y (σ * S) x • (G x - A x))) →
      (∀ t, T / S < t → ∫⁻ x in ball 0 (t * S), ENNReal.ofReal (F x ^ 2) ≤
        ENNReal.ofReal (M₀ * (t * S) ^ (d + 2))) →
      Real.sqrt (localizationObjective 0 T S σ θ F) ≤
        C * S * (Real.sqrt (∫ x, heatKernel 0 S x * euclideanSq (A x)) +
          Real.sqrt (∫ y, heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y *
            euclideanSq (∫ x, heatKernel y (σ * S) x • (G x - A x))) +
          Real.sqrt M₀ * Real.exp (-(T / S) ^ 2 / C)) := by
  obtain ⟨C₃, hC₃, h93⟩ := estimate_4_93 (d := d) hσ hθ
  obtain ⟨C₇, hC₇, h97⟩ := first_term_4_97 (d := d) hσ hσ2 hθ
  obtain ⟨M, hM, htail⟩ := lintegral_tail_le_of_growth (d := d) hC₃
  set C : ℝ := Real.sqrt C₇ + C₃ * Real.sqrt M + 4 * C₃ + 1 with hCdef
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro S T hS hT F G A M₀ hM₀ H hmean hAm hA hB hgrow
  have hσS : 0 < σ * S := mul_pos hσ hS
  have ht : 0 < (σ * S) ^ 2 := by positivity
  set B : Set (Vec d) := ball 0 (S / θ) with hBdef
  have hB0 : volume B ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hBt : volume B ≠ ⊤ := volume_ball_ne_top' 0 _
  set X₁ : ℝ := ∫ x, heatKernel 0 S x * euclideanSq (A x) with hX₁
  set X₂ : ℝ := ∫ y, heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y *
    euclideanSq (∫ x, heatKernel y (σ * S) x • (G x - A x)) with hX₂
  have hX₁0 : 0 ≤ X₁ := integral_nonneg fun x =>
    mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg_421 _)
  have hX₂0 : 0 ≤ X₂ := integral_nonneg fun x =>
    mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg_421 _)
  -- (4.93)
  have hFi : ∀ y, Integrable fun x => euclideanHeatKernel ((σ * S) ^ 2) (x - y) * F x :=
    fun y => H.integrable_heatKernel_mul y hσS
  obtain ⟨h93a, -⟩ := h93 0 S T hS hT F H.aestronglyMeasurable hFi
  -- the objective is the localized average
  set Iind : ℝ≥0∞ := (volume B)⁻¹ * ∫⁻ y in B,
    ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) ((ball 0 T).indicator F) y ^ 2) with hIind
  have hobj : ENNReal.ofReal (localizationObjective 0 T S σ θ F) ≤ Iind := by
    have heq : ∀ y, (∫ x in ball 0 T, heatKernel y (σ * S) x * F x) =
        heatSmooth ((σ * S) ^ 2) ((ball 0 T).indicator F) y := fun y => by
      rw [← integral_heatKernel_mul_eq_heatSmooth, ← integral_indicator (measurableSet_ball 0 T)]
      congr 1
      funext x
      by_cases hx : x ∈ ball (0 : Vec d) T <;> simp [hx]
    unfold localizationObjective
    simp_rw [heq]
    exact ofReal_setAverage_le_421 hB0 hBt fun y => sq_nonneg _
  -- the first term
  set a : ℝ≥0∞ := (volume B)⁻¹ * ∫⁻ y in B,
    ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) F y ^ 2) with ha
  have hcF : Continuous fun y => heatSmooth ((σ * S) ^ 2) F y ^ 2 :=
    ((H.differentiable_heatSmooth ht).continuous).pow 2
  have ha' : a = ENNReal.ofReal (⨍ y in B, heatSmooth ((σ * S) ^ 2) F y ^ 2) :=
    (ofReal_setAverage_eq_421 hB0 hBt (fun y => sq_nonneg _)
      (memLp_one_iff_integrable.mp (memLp_ball_of_continuous_421 hcF 0 _))).symm
  have hafirst : a ≤ ENNReal.ofReal (C₇ * S ^ 2 * (X₁ + X₂)) := by
    rw [ha']
    exact ENNReal.ofReal_le_ofReal (h97 S hS F G A H hmean hAm hA hB)
  -- the tail
  set tail : ℝ≥0∞ := ∫⁻ t in Ioi (T / S), ENNReal.ofReal (t ^ (d + 1) *
    Real.exp (-t ^ 2 / C₃) * (t * S) ^ (-(d : ℝ))) *
      ∫⁻ x in ball 0 (t * S), ENNReal.ofReal (F x ^ 2) with htaildef
  have htail' : tail ≤ ENNReal.ofReal (M * M₀ * S ^ 2 * Real.exp (-(T / S) ^ 2 / (2 * C₃))) :=
    htail S M₀ (T / S) hS hM₀ (by positivity) _ hgrow
  -- combine under square roots
  have hsq : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt x) :=
    fun x hx => by
      rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]
  have hmain : ENNReal.ofReal (Real.sqrt (localizationObjective 0 T S σ θ F)) ≤
      ENNReal.ofReal (Real.sqrt (C₇ * S ^ 2 * (X₁ + X₂))) +
        ENNReal.ofReal C₃ * ENNReal.ofReal
          (Real.sqrt (M * M₀ * S ^ 2 * Real.exp (-(T / S) ^ 2 / (2 * C₃)))) := by
    have hobj0 : 0 ≤ localizationObjective 0 T S σ θ F := by
      unfold localizationObjective
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (setIntegral_nonneg (measurableSet_ball _ _) fun y _ => sq_nonneg _)
    rw [← hsq _ hobj0, ← hsq _ (by positivity), ← hsq _ (by positivity)]
    calc ENNReal.ofReal (localizationObjective 0 T S σ θ F) ^ (1 / 2 : ℝ)
        ≤ Iind ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hobj (by norm_num)
      _ ≤ a ^ (1 / 2 : ℝ) + ENNReal.ofReal C₃ * tail ^ (1 / 2 : ℝ) := h93a
      _ ≤ _ := by
          gcongr
  have hreal : Real.sqrt (localizationObjective 0 T S σ θ F) ≤
      Real.sqrt (C₇ * S ^ 2 * (X₁ + X₂)) +
        C₃ * Real.sqrt (M * M₀ * S ^ 2 * Real.exp (-(T / S) ^ 2 / (2 * C₃))) := by
    rw [← ENNReal.ofReal_mul hC₃.le, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hmain
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmain
  -- the constants
  have h1 : Real.sqrt (C₇ * S ^ 2 * (X₁ + X₂)) ≤
      Real.sqrt C₇ * S * (Real.sqrt X₁ + Real.sqrt X₂) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hS.le]
    have hq1 := Real.sq_sqrt hX₁0
    have hq2 := Real.sq_sqrt hX₂0
    have hn1 := Real.sqrt_nonneg X₁
    have hn2 := Real.sqrt_nonneg X₂
    have hle : X₁ + X₂ ≤ (Real.sqrt X₁ + Real.sqrt X₂) ^ 2 := by nlinarith
    have hsub : Real.sqrt (X₁ + X₂) ≤ Real.sqrt X₁ + Real.sqrt X₂ :=
      (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
    exact mul_le_mul_of_nonneg_left hsub (by positivity)
  have hexp : Real.sqrt (Real.exp (-(T / S) ^ 2 / (2 * C₃))) ≤ Real.exp (-(T / S) ^ 2 / C) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    refine Real.exp_le_exp.mpr ?_
    have hC4 : 4 * C₃ ≤ C := by
      rw [hCdef]
      nlinarith [Real.sqrt_nonneg C₇, Real.sqrt_nonneg M, mul_nonneg hC₃.le (Real.sqrt_nonneg M)]
    have hτ : 0 ≤ (T / S) ^ 2 := sq_nonneg _
    rw [show -(T / S) ^ 2 / (2 * C₃) * (1 / 2) = -((T / S) ^ 2 / (4 * C₃)) by ring, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left hτ (by positivity) hC4)
  have h2 : Real.sqrt (M * M₀ * S ^ 2 * Real.exp (-(T / S) ^ 2 / (2 * C₃))) ≤
      Real.sqrt M * S * (Real.sqrt M₀ * Real.exp (-(T / S) ^ 2 / C)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hM,
      Real.sqrt_sq hS.le]
    have := mul_le_mul_of_nonneg_left hexp
      (by positivity : 0 ≤ Real.sqrt M * Real.sqrt M₀ * S)
    linarith
  have hs1 : 0 ≤ Real.sqrt X₁ + Real.sqrt X₂ := by positivity
  have hs2 : 0 ≤ Real.sqrt M₀ * Real.exp (-(T / S) ^ 2 / C) := by positivity
  have hc1 : Real.sqrt C₇ ≤ C := by rw [hCdef]; nlinarith [Real.sqrt_nonneg M]
  have hc2 : C₃ * Real.sqrt M ≤ C := by rw [hCdef]; nlinarith [Real.sqrt_nonneg C₇]
  calc Real.sqrt (localizationObjective 0 T S σ θ F)
      ≤ Real.sqrt C₇ * S * (Real.sqrt X₁ + Real.sqrt X₂) +
          C₃ * (Real.sqrt M * S * (Real.sqrt M₀ * Real.exp (-(T / S) ^ 2 / C))) := by
        nlinarith [mul_le_mul_of_nonneg_left h2 hC₃.le]
    _ ≤ C * S * (Real.sqrt X₁ + Real.sqrt X₂) +
          C * S * (Real.sqrt M₀ * Real.exp (-(T / S) ^ 2 / C)) := by
        have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hS.le) hs1
        have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hS.le) hs2
        nlinarith
    _ = _ := by ring

/-! ## (4.95): the maximizers `v_j` as competitors -/

/-- **The restriction of `v - c` to `B_T`** for `v ∈ A₁`: an element of `A(B_T)`, p. 155. -/
def HarmonicA1.restrictBall {Λ : ℝ} {a : CoefficientField d Λ} (u : HarmonicA1 a) {T : ℝ}
    (hT : 0 < T) (c : ℝ) : LocalHarmonic a 0 T where
  potential := fun x => u.potential x - c
  grad := u.grad
  square_integrable := (u.local_energy T hT).1.sub (memLp_const c)
  gradient_square_integrable := (u.local_energy T hT).2
  weak_gradient :=
    hasWeakGradient_sub_const _ (hasWeakGradient_mono (subset_univ _) u.weak_gradient) c
  harmonic := u.harmonic.mono' (subset_univ _)

/-- **(4.95)**: if `v - c` restricted to `B_T` is admissible (`‖∇v‖_{L̲²(B_T)} ≤ C₀`, (4.87)),
then the coordinate minimizer `w_i` satisfies `I[w_i - ℓ_{e_i}] ≤ I[v - c - ℓ_{e_i}]`. -/
theorem IsCoordinateMinimizer.le_of_harmonicA1 {Λ : ℝ} {a : CoefficientField d Λ}
    {T S σ θ C₀ : ℝ} {i : Fin d} {w : LocalHarmonic a 0 T} (hw : IsCoordinateMinimizer S σ θ C₀ i w)
    (u : HarmonicA1 a) (hT : 0 < T) (c : ℝ) (hadm : vectorRms volume (ball 0 T) u.grad ≤ C₀) :
    localizationObjective 0 T S σ θ (fun x => w.potential x - (x - 0) i) ≤
      localizationObjective 0 T S σ θ (fun x => u.potential x - c - (x - 0) i) :=
  hw.2 (u.restrictBall hT c) hadm

/-! ## (4.87): the gradient of a corrected field on large balls -/

private theorem euclideanSq_sum_smul_le_421 (ξ : Vec d) (c : Fin d → Vec d) :
    euclideanSq (∑ i, ξ i • c i) ≤ euclideanSq ξ * ∑ i, euclideanSq (c i) := by
  have hk : ∀ k, (∑ i, ξ i * c i k) ^ 2 ≤ (∑ i, ξ i ^ 2) * ∑ i, c i k ^ 2 := fun k =>
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have e1 : euclideanSq (∑ i, ξ i • c i) = ∑ k, (∑ i, ξ i * c i k) ^ 2 := by
    simp only [euclideanSq, dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sq]
  have e2 : euclideanSq ξ = ∑ i, ξ i ^ 2 := by simp only [euclideanSq, dot, sq]
  have e3 : ∑ i, euclideanSq (c i) = ∑ k, ∑ i, c i k ^ 2 := by
    simp only [euclideanSq, dot, sq]
    exact Finset.sum_comm
  rw [e1, e2, e3, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => hk k

private theorem euclideanSq_unitVector_421 (i : Fin d) :
    euclideanSq (unitVector i : Vec d) = 1 := by
  simp [euclideanSq, dot, unitVector, Pi.single_apply]

/-- **The gradient of a corrected field on a ball** (the inclusion (4.87) via (3.86)): if
`∇u = Σ ξ_i (e_i + ∇φ_{e_i})` almost everywhere and `⨍_{B_ρ} |∇φ_{e_i}|² ≤ C₃²` for each `i`,
then `‖∇u‖_{L̲²(B_ρ)} ≤ |ξ| (2d(1 + C₃²))^{1/2}`. -/
theorem vectorRms_le_of_ae_eq_correctedField {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {S : HomogenizationData P} {a : CoefficientField d Λ} {u : Vec d → Vec d} {ξ : Vec d}
    {ρ C₃ : ℝ} (hρ : 0 < ρ) (hu : u =ᵐ[volume] correctedField S a ξ)
    (hint : ∀ i, IntegrableOn (fun x => euclideanSq ((S.corrector (unitVector i)).grad a x))
      (ball 0 ρ))
    (hC : ∀ i, ⨍ x in ball 0 ρ, euclideanSq ((S.corrector (unitVector i)).grad a x) ≤ C₃ ^ 2) :
    vectorRms volume (ball 0 ρ) u ≤ euclideanNorm ξ * Real.sqrt (2 * d * (1 + C₃ ^ 2)) := by
  set B : Set (Vec d) := ball 0 ρ with hBdef
  have hB0 : volume B ≠ 0 := volume_ball_ne_zero' 0 hρ
  have hBt : volume B ≠ ⊤ := volume_ball_ne_top' 0 ρ
  have hfin : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBt
  have hv0 : 0 < volume.real B := ENNReal.toReal_pos hB0 hBt
  set g : Fin d → Vec d → ℝ := fun i x => euclideanSq ((S.corrector (unitVector i)).grad a x)
    with hg
  have hpt : ∀ x, euclideanSq (correctedField S a ξ x) ≤
      euclideanSq ξ * ∑ i, (2 + 2 * g i x) := by
    intro x
    refine (euclideanSq_sum_smul_le_421 ξ _).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => ?_) (euclideanSq_nonneg_421 _))
    refine (euclideanSq_add_le_421 _ _).trans ?_
    rw [euclideanSq_unitVector_421]
    simp only [hg]
    linarith
  have hRint : IntegrableOn (fun x => euclideanSq ξ * ∑ i, (2 + 2 * g i x)) B :=
    (integrable_finsetSum _ fun i _ =>
      (integrable_const (2 : ℝ)).add ((hint i).const_mul 2)).const_mul _
  have hRav : (volume.real B)⁻¹ * ∫ x in B, euclideanSq ξ * ∑ i, (2 + 2 * g i x) =
      euclideanSq ξ * ∑ i, (2 + 2 * ⨍ x in B, g i x) := by
    rw [integral_const_mul, integral_finsetSum Finset.univ (f := fun i x => 2 + 2 * g i x)
      fun i _ => (integrable_const (2 : ℝ)).add ((hint i).const_mul 2)]
    simp only [setAverage_eq, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add (integrable_const _) ((hint i).const_mul 2), setIntegral_const,
      integral_const_mul, smul_eq_mul]
    field_simp
    rfl
  have hav : ⨍ x in B, euclideanSq (u x) ≤ euclideanSq ξ * (2 * d * (1 + C₃ ^ 2)) := by
    have hcongr : ∫ x in B, euclideanSq (u x) = ∫ x in B, euclideanSq (correctedField S a ξ x) :=
      integral_congr_ae (ae_restrict_of_ae (hu.mono fun x hx => by simp only [hx]))
    rw [setAverage_eq, smul_eq_mul, hcongr]
    have hK : euclideanSq ξ * ∑ i, (2 + 2 * ⨍ x in B, g i x) ≤
        euclideanSq ξ * (2 * d * (1 + C₃ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (euclideanSq_nonneg_421 _)
      calc ∑ i, (2 + 2 * ⨍ x in B, g i x) ≤ ∑ _i : Fin d, (2 + 2 * C₃ ^ 2) :=
            Finset.sum_le_sum fun i _ => by linarith [hC i]
        _ = 2 * d * (1 + C₃ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    by_cases hi : IntegrableOn (fun x => euclideanSq (correctedField S a ξ x)) B
    · calc (volume.real B)⁻¹ * ∫ x in B, euclideanSq (correctedField S a ξ x)
          ≤ (volume.real B)⁻¹ * ∫ x in B, euclideanSq ξ * ∑ i, (2 + 2 * g i x) :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on hi hRint (measurableSet_ball 0 ρ) fun x _ => hpt x)
              (inv_nonneg.2 measureReal_nonneg)
        _ = _ := hRav
        _ ≤ _ := hK
    · rw [integral_undef hi, mul_zero]
      exact mul_nonneg (euclideanSq_nonneg_421 _) (by positivity)
  unfold vectorRms
  calc Real.sqrt (⨍ x in B, euclideanSq (u x))
      ≤ Real.sqrt (euclideanSq ξ * (2 * d * (1 + C₃ ^ 2))) := Real.sqrt_le_sqrt hav
    _ = _ := by rw [Real.sqrt_mul (euclideanSq_nonneg_421 _)]; rfl

/-! ## The tail of (4.97): growth of `v_j - ℓ_{e_j} + c` -/

/-- `(∫ Φ h)² ≤ ∫ Φ h²` for a probability kernel `Φ ≥ 0` (variance). -/
private theorem sq_integral_heatKernel_mul_le_421 {y : Vec d} {r : ℝ} (hr : 0 < r) {h : Vec d → ℝ}
    (h1 : Integrable fun x => heatKernel y r x * h x)
    (h2 : Integrable fun x => heatKernel y r x * h x ^ 2) :
    (∫ x, heatKernel y r x * h x) ^ 2 ≤ ∫ x, heatKernel y r x * h x ^ 2 := by
  set c := ∫ x, heatKernel y r x * h x with hc
  have hK := (integrable_heatKernel y hr)
  have hnn : 0 ≤ ∫ x, heatKernel y r x * (h x - c) ^ 2 :=
    integral_nonneg fun x => mul_nonneg (heatKernel_nonneg _ _ _) (sq_nonneg _)
  have hexp : ∫ x, heatKernel y r x * (h x - c) ^ 2 =
      (∫ x, heatKernel y r x * h x ^ 2) - 2 * c * c + c ^ 2 * 1 := by
    have e : (fun x => heatKernel y r x * (h x - c) ^ 2) =
        fun x => heatKernel y r x * h x ^ 2 - (2 * c) * (heatKernel y r x * h x) +
          c ^ 2 * heatKernel y r x := funext fun x => by ring
    have i1 : Integrable fun x => heatKernel y r x * h x ^ 2 - 2 * c * (heatKernel y r x * h x) :=
      h2.sub (h1.const_mul _)
    rw [e, integral_add i1 (hK.const_mul _), integral_sub h2 (h1.const_mul _),
      integral_const_mul, integral_const_mul, integral_heatKernel y hr]
  rw [hexp] at hnn
  have hcc := sq c
  linarith

/-- **The tail growth of Step 2** (p. 159, "by (4.27)"): if `F` has the heat calculus with a
gradient `G` in `L²` of balls, `⨍_{B_ρ} |G|² ≤ K²` for every `ρ ≥ S` and `F` is normalized by
(4.96), then `∫_{B_{tS}} F² ≤ C K² (tS)^{d+2}` for every `t ≥ 1`. The proof: the Poincaré
inequality on `B_ρ`, the dyadic telescoping of the means (`integral_sq_sub_mean_le_of_osc`) from
`B_S`, and the normalization (4.96) with Jensen's inequality and the comparison
`Φ_{y,σS} ≤ C Φ_{0,S}` on `B_{S/θ}` to bound the mean `(F)_{B_S}` by `C K S`. -/
theorem tail_growth_4_97 {σ θ : ℝ} (hσ : 0 < σ) (hσ2 : 2 * σ ^ 2 ≤ 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 0 < S → ∀ (F : Vec d → ℝ) (G : Vec d → Vec d) (K : ℝ),
      0 ≤ K → HeatCalculusData F G →
      (∀ R : ℝ, 0 < R → MemLp G 2 (volume.restrict (ball 0 R))) →
      (⨍ x in ball 0 (S / θ), heatSmooth ((σ * S) ^ 2) F x = 0) →
      (∀ ρ : ℝ, S ≤ ρ → ⨍ x in ball 0 ρ, euclideanSq (G x) ≤ K ^ 2) →
      ∀ t : ℝ, 1 ≤ t → ∫⁻ x in ball 0 (t * S), ENNReal.ofReal (F x ^ 2) ≤
        ENNReal.ofReal (C * K ^ 2 * (t * S) ^ (d + 2)) := by
  set KP : ℝ := 2 ^ d * 2 with hKP
  set ω : ℝ := (volume (_root_.Homogenization.HighContrast.euclideanBall d 1)).toReal with hω
  have hω0 : 0 ≤ ω := ENNReal.toReal_nonneg
  set D : ℝ := dyadicOscConst d * KP ^ 2 * ω with hD
  have hD0 : 0 ≤ D := by have := (dyadicOscConst_pos d).le; positivity
  set C₁ : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (1 / (4 * σ ^ 2 * θ ^ 2)) *
    (1 / (2 * σ ^ 2)) ^ ((d : ℝ) / 2) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set gG : ℝ := gaussianGrowthConst d 2 with hgG
  have hgG0 : 0 ≤ gG := gaussianGrowthConst_nonneg d 2
  set V₁ : ℝ := volume.real (ball (0 : Vec d) 1) with hV₁
  have hV₁0 : 0 ≤ V₁ := measureReal_nonneg
  set C : ℝ := 2 * D + 2 * (C₁ * gG * D) * V₁ + 1 with hCdef
  have hC : 0 < C := by positivity
  refine ⟨C, hC, ?_⟩
  intro S hS F G K hK H hG hmean hgrad t ht
  have hσS : 0 < σ * S := mul_pos hσ hS
  -- the oscillation on `B_ρ`, `ρ ≥ S`
  have hosc : ∀ ρ : ℝ, S ≤ ρ →
      ⨍ x in ball 0 ρ, (F x - ⨍ y in ball 0 ρ, F y) ^ 2 ≤ (KP ^ 2 * K ^ 2) * ρ ^ 2 := by
    intro ρ hρ
    have hρ0 : 0 < ρ := lt_of_lt_of_le hS hρ
    have hP := ballPoincare_sqrt_integral (0 : Vec d) hρ0 (H.memLp_ball ρ hρ0) (hG ρ hρ0)
      (hasWeakGradient_mono (subset_univ _) H.weak_gradient)
    simp only [sq_abs] at hP
    have hA : 0 ≤ ∫ x in ball 0 ρ, (F x - ⨍ y in ball 0 ρ, F y) ^ 2 :=
      setIntegral_nonneg (measurableSet_ball 0 ρ) fun _ _ => sq_nonneg _
    have hB : 0 ≤ ∫ x in ball 0 ρ, euclideanSq (G x) :=
      setIntegral_nonneg (measurableSet_ball 0 ρ) fun _ _ => euclideanSq_nonneg_421 _
    have hsq : ∫ x in ball 0 ρ, (F x - ⨍ y in ball 0 ρ, F y) ^ 2 ≤
        (KP * ρ) ^ 2 * ∫ x in ball 0 ρ, euclideanSq (G x) := by
      calc _ = Real.sqrt (∫ x in ball 0 ρ, (F x - ⨍ y in ball 0 ρ, F y) ^ 2) ^ 2 :=
            (Real.sq_sqrt hA).symm
        _ ≤ (KP * ρ * Real.sqrt (∫ x in ball 0 ρ, euclideanSq (G x))) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hP 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt hB]
    rw [setAverage_eq, smul_eq_mul]
    have hav := hgrad ρ hρ
    rw [setAverage_eq, smul_eq_mul] at hav
    calc (volume.real (ball (0 : Vec d) ρ))⁻¹ *
          ∫ x in ball 0 ρ, (F x - ⨍ y in ball 0 ρ, F y) ^ 2
        ≤ (volume.real (ball (0 : Vec d) ρ))⁻¹ *
            ((KP * ρ) ^ 2 * ∫ x in ball 0 ρ, euclideanSq (G x)) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 measureReal_nonneg)
      _ = (KP * ρ) ^ 2 * ((volume.real (ball (0 : Vec d) ρ))⁻¹ *
            ∫ x in ball 0 ρ, euclideanSq (G x)) := by ring
      _ ≤ (KP * ρ) ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hav (by positivity)
      _ = _ := by ring
  -- telescoping from `B_S`
  set m : ℝ := ⨍ y in ball 0 S, F y with hm
  have htel : ∀ R : ℝ, S ≤ R → IntegrableOn (fun x => (F x - m) ^ 2) (ball 0 R) ∧
      ∫ x in ball 0 R, (F x - m) ^ 2 ≤ (D * K ^ 2) * R ^ (d + 2) := by
    intro R hR
    have hR0 : 0 < R := lt_of_lt_of_le hS hR
    refine ⟨((H.memLp_ball R hR0).sub (memLp_const m)).integrable_sq, ?_⟩
    have h := integral_sq_sub_mean_le_of_osc H.memLp_ball hS (by positivity) hosc hR
    calc _ ≤ _ := h
      _ = _ := by rw [hD]; ring
  -- the mean `m`
  have hFm : ∀ y : Vec d, ∫ x, heatKernel y (σ * S) x * (F x - m) =
      heatSmooth ((σ * S) ^ 2) F y - m := fun y => by
    have e : (fun x => heatKernel y (σ * S) x * (F x - m)) =
        fun x => heatKernel y (σ * S) x * F x - m * heatKernel y (σ * S) x :=
      funext fun x => by ring
    rw [e, integral_sub (H.integrable_heatKernel_mul y hσS)
      ((integrable_heatKernel y hσS).const_mul m), integral_const_mul,
      integral_heatKernel y hσS, mul_one, integral_heatKernel_mul_eq_heatSmooth]
  have hgrowth := fun y (hy : euclideanNorm y ≤ Real.sqrt (S ^ 2)) =>
    integral_heatKernel_mul_sq_le_of_growth 2 (f := fun x => F x - m)
      (H.aestronglyMeasurable.sub aestronglyMeasurable_const) (by positivity) hS htel le_rfl hy
  obtain ⟨hgi, hgb⟩ := hgrowth 0 (by
    rw [Real.sqrt_sq hS.le,
      show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot]]
    exact hS.le)
  set Q : ℝ := C₁ * (gG * (D * K ^ 2) * Real.sqrt (S ^ 2) ^ 2) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hpt : ∀ y ∈ ball (0 : Vec d) (S / θ), (heatSmooth ((σ * S) ^ 2) F y - m) ^ 2 ≤ Q := by
    intro y hy
    have hcomp := heatKernel_le_mul_heatKernel_zero (d := d) hσ hσ2 hθ hS hy
    have hgi0 : Integrable fun x => heatKernel 0 S x * (F x - m) ^ 2 := by
      refine hgi.congr (Eventually.of_forall fun x => ?_)
      simp only [heatKernel]
    have h2 : Integrable fun x => heatKernel y (σ * S) x * (F x - m) ^ 2 := by
      refine (hgi0.const_mul C₁).mono' ((heatKernel_aestronglyMeasurable y (σ * S)).mul
        ((H.aestronglyMeasurable.sub aestronglyMeasurable_const).pow 2))
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _ _) (sq_nonneg _)),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hcomp x) (sq_nonneg _)
    have h1 : Integrable fun x => heatKernel y (σ * S) x * (F x - m) :=
      ((H.integrable_heatKernel_mul y hσS).sub ((integrable_heatKernel y hσS).const_mul m)).congr
        (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
    rw [← hFm y]
    refine (sq_integral_heatKernel_mul_le_421 hσS h1 h2).trans ?_
    calc ∫ x, heatKernel y (σ * S) x * (F x - m) ^ 2
        ≤ ∫ x, C₁ * (heatKernel 0 S x * (F x - m) ^ 2) :=
          integral_mono h2 (hgi0.const_mul C₁) fun x => by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hcomp x) (sq_nonneg _)
      _ = C₁ * ∫ x, heatKernel 0 S x * (F x - m) ^ 2 := integral_const_mul _ _
      _ ≤ Q := by
          rw [hQ]
          refine mul_le_mul_of_nonneg_left ?_ hC₁0.le
          refine le_of_eq_of_le ?_ hgb
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [heatKernel]
  -- `m² ≤ Q`: `m = -⨍_{B_{S/θ}} (Φ_{σS} ∗ F - m)`
  have hm2 : m ^ 2 ≤ Q := by
    set B : Set (Vec d) := ball 0 (S / θ) with hBdef
    have hB0 : volume B ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
    have hBt : volume B ≠ ⊤ := volume_ball_ne_top' 0 _
    have hfin : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hBt
    have hv : volume.real B ≠ 0 := (ENNReal.toReal_pos hB0 hBt).ne'
    have hc : Continuous (heatSmooth ((σ * S) ^ 2) F) :=
      (H.differentiable_heatSmooth (by positivity)).continuous
    have hi : IntegrableOn (heatSmooth ((σ * S) ^ 2) F) B :=
      memLp_one_iff_integrable.mp (memLp_ball_of_continuous_421 hc 0 _)
    have hmeq : m = -⨍ y in B, (heatSmooth ((σ * S) ^ 2) F y - m) := by
      rw [setAverage_eq, integral_sub hi (integrable_const m), setIntegral_const, smul_eq_mul,
        smul_eq_mul, mul_sub, ← smul_eq_mul (volume.real B)⁻¹, ← setAverage_eq, hmean]
      field_simp [hv]
      ring
    have hab : |⨍ y in B, (heatSmooth ((σ * S) ^ 2) F y - m)| ≤ Real.sqrt Q := by
      have hb : ∀ y ∈ B, |heatSmooth ((σ * S) ^ 2) F y - m| ≤ Real.sqrt Q := fun y hy =>
        Real.abs_le_sqrt (hpt y hy)
      rw [setAverage_eq, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 measureReal_nonneg)]
      calc (volume.real B)⁻¹ * |∫ y in B, (heatSmooth ((σ * S) ^ 2) F y - m)|
          ≤ (volume.real B)⁻¹ * (Real.sqrt Q * volume.real B) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 measureReal_nonneg)
            have := norm_setIntegral_le_of_norm_le_const (by simpa using hBt.lt_top)
              (fun y hy => (Real.norm_eq_abs _).le.trans (hb y hy))
            simpa [Real.norm_eq_abs, mul_comm] using this
        _ = Real.sqrt Q := by field_simp [hv]
    rw [hmeq, neg_sq, ← sq_abs]
    calc |⨍ y in B, (heatSmooth ((σ * S) ^ 2) F y - m)| ^ 2 ≤ Real.sqrt Q ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hab 2
      _ = Q := Real.sq_sqrt hQ0
  -- the growth
  have htS : S ≤ t * S := by nlinarith
  have htS0 : 0 < t * S := by positivity
  obtain ⟨hint, hbound⟩ := htel (t * S) htS
  have hFint : IntegrableOn (fun x => F x ^ 2) (ball 0 (t * S)) :=
    (H.memLp_ball _ htS0).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hFint (ae_of_all _ fun x => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpw : ∀ x, F x ^ 2 ≤ 2 * (F x - m) ^ 2 + 2 * m ^ 2 := fun x => by
    nlinarith [sq_nonneg (F x - 2 * m)]
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (t * S))) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 _)
  have hvol : volume.real (ball (0 : Vec d) (t * S)) = (t * S) ^ d * V₁ :=
    volume_real_ball_eq_pow_mul 0 htS0
  have hS2 : Real.sqrt (S ^ 2) ^ 2 ≤ (t * S) ^ 2 := by
    rw [Real.sqrt_sq hS.le]; exact pow_le_pow_left₀ hS.le htS 2
  calc ∫ x in ball 0 (t * S), F x ^ 2
      ≤ ∫ x in ball 0 (t * S), (2 * (F x - m) ^ 2 + 2 * m ^ 2) :=
        setIntegral_mono_on hFint
          (((hint.const_mul 2).add (integrable_const (2 * m ^ 2))).congr
            (ae_of_all _ fun x => rfl))
          (measurableSet_ball 0 _) fun x _ => hpw x
    _ = 2 * (∫ x in ball 0 (t * S), (F x - m) ^ 2) +
          2 * m ^ 2 * volume.real (ball (0 : Vec d) (t * S)) := by
        rw [integral_add (hint.const_mul 2) (integrable_const _), integral_const_mul,
          setIntegral_const, smul_eq_mul]
        ring
    _ ≤ 2 * ((D * K ^ 2) * (t * S) ^ (d + 2)) + 2 * Q * ((t * S) ^ d * V₁) := by
        rw [hvol]
        gcongr
    _ ≤ C * K ^ 2 * (t * S) ^ (d + 2) := by
        have hQle : Q ≤ C₁ * gG * D * K ^ 2 * (t * S) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ C₁ * gG * (D * K ^ 2))
          rw [hQ]
          calc C₁ * (gG * (D * K ^ 2) * Real.sqrt (S ^ 2) ^ 2)
              = C₁ * gG * (D * K ^ 2) * Real.sqrt (S ^ 2) ^ 2 := by ring
            _ ≤ C₁ * gG * (D * K ^ 2) * (t * S) ^ 2 := this
            _ = _ := by ring
        have hp : (t * S) ^ 2 * (t * S) ^ d = (t * S) ^ (d + 2) := by ring
        have hK2 : 0 ≤ K ^ 2 * (t * S) ^ (d + 2) := by positivity
        calc 2 * ((D * K ^ 2) * (t * S) ^ (d + 2)) + 2 * Q * ((t * S) ^ d * V₁)
            ≤ 2 * ((D * K ^ 2) * (t * S) ^ (d + 2)) +
                2 * (C₁ * gG * D * K ^ 2 * (t * S) ^ 2) * ((t * S) ^ d * V₁) := by
              gcongr
          _ = (2 * D + 2 * (C₁ * gG * D) * V₁) * (K ^ 2 * (t * S) ^ (d + 2)) := by
              rw [← hp]; ring
          _ ≤ C * (K ^ 2 * (t * S) ^ (d + 2)) :=
              mul_le_mul_of_nonneg_right (by rw [hCdef]; linarith) hK2
          _ = _ := by ring

/-! ## The objective `I` as a localized `lintegral` average (the form used in Step 3) -/

private theorem stronglyMeasurable_heatSmooth_ae_421 {t : ℝ} {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h volume) : StronglyMeasurable (heatSmooth t h) := by
  have e : heatSmooth t h = heatSmooth t (hh.mk h) := by
    funext x
    rw [heatSmooth_eq_integral_kernel_sub, heatSmooth_eq_integral_kernel_sub]
    exact integral_congr_ae (hh.ae_eq_mk.mono fun y hy => by simp only [hy])
  rw [e]
  exact stronglyMeasurable_heatSmooth hh.stronglyMeasurable_mk.measurable t

/-- `|Φ_r ∗ h| ≤ Φ_r(0) ‖h‖_{L¹}`. -/
private theorem abs_heatSmooth_sq_le_421 {r : ℝ} {h : Vec d → ℝ} (hh : Integrable h) (y : Vec d) :
    |heatSmooth (r ^ 2) h y| ≤ heatKernelPeak d r * ∫ x, |h x| := by
  rw [← integral_heatKernel_mul_eq_heatSmooth, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun x => abs_nonneg _) (hh.abs.const_mul _)
    (Eventually.of_forall fun x => ?_))
  show |heatKernel y r x * h x| ≤ heatKernelPeak d r * |h x|
  rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [heatKernel_eq]
  have hp : 0 ≤ heatKernelPeak d r := by
    unfold heatKernelPeak; exact Real.rpow_nonneg (by positivity) _
  have he : Real.exp (-(euclideanSq (x - y)) / (4 * r ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg (euclideanSq_nonneg_421 _) (by positivity))
  exact mul_le_of_le_one_right hp he

/-- **The objective `I` as a localized average** (for Step 3, which takes (4.94) in this form):
for `F` integrable on `B_T`,
`ofReal I[F] = |B_{S/θ}|⁻¹ ∫⁻_{B_{S/θ}} ofReal((Φ_{σS} ∗ (1_{B_T} F))²)`. -/
theorem ofReal_localizationObjective_eq {T S σ θ : ℝ} (hS : 0 < S) (hθ : 0 < θ) {F : Vec d → ℝ}
    (hF : IntegrableOn F (ball 0 T)) :
    ENNReal.ofReal (localizationObjective 0 T S σ θ F) =
      (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
        ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) ((ball 0 T).indicator F) y ^ 2) := by
  have hB0 : volume (ball (0 : Vec d) (S / θ)) ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hBt : volume (ball (0 : Vec d) (S / θ)) ≠ ⊤ := volume_ball_ne_top' 0 _
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (S / θ))) :=
    isFiniteMeasure_restrict.mpr hBt
  have heq : ∀ y, (∫ x in ball 0 T, heatKernel y (σ * S) x * F x) =
      heatSmooth ((σ * S) ^ 2) ((ball 0 T).indicator F) y := fun y => by
    rw [← integral_heatKernel_mul_eq_heatSmooth, ← integral_indicator (measurableSet_ball 0 T)]
    congr 1
    funext x
    by_cases hx : x ∈ ball (0 : Vec d) T <;> simp [hx]
  have hh : Integrable ((ball (0 : Vec d) T).indicator F) :=
    (integrable_indicator_iff (measurableSet_ball 0 T)).2 hF
  unfold localizationObjective
  simp_rw [heq]
  refine ofReal_setAverage_eq_421 hB0 hBt (fun y => sq_nonneg _) ?_
  set M : ℝ := heatKernelPeak d (σ * S) * ∫ x, |(ball (0 : Vec d) T).indicator F x| with hM
  refine memLp_one_iff_integrable.mp (MemLp.of_bound
    ((stronglyMeasurable_heatSmooth_ae_421 hh.aestronglyMeasurable).aestronglyMeasurable.pow 2)
    (M ^ 2) (Eventually.of_forall fun y => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_heatSmooth_sq_le_421 hh y) 2

/-- `Φ_{y,r} h` is integrable for `h` integrable (`Φ_{y,r} ≤ Φ_r(0)`). -/
private theorem integrable_heatKernel_mul_of_integrable_421 {μ : Measure (Vec d)} {h : Vec d → ℝ}
    (hh : Integrable h μ) (y : Vec d) (r : ℝ) : Integrable (fun x => heatKernel y r x * h x) μ := by
  refine (hh.abs.const_mul (heatKernelPeak d r)).mono'
    ((((continuous_euclideanHeatKernel (r ^ 2)).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable).mul hh.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  show |heatKernel y r x * h x| ≤ heatKernelPeak d r * |h x|
  rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [heatKernel_eq]
  have hp : 0 ≤ heatKernelPeak d r := by
    unfold heatKernelPeak; exact Real.rpow_nonneg (by positivity) _
  have he : Real.exp (-(euclideanSq (x - y)) / (4 * r ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    exact neg_nonpos.mpr (div_nonneg (euclideanSq_nonneg_421 _) (by positivity))
  exact mul_le_of_le_one_right hp he

/-- Minkowski's inequality for normalized `L²` averages. -/
private theorem sqrt_setAverage_sub_sq_le_421 {B : Set (Vec d)} (hv : 0 < volume.real B)
    {a b : Vec d → ℝ} (hma : MemLp a 2 (volume.restrict B)) (hmb : MemLp b 2 (volume.restrict B)) :
    Real.sqrt (⨍ y in B, (a y - b y) ^ 2) ≤
      Real.sqrt (⨍ y in B, a y ^ 2) + Real.sqrt (⨍ y in B, b y ^ 2) := by
  have hA : 0 ≤ ∫ y in B, a y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ y in B, b y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hP := abs_integral_mul_le_sqrt_mul_sqrt hma hmb
  have i1 : Integrable (fun y => a y ^ 2 - 2 * (a y * b y)) (volume.restrict B) :=
    hma.integrable_sq.sub ((hma.integrable_mul hmb).const_mul 2)
  have hexp : ∫ y in B, (a y - b y) ^ 2 =
      (∫ y in B, a y ^ 2) - 2 * (∫ y in B, a y * b y) + ∫ y in B, b y ^ 2 := by
    calc ∫ y in B, (a y - b y) ^ 2 = ∫ y in B, (a y ^ 2 - 2 * (a y * b y) + b y ^ 2) :=
          integral_congr_ae (ae_of_all _ fun y => by ring)
      _ = (∫ y in B, (a y ^ 2 - 2 * (a y * b y))) + ∫ y in B, b y ^ 2 :=
          integral_add i1 hmb.integrable_sq
      _ = _ := by
          rw [integral_sub (f := fun y => a y ^ 2) (g := fun y => 2 * (a y * b y))
            hma.integrable_sq ((hma.integrable_mul hmb).const_mul 2), integral_const_mul]
  simp only [setAverage_eq, smul_eq_mul]
  rw [Real.sqrt_mul (inv_nonneg.2 hv.le), Real.sqrt_mul (inv_nonneg.2 hv.le),
    Real.sqrt_mul (inv_nonneg.2 hv.le), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [hexp]
  have hsA := Real.sq_sqrt hA
  have hsB := Real.sq_sqrt hB
  have hn1 := Real.sqrt_nonneg (∫ y in B, a y ^ 2)
  have hn2 := Real.sqrt_nonneg (∫ y in B, b y ^ 2)
  have hle : (∫ y in B, a y ^ 2) - 2 * (∫ y in B, a y * b y) + ∫ y in B, b y ^ 2 ≤
      (Real.sqrt (∫ y in B, a y ^ 2) + Real.sqrt (∫ y in B, b y ^ 2)) ^ 2 := by
    have h1 := (abs_le.mp hP).1
    nlinarith
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))

/-- **The triangle inequality for `I^{1/2}`** (used for (4.94) from (4.95) and (4.97)):
`I[f - g]^{1/2} ≤ I[f]^{1/2} + I[g]^{1/2}` for `f, g` integrable on `B_T`. -/
theorem sqrt_localizationObjective_sub_le {T S σ θ : ℝ} (hS : 0 < S) (hθ : 0 < θ)
    {f g : Vec d → ℝ} (hf : IntegrableOn f (ball 0 T)) (hg : IntegrableOn g (ball 0 T)) :
    Real.sqrt (localizationObjective 0 T S σ θ fun x => f x - g x) ≤
      Real.sqrt (localizationObjective 0 T S σ θ f) +
        Real.sqrt (localizationObjective 0 T S σ θ g) := by
  have hB0 : volume (ball (0 : Vec d) (S / θ)) ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hBt : volume (ball (0 : Vec d) (S / θ)) ≠ ⊤ := volume_ball_ne_top' 0 _
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (S / θ))) :=
    isFiniteMeasure_restrict.mpr hBt
  have hv : 0 < volume.real (ball (0 : Vec d) (S / θ)) := ENNReal.toReal_pos hB0 hBt
  have hL : ∀ (h : Vec d → ℝ), IntegrableOn h (ball 0 T) →
      MemLp (fun y => ∫ x in ball 0 T, heatKernel y (σ * S) x * h x) 2
        (volume.restrict (ball 0 (S / θ))) := by
    intro h hh
    have hhi : Integrable ((ball (0 : Vec d) T).indicator h) :=
      (integrable_indicator_iff (measurableSet_ball 0 T)).2 hh
    have heq : (fun y => ∫ x in ball 0 T, heatKernel y (σ * S) x * h x) =
        heatSmooth ((σ * S) ^ 2) ((ball 0 T).indicator h) := funext fun y => by
      rw [← integral_heatKernel_mul_eq_heatSmooth, ← integral_indicator (measurableSet_ball 0 T)]
      congr 1
      funext x
      by_cases hx : x ∈ ball (0 : Vec d) T <;> simp [hx]
    rw [heq]
    exact MemLp.of_bound
      (stronglyMeasurable_heatSmooth_ae_421 hhi.aestronglyMeasurable).aestronglyMeasurable
      _ (Eventually.of_forall fun y => (Real.norm_eq_abs _).le.trans
        (abs_heatSmooth_sq_le_421 hhi y))
  have hab : ∀ y, (∫ x in ball 0 T, heatKernel y (σ * S) x * (f x - g x)) =
      (∫ x in ball 0 T, heatKernel y (σ * S) x * f x) -
        ∫ x in ball 0 T, heatKernel y (σ * S) x * g x := fun y => by
    simp only [mul_sub]
    exact integral_sub (integrable_heatKernel_mul_of_integrable_421 hf y _)
      (integrable_heatKernel_mul_of_integrable_421 hg y _)
  unfold localizationObjective
  simp_rw [hab]
  exact sqrt_setAverage_sub_sq_le_421
    (a := fun y => ∫ x in ball 0 T, heatKernel y (σ * S) x * f x)
    (b := fun y => ∫ x in ball 0 T, heatKernel y (σ * S) x * g x) hv (hL f hf) (hL g hg)

end QSH
