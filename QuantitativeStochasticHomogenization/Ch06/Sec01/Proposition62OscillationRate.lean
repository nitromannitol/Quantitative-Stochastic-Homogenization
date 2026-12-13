import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62HeatHessianRate
import QuantitativeStochasticHomogenization.Ch03.Sec04.Proposition321Printed3
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxSmoothing
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxPairingRadius
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxWindowInputs
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaLocal
import QuantitativeStochasticHomogenization.Ch03.Sec04.MeasurableRepresentative
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Proposition 6.2, (6.13): the heat averages of the flux-corrector gradient at the rate `β(d − s)`

Armstrong, Kuusi and Mourrat, Proposition 6.2, (6.13) (AKM 15618-15620): "The bound (6.13) is
proved by the same argument as Lemma 6.1, except that instead of appealing to Theorem 4.24 we
instead use the corrector bounds in Proposition 3.21." This file carries out the analogue of
Lemma 6.1, Step 3 (AKM 15552-15560, the semigroup property and the integration in time) with
the heat Hessian bound of Proposition 3.21 (`heatHessian_correctedFlux_rate_of_gaussianRate`) in
place of (6.11), at the rate `β(d − s)` of the printed proof of Proposition 3.21
(`proposition_3_21_printed_rate`, the exponent `β(d − τ)` of Lemma 3.17 through Lemma 3.22):

`|(∇S_{e,ij} ∗ Φ(r²))(x)| ≤ C r^{−β(d−s)}` for `r ≥ X`, `|x| ≤ r`, with `X = O_s(C)`.

Filled gap: (approved lc-coord2 9 Dec 19:56Z). The print gives the time integral of Lemma 6.1,
Step 3 for (6.9) and leaves its analogue for (6.13) to the reader. The representation
`(∇S_{ij} ∗ Φ(r²))_ℓ = ∫_0^∞ [∂_i∂_ℓΦ(t + r²) ∗ g_j − ∂_j∂_ℓΦ(t + r²) ∗ g_i] dt` is
`heatConv_fluxGradient_eq_shifted_integral` with the inputs of Lemma 6.1
(`exists_corrector_flux_pairing_radius`, `exists_corrector_flux_window_bounds`); the constant of
the centred flux and the choice of the coefficient representative drop out of the heat Hessian;
`∫_0^∞ (t + r²)^{−1−μ/2} dt = (2/μ) r^{−μ}` (`integral_Ioi_add_rpow`).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `∫_0^∞ (t + m)^a dt = −m^{a+1}/(a + 1)` for `a < −1`, `m > 0`. -/
theorem integral_Ioi_add_rpow {a m : ℝ} (ha : a < -1) (hm : 0 < m) :
    ∫ t in Ioi (0 : ℝ), (t + m) ^ a = -m ^ (a + 1) / (a + 1) := by
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t => (t + m) ^ (a + 1) / (a + 1)) ((x + m) ^ a) x := by
    intro x hx
    convert! (((hasDerivAt_id _).add_const _).rpow_const _).div_const _ using 1
    · simp [show a + 1 ≠ 0 by linarith]
    left; linarith [mem_Ici.mp hx, id_eq x]
  have ht : Tendsto (fun t => ((t + m) ^ (a + 1)) / (a + 1)) atTop (𝓝 (0 / (a + 1))) := by
    rw [← neg_neg (a + 1)]
    exact (tendsto_rpow_neg_atTop (by linarith)).comp
      (tendsto_atTop_add_const_right _ m tendsto_id) |>.div_const _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrableOn_add_rpow_Ioi_of_lt ha (by linarith)) ht, zero_add]
  ring

/-- **The integration in time of Lemma 6.1, Step 3**: a rate `|F(t)| ≤ C (t + r²)^{−1−μ/2}`
integrates to `|∫_0^∞ F| ≤ (2C/μ) r^{−μ}`. -/
theorem abs_integral_Ioi_le_of_rate {F : ℝ → ℝ} {C μ r : ℝ} (hμ : 0 < μ)
    (hr : 0 < r) (hF : ∀ t, 0 < t → |F t| ≤ C * (t + r ^ 2) ^ (-(1 + μ / 2))) :
    |∫ t in Ioi 0, F t| ≤ 2 * C / μ * r ^ (-μ) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hint : IntegrableOn (fun t : ℝ => C * (t + r ^ 2) ^ (-(1 + μ / 2))) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)).const_mul C
  have h1 : |∫ t in Ioi 0, F t| ≤ ∫ t in Ioi 0, C * (t + r ^ 2) ^ (-(1 + μ / 2)) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    exact hF t ht
  refine h1.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_Ioi_add_rpow (by linarith) hr2]
  have hp : (r ^ 2) ^ (-(1 + μ / 2) + 1) = r ^ (-μ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  rw [hp, show -(1 + μ / 2) + 1 = -(μ / 2) by ring]
  field_simp

/-- The heat Hessian of the centred representative flux of Lemma 6.1 is the heat Hessian of the
flux `a(e + ∇φ_e)` of the corrected field: the constant drops out, and the representative agrees
with the coefficient almost everywhere. -/
theorem heatHessianConv_centredRepresentativeFlux_eq {K : ℝ} {P : Measure (CoefficientField d K)}
    (H : HomogenizationData P) (e : Vec d) (a : CoefficientField d K) (cv : Vec d)
    {t : ℝ} (ht : 0 < t) (b l k : Fin d) (x : Vec d)
    (hint : Integrable (fun y => coordinateDerivative l (coordinateDerivative b
      (euclideanHeatKernel t)) (x - y) *
        ((coefficientRepresentative a y).mulVec (e + (H.linearize.corrector e).grad a y) - cv) k)) :
    heatHessianConv t b l (fun y =>
        ((coefficientRepresentative a y).mulVec (e + (H.linearize.corrector e).grad a y) -
          cv) k) x =
      heatHessianConv t b l (fun y => ((a y).mulVec (correctedField H a e y)) k) x := by
  rw [← heatHessianConv_add_const ht b l x hint (cv k)]
  unfold heatHessianConv
  refine integral_congr_ae ?_
  filter_upwards [coefficientRepresentative_ae_eq a] with y hy
  rw [Pi.sub_apply, sub_add_cancel, hy, H.add_linearize_grad]

/-- **Step (b) of (6.13) at the points `1 + |x| ≤ 2r⁴`**, from Proposition 3.21 at the exponent
`σ` (constant `Cr σ`, rate `c(d − σ)`): for `0 < s < σ < d`, above a scale `X' = O_s(C)`, the
heat averages at scale `r` of the gradient of every flux corrector decay like `r^{−μ}`,
`μ = min(c(d − σ), 1)`, at every point `x` with `1 + |x| ≤ 2r⁴`. Filled gap (fill (2), rw09d (2)):
the same lattice union bound at the points `1 + |x| ≤ (√t)^{2A}`, `A = 2`
(`heatHessian_correctedFlux_rate_of_gaussianRate_of_growth`), and the time integral of Lemma 6.1,
Step 3 (`abs_integral_Ioi_le_of_rate`). -/
theorem exists_fluxCorrector_heatGradient_rate_far (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K)
    {c : ℝ} (hc : 0 < c) {Cr : ℝ → ℝ} (hCr : ∀ τ : ℝ, 0 < τ → τ < d → 0 < Cr τ) :
    ∃ C Cs : ℝ → ℝ → ℝ, (∀ s σ : ℝ, 0 < s → s < σ → σ < d → 0 < C s σ ∧ 0 < Cs s σ) ∧
      ∀ P : Measure (CoefficientField d K), LawHypotheses P → ∀ H : HomogenizationData P,
        (∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P H τ (Cr τ) (c * ((d : ℝ) - τ))) →
        ∀ s σ : ℝ, 0 < s → s < σ → σ < d → ∃ X : CoefficientField d K → ℝ,
          OsBound P X s (Cs s σ) ∧ (∀ᵐ a ∂P, 1 ≤ X a) ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ S : FluxCorrector (H.linearize.corrector e),
            ∀ᵐ a ∂P, ∀ (i j l : Fin d) (r : ℝ) (x : Vec d), X a ≤ r →
              1 + euclideanNorm x ≤ 2 * r ^ 4 →
              |heatConv (r ^ 2) (fun y => S.grad a i j y l) x| ≤
                C s σ * r ^ (-min (c * ((d : ℝ) - σ)) 1) := by
  obtain ⟨κ, A, Cab, T, hκ, hA, hCab, -, hpair⟩ := exists_corrector_flux_pairing_radius d hd K hK
  obtain ⟨εw, Cw, Kg, -, -, -, hwindow⟩ := exists_corrector_flux_window_bounds d hd K hK
  have hfix : ∀ s σ : ℝ, 0 < s → s < σ → σ < d → ∃ C' μ Cs' : ℝ, 0 < C' ∧ 0 < μ ∧
      μ = min (c * ((d : ℝ) - σ)) 1 ∧ 0 < Cs' ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P → ∀ S : HomogenizationData P,
        GaussianCorrectorRate P S σ (Cr σ) (c * ((d : ℝ) - σ)) →
        ∃ X : CoefficientField d K → ℝ, OsBound P X s Cs' ∧ ∀ᵐ a ∂P, 1 ≤ X a ∧
          ∀ e : Vec d, euclideanNorm e ≤ 1 → ∀ (i j k : Fin d) (t : ℝ) (x : Vec d),
            X a ≤ Real.sqrt t → 1 + euclideanNorm x ≤ 2 * Real.sqrt t ^ (2 * (2 : ℝ)) →
              |heatHessianConv t i j (fun y => ((a y).mulVec (correctedField S a e y)) k) x| ≤
                C' * t ^ (-(1 + μ / 2)) := by
    intro s σ hs hsσ hσd
    exact heatHessian_correctedFlux_rate_of_gaussianRate_of_growth (A := 2) hd hK
      (hCr σ (by linarith) hσd) (mul_pos hc (by linarith)) hs hsσ (by norm_num)
  choose! C' μ Cs' hC' hμ hμeq hCs' hmain using hfix
  refine ⟨fun s σ => 4 * C' s σ / μ s σ, Cs', fun s σ hs hsσ hσd =>
    ⟨by have := hC' s σ hs hsσ hσd; have := hμ s σ hs hsσ hσd; positivity,
      hCs' s σ hs hsσ hσd⟩, ?_⟩
  intro P hP H hH s σ hs hsσ hσd
  obtain ⟨X, hXos, hX⟩ := hmain s σ hs hsσ hσd P hP H (hH σ (by linarith) hσd)
  have hμs := hμ s σ hs hsσ hσd
  rw [← hμeq s σ hs hsσ hσd]
  refine ⟨X, hXos, hX.mono fun a ha => ha.1, ?_⟩
  intro e he S
  obtain ⟨R, -, hR1, -, hpe⟩ := hpair P hP
  obtain ⟨cv, hcv, hpa⟩ := hpe e he (H.linearize.corrector e) S
  obtain ⟨Y, -, hw⟩ := hwindow P hP
  filter_upwards [hpa, hw e he (H.linearize.corrector e), hX] with a ha hwa hXa
  intro i j l r x hr hx
  have hr1 : 1 ≤ r := hXa.1.trans hr
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hU : 0 ≤ K * (1 + Y a) + Cab := by
    have := hwa.1
    positivity
  have hleft := heatConv_fluxGradient_eq_shifted_integral ha.2.2 ha.2.1 hU (hR1 a) hA hκ
    (fun k ρ hρ => (hwa.2 Cab hCab cv hcv k).1 ρ hρ) ha.1 hr2 x i j l
  have he1 : euclideanNorm e ≤ 1 := he.le
  have hterm : ∀ b k : Fin d, |∫ t in Ioi 0, heatHessianConv (t + r ^ 2) b l
      (fun y => ((coefficientRepresentative a y).mulVec
        (e + (H.linearize.corrector e).grad a y) - cv) k) x| ≤
        2 * C' s σ / μ s σ * r ^ (-μ s σ) := by
    intro b k
    refine abs_integral_Ioi_le_of_rate hμs hr0 fun t ht => ?_
    have htr : 0 < t + r ^ 2 := by positivity
    have hsq : r ≤ Real.sqrt (t + r ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have hfar : 1 + euclideanNorm x ≤ 2 * Real.sqrt (t + r ^ 2) ^ (2 * (2 : ℝ)) := by
      rw [show (2 : ℝ) * 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have := pow_le_pow_left₀ hr0.le hsq 4
      linarith
    rw [heatHessianConv_centredRepresentativeFlux_eq H e a cv htr b l k x
      ((ha.2.1.moments k).integrable_heatHessian_mul htr b l (ha.2.1.measurable k) x)]
    exact hXa.2 e he1 b l k (t + r ^ 2) x (hr.trans hsq) hfar
  rw [hleft.2]
  calc |(∫ t in Ioi 0, heatHessianConv (t + r ^ 2) i l
          (fun y => ((coefficientRepresentative a y).mulVec
            (e + (H.linearize.corrector e).grad a y) - cv) j) x) -
        ∫ t in Ioi 0, heatHessianConv (t + r ^ 2) j l
          (fun y => ((coefficientRepresentative a y).mulVec
            (e + (H.linearize.corrector e).grad a y) - cv) i) x|
      ≤ 2 * C' s σ / μ s σ * r ^ (-μ s σ) + 2 * C' s σ / μ s σ * r ^ (-μ s σ) :=
        (abs_sub _ _).trans (add_le_add (hterm i j) (hterm j i))
    _ = 4 * C' s σ / μ s σ * r ^ (-μ s σ) := by ring

/-- **Step (b) of (6.13)**, the analogue of (6.9) at the rate of Proposition 3.21: for every
`s ∈ (0, d)`, above a scale `X = O_s(C)`, the heat averages at scale `r` of the gradient of every
flux corrector of the linearized homogenization data decay like `r^{−β(d−s)}` at every point of
`B_r`. Filled gap: (approved lc-coord2 9 Dec 19:56Z); see the module docstring. It is the case
`σ = (s + d)/2` of `exists_fluxCorrector_heatGradient_rate_far`, with `β = min(c/2, 1/d)`. -/
theorem exists_fluxCorrector_heatGradient_rate (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ β : ℝ, 0 < β ∧ ∃ C Cs : ℝ → ℝ, (∀ s : ℝ, 0 < s → s < d → 0 < C s ∧ 0 < Cs s) ∧
      ∀ P : Measure (CoefficientField d K), LawHypotheses P → ∃ H : HomogenizationData P,
        ∀ s : ℝ, 0 < s → s < d → ∃ X : CoefficientField d K → ℝ, OsBound P X s (Cs s) ∧
          (∀ᵐ a ∂P, 1 ≤ X a) ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ S : FluxCorrector (H.linearize.corrector e),
            ∀ᵐ a ∂P, ∀ (i j l : Fin d) (r : ℝ) (x : Vec d), X a ≤ r → euclideanNorm x ≤ r →
              |heatConv (r ^ 2) (fun y => S.grad a i j y l) x| ≤
                C s * r ^ (-(β * ((d : ℝ) - s))) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨c, hc, Cr, hCr, hrate⟩ := proposition_3_21_printed_rate d hd K hK
  obtain ⟨C, Cs, hCpos, hfar⟩ := exists_fluxCorrector_heatGradient_rate_far d hd K hK hc hCr
  set β : ℝ := min (c / 2) (1 / (d : ℝ)) with hβ
  have hβ0 : 0 < β := lt_min (by positivity) (by positivity)
  refine ⟨β, hβ0, fun s => C s ((s + d) / 2), fun s => Cs s ((s + d) / 2),
    fun s hs hsd => hCpos s ((s + d) / 2) hs (by linarith) (by linarith), ?_⟩
  intro P hP
  obtain ⟨H, hH⟩ := hrate P hP
  refine ⟨H, fun s hs hsd => ?_⟩
  obtain ⟨X, hXos, hX1, hX⟩ := hfar P hP H hH s ((s + d) / 2) hs (by linarith) (by linarith)
  have hC0 := (hCpos s ((s + d) / 2) hs (by linarith) (by linarith)).1
  -- the rate `min(c(d − s)/2, 1)` dominates `β(d − s)`
  have hβμ : β * ((d : ℝ) - s) ≤ min (c * ((d : ℝ) - (s + d) / 2)) 1 := by
    refine le_min ?_ ?_
    · have h1 : β ≤ c / 2 := min_le_left _ _
      have h2 : c * ((d : ℝ) - (s + d) / 2) = c / 2 * ((d : ℝ) - s) := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    · have h1 : β ≤ 1 / (d : ℝ) := min_le_right _ _
      calc β * ((d : ℝ) - s) ≤ 1 / (d : ℝ) * (d : ℝ) :=
            mul_le_mul h1 (by linarith) (by linarith) (by positivity)
        _ = 1 := by field_simp
  refine ⟨X, hXos, hX1, fun e he S => ?_⟩
  filter_upwards [hX e he S, hX1] with a ha ha1
  intro i j l r x hr hx
  have hr1 : 1 ≤ r := ha1.trans hr
  have h4 : 1 + euclideanNorm x ≤ 2 * r ^ 4 := by
    have : r ≤ r ^ 4 := by
      calc r = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ 4 := pow_le_pow_right₀ hr1 (by norm_num)
    linarith
  refine (ha i j l r x hr h4).trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
  exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)

end QSH

end
