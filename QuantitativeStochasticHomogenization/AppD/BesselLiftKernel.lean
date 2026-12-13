import QuantitativeStochasticHomogenization.AppD.BesselLiftPairing
import QuantitativeStochasticHomogenization.AppD.HeatEnergyIdentity
import QuantitativeStochasticHomogenization.AppD.HeatTaylorPairing
import QuantitativeStochasticHomogenization.AppD.LaplacianExpansion
import QuantitativeStochasticHomogenization.AppD.LiftingTaylorKernel

/-!
# Appendix D, the corrected (D.25): the Bessel kernel and `(1 - Δ)^{-M}`

Part of the filled gap bsl (ERRATUM E-D.25, `besselLift_statement`), piece B3 (step R3 of the
route). For `M ≥ 1`:

* `besselSmooth M ψ x = ((M-1)!)⁻¹ ∫_0^∞ t^{M-1} e^{-t} (Φ(t, ·) ∗ ψ)(x) dt`, the operator
  `(1 - Δ)^{-M}` on tests;
* `besselBinomial M g = ∑_{j ≤ M} (M choose j) (-1)^j Δ^j g = (1 - Δ)^M g`, the operator of the
  statement;
* `besselSmooth_besselBinomial`: `(1 - Δ)^{-M} (1 - Δ)^M g = g` for `g ∈ C_c^∞`, by one integration
  by parts in `t` (`integral_Ioi_pow_mul_exp_sub_deriv`) and induction on `M`;
* `besselKernel M = ((M-1)!)⁻¹ ∫_0^∞ t^{M-1} e^{-t} Φ(t, ·) dt ∈ L¹` and
  `besselKernel M ∗ ψ = besselSmooth M ψ` (`kconv_besselKernel_eq`); the convolution is smooth and
  commutes with derivatives (main's general `contDiff_kconv`, `foldr_coordinateDerivative_kconv`
  with `(integrable_besselKernel M).locallyIntegrable`), and all its
  derivatives are in `L^q` (`memLp_foldr_kconv_besselKernel`).
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Nat

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## One-dimensional facts -/

/-- `t^k e^{-t}` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-t)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (k : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast]
  ring

/-- `t^k e^{-t} χ(t)` is integrable on `(0, ∞)` for `χ` bounded and continuous there. -/
theorem integrableOn_pow_mul_exp_neg_mul {k : ℕ} {χ : ℝ → ℝ} {K : ℝ}
    (hc : ContinuousOn χ (Ioi 0)) (hb : ∀ t, 0 < t → |χ t| ≤ K) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-t) * χ t) (Ioi 0) := by
  refine ((integrableOn_pow_mul_exp_neg k).const_mul K).mono'
    (((continuous_pow k).mul (Real.continuous_exp.comp continuous_neg)).continuousOn.mul
      hc |>.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left (hb t ht) (by positivity : (0 : ℝ) ≤ t ^ k * Real.exp (-t))
  linarith

/-- **The integration by parts in `t`**: for `χ` differentiable on `(0, ∞)` with derivative `χ'`
continuous there, `|χ|, |χ'| ≤ K` there and `t^M e^{-t} χ(t) → a` as `t → 0⁺`,
`∫_0^∞ t^M e^{-t} (χ - χ') = M ∫_0^∞ t^{M-1} e^{-t} χ + a`. -/
theorem integral_Ioi_pow_mul_exp_sub_deriv {M : ℕ} {χ χ' : ℝ → ℝ} {K a : ℝ}
    (hd : ∀ t, 0 < t → HasDerivAt χ (χ' t) t) (hc' : ContinuousOn χ' (Ioi 0))
    (hb : ∀ t, 0 < t → |χ t| ≤ K) (hb' : ∀ t, 0 < t → |χ' t| ≤ K)
    (h0 : Tendsto (fun t => t ^ M * Real.exp (-t) * χ t) (𝓝[>] 0) (𝓝 a)) :
    ∫ t in Ioi (0 : ℝ), t ^ M * Real.exp (-t) * (χ t - χ' t) =
      (M : ℝ) * (∫ t in Ioi (0 : ℝ), t ^ (M - 1) * Real.exp (-t) * χ t) + a := by
  have hc : ContinuousOn χ (Ioi 0) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  set P : ℝ → ℝ := fun t => t ^ M * Real.exp (-t) * χ t with hP
  set f : ℝ → ℝ := fun t => if 0 < t then P t else a with hf
  set f' : ℝ → ℝ := fun t => (M : ℝ) * (t ^ (M - 1) * Real.exp (-t) * χ t) -
    t ^ M * Real.exp (-t) * (χ t - χ' t) with hf'
  have hfP : ∀ t, 0 < t → f =ᶠ[𝓝 t] P := fun t ht => by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hs' : 0 < s := hs
    simp only [hf, hs', ↓reduceIte]
  have hPd : ∀ t, 0 < t → HasDerivAt P (f' t) t := fun t ht => by
    have h1 := ((hasDerivAt_pow M t).mul (hasDerivAt_neg t).exp).mul (hd t ht)
    convert h1 using 1
    simp only [hf', Pi.mul_apply, mul_neg, mul_one]
    ring
  have hI1 := integrableOn_pow_mul_exp_neg_mul (k := M - 1) hc hb
  have hI2 : IntegrableOn (fun t => t ^ M * Real.exp (-t) * (χ t - χ' t)) (Ioi 0) :=
    integrableOn_pow_mul_exp_neg_mul (K := K + K) (hc.sub hc') fun t ht =>
      (abs_sub _ _).trans (add_le_add (hb t ht) (hb' t ht))
  have hmain := integral_Ioi_of_hasDerivAt_of_tendsto (f := f) (f' := f') (m := 0)
    (by
      rw [← continuousWithinAt_Ioi_iff_Ici]
      have hf0 : f 0 = a := by simp [hf]
      rw [ContinuousWithinAt, hf0]
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s := hs
      simp only [hf, hP, hs', ↓reduceIte])
    (fun t ht => (hPd t ht).congr_of_eventuallyEq (hfP t ht))
    ((hI1.const_mul _).sub hI2)
    (by
      have hlim : Tendsto P atTop (𝓝 0) := by
        have hK := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M).const_mul K
        rw [mul_zero] at hK
        refine squeeze_zero_norm' ?_ hK
        filter_upwards [eventually_gt_atTop 0] with t ht
        rw [Real.norm_eq_abs, hP, abs_mul, abs_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_left (hb t ht)
          (by positivity : (0 : ℝ) ≤ t ^ M * Real.exp (-t))
        linarith
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [hf, ht, ↓reduceIte])
  have hf0 : f 0 = a := by simp [hf]
  have e : ∫ t in Ioi (0 : ℝ), f' t = (M : ℝ) * (∫ t in Ioi (0 : ℝ), t ^ (M - 1) * Real.exp (-t) *
      χ t) - ∫ t in Ioi (0 : ℝ), t ^ M * Real.exp (-t) * (χ t - χ' t) := by
    rw [← integral_const_mul, ← integral_sub (hI1.const_mul _) hI2]
  rw [hf0, zero_sub, e] at hmain
  have key : ∀ u v w : ℝ, u - v = -w → v = u + w := fun u v w h => by linarith
  exact key _ _ _ hmain

/-- **The binomial recurrence**:
`∑_{j ≤ M+1} (M+1 choose j) (-1)^j a_j = ∑_{j ≤ M} (M choose j) (-1)^j (a_j - a_{j+1})`. -/
theorem sum_choose_succ_neg_one_pow (M : ℕ) (a : ℕ → ℝ) :
    ∑ j ∈ Finset.range (M + 2), ((M + 1).choose j : ℝ) * (-1) ^ j * a j =
      ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * (-1) ^ j * (a j - a (j + 1)) := by
  have h3 : ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * (-1) ^ (j + 1) * a (j + 1) =
      -∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * (-1) ^ j * a (j + 1) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_range_succ']
  simp_rw [Nat.choose_succ_succ', Nat.cast_add, add_mul]
  rw [Finset.sum_add_distrib]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ' (fun j => (M.choose j : ℝ) * (-1) ^ j * a j),
    Finset.sum_range_succ (fun j => (M.choose (j + 1) : ℝ) * (-1) ^ (j + 1) * a (j + 1)),
    Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, add_zero, h3]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero]
  ring

/-! ## `(1 - Δ)^{-M} (1 - Δ)^M = 1` on tests -/

/-- `((M-1)!)⁻¹ ∫_0^∞ t^{M-1} e^{-t} (Φ(t) ∗ ψ)(x) dt`, which is `(1 - Δ)^{-M} ψ (x)` for `M ≥ 1`
(on tests, as the left inverse of `besselBinomial M`, `besselSmooth_besselBinomial`). -/
def besselSmooth (M : ℕ) (ψ : Vec d → ℝ) (x : Vec d) : ℝ :=
  ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (M - 1) * Real.exp (-t) * heatSmooth t ψ x

/-- `(1 - Δ)^M g = ∑_{j ≤ M} (M choose j) (-1)^j Δ^j g`, the operator of the statement. -/
def besselBinomial (M : ℕ) (g : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * (-1) ^ j * iterLaplacian j g x

/-- `Φ(t) ∗ (c ψ) = c (Φ(t) ∗ ψ)`. -/
theorem heatSmooth_const_mul {t : ℝ} (c : ℝ) (ψ : Vec d → ℝ) (x : Vec d) :
    heatSmooth t (fun y => c * ψ y) x = c * heatSmooth t ψ x := by
  simp only [heatSmooth_eq_integral, ← integral_const_mul]
  congr 1
  funext y
  ring

/-- **`(1 - Δ)^{-M} (1 - Δ)^M g = g`** for `M ≥ 1` and `g ∈ C_c^∞`. -/
theorem besselSmooth_besselBinomial {M : ℕ} (hM : 1 ≤ M) {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hcg : HasCompactSupport g) (x : Vec d) :
    besselSmooth M (besselBinomial M g) x = g x := by
  set ρ : ℕ → ℝ → ℝ := fun j t => heatSmooth t (iterLaplacian j g) x with hρ
  have hsm := iterLaplacian_smooth hg hcg
  have hρd : ∀ j t, 0 < t → HasDerivAt (ρ j) (ρ (j + 1) t) t := fun j t ht => by
    have h := hasDerivAt_heatSmooth ht (hsm j).1 (hsm j).2 x
    simpa only [hρ, iterLaplacian, Function.iterate_succ_apply'] using h
  have hρb : ∀ j, ∃ K, ∀ t, 0 < t → |ρ j t| ≤ K := fun j => by
    obtain ⟨K, hK⟩ := (hsm j).1.continuous.bounded_above_of_compact_support (hsm j).2
    exact ⟨K, fun t ht => abs_heatSmooth_le_of_abs_le ht (fun z => by
      rw [← Real.norm_eq_abs]; exact hK z) x⟩
  have hρc : ∀ j, ContinuousOn (ρ j) (Ioi 0) := fun j t ht =>
    (hρd j t ht).continuousAt.continuousWithinAt
  -- `χ_M(t) = Φ(t) ∗ (1 - Δ)^M g (x)` and `χ_M' `
  set χ : ℕ → ℕ → ℝ → ℝ := fun M s t =>
    ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * (-1) ^ j * ρ (j + s) t with hχ
  have hχd : ∀ N s t, 0 < t → HasDerivAt (χ N s) (χ N (s + 1) t) t := fun N s t ht => by
    simp only [hχ]
    have := HasDerivAt.fun_sum (u := Finset.range (N + 1)) fun j _ =>
      (hρd (j + s) t ht).const_mul ((N.choose j : ℝ) * (-1) ^ j)
    convert this using 2 with j
  have hχb : ∀ N s, ∃ K, ∀ t, 0 < t → |χ N s t| ≤ K := fun N s => by
    choose K hK using hρb
    refine ⟨∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * |K (j + s)|, fun t ht => ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ((hK _ t ht).trans (le_abs_self _)) (Nat.cast_nonneg _)
  have hχc : ∀ N s, ContinuousOn (χ N s) (Ioi 0) := fun N s t ht =>
    (hχd N s t ht).continuousAt.continuousWithinAt
  have hrec : ∀ N t, χ (N + 1) 0 t = χ N 0 t - χ N 1 t := fun N t => by
    simp only [hχ, add_zero]
    rw [sum_choose_succ_neg_one_pow N (fun j => ρ j t)]
    simp only [mul_sub, Finset.sum_sub_distrib]
  -- the induction
  have hind : ∀ N, 1 ≤ N → ((N - 1)! : ℝ)⁻¹ *
      ∫ t in Ioi (0 : ℝ), t ^ (N - 1) * Real.exp (-t) * χ N 0 t = g x := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      obtain ⟨K₀, hK₀⟩ := hχb 0 0
      obtain ⟨K₁, hK₁⟩ := hχb 0 1
      have h0 : Tendsto (fun t => t ^ 0 * Real.exp (-t) * χ 0 0 t) (𝓝[>] 0) (𝓝 (g x)) := by
        have hlim := tendsto_heatSmooth_zero hg.continuous hcg x
        have he : Tendsto (fun t : ℝ => t ^ 0 * Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
          have : Continuous fun t : ℝ => t ^ 0 * Real.exp (-t) := by fun_prop
          simpa using this.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)
        have := he.mul hlim
        rw [one_mul] at this
        refine this.congr' (Eventually.of_forall fun t => ?_)
        simp [hχ, hρ, iterLaplacian]
      have h := integral_Ioi_pow_mul_exp_sub_deriv (M := 0) (K := max K₀ K₁) (a := g x)
        (fun t ht => hχd 0 0 t ht) (hχc 0 1)
        (fun t ht => (hK₀ t ht).trans (le_max_left _ _))
        (fun t ht => (hK₁ t ht).trans (le_max_right _ _)) h0
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
      calc _ = ∫ t in Ioi (0 : ℝ), t ^ 0 * Real.exp (-t) * (χ 0 0 t - χ 0 1 t) :=
            setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [hrec 0 t]
        _ = g x := by rw [h]; simp
    | succ N hN ih =>
      obtain ⟨K₀, hK₀⟩ := hχb N 0
      obtain ⟨K₁, hK₁⟩ := hχb N 1
      have h0 : Tendsto (fun t => t ^ N * Real.exp (-t) * χ N 0 t) (𝓝[>] 0) (𝓝 0) := by
        have he : Tendsto (fun t : ℝ => t ^ N * Real.exp (-t)) (𝓝[>] 0) (𝓝 0) := by
          have : Continuous fun t : ℝ => t ^ N * Real.exp (-t) := by fun_prop
          have h1 := this.continuousWithinAt.tendsto (x := 0) (s := Ioi 0)
          simpa [zero_pow (by omega : N ≠ 0)] using h1
        have hK := he.mul_const K₀
        rw [zero_mul] at hK
        refine squeeze_zero_norm' ?_ hK
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : 0 < t := ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hK₀ t ht) (by positivity)
      have h := integral_Ioi_pow_mul_exp_sub_deriv (M := N) (K := max K₀ K₁) (a := 0)
        (fun t ht => hχd N 0 t ht) (hχc N 1)
        (fun t ht => (hK₀ t ht).trans (le_max_left _ _))
        (fun t ht => (hK₁ t ht).trans (le_max_right _ _)) h0
      simp only [add_zero, zero_add] at h
      have hint : ∫ t in Ioi (0 : ℝ), t ^ (N + 1 - 1) * Real.exp (-t) * χ (N + 1) 0 t =
          ∫ t in Ioi (0 : ℝ), t ^ N * Real.exp (-t) * (χ N 0 t - χ N 1 t) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        simp only [hrec N t, Nat.add_sub_cancel]
      rw [hint, h, ← ih, Nat.add_sub_cancel, ← mul_assoc]
      congr 1
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      field_simp
  rw [← hind M hM]
  unfold besselSmooth
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [hχ, hρ, add_zero]
  congr 1
  rw [show besselBinomial M g = fun y => ∑ j ∈ Finset.range (M + 1),
      (M.choose j : ℝ) * (-1) ^ j * iterLaplacian j g y from rfl,
    heatSmooth_finsetSum (f := fun j y => (M.choose j : ℝ) * (-1) ^ j * iterLaplacian j g y) _
    (fun j _ => ⟨(contDiff_const.mul (hsm j).1).continuous,
    (hsm j).2.mul_left⟩) x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [heatSmooth_const_mul]

/-! ## The Bessel kernel -/

/-- `x ↦ ∫_0^∞ t^{M-1} e^{-t} Φ(t, x) dt` in `ℝ≥0∞` (the unnormalised Bessel kernel). -/
def besselLower (M : ℕ) (x : Vec d) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t) * euclideanHeatKernel t x)

/-- **The Bessel kernel** `B_M = ((M-1)!)⁻¹ ∫_0^∞ t^{M-1} e^{-t} Φ(t, ·) dt`, the kernel of
`(1 - Δ)^{-M}` for `M ≥ 1`: the `toReal` of `besselLower`, hence `0` on the null set where that
lower integral is infinite (`lintegral_besselLower_lt_top`). -/
def besselKernel (M : ℕ) (x : Vec d) : ℝ := ((M - 1)! : ℝ)⁻¹ * (besselLower M x).toReal

/-- `besselLower M` is measurable. -/
theorem measurable_besselLower (M : ℕ) : Measurable (besselLower (d := d) M) := by
  unfold besselLower
  exact (((measurable_snd.pow_const _).mul (Real.continuous_exp.measurable.comp
    measurable_snd.neg)).mul
    (measurable_euclideanHeatKernel_comp measurable_snd measurable_fst)).ennreal_ofReal
    |>.lintegral_prod_right'

/-- `∫ besselLower M = ∫_0^∞ t^{M-1} e^{-t} dt` (Tonelli, mass `1` of `Φ(t, ·)`). -/
theorem lintegral_besselLower (M : ℕ) :
    ∫⁻ x, besselLower (d := d) M x =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (M - 1) * Real.exp (-t)) := by
  unfold besselLower
  rw [lintegral_lintegral_swap ((((measurable_snd.pow_const _).mul
    (Real.continuous_exp.measurable.comp measurable_snd.neg)).mul
    (measurable_euclideanHeatKernel_comp measurable_snd measurable_fst)).ennreal_ofReal
    |>.aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 < t := ht
  have hw : 0 ≤ t ^ (M - 1) * Real.exp (-t) := by positivity
  simp_rw [ENNReal.ofReal_mul hw]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_euclideanHeatKernel ht0)
    (Eventually.of_forall fun x => euclideanHeatKernel_nonneg ht0.le x),
    integral_euclideanHeatKernel ht0, ENNReal.ofReal_one, mul_one]

/-- `besselLower M` has a finite integral. -/
theorem lintegral_besselLower_lt_top (M : ℕ) : ∫⁻ x, besselLower (d := d) M x < ⊤ := by
  rw [lintegral_besselLower]
  have h := (integrableOn_pow_mul_exp_neg (M - 1)).hasFiniteIntegral
  refine lt_of_le_of_lt (lintegral_mono fun t => ?_) h
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- `B_M` is measurable. -/
theorem measurable_besselKernel (M : ℕ) : Measurable (besselKernel (d := d) M) :=
  measurable_const.mul (measurable_besselLower M).ennreal_toReal

/-- `B_M ≥ 0`. -/
theorem besselKernel_nonneg (M : ℕ) (x : Vec d) : 0 ≤ besselKernel M x :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

/-- `B_M ∈ L¹`. -/
theorem integrable_besselKernel (M : ℕ) : Integrable (besselKernel (d := d) M) := by
  refine ⟨(measurable_besselKernel M).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have h1 : ∀ x, ‖besselKernel (d := d) M x‖ₑ ≤
      ENNReal.ofReal ((M - 1)! : ℝ)⁻¹ * besselLower M x := fun x => by
    rw [besselKernel, enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
      Real.enorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul' le_rfl ENNReal.ofReal_toReal_le
  refine lt_of_le_of_lt (lintegral_mono h1) ?_
  rw [lintegral_const_mul _ (measurable_besselLower M)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_besselLower_lt_top M)

/-- **`B_M ∗ ψ = besselSmooth M ψ`**, i.e. `(1 - Δ)^{-M} ψ` for `M ≥ 1`, for a test `ψ`
(Fubini). -/
theorem kconv_besselKernel_eq (M : ℕ) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) (x : Vec d) :
    kconv (besselKernel M) ψ x = besselSmooth M ψ x := by
  obtain ⟨K, hK⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set w : ℝ → ℝ := fun t => t ^ (M - 1) * Real.exp (-t) with hw
  set F : Vec d × ℝ → ℝ := fun q => w q.2 * euclideanHeatKernel q.2 (x - q.1) * ψ q.1 with hF
  have hFm : Measurable F :=
    (((measurable_snd.pow_const _).mul (Real.continuous_exp.measurable.comp
      measurable_snd.neg)).mul (measurable_euclideanHeatKernel_comp
      measurable_snd (measurable_const.sub measurable_fst))).mul
      (hψ.continuous.measurable.comp measurable_fst)
  -- the integrability of `F` on `ℝ^d × (0, ∞)`
  have hFi : Integrable F ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod_symm _ hFm.enorm.aemeasurable]
    have hle : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ y, ‖F (y, t)‖ₑ ≤ ENNReal.ofReal (w t * K) := by
      intro t ht
      have ht0 : 0 < t := ht
      have hw0 : 0 ≤ w t := by positivity
      calc ∫⁻ y, ‖F (y, t)‖ₑ ≤ ∫⁻ y, ENNReal.ofReal (w t * K) *
            ENNReal.ofReal (euclideanHeatKernel t (x - y)) := lintegral_mono fun y => by
              rw [← ENNReal.ofReal_mul (mul_nonneg hw0 hK0)]
              simp only [hF]
              rw [Real.enorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [abs_mul, abs_mul, abs_of_nonneg hw0,
                abs_of_nonneg (euclideanHeatKernel_nonneg ht0.le _)]
              have := hK y
              rw [Real.norm_eq_abs] at this
              have h2 := euclideanHeatKernel_nonneg ht0.le (x - y)
              nlinarith [mul_nonneg hw0 h2]
        _ = ENNReal.ofReal (w t * K) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (euclideanHeatKernel t z)) x,
              ← ofReal_integral_eq_lintegral_ofReal (integrable_euclideanHeatKernel ht0)
                (Eventually.of_forall fun z => euclideanHeatKernel_nonneg ht0.le z),
              integral_euclideanHeatKernel ht0, ENNReal.ofReal_one, mul_one]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hle) ?_
    have h := ((integrableOn_pow_mul_exp_neg (M - 1)).mul_const K).hasFiniteIntegral
    refine lt_of_le_of_lt (lintegral_mono fun t => ?_) h
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  -- `B_M(z)` is the Bochner integral for almost every `z`
  have hfin : ∀ᵐ z ∂(volume : Measure (Vec d)), besselLower M z < ⊤ :=
    ae_lt_top (measurable_besselLower M) (lintegral_besselLower_lt_top M).ne
  have hB : ∀ᵐ z ∂(volume : Measure (Vec d)), besselKernel M z =
      ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), w t * euclideanHeatKernel t z := by
    filter_upwards [hfin] with z hz
    rw [besselKernel, besselLower, integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (by have : 0 < t := ht; positivity)
          (euclideanHeatKernel_nonneg (le_of_lt ht) z))]
    · exact ((((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp
        measurable_neg)).mul (measurable_euclideanHeatKernel_comp
        measurable_id measurable_const)).aestronglyMeasurable)
  have hq : Measure.QuasiMeasurePreserving (fun y : Vec d => x - y) volume volume :=
    (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  rw [kconv_apply, besselSmooth]
  calc ∫ y, besselKernel M (x - y) * ψ y
      = ∫ y, ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), F (y, t) := by
        refine integral_congr_ae ?_
        filter_upwards [hq.ae hB] with y hy
        rw [hy, mul_assoc, ← integral_mul_const]
    _ = ((M - 1)! : ℝ)⁻¹ * ∫ t in Ioi (0 : ℝ), ∫ y, F (y, t) := by
        rw [integral_const_mul, integral_integral_swap hFi]
    _ = _ := by
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := ht
        rw [heatSmooth_eq_integral, ← integral_const_mul, ← integral_sub_left_eq_self
          (fun y => t ^ (M - 1) * Real.exp (-t) * (euclideanHeatKernel t y * ψ (x - y))) volume x]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hF, hw, sub_sub_cancel]
        ring

/-! ## Derivatives of `B_M ∗ ψ` -/

/-- All derivatives of `B_M ∗ ψ` are in `L^q`, with `‖∂^w (B_M ∗ ψ)‖_{L^q} ≤ ‖B_M‖_{L¹}
‖∂^w ψ‖_{L^q}`. -/
theorem memLp_foldr_kconv_besselKernel (M : ℕ) {q : ℝ} (hq : 1 < q) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) (w : List (Fin d)) :
    MemLp (w.foldr coordinateDerivative (kconv (besselKernel M) ψ)) (ENNReal.ofReal q) volume ∧
      eLpNorm (w.foldr coordinateDerivative (kconv (besselKernel M) ψ)) (ENNReal.ofReal q)
        volume ≤ (∫⁻ z, ‖besselKernel (d := d) M z‖ₑ) *
          eLpNorm (w.foldr coordinateDerivative ψ) (ENNReal.ofReal q) volume := by
  have h := foldr_coordinateDerivative_smooth hψ hcψ w
  rw [foldr_coordinateDerivative_kconv (integrable_besselKernel M).locallyIntegrable hψ hcψ w]
  exact memLp_kconv_of_memLp hq (integrable_besselKernel M) (measurable_besselKernel M)
    (h.1.continuous.memLp_of_hasCompactSupport h.2)

end QSH
