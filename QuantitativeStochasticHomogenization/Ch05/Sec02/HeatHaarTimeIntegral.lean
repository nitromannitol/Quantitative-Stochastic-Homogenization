import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarSmallTime
import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarTimeSumOs
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatSemigroupAverages

/-!
# The time integral of the heat-Haar increments

The end of Step 2 of the proof of Proposition 5.14. By the semigroup property and the maximum
principle, `t ↦ ‖u_n(t)‖_∞` is nonincreasing. The integral over `(2^{-2n}, 1]` splits into the
dyadic intervals `(2^{-(k+1)}, 2^{-k}]`, on which `‖u_n(t)‖_∞ ≤ ‖u_n(2^{-(k+1)})‖_∞`. This is the
first inequality of Step 2e. Together with Steps 2b–2e, it gives (5.34) as a bound
`C (n+1)^{1/2} 2^{-βn/2} + O₂(C 2^{-βn/2})` with `C = C(d, α)` and `β = min (α - d/2) 1`. The
rate `2^{-βn/2}` is that of the repository's Step 2e (`osBound_unitCubeHeatHaarTimeMajorantSum`).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace QSH.WhiteNoise

/-- The semigroup property along the heat-Haar increment: for `0 < s < t`,
`u_n(t) = Φ(t - s) ∗ u_n(s)`. -/
theorem unitCubeHeatHaarIncrement_semigroup {d n : ℕ} {s t : ℝ} (hs : 0 < s) (hst : s < t)
    (y : Vec d) (ω : DyadicHaarGlobalIndex d → ℝ) :
    unitCubeHeatHaarIncrement d n t y ω =
      ∫ w, euclideanHeatKernel (t - s) (y - w) * unitCubeHeatHaarIncrement d n s w ω := by
  have ht : 0 < t := hs.trans hst
  have hconv : ∀ (r : ℝ) (z x : Vec d), heatKernel z r x = euclideanHeatKernel (r ^ 2) (z - x) := by
    intro r z x
    rw [heatKernel, ← neg_sub z x, euclideanHeatKernel_neg]
  have hf := integrable_unitCubeHaarInitial d n ω
  obtain ⟨C, -, hC⟩ := abs_foldr_euclideanHeatKernel_le (d := d) ht []
  have hI' : Integrable (fun x => euclideanHeatKernel t (y - x) * unitCubeHaarInitial d n ω x) :=
    hf.bdd_mul ((continuous_euclideanHeatKernel t).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hC (y - x))
  have hI : Integrable (fun x => heatKernel y (Real.sqrt t) x * unitCubeHaarInitial d n ω x) := by
    simpa only [hconv, Real.sq_sqrt ht.le] using hI'
  obtain ⟨-, -, h⟩ := integral_heatKernel_mul_eq_integral_integral y (Real.sqrt_pos.mpr hs)
    (Real.sqrt_lt_sqrt hs.le hst) hI
  simp only [hconv, Real.sq_sqrt ht.le, Real.sq_sqrt hs.le,
    Real.sq_sqrt (sub_nonneg.mpr hst.le)] at h
  rw [← heat_convolution_unitCubeHaarInitial_of_pos ht y ω, h]
  congr 1
  funext w
  rw [heat_convolution_unitCubeHaarInitial_of_pos hs w ω]

/-- The maximum principle along the heat flow: `t ↦ ‖u_n(t)‖_∞` is nonincreasing on `(0, ∞)`. -/
theorem eLpNormEssSup_unitCubeHeatHaarIncrement_antitone {d n : ℕ} {s t : ℝ} (hs : 0 < s)
    (hst : s ≤ t) (ω : DyadicHaarGlobalIndex d → ℝ) :
    eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n t x ω) volume ≤
      eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n s x ω) volume := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact le_rfl
  set E := eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n s x ω) volume
  have hE : E ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (eLpNormEssSup_unitCubeHeatHaarIncrement_le_supBound hs ω)
  have hb : ∀ᵐ w, |unitCubeHeatHaarIncrement d n s w ω| ≤ E.toReal := by
    filter_upwards [ae_le_eLpNormEssSup (μ := volume)
      (f := fun x : Vec d => unitCubeHeatHaarIncrement d n s x ω)] with w hw
    rw [Real.enorm_eq_ofReal_abs] at hw
    exact (ENNReal.ofReal_le_iff_le_toReal hE).mp hw
  calc
    _ ≤ ENNReal.ofReal E.toReal :=
      eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, unitCubeHeatHaarIncrement_semigroup hs hlt y ω]
        exact abs_heat_convolution_le_of_ae_bound (sub_pos.mpr hlt) hb y)
    _ = E := ENNReal.ofReal_toReal hE

/-- Splitting `(2^{-m}, 1]` into the dyadic intervals `(2^{-(k+1)}, 2^{-k}]`, `k < m`. -/
theorem lintegral_Ioc_dyadic_le (g : ℝ → ℝ≥0∞) (m : ℕ) :
    ∫⁻ t in Set.Ioc ((2 : ℝ) ^ (-(m : ℝ))) 1, g t ≤
      ∑ k ∈ Finset.range m,
        ∫⁻ t in Set.Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ))), g t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_add_one]
    have h1 : (2 : ℝ) ^ (-((m : ℝ) + 1)) ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (2 : ℝ) ^ (-(m : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg m))
    rw [← Set.Ioc_union_Ioc_eq_Ioc h1 h2]
    calc
      _ ≤ _ := lintegral_union_le _ _ _
      _ ≤ _ := by
        rw [add_comm]
        gcongr

/-- On `(2^{-(k+1)}, 2^{-k}]` the weighted integral is at most
`(2/α)(2^{α/2} - 1) 2^{-α(k+1)/2} ‖u_n(2^{-(k+1)})‖_∞`. -/
theorem lintegral_dyadic_unitCubeHeatHaarIncrement_le {d n : ℕ} {α : ℝ} (hα : 0 < α) (k : ℕ)
    (ω : DyadicHaarGlobalIndex d → ℝ) :
    ∫⁻ t in Set.Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ))),
        ENNReal.ofReal (t ^ (α / 2 - 1)) *
          eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n t x ω) volume ≤
      ENNReal.ofReal (2 / α * ((2 : ℝ) ^ (α / 2) - 1) * heatHaarTimeWeight α k) *
        eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n (heatHaarTime k) x ω)
          volume := by
  have h0 : 0 < (2 : ℝ) ^ (-((k : ℝ) + 1)) := by positivity
  have hle : (2 : ℝ) ^ (-((k : ℝ) + 1)) ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (α / 2 - 1)) :=
    (measurable_id.pow_const (α / 2 - 1)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ t in Set.Ioc ((2 : ℝ) ^ (-((k : ℝ) + 1))) ((2 : ℝ) ^ (-(k : ℝ))),
          ENNReal.ofReal (t ^ (α / 2 - 1)) *
            eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n (heatHaarTime k) x ω)
              volume := by
      refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun t ht => ?_))
      gcongr
      exact eLpNormEssSup_unitCubeHeatHaarIncrement_antitone h0 ht.1.le ω
    _ = _ := by
      rw [lintegral_mul_const _ hm, lintegral_Ioc_rpow_heatWeight hα h0.le hle]
      congr 2
      unfold heatHaarTimeWeight
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
      have e : (2 : ℝ) ^ (-(k : ℝ) * (α / 2)) =
          (2 : ℝ) ^ (α / 2) * (2 : ℝ) ^ (-(α * ((k : ℝ) + 1) / 2)) := by
        rw [← Real.rpow_add (by norm_num)]
        ring_nf
      rw [e]
      field_simp

/-- The dyadic splitting of `∫_{2^{-2n}}^1 t^{α/2-1} ‖u_n(t)‖_∞ dt` (first inequality of
Step 2e): it is at most `(2/α)(2^{α/2} - 1)` times the weighted sum of `‖u_n(2^{-(k+1)})‖_∞`
over `k < 2n`. -/
theorem lintegral_largeTime_unitCubeHeatHaarIncrement_le {d n : ℕ} {α : ℝ} (hα : 0 < α)
    (ω : DyadicHaarGlobalIndex d → ℝ) :
    ∫⁻ t in Set.Ioc ((2 : ℝ) ^ (-(2 * (n : ℝ)))) 1, ENNReal.ofReal (t ^ (α / 2 - 1)) *
        eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n t x ω) volume ≤
      ENNReal.ofReal (2 / α * ((2 : ℝ) ^ (α / 2) - 1)) *
        ∑ k ∈ Finset.range (2 * n), ENNReal.ofReal (heatHaarTimeWeight α k) *
          eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n (heatHaarTime k) x ω)
            volume := by
  have hc : 0 ≤ 2 / α * ((2 : ℝ) ^ (α / 2) - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by positivity)))
  have hcast : (2 : ℝ) ^ (-(2 * (n : ℝ))) = (2 : ℝ) ^ (-((2 * n : ℕ) : ℝ)) := by
    push_cast
    ring_nf
  rw [hcast, Finset.mul_sum]
  refine (lintegral_Ioc_dyadic_le _ (2 * n)).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (lintegral_dyadic_unitCubeHeatHaarIncrement_le hα k ω).trans_eq ?_
  rw [ENNReal.ofReal_mul hc, mul_assoc]

/-- The left side of (5.34): `∫_0^1 t^{α/2-1} ‖u_n(t)‖_∞ dt`. -/
def unitCubeHeatHaarTimeIntegral (d n : ℕ) (α : ℝ) (ω : DyadicHaarGlobalIndex d → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioc 0 1, ENNReal.ofReal (t ^ (α / 2 - 1)) *
    eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n t x ω) volume

/-- The measurable majorant of (5.34): the small-time majorant of (5.36) plus
`(2/α)(2^{α/2} - 1)` times the weighted sum of the dyadic-time majorants of Step 2e. -/
def unitCubeHeatHaarTimeIntegralMajorant (d n : ℕ) (α : ℝ) (ω : DyadicHaarGlobalIndex d → ℝ) :
    ℝ :=
  unitCubeHeatHaarSmallTimeMajorant d n α ω +
    2 / α * ((2 : ℝ) ^ (α / 2) - 1) * unitCubeHeatHaarTimeMajorantSum d n α ω

/-- The majorant of (5.34) is measurable. -/
theorem measurable_unitCubeHeatHaarTimeIntegralMajorant (d n : ℕ) (α : ℝ) :
    Measurable (unitCubeHeatHaarTimeIntegralMajorant d n α) :=
  (measurable_unitCubeHeatHaarSmallTimeMajorant d n α).add
    ((measurable_unitCubeHeatHaarTimeMajorantSum d n α).const_mul _)

/-- (5.34), pathwise: almost surely the time integral is at most its majorant. -/
theorem unitCubeHeatHaarTimeIntegral_le_majorant_ae {d : ℕ} (hd : 0 < d) (n : ℕ) {α : ℝ}
    (hα : 0 < α) :
    ∀ᵐ ω ∂gaussSeq (DyadicHaarGlobalIndex d),
      unitCubeHeatHaarTimeIntegral d n α ω ≤
        ENNReal.ofReal (unitCubeHeatHaarTimeIntegralMajorant d n α ω) := by
  filter_upwards [sum_eLpNormEssSup_unitCubeHeatHaarIncrement_le_timeMajorant_ae hd n α]
    with ω hω
  have ha0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (n : ℝ))) := by positivity
  have ha1 : (2 : ℝ) ^ (-(2 * (n : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  have hc : 0 ≤ 2 / α * ((2 : ℝ) ^ (α / 2) - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by positivity)))
  have hS : 0 ≤ unitCubeHeatHaarTimeMajorantSum d n α ω :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by unfold heatHaarTimeWeight; positivity)
      (unitCubeHeatHaarMeshMajorant_nonneg d n (heatHaarTime k) ω)
  unfold unitCubeHeatHaarTimeIntegral unitCubeHeatHaarTimeIntegralMajorant
  rw [← Set.Ioc_union_Ioc_eq_Ioc ha0 ha1,
    ENNReal.ofReal_add (unitCubeHeatHaarSmallTimeMajorant_nonneg d n hα ω) (mul_nonneg hc hS),
    ENNReal.ofReal_mul hc]
  refine (lintegral_union_le _ _ _).trans (add_le_add
    (lintegral_smallTime_unitCubeHeatHaarIncrement_le hα ω) ?_)
  exact (lintegral_largeTime_unitCubeHeatHaarIncrement_le hα ω).trans (by gcongr)

/-- (5.34): the majorant is `C (n+1)^{1/2} 2^{-βn/2} + O₂(C 2^{-βn/2})` with `C = C(d, α)` and
`β = min (α - d/2) 1`, from Steps 2b–2e. -/
theorem osBound_unitCubeHeatHaarTimeIntegralMajorant {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      OsBound (gaussSeq (DyadicHaarGlobalIndex d))
        (fun ω => unitCubeHeatHaarTimeIntegralMajorant d n α ω -
          C * Real.sqrt ((n : ℝ) + 1) *
            (2 : ℝ) ^ (-(min (α - (d : ℝ) / 2) 1 / 2) * (n : ℝ))) 2
        (C * (2 : ℝ) ^ (-(min (α - (d : ℝ) / 2) 1 / 2) * (n : ℝ))) := by
  have hα0 : 0 < α := lt_of_le_of_lt (by positivity) hα
  obtain ⟨C₂, hC₂, hT⟩ := osBound_unitCubeHeatHaarTimeMajorantSum d hd α hα
  set β : ℝ := min (α - (d : ℝ) / 2) 1 with hβdef
  have hβ : 0 < β := lt_min (sub_pos.mpr hα) one_pos
  have hβα : β ≤ α - (d : ℝ) / 2 := min_le_left _ _
  set M : ℝ := (Fintype.card {m : Fin d → Fin 2 // m ≠ 0} : ℝ) with hMdef
  have hM : 0 < M := card_nonzeroMask_pos hd
  set c₀ : ℝ := Real.sqrt (2 * ((d : ℝ) + 1) * Real.log 2) with hc₀def
  set e₀ : ℝ := (8 : ℝ) ^ (2 : ℝ)⁻¹ * 2 with he₀def
  set K : ℝ := heatHaarDimensionScale d * heatHaarMeshShift d *
    (4 / (β * Real.log 2)) with hKdef
  set cα : ℝ := 2 / α * ((2 : ℝ) ^ (α / 2) - 1) with hcαdef
  have hcα : 0 < cα :=
    mul_pos (by positivity) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by positivity)))
  have hK : 0 < K := mul_pos (mul_pos (heatHaarDimensionScale_pos d) (heatHaarMeshShift_pos d))
    (div_pos (by norm_num) (mul_pos hβ (Real.log_pos (by norm_num))))
  have hc₀ : 0 ≤ c₀ := Real.sqrt_nonneg _
  have he₀ : 0 < e₀ := by positivity
  refine ⟨2 / α * M * (c₀ + e₀) + cα * (C₂ + K), by positivity, fun n hn => ?_⟩
  set r : ℝ := (2 : ℝ) ^ (-(β / 2) * (n : ℝ)) with hrdef
  set q : ℝ := (2 : ℝ) ^ (-((n : ℝ) * (α - d / 2))) with hqdef
  have hr : 0 < r := by positivity
  have hq : 0 ≤ q := by positivity
  have hqr : q ≤ r := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith)
  have hsq : 1 ≤ Real.sqrt ((n : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hcenter := unitCubeHeatHaarTimeCenter_le d α hα n
  have hS := osBound_unitCubeHeatHaarSmallTimeMajorant hd hα0 n
  have hsum := osBound_add hS ((hT n hn).const_mul hcα) (by norm_num)
  rw [← hqdef, ← hMdef, ← hc₀def, ← he₀def] at hsum
  rw [← hβdef, ← hKdef, ← hrdef] at hcenter
  refine (hsum.mono_scale ?_).of_le
    ((measurable_unitCubeHeatHaarTimeIntegralMajorant d n α).sub measurable_const) fun ω => ?_
  · have h1 : 2 / α * q * (M * e₀) ≤ 2 / α * M * e₀ * r := by
      have := mul_le_mul_of_nonneg_left hqr (by positivity : 0 ≤ 2 / α * M * e₀)
      nlinarith
    have h2 : 0 ≤ cα * K * r := by positivity
    have h3 : 0 ≤ 2 / α * M * c₀ * r := by positivity
    nlinarith
  · simp only [unitCubeHeatHaarTimeIntegralMajorant]
    have hcen : cα * unitCubeHeatHaarTimeCenter d n α ≤ cα * (K * Real.sqrt ((n : ℝ) + 1) * r) :=
      mul_le_mul_of_nonneg_left hcenter hcα.le
    have hsmall : 2 / α * q * (M * (c₀ * Real.sqrt ((n : ℝ) + 1))) ≤
        2 / α * M * c₀ * Real.sqrt ((n : ℝ) + 1) * r := by
      have := mul_le_mul_of_nonneg_left hqr
        (by positivity : 0 ≤ 2 / α * M * c₀ * Real.sqrt ((n : ℝ) + 1))
      nlinarith
    have hx : 0 ≤ 2 / α * M * e₀ * Real.sqrt ((n : ℝ) + 1) * r := by positivity
    have hy : 0 ≤ cα * C₂ * Real.sqrt ((n : ℝ) + 1) * r := by positivity
    nlinarith
