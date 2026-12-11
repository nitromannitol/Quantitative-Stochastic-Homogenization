import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Step3Bound

/-!
# Proposition 5.21: the dyadic series of (5.50) and (5.51) and the limit `r → ∞`

Armstrong–Kuusi–Mourrat, Section 5.2, proof of Proposition 5.21 (AKM 13366-13371): "we may
reduce the proof of Proposition 5.21 to the demonstration that `‖G_4‖_{W^{-α,∞}} ≤ O₂(C)` (5.50)
and that, for every `r ≥ 4`, `‖G_{2r} − G_r‖_{W^{-α,∞}} ≤ O₂(C r^{-d/2} log^{1/2} r)` (5.51)".

Filled gap: the reduction is not written in the book. Along the dyadic radii `r_k = 4 · 2^k`,
`G_{r_k} = G_4 + Σ_{i<k} (G_{r_{i+1}} − G_{r_i})`; the scales of (5.51) at `r_k` are summable, so
by Lemma A.4 on `ℕ` the series majorant `M := Σ_j (R_4^j + Σ_k R_{r_k}^j)` is `O₂(C)`, and almost
surely, for every test `f`, `G_{r_k}(f e_j)` converges as `k → ∞`, with `|G_{r_k}(f e_j)|` and the
limit bounded by `M ‖f‖_{W^{α,1}}`.

* `exists_osBound_dyadicSeries`: the majorant `M` (from (5.50), (5.51) and `annulus_majorant`);
* `cutoffGradientField_dyadicRadius_eq`: the telescoping identity;
* `exists_tendsto_cutoffGradientField_dyadicRadius`: the limit and its bound.

The unit cells of Step 2 are `Metric.ball (intVec z) 1`, which on `Vec d` (sup norm) is the open
cube `z + (−1, 1)^d`, the support of the book's `θ(· − z)` and the hypothesis of `annulus_majorant`;
this is intended: Euclidean unit balls centred on `ℤ^d` do not cover `ℝ^d` for `d ≥ 4`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- **Lemma A.4 on `ℕ`** (`s ≥ 1`): nonnegative `Xₙ ≤ O_s(θₙ)` with summable scales are almost
surely summable, and `Σₙ Xₙ ≤ O_s(Σₙ θₙ)`. -/
theorem osBound_tsum_nat_of_summable_scale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {θ : ℕ → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (hX0 : ∀ n ω, 0 ≤ X n ω) (hθ : Summable θ) (hX : ∀ n, OsBound P (X n) s (θ n)) :
    (∀ᵐ ω ∂P, Summable fun n => X n ω) ∧
      OsBound P (fun ω => ∑' n, X n ω) s (∑' n, θ n) := by
  have hθ0 : ∀ n, 0 < θ n := fun n => (hX n).scale_pos
  have hθi : Integrable θ Measure.count :=
    integrable_count_iff.2 (by simpa only [Real.norm_eq_abs, abs_of_pos (hθ0 _)] using hθ)
  have integral_eq_tsum {f : ℕ → ℝ} (hf : Integrable f Measure.count) :
      (∫ n, f n ∂Measure.count) = ∑' n, f n := by
    rw [integral_countable hf]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hXm : Measurable (Function.uncurry X) :=
    measurable_from_prod_countable_right fun n => (hX n).1
  have hθpos : 0 < ∫ n, θ n ∂Measure.count := by
    rw [integral_eq_tsum hθi]
    exact hθ.tsum_pos (fun n => (hθ0 n).le) 0 (hθ0 0)
  obtain ⟨hInt, hos⟩ := osBound_integral hs hXm hX0 (measurable_of_countable θ) hθi hθpos hX
  rw [integral_eq_tsum hθi] at hos
  refine ⟨hInt.mono fun ω hω => ?_, hos.of_le_ae (Measurable.tsum fun n => (hX n).1) ?_⟩
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (hX0 _ ω)] using integrable_count_iff.1 hω
  · filter_upwards [hInt] with ω hω
    rw [integral_eq_tsum hω]

/-! ## The dyadic radii -/

/-- The dyadic radii `r_k = 4 · 2^k`. -/
def dyadicRadius (k : ℕ) : ℝ := 4 * 2 ^ k

theorem four_le_dyadicRadius (k : ℕ) : 4 ≤ dyadicRadius k := by
  have := one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := k)
  unfold dyadicRadius
  linarith

theorem dyadicRadius_pos (k : ℕ) : 0 < dyadicRadius k := by
  linarith [four_le_dyadicRadius k]

theorem dyadicRadius_succ (k : ℕ) : dyadicRadius (k + 1) = 2 * dyadicRadius k := by
  unfold dyadicRadius
  ring

/-- The scale of (5.51) at `r_k`: `r_k^{-d/2} log^{1/2} r_k ≤ √2 (k+1)^{1/2} 2^{-k/2}`. -/
theorem dyadicRadius_rpow_mul_sqrt_log_le (hd : 0 < d) (k : ℕ) :
    dyadicRadius k ^ (-(d : ℝ) / 2) * Real.sqrt (Real.log (dyadicRadius k)) ≤
      Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) := by
  have hr1 : 1 ≤ dyadicRadius k := by linarith [four_le_dyadicRadius k]
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpow : dyadicRadius k ^ (-(d : ℝ) / 2) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) := by
    calc dyadicRadius k ^ (-(d : ℝ) / 2) ≤ dyadicRadius k ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
      _ ≤ ((2 : ℝ) ^ k) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity)
            (by unfold dyadicRadius; linarith) (by norm_num)
      _ = (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  have hlog : Real.log (dyadicRadius k) ≤ 2 * ((k : ℝ) + 1) := by
    have e : Real.log (dyadicRadius k) = ((k : ℝ) + 2) * Real.log 2 := by
      unfold dyadicRadius
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [e]
    have := Real.log_two_lt_d9
    have h0 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    nlinarith
  have hsq : Real.sqrt (Real.log (dyadicRadius k)) ≤ Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hlog
  calc dyadicRadius k ^ (-(d : ℝ) / 2) * Real.sqrt (Real.log (dyadicRadius k))
      ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) * (Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1)) :=
        mul_le_mul hpow hsq (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

/-- The scales `√2 (k+1)^{1/2} 2^{-k/2}` are summable. -/
theorem summable_dyadicScale :
    Summable fun k : ℕ => Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * k) :=
  (summable_sqrt_mul_two_rpow (Real.sqrt_nonneg 2) (by norm_num : (0 : ℝ) < 1 / 2)).1

/-- **The telescoping sum along the dyadic radii, deterministic**: if `|a₀| + Σ |Δₖ| ≤ B < ∞`,
the partial sums `a₀ + Σ_{i<k} Δᵢ` converge, and they and their limit are at most `B`. -/
theorem exists_tendsto_partialSum_of_le {a₀ : ℝ} {Δ : ℕ → ℝ} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : ENNReal.ofReal |a₀| + ∑' k, ENNReal.ofReal |Δ k| ≤ B) :
    ∃ L : ℝ, Tendsto (fun k => a₀ + ∑ i ∈ Finset.range k, Δ i) atTop (𝓝 L) ∧
      ENNReal.ofReal |L| ≤ B ∧ ∀ k, ENNReal.ofReal |a₀ + ∑ i ∈ Finset.range k, Δ i| ≤ B := by
  have hfin : ∑' k, ENNReal.ofReal |Δ k| ≠ ⊤ :=
    ne_top_of_le_ne_top hB (le_trans le_add_self h)
  have hsa : Summable fun k => |Δ k| := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal hfin
  have hs : Summable Δ := hsa.of_abs
  have heq : ∑' k, ENNReal.ofReal |Δ k| = ENNReal.ofReal (∑' k, |Δ k|) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun k => abs_nonneg _) hsa).symm
  rw [heq, ← ENNReal.ofReal_add (abs_nonneg _) (tsum_nonneg fun k => abs_nonneg _)] at h
  have key : ∀ x : ℝ, |x| ≤ |a₀| + ∑' k, |Δ k| → ENNReal.ofReal |x| ≤ B := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx).trans h
  refine ⟨a₀ + ∑' k, Δ k, tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat, key _ ?_,
    fun k => key _ ?_⟩
  · exact (abs_add_le _ _).trans (add_le_add le_rfl (by
      simpa only [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm (f := Δ) (by simpa only [Real.norm_eq_abs] using hsa)))
  · refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (hsa.sum_le_tsum _ fun k _ => abs_nonneg _)

section Series

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))

theorem cutoffGradientField_congr {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (e : r = r')
    (w : VecNoiseSample d) (f : Fin d → NoiseTest d) :
    cutoffGradientField hd hsym ha hr w f = cutoffGradientField hd hsym ha hr' w f := by
  subst e
  rfl

/-- **The telescoping identity** `G_{r_k} = G_4 + Σ_{i<k} (G_{r_{i+1}} − G_{r_i})`. -/
theorem cutoffGradientField_dyadicRadius_eq (w : VecNoiseSample d) (f : Fin d → NoiseTest d)
    (k : ℕ) :
    cutoffGradientField hd hsym ha (dyadicRadius_pos k) w f =
      cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w f +
        ∑ i ∈ Finset.range k, annulusGradientField hd hsym ha (dyadicRadius_pos i) w f := by
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, add_zero]
    exact cutoffGradientField_congr hd hsym ha _ _ (by simp [dyadicRadius]) w f
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, annulusGradientField,
      cutoffGradientField_congr hd hsym ha (dyadicRadius_pos (k + 1))
        (mul_pos two_pos (dyadicRadius_pos k)) (dyadicRadius_succ k)]
    ring

/-- **The series majorant of (5.50) and (5.51)** (AKM 13366-13371; filled gap, see the module
docstring). For a vector white noise `W` of covariance `Q`, `|Q| ≤ 1`, with the majorant
`X ≤ O₂(θ_X)` of (5.54) on `B̄₈` and the cell majorants `X(z) ≤ O₂(C₀)` of (5.55), there is
`M ≤ O₂(C(1 + θ_X + C₀))`, `C = C(d, α, ā)`, such that almost surely, for every direction `j` and
every test `f` with bounded support,
`|G_4(f e_j)| + Σ_k |(G_{r_{k+1}} − G_{r_k})(f e_j)| ≤ M ‖f‖_{W^{α,1}}`. -/
theorem exists_osBound_dyadicSeries (α : ℝ≥0) (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {Q : Mat d}, Q.PosSemidef → matrixSize Q ≤ 1 → ∀ W : Ω → VecNoiseSample d, Measurable W →
      IsVectorWhiteNoiseLaw Q (P.map W) → ∀ (X : Ω → ℝ) (θX : ℝ), OsBound P X 2 θX →
      (∀ᵐ ω ∂P, ∀ f : Fin d → NoiseTest d,
        (∀ i, tsupport (f i : Vec d → ℝ) ⊆ {z | euclideanNorm z ≤ 8}) →
          |vecPairing (W ω) f| ≤ X ω * (vecSmoothSobolevOneNorm α f).toReal) →
      ∀ (Xc : (Fin d → ℤ) → Ω → ℝ) {C₀ : ℝ}, (∀ z, OsBound P (Xc z) 2 C₀) →
      (∀ z, ∀ᵐ ω ∂P, ∀ f : Fin d → NoiseTest d,
        (∀ i, tsupport (f i : Vec d → ℝ) ⊆ Metric.ball (intVec z) 1) →
        |vecPairing (W ω) f| ≤ Xc z ω * (vecSmoothSobolevOneNorm (d : ℝ≥0) f).toReal) →
      ∃ M : Ω → ℝ, OsBound P M 2 (C * (1 + θX + C₀)) ∧
        ∀ᵐ ω ∂P, ∀ j : Fin d, ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ f : NoiseTest d,
          (∀ z ∈ tsupport (f : Vec d → ℝ), ‖z‖ ≤ ρ) →
          ENNReal.ofReal |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) (W ω)
              (Pi.single j (cutoffTest f))| +
            ∑' k, ENNReal.ofReal |annulusGradientField hd hsym ha (dyadicRadius_pos k) (W ω)
              (Pi.single j (cutoffTest f))| ≤ ENNReal.ofReal (M ω) * smoothSobolevOneNorm α f := by
  have hα0 : 0 < (α : ℝ) := lt_of_le_of_lt (by positivity) hα
  obtain ⟨C₁, hC₁, h1⟩ := exists_osBound_cutoffGradientField_dual hd hsym ha α hα
  obtain ⟨C₃, hC₃, h3⟩ := exists_osBound_annulusGradientField_dual hd hsym ha α hα0
  obtain ⟨Ca, hCa, hann⟩ := annulus_majorant d
  set S : ℝ := ∑' k : ℕ, Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * k)
    with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun k => by positivity
  refine ⟨d * (C₁ + C₃ * (1 + Ca) * S + 1), by positivity, ?_⟩
  intro Ω _ P _ Q hQ hQ1 W hW hlaw X θX hX hXae Xc C₀ hXc hXcae
  have hθX : 0 < θX := hX.scale_pos
  have hC₀ : 0 < C₀ := (hXc 0).scale_pos
  -- the majorants `Y_k` of (5.55) on `B_{4 r_k}`
  have hY := fun k => hann P W Xc hXc hXcae (dyadicRadius k) (four_le_dyadicRadius k)
  choose Y hYos hYae using hY
  -- (5.50) and (5.51) at every `r_k`
  choose R₀ hR₀os hR₀ae using h1 P hQ hQ1 W hW hlaw X θX hX hXae
  have h3' := fun k => h3 P hQ hQ1 W hW hlaw (dyadicRadius k) (four_le_dyadicRadius k) (Y k) _
    (hYos k) (hYae k)
  choose R hRos hRae using h3'
  set θ : ℕ → ℝ := fun k =>
    C₃ * (1 + Ca * C₀) * (Real.sqrt 2 * Real.sqrt ((k : ℝ) + 1) * (2 : ℝ) ^ (-(1 / 2 : ℝ) * k))
    with hθdef
  have hθs : Summable θ := summable_dyadicScale.mul_left _
  have hRk : ∀ j k, OsBound P (fun ω => max (R k j ω) 0) 2 (θ k) := fun j k => by
    refine (osBound_max_zero (hRos k j)).mono_scale ?_
    have hle := dyadicRadius_rpow_mul_sqrt_log_le hd k
    have e : C₃ * dyadicRadius k ^ (-(d : ℝ) / 2) *
        (Real.sqrt (Real.log (dyadicRadius k)) + Ca * C₀ * Real.sqrt (Real.log (dyadicRadius k))) =
        C₃ * (1 + Ca * C₀) * (dyadicRadius k ^ (-(d : ℝ) / 2) *
          Real.sqrt (Real.log (dyadicRadius k))) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hser := fun j => osBound_tsum_nat_of_summable_scale (P := P) one_le_two
    (fun k ω => le_max_right (R k j ω) 0) hθs (hRk j)
  set M : Ω → ℝ := fun ω => ∑ j, (max (R₀ j ω) 0 + ∑' k, max (R k j ω) 0) with hMdef
  refine ⟨M, ?_, ?_⟩
  · have hj : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        OsBound P (fun ω => max (R₀ j ω) 0 + ∑' k, max (R k j ω) 0) 2
          (C₁ * (1 + θX) + ∑' k, θ k) := fun j _ =>
      osBound_add (osBound_max_zero (hR₀os j)) (hser j).2 one_le_two
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    refine (osBound_finset_sum _ hne one_le_two hj).mono_scale ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have htθ : ∑' k, θ k = C₃ * (1 + Ca * C₀) * S := by
      rw [hθdef, tsum_mul_left]
    rw [htθ, mul_assoc (d : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) d)
    have h1' : C₁ * (1 + θX) ≤ C₁ * (1 + θX + C₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₁.le
    have h2' : C₃ * (1 + Ca * C₀) * S ≤ C₃ * (1 + Ca) * S * (1 + θX + C₀) := by
      have : 1 + Ca * C₀ ≤ (1 + Ca) * (1 + θX + C₀) := by nlinarith
      calc C₃ * (1 + Ca * C₀) * S ≤ C₃ * ((1 + Ca) * (1 + θX + C₀)) * S := by gcongr
        _ = _ := by ring
    nlinarith
  · have hRall : ∀ᵐ ω ∂P, ∀ k j, ∀ {ρ : ℝ}, 0 ≤ ρ → ∀ f : NoiseTest d,
        (∀ z ∈ tsupport (f : Vec d → ℝ), ‖z‖ ≤ ρ) →
        ENNReal.ofReal |annulusGradientField hd hsym ha
          (by linarith [four_le_dyadicRadius k] : (0 : ℝ) < dyadicRadius k) (W ω)
          (Pi.single j (cutoffTest f))| ≤ ENNReal.ofReal (R k j ω) * smoothSobolevOneNorm α f :=
      ae_all_iff.2 fun k => ae_all_iff.2 fun j => hRae k j
    filter_upwards [ae_all_iff.2 hR₀ae, hRall, ae_all_iff.2 fun j => (hser j).1] with
      ω h₀ hk hsum j ρ hρ f hf
    have hb₀ := (h₀ j hρ f hf).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left (R₀ j ω) 0)) le_rfl)
    have hbk : ∑' k, ENNReal.ofReal |annulusGradientField hd hsym ha (dyadicRadius_pos k) (W ω)
        (Pi.single j (cutoffTest f))| ≤
        ENNReal.ofReal (∑' k, max (R k j ω) 0) * smoothSobolevOneNorm α f := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => le_max_right _ _) (hsum j),
        ← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum fun k => (hk k j hρ f hf).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
    refine (add_le_add hb₀ hbk).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (le_max_right _ _)
      (tsum_nonneg fun k => le_max_right _ _)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    exact Finset.single_le_sum (f := fun j => max (R₀ j ω) 0 + ∑' k, max (R k j ω) 0)
      (fun j _ => add_nonneg (le_max_right _ _) (tsum_nonneg fun k => le_max_right _ _))
      (Finset.mem_univ j)

/-- **The limit `r → ∞` along the dyadic radii** (AKM 13366-13371; filled gap). On the event of
`exists_osBound_dyadicSeries`, for every direction `j` and every test `f` with bounded support,
`G_{r_k}(f e_j)` converges as `k → ∞`, and it and its limit are at most `M ‖f‖_{W^{α,1}}`. -/
theorem exists_tendsto_cutoffGradientField_dyadicRadius (α : ℝ≥0) (w : VecNoiseSample d)
    {M : ℝ} (j : Fin d) (f : NoiseTest d) (hfin : smoothSobolevOneNorm α f ≠ ⊤)
    (h : ENNReal.ofReal |cutoffGradientField hd hsym ha (by norm_num : (0 : ℝ) < 4) w
          (Pi.single j (cutoffTest f))| +
        ∑' k, ENNReal.ofReal |annulusGradientField hd hsym ha (dyadicRadius_pos k) w
          (Pi.single j (cutoffTest f))| ≤ ENNReal.ofReal M * smoothSobolevOneNorm α f) :
    ∃ L : ℝ, Tendsto (fun k => cutoffGradientField hd hsym ha (dyadicRadius_pos k) w
        (Pi.single j (cutoffTest f))) atTop (𝓝 L) ∧
      ENNReal.ofReal |L| ≤ ENNReal.ofReal M * smoothSobolevOneNorm α f ∧
      ∀ k, ENNReal.ofReal |cutoffGradientField hd hsym ha (dyadicRadius_pos k) w
        (Pi.single j (cutoffTest f))| ≤ ENNReal.ofReal M * smoothSobolevOneNorm α f := by
  obtain ⟨L, hL, hLb, hk⟩ := exists_tendsto_partialSum_of_le
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h
  simp only [← cutoffGradientField_dyadicRadius_eq hd hsym ha] at hL hk
  exact ⟨L, hL, hLb, hk⟩

end Series

end QSH.WhiteNoise
