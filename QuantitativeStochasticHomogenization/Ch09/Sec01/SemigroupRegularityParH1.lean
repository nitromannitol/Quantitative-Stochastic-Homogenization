import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityGradient
import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityContinuity

/-!
# The solution (9.2) as a function of `H¹_par` on cylinders

Library FILL for `semigroupSolution_regular_statement` (batch b16, AKM.txt 21516–21526), piece P5a.
For `0 < t₀ < t₁` and `R > 0`, the solution `u` of (9.1) (`semigroupSolution`) with its spatial
gradient `Du` (`semigroupGradient`, piece P4) is a function of `H¹_par(B_R × [t₀, t₁])`
(`semigroupParH1`), with the same values and gradient at every point:

* `u` is bounded on `[t₀, ∞) × ℝ^d` (`exists_abs_semigroupSolution_le`, from (9.9));
* `Du` is in `L²(B_R × [t₀, t₁])` (`memLp_semigroupGradient`):
  `|Du(t, x)| ≤ M ∫_z |∇_yP(t/2, z, x)| dz`, and by Cauchy–Schwarz with the Gaussian weight of
  (E.8) (`lintegral_sq_le_mul_lintegral_div`, `lintegral_ball_sq_lintegral_gradY_le`) the square
  of the right side is integrable on balls, uniformly in time
  (`lintegral_cylinder_sq_gradY_lt_top`);
* the slices have the weak gradients of P4 (`isSolutionGradient_semigroupGradient`);
* `t ↦ ∫_{B_R} u(t, x) ψ(x) dx` is continuous by dominated convergence, `u` being continuous in
  `(t, x)` (piece P3, `continuousOn_semigroupSolution`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace SemigroupRegularity

variable {d : ℕ}

/-! ## Cauchy–Schwarz with a weight -/

private theorem sq_rpow_half (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `(∫ f)² ≤ (∫ w) ∫ f²/w` for a weight `0 < w < ∞`. -/
theorem lintegral_sq_le_mul_lintegral_div {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f w : X → ℝ≥0∞} (hf : Measurable f) (hw : Measurable w) (hw0 : ∀ z, w z ≠ 0)
    (hwt : ∀ z, w z ≠ ⊤) :
    (∫⁻ z, f z ∂μ) ^ 2 ≤ (∫⁻ z, w z ∂μ) * ∫⁻ z, f z ^ 2 / w z ∂μ := by
  set q : X → ℝ≥0∞ := fun z => w z ^ (1 / 2 : ℝ) with hq
  have hq0 : ∀ z, q z ≠ 0 := fun z h => by
    rcases ENNReal.rpow_eq_zero_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hw0 z h1
    · exact hwt z h1
  have hqt : ∀ z, q z ≠ ⊤ := fun z => ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hwt z)
  have hqm : Measurable q := hw.pow_const _
  have hpm : Measurable fun z => f z / q z := hf.div hqm
  have hpq : ∀ z, f z / q z * q z = f z := fun z => ENNReal.div_mul_cancel (hq0 z) (hqt z)
  have hq2 : ∀ z, q z ^ (2 : ℝ) = w z := fun z => by
    simp only [hq]
    rw [← ENNReal.rpow_mul]
    norm_num
  have hp2 : ∀ z, (f z / q z) ^ (2 : ℝ) = f z ^ 2 / w z := fun z => by
    rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), hq2, ENNReal.rpow_two]
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hpm.aemeasurable
    hqm.aemeasurable
  simp only [Pi.mul_apply, hpq, hp2, hq2] at hcs
  refine (pow_le_pow_left₀ (by positivity) hcs 2).trans_eq ?_
  rw [mul_pow, sq_rpow_half, sq_rpow_half, mul_comm]

/-! ## The gradient of the Green function in `L²`, first variable integrated -/

section Green

private theorem ball_subset_ball_of_le' {y : Vec d} {r r' : ℝ} (h : r ≤ r') :
    ball y r ⊆ ball y r' :=
  fun x hx => show euclideanNorm (x - y) < r' from lt_of_lt_of_le hx h

private theorem ofReal_euclideanNorm_sq (v : Vec d) :
    ENNReal.ofReal (euclideanNorm v) ^ 2 = ENNReal.ofReal (euclideanSq v) := by
  have h0 : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_pow h0, ← euclideanSq_eq_euclideanNorm_sq]

/-- **(E.8) for the square of the first-variable integral**: for `τ ∈ [τ₀, τ₁]` and every ball
`B_{√τ₀/4}(y)`, `∫_{B} (∫_z |∇_yP(τ, z, x)| dz)² dx ≤ |B_{√τ₁/4}| (K/√τ₀)²`. Cauchy–Schwarz in `z`
with the weight `w(z) = e^{-|z-y|²/(8Λτ)}` and the ball bound `exists_greenGradient_ball_bound`. -/
theorem lintegral_ball_sq_lintegral_gradY_le {Λ : ℝ} (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG DyG →
      Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) →
      ∀ τ₀ τ₁ τ : ℝ, 0 < τ₀ → τ ∈ Icc τ₀ τ₁ → ∀ y : Vec d,
        ∫⁻ x in ball y (Real.sqrt τ₀ / 4),
            (∫⁻ z, ENNReal.ofReal (euclideanNorm (DyG τ z x))) ^ 2 ≤
          ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ₁ / 4)) *
            (K / Real.sqrt τ₀) ^ 2) := by
  obtain ⟨K, hK, hb⟩ := exists_greenGradient_ball_bound hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  set β := (2 * Λ)⁻¹ with hβ
  have hβ0 : 0 < β := by positivity
  set κ := (4 * Real.pi / β) ^ ((d : ℝ) / 2) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨K * κ, by positivity, ?_⟩
  intro a G DxG DyG hG hm hY τ₀ τ₁ τ hτ₀ hτ y
  have hτ0 : 0 < τ := hτ₀.trans_le hτ.1
  set r := Real.sqrt τ / 4 with hr
  set r0 := Real.sqrt τ₀ / 4 with hr0
  have hr0r : r0 ≤ r := by
    rw [hr, hr0]; gcongr; exact hτ.1
  set V := volume.real (ball (0 : Vec d) r) with hV
  set V1 := volume.real (ball (0 : Vec d) (Real.sqrt τ₁ / 4)) with hV1
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hVV1 : V ≤ V1 := by
    refine measureReal_mono (ball_subset_ball_of_le' ?_) (volume_ball_ne_top' 0 _)
    rw [hr]; gcongr; exact hτ.2
  set E : Vec d → ℝ := fun z => Real.exp (-β * euclideanSq (z - y) / (4 * τ)) with hE
  have hE0 : ∀ z, 0 < E z := fun z => Real.exp_pos _
  set c := K * τ ^ (-(d : ℝ) / 2) / Real.sqrt τ with hc
  have hc0 : 0 ≤ c := by positivity
  set Wr := (4 * Real.pi * τ / β) ^ ((d : ℝ) / 2) with hWr
  set F : Vec d → Vec d → ℝ≥0∞ := fun z x => ENNReal.ofReal (euclideanNorm (DyG τ z x)) with hF
  have hFm : Measurable (fun q : Vec d × Vec d => F q.1 q.2) :=
    ENNReal.measurable_ofReal.comp (continuous_euclideanNorm_vec.measurable.comp
      (hm.comp (measurable_const.prodMk measurable_id)))
  set w : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (E z) with hw
  have hEm : Measurable E := Real.continuous_exp.measurable.comp
    ((measurable_const.mul ((continuous_euclideanSq.comp
      (continuous_id.sub continuous_const)).measurable)).div_const _)
  have hwm : Measurable w := ENNReal.measurable_ofReal.comp hEm
  have hw0 : ∀ z, w z ≠ 0 := fun z => by
    simp only [hw, ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hE0 z
  have hwt : ∀ z, w z ≠ ⊤ := fun z => ENNReal.ofReal_ne_top
  have hW : ∫⁻ z, w z = ENNReal.ofReal Wr := lintegral_exp_neg_euclideanSq_sub hβ0 hτ0 y
  -- Cauchy–Schwarz at each `x`
  have h1 : ∀ x, (∫⁻ z, F z x) ^ 2 ≤ ENNReal.ofReal Wr * ∫⁻ z, F z x ^ 2 / w z := fun x => by
    rw [← hW]
    exact lintegral_sq_le_mul_lintegral_div volume
      (hFm.comp (measurable_id.prodMk measurable_const)) hwm hw0 hwt
  -- the ball bound for each `z`
  have h2 : ∀ z, (∫⁻ x in ball y r0, F z x ^ 2) / w z ≤ ENNReal.ofReal (V * c ^ 2 * E z) := by
    intro z
    have hb' := hb a G DxG DyG hG hm hY τ hτ0 z y
    rw [← hV] at hb'
    calc (∫⁻ x in ball y r0, F z x ^ 2) / w z
        ≤ (∫⁻ x in ball y r, ENNReal.ofReal (euclideanSq (DyG τ z x))) / w z := by
          gcongr ?_ / _
          refine (lintegral_mono_set (ball_subset_ball_of_le' hr0r)).trans_eq ?_
          simp only [hF, ofReal_euclideanNorm_sq]
      _ ≤ ENNReal.ofReal (V * (c * E z) ^ 2) / ENNReal.ofReal (E z) := by
          gcongr
          refine hb'.trans_eq (congrArg ENNReal.ofReal ?_)
          rw [hc, hE]
          ring
      _ = ENNReal.ofReal (V * c ^ 2 * E z) := by
          rw [← ENNReal.ofReal_div_of_pos (hE0 z)]
          congr 1
          have := (hE0 z).ne'
          field_simp
  have hFxm : Measurable (fun q : Vec d × Vec d => F q.2 q.1 ^ 2 / w q.2) :=
    ((hFm.comp measurable_swap).pow_const 2).div (hwm.comp measurable_snd)
  calc ∫⁻ x in ball y r0, (∫⁻ z, F z x) ^ 2
      ≤ ∫⁻ x in ball y r0, ENNReal.ofReal Wr * ∫⁻ z, F z x ^ 2 / w z := lintegral_mono fun x => h1 x
    _ = ENNReal.ofReal Wr * ∫⁻ z, (∫⁻ x in ball y r0, F z x ^ 2) / w z := by
        rw [lintegral_const_mul _ hFxm.lintegral_prod_right',
          lintegral_lintegral_swap hFxm.aemeasurable]
        congr 1
        refine lintegral_congr fun z => ?_
        simp only [div_eq_mul_inv]
        exact lintegral_mul_const _
          ((hFm.comp (measurable_const.prodMk measurable_id)).pow_const 2)
    _ ≤ ENNReal.ofReal Wr * ∫⁻ z, ENNReal.ofReal (V * c ^ 2 * E z) := by
        gcongr with z
        exact h2 z
    _ = ENNReal.ofReal (V * (Wr * c) ^ 2) := by
        simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ V * c ^ 2)]
        rw [lintegral_const_mul _ hwm, hW, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (V1 * (K * κ / Real.sqrt τ₀) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hWc : Wr * c = K * κ / Real.sqrt τ := by
          rw [hWr, hc, hκ, show 4 * Real.pi * τ / β = (4 * Real.pi / β) * τ by ring,
            Real.mul_rpow (by positivity) hτ0.le, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
            Real.rpow_neg hτ0.le]
          have : τ ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hτ0 _).ne'
          field_simp
        rw [hWc]
        have hs : Real.sqrt τ₀ ≤ Real.sqrt τ := Real.sqrt_le_sqrt hτ.1
        have hs0 : 0 < Real.sqrt τ₀ := Real.sqrt_pos.2 hτ₀
        have hq : K * κ / Real.sqrt τ ≤ K * κ / Real.sqrt τ₀ :=
          div_le_div_of_nonneg_left (by positivity) hs0 hs
        have hq0 : 0 ≤ K * κ / Real.sqrt τ := by positivity
        exact mul_le_mul hVV1 (pow_le_pow_left₀ hq0 hq 2) (by positivity)
          (hV0.trans hVV1)

end Green

/-! ## The solution (9.2) on a cylinder -/

section Solution

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- `u` is bounded on `[t₀, ∞) × ℝ^d`. -/
theorem exists_abs_semigroupSolution_le_of_le (hE1 : propositionE1_statement d Λ)
    (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ) {t₀ : ℝ}
    (ht₀ : 0 < t₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, t₀ ≤ t → ∀ x : Vec d, |semigroupSolution g DyG a t x| ≤ M := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, le_rfl, fun t _ x => by simp [semigroupSolution, dot]⟩
  obtain ⟨C, hC0, hC⟩ := exists_abs_semigroupSolution_le hE1 (one_le_of_coefficientField hd a)
  refine ⟨C / Real.sqrt t₀, by positivity, fun t ht x => ?_⟩
  refine (hC P g G DxG DyG hD a t (ht₀.trans_le ht) x).trans ?_
  exact div_le_div_of_nonneg_left hC0.le (Real.sqrt_pos.2 ht₀) (Real.sqrt_le_sqrt ht)

private theorem volume_ball_prod_Icc_ne_top (R t₀ t₁ : ℝ) :
    volume (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (volume_ball_ne_top' 0 R) (by rw [Real.volume_Icc]; exact
    ENNReal.ofReal_ne_top)

private theorem norm_le_euclideanNorm (x : Vec d) : ‖x‖ ≤ euclideanNorm x :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]; exact abs_apply_le_euclideanNorm'' x i

private theorem ball_subset_closedBall' (R : ℝ) :
    ball (0 : Vec d) R ⊆ Metric.closedBall (0 : Vec d) R := fun x hx => by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx' : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at hx'
  exact (norm_le_euclideanNorm x).trans hx'.le

/-- **The square of the first-variable integral of `∇_yP` on a cylinder**: for a measurable time
change `θ` with `θ(t) ∈ [τ₀, τ₁]`, `τ₀ > 0`, on `[t₀, t₁]`,
`∫_{B_R × [t₀, t₁]} (∫_z |∇_yP(θ(t), z, x)| dz)² dx dt < ∞` (`lintegral_ball_sq_lintegral_gradY_le`
on a finite cover of `B_R` by balls of radius `√τ₀/4`). -/
theorem lintegral_cylinder_sq_gradY_lt_top (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ) (R : ℝ)
    {t₀ t₁ τ₀ τ₁ : ℝ} {θ : ℝ → ℝ} (hθ : Measurable θ) (hτ₀ : 0 < τ₀)
    (hθI : ∀ t ∈ Icc t₀ t₁, θ t ∈ Icc τ₀ τ₁) :
    ∫⁻ q in ball (0 : Vec d) R ×ˢ Icc t₀ t₁,
      (∫⁻ z, ENNReal.ofReal (euclideanNorm (DyG a (θ q.2) z q.1))) ^ 2 < ⊤ := by
  obtain ⟨K, -, hK⟩ := lintegral_ball_sq_lintegral_gradY_le hE1 hΛ
  have hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG a p.1 p.2.1 p.2.2) :=
    hD.measurable_gradY.comp (measurable_const.prodMk measurable_id)
  set B := ball (0 : Vec d) R
  set I := Icc t₀ t₁
  set H : Vec d × ℝ → ℝ≥0∞ := fun q =>
    (∫⁻ z, ENNReal.ofReal (euclideanNorm (DyG a (θ q.2) z q.1))) ^ 2 with hH
  have hHm : Measurable H := by
    refine Measurable.pow_const ?_ 2
    exact (ENNReal.measurable_ofReal.comp (continuous_euclideanNorm_vec.measurable.comp
      (hD.measurable_gradY.comp (measurable_const.prodMk
        ((hθ.comp measurable_fst.snd).prodMk (measurable_snd.prodMk
          measurable_fst.fst)))))).lintegral_prod_right'
  -- a finite cover of `B` by balls of radius `√τ₀/4`
  set r0 := Real.sqrt τ₀ / 4 with hr0
  have hr0p : 0 < r0 := by positivity
  obtain ⟨T, hT⟩ := (isCompact_closedBall (0 : Vec d) R).elim_finite_subcover
    (fun y : Vec d => ball y r0) (fun y => isOpen_ball y r0)
    fun x _ => mem_iUnion.2 ⟨x, show euclideanNorm (x - x) < r0 by
      rw [sub_self]; simpa [euclideanNorm, euclideanSq, dot] using hr0p⟩
  set cst := ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ₁ / 4)) *
    (K / Real.sqrt τ₀) ^ 2) with hcst
  have hslice : ∀ t ∈ I, ∫⁻ x in B, H (x, t) ≤ T.card * cst := by
    intro t ht
    calc ∫⁻ x in B, H (x, t)
        ≤ ∫⁻ x in ⋃ y : T, ball (y : Vec d) r0, H (x, t) := by
          refine lintegral_mono_set fun x hx => ?_
          obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hT (ball_subset_closedBall' R hx))
          exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩
      _ ≤ ∑' y : T, ∫⁻ x in ball (y : Vec d) r0, H (x, t) := lintegral_iUnion_le _ _
      _ = ∑ y : T, ∫⁻ x in ball (y : Vec d) r0, H (x, t) := tsum_fintype _
      _ ≤ ∑ _y : T, cst := Finset.sum_le_sum fun y _ =>
          hK a (G a) (DxG a) (DyG a) (hD.green a) hm (hD.sliceGradY a) τ₀ τ₁ (θ t) hτ₀
            (hθI t ht) y
      _ = T.card * cst := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  show ∫⁻ q in B ×ˢ I, H q < ⊤
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hHm.aemeasurable]
  calc ∫⁻ t in I, ∫⁻ x in B, H (x, t)
      ≤ ∫⁻ t in I, (T.card : ℝ≥0∞) * cst := setLIntegral_mono' measurableSet_Icc hslice
    _ < ⊤ := by
        rw [setLIntegral_const, Real.volume_Icc]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
          ENNReal.ofReal_lt_top

/-- **`Du ∈ L²(B_R × [t₀, t₁])`.** -/
theorem memLp_semigroupGradient (hE1 : propositionE1_statement d Λ)
    (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ) (R : ℝ) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (i : Fin d) :
    MemLp (fun z : Vec d × ℝ => semigroupGradient g DyG a z.2 z.1 i) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) := by
  have hd : 0 < d := Fin.pos i
  have hΛ := one_le_of_coefficientField hd a
  obtain ⟨M, hM0, hM⟩ := exists_abs_semigroupSolution_le_of_le hE1 hD a (half_pos ht₀)
  have hDm : Measurable (fun z : Vec d × ℝ => semigroupGradient g DyG a z.2 z.1 i) :=
    (measurable_pi_apply i).comp ((measurable_semigroupGradient hD).comp
      (measurable_const.prodMk (measurable_snd.prodMk measurable_fst)))
  rw [memLp_two_iff_integrable_sq hDm.aestronglyMeasurable]
  refine ⟨(hDm.pow_const 2).aestronglyMeasurable, ?_⟩
  set B := ball (0 : Vec d) R
  set I := Icc t₀ t₁
  set F : ℝ → Vec d → Vec d → ℝ≥0∞ := fun τ z x => ENNReal.ofReal (euclideanNorm (DyG a τ z x))
    with hF
  have hpt : ∀ q ∈ B ×ˢ I, ‖semigroupGradient g DyG a q.2 q.1 i ^ 2‖ₑ ≤
      ENNReal.ofReal M ^ 2 * (∫⁻ z, F (q.2 / 2) z q.1) ^ 2 := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    have htt : t₀ / 2 ≤ t / 2 := by linarith [ht.1]
    have he : ‖semigroupGradient g DyG a t x i‖ₑ ≤ ENNReal.ofReal M * ∫⁻ z, F (t / 2) z x := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z => ?_
      rw [enorm_mul, Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hM _ htt z))
        (ENNReal.ofReal_le_ofReal (abs_apply_le_euclideanNorm'' _ _))
    rw [enorm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) he 2
  have hHm : Measurable (fun q : Vec d × ℝ => (∫⁻ z, F (q.2 / 2) z q.1) ^ 2) := by
    refine Measurable.pow_const ?_ 2
    exact (ENNReal.measurable_ofReal.comp (continuous_euclideanNorm_vec.measurable.comp
      (hD.measurable_gradY.comp (measurable_const.prodMk
        ((measurable_fst.snd.div_const 2).prodMk (measurable_snd.prodMk
          measurable_fst.fst)))))).lintegral_prod_right'
  have hcyl := lintegral_cylinder_sq_gradY_lt_top hE1 hΛ hD a R (t₀ := t₀) (t₁ := t₁)
    (θ := fun t => t / 2) (measurable_id.div_const 2) (half_pos ht₀)
    (τ₁ := t₁ / 2) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  show ∫⁻ q in B ×ˢ I, ‖semigroupGradient g DyG a q.2 q.1 i ^ 2‖ₑ < ⊤
  calc ∫⁻ q in B ×ˢ I, ‖semigroupGradient g DyG a q.2 q.1 i ^ 2‖ₑ
      ≤ ∫⁻ q in B ×ˢ I, ENNReal.ofReal M ^ 2 * (∫⁻ z, F (q.2 / 2) z q.1) ^ 2 :=
        setLIntegral_mono' ((isOpen_ball 0 R).measurableSet.prod measurableSet_Icc) hpt
    _ = ENNReal.ofReal M ^ 2 * ∫⁻ q in B ×ˢ I, (∫⁻ z, F (q.2 / 2) z q.1) ^ 2 :=
        lintegral_const_mul _ hHm
    _ < ⊤ := ENNReal.mul_lt_top (by simp) hcyl

private theorem hasWeakGradientOn_of_univ {U : Set (Vec d)} {f : Vec d → ℝ}
    {Df : Vec d → Vec d} (h : HasWeakGradient univ f Df) : PDE.HasWeakGradientOn U f Df := by
  intro i φ hφ hc hs
  have e := (h i).2.2 φ ⟨hφ, hc, subset_univ _⟩
  rw [Measure.restrict_univ] at e
  have h1 : ∫ x in U, f x * (fderiv ℝ φ x) (PDE.basisVec i) =
      ∫ x, f x * coordinateDerivative i φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      show f x * coordinateDerivative i φ x = 0
      rw [coordinateDerivative_eq_zero_of_notMem_tsupport (fun h' => hx (hs h')) i, mul_zero]
  have h2 : ∫ x in U, Df x i * φ x = ∫ x, Df x i * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h' => hx (hs h')), mul_zero]
  rw [h1, h2]
  exact e

/-- **The solution (9.2) as a function of `H¹_par(B_R × [t₀, t₁])`**, `0 < t₀`: values
`u(t, x)` and gradient `Du(t, x)` (`semigroupGradient`) at every point. -/
def semigroupParH1 (hE1 : propositionE1_statement d Λ) (hD : IsSemigroupDecayData P g G DxG DyG)
    (a : CoefficientField d Λ) (R : ℝ) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) :
    PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁) where
  toFun z := semigroupSolution g DyG a z.2 z.1
  grad z := semigroupGradient g DyG a z.2 z.1
  memL2 := by
    obtain ⟨M, -, hM⟩ := exists_abs_semigroupSolution_le_of_le hE1 hD a ht₀
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ×ˢ Icc t₀ t₁)) :=
      isFiniteMeasure_restrict.2 (volume_ball_prod_Icc_ne_top R t₀ t₁)
    refine MemLp.of_bound (((measurable_semigroupSolution hD a).comp
      (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable) M
      (ae_restrict_of_forall_mem ((isOpen_ball 0 R).measurableSet.prod measurableSet_Icc)
        fun z hz => ?_)
    rw [Real.norm_eq_abs]
    exact hM z.2 hz.2.1 z.1
  gradMemL2 i := memLp_semigroupGradient hE1 hD a R ht₀ i
  sliceWeakGradient := by
    have hsg : ∀ (a : CoefficientField d Λ) (s t : ℝ), 0 < s → s < t → ∀ x : Vec d,
        semigroupSolution g DyG a t x = ∫ z, G a (t - s) x z * semigroupSolution g DyG a s z :=
      fun a s t hs hst x => semigroupSolution_semigroup hE1 hD a hs hst x
    have hSG := isSolutionGradient_semigroupGradient hE1 hD hsg
    refine ae_restrict_of_forall_mem measurableSet_Icc fun t ht => ?_
    exact hasWeakGradientOn_of_univ ((hSG.1 a).2 t (ht₀.trans_le ht.1))
  sliceL2loc t ht K hK _ := by
    obtain ⟨M, -, hM⟩ := exists_abs_semigroupSolution_le_of_le hE1 hD a ht₀
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    refine MemLp.of_bound ((measurable_semigroupSolution hD a).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable M
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact hM t ht.1 x
  weakCont ψ hψ := by
    obtain ⟨M, hM0, hM⟩ := exists_abs_semigroupSolution_le_of_le hE1 hD a ht₀
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.2 (volume_ball_ne_top' 0 R)
    have hψi : Integrable ψ (volume.restrict (ball (0 : Vec d) R)) :=
      hψ.1.integrable one_le_two
    have hc := continuousOn_semigroupSolution hE1 hD a
    refine continuousOn_of_dominated (bound := fun x => M * |ψ x|) (fun t ht => ?_)
      (fun t ht => Eventually.of_forall fun x => ?_) (hψi.abs.const_mul M)
      (Eventually.of_forall fun x => ?_)
    · exact ((continuous_semigroupSolution hE1 hD a (ht₀.trans_le ht.1)).aestronglyMeasurable).mul
        hψi.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM t ht.1 x) (abs_nonneg _)
    · refine ContinuousOn.mul ?_ continuousOn_const
      exact hc.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht => ⟨show (0 : ℝ) < t from ht₀.trans_le ht.1, mem_univ _⟩

theorem semigroupParH1_toFun (hE1 : propositionE1_statement d Λ)
    (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ) (R : ℝ) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (z : Vec d × ℝ) :
    (semigroupParH1 (t₁ := t₁) hE1 hD a R ht₀).toFun z = semigroupSolution g DyG a z.2 z.1 :=
  rfl

theorem semigroupParH1_grad (hE1 : propositionE1_statement d Λ)
    (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ) (R : ℝ) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (z : Vec d × ℝ) :
    (semigroupParH1 (t₁ := t₁) hE1 hD a R ht₀).grad z = semigroupGradient g DyG a z.2 z.1 :=
  rfl

end Solution

end SemigroupRegularity

end QSH
