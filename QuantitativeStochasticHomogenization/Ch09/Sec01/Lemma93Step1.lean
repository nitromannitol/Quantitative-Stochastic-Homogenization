import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Step1Local
import QuantitativeStochasticHomogenization.AppE.GreenHolderGainStatement
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Setup
import QuantitativeStochasticHomogenization.AppC.GehringIntegration

/-!
# Lemma 9.3, Step 1: the estimate (9.15)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.3, Step 1 (AKM.txt 21726-21790). From the Duhamel
identity (9.16) (`greenDuhamel_statement`, with the time argument `t − s`, erratum 9.16-t), the
integrand vanishes where the two fields agree, so only `z ∉ B_{3r}(x)` contributes; for each time
`s` the integral over `ℝ^d \ B_{3r}(x)` is bounded by covering it with balls and Hölder's
inequality on each ball (`lintegral_mul_le_of_balls`):

* `s ∈ (0, t/2]` (the printed computation): balls of radius `√s/4`, the bound (9.9) for both
  gradients (Lemma 8.2 and (E.8), `exists_greenGradient_ball_bound`);
* `s ∈ (t/2, t)` (row 9.16-t2): balls of radius `√(t − s)/16`, (9.9) for `∇_z P(t − s, y, ·)` and
  Lemmas 8.1-8.2 with the interior Hölder gain of the Green function (`greenHolderGain_statement`)
  for `∇_z P_{x',r}(s, x, ·)`, which gives the integrable factor `(t − s)^{γ/2 − 1}`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

/-- The Gaussian factors of the covering: with `A = |x − z'|² ⩾ 4r²`, `B = |y − z'|²` and
`|x − y|² ⩽ 2A + 2B`, for `σ, τ ⩽ t`,
`e^{−B/(8Λτ)} e^{−A/(8Λσ)} ⩽ e^{−r²/(4Λσ)} e^{−|x−y|²/(32Λt)} e^{−B/(16Λτ)}`. -/
theorem gaussian_pair_le_s1 {Λ σ τ t r A B X : ℝ} (hΛ : 0 < Λ) (hσ : 0 < σ) (hτ : 0 < τ)
    (hσt : σ ≤ t) (hτt : τ ≤ t) (hA : 4 * r ^ 2 ≤ A) (hB : 0 ≤ B) (hX : X ≤ 2 * A + 2 * B) :
    Real.exp (-B / (8 * Λ * τ)) * Real.exp (-A / (8 * Λ * σ)) ≤
      Real.exp (-r ^ 2 / (4 * Λ * σ)) * Real.exp (-X / (32 * Λ * t)) *
        Real.exp (-B / (16 * Λ * τ)) := by
  have ht : 0 < t := hσ.trans_le hσt
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 1 / (16 * Λ * σ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 / (16 * Λ * τ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / (16 * Λ * t) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hw0 : 0 < w := by rw [hw]; positivity
  have hpw : w ≤ p := by
    rw [hp, hw]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have hqw : w ≤ q := by
    rw [hq, hw]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have e1 : -B / (8 * Λ * τ) = -2 * B * q := by rw [hq]; field_simp; ring
  have e2 : -A / (8 * Λ * σ) = -2 * A * p := by rw [hp]; field_simp; ring
  have e3 : -r ^ 2 / (4 * Λ * σ) = -4 * r ^ 2 * p := by rw [hp]; field_simp; ring
  have e4 : -X / (32 * Λ * t) = -X * w / 2 := by rw [hw]; field_simp; ring
  have e5 : -B / (16 * Λ * τ) = -B * q := by rw [hq]; field_simp
  rw [e1, e2, e3, e4, e5, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : 4 * r ^ 2 * p ≤ A * p := mul_le_mul_of_nonneg_right hA hp0.le
  have h2 : A * w ≤ A * p := mul_le_mul_of_nonneg_left hpw hA0
  have h3 : B * w ≤ B * q := mul_le_mul_of_nonneg_left hqw hB
  have h4 : X * w ≤ (2 * A + 2 * B) * w := mul_le_mul_of_nonneg_right hX hw0.le
  nlinarith

/-- `e^{−α|v|²/(4τ)} = e^{−|v|²/(8Λτ)}` for `α = (2Λ)⁻¹`. -/
theorem exp_two_inv_eq_s1 (Λ S τ : ℝ) :
    Real.exp (-(2 * Λ)⁻¹ * S / (4 * τ)) = Real.exp (-S / (8 * Λ * τ)) := by
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, show 8 * Λ * τ = 2 * Λ * (4 * τ) by ring, mul_inv]
  ring

/-- `τ^{-d/2} = ((√τ)^d)⁻¹`. -/
theorem rpow_neg_half_eq_s1 {τ : ℝ} (hτ : 0 < τ) :
    τ ^ (-(d : ℝ) / 2) = ((Real.sqrt τ) ^ d)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le, ← Real.rpow_neg hτ.le]
  congr 1
  ring

/-- `τ^{d/2} = (√τ)^d`. -/
theorem rpow_half_eq_s1 {τ : ℝ} (hτ : 0 < τ) :
    τ ^ ((d : ℝ) / 2) = (Real.sqrt τ) ^ d := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
  congr 1
  ring

/-- `(V X²)^{1/2} = √V X` in `ℝ≥0∞`. -/
theorem ofReal_rpow_half_s1 {V X : ℝ} (hV : 0 ≤ V) (hX : 0 ≤ X) :
    ENNReal.ofReal (V * X ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt V * X) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hV, Real.sqrt_sq hX]

/-- `|B_R| = ofReal |B_R|.real`. -/
theorem volume_ball_eq_ofReal_s1 (z : Vec d) (R : ℝ) :
    volume (ball z R) = ENNReal.ofReal (volume.real (ball z R)) := by
  rw [measureReal_def, ENNReal.ofReal_toReal (volume_ball_ne_top' z R)]

/-- `|u − v|² ⩽ 2|u|² + 2|v|²`. -/
theorem euclideanSq_sub_le_s1 (u v : Vec d) :
    euclideanSq (u - v) ≤ 2 * euclideanSq u + 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i + v i)]

theorem ball_subset_ball_s1 (z : Vec d) {R R' : ℝ} (h : R ≤ R') : ball z R ⊆ ball z R' :=
  fun _ hw => lt_of_lt_of_le hw h

/-- In dimension `0` the complement of a ball of positive radius is empty. -/
theorem compl_ball_eq_empty_s1 (hd : d = 0) (x : Vec d) {r : ℝ} (hr : 0 < r) :
    (ball x r)ᶜ = ∅ := by
  subst hd
  ext z
  simp [ball, euclideanNorm, euclideanSq, dot, hr]

/-- The reflection `s ↦ t − s` maps `(t/2, t)` onto `(0, t/2)`. -/
theorem lintegral_Ioo_comp_sub_s1 (φ : ℝ → ℝ≥0∞) (t : ℝ) :
    ∫⁻ s in Ioo (t / 2) t, φ (t - s) = ∫⁻ τ in Ioo 0 (t / 2), φ τ := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  calc ∫⁻ s, (Ioo (t / 2) t).indicator (fun s => φ (t - s)) s
      = ∫⁻ s, (Ioo 0 (t / 2)).indicator φ (t - s) := by
        refine lintegral_congr fun s => ?_
        by_cases h : s ∈ Ioo (t / 2) t
        · have h' : t - s ∈ Ioo 0 (t / 2) := ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [indicator_of_mem h, indicator_of_mem h']
        · have h' : t - s ∉ Ioo 0 (t / 2) := fun h' => h ⟨by linarith [h'.2], by linarith [h'.1]⟩
          rw [indicator_of_notMem h, indicator_of_notMem h']
    _ = ∫⁻ τ, (Ioo 0 (t / 2)).indicator φ τ := lintegral_sub_left_eq_self _ t

/-! ## The covering of `ℝ^d \ B_{3r}(x)` -/

/-- **The covering with Gaussian ball bounds** (AKM.txt 21750-21780): if, for every `z'` with
`|x − z'| ⩾ 2r`, the product of the `L²(B_R(z'))` norms of `f` and `g` is at most
`|B_R| c e^{−|y−z'|²/(8Λτ)} e^{−|x−z'|²/(8Λσ)}` (`R ⩽ r`, `σ, τ ⩽ t`), then
`∫_{ℝ^d \ B_{3r}(x)} f g ⩽ c (16πΛ)^{d/2} τ^{d/2} e^{−r²/(4Λσ)} e^{−|x−y|²/(32Λt)}`. -/
theorem lintegral_compl_ball_mul_le_s1 {f g : Vec d → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) {Λ r R σ τ t c : ℝ} (hΛ : 0 < Λ) (hR : 0 < R) (hRr : R ≤ r)
    (hσ : 0 < σ) (hτ : 0 < τ) (hσt : σ ≤ t) (hτt : τ ≤ t) (hc : 0 ≤ c) (x y : Vec d)
    (hb : ∀ z', 2 * r ≤ euclideanNorm (x - z') →
      (∫⁻ z in ball z' R, f z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        (∫⁻ z in ball z' R, g z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          volume (ball (0 : Vec d) R) * ENNReal.ofReal (c *
            Real.exp (-euclideanSq (y - z') / (8 * Λ * τ)) *
              Real.exp (-euclideanSq (x - z') / (8 * Λ * σ)))) :
    ∫⁻ z in (ball x (3 * r))ᶜ, f z * g z ≤
      ENNReal.ofReal (c * (Real.pi * (16 * Λ)) ^ ((d : ℝ) / 2) * τ ^ ((d : ℝ) / 2) *
        Real.exp (-r ^ 2 / (4 * Λ * σ)) * Real.exp (-euclideanSq (x - y) / (32 * Λ * t))) := by
  have hr : 0 < r := hR.trans_le hRr
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = c * Real.exp (-r ^ 2 / (4 * Λ * σ)) *
      Real.exp (-euclideanSq (x - y) / (32 * Λ * t)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hK : (0 : ℝ) < 16 * Λ := by positivity
  obtain ⟨hint, hval⟩ := integral_gaussian_l93 (d := d) hK hτ E 0 y
  have hA : MeasurableSet ((ball x (3 * r))ᶜ) := (measurableSet_ball' x _).compl
  have hcov := lintegral_mul_le_of_balls hf hg hA hR
    (fun z' => volume (ball (0 : Vec d) R) *
      ENNReal.ofReal (E * Real.exp (-(0 + euclideanSq (z' - y)) / (16 * Λ * τ)))) ?_
  · rw [lintegral_const_mul' _ _ (volume_ball_ne_top' _ _),
      ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun z' => by positivity), hval,
      ENNReal.mul_le_mul_iff_right (volume_ball_ne_zero' 0 hR) (volume_ball_ne_top' 0 R)] at hcov
    refine hcov.trans (le_of_eq ?_)
    congr 1
    rw [hE, neg_zero, zero_div, Real.exp_zero, mul_one]
    ring
  · rintro z' ⟨z, hz1, hz2⟩
    have hz1' : euclideanNorm (z - z') < R := hz1
    have hz2' : 3 * r ≤ euclideanNorm (z - x) := not_lt.1 hz2
    have htri : euclideanNorm (z - x) ≤ euclideanNorm (z - z') + euclideanNorm (z' - x) := by
      have h := euclideanNorm_add_le' (z - z') (z' - x)
      rwa [sub_add_sub_cancel] at h
    have hdist : 2 * r ≤ euclideanNorm (x - z') := by
      rw [euclideanNorm_sub_comm]
      linarith
    refine (hb z' hdist).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_))
    have hAsq : 4 * r ^ 2 ≤ euclideanSq (x - z') := by
      have h1 : euclideanNorm (x - z') ^ 2 = euclideanSq (x - z') :=
        Real.sq_sqrt (euclideanSq_nonneg' _)
      nlinarith
    have hX : euclideanSq (x - y) ≤ 2 * euclideanSq (x - z') + 2 * euclideanSq (y - z') := by
      have h := euclideanSq_sub_le_s1 (x - z') (y - z')
      rw [sub_sub_sub_cancel_right] at h
      linarith
    have hgp := gaussian_pair_le_s1 hΛ hσ hτ hσt hτt hAsq (euclideanSq_nonneg' (y - z')) hX
    rw [zero_add, euclideanSq_sub_comm z' y, hE]
    calc c * Real.exp (-euclideanSq (y - z') / (8 * Λ * τ)) *
          Real.exp (-euclideanSq (x - z') / (8 * Λ * σ))
        = c * (Real.exp (-euclideanSq (y - z') / (8 * Λ * τ)) *
          Real.exp (-euclideanSq (x - z') / (8 * Λ * σ))) := by ring
      _ ≤ c * (Real.exp (-r ^ 2 / (4 * Λ * σ)) * Real.exp (-euclideanSq (x - y) / (32 * Λ * t)) *
          Real.exp (-euclideanSq (y - z') / (16 * Λ * τ))) := mul_le_mul_of_nonneg_left hgp hc
      _ = _ := by ring

/-! ## Small times `s ∈ (0, t/2]` (the printed computation) -/

/-- The time factor of the printed computation: for `0 < s ⩽ t/2` and `t ⩽ r²`,
`K² (√(t−s))^d / s^d / (√(t−s) √s) e^{−r²/(4Λs)} ⩽ √2 K² (d+1)! (8Λ)^{d+1} t^{-d/2-1} e^{−r²/(8Λt)}`
(`s^{-m} e^{-β/s} ⩽ m! β^{-m}` with `β = r²/(8Λ) ⩾ t/(8Λ)`). -/
theorem small_time_factor_le_s1 {Λ K r s t : ℝ} (hΛ : 0 < Λ) (hs : 0 < s) (hst : s ≤ t / 2)
    (htr : t ≤ r ^ 2) :
    K ^ 2 * Real.sqrt (t - s) ^ d / (Real.sqrt s ^ d) ^ 2 / (Real.sqrt (t - s) * Real.sqrt s) *
        Real.exp (-r ^ 2 / (4 * Λ * s)) ≤
      Real.sqrt 2 * K ^ 2 * ((d + 1).factorial : ℝ) * (8 * Λ) ^ (d + 1) *
        (Real.sqrt t ^ d)⁻¹ / t * Real.exp (-r ^ 2 / (8 * Λ * t)) := by
  have ht : 0 < t := by linarith
  have hτ : 0 < t - s := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = Real.sqrt (t - s) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.sqrt s := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = Real.sqrt t := ⟨_, rfl⟩
  rw [← ha, ← hb, ← hT]
  have ha0 : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 hτ
  have hb0 : 0 < b := by rw [hb]; exact Real.sqrt_pos.2 hs
  have hT0 : 0 < T := by rw [hT]; exact Real.sqrt_pos.2 ht
  have hb2 : b ^ 2 = s := by rw [hb]; exact Real.sq_sqrt hs.le
  have hT2 : T ^ 2 = t := by rw [hT]; exact Real.sq_sqrt ht.le
  have haT : a ≤ T := by rw [ha, hT]; exact Real.sqrt_le_sqrt (by linarith)
  have hbT : b ≤ T := by rw [hb, hT]; exact Real.sqrt_le_sqrt (by linarith)
  have haT2 : T ≤ Real.sqrt 2 * a := by
    rw [ha, hT, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  obtain ⟨β, hβ⟩ : ∃ β, β = r ^ 2 / (8 * Λ) := ⟨_, rfl⟩
  have hr2 : 0 < r ^ 2 := lt_of_lt_of_le ht htr
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβt : t / (8 * Λ) ≤ β := by rw [hβ]; exact div_le_div_of_nonneg_right htr (by positivity)
  have hexp : Real.exp (-r ^ 2 / (4 * Λ * s)) = Real.exp (-β / s) * Real.exp (-β / s) := by
    rw [← Real.exp_add, hβ]; congr 1; field_simp; ring
  have hexp2 : Real.exp (-r ^ 2 / (8 * Λ * t)) = Real.exp (-β / t) := by
    rw [hβ]; congr 1; field_simp
  have hexp3 : Real.exp (-β / s) ≤ Real.exp (-β / t) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hβ0.le hs (by linarith)
  -- `s^{-(d+1)} e^{-β/s} ⩽ (d+1)! β^{-(d+1)}`
  have hfac : (β / s) ^ (d + 1) * Real.exp (-β / s) ≤ ((d + 1).factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp _ (div_nonneg hβ0.le hs.le) (d + 1)
    rw [div_le_iff₀ (by positivity)] at h
    calc (β / s) ^ (d + 1) * Real.exp (-β / s)
        ≤ Real.exp (β / s) * ((d + 1).factorial : ℝ) * Real.exp (-β / s) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = ((d + 1).factorial : ℝ) := by
          rw [mul_comm (Real.exp (β / s)), mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel,
            Real.exp_zero, mul_one]
  have hsd : (b ^ d) ^ 2 = s ^ d := by rw [← pow_mul, mul_comm, pow_mul, hb2]
  have h1 : a ^ d / a ≤ Real.sqrt 2 * T ^ d / T := by
    rw [div_le_div_iff₀ ha0 hT0]
    calc a ^ d * T ≤ T ^ d * (Real.sqrt 2 * a) :=
          mul_le_mul (pow_le_pow_left₀ ha0.le haT d) haT2 hT0.le (by positivity)
      _ = Real.sqrt 2 * T ^ d * a := by ring
  have h2 : 1 / (s ^ d * b) ≤ T / s ^ (d + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ]
    have : s ≤ T * b := by rw [← hb2]; nlinarith
    calc s ^ d * s ≤ s ^ d * (T * b) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = T * (s ^ d * b) := by ring
  have h3 : 1 / s ^ (d + 1) * Real.exp (-β / s) ≤
      ((d + 1).factorial : ℝ) * (8 * Λ) ^ (d + 1) / t ^ (d + 1) := by
    have hk : 1 / s ^ (d + 1) * Real.exp (-β / s) =
        (β / s) ^ (d + 1) * Real.exp (-β / s) / β ^ (d + 1) := by
      rw [div_pow]; field_simp
    rw [hk, div_le_div_iff₀ (by positivity) (by positivity)]
    have hβ' : t ^ (d + 1) ≤ (8 * Λ) ^ (d + 1) * β ^ (d + 1) := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ ht.le ?_ _
      rw [div_le_iff₀ (by positivity)] at hβt
      linarith
    calc (β / s) ^ (d + 1) * Real.exp (-β / s) * t ^ (d + 1)
        ≤ ((d + 1).factorial : ℝ) * ((8 * Λ) ^ (d + 1) * β ^ (d + 1)) :=
          mul_le_mul hfac hβ' (by positivity) (by positivity)
      _ = ((d + 1).factorial : ℝ) * (8 * Λ) ^ (d + 1) * β ^ (d + 1) := by ring
  have htd : T ^ d / t ^ (d + 1) = (T ^ d)⁻¹ / t := by
    rw [← hT2, ← pow_mul, pow_succ]
    field_simp
    ring
  rw [hexp, hexp2, hsd]
  calc K ^ 2 * a ^ d / s ^ d / (a * b) * (Real.exp (-β / s) * Real.exp (-β / s))
      = K ^ 2 * (a ^ d / a) * (1 / (s ^ d * b)) * Real.exp (-β / s) * Real.exp (-β / s) := by
        field_simp
    _ ≤ K ^ 2 * (Real.sqrt 2 * T ^ d / T) * (T / s ^ (d + 1)) * Real.exp (-β / s) *
          Real.exp (-β / t) := by gcongr
    _ = Real.sqrt 2 * K ^ 2 * T ^ d * (1 / s ^ (d + 1) * Real.exp (-β / s)) *
          Real.exp (-β / t) := by field_simp
    _ ≤ Real.sqrt 2 * K ^ 2 * T ^ d * (((d + 1).factorial : ℝ) * (8 * Λ) ^ (d + 1) /
          t ^ (d + 1)) * Real.exp (-β / t) := by gcongr
    _ = Real.sqrt 2 * K ^ 2 * ((d + 1).factorial : ℝ) * (8 * Λ) ^ (d + 1) *
          (T ^ d / t ^ (d + 1)) * Real.exp (-β / t) := by ring
    _ = _ := by rw [htd]; ring

/-- **The slice bound for `s ∈ (0, t/2]`** (AKM.txt 21750-21780, as printed): balls of radius
`√s/4`, the bound (9.9) for `∇_z P(t − s, y, ·)` (on the larger ball of radius `√(t−s)/4`) and
for `∇_z Q(s, x, ·)`, then the covering. -/
theorem lintegral_slice_le_small_s1 {Λ K : ℝ} (hΛ : 0 < Λ) (hK : 0 ≤ K)
    {DP DQ : ℝ → Vec d → Vec d} (hmP : ∀ τ, Measurable (DP τ)) (hmQ : ∀ s, Measurable (DQ s))
    {x y : Vec d}
    (hPb : ∀ τ : ℝ, 0 < τ → ∀ z' : Vec d,
      ∫⁻ z in ball z' (Real.sqrt τ / 4), ENNReal.ofReal (euclideanSq (DP τ z)) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ / 4)) *
          (K * τ ^ (-(d : ℝ) / 2) * Real.exp (-(2 * Λ)⁻¹ * euclideanSq (y - z') / (4 * τ)) /
            Real.sqrt τ) ^ 2))
    (hQb : ∀ τ : ℝ, 0 < τ → ∀ z' : Vec d,
      ∫⁻ z in ball z' (Real.sqrt τ / 4), ENNReal.ofReal (euclideanSq (DQ τ z)) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ / 4)) *
          (K * τ ^ (-(d : ℝ) / 2) * Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - z') / (4 * τ)) /
            Real.sqrt τ) ^ 2))
    {r t s : ℝ} (hr : 0 < r) (htr : t ≤ r ^ 2) (hs : 0 < s) (hst : s ≤ t / 2) :
    ∫⁻ z in (ball x (3 * r))ᶜ, ENNReal.ofReal (euclideanNorm (DP (t - s) z)) *
        ENNReal.ofReal (euclideanNorm (DQ s z)) ≤
      ENNReal.ofReal (Real.sqrt 2 * K ^ 2 * ((d + 1).factorial : ℝ) * (8 * Λ) ^ (d + 1) *
        (Real.pi * (16 * Λ)) ^ ((d : ℝ) / 2) * (Real.sqrt t ^ d)⁻¹ / t *
          Real.exp (-r ^ 2 / (8 * Λ * t)) * Real.exp (-euclideanSq (x - y) / (32 * Λ * t))) := by
  have ht : 0 < t := by linarith
  have hτ : 0 < t - s := by linarith
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hsqτ : 0 < Real.sqrt (t - s) := Real.sqrt_pos.2 hτ
  have hR : 0 < Real.sqrt s / 4 := by positivity
  have hRr : Real.sqrt s / 4 ≤ r := by
    have : Real.sqrt s ≤ r := by
      calc Real.sqrt s ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = r := Real.sqrt_sq hr.le
    linarith
  have hRτ : Real.sqrt s / 4 ≤ Real.sqrt (t - s) / 4 := by
    have := Real.sqrt_le_sqrt (show s ≤ t - s by linarith)
    linarith
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' 0 1)
  have hVτ := volume_real_ball_eq_pow_mul (0 : Vec d) (show 0 < Real.sqrt (t - s) / 4 by positivity)
  have hVR := volume_real_ball_eq_pow_mul (0 : Vec d) hR
  obtain ⟨Vτ, hVτd⟩ : ∃ V, V = volume.real (ball (0 : Vec d) (Real.sqrt (t - s) / 4)) := ⟨_, rfl⟩
  obtain ⟨VR, hVRd⟩ : ∃ V, V = volume.real (ball (0 : Vec d) (Real.sqrt s / 4)) := ⟨_, rfl⟩
  rw [← hVτd] at hVτ
  rw [← hVRd] at hVR
  have hVR0 : 0 < VR := by rw [hVR]; positivity
  have hVτ0 : 0 < Vτ := by rw [hVτ]; positivity
  have hVle : VR ≤ Vτ := by
    rw [hVR, hVτ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRτ d) hV1.le
  have hratio : Vτ / VR = Real.sqrt (t - s) ^ d / Real.sqrt s ^ d := by
    rw [hVτ, hVR, div_pow, div_pow]
    field_simp
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = K ^ 2 * (Real.sqrt (t - s) ^ d)⁻¹ * (Real.sqrt s ^ d)⁻¹ /
      (Real.sqrt (t - s) * Real.sqrt s) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Vτ / VR * W := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hfm : Measurable fun z => ENNReal.ofReal (euclideanNorm (DP (t - s) z)) :=
    ENNReal.measurable_ofReal.comp (measurable_euclideanNorm.comp (hmP _))
  have hgm : Measurable fun z => ENNReal.ofReal (euclideanNorm (DQ s z)) :=
    ENNReal.measurable_ofReal.comp (measurable_euclideanNorm.comp (hmQ _))
  have hcov := lintegral_compl_ball_mul_le_s1 (t := t) hfm hgm hΛ hR hRr hs hτ (by linarith)
    (by linarith) hc0 x y (fun z' _ => by
      rw [lintegral_rpow_two_eq_l93, lintegral_rpow_two_eq_l93]
      have h1 := (lintegral_mono_set (ball_subset_ball_s1 z' hRτ)).trans (hPb (t - s) hτ z')
      have h2 := hQb s hs z'
      rw [← hVτd] at h1
      rw [← hVRd] at h2
      rw [rpow_neg_half_eq_s1 hτ, exp_two_inv_eq_s1] at h1
      rw [rpow_neg_half_eq_s1 hs, exp_two_inv_eq_s1] at h2
      refine (mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num))
        (ENNReal.rpow_le_rpow h2 (by norm_num))).trans ?_
      rw [ofReal_rpow_half_s1 hVτ0.le (by positivity), ofReal_rpow_half_s1 hVR0.le (by positivity),
        ← ENNReal.ofReal_mul (by positivity), volume_ball_eq_ofReal_s1, ← hVRd,
        ← ENNReal.ofReal_mul hVR0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsV : Real.sqrt Vτ * Real.sqrt VR ≤ Vτ := by
        calc Real.sqrt Vτ * Real.sqrt VR ≤ Real.sqrt Vτ * Real.sqrt Vτ :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVle) (Real.sqrt_nonneg _)
          _ = Vτ := Real.mul_self_sqrt hVτ0.le
      obtain ⟨ey, hey⟩ : ∃ e, e = Real.exp (-euclideanSq (y - z') / (8 * Λ * (t - s))) :=
        ⟨_, rfl⟩
      obtain ⟨ex, hex⟩ : ∃ e, e = Real.exp (-euclideanSq (x - z') / (8 * Λ * s)) := ⟨_, rfl⟩
      rw [← hey, ← hex]
      have hey0 : 0 < ey := by rw [hey]; exact Real.exp_pos _
      have hex0 : 0 < ex := by rw [hex]; exact Real.exp_pos _
      calc Real.sqrt Vτ * (K * (Real.sqrt (t - s) ^ d)⁻¹ * ey / Real.sqrt (t - s)) *
            (Real.sqrt VR * (K * (Real.sqrt s ^ d)⁻¹ * ex / Real.sqrt s))
          = (Real.sqrt Vτ * Real.sqrt VR) * (W * ey * ex) := by rw [hW]; field_simp
        _ ≤ Vτ * (W * ey * ex) := mul_le_mul_of_nonneg_right hsV (by positivity)
        _ = VR * (c * ey * ex) := by rw [hc]; field_simp)
  refine hcov.trans (ENNReal.ofReal_le_ofReal ?_)
  have hcτ : c * Real.sqrt (t - s) ^ d = K ^ 2 * Real.sqrt (t - s) ^ d / (Real.sqrt s ^ d) ^ 2 /
      (Real.sqrt (t - s) * Real.sqrt s) := by
    rw [hc, hratio, hW]
    field_simp
  have hfac := small_time_factor_le_s1 (d := d) (K := K) hΛ hs hst htr
  rw [← hcτ] at hfac
  rw [rpow_half_eq_s1 hτ]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (Real.pi * (16 * Λ)) ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  rw [← hP]
  calc c * P * Real.sqrt (t - s) ^ d * Real.exp (-r ^ 2 / (4 * Λ * s)) *
        Real.exp (-euclideanSq (x - y) / (32 * Λ * t))
      = P * (c * Real.sqrt (t - s) ^ d * Real.exp (-r ^ 2 / (4 * Λ * s))) *
        Real.exp (-euclideanSq (x - y) / (32 * Λ * t)) := by ring
    _ ≤ P * (Real.sqrt 2 * K ^ 2 * ((d + 1).factorial : ℝ) * (8 * Λ) ^ (d + 1) *
          (Real.sqrt t ^ d)⁻¹ / t * Real.exp (-r ^ 2 / (8 * Λ * t))) *
        Real.exp (-euclideanSq (x - y) / (32 * Λ * t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac hP0) (Real.exp_pos _).le
    _ = _ := by ring

/-! ## Large times `s ∈ (t/2, t)` (row 9.16-t2) -/

/-- **The slice bound for `s ∈ (t/2, t)`** (row 9.16-t2): balls of radius `R = √(t − s)/16`, the
bound (9.9) for `∇_z P(t − s, y, ·)` (on the ball of radius `√(t−s)/4 = 4R`) and, for
`∇_z Q(s, x, ·)`, the slice bound of Lemmas 8.1-8.2 with the oscillation given by the Hölder gain
at the time `s' = s + R²` (hypothesis `hQb`). The result carries `(t − s)^{γ/2 − 1}`. -/
theorem lintegral_slice_le_large_s1 {Λ K K₂ Cα γ : ℝ} (hΛ : 0 < Λ) (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂)
    (hCα : 0 ≤ Cα) (hγ : 0 < γ)
    {DP DQ : ℝ → Vec d → Vec d} (hmP : ∀ τ, Measurable (DP τ)) (hmQ : ∀ s, Measurable (DQ s))
    {x y : Vec d}
    (hPb : ∀ τ : ℝ, 0 < τ → ∀ z' : Vec d,
      ∫⁻ z in ball z' (Real.sqrt τ / 4), ENNReal.ofReal (euclideanSq (DP τ z)) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt τ / 4)) *
          (K * τ ^ (-(d : ℝ) / 2) * Real.exp (-(2 * Λ)⁻¹ * euclideanSq (y - z') / (4 * τ)) /
            Real.sqrt τ) ^ 2))
    {r t s R s' : ℝ} (hr : 0 < r) (htr : t ≤ r ^ 2) (hst : t / 2 < s) (hs : s < t)
    (hRd : R = Real.sqrt (t - s) / 16) (hs'd : s' = s + R ^ 2)
    (hQb : ∀ z' : Vec d,
      ∫⁻ z in ball z' R, ENNReal.ofReal (euclideanSq (DQ s z)) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) R) *
          (K₂ * (Cα * (5 * R / Real.sqrt s') ^ γ * s' ^ (-(d : ℝ) / 2) *
            Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - z') / (4 * s'))) / R) ^ 2)) :
    ∫⁻ z in (ball x (3 * r))ᶜ, ENNReal.ofReal (euclideanNorm (DP (t - s) z)) *
        ENNReal.ofReal (euclideanNorm (DQ s z)) ≤
      ENNReal.ofReal (4 ^ d * 16 * K * K₂ * Cα * Real.sqrt 2 ^ d *
        (Real.pi * (16 * Λ)) ^ ((d : ℝ) / 2) * (t ^ (-γ / 2) * (t - s) ^ (γ / 2 - 1)) *
          (Real.sqrt t ^ d)⁻¹ * Real.exp (-r ^ 2 / (8 * Λ * t)) *
            Real.exp (-euclideanSq (x - y) / (32 * Λ * t))) := by
  have ht : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hτ : 0 < t - s := by linarith
  have hsqτ : 0 < Real.sqrt (t - s) := Real.sqrt_pos.2 hτ
  have hsqt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hτsq : Real.sqrt (t - s) ^ 2 = t - s := Real.sq_sqrt hτ.le
  have hR : 0 < R := by rw [hRd]; positivity
  have hR2 : R ^ 2 = (t - s) / 256 := by rw [hRd, div_pow, hτsq]; norm_num
  have hs'0 : 0 < s' := by rw [hs'd]; positivity
  have hss' : s ≤ s' := by rw [hs'd]; nlinarith
  have hs't : s' ≤ t := by rw [hs'd, hR2]; linarith
  have hsqs' : 0 < Real.sqrt s' := Real.sqrt_pos.2 hs'0
  have hRr : R ≤ r := by
    have h1 : Real.sqrt (t - s) ≤ r := by
      calc Real.sqrt (t - s) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = r := Real.sqrt_sq hr.le
    rw [hRd]; linarith
  have hRτ : R ≤ Real.sqrt (t - s) / 4 := by rw [hRd]; linarith
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' 0 1)
  have hVτ := volume_real_ball_eq_pow_mul (0 : Vec d) (show 0 < Real.sqrt (t - s) / 4 by positivity)
  have hVR := volume_real_ball_eq_pow_mul (0 : Vec d) hR
  obtain ⟨Vτ, hVτd⟩ : ∃ V, V = volume.real (ball (0 : Vec d) (Real.sqrt (t - s) / 4)) := ⟨_, rfl⟩
  obtain ⟨VR, hVRd⟩ : ∃ V, V = volume.real (ball (0 : Vec d) R) := ⟨_, rfl⟩
  rw [← hVτd] at hVτ
  rw [← hVRd] at hVR
  have hVR0 : 0 < VR := by rw [hVR]; positivity
  have hVτ0 : 0 < Vτ := by rw [hVτ]; positivity
  have hVle : VR ≤ Vτ := by
    rw [hVR, hVτ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRτ d) hV1.le
  have hratio : Vτ / VR = 4 ^ d := by
    rw [hVτ, hVR, show Real.sqrt (t - s) / 4 = 4 * R by rw [hRd]; ring, mul_pow]
    field_simp
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (5 * R / Real.sqrt s') ^ γ := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = K * (Real.sqrt (t - s) ^ d)⁻¹ / Real.sqrt (t - s) *
      (K₂ * (Cα * G * (Real.sqrt s' ^ d)⁻¹) / R) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Vτ / VR * W := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hfm : Measurable fun z => ENNReal.ofReal (euclideanNorm (DP (t - s) z)) :=
    ENNReal.measurable_ofReal.comp (measurable_euclideanNorm.comp (hmP _))
  have hgm : Measurable fun z => ENNReal.ofReal (euclideanNorm (DQ s z)) :=
    ENNReal.measurable_ofReal.comp (measurable_euclideanNorm.comp (hmQ _))
  have hcov := lintegral_compl_ball_mul_le_s1 hfm hgm hΛ hR hRr ht hτ le_rfl
    (by linarith) hc0 x y (fun z' _ => by
      rw [lintegral_rpow_two_eq_l93, lintegral_rpow_two_eq_l93]
      have h1 := (lintegral_mono_set (ball_subset_ball_s1 z' hRτ)).trans (hPb (t - s) hτ z')
      have h2 := hQb z'
      rw [← hVτd] at h1
      rw [← hVRd, ← hG] at h2
      rw [rpow_neg_half_eq_s1 hτ, exp_two_inv_eq_s1] at h1
      rw [rpow_neg_half_eq_s1 hs'0, exp_two_inv_eq_s1] at h2
      refine (mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num))
        (ENNReal.rpow_le_rpow h2 (by norm_num))).trans ?_
      rw [ofReal_rpow_half_s1 hVτ0.le (by positivity), ofReal_rpow_half_s1 hVR0.le (by positivity),
        ← ENNReal.ofReal_mul (by positivity), volume_ball_eq_ofReal_s1, ← hVRd,
        ← ENNReal.ofReal_mul hVR0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsV : Real.sqrt Vτ * Real.sqrt VR ≤ Vτ := by
        calc Real.sqrt Vτ * Real.sqrt VR ≤ Real.sqrt Vτ * Real.sqrt Vτ :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVle) (Real.sqrt_nonneg _)
          _ = Vτ := Real.mul_self_sqrt hVτ0.le
      obtain ⟨ey, hey⟩ : ∃ e, e = Real.exp (-euclideanSq (y - z') / (8 * Λ * (t - s))) :=
        ⟨_, rfl⟩
      obtain ⟨ex', hex'⟩ : ∃ e, e = Real.exp (-euclideanSq (x - z') / (8 * Λ * s')) := ⟨_, rfl⟩
      obtain ⟨ex, hex⟩ : ∃ e, e = Real.exp (-euclideanSq (x - z') / (8 * Λ * t)) := ⟨_, rfl⟩
      rw [← hey, ← hex', ← hex]
      have hey0 : 0 < ey := by rw [hey]; exact Real.exp_pos _
      have hex'0 : 0 < ex' := by rw [hex']; exact Real.exp_pos _
      have hexx : ex' ≤ ex := by
        rw [hex', hex]
        refine Real.exp_le_exp.2 ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (euclideanSq_nonneg' _) (by positivity)
          (mul_le_mul_of_nonneg_left hs't (by positivity))
      calc Real.sqrt Vτ * (K * (Real.sqrt (t - s) ^ d)⁻¹ * ey / Real.sqrt (t - s)) *
            (Real.sqrt VR * (K₂ * (Cα * G * (Real.sqrt s' ^ d)⁻¹ * ex') / R))
          = (Real.sqrt Vτ * Real.sqrt VR) * (W * ey * ex') := by rw [hW]; field_simp
        _ ≤ Vτ * (W * ey * ex) := mul_le_mul hsV
            (mul_le_mul_of_nonneg_left hexx (by positivity)) (by positivity) hVτ0.le
        _ = VR * (c * ey * ex) := by rw [hc]; field_simp)
  refine hcov.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the time factor
  have hcτ : c * Real.sqrt (t - s) ^ d =
      4 ^ d * K * K₂ * Cα * G * (Real.sqrt s' ^ d)⁻¹ * 16 / (t - s) := by
    rw [hc, hratio, hW, hRd]
    field_simp
    rw [hτsq]
  have hG1 : G ≤ (Real.sqrt (t - s) / Real.sqrt t) ^ γ := by
    rw [hG]
    refine Real.rpow_le_rpow (by positivity) ?_ hγ.le
    rw [div_le_div_iff₀ hsqs' hsqt, hRd]
    have h5 : 5 * Real.sqrt t ≤ 16 * Real.sqrt s' := by
      have e1 : 5 * Real.sqrt t = Real.sqrt (25 * t) := by
        rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have e2 : 16 * Real.sqrt s' = Real.sqrt (256 * s') := by
        rw [Real.sqrt_mul (by norm_num), show (256 : ℝ) = 16 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [e1, e2]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith
  have hs'1 : (Real.sqrt s' ^ d)⁻¹ ≤ Real.sqrt 2 ^ d * (Real.sqrt t ^ d)⁻¹ := by
    have h : Real.sqrt t ≤ Real.sqrt 2 * Real.sqrt s' := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h' : Real.sqrt t ^ d ≤ Real.sqrt 2 ^ d * Real.sqrt s' ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hsqt.le h d
    calc (Real.sqrt s' ^ d)⁻¹ = Real.sqrt 2 ^ d * (Real.sqrt 2 ^ d * Real.sqrt s' ^ d)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ Real.sqrt 2 ^ d * (Real.sqrt t ^ d)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h') (by positivity)
  have hpow : (Real.sqrt (t - s) / Real.sqrt t) ^ γ / (t - s) =
      t ^ (-γ / 2) * (t - s) ^ (γ / 2 - 1) := by
    rw [Real.div_rpow hsqτ.le hsqt.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hτ.le, ← Real.rpow_mul ht.le, Real.rpow_sub_one hτ.ne', neg_div,
      Real.rpow_neg ht.le, show (1 : ℝ) / 2 * γ = γ / 2 by ring]
    ring
  have hexp : Real.exp (-r ^ 2 / (4 * Λ * t)) ≤ Real.exp (-r ^ 2 / (8 * Λ * t)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by nlinarith)
  rw [rpow_half_eq_s1 hτ]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (Real.pi * (16 * Λ)) ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  rw [← hP]
  have hmain : c * Real.sqrt (t - s) ^ d ≤ 4 ^ d * 16 * K * K₂ * Cα * Real.sqrt 2 ^ d *
      (t ^ (-γ / 2) * (t - s) ^ (γ / 2 - 1)) * (Real.sqrt t ^ d)⁻¹ := by
    rw [hcτ, ← hpow]
    calc 4 ^ d * K * K₂ * Cα * G * (Real.sqrt s' ^ d)⁻¹ * 16 / (t - s)
        = 4 ^ d * 16 * K * K₂ * Cα * (G / (t - s)) * (Real.sqrt s' ^ d)⁻¹ := by ring
      _ ≤ 4 ^ d * 16 * K * K₂ * Cα * ((Real.sqrt (t - s) / Real.sqrt t) ^ γ / (t - s)) *
            (Real.sqrt 2 ^ d * (Real.sqrt t ^ d)⁻¹) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hG1 hτ.le)
            (by positivity)) hs'1 (by positivity) (by positivity)
      _ = _ := by ring
  calc c * P * Real.sqrt (t - s) ^ d * Real.exp (-r ^ 2 / (4 * Λ * t)) *
        Real.exp (-euclideanSq (x - y) / (32 * Λ * t))
      = P * (c * Real.sqrt (t - s) ^ d) * Real.exp (-r ^ 2 / (4 * Λ * t)) *
        Real.exp (-euclideanSq (x - y) / (32 * Λ * t)) := by ring
    _ ≤ P * (4 ^ d * 16 * K * K₂ * Cα * Real.sqrt 2 ^ d *
          (t ^ (-γ / 2) * (t - s) ^ (γ / 2 - 1)) * (Real.sqrt t ^ d)⁻¹) *
          Real.exp (-r ^ 2 / (8 * Λ * t)) * Real.exp (-euclideanSq (x - y) / (32 * Λ * t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hmain hP0) hexp
          (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
    _ = _ := by ring

/-! ## Integration in time -/

/-- **The integration over `s ∈ (0, t)`** (AKM.txt 21781-21789, with the split at `t/2` of row
9.16-t2): a slice bound `A₁/t` on `(0, t/2]` and `A₂ t^{-γ/2} (t − s)^{γ/2 − 1}` on `(t/2, t)`
integrate to at most `A₁/2 + A₂ (2/γ)`. -/
theorem lintegral_time_le_s1 {t γ A₁ A₂ : ℝ} (ht : 0 < t) (hγ : 0 < γ) (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) (h : ℝ → ℝ≥0∞) (h1 : ∀ s ∈ Ioc 0 (t / 2), h s ≤ ENNReal.ofReal (A₁ / t))
    (h2 : ∀ s ∈ Ioo (t / 2) t,
      h s ≤ ENNReal.ofReal (A₂ * (t ^ (-γ / 2) * (t - s) ^ (γ / 2 - 1)))) :
    ∫⁻ s in Ioo 0 t, h s ≤ ENNReal.ofReal (A₁ / 2 + A₂ * (2 / γ)) := by
  have hsub : Ioo 0 t ⊆ Ioc 0 (t / 2) ∪ Ioo (t / 2) t := by
    intro s hs
    by_cases h' : s ≤ t / 2
    · exact Or.inl ⟨hs.1, h'⟩
    · exact Or.inr ⟨lt_of_not_ge h', hs.2⟩
  have hI := ofReal_mul_lintegral_Ioc_rpow (ε := γ / 2) (L := t / 2) (by positivity)
    (by positivity)
  have hI' : ∫⁻ τ in Ioc 0 (t / 2), ENNReal.ofReal (τ ^ (γ / 2 - 1)) =
      ENNReal.ofReal (2 / γ * (t / 2) ^ (γ / 2)) := by
    rw [ENNReal.ofReal_mul (by positivity), ← hI, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show 2 / γ * (γ / 2) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
  have hfirst : ∫⁻ s in Ioc 0 (t / 2), h s ≤ ENNReal.ofReal (A₁ / 2) := by
    calc ∫⁻ s in Ioc 0 (t / 2), h s ≤ ∫⁻ _ in Ioc 0 (t / 2), ENNReal.ofReal (A₁ / t) :=
          setLIntegral_mono' measurableSet_Ioc h1
      _ = ENNReal.ofReal (A₁ / t) * ENNReal.ofReal (t / 2) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
      _ = ENNReal.ofReal (A₁ / 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
  have hsecond : ∫⁻ s in Ioo (t / 2) t, h s ≤ ENNReal.ofReal (A₂ * (2 / γ)) := by
    calc ∫⁻ s in Ioo (t / 2) t, h s
        ≤ ∫⁻ s in Ioo (t / 2) t, ENNReal.ofReal (A₂ * (t ^ (-γ / 2) * (t - s) ^ (γ / 2 - 1))) :=
          setLIntegral_mono' measurableSet_Ioo h2
      _ = ∫⁻ τ in Ioo 0 (t / 2), ENNReal.ofReal (A₂ * (t ^ (-γ / 2) * τ ^ (γ / 2 - 1))) :=
          lintegral_Ioo_comp_sub_s1
            (fun τ => ENNReal.ofReal (A₂ * (t ^ (-γ / 2) * τ ^ (γ / 2 - 1)))) t
      _ ≤ ∫⁻ τ in Ioc 0 (t / 2), ENNReal.ofReal (A₂ * (t ^ (-γ / 2) * τ ^ (γ / 2 - 1))) :=
          lintegral_mono_set Ioo_subset_Ioc_self
      _ = ENNReal.ofReal (A₂ * t ^ (-γ / 2)) *
            ∫⁻ τ in Ioc 0 (t / 2), ENNReal.ofReal (τ ^ (γ / 2 - 1)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (A₂ * (2 / γ)) := by
          rw [hI', ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1' : (t / 2) ^ (γ / 2) ≤ t ^ (γ / 2) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          have h2' : t ^ (-γ / 2) * t ^ (γ / 2) = 1 := by
            rw [neg_div, Real.rpow_neg ht.le, inv_mul_cancel₀ (by positivity)]
          have h3' : t ^ (-γ / 2) * (t / 2) ^ (γ / 2) ≤ 1 := by
            rw [← h2']; exact mul_le_mul_of_nonneg_left h1' (by positivity)
          calc A₂ * t ^ (-γ / 2) * (2 / γ * (t / 2) ^ (γ / 2))
              = A₂ * (2 / γ) * (t ^ (-γ / 2) * (t / 2) ^ (γ / 2)) := by ring
            _ ≤ A₂ * (2 / γ) * 1 := mul_le_mul_of_nonneg_left h3' (by positivity)
            _ = A₂ * (2 / γ) := mul_one _
  calc ∫⁻ s in Ioo 0 t, h s ≤ ∫⁻ s in Ioc 0 (t / 2) ∪ Ioo (t / 2) t, h s :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ s in Ioc 0 (t / 2), h s) + ∫⁻ s in Ioo (t / 2) t, h s := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (A₁ / 2) + ENNReal.ofReal (A₂ * (2 / γ)) := add_le_add hfirst hsecond
    _ = ENNReal.ofReal (A₁ / 2 + A₂ * (2 / γ)) := (ENNReal.ofReal_add (by positivity)
          (by positivity)).symm

/-! ## The three steps of (9.15) -/

theorem euclideanNorm_nonneg_s1 (v : Vec d) : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _

/-- **The gradient of `P_{x',r}(s, x, ·)` for `s ∈ (t/2, t)`** (row 9.16-t2): on `B_R(z')`,
`R = √(t − s)/16`, Lemmas 8.1-8.2 (`hosc`, from `exists_lintegral_ball_slice_le_of_osc`) with the
oscillation on `B_{4R}(z') × [s − 16R², s]` bounded by the Hölder gain (`hhol`) on the cylinder
`Q_{5R}(s + R², z')`. -/
theorem lintegral_ball_gradient_le_of_holder_s1 {Λ Cα K₂ γ : ℝ} (hCα0 : 0 ≤ Cα)
    {Q : ℝ → Vec d → Vec d → ℝ} {DQ : ℝ → Vec d → Vec d → Vec d} (x : Vec d) {t s R s' : ℝ}
    (hst : t / 2 < s) (hs : s < t) (hRd : R = Real.sqrt (t - s) / 16) (hs'd : s' = s + R ^ 2)
    (hosc : ∀ (y : Vec d) (R : ℝ), 0 < R → (4 * R) ^ 2 < s → ∀ c M : ℝ, 0 ≤ M →
      (∀ z ∈ ball y (4 * R), ∀ s₁ ∈ Icc (s - (4 * R) ^ 2) s, |Q s₁ x z - c| ≤ M) →
      ∫⁻ z in ball y R, ENNReal.ofReal (euclideanSq (DQ s x z)) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) R) * (K₂ * M / R) ^ 2))
    (hhol : ∀ ρ ∈ Ioc (0 : ℝ) (Real.sqrt s' / 2), ∀ z' : Vec d,
      ∀ z ∈ backwardCylinder z' s' ρ, ∀ w ∈ backwardCylinder z' s' ρ,
        |Q z.2 x z.1 - Q w.2 x w.1| ≤ Cα * (ρ / Real.sqrt s') ^ γ * s' ^ (-(d : ℝ) / 2) *
          Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - z') / (4 * s')))
    (z' : Vec d) :
    ∫⁻ z in ball z' R, ENNReal.ofReal (euclideanSq (DQ s x z)) ≤
      ENNReal.ofReal (volume.real (ball (0 : Vec d) R) *
        (K₂ * (Cα * (5 * R / Real.sqrt s') ^ γ * s' ^ (-(d : ℝ) / 2) *
          Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - z') / (4 * s'))) / R) ^ 2) := by
  have hτ : 0 < t - s := by linarith
  have hR : 0 < R := by rw [hRd]; exact div_pos (Real.sqrt_pos.2 hτ) (by norm_num)
  have hR2 : R ^ 2 = (t - s) / 256 := by
    rw [hRd, div_pow, Real.sq_sqrt hτ.le]; norm_num
  have hR2pos : 0 < R ^ 2 := by positivity
  have hs'0 : 0 < s' := by rw [hs'd]; linarith
  have e4 : (4 * R) ^ 2 = 16 * R ^ 2 := by ring
  have e5 : (5 * R) ^ 2 = 25 * R ^ 2 := by ring
  have h4R : (4 * R) ^ 2 < s := by rw [e4, hR2]; linarith
  have h5R : 5 * R ≤ Real.sqrt s' / 2 := by
    have h10 : 10 * R ≤ Real.sqrt s' := by
      rw [show 10 * R = Real.sqrt ((10 * R) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      refine Real.sqrt_le_sqrt ?_
      rw [hs'd, mul_pow, hR2]
      linarith
    linarith
  refine hosc z' R hR h4R (Q s x z') _ (by positivity) ?_
  intro z hz s₁ hs₁
  have hz' : euclideanNorm (z - z') < 4 * R := hz
  have hc1 : (z, s₁) ∈ backwardCylinder z' s' (5 * R) := by
    refine mk_mem_prod (show euclideanNorm (z - z') < 5 * R by linarith) ⟨?_, ?_⟩
    · rw [hs'd, e5]; linarith [hs₁.1]
    · rw [hs'd]; linarith [hs₁.2]
  have hc2 : (z', s) ∈ backwardCylinder z' s' (5 * R) := by
    refine mk_mem_prod ?_ ⟨?_, ?_⟩
    · show euclideanNorm (z' - z') < 5 * R
      rw [sub_self]
      simpa [euclideanNorm, euclideanSq, dot] using mul_pos (by norm_num : (0 : ℝ) < 5) hR
    · rw [hs'd, e5]; linarith
    · rw [hs'd]; linarith
  exact hhol (5 * R) ⟨by positivity, h5R⟩ z' (z, s₁) hc1 (z', s) hc2

/-- **The integrand of (9.16) on `(0, t) × ℝ^d`** (AKM.txt 21749-21750, Tonelli): it vanishes on
`B_{3r}(x)`, where the two fields agree, and is at most `2dΛ |∇P(t−s, y, z)| |∇Q(s, x, z)|`, so
its integral is at most the time integral of `2dΛ ∫_{ℝ^d \ B_{3r}(x)} |∇P| |∇Q|`. -/
theorem lintegral_greenDuhamelIntegrand_le_s1 {Λ : ℝ} (hΛ0 : 0 < Λ) (a b : CoefficientField d Λ)
    (DyP DyQ : ℝ → Vec d → Vec d → Vec d) (t : ℝ) (x y : Vec d) (r : ℝ)
    (hab : ∀ z ∈ ball x (3 * r), a.field z = b.field z)
    (hm1 : Measurable (fun p : ℝ × Vec d => DyP (t - p.1) y p.2))
    (hm2 : Measurable (fun p : ℝ × Vec d => DyQ p.1 x p.2)) :
    ∫⁻ p in Ioo 0 t ×ˢ univ, ENNReal.ofReal ‖greenDuhamelIntegrand a b DyP DyQ t x y p‖ ≤
      ∫⁻ s in Ioo 0 t, ENNReal.ofReal (2 * d * Λ) *
        ∫⁻ z in (ball x (3 * r))ᶜ, ENNReal.ofReal (euclideanNorm (DyP (t - s) y z)) *
          ENNReal.ofReal (euclideanNorm (DyQ s x z)) := by
  have hA : MeasurableSet ((ball x (3 * r))ᶜ) := (measurableSet_ball' x _).compl
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × Vec d → ℝ≥0∞, Φ = fun p =>
      (ball x (3 * r))ᶜ.indicator (fun _ => ENNReal.ofReal (2 * d * Λ)) p.2 *
        (ENNReal.ofReal (euclideanNorm (DyP (t - p.1) y p.2)) *
          ENNReal.ofReal (euclideanNorm (DyQ p.1 x p.2))) := ⟨_, rfl⟩
  have hΦm : Measurable Φ := by
    rw [hΦ]
    exact ((measurable_const.indicator hA).comp measurable_snd).mul
      ((ENNReal.measurable_ofReal.comp (measurable_euclideanNorm.comp hm1)).mul
        (ENNReal.measurable_ofReal.comp (measurable_euclideanNorm.comp hm2)))
  have hpt : ∀ p : ℝ × Vec d,
      ENNReal.ofReal ‖greenDuhamelIntegrand a b DyP DyQ t x y p‖ ≤ Φ p := by
    intro p
    rw [Real.norm_eq_abs, hΦ]
    have hF := abs_greenDuhamelIntegrand_le hΛ0.le a b DyP DyQ t x y p
    have hn : 0 ≤ euclideanNorm (DyP (t - p.1) y p.2) * euclideanNorm (DyQ p.1 x p.2) :=
      mul_nonneg (euclideanNorm_nonneg_s1 _) (euclideanNorm_nonneg_s1 _)
    by_cases hp : p.2 ∈ (ball x (3 * r))ᶜ
    · simp only
      rw [indicator_of_mem hp, ← ENNReal.ofReal_mul (euclideanNorm_nonneg_s1 _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (hF.trans (mul_le_mul_of_nonneg_right ?_ hn))
      split_ifs
      · positivity
      · exact le_rfl
    · have hz : p.2 ∈ ball x (3 * r) := not_not.1 hp
      have hif : (if a.field p.2 = b.field p.2 then (0 : ℝ) else 2 * d * Λ) = 0 := by
        simp [hab _ hz]
      rw [hif, zero_mul] at hF
      rw [ENNReal.ofReal_eq_zero.2 hF]
      exact zero_le
  have hinner : ∀ s : ℝ, ∫⁻ z, Φ (s, z) = ENNReal.ofReal (2 * d * Λ) *
      ∫⁻ z in (ball x (3 * r))ᶜ, ENNReal.ofReal (euclideanNorm (DyP (t - s) y z)) *
        ENNReal.ofReal (euclideanNorm (DyQ s x z)) := by
    intro s
    rw [hΦ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hA]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ (ball x (3 * r))ᶜ
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, zero_mul]
  calc ∫⁻ p in Ioo 0 t ×ˢ univ, ENNReal.ofReal ‖greenDuhamelIntegrand a b DyP DyQ t x y p‖
      ≤ ∫⁻ p in Ioo 0 t ×ˢ univ, Φ p := lintegral_mono hpt
    _ = ∫⁻ s in Ioo 0 t, ∫⁻ z, Φ (s, z) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
          lintegral_prod _ hΦm.aemeasurable]
    _ = _ := lintegral_congr fun s => hinner s

/-- **From the limit form of (9.16) to the bound**: if the truncated integrals of `F` over
`(ε, t − ε) × ℝ^d` tend to `L` and `∫_{(0,t) × ℝ^d} |F| ⩽ B`, then `|L| ⩽ B`. -/
theorem abs_le_of_tendsto_setIntegral_s1 {F : ℝ × Vec d → ℝ} {L t B : ℝ} (ht : 0 < t)
    (hB : 0 ≤ B)
    (hlim : Tendsto (fun ε => ∫ p in Ioo ε (t - ε) ×ˢ univ, F p) (𝓝[>] 0) (𝓝 L))
    (hmain : ∫⁻ p in Ioo 0 t ×ˢ univ, ENNReal.ofReal ‖F p‖ ≤ ENNReal.ofReal B) : |L| ≤ B := by
  refine le_of_tendsto hlim.abs ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t / 2 by positivity)] with ε hε
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_le_of_le_ofReal hB ?_)
  exact (lintegral_mono_set (prod_mono (Ioo_subset_Ioo hε.1.le (by linarith [hε.1]))
    subset_rfl)).trans hmain

/-- The final constant: `2dΛ(B₁/2 + 2B₂/γ) t^{-d/2} e^{−r²/(8Λt)} e^{−|x−y|²/(32Λt)}` is at most
`C₁ t^{-d/2} e^{−(r²+|x−y|²)/(C₁ t)}` for `C₁ ⩾ max(2dΛ(B₁/2 + 2B₂/γ), 32Λ)`. -/
theorem final_constant_le_s1 {Λ B C₁ t r X : ℝ} (hΛ0 : 0 < Λ) (ht : 0 < t) (hX : 0 ≤ X)
    (hB : B ≤ C₁) (hC : 32 * Λ ≤ C₁) :
    B * (Real.sqrt t ^ d)⁻¹ * (Real.exp (-r ^ 2 / (8 * Λ * t)) * Real.exp (-X / (32 * Λ * t))) ≤
      C₁ * t ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 + X) / (C₁ * t)) := by
  rw [rpow_neg_half_eq_s1 ht]
  have hC0 : 0 < C₁ := lt_of_lt_of_le (by positivity) hC
  have he : Real.exp (-r ^ 2 / (8 * Λ * t)) * Real.exp (-X / (32 * Λ * t)) ≤
      Real.exp (-(r ^ 2 + X) / (C₁ * t)) := by
    calc Real.exp (-r ^ 2 / (8 * Λ * t)) * Real.exp (-X / (32 * Λ * t))
        ≤ Real.exp (-r ^ 2 / (32 * Λ * t)) * Real.exp (-X / (32 * Λ * t)) :=
          mul_le_mul_of_nonneg_right (exp_neg_div_mono_l93 (sq_nonneg r) (by positivity)
            (by linarith) ht) (Real.exp_pos _).le
      _ = Real.exp (-(r ^ 2 + X) / (32 * Λ * t)) := exp_neg_div_mul_l93 _ _ _ _
      _ ≤ _ := exp_neg_div_mono_l93 (by positivity) (by positivity) hC ht
  exact mul_le_mul (mul_le_mul_of_nonneg_right hB (by positivity)) he (by positivity)
    (by positivity)

/-! ## (9.15) -/

/-- ROUTE DEVIATION (errata 9.16-t, 9.16-t2): **(9.15), Step 1 of the proof of Lemma 9.3** (AKM.txt
21726-21790). The printed identity (9.16) (AKM.txt 21739-21748) carries `∇_z P(s, y, z)`; the time
argument is `t − s` (`greenDuhamel_statement`, batch b17). The printed bound of the slice integral
after it (AKM.txt 21750-21780), `C r^d s^{-d-1} exp(…)` for every `s ∈ (0, t]`, then fails near
`s = t`; row 9.16-t2 replaces it: the printed computation on `s ∈ (0, t/2]` (balls of radius
`√s/4`, (9.9) for both gradients), and on `s ∈ (t/2, t)` balls of radius `√(t − s)/16`, with the
gradient of `P_{x',r}(s, x, ·)` bounded through Lemmas 8.1-8.2 by its oscillation, which the
interior Hölder gain of the Green function (`greenHolderGain_statement`, batch b24) makes
`O((t − s)^{γ/2})`. The integrand vanishes on `B_{3r}(x)`, where the two fields agree (the book's
`ℝ^d \ (x' + 2r□₀)`).

Statement: for the lattice points `k` with `ψ(x − rk) ≠ 0`, `t ∈ (0, r²]` and every `y`,
`|P(t, x, y) − P_{rk,6r}(t, x, y)| ⩽ C₁ t^{-d/2} exp(−(r² + |x − y|²)/(C₁ t))`, from Proposition E.1,
(9.16) and the Hölder gain. -/
theorem greenLocalization_of {Λ : ℝ} (hE1 : propositionE1_statement d Λ)
    (hD : greenDuhamel_statement d Λ) (hH : greenHolderGain_statement d Λ) (hΛ : 1 ≤ Λ) :
    greenLocalization_statement d Λ hΛ := by
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨K, hK, hball⟩ := exists_greenGradient_ball_bound hE1 hΛ
  obtain ⟨γ, hγ, Cf, hHol⟩ := hH
  have hα : (2 * Λ)⁻¹ ∈ Ioo (0 : ℝ) Λ⁻¹ :=
    ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  obtain ⟨Cα, hCα⟩ : ∃ C : ℝ, C = max (Cf (2 * Λ)⁻¹) 0 := ⟨_, rfl⟩
  have hCα0 : 0 ≤ Cα := by rw [hCα]; exact le_max_right _ _
  have hCαle : Cf (2 * Λ)⁻¹ ≤ Cα := by rw [hCα]; exact le_max_left _ _
  obtain ⟨K₂, hK₂, hosc⟩ : ∃ K₂ : ℝ, 0 < K₂ ∧ (0 < d → ∀ (b : CoefficientField d Λ)
      (v : Vec d × ℝ → ℝ) (Dv : Vec d × ℝ → Vec d),
      IsHalfSpaceParabolicSolution b v Dv → Measurable Dv →
      ∀ (t : ℝ) (y : Vec d) (R : ℝ), 0 < R → (4 * R) ^ 2 < t →
      HasWeakGradient univ (fun x => v (x, t)) (fun x => Dv (x, t)) →
      ∀ c M : ℝ, 0 ≤ M →
      (∀ z ∈ ball y (4 * R), ∀ s ∈ Icc (t - (4 * R) ^ 2) t, |v (z, s) - c| ≤ M) →
      ∫⁻ x in ball y R, ENNReal.ofReal (euclideanSq (Dv (x, t))) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) R) * (K₂ * M / R) ^ 2)) := by
    by_cases hd : 0 < d
    · obtain ⟨K₂, hK₂, h⟩ := exists_lintegral_ball_slice_le_of_osc (d := d) hΛ hd
      exact ⟨K₂, hK₂, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hd⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (Real.pi * (16 * Λ)) ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  obtain ⟨B₁, hB₁⟩ : ∃ B : ℝ, B = Real.sqrt 2 * K ^ 2 * ((d + 1).factorial : ℝ) *
      (8 * Λ) ^ (d + 1) * P := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B : ℝ, B = 4 ^ d * 16 * K * K₂ * Cα * Real.sqrt 2 ^ d * P := ⟨_, rfl⟩
  have hB₁0 : 0 ≤ B₁ := by rw [hB₁]; positivity
  have hB₂0 : 0 ≤ B₂ := by rw [hB₂]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C : ℝ, C = max (2 * d * Λ * (B₁ / 2 + B₂ * (2 / γ))) (32 * Λ) :=
    ⟨_, rfl⟩
  have hC₁0 : 0 < C₁ := by rw [hC₁]; exact lt_max_of_lt_right (by positivity)
  refine ⟨C₁, hC₁0, fun G DxG DyG hG hw _ _ hmD a r x hr k _ hψ t ht y => ?_⟩
  obtain ⟨ht0, htr⟩ := ht
  obtain ⟨b, hbd⟩ : ∃ b, b = modifiedField hΛ (measurableSet_localizationBox r k) a := ⟨_, rfl⟩
  rw [← hbd]
  have hab : ∀ z ∈ ball x (3 * r), a.field z = b.field z := fun z hz => by
    rw [hbd]
    refine (modifiedField_apply_of_mem hΛ (measurableSet_localizationBox r k) a ?_).symm
    intro i
    have h1 := abs_coord_le_euclideanNorm (z - x) i
    have h2 : euclideanNorm (z - x) < 3 * r := hz
    have h3 := abs_sub_lt_of_latticePartition_ne_zero hr hψ i
    have h4 : z i - (r • latticeShift k) i = (z - x) i + (x - r • latticeShift k) i := by
      simp only [Pi.sub_apply]; ring
    rw [h4]
    calc |(z - x) i + (x - r • latticeShift k) i|
        ≤ |(z - x) i| + |(x - r • latticeShift k) i| := abs_add_le _ _
      _ < 12 * r / 2 := by linarith
  -- measurability and the bound (9.9) for both Green functions
  have hmD3 : ∀ c : CoefficientField d Λ,
      Measurable (fun p : ℝ × Vec d × Vec d => DyG c p.1 p.2.1 p.2.2) := fun c =>
    hmD.comp (measurable_const.prodMk measurable_id)
  have hmP : ∀ τ, Measurable (DyG a τ y) := fun τ =>
    (hmD3 a).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmQ : ∀ s, Measurable (DyG b s x) := fun s =>
    (hmD3 b).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hPb := fun (τ : ℝ) (hτ : 0 < τ) (z' : Vec d) =>
    hball a (G a) (DxG a) (DyG a) (hG a) (hmD3 a) (hw a) τ hτ y z'
  have hQb := fun (τ : ℝ) (hτ : 0 < τ) (z' : Vec d) =>
    hball b (G b) (DxG b) (DyG b) (hG b) (hmD3 b) (hw b) τ hτ x z'
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (Real.sqrt t ^ d)⁻¹ * Real.exp (-r ^ 2 / (8 * Λ * t)) *
      Real.exp (-euclideanSq (x - y) / (32 * Λ * t)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  -- the slice integrals
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ≥0∞, h = fun s => ENNReal.ofReal (2 * d * Λ) *
      ∫⁻ z in (ball x (3 * r))ᶜ, ENNReal.ofReal (euclideanNorm (DyG a (t - s) y z)) *
        ENNReal.ofReal (euclideanNorm (DyG b s x z)) := ⟨_, rfl⟩
  have h1 : ∀ s ∈ Ioc 0 (t / 2), h s ≤ ENNReal.ofReal (2 * d * Λ * B₁ * E / t) := by
    intro s hs
    rw [hh]
    refine (mul_le_mul' le_rfl (lintegral_slice_le_small_s1 hΛ0 hK.le hmP hmQ hPb hQb hr htr
      hs.1 hs.2)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hB₁, hE, hP]
    ring
  have h2 : ∀ s ∈ Ioo (t / 2) t,
      h s ≤ ENNReal.ofReal (2 * d * Λ * B₂ * E * (t ^ (-γ / 2) * (t - s) ^ (γ / 2 - 1))) := by
    intro s hs
    simp only [hh]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · rw [compl_ball_eq_empty_s1 hd x (by positivity : (0 : ℝ) < 3 * r), Measure.restrict_empty,
        lintegral_zero_measure, mul_zero]
      exact zero_le
    have hs0 : 0 < s := by linarith [hs.1]
    have hτ : 0 < t - s := by linarith [hs.2]
    obtain ⟨R, hRd⟩ : ∃ R, R = Real.sqrt (t - s) / 16 := ⟨_, rfl⟩
    obtain ⟨s', hs'd⟩ : ∃ s', s' = s + R ^ 2 := ⟨_, rfl⟩
    have hs'0 : 0 < s' := by rw [hs'd]; positivity
    have hhol : ∀ ρ ∈ Ioc (0 : ℝ) (Real.sqrt s' / 2), ∀ z' : Vec d,
        ∀ z ∈ backwardCylinder z' s' ρ, ∀ w ∈ backwardCylinder z' s' ρ,
          |G b z.2 x z.1 - G b w.2 x w.1| ≤ Cα * (ρ / Real.sqrt s') ^ γ * s' ^ (-(d : ℝ) / 2) *
            Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - z') / (4 * s')) := by
      intro ρ hρ z' z hz w hw'
      refine (hHol b (G b) (DxG b) (DyG b) (hG b) (2 * Λ)⁻¹ hα s' hs'0 x z' ρ hρ z hz w
        hw').trans ?_
      have hX : 0 ≤ (ρ / Real.sqrt s') ^ γ * s' ^ (-(d : ℝ) / 2) *
          Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - z') / (4 * s')) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_nonneg hρ.1.le (Real.sqrt_nonneg _)) _)
          (Real.rpow_nonneg hs'0.le _)) (Real.exp_pos _).le
      calc Cf (2 * Λ)⁻¹ * (ρ / Real.sqrt s') ^ γ * s' ^ (-(d : ℝ) / 2) *
            Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - z') / (4 * s'))
          = Cf (2 * Λ)⁻¹ * ((ρ / Real.sqrt s') ^ γ * s' ^ (-(d : ℝ) / 2) *
            Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - z') / (4 * s'))) := by ring
        _ ≤ Cα * ((ρ / Real.sqrt s') ^ γ * s' ^ (-(d : ℝ) / 2) *
            Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - z') / (4 * s'))) :=
          mul_le_mul_of_nonneg_right hCαle hX
        _ = _ := by ring
    have hQb2 := lintegral_ball_gradient_le_of_holder_s1 (K₂ := K₂) hCα0 x hs.1 hs.2 hRd hs'd
      (fun z' R' hR' h4 c M hM hb => hosc hd b (fun z => G b z.2 x z.1)
        (fun z => DyG b z.2 x z.1) ((hG b).solves_snd x)
        ((hmD3 b).comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)))
        s z' R' hR' h4 (hw b s hs0 x) c M hM hb) hhol
    refine (mul_le_mul' le_rfl (lintegral_slice_le_large_s1 hΛ0 hK.le hK₂.le hCα0 hγ hmP hmQ hPb
      hr htr hs.1 hs.2 hRd hs'd hQb2)).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [hB₂, hE, hP]
    ring
  have hT := lintegral_time_le_s1 ht0 hγ (by positivity) (by positivity) h h1 h2
  -- the Duhamel identity (9.16)
  obtain ⟨_, hlim⟩ := hD a b (G a) (G b) (DxG a) (DyG a) (DxG b) (DyG b) (hG a) (hG b) t ht0 x y
  have hm1 : Measurable (fun p : ℝ × Vec d => DyG a (t - p.1) y p.2) :=
    (hmD3 a).comp ((measurable_const.sub measurable_fst).prodMk
      (measurable_const.prodMk measurable_snd))
  have hm2 : Measurable (fun p : ℝ × Vec d => DyG b p.1 x p.2) :=
    (hmD3 b).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hmain := (lintegral_greenDuhamelIntegrand_le_s1 hΛ0 a b (DyG a) (DyG b) t x y r hab hm1
    hm2).trans (hh ▸ hT)
  have hbound := abs_le_of_tendsto_setIntegral_s1 ht0 (by positivity) hlim hmain
  refine hbound.trans (le_of_eq_of_le ?_ (final_constant_le_s1 hΛ0 ht0 (euclideanSq_nonneg' _)
    (show 2 * d * Λ * (B₁ / 2 + B₂ * (2 / γ)) ≤ C₁ by rw [hC₁]; exact le_max_left _ _)
    (show 32 * Λ ≤ C₁ by rw [hC₁]; exact le_max_right _ _)))
  rw [hE]
  ring

/-- **Lemma 9.3 (Localization of `P`)**, AKM.txt 21688-21975, from Proposition E.1, the Duhamel
identity (9.16) (`greenDuhamel_statement`, batch b17) and the interior Hölder gain of the Green
function (`greenHolderGain_statement`, batch b24): `lemma_9_3_of` with (9.15) proved by
`greenLocalization_of` (ROUTE DEVIATION (erratum 9.16-t), row 9.16-t2). -/
theorem lemma_9_3_of_duhamel (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ)
    (hD : ∀ (d : ℕ) (Λ : ℝ), greenDuhamel_statement d Λ)
    (hH : ∀ (d : ℕ) (Λ : ℝ), greenHolderGain_statement d Λ) :
    lemma_9_3_statement :=
  lemma_9_3_of hE1 fun d Λ hΛ => greenLocalization_of (hE1 d Λ) (hD d Λ) (hH d Λ) hΛ

end QSH
