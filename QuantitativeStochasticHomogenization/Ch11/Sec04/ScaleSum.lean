import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# The sum over the scales in the proof of Lemma 11.11

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of Lemma 11.11.

Fix `m` and write `γ = α(d-s)/8`, `σ = (s+d)/2 - 3α(d-s)/8` and `κ = (σ-s)/2 > 0`. Let `R n`
be random variables, `n < m`, with the deterministic bound `R n ≤ C B 3^{nγ}` and the stochastic
bound `R n - C B 3^{-nγ} ≤ O₁(C B 3^{-nσ})`. The quantity
`B 3^{-m} + ∑_{n<m} 3^{n-m} R n` is bounded as follows.

* **The scales `n < θm`**, with `θ = s/(s+κ)`, are bounded deterministically. The geometric sum
  `∑_{n<N} 3^{n(1+γ)}` is at most a constant times `3^{N(1+γ)}`, and `N ≤ θm + 1`; since
  `1 - θ(1+γ) ≥ γ`, this part is at most a constant times `B 3^{-mγ}`.
* **The scales `θm ≤ n < m`**: write `R n = (R n - C B 3^{-nγ}) + C B 3^{-nγ}`. The deterministic
  part sums to at most a constant times `B 3^{-mγ}`. By the triangle inequality for `O₁`, the
  random part is `O₁` of `∑ 3^{n-m} C B 3^{-nσ}`. For `n ≥ θm` one has
  `3^{n-m-nσ} ≤ 3^{-ms} 3^{-nκ}`, so this sum is at most a constant times `B 3^{-ms}`.
* The term `B 3^{-m}` is at most `B 3^{-mγ}`.

The main result is `exists_osBound_sum_scales`.
-/

open MeasureTheory

noncomputable section

namespace QSH

namespace ScaleSum

private lemma three_pow_nat_mul (n : ℕ) (e : ℝ) :
    (3 : ℝ) ^ n * (3 : ℝ) ^ ((n : ℝ) * e) = ((3 : ℝ) ^ (1 + e)) ^ n := by
  rw [← Real.rpow_natCast (3 : ℝ) n, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

private lemma inv_pow_eq_rpow (m : ℕ) : ((3 : ℝ) ^ m)⁻¹ = (3 : ℝ) ^ (-(m : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

private lemma rpow_pow_natCast (e : ℝ) (N : ℕ) :
    ((3 : ℝ) ^ e) ^ N = (3 : ℝ) ^ (e * N) := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]

/-- The scales below `θ m` : a deterministic geometric sum. -/
private lemma small_scales {γ θ C B : ℝ} (hγ : 0 < γ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : θ + 2 * γ ≤ 1) (hC : 0 < C) (hB : 0 < B) (m N : ℕ) (hN : (N : ℝ) ≤ θ * m + 1) :
    ∑ n ∈ Finset.range N, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * (C * B * (3 : ℝ) ^ ((n : ℝ) * γ)) ≤
      C * ((3 : ℝ) ^ (1 + γ) / ((3 : ℝ) ^ (1 + γ) - 1)) * B * (3 : ℝ) ^ (-((m : ℝ) * γ)) := by
  set q : ℝ := (3 : ℝ) ^ (1 + γ) with hq
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by linarith)
  have hq0 : 0 < q - 1 := sub_pos.mpr hq1
  have hterm : ∀ n ∈ Finset.range N,
      (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * (C * B * (3 : ℝ) ^ ((n : ℝ) * γ)) =
        C * B * ((3 : ℝ) ^ m)⁻¹ * q ^ n := by
    intro n _
    rw [hq, ← three_pow_nat_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq hq1.ne']
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : ((3 : ℝ) ^ m)⁻¹ * q ^ N ≤ q * (3 : ℝ) ^ (-((m : ℝ) * γ)) := by
    have e1 : q ^ N = (3 : ℝ) ^ ((1 + γ) * N) := rpow_pow_natCast _ _
    have e2 : (3 : ℝ) ^ ((1 + γ) * N) ≤ (3 : ℝ) ^ ((1 + γ) * (θ * m + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hN (by linarith))
    have e3 : (3 : ℝ) ^ ((1 + γ) * (θ * m + 1)) =
        q * (3 : ℝ) ^ ((1 + γ) * (θ * m)) := by
      rw [hq, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have e4 : (3 : ℝ) ^ (-(m : ℝ)) * (3 : ℝ) ^ ((1 + γ) * (θ * m)) ≤
        (3 : ℝ) ^ (-((m : ℝ) * γ)) := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : θ * (1 + γ) ≤ 1 - γ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hm0]
    calc ((3 : ℝ) ^ m)⁻¹ * q ^ N
        ≤ (3 : ℝ) ^ (-(m : ℝ)) * (q * (3 : ℝ) ^ ((1 + γ) * (θ * m))) := by
          rw [inv_pow_eq_rpow, e1]
          exact mul_le_mul_of_nonneg_left (e2.trans_eq e3) (Real.rpow_nonneg (by norm_num) _)
      _ = q * ((3 : ℝ) ^ (-(m : ℝ)) * (3 : ℝ) ^ ((1 + γ) * (θ * m))) := by ring
      _ ≤ q * (3 : ℝ) ^ (-((m : ℝ) * γ)) := mul_le_mul_of_nonneg_left e4 (by linarith)
  have hCB : 0 ≤ C * B := (mul_pos hC hB).le
  calc C * B * ((3 : ℝ) ^ m)⁻¹ * ((q ^ N - 1) / (q - 1))
      ≤ C * B * ((3 : ℝ) ^ m)⁻¹ * (q ^ N / (q - 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hq0.le)
          (by positivity)
    _ = C * B * (((3 : ℝ) ^ m)⁻¹ * q ^ N) / (q - 1) := by ring
    _ ≤ C * B * (q * (3 : ℝ) ^ (-((m : ℝ) * γ))) / (q - 1) := by
        gcongr
    _ = C * (q / (q - 1)) * B * (3 : ℝ) ^ (-((m : ℝ) * γ)) := by ring

/-- The deterministic parts `C B 3^{-nγ}` of all the scales. -/
private lemma det_scales {γ C B : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (hC : 0 < C) (hB : 0 < B)
    (m : ℕ) :
    ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ *
        (C * B * (3 : ℝ) ^ (-((n : ℝ) * γ))) ≤
      C * (1 / ((3 : ℝ) ^ (1 + -γ) - 1)) * B * (3 : ℝ) ^ (-((m : ℝ) * γ)) := by
  set q : ℝ := (3 : ℝ) ^ (1 + -γ) with hq
  have hq1 : 1 < q := Real.one_lt_rpow (by norm_num) (by linarith)
  have hq0 : 0 < q - 1 := sub_pos.mpr hq1
  have hterm : ∀ n ∈ Finset.range m,
      (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * (C * B * (3 : ℝ) ^ (-((n : ℝ) * γ))) =
        C * B * ((3 : ℝ) ^ m)⁻¹ * q ^ n := by
    intro n _
    rw [hq, ← three_pow_nat_mul, mul_neg]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq hq1.ne']
  have h1 : ((3 : ℝ) ^ m)⁻¹ * q ^ m = (3 : ℝ) ^ (-((m : ℝ) * γ)) := by
    rw [inv_pow_eq_rpow, hq, rpow_pow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hCB : 0 ≤ C * B := (mul_pos hC hB).le
  calc C * B * ((3 : ℝ) ^ m)⁻¹ * ((q ^ m - 1) / (q - 1))
      ≤ C * B * ((3 : ℝ) ^ m)⁻¹ * (q ^ m / (q - 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hq0.le)
          (by positivity)
    _ = C * (1 / (q - 1)) * B * (((3 : ℝ) ^ m)⁻¹ * q ^ m) := by ring
    _ = C * (1 / (q - 1)) * B * (3 : ℝ) ^ (-((m : ℝ) * γ)) := by rw [h1]

/-- The exponent comparison `3^{n-m-nσ} ≤ 3^{-ms} 3^{-nκ}` for `n ≥ θ m`. -/
private lemma term_le {s σ κ : ℝ} (hσ : σ = s + 2 * κ) (m n : ℕ) (hnm : n ≤ m)
    (h : s * ((m : ℝ) - n) ≤ n * κ) :
    (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ (-((n : ℝ) * σ)) ≤
      (3 : ℝ) ^ (-((m : ℝ) * s)) * ((3 : ℝ) ^ (-κ)) ^ n := by
  have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
  rw [inv_pow_eq_rpow, rpow_pow_natCast, ← Real.rpow_natCast (3 : ℝ) n,
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  subst hσ
  nlinarith [mul_nonneg (sub_nonneg.mpr hnm') (sub_nonneg.mpr (le_refl (1 : ℝ)))]

/-- A zero random variable satisfies every positive `O₁` bound. -/
private lemma osBound_zero {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {θ : ℝ} (hθ : 0 < θ) : OsBound P (fun _ => (0 : ℝ)) 1 θ := by
  refine ⟨measurable_const, one_pos, hθ, ?_⟩
  simp

/-- **The sum over the scales, with abstract exponents.** With `σ = s + 2κ` and
`2γ(s + κ) ≤ κ`, the quantity `B 3^{-m} + ∑_{n<m} 3^{n-m} R n` is bounded by `C' B 3^{-mγ}` up to
an `O₁(C' B 3^{-ms})` error. -/
theorem exists_osBound_sum_scales_aux {γ σ κ s C : ℝ} (hγ : 0 < γ) (hs : 0 < s) (hκ : 0 < κ)
    (hσ : σ = s + 2 * κ) (hγκ : 2 * γ * (s + κ) ≤ κ) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (B : ℝ), 0 < B → ∀ (m : ℕ) (R : ℕ → Ω → ℝ),
      (∀ n < m, ∀ ω, R n ω ≤ C * B * (3 : ℝ) ^ ((n : ℝ) * γ)) →
      (∀ n < m, OsBound P (fun ω => R n ω - C * B * (3 : ℝ) ^ (-((n : ℝ) * γ))) 1
        (C * B * (3 : ℝ) ^ (-((n : ℝ) * σ)))) →
      OsBound P (fun ω => B * ((3 : ℝ) ^ m)⁻¹ +
          ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * R n ω -
          C' * B * (3 : ℝ) ^ (-((m : ℝ) * γ))) 1
        (C' * B * (3 : ℝ) ^ (-((m : ℝ) * s))) := by
  have hsκ : 0 < s + κ := add_pos hs hκ
  have hγ1 : γ < 1 := by
    have : 2 * γ < 1 := by
      by_contra h
      nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 h)) hsκ.le]
    linarith
  set θ : ℝ := s / (s + κ) with hθdef
  have hθ0 : 0 ≤ θ := div_nonneg hs.le hsκ.le
  have hθ1 : θ ≤ 1 := (div_le_one hsκ).2 (by linarith)
  have hθ : θ + 2 * γ ≤ 1 := by
    have : θ ≤ 1 - 2 * γ := (div_le_iff₀ hsκ).2 (by nlinarith)
    linarith
  have hθs : θ * (s + κ) = s := div_mul_cancel₀ _ hsκ.ne'
  have hp1 : 0 < (3 : ℝ) ^ (1 + γ) - 1 :=
    sub_pos.2 (Real.one_lt_rpow (by norm_num) (by linarith))
  have hp2 : 0 < (3 : ℝ) ^ (1 + -γ) - 1 :=
    sub_pos.2 (Real.one_lt_rpow (by norm_num) (by linarith))
  have hr1 : (3 : ℝ) ^ (-κ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 < (3 : ℝ) ^ (-κ) := Real.rpow_pos_of_pos (by norm_num) _
  have hp3 : 0 < 1 - (3 : ℝ) ^ (-κ) := sub_pos.2 hr1
  have hK1 : 0 < C * ((3 : ℝ) ^ (1 + γ) / ((3 : ℝ) ^ (1 + γ) - 1)) :=
    mul_pos hC (div_pos (Real.rpow_pos_of_pos (by norm_num) _) hp1)
  have hK2 : 0 < C * (1 / ((3 : ℝ) ^ (1 + -γ) - 1)) := mul_pos hC (one_div_pos.2 hp2)
  have hK3 : 0 < C * (1 / (1 - (3 : ℝ) ^ (-κ))) := mul_pos hC (one_div_pos.2 hp3)
  refine ⟨1 + C * ((3 : ℝ) ^ (1 + γ) / ((3 : ℝ) ^ (1 + γ) - 1)) +
    C * (1 / ((3 : ℝ) ^ (1 + -γ) - 1)) + C * (1 / (1 - (3 : ℝ) ^ (-κ))), by linarith, ?_⟩
  intro Ω _ P _ B hB m R hR1 hR2
  have hE : 0 < (3 : ℝ) ^ (-((m : ℝ) * γ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hF : 0 < (3 : ℝ) ^ (-((m : ℝ) * s)) := Real.rpow_pos_of_pos (by norm_num) _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set N : ℕ := ⌈θ * m⌉₊ with hN
  have hNm : N ≤ m := Nat.ceil_le.2 (by nlinarith)
  have hN1 : (N : ℝ) ≤ θ * m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hN2 : θ * m ≤ N := Nat.le_ceil _
  have hRm : ∀ n < m, Measurable (R n) := fun n hn => by
    have := (hR2 n hn).1.add_const (C * B * (3 : ℝ) ^ (-((n : ℝ) * γ)))
    simpa only [sub_add_cancel] using this
  have ha : ∀ n : ℕ, 0 < (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ := fun n => by positivity
  set Θ : ℝ := C * (1 / (1 - (3 : ℝ) ^ (-κ))) * B * (3 : ℝ) ^ (-((m : ℝ) * s)) with hΘ
  have hΘ0 : 0 < Θ := by positivity
  have hY : OsBound P (fun ω => ∑ n ∈ Finset.Ico N m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ *
      (R n ω - C * B * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 1 Θ := by
    by_cases hne : (Finset.Ico N m).Nonempty
    · refine (osBound_finset_sum (Finset.Ico N m) hne le_rfl
        (X := fun n ω => (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ *
          (R n ω - C * B * (3 : ℝ) ^ (-((n : ℝ) * γ))))
        (θ := fun n => (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * (C * B * (3 : ℝ) ^ (-((n : ℝ) * σ))))
        (fun n hn => (hR2 n (Finset.mem_Ico.1 hn).2).const_mul (ha n))).mono_scale ?_
      have hterm : ∀ n ∈ Finset.Ico N m,
          (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * (C * B * (3 : ℝ) ^ (-((n : ℝ) * σ))) ≤
            C * B * (3 : ℝ) ^ (-((m : ℝ) * s)) * ((3 : ℝ) ^ (-κ)) ^ n := by
        intro n hn
        obtain ⟨hn1, hn2⟩ := Finset.mem_Ico.1 hn
        have hθn : θ * m ≤ n := hN2.trans (Nat.cast_le.2 hn1)
        have hineq : s * ((m : ℝ) - n) ≤ n * κ := by
          have := mul_le_mul_of_nonneg_right hθn hsκ.le
          have e : θ * m * (s + κ) = s * m := by rw [mul_right_comm, hθs]
          nlinarith
        calc (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * (C * B * (3 : ℝ) ^ (-((n : ℝ) * σ)))
            = C * B * ((3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ (-((n : ℝ) * σ))) := by ring
          _ ≤ C * B * ((3 : ℝ) ^ (-((m : ℝ) * s)) * ((3 : ℝ) ^ (-κ)) ^ n) :=
              mul_le_mul_of_nonneg_left (term_le hσ m n hn2.le hineq) (by positivity)
          _ = _ := by ring
      calc ∑ n ∈ Finset.Ico N m,
            (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * (C * B * (3 : ℝ) ^ (-((n : ℝ) * σ)))
          ≤ ∑ n ∈ Finset.Ico N m,
            C * B * (3 : ℝ) ^ (-((m : ℝ) * s)) * ((3 : ℝ) ^ (-κ)) ^ n :=
            Finset.sum_le_sum hterm
        _ = C * B * (3 : ℝ) ^ (-((m : ℝ) * s)) *
              ∑ n ∈ Finset.Ico N m, ((3 : ℝ) ^ (-κ)) ^ n := by rw [Finset.mul_sum]
        _ ≤ C * B * (3 : ℝ) ^ (-((m : ℝ) * s)) * (1 / (1 - (3 : ℝ) ^ (-κ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (geom_sum_Ico_le_of_lt_one hr0.le hr1).trans ?_
            exact div_le_div_of_nonneg_right (pow_le_one₀ hr0.le hr1.le) hp3.le
        _ = Θ := by rw [hΘ]; ring
    · have he : Finset.Ico N m = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
      have : (fun ω => ∑ n ∈ Finset.Ico N m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ *
          (R n ω - C * B * (3 : ℝ) ^ (-((n : ℝ) * γ)))) = fun _ => 0 := by
        funext ω
        rw [he, Finset.sum_empty]
      rw [this]
      exact osBound_zero P hΘ0
  have hY' := hY.mono_scale (θ' := (1 + C * ((3 : ℝ) ^ (1 + γ) / ((3 : ℝ) ^ (1 + γ) - 1)) +
    C * (1 / ((3 : ℝ) ^ (1 + -γ) - 1)) + C * (1 / (1 - (3 : ℝ) ^ (-κ)))) * B *
      (3 : ℝ) ^ (-((m : ℝ) * s))) (by
    rw [hΘ]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB.le) hF.le
    linarith)
  have hmeas : Measurable (fun ω => B * ((3 : ℝ) ^ m)⁻¹ +
      ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * R n ω -
      (1 + C * ((3 : ℝ) ^ (1 + γ) / ((3 : ℝ) ^ (1 + γ) - 1)) +
        C * (1 / ((3 : ℝ) ^ (1 + -γ) - 1)) + C * (1 / (1 - (3 : ℝ) ^ (-κ)))) * B *
        (3 : ℝ) ^ (-((m : ℝ) * γ))) := by
    refine (measurable_const.add (Finset.measurable_sum _ fun n hn => ?_)).sub measurable_const
    exact (hRm n (Finset.mem_range.1 hn)).const_mul _
  refine hY'.of_le hmeas fun ω => ?_
  have hsplit := Finset.sum_range_add_sum_Ico (fun n => (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * R n ω)
    hNm
  have hsmall : ∑ n ∈ Finset.range N, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * R n ω ≤
      C * ((3 : ℝ) ^ (1 + γ) / ((3 : ℝ) ^ (1 + γ) - 1)) * B *
        (3 : ℝ) ^ (-((m : ℝ) * γ)) := by
    refine le_trans (Finset.sum_le_sum fun n hn => ?_)
      (small_scales hγ hθ0 hθ1 hθ hC hB m N hN1)
    exact mul_le_mul_of_nonneg_left
      (hR1 n (lt_of_lt_of_le (Finset.mem_range.1 hn) hNm) ω) (ha n).le
  have hsp : ∑ n ∈ Finset.Ico N m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * R n ω =
      ∑ n ∈ Finset.Ico N m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ *
        (R n ω - C * B * (3 : ℝ) ^ (-((n : ℝ) * γ))) +
      ∑ n ∈ Finset.Ico N m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ *
        (C * B * (3 : ℝ) ^ (-((n : ℝ) * γ))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hdet : ∑ n ∈ Finset.Ico N m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ *
        (C * B * (3 : ℝ) ^ (-((n : ℝ) * γ))) ≤
      C * (1 / ((3 : ℝ) ^ (1 + -γ) - 1)) * B * (3 : ℝ) ^ (-((m : ℝ) * γ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (det_scales hγ hγ1 hC hB m)
    · intro n hn
      rw [Finset.mem_Ico] at hn
      exact Finset.mem_range.2 hn.2
    · intro n _ _
      have := ha n
      positivity
  have hBm : B * ((3 : ℝ) ^ m)⁻¹ ≤ B * (3 : ℝ) ^ (-((m : ℝ) * γ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hB.le
    rw [inv_pow_eq_rpow]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    nlinarith
  generalize C * ((3 : ℝ) ^ (1 + γ) / ((3 : ℝ) ^ (1 + γ) - 1)) = K₁ at hsmall hK1 ⊢
  generalize C * (1 / ((3 : ℝ) ^ (1 + -γ) - 1)) = K₂ at hdet hK2 ⊢
  generalize C * (1 / (1 - (3 : ℝ) ^ (-κ))) = K₃ at hK3 ⊢
  generalize (3 : ℝ) ^ (-((m : ℝ) * γ)) = E at hsmall hdet hBm hE ⊢
  have hK3E : 0 ≤ K₃ * B * E := by positivity
  linarith

end ScaleSum

/-- **The sum over the scales in the proof of Lemma 11.11.** With `γ = α(d-s)/8` and
`σ = (s+d)/2 - 3α(d-s)/8`, if `R n ≤ C B 3^{nγ}` and `R n - C B 3^{-nγ} ≤ O₁(C B 3^{-nσ})` for
`n < m`, then `B 3^{-m} + ∑_{n<m} 3^{n-m} R n - C' B 3^{-mγ} ≤ O₁(C' B 3^{-ms})`, where `C'`
depends only on `d`, `α`, `s` and `C`. -/
theorem exists_osBound_sum_scales {d : ℕ} {α s C : ℝ} (hα : 0 < α) (hαd : α ≤ 1 / (4 * d))
    (hs : 0 < s) (hsd : s < d) (hC : 0 < C) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P] (B : ℝ), 0 < B → ∀ (m : ℕ) (R : ℕ → Ω → ℝ),
      (∀ n < m, ∀ ω, R n ω ≤ C * B * (3 : ℝ) ^ ((n : ℝ) * (α * ((d : ℝ) - s) / 8))) →
      (∀ n < m, OsBound P (fun ω => R n ω - C * B * (3 : ℝ) ^ (-((n : ℝ) *
          (α * ((d : ℝ) - s) / 8)))) 1
        (C * B * (3 : ℝ) ^ (-((n : ℝ) * ((s + d) / 2 - 3 * α * ((d : ℝ) - s) / 8))))) →
      OsBound P (fun ω => B * ((3 : ℝ) ^ m)⁻¹ +
          ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * ((3 : ℝ) ^ m)⁻¹ * R n ω -
          C' * B * (3 : ℝ) ^ (-((m : ℝ) * (α / 8) * ((d : ℝ) - s)))) 1
        (C' * B * (3 : ℝ) ^ (-((m : ℝ) * s))) := by
  have hd : (0 : ℝ) < d := hs.trans hsd
  have hd1 : (1 : ℝ) ≤ d := by
    have : 0 < d := Nat.cast_pos.1 hd
    exact_mod_cast this
  have hαd' : α * d ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * d)).1 hαd
    linarith
  have hα4 : α ≤ 1 / 4 := by nlinarith
  have hD : 0 < (d : ℝ) - s := sub_pos.2 hsd
  set γ : ℝ := α * ((d : ℝ) - s) / 8 with hγdef
  set κ : ℝ := ((s + d) / 2 - 3 * α * ((d : ℝ) - s) / 8 - s) / 2 with hκdef
  have hγ : 0 < γ := by positivity
  have hκ1 : 13 * ((d : ℝ) - s) / 64 ≤ κ := by
    have := mul_le_mul_of_nonneg_left hα4 hD.le
    rw [hκdef]
    nlinarith
  have hκ2 : κ ≤ ((d : ℝ) - s) / 4 := by
    have := mul_nonneg hα.le hD.le
    rw [hκdef]
    nlinarith
  have hκ : 0 < κ := by nlinarith
  have hγκ : 2 * γ * (s + κ) ≤ κ := by
    have h1 : 2 * γ * (s + κ) ≤ 2 * γ * d :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 2 * γ * d = ((d : ℝ) - s) * (α * d) / 4 := by rw [hγdef]; ring
    have h3 : ((d : ℝ) - s) * (α * d) ≤ ((d : ℝ) - s) * (1 / 4) :=
      mul_le_mul_of_nonneg_left hαd' hD.le
    linarith
  obtain ⟨C', hC', h⟩ := ScaleSum.exists_osBound_sum_scales_aux (σ := (s + d) / 2 -
    3 * α * ((d : ℝ) - s) / 8) hγ hs hκ (by rw [hκdef]; ring) hγκ hC
  refine ⟨C', hC', fun P _ B hB m R h1 h2 => ?_⟩
  have e : (m : ℝ) * (α / 8) * ((d : ℝ) - s) = (m : ℝ) * γ := by rw [hγdef]; ring
  rw [e]
  exact h P B hB m R h1 h2

end QSH
