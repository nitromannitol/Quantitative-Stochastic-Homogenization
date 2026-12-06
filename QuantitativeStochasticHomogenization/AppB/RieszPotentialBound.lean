import PDEFoundation.Sobolev.Inequalities.ConvexRieszOperator

/-!
# The Riesz potential of order one from `L²` to `L^t`

A step of Proposition B.11 on bounded Lipschitz domains. For a measurable `V` of Euclidean
diameter at most `D` in dimension `d`, the Riesz potential `x ↦ ∫_V |x - y|^{1-d} f(y) dy`
(`PDE.lintegralRieszOn`) maps `L²(V)` to `L^t(V)` as soon as `t ≥ 2` and `1/t > 1/2 - 1/d`, i.e.
`t` is below the Sobolev exponent `2d/(d-2)` (any `t ≥ 2` if `d = 2`):
`‖∫_V |· - y|^{1-d} f(y) dy‖_{L^t(V)} ≤ C(d, t, D) ‖f‖_{L²(V)}`
(`lintegral_rieszPotential_rpow_le`).

This is Young's convolution inequality for the kernel `|z|^{1-d}` truncated to `|z| ≤ D + 1`,
which lies in `L^r` for `1/r = 1/t + 1/2`. It is proved by the Hölder inequality for three
functions applied to the factorization
`|x - y|^{1-d} f(y) = (k^r f²)^{1/t} (k^r)^{1/2} (f²)^{1/2 - 1/t}`, `k = |x - y|^{1-d}`,
followed by Tonelli.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- The power `|x - y|^s` of the distance, as an extended nonnegative real. -/
private def rieszKernelPow {d : ℕ} (s : ℝ) (x y : PDE.Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (PDE.vecEuclideanNorm (x - y) ^ s)

private theorem measurable_rieszKernelPow {d : ℕ} (s : ℝ) :
    Measurable fun q : PDE.Vec d × PDE.Vec d => rieszKernelPow s q.1 q.2 :=
  ENNReal.measurable_ofReal.comp
    ((PDE.continuous_vecEuclideanNorm.comp
      (continuous_fst.sub continuous_snd)).measurable.pow_const _)

private theorem measurable_rieszKernelPow_right {d : ℕ} (s : ℝ) (x : PDE.Vec d) :
    Measurable fun y : PDE.Vec d => rieszKernelPow s x y :=
  ENNReal.measurable_ofReal.comp
    ((PDE.continuous_vecEuclideanNorm.comp
      (continuous_const.sub continuous_id)).measurable.pow_const _)

private theorem rieszKernelPow_rpow {d : ℕ} {s r : ℝ} (hr : 0 ≤ r) (x y : PDE.Vec d) :
    rieszKernelPow s x y ^ r = rieszKernelPow (s * r) x y := by
  unfold rieszKernelPow
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg _) _) hr,
    ← Real.rpow_mul (PDE.vecEuclideanNorm_nonneg _)]

private theorem rieszKernelPow_comm {d : ℕ} (s : ℝ) (x y : PDE.Vec d) :
    rieszKernelPow s x y = rieszKernelPow s y x := by
  unfold rieszKernelPow
  rw [PDE.vecEuclideanNorm_sub_comm]

/-- The integral of a power of the distance over a set of diameter at most `D` is bounded by the
integral over the ball of radius `D + 1`. -/
private theorem lintegral_rieszKernelPow_le {d : ℕ} {V : Set (PDE.Vec d)} {D : ℝ}
    (hVD : PDE.HasEuclideanDiameterLE V D) (hD : 0 ≤ D) (s : ℝ) {x : PDE.Vec d} (hx : x ∈ V) :
    ∫⁻ y in V, rieszKernelPow s x y ≤
      ∫⁻ z in PDE.euclideanBall (0 : PDE.Vec d) (D + 1),
        ENNReal.ofReal (PDE.vecEuclideanNorm z ^ s) := by
  have hsub : V ⊆ {y | PDE.vecEuclideanNorm (x - y) < D + 1} := fun y hy => by
    have := hVD hx hy
    show PDE.vecEuclideanNorm (x - y) < D + 1
    linarith
  rw [← PDE.lintegral_riesz_kernel_ball x (by linarith) s]
  exact lintegral_mono_set hsub

/-- The factorization of a product used in the Hölder inequality for three functions. -/
private theorem mul_eq_rpow_mul_rpow_mul_rpow {k K f : ℝ≥0∞} {r t : ℝ} (ht : 2 ≤ t) (hr0 : 0 ≤ r)
    (hr : r * (1 / t + 1 / 2) = 1) (hK : K = k ^ r) :
    k * f = (K * f ^ (2 : ℝ)) ^ (1 / t) * K ^ (1 / 2 : ℝ) *
      (f ^ (2 : ℝ)) ^ (1 / 2 - 1 / t) := by
  subst hK
  have ht0 : 0 < t := by linarith
  have ha : 0 ≤ 1 / t := by positivity
  have hc : 0 ≤ 1 / 2 - 1 / t := sub_nonneg.2 (one_div_le_one_div_of_le (by norm_num) ht)
  have hk : k ^ (r * (1 / t)) * k ^ (r * (1 / 2)) = k := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hr0 ha) (mul_nonneg hr0 (by norm_num)),
      ← mul_add, hr, ENNReal.rpow_one]
  have hf : f ^ (2 * (1 / t)) * f ^ (2 * (1 / 2 - 1 / t)) = f := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg zero_le_two ha)
      (mul_nonneg zero_le_two hc), ← mul_add, show 1 / t + (1 / 2 - 1 / t) = 1 / 2 by ring,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha]
  simp only [← ENNReal.rpow_mul]
  calc k * f = (k ^ (r * (1 / t)) * k ^ (r * (1 / 2))) * (f ^ (2 * (1 / t)) *
        f ^ (2 * (1 / 2 - 1 / t))) := by rw [hk, hf]
    _ = _ := by ring

/-- The pointwise Hölder bound of the Riesz potential. -/
private theorem lintegralRieszOn_rpow_le {d : ℕ} {V : Set (PDE.Vec d)} {f : PDE.Vec d → ℝ≥0∞}
    (hf : Measurable f) {r t : ℝ} (ht : 2 ≤ t) (hr0 : 0 ≤ r) (hr : r * (1 / t + 1 / 2) = 1)
    (x : PDE.Vec d) :
    PDE.lintegralRieszOn V f x ^ t ≤
      (∫⁻ y in V, rieszKernelPow (((1 : ℝ) - d) * r) x y * f y ^ (2 : ℝ)) *
        (∫⁻ y in V, rieszKernelPow (((1 : ℝ) - d) * r) x y) ^ (t / 2) *
        (∫⁻ y in V, f y ^ (2 : ℝ)) ^ (t / 2 - 1) := by
  have ht0 : 0 < t := by linarith
  have ha : 0 ≤ 1 / t := by positivity
  have hc : 0 ≤ 1 / 2 - 1 / t := sub_nonneg.2 (one_div_le_one_div_of_le (by norm_num) ht)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ((1 : ℝ) - d) * r := ⟨_, rfl⟩
  rw [← hσ]
  have hkm : Measurable fun y => rieszKernelPow σ x y := measurable_rieszKernelPow_right σ x
  have hF1 : Measurable fun y => rieszKernelPow σ x y * f y ^ (2 : ℝ) :=
    hkm.mul (hf.pow_const _)
  have hF3 : Measurable fun y => f y ^ (2 : ℝ) := hf.pow_const _
  have hpt : ∀ y, ENNReal.ofReal (PDE.vecEuclideanNorm (x - y) ^ ((1 : ℝ) - d)) * f y =
      (rieszKernelPow σ x y * f y ^ (2 : ℝ)) ^ (1 / t) * (rieszKernelPow σ x y) ^ (1 / 2 : ℝ) *
        (f y ^ (2 : ℝ)) ^ (1 / 2 - 1 / t) := fun y =>
    mul_eq_rpow_mul_rpow_mul_rpow (k := rieszKernelPow ((1 : ℝ) - d) x y) ht hr0 hr
      (by rw [rieszKernelPow_rpow hr0, hσ])
  have hH := ENNReal.lintegral_prod_norm_pow_le (μ := volume.restrict V)
    (Finset.univ : Finset (Fin 3))
    (f := ![fun y => rieszKernelPow σ x y * f y ^ (2 : ℝ), fun y => rieszKernelPow σ x y,
      fun y => f y ^ (2 : ℝ)]) (p := ![1 / t, 1 / 2, 1 / 2 - 1 / t])
    (by
      intro i _
      fin_cases i
      · exact hF1.aemeasurable
      · exact hkm.aemeasurable
      · exact hF3.aemeasurable)
    (by
      rw [Fin.sum_univ_three]
      show 1 / t + 1 / 2 + (1 / 2 - 1 / t) = 1
      ring)
    (by
      intro i _
      fin_cases i
      · exact ha
      · norm_num
      · exact hc)
  simp only [Fin.prod_univ_three] at hH
  replace hH : ∫⁻ y in V, (rieszKernelPow σ x y * f y ^ (2 : ℝ)) ^ (1 / t) *
      (rieszKernelPow σ x y) ^ (1 / 2 : ℝ) * (f y ^ (2 : ℝ)) ^ (1 / 2 - 1 / t) ≤
      (∫⁻ y in V, rieszKernelPow σ x y * f y ^ (2 : ℝ)) ^ (1 / t) *
        (∫⁻ y in V, rieszKernelPow σ x y) ^ (1 / 2 : ℝ) *
        (∫⁻ y in V, f y ^ (2 : ℝ)) ^ (1 / 2 - 1 / t) := hH
  have hR : PDE.lintegralRieszOn V f x = ∫⁻ y in V,
      (rieszKernelPow σ x y * f y ^ (2 : ℝ)) ^ (1 / t) * (rieszKernelPow σ x y) ^ (1 / 2 : ℝ) *
        (f y ^ (2 : ℝ)) ^ (1 / 2 - 1 / t) := lintegral_congr hpt
  rw [hR]
  refine (ENNReal.rpow_le_rpow hH ht0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht0.le, ENNReal.mul_rpow_of_nonneg _ _ ht0.le,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show 1 / t * t = 1 by field_simp, show 1 / 2 * t = t / 2 by ring,
    show (1 / 2 - 1 / t) * t = t / 2 - 1 by field_simp, ENNReal.rpow_one]

private theorem measurable_rieszKernelPow_left {d : ℕ} (s : ℝ) (y : PDE.Vec d) :
    Measurable fun x : PDE.Vec d => rieszKernelPow s x y :=
  ENNReal.measurable_ofReal.comp
    ((PDE.continuous_vecEuclideanNorm.comp
      (continuous_id.sub continuous_const)).measurable.pow_const _)

/-- The `L^t(V)` norm of the Riesz potential, to the power `t`, by Tonelli. -/
private theorem lintegral_lintegralRieszOn_rpow_le {d : ℕ} {V : Set (PDE.Vec d)} {D : ℝ}
    (hVm : MeasurableSet V) (hVD : PDE.HasEuclideanDiameterLE V D) (hD : 0 ≤ D)
    {f : PDE.Vec d → ℝ≥0∞} (hf : Measurable f) {r t : ℝ} (ht : 2 ≤ t) (hr0 : 0 ≤ r)
    (hr : r * (1 / t + 1 / 2) = 1) {M : ℝ≥0∞}
    (hM : M = ∫⁻ z in PDE.euclideanBall (0 : PDE.Vec d) (D + 1),
      ENNReal.ofReal (PDE.vecEuclideanNorm z ^ (((1 : ℝ) - d) * r))) :
    ∫⁻ x in V, PDE.lintegralRieszOn V f x ^ t ≤
      M ^ (1 + t / 2) * (∫⁻ y in V, f y ^ (2 : ℝ)) ^ (t / 2) := by
  have ht0 : 0 < t := by linarith
  have ht2 : 0 ≤ t / 2 := by positivity
  have hf2 : Measurable fun y => f y ^ (2 : ℝ) := hf.pow_const _
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = ((1 : ℝ) - d) * r := ⟨_, rfl⟩
  rw [← hσ] at hM
  obtain ⟨S, hS⟩ : ∃ S : ℝ≥0∞, S = ∫⁻ y in V, f y ^ (2 : ℝ) := ⟨_, rfl⟩
  have hsq : Measurable fun q : PDE.Vec d × PDE.Vec d =>
      rieszKernelPow σ q.1 q.2 * f q.2 ^ (2 : ℝ) :=
    (measurable_rieszKernelPow σ).mul ((hf.comp measurable_snd).pow_const _)
  have hI1 : Measurable fun x => ∫⁻ y in V, rieszKernelPow σ x y * f y ^ (2 : ℝ) :=
    Measurable.lintegral_prod_right' (ν := volume.restrict V) hsq
  have hI2 : ∀ x ∈ V, ∫⁻ y in V, rieszKernelPow σ x y ≤ M := fun x hx =>
    hM ▸ lintegral_rieszKernelPow_le hVD hD σ hx
  have hswap : ∫⁻ x in V, ∫⁻ y in V, rieszKernelPow σ x y * f y ^ (2 : ℝ) ≤ M * S := by
    rw [lintegral_lintegral_swap hsq.aemeasurable]
    calc ∫⁻ y in V, ∫⁻ x in V, rieszKernelPow σ x y * f y ^ (2 : ℝ)
        = ∫⁻ y in V, (∫⁻ x in V, rieszKernelPow σ x y) * f y ^ (2 : ℝ) :=
          lintegral_congr fun y => lintegral_mul_const _ (measurable_rieszKernelPow_left σ y)
      _ ≤ ∫⁻ y in V, M * f y ^ (2 : ℝ) := setLIntegral_mono' hVm fun y hy => by
          refine mul_le_mul_left ?_ _
          simp_rw [rieszKernelPow_comm σ _ y]
          exact hI2 y hy
      _ = M * S := by rw [hS, lintegral_const_mul _ hf2]
  calc ∫⁻ x in V, PDE.lintegralRieszOn V f x ^ t
      ≤ ∫⁻ x in V, (∫⁻ y in V, rieszKernelPow σ x y * f y ^ (2 : ℝ)) * M ^ (t / 2) *
          S ^ (t / 2 - 1) := setLIntegral_mono' hVm fun x hx =>
        (hσ ▸ hS ▸ lintegralRieszOn_rpow_le hf ht hr0 hr x).trans (by
          gcongr
          exact hI2 x hx)
    _ = (∫⁻ x in V, ∫⁻ y in V, rieszKernelPow σ x y * f y ^ (2 : ℝ)) * M ^ (t / 2) *
          S ^ (t / 2 - 1) := by
        rw [lintegral_mul_const _ (hI1.mul_const _), lintegral_mul_const _ hI1]
    _ ≤ (M * S) * M ^ (t / 2) * S ^ (t / 2 - 1) := by gcongr
    _ = (M ^ (1 : ℝ) * M ^ (t / 2)) * (S ^ (1 : ℝ) * S ^ (t / 2 - 1)) := by
        rw [ENNReal.rpow_one, ENNReal.rpow_one]
        ring
    _ = M ^ (1 + t / 2) * S ^ (t / 2) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one ht2,
          ← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by linarith),
          show (1 : ℝ) + (t / 2 - 1) = t / 2 by ring]
    _ = _ := by rw [hS]

/-- **The Riesz potential from `L²` to `L^t`.** In dimension `d`, for `2 ≤ t` with
`1/2 - 1/d < 1/t` (that is, `t < 2d/(d-2)` if `d ≥ 3`), there is `C(d, t, D)` such that for every
measurable `V` of Euclidean diameter at most `D` and every measurable `f ≥ 0`,
`‖∫_V |· - y|^{1-d} f(y) dy‖_{L^t(V)} ≤ C ‖f‖_{L²(V)}`. -/
theorem lintegral_rieszPotential_rpow_le {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 2 ≤ t)
    (htd : 1 / 2 - 1 / (d : ℝ) < 1 / t) {D : ℝ} (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V : Set (PDE.Vec d)} (f : PDE.Vec d → ℝ≥0∞), MeasurableSet V →
      PDE.HasEuclideanDiameterLE V D → Measurable f →
      (∫⁻ x in V, PDE.lintegralRieszOn V f x ^ t) ^ (1 / t) ≤
        ENNReal.ofReal C * (∫⁻ y in V, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / t + 1 / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = a⁻¹ := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hra : r * (1 / t + 1 / 2) = 1 := by rw [← ha, hr]; exact inv_mul_cancel₀ ha0.ne'
  have hlow : (d : ℝ) - 1 < a * d := by
    have h1 : 1 - 1 / (d : ℝ) < a := by rw [ha]; linarith
    have := mul_lt_mul_of_pos_right h1 hd0
    rwa [show (1 - 1 / (d : ℝ)) * d = d - 1 by field_simp] at this
  have hσ : -(d : ℝ) < ((1 : ℝ) - d) * r := by
    have h1 := mul_lt_mul_of_pos_right hlow hr0
    have h2 : a * d * r = d := by
      rw [show a * d * r = (r * a) * d by ring, show r * a = 1 by rw [← ha] at hra; exact hra,
        one_mul]
    nlinarith
  have hfin : ∫⁻ z in PDE.euclideanBall (0 : PDE.Vec d) (D + 1),
      ENNReal.ofReal (PDE.vecEuclideanNorm z ^ (((1 : ℝ) - d) * r)) < ∞ :=
    ((PDE.integrableOn_vecEuclideanNorm_rpow_euclideanBall_iff hd (by linarith)).2
      hσ).lintegral_lt_top
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞, M = ∫⁻ z in PDE.euclideanBall (0 : PDE.Vec d) (D + 1),
      ENNReal.ofReal (PDE.vecEuclideanNorm z ^ (((1 : ℝ) - d) * r)) := ⟨_, rfl⟩
  rw [← hM] at hfin
  have hMa : 0 ≤ 1 / t + 1 / 2 := by positivity
  refine ⟨(M ^ (1 / t + 1 / 2)).toReal, ENNReal.toReal_nonneg, fun f hV hVD hf => ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hMa hfin.ne)]
  calc (∫⁻ x in _, PDE.lintegralRieszOn _ f x ^ t) ^ (1 / t)
      ≤ (M ^ (1 + t / 2) * (∫⁻ y in _, f y ^ (2 : ℝ)) ^ (t / 2)) ^ (1 / t) :=
        ENNReal.rpow_le_rpow (lintegral_lintegralRieszOn_rpow_le hV hVD hD hf ht hr0.le hra hM)
          (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, show (1 + t / 2) * (1 / t) = 1 / t + 1 / 2 by field_simp,
          show t / 2 * (1 / t) = 1 / 2 by field_simp]

end QSH
