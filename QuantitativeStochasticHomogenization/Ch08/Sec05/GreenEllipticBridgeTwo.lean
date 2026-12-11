import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenEllipticBridgeTime

/-!
# Section 8.5: the gradient of `G = ellipticGreenOf P` in `d = 2`, the time bound

For `d = 2` the slice bound `‖∇ₓP(t)‖_{L̲²(B_{√t}(z))} ≲ t^{-d/2-1/2}` used for `d ≥ 3`
(`greenGradientTimeSq_of_energyBound`) gives `∫_A |∇ₓP(t)|² ≲ t^{-2}` on an annulus `A`, which
is not enough to integrate `∇ₓP` in time against a weight. Here the gain `t^{-γ}` comes from the
oscillation of `P` on parabolic cylinders of a fixed radius:

* `NashHolderOscillationPar P γ K`: `|P(s, x, y) - P(s', x', y)| ≤ K (r²/t)^γ t^{-d/2}` for
  `(x, s), (x', s') ∈ Q_r(t, x₀)` (`backwardCylinder`) and `4r² ≤ t`. It follows from team C's
  `greenHolderGain_statement` (b24, the interior part of Proposition E.3 with (E.7)/(8.47)) and the
  symmetry (E.3), with `γ = γ₀/2` (`nashHolderOscillationPar_of_holderGain`; ruling lc-coord
  10 Dec 2026 09:32Z, check coord-check-q30m10e).
* Lemma 8.2 at the centre `(t + δ, x₀)` on `B_ρ(x₀)`, then Lemma 8.1 on `Q_{2ρ}(t + δ, x₀)` for
  `P - P(t + δ - ρ², x₀, y)`, then the oscillation on `Q_{4ρ}(t + δ, x₀)`: for almost every time of
  `(t, t + δ)`, `‖∇ₓP‖_{L̲²(B_ρ(x₀))} ≲ ρ⁻¹ (ρ²/t)^γ t^{-d/2}` (`green_ball_ae_holder`), and at the
  exact time `t` by M4 (`green_slice_holder`).
* `GreenGradientTimeSq` for `d ≥ 2` (`greenGradientTimeSq_of_holder`), with the weight
  `t^{1/2} + t^{1+γ}`.

Filled gap: the print does not form `∫_0^∞ ∇ₓP dt` for `d = 2` (AKM.txt 20217-20275 works with the
oscillation of `G`); this time bound is the input of the step "G is a solution with gradient DG"
in `d = 2` (ruling lc-coord 10 Dec 2026 09:24Z, option (1)).
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace QSH

variable {d : ℕ}

/-! ## The oscillation of `P` on parabolic cylinders -/

/-- **The oscillation of `P(·, ·, y)` on the backward cylinder `Q_r(t, x₀)`**:
`|P(s, x, y) - P(s', x', y)| ≤ K (r²/t)^γ t^{-d/2}` for `(x, s), (x', s') ∈ Q_r(t, x₀)` and
`4r² ≤ t`. It follows from team C's `greenHolderGain_statement` (b24, the interior part of
Proposition E.3 with (E.7)/(8.47)) and the symmetry (E.3), with `γ = γ₀/2`
(`nashHolderOscillationPar_of_holderGain`). The spatial `NashHolderOscillation` is its case
`s = s'`. -/
def NashHolderOscillationPar (P : ℝ → Vec d → Vec d → ℝ) (γ K : ℝ) : Prop :=
  ∀ (t r : ℝ) (x₀ y : Vec d), 0 < r → 4 * r ^ 2 ≤ t → ∀ z ∈ backwardCylinder x₀ t r,
    ∀ w ∈ backwardCylinder x₀ t r,
      |P z.2 z.1 y - P w.2 w.1 y| ≤ K * (r ^ 2 / t) ^ γ * t ^ (-(d : ℝ) / 2)

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}

/-- **`NashHolderOscillationPar` from b24 and the symmetry (E.3)**: the conclusion of team C's
`greenHolderGain_statement` (b24) for one Green function `P` and one `α ≥ 0`, with exponent `γ₀`
and constant `C`, gives `NashHolderOscillationPar P (γ₀/2) (max C 0)`: b24 at the centre
`(t, x₀)`, radius `ρ = r ≤ √t/2`, for `P(·, y, ·) = P(·, ·, y)`, with the Gaussian factor `≤ 1`
and `(r/√t)^{γ₀} = (r²/t)^{γ₀/2}`. -/
theorem nashHolderOscillationPar_of_holderGain (hP : IsParabolicGreenFunction a P DxP DyP)
    {γ₀ α C : ℝ} (hα : 0 ≤ α)
    (hb : ∀ s : ℝ, 0 < s → ∀ x y : Vec d, ∀ ρ ∈ Ioc (0 : ℝ) (Real.sqrt s / 2),
      ∀ z ∈ backwardCylinder y s ρ, ∀ w ∈ backwardCylinder y s ρ,
        |P z.2 x z.1 - P w.2 x w.1| ≤
          C * (ρ / Real.sqrt s) ^ γ₀ * s ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * s))) :
    NashHolderOscillationPar P (γ₀ / 2) (max C 0) := by
  intro t r x₀ y hr h4 z hz w hw
  have ht : 0 < t := by nlinarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hρ : r ≤ Real.sqrt t / 2 := by
    have h2 : Real.sqrt ((2 * r) ^ 2) ≤ Real.sqrt t := Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.sqrt_sq (by positivity)] at h2
    linarith
  have hz2 : 0 < z.2 := by have := hz.2.1; nlinarith
  have hw2 : 0 < w.2 := by have := hw.2.1; nlinarith
  have h := hb t ht y x₀ r ⟨hr, hρ⟩ z hz w hw
  rw [← hP.symm z.2 hz2 z.1 y, ← hP.symm w.2 hw2 w.1 y] at h
  have hexp : Real.exp (-α * euclideanSq (y - x₀) / (4 * t)) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [euclideanSq_nonneg (y - x₀)]) (by positivity))
  have hpow : (r / Real.sqrt t) ^ γ₀ = (r ^ 2 / t) ^ (γ₀ / 2) := by
    have e : r ^ 2 / t = (r / Real.sqrt t) ^ (2 : ℝ) := by
      rw [Real.rpow_two, div_pow, Real.sq_sqrt ht.le]
    rw [e, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hX : 0 ≤ (r ^ 2 / t) ^ (γ₀ / 2) * t ^ (-(d : ℝ) / 2) := by positivity
  calc |P z.2 z.1 y - P w.2 w.1 y|
      ≤ C * (r / Real.sqrt t) ^ γ₀ * t ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (y - x₀) / (4 * t)) := h
    _ = C * ((r ^ 2 / t) ^ (γ₀ / 2) * t ^ (-(d : ℝ) / 2)) *
          Real.exp (-α * euclideanSq (y - x₀) / (4 * t)) := by rw [hpow]; ring
    _ ≤ max C 0 * ((r ^ 2 / t) ^ (γ₀ / 2) * t ^ (-(d : ℝ) / 2)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) hexp (Real.exp_pos _).le
          (mul_nonneg (le_max_right _ _) hX)
    _ = _ := by ring

/-- **The spatial oscillation `NashHolderOscillation` from `NashHolderOscillationPar` and (8.47)**:
for `4r² ≤ t` the points `(x, t)`, `(x', t)` lie in the cylinder `Q_r(t + r²/2, x₀)`, and
`(r²/s)^γ s^{-d/2}` decreases in `s`; for `r² ≤ t < 4r²` both values are at most `K t^{-d/2}` by
(8.47) and `(r²/t)^γ ≥ 4^{-γ}`. Filled gap: the print uses Nash's estimate on balls at a fixed
time; here it is read off the oscillation on parabolic cylinders. -/
theorem nashHolderOscillation_of_par {α K γ Kp : ℝ} (hNA : NashAronsonUpperBound P α K)
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hKp : 0 ≤ Kp) (hH : NashHolderOscillationPar P γ Kp) :
    NashHolderOscillation P γ (max Kp (2 * K * 4 ^ γ)) := by
  intro t r x₀ y hr hrt x hx x' hx'
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have ht : 0 < t := lt_of_lt_of_le hr2 hrt
  have hT : 0 ≤ t ^ (-(d : ℝ) / 2) := Real.rpow_nonneg ht.le _
  have hQ : 0 ≤ (r ^ 2 / t) ^ γ := Real.rpow_nonneg (div_nonneg hr2.le ht.le) _
  have hd0 : -(d : ℝ) / 2 ≤ 0 := by
    have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith
  rcases le_or_gt (4 * r ^ 2) t with h4 | h4
  · set s := t + r ^ 2 / 2 with hs
    have hts : t ≤ s := by linarith
    have hs0 : 0 < s := by linarith
    have hz : ((x, t) : Vec d × ℝ) ∈ backwardCylinder x₀ s r :=
      ⟨hx, by show s - r ^ 2 < t; linarith, by show t < s; linarith⟩
    have hz' : ((x', t) : Vec d × ℝ) ∈ backwardCylinder x₀ s r :=
      ⟨hx', by show s - r ^ 2 < t; linarith, by show t < s; linarith⟩
    have h := hH s r x₀ y hr (by linarith) _ hz _ hz'
    have h1 : (r ^ 2 / s) ^ γ ≤ (r ^ 2 / t) ^ γ :=
      Real.rpow_le_rpow (div_nonneg hr2.le hs0.le) (div_le_div_of_nonneg_left hr2.le ht hts) hγ
    have h2 : s ^ (-(d : ℝ) / 2) ≤ t ^ (-(d : ℝ) / 2) := Real.rpow_le_rpow_of_nonpos ht hts hd0
    calc |P t x y - P t x' y| ≤ Kp * (r ^ 2 / s) ^ γ * s ^ (-(d : ℝ) / 2) := h
      _ ≤ Kp * (r ^ 2 / t) ^ γ * t ^ (-(d : ℝ) / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hKp) h2 (Real.rpow_nonneg hs0.le _)
            (mul_nonneg hKp hQ)
      _ ≤ max Kp (2 * K * 4 ^ γ) * (r ^ 2 / t) ^ γ * t ^ (-(d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ) hT
  · have hb : ∀ w : Vec d, |P t w y| ≤ K * t ^ (-(d : ℝ) / 2) := fun w => by
      have h := hNA t w y ht
      have he : Real.exp (-(α * euclideanSq (w - y)) / (4 * t)) ≤ 1 :=
        Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.2 (mul_nonneg hα (euclideanSq_nonneg _))) (by positivity))
      calc |P t w y| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (w - y)) / (4 * t)) :=
            h
        _ ≤ K * t ^ (-(d : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left he (mul_nonneg hK hT)
        _ = K * t ^ (-(d : ℝ) / 2) := mul_one _
    obtain ⟨hb1, hb2⟩ := abs_le.1 (hb x)
    obtain ⟨hb3, hb4⟩ := abs_le.1 (hb x')
    have hdiff : |P t x y - P t x' y| ≤ 2 * K * t ^ (-(d : ℝ) / 2) :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have hq4 : (1 / 4 : ℝ) ≤ r ^ 2 / t := by
      rw [le_div_iff₀ ht]
      linarith
    have hpow : (1 / 4 : ℝ) ^ γ ≤ (r ^ 2 / t) ^ γ := Real.rpow_le_rpow (by norm_num) hq4 hγ
    have h44 : (4 : ℝ) ^ γ * (1 / 4 : ℝ) ^ γ = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have h4γ : 0 ≤ (4 : ℝ) ^ γ := Real.rpow_nonneg (by norm_num) _
    calc |P t x y - P t x' y| ≤ 2 * K * t ^ (-(d : ℝ) / 2) := hdiff
      _ = 2 * K * 4 ^ γ * (1 / 4 : ℝ) ^ γ * t ^ (-(d : ℝ) / 2) := by
          rw [show 2 * K * 4 ^ γ * (1 / 4 : ℝ) ^ γ = 2 * K * ((4 : ℝ) ^ γ * (1 / 4 : ℝ) ^ γ) by
            ring, h44, mul_one]
      _ ≤ max Kp (2 * K * 4 ^ γ) * (r ^ 2 / t) ^ γ * t ^ (-(d : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _) hpow
            (Real.rpow_nonneg (by norm_num) _) (le_max_of_le_left hKp)) hT

/-! ## The slice bound on balls of a fixed radius -/

private theorem mem_ball_self_two (y : Vec d) {r : ℝ} (hr : 0 < r) : y ∈ ball y r := by
  show euclideanNorm (y - y) < r
  simpa [euclideanNorm, euclideanSq, dot] using hr

/-- **The gradient on `B_ρ(x₀)` for almost every time of `(t, t + δ)`**, `δ ≤ ρ²`, `64ρ² ≤ t`:
Lemma 8.2 at the centre `(t + δ, x₀)` with radius `ρ`, Lemma 8.1 at the same centre with radius
`2ρ` for `P - P(t + δ - ρ², x₀, y)`, and the oscillation of `P` on `Q_{4ρ}(t + δ, x₀)`.
The ruling's Caccioppoli step on `B × (t/2, t)` is taken here on cylinders of the fixed radius
`4ρ` (`ρ = 1` in `greenGradientTimeSq_of_holder`, `t ⩾ 64`): both give
`‖∇ₓP‖ ≲ ρ⁻¹ (ρ²/t)^γ t^{-d/2}`, so the same decay `t^{-γ-d/2}` in time. -/
theorem green_ball_ae_holder {C₁ C₂ γ K : ℝ} (h81 : CentredLemma81 d Λ C₁) (hC₁ : 0 ≤ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K)
    (hP : IsParabolicGreenFunction a P DxP DyP) (hH : NashHolderOscillationPar P γ K)
    {y x₀ : Vec d} {ρ t δ : ℝ} (hρ : 0 < ρ) (ht : 64 * ρ ^ 2 ≤ t) (hδ : 0 < δ)
    (hδρ : δ ≤ ρ ^ 2) :
    ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball x₀ ρ) (fun x' => DxP τ x' y) ≤
        C₂ * (C₁ * (2 * ρ)⁻¹ * (K * ((2 * (2 * ρ)) ^ 2 / (t + δ)) ^ γ *
          (t + δ) ^ (-(d : ℝ) / 2))) := by
  set t₀ := t + δ with ht₀
  have hρ2 : 0 < ρ ^ 2 := by positivity
  set m := K * ((2 * (2 * ρ)) ^ 2 / t₀) ^ γ * t₀ ^ (-(d : ℝ) / 2) with hm
  have ht₀0 : 0 < t₀ := by rw [ht₀]; nlinarith
  have hm0 : 0 ≤ m := mul_nonneg (mul_nonneg hK (Real.rpow_nonneg
    (div_nonneg (sq_nonneg _) ht₀0.le) _)) (Real.rpow_nonneg ht₀0.le _)
  -- Lemma 8.1 at `(t₀, x₀)` with radius `2ρ`, for `P - c`
  obtain ⟨u₁, hu₁1, hu₁2⟩ := exists_green_cylinder hP y x₀ (2 * (2 * ρ))
    (T₀ := t₀ - (2 * (2 * ρ)) ^ 2) (T₁ := t₀) (by nlinarith) (by nlinarith)
    Ioc_subset_Icc_self
  have hfin : volume (ball x₀ (2 * (2 * ρ)) ×ˢ Ioc (t₀ - (2 * (2 * ρ)) ^ 2) t₀) ≠ ⊤ :=
    volume_ball_prod_ne_top x₀ _ measure_Ioc_lt_top.ne
  set c := P (t₀ - ρ ^ 2) x₀ y with hc
  set v := subConstParH1Fin (measurableSet_ball' x₀ _) hfin u₁ c with hv
  have hvs := isParabolicSolution_subConstParH1Fin (measurableSet_ball' x₀ _) hfin hu₁2 c
  have h1 := vectorRms_grad_le_of_centredLemma81 h81 hC₁ a x₀ t₀ (2 * ρ) (by positivity) v hvs
  have hsc : scalarRms volume (backwardCylinder x₀ t₀ (2 * (2 * ρ))) v.toFun ≤ m := by
    refine scalarRms_le_of_abs_le hm0 fun z hz => ?_
    rw [hv, subConstParH1Fin_toFun, (hu₁1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).1, hc]
    exact hH t₀ (2 * (2 * ρ)) x₀ y (by positivity) (by nlinarith) z hz (x₀, t₀ - ρ ^ 2)
      ⟨mem_ball_self_two x₀ (by positivity), by constructor <;> nlinarith⟩
  -- Lemma 8.2 at `(t₀, x₀)` with radius `ρ`
  obtain ⟨u₂, hu₂1, hu₂2⟩ := exists_green_cylinder hP y x₀ (2 * ρ)
    (T₀ := t₀ - (2 * ρ) ^ 2) (T₁ := t₀) (by nlinarith) (by nlinarith) Ioc_subset_Icc_self
  have h2 := h82 a x₀ t₀ ρ hρ u₂ hu₂2
  have hgrad : vectorRms volume (backwardCylinder x₀ t₀ (2 * ρ)) u₂.grad =
      vectorRms volume (backwardCylinder x₀ t₀ (2 * ρ)) v.grad := by
    refine vectorRms_congr_on (measurableSet_backwardCylinder _ _ _) fun z hz => ?_
    have hz1 : z ∈ ball x₀ (2 * (2 * ρ)) ×ˢ Ioc (t₀ - (2 * (2 * ρ)) ^ 2) t₀ :=
      ⟨ball_subset_ball_t815 (by linarith) hz.1, by
        constructor
        · nlinarith [hz.2.1]
        · exact hz.2.2.le⟩
    rw [(hu₂1 z ⟨hz.1, Ioo_subset_Ioc_self hz.2⟩).2, hv, subConstParH1Fin_grad,
      (hu₁1 z hz1).2]
  have hsub : Ioo t (t + δ) ⊆ Ioc (t₀ - ρ ^ 2) t₀ := fun τ hτ =>
    ⟨by linarith [hτ.1], hτ.2.le⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h2,
    ae_restrict_mem measurableSet_Ioo] with τ hτ hτm
  have hball : ∀ x' ∈ ball x₀ ρ, DxP τ x' y = u₂.grad (x', τ) := fun x' hx' =>
    ((hu₂1 (x', τ) ⟨ball_subset_ball_t815 (by linarith) hx',
      ⟨by nlinarith [hτm.1], by linarith [hτm.2]⟩⟩).2).symm
  rw [vectorRms_congr_on (measurableSet_ball' x₀ ρ) hball]
  refine hτ.trans (mul_le_mul_of_nonneg_left ?_ hC₂)
  rw [hgrad]
  refine h1.trans (mul_le_mul_of_nonneg_left hsc ?_)
  have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * ρ by positivity)
  positivity

/-- The constant of the fixed-radius slice bound. -/
noncomputable def greenHolderSliceConst (C₁ C₂ K γ ρ : ℝ) : ℝ :=
  C₂ * (C₁ * (2 * ρ)⁻¹ * (K * ((2 * (2 * ρ)) ^ 2) ^ γ))

theorem greenHolderSliceConst_nonneg {C₁ C₂ K γ ρ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hK : 0 ≤ K) (hρ : 0 < ρ) : 0 ≤ greenHolderSliceConst C₁ C₂ K γ ρ := by
  unfold greenHolderSliceConst
  have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * ρ by positivity)
  positivity

/-- **The slice bound at the exact time `t`** on `B_ρ(z)`, `64ρ² ≤ t`:
`‖∇ₓP(t, ·, y)‖_{L̲²(B_ρ(z))} ≤ L t^{-γ-d/2}`, from `green_ball_ae_holder` with `δ = ρ²` and the
exact-time step (erratum 8.5-c (i), `green_slice_le_of_ae_of_grad`). Only the weak gradients of
the slices `P(t, ·, y)` are used. -/
theorem green_slice_holder_of_weakGradient {C₁ C₂ γ K : ℝ} (h81 : CentredLemma81 d Λ C₁)
    (hC₁ : 0 ≤ C₁) (h82 : CentredLemma82 d Λ C₂) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hP : IsParabolicGreenFunction a P DxP DyP)
    (hRx : ∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hH : NashHolderOscillationPar P γ K) {y z : Vec d} {ρ t : ℝ} (hρ : 0 < ρ)
    (ht : 64 * ρ ^ 2 ≤ t) :
    (∀ i, MemLp (fun x => DxP t x y i) 2 (volume.restrict (ball z ρ))) ∧
      vectorRms volume (ball z ρ) (fun x => DxP t x y) ≤
        greenHolderSliceConst C₁ C₂ K γ ρ * t ^ (-γ - (d : ℝ) / 2) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have ht0 : 0 < t := by linarith
  have hL := greenHolderSliceConst_nonneg (γ := γ) hC₁ hC₂ hK hρ
  have hae := green_ball_ae_holder (x₀ := z) (y := y) h81 hC₁ h82 hC₂ hK hP hH hρ ht hρ2 le_rfl
  refine green_slice_le_of_ae_of_grad hP hRx y z (isOpen_ball z ρ) subset_rfl
    (volume_ball_pos z hρ).ne' ht0 hρ2 (by positivity) ?_
  have ht1 : 0 < t + ρ ^ 2 := by linarith
  have hmono : (t + ρ ^ 2) ^ (-γ - (d : ℝ) / 2) ≤ t ^ (-γ - (d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos ht0 (by linarith)
      (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
  have heq : C₂ * (C₁ * (2 * ρ)⁻¹ * (K * ((2 * (2 * ρ)) ^ 2 / (t + ρ ^ 2)) ^ γ *
      (t + ρ ^ 2) ^ (-(d : ℝ) / 2))) =
      greenHolderSliceConst C₁ C₂ K γ ρ * (t + ρ ^ 2) ^ (-γ - (d : ℝ) / 2) := by
    rw [Real.div_rpow (by positivity) ht1.le, greenHolderSliceConst,
      show -γ - (d : ℝ) / 2 = -γ + (-(d : ℝ) / 2) by ring, Real.rpow_add ht1,
      Real.rpow_neg ht1.le]
    ring
  filter_upwards [hae] with τ hτ
  rw [heq] at hτ
  exact hτ.trans (mul_le_mul_of_nonneg_left hmono hL)

/-- **The slice bound at the exact time `t`** (`green_slice_holder_of_weakGradient` with the slice
gradients of `IsParabolicGreenRegular`). -/
theorem green_slice_holder {C₁ C₂ γ K : ℝ} (h81 : CentredLemma81 d Λ C₁) (hC₁ : 0 ≤ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hP : IsParabolicGreenFunction a P DxP DyP) (hR : IsParabolicGreenRegular a P DxP DyP DDP)
    (hH : NashHolderOscillationPar P γ K) {y z : Vec d} {ρ t : ℝ} (hρ : 0 < ρ)
    (ht : 64 * ρ ^ 2 ≤ t) :
    (∀ i, MemLp (fun x => DxP t x y i) 2 (volume.restrict (ball z ρ))) ∧
      vectorRms volume (ball z ρ) (fun x => DxP t x y) ≤
        greenHolderSliceConst C₁ C₂ K γ ρ * t ^ (-γ - (d : ℝ) / 2) :=
  green_slice_holder_of_weakGradient h81 hC₁ h82 hC₂ hK hγ hP (fun t y ht => hR.1 t y ht) hH hρ ht

/-- **One time slice on the annulus**, `t ≥ 64ρ²`: `∫_A |∂_iP(t, ·, y)|² ≤ |A_ρ| (L t^{-γ-d/2})²`,
`A_ρ` the annulus enlarged by `ρ`, by averaging over the centres. Only the weak gradients of the
slices `P(t, ·, y)` are used. -/
theorem lintegral_greenDxP_sq_poleAnnulus_le_holder_of_weakGradient {C₁ C₂ γ K : ℝ}
    (h81 : CentredLemma81 d Λ C₁) (hC₁ : 0 ≤ C₁) (h82 : CentredLemma82 d Λ C₂) (hC₂ : 0 ≤ C₂)
    (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hP : IsParabolicGreenFunction a P DxP DyP)
    (hRx : ∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hH : NashHolderOscillationPar P γ K)
    {y : Vec d} {δ M ρ t : ℝ} (hρ : 0 < ρ) (ht : 64 * ρ ^ 2 ≤ t) (i : Fin d) :
    ∫⁻ w in poleAnnulus y δ M, ‖DxP t w y i‖ₑ ^ 2 ≤
      volume (poleAnnulus y (δ - ρ) (M + ρ)) *
        ENNReal.ofReal ((greenHolderSliceConst C₁ C₂ K γ ρ * t ^ (-γ - (d : ℝ) / 2)) ^ 2) := by
  have ht0 : 0 < t := by nlinarith
  set B := greenHolderSliceConst C₁ C₂ K γ ρ * t ^ (-γ - (d : ℝ) / 2) with hB
  set V := volume (ball (0 : Vec d) ρ) with hV
  have hV0 : V ≠ 0 := volume_ball_ne_zero' 0 hρ
  have hVt : V ≠ ∞ := volume_ball_ne_top' 0 _
  have hVz : ∀ z : Vec d, volume (ball z ρ) = V := fun z => by
    rw [hV, ← preimage_add_right_ball z, measure_preimage_add_right]
  have hg : AEMeasurable (fun w => ‖DxP t w y i‖ₑ ^ 2) volume := by
    have h := ((hRx t y ht0) i).2.1.aestronglyMeasurable
    rw [Measure.restrict_univ] at h
    exact h.enorm.pow_const 2
  have hball : ∀ z ∈ poleAnnulus y (δ - ρ) (M + ρ),
      ∫⁻ w in ball z ρ, ‖DxP t w y i‖ₑ ^ 2 ≤ V * ENNReal.ofReal (B ^ 2) := by
    intro z _
    have hs := green_slice_holder_of_weakGradient (z := z) (y := y) h81 hC₁ h82 hC₂ hK hγ hP hRx hH
      hρ ht
    have h := lintegral_sq_apply_le_of_vectorRms (volume_ball_ne_top' z _) hs.1 hs.2 i
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, hVz, ENNReal.ofReal_toReal hVt]
  calc ∫⁻ w in poleAnnulus y δ M, ‖DxP t w y i‖ₑ ^ 2
      ≤ V⁻¹ * ∫⁻ z in poleAnnulus y (δ - ρ) (M + ρ),
          ∫⁻ w in ball z ρ, ‖DxP t w y i‖ₑ ^ 2 := lintegral_le_ball_average hg y hρ
    _ ≤ V⁻¹ * ∫⁻ z in poleAnnulus y (δ - ρ) (M + ρ), V * ENNReal.ofReal (B ^ 2) := by
        exact mul_le_mul_right (setLIntegral_mono' (measurableSet_poleAnnulus _ _ _) hball) _
    _ = _ := by
        rw [setLIntegral_const, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul,
          mul_comm]

/-- **One time slice on the annulus**, `t ≥ 64ρ²`
(`lintegral_greenDxP_sq_poleAnnulus_le_holder_of_weakGradient` with the slice gradients of
`IsParabolicGreenRegular`). -/
theorem lintegral_greenDxP_sq_poleAnnulus_le_holder {C₁ C₂ γ K : ℝ}
    (h81 : CentredLemma81 d Λ C₁) (hC₁ : 0 ≤ C₁) (h82 : CentredLemma82 d Λ C₂) (hC₂ : 0 ≤ C₂)
    (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hP : IsParabolicGreenFunction a P DxP DyP)
    (hR : IsParabolicGreenRegular a P DxP DyP DDP) (hH : NashHolderOscillationPar P γ K)
    {y : Vec d} {δ M ρ t : ℝ} (hρ : 0 < ρ) (ht : 64 * ρ ^ 2 ≤ t) (i : Fin d) :
    ∫⁻ w in poleAnnulus y δ M, ‖DxP t w y i‖ₑ ^ 2 ≤
      volume (poleAnnulus y (δ - ρ) (M + ρ)) *
        ENNReal.ofReal ((greenHolderSliceConst C₁ C₂ K γ ρ * t ^ (-γ - (d : ℝ) / 2)) ^ 2) :=
  lintegral_greenDxP_sq_poleAnnulus_le_holder_of_weakGradient h81 hC₁ h82 hC₂ hK hγ hP
    (fun t y ht => hR.1 t y ht) hH hρ ht i

end Green


/-! ## `GreenGradientTimeSq` for `d ≥ 2` -/

/-- The time weight `ω_γ(t) = t^{1/2} + t^{1+γ}`. -/
noncomputable def holderTimeWeight (γ t : ℝ) : ℝ := t ^ (1 / 2 : ℝ) + t ^ (1 + γ)

theorem holderTimeWeight_pos {γ t : ℝ} (ht : 0 < t) : 0 < holderTimeWeight γ t := by
  unfold holderTimeWeight
  positivity

theorem measurable_holderTimeWeight (γ : ℝ) : Measurable (holderTimeWeight γ) := by
  unfold holderTimeWeight
  fun_prop

/-- `∫_0^∞ ω_γ⁻¹ < ∞`: `ω_γ⁻¹ ≤ t^{-1/2}` on `(0, 1]` and `ω_γ⁻¹ ≤ t^{-1-γ}` on `(1, ∞)`. -/
theorem lintegral_inv_holderTimeWeight_ne_top {γ : ℝ} (hγ : 0 < γ) :
    ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal (holderTimeWeight γ t))⁻¹ ≠ ∞ := by
  have hsplit : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := fun t ht => by
    rcases le_or_gt t 1 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  have hinv : ∀ t, 0 < t → (ENNReal.ofReal (holderTimeWeight γ t))⁻¹ =
      ENNReal.ofReal (holderTimeWeight γ t)⁻¹ := fun t ht =>
    (ENNReal.ofReal_inv_of_pos (holderTimeWeight_pos ht)).symm
  have h1 : ∫⁻ t in Ioc (0 : ℝ) 1, (ENNReal.ofReal (holderTimeWeight γ t))⁻¹ ≠ ∞ := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) (Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by norm_num : (-1 : ℝ) < -(1 / 2))
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this
    refine ne_top_of_le_ne_top hi.lintegral_lt_top.ne
      (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
    rw [hinv t ht.1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg ht.1.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos ht.1 _) ?_
    unfold holderTimeWeight
    have : 0 ≤ t ^ (1 + γ) := Real.rpow_nonneg ht.1.le _
    linarith
  have h2 : ∫⁻ t in Ioi (1 : ℝ), (ENNReal.ofReal (holderTimeWeight γ t))⁻¹ ≠ ∞ := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (-(1 + γ)) : ℝ → ℝ) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine ne_top_of_le_ne_top hi.lintegral_lt_top.ne
      (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_)
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    rw [hinv t ht0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_neg ht0.le]
    refine inv_anti₀ (Real.rpow_pos_of_pos ht0 _) ?_
    unfold holderTimeWeight
    have : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht0.le _
    linarith
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_set hsplit)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h1, h2⟩) (lintegral_union_le _ _ _)

/-- For `0 < t ≤ τ`: `ω_γ(t) (L t^{-d/2} E / √t)² ≤ (1 + τ^{γ+1/2}) L² E² t^{-d-1/2}`. -/
theorem holderTimeWeight_mul_sq_le {γ t τ : ℝ} (hγ : 0 ≤ γ) (ht : 0 < t) (htτ : t ≤ τ)
    (L E : ℝ) :
    holderTimeWeight γ t * (L * (t ^ (-(d : ℝ) / 2) * E) / Real.sqrt t) ^ 2 ≤
      (1 + τ ^ (γ + 1 / 2)) * (L ^ 2 * E ^ 2 * t ^ (-(d : ℝ) - 1 / 2)) := by
  have hw : holderTimeWeight γ t ≤ (1 + τ ^ (γ + 1 / 2)) * t ^ (1 / 2 : ℝ) := by
    unfold holderTimeWeight
    have e : t ^ (1 + γ) = t ^ (1 / 2 : ℝ) * t ^ (γ + 1 / 2) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    have h1 : t ^ (γ + 1 / 2) ≤ τ ^ (γ + 1 / 2) := Real.rpow_le_rpow ht.le htτ (by linarith)
    have h2 : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
    rw [e]
    nlinarith
  have heq : t ^ (1 / 2 : ℝ) * (L * (t ^ (-(d : ℝ) / 2) * E) / Real.sqrt t) ^ 2 =
      L ^ 2 * E ^ 2 * t ^ (-(d : ℝ) - 1 / 2) := by
    have h1 : (t ^ (-(d : ℝ) / 2)) ^ 2 = t ^ (-(d : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      congr 1
      push_cast
      ring
    have h2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have h3 : t ^ (-(d : ℝ) - 1 / 2) = t ^ (1 / 2 : ℝ) * t ^ (-(d : ℝ)) / t := by
      rw [mul_div_assoc, ← Real.rpow_sub_one ht.ne', ← Real.rpow_add ht]
      congr 1
      ring
    rw [h3, div_pow, mul_pow, mul_pow, h1, h2]
    ring
  calc holderTimeWeight γ t * (L * (t ^ (-(d : ℝ) / 2) * E) / Real.sqrt t) ^ 2
      ≤ (1 + τ ^ (γ + 1 / 2)) * t ^ (1 / 2 : ℝ) *
          (L * (t ^ (-(d : ℝ) / 2) * E) / Real.sqrt t) ^ 2 :=
        mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = _ := by rw [mul_assoc, heq]

/-- `ω_γ(t) (L t^{-γ-d/2})² = L² (t^{1/2-2γ-d} + t^{1-γ-d})`. -/
theorem holderTimeWeight_mul_sq_eq {γ t : ℝ} (ht : 0 < t) (L : ℝ) :
    holderTimeWeight γ t * (L * t ^ (-γ - (d : ℝ) / 2)) ^ 2 =
      L ^ 2 * (t ^ (1 / 2 - 2 * γ - (d : ℝ)) + t ^ (1 - γ - (d : ℝ))) := by
  have h1 : (t ^ (-γ - (d : ℝ) / 2)) ^ 2 = t ^ (-2 * γ - (d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  have h2 : t ^ (1 / 2 : ℝ) * t ^ (-2 * γ - (d : ℝ)) = t ^ (1 / 2 - 2 * γ - (d : ℝ)) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have h3 : t ^ (1 + γ) * t ^ (-2 * γ - (d : ℝ)) = t ^ (1 - γ - (d : ℝ)) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  unfold holderTimeWeight
  rw [mul_pow, h1, ← h2, ← h3]
  ring

section TimeSq

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d} {DDP : ℝ → Vec d → Vec d → Mat d}

/-- **The weighted time bound of `∇ₓP` near the pole for `d ≥ 2`**, from (E.8) and the
oscillation `NashHolderOscillationPar`: `∫_A (∫_0^∞ |∂_iP(t, w, y)| dt)² dw < ∞` on every annulus
`A = {δ ≤ |w - y| ≤ M}`, `δ > 0`. Cauchy–Schwarz in time with the weight `ω_γ(t) = t^{1/2} + t^{1+γ}`;
the slice integral `∫_A |∂_iP(t)|²` is at most `|A'| L² t^{-d-1} e^{-α₁δ²/(32t)}` for
`t ≤ min(δ²/4, 64)`, bounded for `t ≤ 64` (both from (E.8), `lintegral_greenDxP_sq_poleAnnulus_le`),
and `|A'| L₂² t^{-2γ-d}` for `t > 64` (`lintegral_greenDxP_sq_poleAnnulus_le_holder`), and
`ω_γ(t) t^{-2γ-d}` is integrable at `∞` for `d ≥ 2`.

Filled gap (ruling lc-coord 10 Dec 2026 09:24Z, option (1)): the input of the step "G is a
solution with gradient DG" in `d = 2`, which the print does not write. Only the weak gradients
of the slices `P(t, ·, y)` are used. -/
theorem greenGradientTimeSq_of_holder_of_weakGradient (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {K α₁ γ KH : ℝ}
    (hK : 0 ≤ K) (hα₁ : 0 < α₁) (hγ : 0 < γ) (hKH : 0 ≤ KH)
    (hP : IsParabolicGreenFunction a P DxP DyP)
    (hRx : ∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hE8 : GreenGradientEnergyBound DxP DyP α₁ K) (hH : NashHolderOscillationPar P γ KH)
    (y : Vec d) : GreenGradientTimeSq DxP y := by
  intro δ M hδ i
  have hd0 : 0 < d := by omega
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2_at d Λ
  obtain ⟨C₁, hC₁, h81⟩ := lemma_8_1_at (d := d) hΛ hd0
  have h81' : CentredLemma81 d Λ C₁ := h81
  set L := greenSliceConst d C₂ K α₁ with hLdef
  have hL : 0 ≤ L := greenSliceConst_nonneg hC₂.le hK
  set L₂ := greenHolderSliceConst C₁ C₂ KH γ 1 with hL₂def
  set H : ℝ → ℝ≥0∞ := fun t => ∫⁻ w in poleAnnulus y δ M, ‖DxP t w y i‖ₑ ^ 2 with hHdef
  set τ := min (δ ^ 2 / 4) 64 with hτ
  have hτ0 : 0 < τ := lt_min (by positivity) (by norm_num)
  have hτ64 : τ ≤ 64 := min_le_right _ _
  set c := α₁ * δ ^ 2 / 32 with hc
  have hc0 : 0 < c := by positivity
  set k := 1 + (64 : ℝ) ^ (γ + 1 / 2) with hk
  have hk0 : 0 ≤ k := by positivity
  have hkτ' : τ ^ (γ + 1 / 2) ≤ (64 : ℝ) ^ (γ + 1 / 2) :=
    Real.rpow_le_rpow hτ0.le hτ64 (by linarith)
  have hkτ : 1 + τ ^ (γ + 1 / 2) ≤ k := by rw [hk]; linarith
  -- small times
  have hsmall : ∀ t ∈ Ioc 0 τ, ENNReal.ofReal (holderTimeWeight γ t) * H t ≤
      volume (ball y (M + δ / 2 + 1)) * ENNReal.ofReal (k * L ^ 2) *
        ENNReal.ofReal (t ^ (-(d : ℝ) - 1 / 2) * Real.exp (-c / t)) := by
    intro t ht
    have htd : t ≤ δ ^ 2 / 4 := ht.2.trans (min_le_left _ _)
    have hst : Real.sqrt t ≤ δ / 2 := by
      rw [show δ / 2 = Real.sqrt ((δ / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h := lintegral_greenDxP_sq_poleAnnulus_le_of_weakGradient hd0 h82 hC₂.le hK hα₁ hP hRx
      hE8 ht.1
      (y := y) (M := M) (δ := δ) (m := δ / 2) (by positivity) (fun z hz => by linarith [hz.1]) i
    have hvol : volume (poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t)) ≤
        volume (ball y (M + δ / 2 + 1)) :=
      measure_mono fun z hz => (show euclideanNorm (z - y) < M + δ / 2 + 1 by linarith [hz.2])
    have hE : Real.exp (-(α₁ / 4 * (δ / 2) ^ 2) / (4 * t)) ^ 2 = Real.exp (-c / t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [hc]
      field_simp
      ring
    have hw := holderTimeWeight_mul_sq_le (d := d) hγ.le ht.1 ht.2 L
      (Real.exp (-(α₁ / 4 * (δ / 2) ^ 2) / (4 * t)))
    calc ENNReal.ofReal (holderTimeWeight γ t) * H t
        ≤ ENNReal.ofReal (holderTimeWeight γ t) * (volume (ball y (M + δ / 2 + 1)) *
            ENNReal.ofReal ((L * (t ^ (-(d : ℝ) / 2) *
              Real.exp (-(α₁ / 4 * (δ / 2) ^ 2) / (4 * t))) / Real.sqrt t) ^ 2)) := by
          gcongr
          exact h.trans (by gcongr)
      _ = volume (ball y (M + δ / 2 + 1)) * ENNReal.ofReal (holderTimeWeight γ t *
            (L * (t ^ (-(d : ℝ) / 2) *
              Real.exp (-(α₁ / 4 * (δ / 2) ^ 2) / (4 * t))) / Real.sqrt t) ^ 2) := by
          rw [ENNReal.ofReal_mul (holderTimeWeight_pos ht.1).le]
          ring
      _ ≤ volume (ball y (M + δ / 2 + 1)) * ENNReal.ofReal (k * L ^ 2 *
            (t ^ (-(d : ℝ) - 1 / 2) * Real.exp (-c / t))) := by
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) (by simp)
          refine hw.trans ?_
          rw [hE]
          have : 0 ≤ L ^ 2 * Real.exp (-c / t) * t ^ (-(d : ℝ) - 1 / 2) :=
            mul_nonneg (mul_nonneg (sq_nonneg L) (Real.exp_pos _).le) (Real.rpow_nonneg ht.1.le _)
          nlinarith
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  -- middle times
  set k₂ := k * L ^ 2 * τ ^ (-(d : ℝ) - 1 / 2) with hk₂
  have hmid : ∀ t ∈ Ioc τ 64, ENNReal.ofReal (holderTimeWeight γ t) * H t ≤
      volume (ball y (|M| + 9)) * ENNReal.ofReal k₂ := by
    intro t ht
    have ht0 : 0 < t := hτ0.trans ht.1
    have hs8 : Real.sqrt t ≤ 8 := by
      have h1 := Real.sqrt_le_sqrt ht.2
      rwa [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
    have h := lintegral_greenDxP_sq_poleAnnulus_le_of_weakGradient hd0 h82 hC₂.le hK hα₁ hP hRx
      hE8 ht0
      (y := y) (M := M) (δ := δ) (m := 0) le_rfl (fun z _ => Real.sqrt_nonneg _) i
    have h0 : Real.exp (-(α₁ / 4 * (0 : ℝ) ^ 2) / (4 * t)) = 1 := by simp
    rw [h0] at h
    have hvol : volume (poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t)) ≤
        volume (ball y (|M| + 9)) :=
      measure_mono fun z hz => (show euclideanNorm (z - y) < |M| + 9 by
        linarith [hz.2, le_abs_self M])
    have hw := holderTimeWeight_mul_sq_le (d := d) hγ.le ht0 ht.2 L 1
    have hpow : t ^ (-(d : ℝ) - 1 / 2) ≤ τ ^ (-(d : ℝ) - 1 / 2) :=
      Real.rpow_le_rpow_of_nonpos hτ0 ht.1.le (by linarith)
    calc ENNReal.ofReal (holderTimeWeight γ t) * H t
        ≤ ENNReal.ofReal (holderTimeWeight γ t) * (volume (ball y (|M| + 9)) *
            ENNReal.ofReal ((L * (t ^ (-(d : ℝ) / 2) * 1) / Real.sqrt t) ^ 2)) := by
          gcongr
          exact h.trans (by gcongr)
      _ = volume (ball y (|M| + 9)) * ENNReal.ofReal (holderTimeWeight γ t *
            (L * (t ^ (-(d : ℝ) / 2) * 1) / Real.sqrt t) ^ 2) := by
          rw [ENNReal.ofReal_mul (holderTimeWeight_pos ht0).le]
          ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) (by simp)
          refine hw.trans ?_
          rw [hk₂, one_pow, mul_one]
          have h1 : 0 ≤ L ^ 2 := sq_nonneg L
          have h2 : 1 + (64 : ℝ) ^ (γ + 1 / 2) = k := rfl
          rw [h2]
          calc k * (L ^ 2 * t ^ (-(d : ℝ) - 1 / 2)) ≤ k * (L ^ 2 * τ ^ (-(d : ℝ) - 1 / 2)) := by
                gcongr
            _ = _ := by ring
  -- large times
  have hlarge : ∀ t ∈ Ioi (64 : ℝ), ENNReal.ofReal (holderTimeWeight γ t) * H t ≤
      volume (poleAnnulus y (δ - 1) (M + 1)) * ENNReal.ofReal (L₂ ^ 2) *
        (ENNReal.ofReal (t ^ (1 / 2 - 2 * γ - (d : ℝ))) +
          ENNReal.ofReal (t ^ (1 - γ - (d : ℝ)))) := by
    intro t ht
    have ht' : (64 : ℝ) * 1 ^ 2 ≤ t := by rw [one_pow, mul_one]; exact le_of_lt ht
    have ht0 : 0 < t := by linarith
    have h := lintegral_greenDxP_sq_poleAnnulus_le_holder_of_weakGradient h81' hC₁.le h82 hC₂.le
      hKH hγ.le hP hRx hH (y := y) (δ := δ) (M := M) one_pos ht' i
    calc ENNReal.ofReal (holderTimeWeight γ t) * H t
        ≤ ENNReal.ofReal (holderTimeWeight γ t) * (volume (poleAnnulus y (δ - 1) (M + 1)) *
            ENNReal.ofReal ((L₂ * t ^ (-γ - (d : ℝ) / 2)) ^ 2)) := by
          gcongr
      _ = volume (poleAnnulus y (δ - 1) (M + 1)) * ENNReal.ofReal (holderTimeWeight γ t *
            (L₂ * t ^ (-γ - (d : ℝ) / 2)) ^ 2) := by
          rw [ENNReal.ofReal_mul (holderTimeWeight_pos ht0).le]
          ring
      _ = volume (poleAnnulus y (δ - 1) (M + 1)) * ENNReal.ofReal (L₂ ^ 2 *
            (t ^ (1 / 2 - 2 * γ - (d : ℝ)) + t ^ (1 - γ - (d : ℝ)))) := by
          rw [holderTimeWeight_mul_sq_eq ht0]
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
          gcongr
          exact ENNReal.ofReal_add_le
  -- the time integral of `ω H`
  have hfin : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (holderTimeWeight γ t) * H t ≠ ∞ := by
    rw [← Ioc_union_Ioi_eq_Ioi hτ0.le]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (lintegral_union_le _ _ _)
    · refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hsmall)
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (volume_ball_ne_top' y _)
        ENNReal.ofReal_ne_top)]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (volume_ball_ne_top' y _)
        ENNReal.ofReal_ne_top) (ne_top_of_le_ne_top
          (lintegral_rpow_mul_exp_neg_div_ne_top (by linarith) hc0)
          (lintegral_mono_set Ioc_subset_Ioi_self))
    · rw [← Ioc_union_Ioi_eq_Ioi hτ64]
      refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (lintegral_union_le _ _ _)
      · refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hmid)
        rw [setLIntegral_const, Real.volume_Ioc]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (volume_ball_ne_top' y _)
          ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
      · refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioi hlarge)
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (volume_poleAnnulus_lt_top y _ _).ne
          ENNReal.ofReal_ne_top)]
        refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (volume_poleAnnulus_lt_top y _ _).ne
          ENNReal.ofReal_ne_top) ?_
        rw [lintegral_add_left (by fun_prop)]
        refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
        · exact (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).lintegral_lt_top.ne
        · exact (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).lintegral_lt_top.ne
  -- Cauchy–Schwarz in time and Tonelli
  have hmeas := aestronglyMeasurable_greenDxP_prod hP y (poleAnnulus y δ M) i
  have hsec : ∀ᵐ w ∂(volume.restrict (poleAnnulus y δ M)),
      AEMeasurable (fun t => ‖DxP t w y i‖ₑ) (volume.restrict (Ioi (0 : ℝ))) :=
    hmeas.prodMk_left.mono fun w hw => hw.enorm
  have hω : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (holderTimeWeight γ t) ≠ 0 ∧ ENNReal.ofReal (holderTimeWeight γ t) ≠ ∞ :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      ⟨(ENNReal.ofReal_pos.2 (holderTimeWeight_pos ht)).ne', ENNReal.ofReal_ne_top⟩)
  set W := ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal (holderTimeWeight γ t))⁻¹ with hW
  have hWt : W ≠ ∞ := lintegral_inv_holderTimeWeight_ne_top hγ
  have hswap : AEMeasurable (Function.uncurry fun (w : Vec d) (t : ℝ) =>
      ENNReal.ofReal (holderTimeWeight γ t) * ‖DxP t w y i‖ₑ ^ 2)
      ((volume.restrict (poleAnnulus y δ M)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    ((measurable_holderTimeWeight γ).ennreal_ofReal.comp measurable_snd).aemeasurable.mul
      (hmeas.enorm.pow_const 2)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hWt hfin) ?_
  calc ∫⁻ w in poleAnnulus y δ M, (∫⁻ t in Ioi (0 : ℝ), ‖DxP t w y i‖ₑ) ^ 2
      ≤ ∫⁻ w in poleAnnulus y δ M, W * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (holderTimeWeight γ t) * ‖DxP t w y i‖ₑ ^ 2 :=
        lintegral_mono_ae (hsec.mono fun w hw => lintegral_sq_le_weight hw
          (measurable_holderTimeWeight γ).ennreal_ofReal.aemeasurable hω)
    _ = W * ∫⁻ w in poleAnnulus y δ M, ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (holderTimeWeight γ t) * ‖DxP t w y i‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ hWt
    _ = W * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ w in poleAnnulus y δ M,
          ENNReal.ofReal (holderTimeWeight γ t) * ‖DxP t w y i‖ₑ ^ 2 := by
        rw [lintegral_lintegral_swap hswap]
    _ = W * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (holderTimeWeight γ t) * H t := by
        congr 1
        refine lintegral_congr fun t => ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **The weighted time bound of `∇ₓP` near the pole for `d ≥ 2`**
(`greenGradientTimeSq_of_holder_of_weakGradient` with the slice gradients of
`IsParabolicGreenRegular`). -/
theorem greenGradientTimeSq_of_holder (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {K α₁ γ KH : ℝ} (hK : 0 ≤ K)
    (hα₁ : 0 < α₁) (hγ : 0 < γ) (hKH : 0 ≤ KH)
    (hP : IsParabolicGreenFunction a P DxP DyP) (hR : IsParabolicGreenRegular a P DxP DyP DDP)
    (hE8 : GreenGradientEnergyBound DxP DyP α₁ K) (hH : NashHolderOscillationPar P γ KH)
    (y : Vec d) : GreenGradientTimeSq DxP y :=
  greenGradientTimeSq_of_holder_of_weakGradient hd hΛ hK hα₁ hγ hKH hP
    (fun t y ht => hR.1 t y ht) hE8 hH y

end TimeSq

end QSH
