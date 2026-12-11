import QuantitativeStochasticHomogenization.Ch09.Sec01.LocalSliceEnergy
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma93Bump

/-!
# Lemma 9.3, Step 2: the estimate (9.17) on small balls

Armstrong–Kuusi–Mourrat, proof of Lemma 9.3, Step 2 (AKM.txt 21794-21835). For the Green functions
`P` of `a` and `Q` of `b`, `a = b` on `B_{3r}(x)`, and (9.15) for `P − Q` at the point `x` and the
times `s ∈ (0, r²]`, the gradient `∇_y(P − Q)(t, x, ·)` satisfies, on the balls `B_{√t/8}(y)`, the
bound of (9.17): `∫_{B_{√t/8}(y)} |∇(P − Q)(t, x, ·)|² ⩽ |B_{√t/8}| (K t^{-1/2-d/2} e^{-(r²+|x−y|²)/(Kt)})²`.

As printed: for `y ∉ B_{2r}(x)` by (9.9) for both Green functions
(`exists_greenGradient_ball_bound`, the book: "we use (9.9)") and the triangle inequality; for
`y ∈ B_{2r}(x)`, `H = P − Q` solves the equation of `a` on `B_{√t/2}(y) ⊆ B_{3r}(x)`, and Lemmas 8.1,
8.2 (`exists_lintegral_ball_slice_sub_le`) with (9.15) on `B_{√t/2}(y) × [3t/4, t]` give the bound
("Thus we may apply the parabolic Caccioppoli inequality (Lemma 8.1), the gradient estimate for time
slices (Lemma 8.2) and the estimate (9.15)"). The book's radii (`B_{r/2}(x)`, `B_{4√t}(y)`, and
"we may assume `√t ⩽ r/8`") are replaced by `B_{2r}(x)`, `B_{√t/2}(y)` and the cover by the balls
`B_{√t/8}`, which fit the localization boxes `z + 12r□₀` of Step 3 (`localizationBox`) without the
reduction to `√t ⩽ r/8`.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `|x − y|² ⩽ 2|x − z|² + 2|z − y|²`. -/
theorem euclideanSq_sub_le_two_mid (x y z : Vec d) :
    euclideanSq (x - y) ≤ 2 * euclideanSq (x - z) + 2 * euclideanSq (z - y) := by
  have h := euclideanNorm_sub_sq_le (x - z) (y - z)
  rw [show x - z - (y - z) = x - y by abel, ← euclideanSq_eq_euclideanNorm_sq,
    euclideanSq_sub_comm_l93 y z] at h
  exact h

/-- The triangle inequality for `∫_B |f − g|²`. -/
theorem lintegral_euclideanSq_sub_le {B : Set (Vec d)} {f : Vec d → Vec d} (hf : Measurable f)
    (g : Vec d → Vec d) :
    ∫⁻ y in B, ENNReal.ofReal (euclideanSq (f y - g y)) ≤
      2 * (∫⁻ y in B, ENNReal.ofReal (euclideanSq (f y))) +
        2 * ∫⁻ y in B, ENNReal.ofReal (euclideanSq (g y)) := by
  have hfm : Measurable fun y => ENNReal.ofReal (euclideanSq (f y)) :=
    ENNReal.measurable_ofReal.comp (continuous_euclideanSq.measurable.comp hf)
  calc ∫⁻ y in B, ENNReal.ofReal (euclideanSq (f y - g y))
      ≤ ∫⁻ y in B, (2 * ENNReal.ofReal (euclideanSq (f y)) +
          2 * ENNReal.ofReal (euclideanSq (g y))) := by
        refine lintegral_mono fun y => ?_
        have h := euclideanNorm_sub_sq_le (f y) (g y)
        rw [← euclideanSq_eq_euclideanNorm_sq] at h
        have h1 : 0 ≤ euclideanSq (f y) := euclideanSq_nonneg' _
        have h2 : 0 ≤ euclideanSq (g y) := euclideanSq_nonneg' _
        calc ENNReal.ofReal (euclideanSq (f y - g y))
            ≤ ENNReal.ofReal (2 * euclideanSq (f y) + 2 * euclideanSq (g y)) :=
              ENNReal.ofReal_le_ofReal h
          _ = _ := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_ofNat]
    _ = _ := by
        rw [lintegral_add_left (hfm.const_mul 2), lintegral_const_mul 2 hfm,
          lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]

/-- **(9.17), the case `y ∈ B_{2r}(x)`** (AKM.txt 21815-21835): `H = P − Q` solves the equation of
`a` on `B_{√t/2}(y) ⊆ B_{3r}(x)`, where `a = b`; Lemmas 8.1 and 8.2
(`exists_lintegral_ball_slice_sub_le`, on `B_{√t/8}(y)`) and (9.15) at the times `s ∈ [3t/4, t]`
give the bound, with `|x − z|² ⩾ |x − y|²/2 − t/4` on `B_{√t/2}(y)`. -/
theorem exists_lintegral_ball_greenGradient_sub_le_near (hΛ : 1 ≤ Λ) (hd : 0 < d) {C₁ : ℝ}
    (hC₁ : 0 < C₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : CoefficientField d Λ) (P Q : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP DxQ DyQ : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenFunction b Q DxQ DyQ →
      Measurable (fun p : ℝ × Vec d × Vec d => DyP p.1 p.2.1 p.2.2) →
      Measurable (fun p : ℝ × Vec d × Vec d => DyQ p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (P t x) (DyP t x)) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (Q t x) (DyQ t x)) →
      ∀ (r : ℝ) (x : Vec d), 0 < r → (∀ z ∈ ball x (3 * r), a z = b z) →
      (∀ s ∈ Ioc (0 : ℝ) (r ^ 2), ∀ z : Vec d, |P s x z - Q s x z| ≤
        C₁ * s ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 + euclideanSq (x - z)) / (C₁ * s))) →
      ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), ∀ y ∈ ball x (2 * r),
        ∫⁻ y' in ball y (Real.sqrt t / 8), ENNReal.ofReal (euclideanSq (DyP t x y' - DyQ t x y')) ≤
          ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
            (K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
              Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (2 * C₁ * t))) ^ 2) := by
  obtain ⟨Kl, hKl, hloc⟩ := exists_lintegral_ball_slice_sub_le (d := d) hΛ hd
  set c := (3 / 4 : ℝ) ^ (-(d : ℝ) / 2) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨Kl * 8 * C₁ * c * Real.exp (1 / (4 * C₁)), by positivity, ?_⟩
  intro a b P Q DxP DyP DxQ DyQ hP hQ hmP hmQ hwP hwQ r x hr hab h915 t ht y hy
  have ht0 : 0 < t := ht.1
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  have hstr : Real.sqrt t ≤ r := by
    rw [← Real.sqrt_sq hr.le]; exact Real.sqrt_le_sqrt ht.2
  set R := Real.sqrt t / 8 with hRdef
  have hR : 0 < R := by positivity
  have h4R : 4 * R = Real.sqrt t / 2 := by rw [hRdef]; ring
  have hRt : (4 * R) ^ 2 < t := by rw [h4R]; nlinarith
  set X := euclideanSq (x - y) with hX
  set E₂ := Real.exp (-(r ^ 2 + X) / (2 * C₁ * t)) with hE₂
  set M := C₁ * (c * t ^ (-(d : ℝ) / 2)) * (Real.exp (1 / (4 * C₁)) * E₂) with hM
  have hM0 : 0 ≤ M := by positivity
  have hmP' : Measurable fun z : Vec d × ℝ => DyP z.2 x z.1 :=
    hmP.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hmQ' : Measurable fun z : Vec d × ℝ => DyQ z.2 x z.1 :=
    hmQ.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))
  have hab' : ∀ z ∈ ball y (4 * R), a z = b z := fun z hz => hab z (by
    have h1 := euclideanNorm_add_le' (z - y) (y - x)
    rw [sub_add_sub_cancel] at h1
    have h2 : euclideanNorm (z - y) < Real.sqrt t / 2 := by rw [← h4R]; exact hz
    have h3 : euclideanNorm (y - x) < 2 * r := hy
    show euclideanNorm (z - x) < 3 * r
    linarith)
  have hbd : ∀ z ∈ ball y (4 * R), ∀ s ∈ Icc (t - (4 * R) ^ 2) t,
      |P s x z - Q s x z| ≤ M := by
    intro z hz s hs
    have hs0 : 3 * t / 4 ≤ s := by
      have := hs.1; rw [h4R] at this; nlinarith
    have hspos : 0 < s := by linarith
    refine (h915 s ⟨hspos, hs.2.trans ht.2⟩ z).trans ?_
    -- the power of `s`
    have hpow : s ^ (-(d : ℝ) / 2) ≤ c * t ^ (-(d : ℝ) / 2) := by
      have hneg : -(d : ℝ) / 2 ≤ 0 := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith
      calc s ^ (-(d : ℝ) / 2) ≤ (3 / 4 * t) ^ (-(d : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hneg
        _ = c * t ^ (-(d : ℝ) / 2) := by rw [Real.mul_rpow (by norm_num) ht0.le]
    -- the exponential
    have hz2 : euclideanSq (z - y) ≤ t / 4 := by
      have h1 : euclideanNorm (z - y) < Real.sqrt t / 2 := by rw [← h4R]; exact hz
      rw [euclideanSq_eq_euclideanNorm_sq]
      have h0 : 0 ≤ euclideanNorm (z - y) := Real.sqrt_nonneg _
      nlinarith
    have htri := euclideanSq_sub_le_two_mid x y z
    have hxz0 : 0 ≤ euclideanSq (x - z) := euclideanSq_nonneg' _
    have hexp : Real.exp (-(r ^ 2 + euclideanSq (x - z)) / (C₁ * s)) ≤
        Real.exp (1 / (4 * C₁)) * E₂ := by
      rw [hE₂, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : -(r ^ 2 + euclideanSq (x - z)) / (C₁ * s) ≤
          -(r ^ 2 + euclideanSq (x - z)) / (C₁ * t) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hs.2 hC₁.le)
      refine h1.trans (le_of_sub_nonneg ?_)
      have hcalc : 1 / (4 * C₁) + -(r ^ 2 + X) / (2 * C₁ * t) -
          -(r ^ 2 + euclideanSq (x - z)) / (C₁ * t) =
          (t / 4 - (r ^ 2 + X) / 2 + (r ^ 2 + euclideanSq (x - z))) / (C₁ * t) := by
        field_simp
        ring_nf
      rw [hcalc]
      refine div_nonneg ?_ (by positivity)
      nlinarith [sq_nonneg r]
    calc C₁ * s ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 + euclideanSq (x - z)) / (C₁ * s))
        ≤ C₁ * (c * t ^ (-(d : ℝ) / 2)) * (Real.exp (1 / (4 * C₁)) * E₂) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₁.le) hexp (Real.exp_pos _).le
            (by positivity)
      _ = M := rfl
  have h1 := hloc a b (fun z => P z.2 x z.1) (fun z => Q z.2 x z.1)
    (fun z => DyP z.2 x z.1) (fun z => DyQ z.2 x z.1) (hP.solves_snd x) (hQ.solves_snd x)
    hmP' hmQ' t y R hR hRt hab' (hwP t ht0 x) (hwQ t ht0 x) M hM0 hbd
  refine h1.trans (le_of_eq ?_)
  congr 2
  have hpow : t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) = t ^ (-(d : ℝ) / 2) / Real.sqrt t := by
    rw [show -(1 / 2 : ℝ) - (d : ℝ) / 2 = -(d : ℝ) / 2 + -(1 / 2) by ring,
      Real.rpow_add ht0, Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow,
      div_eq_mul_inv (t ^ (-(d : ℝ) / 2)) (Real.sqrt t)]
  rw [hpow, hM, hRdef]
  field_simp

/-- **(9.17), the case `y ∉ B_{2r}(x)`** (AKM.txt 21803-21813, "we use (9.9)"): by (9.9) for both
Green functions on `B_{√t/4}(y) ⊇ B_{√t/8}(y)` and `|x − y| ⩾ 2r`. -/
theorem exists_lintegral_ball_greenGradient_sub_le_far (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : CoefficientField d Λ) (P Q : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP DxQ DyQ : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenFunction b Q DxQ DyQ →
      Measurable (fun p : ℝ × Vec d × Vec d => DyP p.1 p.2.1 p.2.2) →
      Measurable (fun p : ℝ × Vec d × Vec d => DyQ p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (P t x) (DyP t x)) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (Q t x) (DyQ t x)) →
      ∀ (r : ℝ) (x : Vec d), 0 ≤ r → ∀ t : ℝ, 0 < t → ∀ y : Vec d, y ∉ ball x (2 * r) →
        ∫⁻ y' in ball y (Real.sqrt t / 8), ENNReal.ofReal (euclideanSq (DyP t x y' - DyQ t x y')) ≤
          ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
            (K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
              Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (10 * Λ * t))) ^ 2) := by
  obtain ⟨K₉, hK₉, h99⟩ := exists_greenGradient_ball_bound hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨2 * 2 ^ d * K₉, by positivity, ?_⟩
  intro a b P Q DxP DyP DxQ DyQ hP hQ hmP hmQ hwP hwQ r x hr t ht y hy
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set R := Real.sqrt t / 8 with hRdef
  have hR : 0 < R := by positivity
  set X := euclideanSq (x - y) with hX
  set Y := K₉ * t ^ (-(d : ℝ) / 2) * Real.exp (-(2 * Λ)⁻¹ * X / (4 * t)) / Real.sqrt t with hY
  set V := volume.real (ball (0 : Vec d) (Real.sqrt t / 4)) with hV
  have hY0 : 0 ≤ Y := by positivity
  have hV0 : 0 ≤ V := measureReal_nonneg
  have hsub : ball y R ⊆ ball y (Real.sqrt t / 4) := fun z hz =>
    lt_of_lt_of_le hz (show R ≤ Real.sqrt t / 4 by rw [hRdef]; linarith)
  have hP9 := h99 a P DxP DyP hP hmP hwP t ht x y
  have hQ9 := h99 b Q DxQ DyQ hQ hmQ hwQ t ht x y
  have hmPx : Measurable fun y' => DyP t x y' :=
    hmP.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have htri := lintegral_euclideanSq_sub_le (B := ball y R) hmPx (fun y' => DyQ t x y')
  have hVR : V = 2 ^ d * volume.real (ball (0 : Vec d) R) := by
    rw [hV, measureReal_def, measureReal_def,
      show Real.sqrt t / 4 = 2 * R by rw [hRdef]; ring, volume_ball_mul 0 (by norm_num) hR,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  -- `|x − y| ⩾ 2r`
  have hX4 : 4 * r ^ 2 ≤ X := by
    have h1 : 2 * r ≤ euclideanNorm (y - x) := not_lt.1 hy
    rw [hX, euclideanSq_sub_comm_l93, euclideanSq_eq_euclideanNorm_sq]
    nlinarith
  have hexp : Real.exp (-(2 * Λ)⁻¹ * X / (4 * t)) ≤
      Real.exp (-(r ^ 2 + X) / (10 * Λ * t)) := by
    refine Real.exp_le_exp.2 ?_
    rw [show -(2 * Λ)⁻¹ * X / (4 * t) = -(X / (8 * Λ * t)) by field_simp; ring_nf, neg_div,
      neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hX4 (by positivity : (0 : ℝ) ≤ Λ * t)]
  calc ∫⁻ y' in ball y R, ENNReal.ofReal (euclideanSq (DyP t x y' - DyQ t x y'))
      ≤ 2 * (∫⁻ y' in ball y R, ENNReal.ofReal (euclideanSq (DyP t x y'))) +
          2 * ∫⁻ y' in ball y R, ENNReal.ofReal (euclideanSq (DyQ t x y')) := htri
    _ ≤ 2 * ENNReal.ofReal (V * Y ^ 2) + 2 * ENNReal.ofReal (V * Y ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left ((lintegral_mono_set hsub).trans hP9) zero_le)
          (mul_le_mul_of_nonneg_left ((lintegral_mono_set hsub).trans hQ9) zero_le)
    _ = ENNReal.ofReal (4 * (V * Y ^ 2)) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
        ring_nf
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hYle : Y ≤ K₉ * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-(r ^ 2 + X) / (10 * Λ * t)) := by
          have hpow : t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) = t ^ (-(d : ℝ) / 2) / Real.sqrt t := by
            rw [show -(1 / 2 : ℝ) - (d : ℝ) / 2 = -(d : ℝ) / 2 + -(1 / 2) by ring,
              Real.rpow_add ht, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
              div_eq_mul_inv (t ^ (-(d : ℝ) / 2)) (Real.sqrt t)]
          rw [hY, hpow, div_eq_mul_inv, div_eq_mul_inv]
          have : 0 ≤ K₉ * t ^ (-(d : ℝ) / 2) * (Real.sqrt t)⁻¹ := by positivity
          calc K₉ * t ^ (-(d : ℝ) / 2) * Real.exp (-(2 * Λ)⁻¹ * X / (4 * t)) * (Real.sqrt t)⁻¹
              = (K₉ * t ^ (-(d : ℝ) / 2) * (Real.sqrt t)⁻¹) *
                  Real.exp (-(2 * Λ)⁻¹ * X / (4 * t)) := by ring
            _ ≤ (K₉ * t ^ (-(d : ℝ) / 2) * (Real.sqrt t)⁻¹) *
                  Real.exp (-(r ^ 2 + X) / (10 * Λ * t)) :=
                mul_le_mul_of_nonneg_left hexp this
            _ = _ := by ring_nf
        set Z := K₉ * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Real.exp (-(r ^ 2 + X) / (10 * Λ * t)) with hZ
        have hY2 : Y ^ 2 ≤ Z ^ 2 := pow_le_pow_left₀ hY0 hYle 2
        have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
        have hVR0 : 0 ≤ volume.real (ball (0 : Vec d) R) := measureReal_nonneg
        rw [hVR, show (2 * 2 ^ d * K₉ * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
          Real.exp (-(r ^ 2 + X) / (10 * Λ * t))) = 2 * 2 ^ d * Z by rw [hZ]; ring]
        have hZ2 : 0 ≤ Z ^ 2 := sq_nonneg _
        have : (2 : ℝ) ^ d ≤ (2 ^ d) ^ 2 := by nlinarith
        calc 4 * (2 ^ d * volume.real (ball (0 : Vec d) R) * Y ^ 2)
            ≤ 4 * (2 ^ d * volume.real (ball (0 : Vec d) R) * Z ^ 2) := by gcongr
          _ ≤ 4 * ((2 ^ d) ^ 2 * volume.real (ball (0 : Vec d) R) * Z ^ 2) := by gcongr
          _ = volume.real (ball (0 : Vec d) R) * (2 * 2 ^ d * Z) ^ 2 := by ring

/-- **Covering a ball by balls, with the bound only near the ball** (as
`lintegral_ball_le_of_local`): if `∫_{B_ρ(z)} f ⩽ A` for every `z ∈ B_{r+ρ}(x)`, then
`|B_ρ| ∫_{B_r(x)} f ⩽ |B_{r+ρ}| A`. -/
theorem lintegral_ball_le_of_local_near (f : Vec d → ℝ≥0∞) (hf : Measurable f) (x : Vec d)
    {r ρ : ℝ} (hρ : 0 < ρ) (hr : 0 < r) {A : ℝ≥0∞}
    (hA : ∀ y ∈ ball x (r + ρ), ∫⁻ y' in ball y ρ, f y' ≤ A) :
    volume (ball (0 : Vec d) ρ) * ∫⁻ y' in ball x r, f y' ≤
      volume (ball (0 : Vec d) (r + ρ)) * A := by
  have hBm : MeasurableSet (ball x r) := (isOpen_ball x r).measurableSet
  have h := lintegral_lintegral_ball ((ball x r).indicator f) (hf.indicator hBm) hρ
  rw [lintegral_indicator hBm] at h
  rw [← h, ← volume_ball_eq_of_radius x 0 (by linarith : 0 < r + ρ), mul_comm,
    ← lintegral_indicator_const (isOpen_ball x (r + ρ)).measurableSet]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ ball x (r + ρ)
  · rw [indicator_of_mem hy]
    refine le_trans (lintegral_mono fun z => ?_) (hA y hy)
    exact indicator_le_self _ _ z
  · rw [indicator_of_notMem hy]
    have hz : ∀ z ∈ ball y ρ, (ball x r).indicator f z = 0 := fun z hz => indicator_of_notMem
      (fun hzx => hy (show euclideanNorm (y - x) < r + ρ by
        have h1 := euclideanNorm_add_le' (y - z) (z - x)
        rw [sub_add_sub_cancel] at h1
        have h2 : euclideanNorm (y - z) < ρ := by rw [euclideanNorm_sub_comm]; exact hz
        have h3 : euclideanNorm (z - x) < r := hzx
        linarith)) _
    exact (setLIntegral_congr_fun (isOpen_ball y ρ).measurableSet hz).trans_le (by simp)

/-- **From the balls `B_{√t/8}(z)` to `B_√t(y)`** (the covering of AKM.txt 21712-21716 and 21795):
a Gaussian bound on every ball `B_{√t/8}(z)`, `z ∈ B_{9√t/8}(y)`, with the factor
`exp(−(r² + |x − z|²)/(Kt))`, gives the bound on `B_√t(y)`, since
`|x − z|² ⩾ |x − y|²/2 − 2t` there. -/
theorem lintegral_ball_sqrt_le_of_small {f : Vec d → ℝ≥0∞} (hf : Measurable f) {t : ℝ}
    (ht : 0 < t) (x y : Vec d) {r K T : ℝ} (hK : 0 < K) (hT : 0 ≤ T)
    (h : ∀ z ∈ ball y (Real.sqrt t + Real.sqrt t / 8),
      ∫⁻ y' in ball z (Real.sqrt t / 8), f y' ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
          (K * T * Real.exp (-(r ^ 2 + euclideanSq (x - z)) / (K * t))) ^ 2)) :
    ∫⁻ y' in ball y (Real.sqrt t), f y' ≤ volume (ball y (Real.sqrt t)) *
      ENNReal.ofReal (((9 / 8 : ℝ) ^ d * K * Real.exp (2 / K) * T *
        Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (2 * K * t))) ^ 2) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  set ρ := Real.sqrt t / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  set V := volume.real (ball (0 : Vec d) ρ) with hVdef
  have hVe : volume (ball (0 : Vec d) ρ) = ENNReal.ofReal V := by
    rw [hVdef, measureReal_def, ENNReal.ofReal_toReal (volume_ball_ne_top' 0 ρ)]
  have hV0 : 0 ≤ V := measureReal_nonneg
  set X := euclideanSq (x - y) with hX
  set E := Real.exp (-(r ^ 2 + X) / (2 * K * t)) with hE
  set B := K * Real.exp (2 / K) * T * E with hB
  have hB0 : 0 ≤ B := by positivity
  have hA : ∀ z ∈ ball y (Real.sqrt t + ρ), ∫⁻ y' in ball z ρ, f y' ≤ ENNReal.ofReal (V * B ^ 2) := by
    intro z hz
    refine (h z hz).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ 2) hV0))
    have hzy : euclideanSq (z - y) ≤ 2 * t := by
      have h1 : euclideanNorm (z - y) < Real.sqrt t + ρ := hz
      rw [euclideanSq_eq_euclideanNorm_sq]
      have h0 : 0 ≤ euclideanNorm (z - y) := Real.sqrt_nonneg _
      have : euclideanNorm (z - y) ^ 2 ≤ (9 / 8 * Real.sqrt t) ^ 2 :=
        pow_le_pow_left₀ h0 (by rw [hρdef] at h1; linarith) 2
      nlinarith
    have htri := euclideanSq_sub_le_two_mid x y z
    have hxz0 : 0 ≤ euclideanSq (x - z) := euclideanSq_nonneg' _
    have hexp : Real.exp (-(r ^ 2 + euclideanSq (x - z)) / (K * t)) ≤ Real.exp (2 / K) * E := by
      rw [hE, ← Real.exp_add]
      refine Real.exp_le_exp.2 (le_of_sub_nonneg ?_)
      have hcalc : 2 / K + -(r ^ 2 + X) / (2 * K * t) - -(r ^ 2 + euclideanSq (x - z)) / (K * t) =
          (2 * t - (r ^ 2 + X) / 2 + (r ^ 2 + euclideanSq (x - z))) / (K * t) := by
        field_simp
        ring_nf
      rw [hcalc]
      refine div_nonneg ?_ (by positivity)
      nlinarith [sq_nonneg r]
    calc K * T * Real.exp (-(r ^ 2 + euclideanSq (x - z)) / (K * t))
        ≤ K * T * (Real.exp (2 / K) * E) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = B := by rw [hB]; ring
  have hcov := lintegral_ball_le_of_local_near f hf y hρ hst hA
  have h9 : volume (ball (0 : Vec d) (Real.sqrt t + ρ)) =
      ENNReal.ofReal (9 ^ d) * ENNReal.ofReal V := by
    rw [show Real.sqrt t + ρ = 9 * ρ by rw [hρdef]; ring, volume_ball_mul 0 (by norm_num) hρ, hVe]
  have h8 : volume (ball y (Real.sqrt t)) = ENNReal.ofReal (8 ^ d) * ENNReal.ofReal V := by
    rw [volume_ball_eq_of_radius y 0 hst, show Real.sqrt t = 8 * ρ by rw [hρdef]; ring,
      volume_ball_mul 0 (by norm_num) hρ, hVe]
  rw [h9, hVe, mul_comm (ENNReal.ofReal (9 ^ d)), mul_assoc] at hcov
  have hV0' : ENNReal.ofReal V ≠ 0 := by
    rw [← hVe]; exact volume_ball_ne_zero' 0 hρ
  have hcov' := (ENNReal.mul_le_mul_iff_right hV0' ENNReal.ofReal_ne_top).1 hcov
  refine hcov'.trans ?_
  rw [h8, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : (9 : ℝ) ^ d ≤ 8 ^ d * ((9 / 8 : ℝ) ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm d 2, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have hVB : 0 ≤ V * B ^ 2 := by positivity
  calc 9 ^ d * (V * B ^ 2) ≤ 8 ^ d * ((9 / 8 : ℝ) ^ d) ^ 2 * (V * B ^ 2) :=
        mul_le_mul_of_nonneg_right hpow hVB
    _ = 8 ^ d * V * ((9 / 8 : ℝ) ^ d * K * Real.exp (2 / K) * T * E) ^ 2 := by rw [hB]; ring

/-- A Gaussian bound with a larger constant: `K₁ T e^{-A/(ct)} ⩽ K T e^{-A/(Kt)}` for
`K₁ ⩽ K`, `0 < c ⩽ K`, `A ⩾ 0`. -/
theorem gaussian_factor_mono {K₁ K c T A t : ℝ} (hK₁ : K₁ ≤ K) (hc : 0 < c) (hcK : c ≤ K)
    (hT : 0 ≤ T) (hA : 0 ≤ A) (ht : 0 < t) :
    K₁ * T * Real.exp (-A / (c * t)) ≤ K * T * Real.exp (-A / (K * t)) := by
  have he : Real.exp (-A / (c * t)) ≤ Real.exp (-A / (K * t)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hA (by positivity) (mul_le_mul_of_nonneg_right hcK ht.le)
  have hK : 0 ≤ K * T := mul_nonneg (hc.le.trans hcK) hT
  calc K₁ * T * Real.exp (-A / (c * t)) ≤ K * T * Real.exp (-A / (c * t)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₁ hT) (Real.exp_pos _).le
    _ ≤ K * T * Real.exp (-A / (K * t)) := mul_le_mul_of_nonneg_left he hK

/-- **(9.17)** (AKM.txt 21794-21835), for the Green functions `P` of `a` and `Q` of `b` with
`a = b` on `B_{3r}(x)` and (9.15) at the point `x`: for `t ∈ (0, r²]` and every `y`,
`∫_{B_√t(y)} |∇_y P(t, x, ·) − ∇_y Q(t, x, ·)|² ⩽ |B_√t| (K t^{-1/2-d/2} e^{-(r²+|x−y|²)/(Kt)})²`.
The two cases of the book on the balls `B_{√t/8}(z)`
(`exists_lintegral_ball_greenGradient_sub_le_near`, `exists_lintegral_ball_greenGradient_sub_le_far`)
and the covering of `B_√t(y)` by them (`lintegral_ball_sqrt_le_of_small`, the book's "standard
covering argument"). The constant depends on `d`, `Λ` and the constant `C₁` of (9.15). -/
theorem exists_greenGradient_sub_ball_sqrt_le (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (hd : 0 < d) {C₁ : ℝ} (hC₁ : 0 < C₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a b : CoefficientField d Λ) (P Q : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP DxQ DyQ : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenFunction b Q DxQ DyQ →
      Measurable (fun p : ℝ × Vec d × Vec d => DyP p.1 p.2.1 p.2.2) →
      Measurable (fun p : ℝ × Vec d × Vec d => DyQ p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (P t x) (DyP t x)) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (Q t x) (DyQ t x)) →
      ∀ (r : ℝ) (x : Vec d), 0 < r → (∀ z ∈ ball x (3 * r), a z = b z) →
      (∀ s ∈ Ioc (0 : ℝ) (r ^ 2), ∀ z : Vec d, |P s x z - Q s x z| ≤
        C₁ * s ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 + euclideanSq (x - z)) / (C₁ * s))) →
      ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), ∀ y : Vec d,
        ∫⁻ y' in ball y (Real.sqrt t), ENNReal.ofReal (euclideanSq (DyP t x y' - DyQ t x y')) ≤
          volume (ball y (Real.sqrt t)) * ENNReal.ofReal ((K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
            Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (K * t))) ^ 2) := by
  obtain ⟨Kn, hKn, hn⟩ := exists_lintegral_ball_greenGradient_sub_le_near hΛ hd hC₁
  obtain ⟨Kf, hKf, hf⟩ := exists_lintegral_ball_greenGradient_sub_le_far hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  set K₂ := max (max Kn Kf) (max (2 * C₁) (10 * Λ)) with hK₂
  have hKnK : Kn ≤ K₂ := (le_max_left _ _).trans (le_max_left _ _)
  have hKfK : Kf ≤ K₂ := (le_max_right _ _).trans (le_max_left _ _)
  have hCK : 2 * C₁ ≤ K₂ := (le_max_left _ _).trans (le_max_right _ _)
  have hΛK : 10 * Λ ≤ K₂ := (le_max_right _ _).trans (le_max_right _ _)
  have hK₂0 : 0 < K₂ := hKn.trans_le hKnK
  set K₃ := (9 / 8 : ℝ) ^ d * K₂ * Real.exp (2 / K₂) with hK₃
  refine ⟨max K₃ (2 * K₂), lt_of_lt_of_le (by positivity) (le_max_right _ _), ?_⟩
  intro a b P Q DxP DyP DxQ DyQ hP hQ hmP hmQ hwP hwQ r x hr hab h915 t ht y
  have ht0 : 0 < t := ht.1
  set T := t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) with hTdef
  have hT : 0 ≤ T := Real.rpow_nonneg ht0.le _
  have hmPx : Measurable fun y' => DyP t x y' :=
    hmP.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hmQx : Measurable fun y' => DyQ t x y' :=
    hmQ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hfm : Measurable fun y' => ENNReal.ofReal (euclideanSq (DyP t x y' - DyQ t x y')) :=
    ENNReal.measurable_ofReal.comp (continuous_euclideanSq.measurable.comp (hmPx.sub hmQx))
  have hA : ∀ z : Vec d, 0 ≤ r ^ 2 + euclideanSq (x - z) := fun z =>
    add_nonneg (sq_nonneg r) (euclideanSq_nonneg' _)
  have hsmall : ∀ z : Vec d,
      ∫⁻ y' in ball z (Real.sqrt t / 8), ENNReal.ofReal (euclideanSq (DyP t x y' - DyQ t x y')) ≤
        ENNReal.ofReal (volume.real (ball (0 : Vec d) (Real.sqrt t / 8)) *
          (K₂ * T * Real.exp (-(r ^ 2 + euclideanSq (x - z)) / (K₂ * t))) ^ 2) := by
    intro z
    by_cases hz : z ∈ ball x (2 * r)
    · refine (hn a b P Q DxP DyP DxQ DyQ hP hQ hmP hmQ hwP hwQ r x hr hab h915 t ht z hz).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ?_ 2) measureReal_nonneg))
      exact gaussian_factor_mono hKnK (by positivity) hCK hT (hA z) ht0
    · refine (hf a b P Q DxP DyP DxQ DyQ hP hQ hmP hmQ hwP hwQ r x hr.le t ht0 z hz).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ?_ 2) measureReal_nonneg))
      exact gaussian_factor_mono hKfK (by positivity) hΛK hT (hA z) ht0
  refine (lintegral_ball_sqrt_le_of_small hfm ht0 x y hK₂0 hT fun z _ => hsmall z).trans
    (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2))
      zero_le)
  rw [show (9 / 8 : ℝ) ^ d * K₂ * Real.exp (2 / K₂) * T = K₃ * T by rw [hK₃]]
  exact gaussian_factor_mono (le_max_left _ _) (by positivity) (le_max_right _ _) hT (hA y) ht0

end QSH
