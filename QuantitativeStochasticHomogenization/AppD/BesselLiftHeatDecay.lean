import QuantitativeStochasticHomogenization.AppD.BesselLiftPairing

/-!
# Appendix D, the corrected (D.25): decay of the heat flow of `u ∈ W^{-α,p}`

Part of the filled gap bsl (ERRATUM E-D.25, `besselLift_statement`), piece B2 (step R1 of the
route). For `u = ∑_{l ∈ S} ∂^l f_l`, `f_l ∈ L^p`, `α = m + β`, and a word `ν`:
`‖∂^ν (u ∗ Φ(t, ·))‖_{L^p} ≤ C (t^{-(|ν|+α)/2} + 1) ‖u‖_{W^{-α,p}}` for every `t > 0`
(`exists_eLpNorm_distribHeatFlowDeriv_le`), by duality over `C_c^∞` tests
(`eLpNorm_restrict_le_testSup`), the pairing transfer and the cutoff bound of piece B1, and the test
bound `‖Φ(t, ·) ∗ ∂^ν h‖_{W^{α,q}} ≤ C (t^{-(|ν|+α)/2} + 1) ‖h‖_{L^q}`
(`exists_fractionalSobolevNorm_heatSmooth_foldr_le`). The Gagliardo part of the test bound is
scale-exact: `∫ min(1, |z|/√t)^q |z|^{-d-βq} dz ≤ c t^{-βq/2}`, by splitting at `|z| = √t`
(`exists_lintegral_kernel_le_scale`).
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The kernel `|z|^{-d-σp}` split at `|z| = θ` -/

/-- **The integral against `|z|^{-d-σp}`** of a function bounded by `|z|^p B` and by `A`, split at
`|z| = θ`: `≤ c₁ θ^{p-σp} B + c₂ θ^{-σp} A`. -/
theorem exists_lintegral_kernel_le_scale (hd : 0 < d) {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hp : 1 < p) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ θ : ℝ, 0 < θ → ∀ (F : Vec d → ℝ≥0∞) (A B : ℝ≥0∞),
      (∀ z, F z ≤ ENNReal.ofReal (euclideanNorm z ^ p) * B) → (∀ z, F z ≤ A) →
      ∫⁻ z, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * F z ≤
        ENNReal.ofReal (c₁ * θ ^ (p - σ * p)) * B + ENNReal.ofReal (c₂ * θ ^ (-(σ * p))) * A := by
  have hp0 : 0 < p := by linarith
  have hγ : 0 < p - σ * p := by nlinarith
  obtain ⟨c₁, hc₁, h₁⟩ := exists_lintegral_rpow_lt_le (d := d) hd hγ
  obtain ⟨c₂, hc₂, h₂⟩ := exists_lintegral_rpow_ge_le (d := d) hd (mul_pos hσ0 hp0)
  refine ⟨c₁, c₂, hc₁.le, hc₂.le, fun θ hθ F A B hB hA => ?_⟩
  set S₁ : Set (Vec d) := {z | 0 < euclideanNorm z ∧ euclideanNorm z < θ} with hS₁
  set S₂ : Set (Vec d) := {z | θ ≤ euclideanNorm z} with hS₂
  have hm : Measurable (euclideanNorm : Vec d → ℝ) := euclideanNorm_continuous.measurable
  have hS₁m : MeasurableSet S₁ :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hS₂m : MeasurableSet S₂ := measurableSet_le measurable_const hm
  have hpt : ∀ z, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * F z ≤
      S₁.indicator (fun z => ENNReal.ofReal (euclideanNorm z ^ (p - σ * p - d)) * B) z +
        S₂.indicator (fun z => ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - σ * p)) * A) z := by
    intro z
    have hr := zero_le_euclideanNorm z
    have he : -((d : ℝ) + σ * p) ≠ 0 := by
      have : (0 : ℝ) < d + σ * p := by positivity
      linarith
    rcases hr.lt_or_eq with hr | hr
    · by_cases h1 : euclideanNorm z < θ
      · have hz : z ∈ S₁ := ⟨hr, h1⟩
        rw [indicator_of_mem hz]
        refine le_add_right ?_
        calc ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * F z
            ≤ ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) *
                (ENNReal.ofReal (euclideanNorm z ^ p) * B) := by gcongr; exact hB z
          _ = _ := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr]
              congr 3
              ring
      · have hz : z ∈ S₂ := le_of_not_gt h1
        rw [indicator_of_mem hz]
        refine le_add_left ?_
        calc ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * F z
            ≤ ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * A := by
              gcongr; exact hA z
          _ = _ := by congr 3; ring
    · rw [← hr, Real.zero_rpow he, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  calc ∫⁻ z, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * F z
      ≤ ∫⁻ z, (S₁.indicator (fun z => ENNReal.ofReal (euclideanNorm z ^ (p - σ * p - d)) * B) z +
          S₂.indicator (fun z => ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - σ * p)) * A) z) :=
        lintegral_mono hpt
    _ = (∫⁻ z in S₁, ENNReal.ofReal (euclideanNorm z ^ (p - σ * p - d))) * B +
          (∫⁻ z in S₂, ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - σ * p))) * A := by
        rw [lintegral_add_left ((((hm.pow_const _).ennreal_ofReal).mul_const _).indicator hS₁m),
          lintegral_indicator hS₁m, lintegral_indicator hS₂m,
          lintegral_mul_const _ (hm.pow_const _).ennreal_ofReal,
          lintegral_mul_const _ (hm.pow_const _).ennreal_ofReal]
    _ ≤ _ := by
        gcongr
        · exact h₁ θ hθ
        · exact h₂ θ hθ

/-! ## The Gagliardo seminorm of `∂^L Φ(t, ·) ∗ h` -/

/-- The real arithmetic of the scale-exact bound:
`θ^{p-σp} (b/θ)^p = θ^{-σp} b^p = (b θ^{-σ})^p`. -/
theorem rpow_scale_identities {b θ σ p : ℝ} (hb : 0 ≤ b) (hθ : 0 < θ) :
    θ ^ (p - σ * p) * (b / θ) ^ p = (b * θ ^ (-σ)) ^ p ∧
      θ ^ (-(σ * p)) * b ^ p = (b * θ ^ (-σ)) ^ p := by
  have h1 : (b * θ ^ (-σ)) ^ p = b ^ p * θ ^ (-(σ * p)) := by
    rw [Real.mul_rpow hb (Real.rpow_nonneg hθ.le _), ← Real.rpow_mul hθ.le]
    ring_nf
  refine ⟨?_, by rw [h1, mul_comm]⟩
  rw [h1, Real.div_rpow hb hθ.le, mul_div_assoc', mul_comm, mul_div_assoc,
    ← Real.rpow_sub hθ]
  ring_nf

/-- **The Gagliardo seminorm of a heat-smoothed test**: for a word `L` there is `C` with
`[∂^L Φ(t, ·) ∗ h]_{W^{σ,p}} ≤ C t^{-(|L|+σ)/2} ‖h‖_{L^p}` for `t > 0` and `h ∈ C_c^∞`. -/
theorem exists_fractionalSeminorm_kconv_heatKernelDeriv_le {σ p : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (hp : 1 < p) (L : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ h : Vec d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      fractionalSeminorm σ p (kconv (heatKernelDeriv t L) h) ≤
        ENNReal.ofReal (C * t ^ (-((L.length : ℝ) + σ) / 2)) *
          eLpNorm h (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨0, le_rfl, fun t _ h _ _ => ?_⟩
    rw [fractionalSeminorm_dim_zero hp0]
    exact zero_le
  obtain ⟨c₁, c₂, hc₁, hc₂, hK⟩ := exists_lintegral_kernel_le_scale (d := d) hd hσ0 hσ1 hp
  obtain ⟨C₀, hC₀, hT⟩ := exists_lintegral_heatKernelDeriv_translate_le (d := d) L
  have h1σ : 0 ≤ 1 - σ := by linarith
  set κ : ℝ := (1 - σ) * (c₁ + c₂) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg h1σ (add_nonneg hc₁ hc₂)
  refine ⟨κ ^ (1 / p) * C₀, mul_nonneg (by positivity) hC₀, fun t ht h hh hch => ?_⟩
  set K := heatKernelDeriv t L with hKdef
  have hKc : Continuous K := continuous_heatKernelDeriv t L
  have hKi : Integrable K := integrable_heatKernelDeriv ht L
  set g := kconv K h with hg
  have hgc : Continuous g := by
    have hL := foldr_coordinateDerivative_smooth hh hch L.reverse
    rw [hg, hKdef, kconv_heatKernelDeriv_eq_heatSmooth hh hch]
    exact (contDiff_heatSmooth ht hL.1 hL.2).continuous
  have hm : Measurable (euclideanNorm : Vec d → ℝ) := euclideanNorm_continuous.measurable
  set I : ℝ≥0∞ := ∫⁻ x, ‖h x‖ₑ ^ p with hI
  set k : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) with hk
  set F : Vec d → ℝ≥0∞ := fun z => ∫⁻ x, ‖g (x + z) - g x‖ₑ ^ p with hF
  have he : (d : ℝ) + σ * p ≠ 0 := by positivity
  have hS : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|g x - g y| ^ p /
      euclideanNorm (x - y) ^ ((d : ℝ) + σ * p)) = ∫⁻ z, k z * F z := by
    simp_rw [lintegral_gagliardo_inner_eq hp0 he g]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun z => ?_
      rw [hF, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · exact ((((hm.comp measurable_snd).pow_const _).ennreal_ofReal).mul
        (((hgc.measurable.comp (measurable_fst.add measurable_snd)).sub
          (hgc.measurable.comp measurable_fst)).enorm.pow_const _)).aemeasurable
  set r := Real.sqrt t with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr ht
  set b := C₀ * t ^ (-(L.length : ℝ) / 2) with hb
  have hb0 : 0 ≤ b := mul_nonneg hC₀ (Real.rpow_nonneg ht.le _)
  have hm0 : ∀ z : Vec d, 0 ≤ b * min 1 (‖z‖ / r) := fun z =>
    mul_nonneg hb0 (le_min zero_le_one (div_nonneg (norm_nonneg _) hr0.le))
  -- `F z ≤ (b min(1, ‖z‖/√t))^p I`
  have hFz : ∀ z, F z ≤ ENNReal.ofReal ((b * min 1 (‖z‖ / r)) ^ p) * I := by
    intro z
    set Kz : Vec d → ℝ := fun w => K (w + z) - K w with hKz
    have hKzm : Measurable fun w => ‖Kz w‖ₑ :=
      ((hKc.comp (continuous_id.add continuous_const)).sub hKc).measurable.enorm
    have hpt : ∀ x, ‖g (x + z) - g x‖ₑ ^ p ≤ (∫⁻ y, ‖Kz (x - y)‖ₑ * ‖h y‖ₑ) ^ p := fun x => by
      rw [hg, kconv_add_sub_eq hKi hh.continuous hch x z]
      exact ENNReal.rpow_le_rpow (enorm_kconv_le _ h x) hp0.le
    have hT' := hT t ht z
    calc F z ≤ ∫⁻ x, (∫⁻ y, ‖Kz (x - y)‖ₑ * ‖h y‖ₑ) ^ p := lintegral_mono hpt
      _ ≤ (∫⁻ w, ‖Kz w‖ₑ) ^ p * I :=
          lintegral_conv_rpow_le hp hKzm hh.continuous.measurable.enorm
      _ ≤ ENNReal.ofReal (b * min 1 (‖z‖ / r)) ^ p * I := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_rpow_of_nonneg (hm0 z) hp0.le]
  have hBz : ∀ z, F z ≤ ENNReal.ofReal (euclideanNorm z ^ p) *
      (ENNReal.ofReal ((b / r) ^ p) * I) := by
    intro z
    refine (hFz z).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_euclideanNorm z) _),
      ← Real.mul_rpow (zero_le_euclideanNorm z) (div_nonneg hb0 hr0.le)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hm0 z) ?_ hp0.le)) I
    calc b * min 1 (‖z‖ / r) ≤ b * (euclideanNorm z / r) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
            (div_le_div_of_nonneg_right (norm_le_euclideanNorm_lift z) hr0.le)) hb0
      _ = _ := by ring
  have hAz : ∀ z, F z ≤ ENNReal.ofReal (b ^ p) * I := by
    intro z
    refine (hFz z).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hm0 z)
      (mul_le_of_le_one_right hb0 (min_le_left _ _)) hp0.le)) I
  have hmain := hK r hr0 F _ _ hBz hAz
  obtain ⟨e1, e2⟩ := rpow_scale_identities (σ := σ) (p := p) hb0 hr0
  set Y := b * r ^ (-σ) with hY
  have hY0 : 0 ≤ Y := mul_nonneg hb0 (Real.rpow_nonneg hr0.le _)
  have hX : ENNReal.ofReal (1 - σ) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|g x - g y| ^ p /
      euclideanNorm (x - y) ^ ((d : ℝ) + σ * p)) ≤ ENNReal.ofReal (κ * Y ^ p) * I := by
    rw [hS]
    calc ENNReal.ofReal (1 - σ) * ∫⁻ z, k z * F z
        ≤ ENNReal.ofReal (1 - σ) * (ENNReal.ofReal (c₁ * r ^ (p - σ * p)) *
            (ENNReal.ofReal ((b / r) ^ p) * I) +
            ENNReal.ofReal (c₂ * r ^ (-(σ * p))) * (ENNReal.ofReal (b ^ p) * I)) := by
          gcongr
      _ = ENNReal.ofReal (κ * Y ^ p) * I := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← add_mul,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul h1σ,
            mul_assoc c₁, mul_assoc c₂, e1, e2, hκ]
          congr 2
          ring
  have hpT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp0' : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hhL : eLpNorm h (ENNReal.ofReal p) volume = I ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' hpT hh.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
  have hYt : κ ^ (1 / p) * Y = κ ^ (1 / p) * C₀ * t ^ (-((L.length : ℝ) + σ) / 2) := by
    rw [hY, hb, hr, Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, mul_assoc, mul_assoc,
      ← Real.rpow_add ht]
    ring_nf
  unfold fractionalSeminorm
  rw [hhL]
  calc (ENNReal.ofReal (1 - σ) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|g x - g y| ^ p /
        euclideanNorm (x - y) ^ ((d : ℝ) + σ * p))) ^ (1 / p)
      ≤ (ENNReal.ofReal (κ * Y ^ p) * I) ^ (1 / p) := by gcongr
    _ = ENNReal.ofReal (κ ^ (1 / p) * Y) * I ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hκ0 (Real.rpow_nonneg hY0 _)) (by positivity),
          Real.mul_rpow hκ0 (Real.rpow_nonneg hY0 _), one_div, Real.rpow_rpow_inv hY0 hp0.ne']
    _ = _ := by rw [hYt]

/-! ## The test bound -/

/-- The derivatives of `Φ(t, ·) ∗ ∂^ν h`: `∂^w (Φ(t, ·) ∗ ∂^ν h) = ∂^{(wν)ʳ} Φ(t, ·) ∗ h`. -/
theorem foldr_heatSmooth_foldr_eq_kconv {t : ℝ} (ht : 0 < t) {h : Vec d → ℝ}
    (hh : ContDiff ℝ ∞ h) (hch : HasCompactSupport h) (ν w : List (Fin d)) :
    w.foldr coordinateDerivative (heatSmooth t (ν.foldr coordinateDerivative h)) =
      kconv (heatKernelDeriv t (w ++ ν).reverse) h := by
  have hν := foldr_coordinateDerivative_smooth hh hch ν
  rw [foldr_coordinateDerivative_heatSmooth ht hν.1 hν.2 w, ← List.foldr_append,
    kconv_heatKernelDeriv_eq_heatSmooth hh hch t, List.reverse_reverse]

/-- `t^{-a/2} ≤ t^{-b/2} + 1` for `0 ≤ a ≤ b` and `t > 0`. -/
theorem rpow_neg_half_le_add_one {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t) :
    t ^ (-a / 2) ≤ t ^ (-b / 2) + 1 := by
  rcases le_total t 1 with h1 | h1
  · have := Real.rpow_le_rpow_of_exponent_ge ht h1 (by linarith : -b / 2 ≤ -a / 2)
    linarith
  · have := Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith : -a / 2 ≤ 0)
    have := Real.rpow_nonneg ht.le (-b / 2)
    linarith

/-- **The test bound**: for `α = m + β` and a word `ν` there is `C` with
`‖Φ(t, ·) ∗ ∂^ν h‖_{W^{α,q}} ≤ C (t^{-(|ν|+α)/2} + 1) ‖h‖_{L^q}` for `t > 0` and `h ∈ C_c^∞`. -/
theorem exists_fractionalSobolevNorm_heatSmooth_foldr_le {β q : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hq : 1 < q) (m : ℕ) (ν : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ h : Vec d → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      fractionalSobolevNorm m β q (heatSmooth t (ν.foldr coordinateDerivative h)) ≤
        ENNReal.ofReal (C * (t ^ (-((ν.length : ℝ) + m + β) / 2) + 1)) *
          eLpNorm h (ENNReal.ofReal q) volume := by
  choose cI hcI hI using fun L : List (Fin d) => exists_lintegral_heatKernelDeriv_le (d := d) L
  choose cS hcS hS using fun L : List (Fin d) =>
    exists_fractionalSeminorm_kconv_heatKernelDeriv_le (d := d) hβ0 hβ1 hq L
  set C : ℝ := (∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → Fin d,
      cI (List.ofFn w ++ ν).reverse) + ∑ w : Fin m → Fin d, cS (List.ofFn w ++ ν).reverse with hC
  have hC0 : 0 ≤ C := add_nonneg
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ => hcI _)
    (Finset.sum_nonneg fun w _ => hcS _)
  refine ⟨C, hC0, fun t ht h hh hch => ?_⟩
  set T : ℝ := t ^ (-((ν.length : ℝ) + m + β) / 2) + 1 with hT
  have hT0 : 0 ≤ T := by positivity
  set H := eLpNorm h (ENNReal.ofReal q) volume with hH
  have hhq : MemLp h (ENNReal.ofReal q) volume := hh.continuous.memLp_of_hasCompactSupport hch
  have hlen : ∀ (j : ℕ) (w : Fin j → Fin d),
      ((List.ofFn w ++ ν).reverse).length = j + ν.length := fun j w => by
    rw [List.length_reverse, List.length_append, List.length_ofFn]
  -- the `L^q` terms
  have hint : ∀ j ∈ Finset.range (m + 1), ∀ w : Fin j → Fin d,
      eLpNorm ((List.ofFn w).foldr coordinateDerivative
        (heatSmooth t (ν.foldr coordinateDerivative h))) (ENNReal.ofReal q) volume ≤
        ENNReal.ofReal (cI (List.ofFn w ++ ν).reverse * T) * H := by
    intro j hj w
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [foldr_heatSmooth_foldr_eq_kconv ht hh hch]
    set L := (List.ofFn w ++ ν).reverse
    refine (memLp_kconv_of_memLp hq (integrable_heatKernelDeriv ht L)
      (continuous_heatKernelDeriv t L).measurable hhq).2.trans ?_
    gcongr
    refine (hI L t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (hcI L)))
    rw [hlen j w]
    refine rpow_neg_half_le_add_one (by positivity) ?_ ht
    · have : (j : ℝ) ≤ m := by exact_mod_cast hjm
      push_cast
      linarith
  -- the seminorm terms
  have hsem : ∀ w : Fin m → Fin d,
      fractionalSeminorm β q ((List.ofFn w).foldr coordinateDerivative
        (heatSmooth t (ν.foldr coordinateDerivative h))) ≤
        ENNReal.ofReal (cS (List.ofFn w ++ ν).reverse * T) * H := by
    intro w
    rw [foldr_heatSmooth_foldr_eq_kconv ht hh hch]
    set L := (List.ofFn w ++ ν).reverse
    refine (hS L t ht h hh hch).trans ?_
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ (hcS L))) _
    rw [hlen m w]
    refine rpow_neg_half_le_add_one (by positivity) ?_ ht
    push_cast
    linarith
  unfold fractionalSobolevNorm fractionalSobolevSeminorm
  calc _ ≤ (∑ j ∈ Finset.range (m + 1), ∑ w : Fin j → Fin d,
          ENNReal.ofReal (cI (List.ofFn w ++ ν).reverse * T) * H) +
        ∑ w : Fin m → Fin d, ENNReal.ofReal (cS (List.ofFn w ++ ν).reverse * T) * H := by
        gcongr with j hj w _ w _
        · exact hint j hj w
        · exact hsem w
    _ = ENNReal.ofReal (C * T) * H := by
        simp only [← Finset.sum_mul, ← add_mul]
        congr 1
        rw [hC, add_mul, Finset.sum_mul, Finset.sum_mul,
          ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => mul_nonneg
            (Finset.sum_nonneg fun w _ => hcI _) hT0)
            (Finset.sum_nonneg fun w _ => mul_nonneg (hcS _) hT0),
          ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg
            (Finset.sum_nonneg fun w _ => hcI _) hT0,
          ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (hcS _) hT0]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun w _ => mul_nonneg (hcI _) hT0]

/-! ## The decay of the heat flow of `u` -/

/-- **Step R1**: for `p ∈ (1, ∞)`, `α = m + β` and a word `ν` there is `C` such that, for every
`u = ∑_{l ∈ S} ∂^l f_l` with `f_l ∈ L^p` and every `t > 0`,
`‖∂^ν (u ∗ Φ(t, ·))‖_{L^p} ≤ C (t^{-(|ν|+α)/2} + 1) ‖u‖_{W^{-α,p}}`. -/
theorem exists_eLpNorm_distribHeatFlowDeriv_le {p : ℝ} (hp : 1 < p) (m : ℕ) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (ν : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ),
      (∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume) → ∀ t : ℝ, 0 < t →
      eLpNorm (distribHeatFlowDeriv S f ν t) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (C * (t ^ (-((ν.length : ℝ) + m + β) / 2) + 1)) *
          negativeFractionalSobolevNormDistrib m β p S f := by
  have hq' : 1 < p / (p - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨CB, hCB, hB⟩ := exists_abs_distribPairing_le (d := d) hβ0 hβ1 hp m
  obtain ⟨CT, hCT, hT⟩ := exists_fractionalSobolevNorm_heatSmooth_foldr_le (d := d) hβ0 hβ1 hq' m ν
  refine ⟨CB * CT, mul_nonneg hCB hCT, fun S f hf t ht => ?_⟩
  set T : ℝ := t ^ (-((ν.length : ℝ) + m + β) / 2) + 1 with hTdef
  have hT0 : 0 ≤ T := by positivity
  set N := negativeFractionalSobolevNormDistrib m β p S f
  set G := distribHeatFlowDeriv S f ν t with hG
  have hGL := memLp_distribHeatFlowDeriv hp hf ν ht
  have hloc : LocallyIntegrableOn G univ volume :=
    (hGL.locallyIntegrable (by simpa using hp.le)).locallyIntegrableOn univ
  have h1 := eLpNorm_restrict_le_testSup (μ := (volume : Measure (Vec d))) isOpen_univ hp hloc
  rw [Measure.restrict_univ] at h1
  refine h1.trans (iSup_le fun h => ?_)
  obtain ⟨h, hh, hch, -, hn⟩ := h
  simp only
  have hν := foldr_coordinateDerivative_smooth hh hch ν
  set ψ := heatSmooth t (ν.foldr coordinateDerivative h) with hψ
  have hψs : ContDiff ℝ ∞ ψ := contDiff_heatSmooth ht hν.1 hν.2
  have hhq : MemLp h (ENNReal.ofReal (p / (p - 1))) volume :=
    hh.continuous.memLp_of_hasCompactSupport hch
  have hψq : ∀ w : List (Fin d), MemLp (w.foldr coordinateDerivative ψ)
      (ENNReal.ofReal (p / (p - 1))) volume := fun w => by
    rw [hψ, foldr_heatSmooth_foldr_eq_kconv ht hh hch]
    exact (memLp_kconv_of_memLp hq' (integrable_heatKernelDeriv ht _)
      (continuous_heatKernelDeriv t _).measurable hhq).1
  have hTb := hT t ht h hh hch
  have hfin : fractionalSobolevNorm m β (p / (p - 1)) ψ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hhq.eLpNorm_ne_top) hTb
  have hpair := integral_distribHeatFlowDeriv_mul hp hf ν ht hh hch
  have habs : |∫ x, G x * h x| = |distribPairing S f ψ| := by
    rw [hG, hpair, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs]
  calc ENNReal.ofReal |distribPairing S f ψ|
      ≤ ENNReal.ofReal CB * N * fractionalSobolevNorm m β (p / (p - 1)) ψ :=
        hB S f hf ψ hψs hψq hfin
    _ ≤ ENNReal.ofReal CB * N * (ENNReal.ofReal (CT * T) * 1) := by
        gcongr
        exact hTb.trans (mul_le_mul' le_rfl hn)
    _ = ENNReal.ofReal (CB * CT * T) * N := by
        rw [mul_one, mul_assoc CB, ENNReal.ofReal_mul hCB]
        ring

end QSH
