import QuantitativeStochasticHomogenization.Ch08.Sec03.LocalParabolicGehring

/-!
# The local parabolic Gehring lemma: integration and iteration

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma C.4 (AKM.txt, Appendix C), on the parabolic cylinders `Q_r = B_r × (-r², 0]` of
Section 8.1, with the reverse Hölder inequality assumed on the truncated cylinders
`D_ρ(z) = C_ρ(z) ∩ {t ≤ 0}` (see `LocalParabolicGehring.lean` for why the truncated cylinders are
used).

This is the second half of the printed proof. The level set estimate on `Q_{σR}`
(`localParabolicLevelSet_estimate`) is integrated against `λ^{ε-1}` by the layer cake formula,
split at the level `λ₀(σ, τ)` above which it holds, and gives, for
`Ψ(σ) = ∫_{Q_{σR}} g² (|g| ∧ m)^ε`,
`Ψ(σ) ≤ λ₀^ε ∫_{Q_{σR}} g² + ½ Ψ(τ) + c ∫_{Q_{τR}} |f|^{2+ε}`
once `ε` is small. Since `λ₀(σ, τ) ∼ (τ - σ)^{-(d+2)/2}`, Lemma C.6 (`lemma_C_6_uniform`) applies
with the exponent `(d + 2)/2` in place of `d/2`, and monotone convergence in `m` gives the
estimate on `Q_{R/2}`. The integration steps are the space-time copies of those in
`AppC/GehringIntegration.lean`, with `16K` in place of `8K` (the doubling factor 2 of the
level set estimate).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH.LocalGehring

variable {d : ℕ}

/-! ## The layer cake formula on space-time sets -/

/-- The layer cake formula for a weighted integral over a set of `ℝ^d × ℝ`:
`∫_B w φ^p = p ∫_0^∞ (∫_{B ∩ {φ > t}} w) t^{p-1} dt`. -/
theorem setLIntegral_mul_ofReal_rpow_eq_st {B : Set (Vec d × ℝ)} {w : Vec d × ℝ → ℝ≥0∞}
    (hw : Measurable w) {φ : Vec d × ℝ → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) {p : ℝ}
    (hp : 0 < p) :
    ∫⁻ x in B, w x * ENNReal.ofReal (φ x ^ p) =
      ENNReal.ofReal p * ∫⁻ t in Ioi 0, (∫⁻ x in B ∩ {x | t < φ x}, w x) *
        ENNReal.ofReal (t ^ (p - 1)) := by
  have h := lintegral_rpow_eq_lintegral_meas_lt_mul ((volume.restrict B).withDensity w)
    (Eventually.of_forall hφ0) hφ.aemeasurable hp
  have hmeas : Measurable fun x => ENNReal.ofReal (φ x ^ p) :=
    ENNReal.measurable_ofReal.comp (hφ.pow_const p)
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hmeas] at h
  have hset : ∀ t : ℝ, (volume.restrict B).withDensity w {a | t < φ a} =
      ∫⁻ x in B ∩ {x | t < φ x}, w x := by
    intro t
    rw [withDensity_apply _ (measurableSet_lt measurable_const hφ),
      Measure.restrict_restrict (measurableSet_lt measurable_const hφ), inter_comm]
  simp_rw [hset, Pi.mul_apply] at h
  exact h

theorem measurable_setLIntegral_levelSet_st {B : Set (Vec d × ℝ)} {w : Vec d × ℝ → ℝ≥0∞}
    {φ : Vec d × ℝ → ℝ} :
    Measurable fun t : ℝ => ∫⁻ x in B ∩ {x | t < φ x}, w x := by
  refine Antitone.measurable fun s t hst => lintegral_mono_set ?_
  intro x ⟨hxB, hx⟩
  exact ⟨hxB, lt_of_le_of_lt hst hx⟩

/-- The term of the solution in the integrated level set estimate. -/
theorem sol_term_st {B : Set (Vec d × ℝ)} {κ q ε m c : ℝ} (hκ : 1 ≤ κ) (hq0 : 0 ≤ q)
    (hq : q < 2) (hε : 0 < ε) (hm : 0 ≤ m) (hc : 0 ≤ c) {g : Vec d × ℝ → ℝ}
    (hgm : Measurable g) :
    ENNReal.ofReal ε * ∫⁻ t in Ioi 0, ENNReal.ofReal c *
        ((∫⁻ x in B ∩ {x | t < min (κ * |g x|) m}, ‖g x‖ₑ ^ q) *
          ENNReal.ofReal (t ^ (2 + ε - q - 1))) ≤
      ENNReal.ofReal (ε / (2 + ε - q) * (c * κ ^ (2 + ε - q))) *
        ∫⁻ x in B, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε) := by
  have hκ0 : 0 < κ := by linarith
  have hp : 0 < 2 + ε - q := by linarith
  have hφm : Measurable fun x => min (κ * |g x|) m :=
    (measurable_const.mul hgm.abs).min measurable_const
  have hlc := setLIntegral_mul_ofReal_rpow_eq_st (B := B) (hgm.enorm.pow_const q) hφm
    (fun x => le_min (mul_nonneg hκ0.le (abs_nonneg _)) hm) hp
  have hmeasT : Measurable fun t : ℝ =>
      (∫⁻ x in B ∩ {x | t < min (κ * |g x|) m}, ‖g x‖ₑ ^ q) *
        ENNReal.ofReal (t ^ (2 + ε - q - 1)) :=
    measurable_setLIntegral_levelSet_st.mul
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  rw [lintegral_const_mul _ hmeasT]
  have hcoef : ENNReal.ofReal ε * ENNReal.ofReal c =
      ENNReal.ofReal (ε / (2 + ε - q) * c) * ENNReal.ofReal (2 + ε - q) := by
    rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [← mul_assoc, hcoef, mul_assoc, ← hlc]
  have hpt : ∀ x, ‖g x‖ₑ ^ q * ENNReal.ofReal (min (κ * |g x|) m ^ (2 + ε - q)) ≤
      ENNReal.ofReal (κ ^ (2 + ε - q)) *
        (‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε)) := by
    intro x
    have h := rpow_mul_min_rpow_le (K := κ / 8) (abs_nonneg (g x)) (by linarith) hm hq hε
    rw [show 8 * (κ / 8) = κ by ring] at h
    have hmin : 0 ≤ min (κ * |g x|) m := le_min (mul_nonneg hκ0.le (abs_nonneg _)) hm
    have hmin' : 0 ≤ min |g x| m := le_min (abs_nonneg _) hm
    rw [enorm_rpow_eq_ofReal _ hq0, enorm_rpow_eq_ofReal _ (by norm_num),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hκ0.le _)]
    exact ENNReal.ofReal_le_ofReal h
  calc ENNReal.ofReal (ε / (2 + ε - q) * c) *
        ∫⁻ x in B, ‖g x‖ₑ ^ q * ENNReal.ofReal (min (κ * |g x|) m ^ (2 + ε - q))
      ≤ ENNReal.ofReal (ε / (2 + ε - q) * c) * ∫⁻ x in B, ENNReal.ofReal (κ ^ (2 + ε - q)) *
          (‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε)) :=
        mul_le_mul_of_nonneg_left (lintegral_mono fun x => hpt x) bot_le
    _ = ENNReal.ofReal (ε / (2 + ε - q) * (c * κ ^ (2 + ε - q))) *
          ∫⁻ x in B, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε) := by
        have hmeas : Measurable fun x => ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε) :=
          (hgm.enorm.pow_const _).mul
            (ENNReal.measurable_ofReal.comp ((hgm.abs.min measurable_const).pow_const _))
        rw [lintegral_const_mul _ hmeas, ← mul_assoc,
          ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hε.le hp.le) hc)]
        congr 2
        ring

/-- The term of the right-hand side in the integrated level set estimate. -/
theorem force_term_st {B : Set (Vec d × ℝ)} {κ ε c : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) (hc : 0 ≤ c)
    {f : Vec d × ℝ → ℝ} (hfm : Measurable f) :
    ENNReal.ofReal ε * ∫⁻ t in Ioi 0, ENNReal.ofReal c *
        ((∫⁻ x in B ∩ {x | t < κ * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
          ENNReal.ofReal (t ^ (ε - 1))) ≤
      ENNReal.ofReal (c * κ ^ ε) * ∫⁻ x in B, ‖f x‖ₑ ^ (2 + ε) := by
  have hκ0 : 0 < κ := by linarith
  have hφm : Measurable fun x => κ * |f x| := measurable_const.mul hfm.abs
  have hlc := setLIntegral_mul_ofReal_rpow_eq_st (B := B) (hfm.enorm.pow_const (2 : ℝ)) hφm
    (fun x => mul_nonneg hκ0.le (abs_nonneg _)) hε
  have hmeasT : Measurable fun t : ℝ =>
      (∫⁻ x in B ∩ {x | t < κ * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (t ^ (ε - 1)) :=
    measurable_setLIntegral_levelSet_st.mul
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _))
  rw [lintegral_const_mul _ hmeasT, mul_left_comm, ← hlc]
  have hpt : ∀ x, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((κ * |f x|) ^ ε) ≤
      ENNReal.ofReal (κ ^ ε) * ‖f x‖ₑ ^ (2 + ε) := by
    intro x
    rw [enorm_rpow_eq_ofReal _ (by norm_num), enorm_rpow_eq_ofReal _ (by linarith),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hκ0.le _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.mul_rpow hκ0.le (abs_nonneg _), Real.rpow_add' (abs_nonneg _) (by linarith)]
    ring
  calc ENNReal.ofReal c * ∫⁻ x in B, ‖f x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal ((κ * |f x|) ^ ε)
      ≤ ENNReal.ofReal c * ∫⁻ x in B, ENNReal.ofReal (κ ^ ε) * ‖f x‖ₑ ^ (2 + ε) :=
        mul_le_mul_of_nonneg_left (lintegral_mono fun x => hpt x) bot_le
    _ = ENNReal.ofReal (c * κ ^ ε) * ∫⁻ x in B, ‖f x‖ₑ ^ (2 + ε) := by
        have hmeas : Measurable fun x => ‖f x‖ₑ ^ (2 + ε) := hfm.enorm.pow_const _
        rw [lintegral_const_mul _ hmeas, ← mul_assoc, ← ENNReal.ofReal_mul hc]

/-! ## The integrated level set estimate -/

/-- **The integrated level set estimate.** If the level set estimate on `Q_{σR}` holds at every
level `λ > λ₀`, then, with `Ψ(σ) = ∫_{Q_{σR}} g² (|g| ∧ m)^ε` and `c₁ = 2^{N(d+2)} · 8 (4K)²`,
`Ψ(σ) ≤ λ₀^ε ∫_{Q_{σR}} g² + ε/(2+ε-q) c₁ (16K)^{2+ε-q} Ψ(τ) + c₁ (16K)^ε ∫_{Q_{τR}} |f|^{2+ε}`. -/
theorem localGehring_step {q K L R σ τ ε m L₀ c₁ : ℝ} {N : ℕ} (hq1 : 1 ≤ q) (hq2 : q < 2)
    (hK : 1 ≤ K) (hL : 1 ≤ L) (hN : 5 * L ≤ 2 ^ N) (hR : 0 < R) (hσ : 0 ≤ σ) (hστ : σ < τ)
    (hτ : τ ≤ 1) (hε : 0 < ε) (hm : 0 < m) (hL₀ : 0 ≤ L₀)
    (hc₁ : c₁ = (2 : ℝ) ^ (N * (d + 2)) * 2 * 2 * (4 * K) ^ 2)
    {f g : Vec d × ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g) (hg : MemLp g 2 volume)
    (hRH : IsTruncatedReverseHolder R (1 / (2 * ((2 : ℝ) ^ (N * (d + 2)) * 2))) q K L f g)
    (hlev : ∀ l : ℝ, L₀ < l → ∫⁻ x in parabolicCylinder d R, ‖g x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (l ^ 2 * ((τ - σ) * R * (1 / 2) ^ N) ^ (d + 2)) *
        volume (PDE.euclideanBall (0 : Vec d) 1)) :
    ∫⁻ x in parabolicCylinder d (σ * R), ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε) ≤
      (∫⁻ x in parabolicCylinder d (σ * R), ‖g x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (L₀ ^ ε) +
        ENNReal.ofReal (ε / (2 + ε - q) * (c₁ * (16 * K) ^ (2 + ε - q))) *
          (∫⁻ x in parabolicCylinder d (τ * R),
            ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε)) +
        ENNReal.ofReal (c₁ * (16 * K) ^ ε) *
          ∫⁻ x in parabolicCylinder d (τ * R), ‖f x‖ₑ ^ (2 + ε) := by
  have hκ : 1 ≤ 16 * K := by linarith
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  set V := ∫⁻ x in parabolicCylinder d (σ * R), ‖g x‖ₑ ^ (2 : ℝ) with hV
  have hφm : Measurable fun x => min |g x| m := hgm.abs.min measurable_const
  rw [setLIntegral_mul_ofReal_rpow_eq_st (hgm.enorm.pow_const (2 : ℝ)) hφm
    (fun x => le_min (abs_nonneg _) hm.le) hε, ← Ioc_union_Ioi_eq_Ioi hL₀,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, mul_add]
  -- the levels below `λ₀`
  have hP1 : ENNReal.ofReal ε * ∫⁻ t in Ioc 0 L₀,
      (∫⁻ x in parabolicCylinder d (σ * R) ∩ {x | t < min |g x| m}, ‖g x‖ₑ ^ (2 : ℝ)) *
        ENNReal.ofReal (t ^ (ε - 1)) ≤ V * ENNReal.ofReal (L₀ ^ ε) := by
    calc ENNReal.ofReal ε * ∫⁻ t in Ioc 0 L₀,
          (∫⁻ x in parabolicCylinder d (σ * R) ∩ {x | t < min |g x| m}, ‖g x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (t ^ (ε - 1))
        ≤ ENNReal.ofReal ε * ∫⁻ t in Ioc 0 L₀, V * ENNReal.ofReal (t ^ (ε - 1)) := by
          gcongr with t
          exact lintegral_mono_set inter_subset_left
      _ = V * (ENNReal.ofReal ε * ∫⁻ t in Ioc 0 L₀, ENNReal.ofReal (t ^ (ε - 1))) := by
          have hmeas : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (ε - 1)) :=
            ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
          rw [lintegral_const_mul _ hmeas]
          ring
      _ = V * ENNReal.ofReal (L₀ ^ ε) := by rw [ofReal_mul_lintegral_Ioc_rpow hε hL₀]
  -- the levels above `λ₀`
  have hpt : ∀ t ∈ Ioi L₀,
      (∫⁻ x in parabolicCylinder d (σ * R) ∩ {x | t < min |g x| m}, ‖g x‖ₑ ^ (2 : ℝ)) *
        ENNReal.ofReal (t ^ (ε - 1)) ≤
      ENNReal.ofReal c₁ * ((∫⁻ x in parabolicCylinder d (τ * R) ∩
          {x | t < min (16 * K * |g x|) m}, ‖g x‖ₑ ^ q) * ENNReal.ofReal (t ^ (2 + ε - q - 1))) +
        ENNReal.ofReal c₁ * ((∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | t < 16 * K * |f x|},
          ‖f x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (t ^ (ε - 1))) := by
    intro t ht
    have htpos : 0 < t := lt_of_le_of_lt hL₀ ht
    by_cases htm : t < m
    · have hset : {x | t < min |g x| m} = {x | t < |g x|} := by
        ext x
        simp only [mem_ofPred_eq, lt_min_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, htm⟩⟩
      have hset2 : {x | t < 16 * K * |g x|} = {x | t < min (16 * K * |g x|) m} := by
        ext x
        simp only [mem_ofPred_eq, lt_min_iff]
        exact ⟨fun h => ⟨h, htm⟩, fun h => h.1⟩
      have h10 := localParabolicLevelSet_estimate hq1 hq2 hK hL hN hR hσ hστ hτ htpos hfm hgm hg
        hRH (hlev t ht)
      rw [← hc₁, hset2] at h10
      rw [hset]
      have hpow : t ^ (2 - q) * t ^ (ε - 1) = t ^ (2 + ε - q - 1) := by
        rw [← Real.rpow_add htpos]; ring_nf
      calc (∫⁻ x in parabolicCylinder d (σ * R) ∩ {x | t < |g x|}, ‖g x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (t ^ (ε - 1))
          ≤ (ENNReal.ofReal (c₁ * t ^ (2 - q)) *
                (∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | t < min (16 * K * |g x|) m},
                  ‖g x‖ₑ ^ q) +
              ENNReal.ofReal c₁ * ∫⁻ x in parabolicCylinder d (τ * R) ∩
                {x | t < 16 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) * ENNReal.ofReal (t ^ (ε - 1)) :=
            mul_le_mul_left h10 _
        _ = _ := by
            rw [add_mul, ENNReal.ofReal_mul hc₁0, ← hpow,
              ENNReal.ofReal_mul (Real.rpow_nonneg htpos.le _)]
            ring
    · have hempty : parabolicCylinder d (σ * R) ∩ {x | t < min |g x| m} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro _ h
        exact htm (h.trans_le (min_le_right _ _))
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure, zero_mul]
      exact bot_le
  have hmeas2 : Measurable fun t : ℝ => ENNReal.ofReal c₁ *
      ((∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | t < min (16 * K * |g x|) m}, ‖g x‖ₑ ^ q) *
        ENNReal.ofReal (t ^ (2 + ε - q - 1))) :=
    measurable_const.mul (measurable_setLIntegral_levelSet_st.mul
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)))
  have hP2 : ∫⁻ t in Ioi L₀,
      (∫⁻ x in parabolicCylinder d (σ * R) ∩ {x | t < min |g x| m}, ‖g x‖ₑ ^ (2 : ℝ)) *
        ENNReal.ofReal (t ^ (ε - 1)) ≤
      (∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
          ((∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | t < min (16 * K * |g x|) m},
            ‖g x‖ₑ ^ q) * ENNReal.ofReal (t ^ (2 + ε - q - 1)))) +
        ∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
          ((∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | t < 16 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (t ^ (ε - 1))) := by
    rw [← lintegral_add_left hmeas2]
    exact (setLIntegral_mono' measurableSet_Ioi hpt).trans
      (lintegral_mono_set (Ioi_subset_Ioi hL₀))
  have hf2 := sol_term_st (B := parabolicCylinder d (τ * R)) (m := m) (c := c₁) hκ
    (by linarith) hq2 hε hm.le hc₁0 hgm
  have hg2 := force_term_st (B := parabolicCylinder d (τ * R)) (c := c₁) hκ hε hc₁0 hfm
  have hfin2 : ENNReal.ofReal ε * ∫⁻ t in Ioi L₀,
      (∫⁻ x in parabolicCylinder d (σ * R) ∩ {x | t < min |g x| m}, ‖g x‖ₑ ^ (2 : ℝ)) *
        ENNReal.ofReal (t ^ (ε - 1)) ≤
      ENNReal.ofReal ε * (∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
          ((∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | t < min (16 * K * |g x|) m},
            ‖g x‖ₑ ^ q) * ENNReal.ofReal (t ^ (2 + ε - q - 1)))) +
        ENNReal.ofReal ε * ∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
          ((∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | t < 16 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (t ^ (ε - 1))) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hP2 bot_le
  calc _ ≤ V * ENNReal.ofReal (L₀ ^ ε) + (ENNReal.ofReal ε * (∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
          ((∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | t < min (16 * K * |g x|) m},
            ‖g x‖ₑ ^ q) * ENNReal.ofReal (t ^ (2 + ε - q - 1)))) +
        ENNReal.ofReal ε * ∫⁻ t in Ioi 0, ENNReal.ofReal c₁ *
          ((∫⁻ x in parabolicCylinder d (τ * R) ∩ {x | t < 16 * K * |f x|}, ‖f x‖ₑ ^ (2 : ℝ)) *
            ENNReal.ofReal (t ^ (ε - 1)))) := add_le_add hP1 hfin2
    _ ≤ V * ENNReal.ofReal (L₀ ^ ε) +
        (ENNReal.ofReal (ε / (2 + ε - q) * (c₁ * (16 * K) ^ (2 + ε - q))) *
            (∫⁻ x in parabolicCylinder d (τ * R),
              ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (min |g x| m ^ ε)) +
          ENNReal.ofReal (c₁ * (16 * K) ^ ε) *
            ∫⁻ x in parabolicCylinder d (τ * R), ‖f x‖ₑ ^ (2 + ε)) :=
        add_le_add le_rfl (add_le_add hf2 hg2)
    _ = _ := by rw [add_assoc]

/-! ## Volumes and normalized norms -/

theorem volume_parabolicCylinder_eq {r : ℝ} (hr : 0 < r) :
    volume (parabolicCylinder d r) =
      ENNReal.ofReal (r ^ (d + 2)) * volume (PDE.euclideanBall (0 : Vec d) 1) := by
  rw [parabolicCylinder, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
    sub_neg_eq_add, zero_add, volume_ball_eq_unit (0 : Vec d) hr,
    pow_add, ENNReal.ofReal_mul (by positivity)]
  ring

theorem lintegral_eq_volume_mul_meanNorm {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0)
    (hVt : volume V ≠ ⊤) {s : ℝ} (hs : 0 < s) {h : Vec d × ℝ → ℝ} (hh : Measurable h) :
    ∫⁻ x in V, ‖h x‖ₑ ^ s = volume V * spaceTimeMeanLpNorm V (ENNReal.ofReal s) h ^ s := by
  rw [spaceTimeMeanLpNorm_eq hs hh, ← ENNReal.rpow_mul, one_div_mul_cancel hs.ne',
    ENNReal.rpow_one, ← mul_assoc, ENNReal.mul_inv_cancel hV0 hVt, one_mul]

theorem meanNorm_ne_top {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0) {s : ℝ} (hs : 0 < s)
    {h : Vec d × ℝ → ℝ} (hh : Measurable h) (hI : ∫⁻ x in V, ‖h x‖ₑ ^ s ≠ ⊤) :
    spaceTimeMeanLpNorm V (ENNReal.ofReal s) h ≠ ⊤ := by
  rw [spaceTimeMeanLpNorm_eq hs hh]
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hV0) hI)

/-! ## The iteration -/

/-- **The truncated estimate on `Q_{R/2}`.** Under the hypotheses of the level set estimate, with
`n_g = ‖g‖_{L̲²(Q_R)}`, `n_f = ‖f‖_{L̲^{2+ε}(Q_R)}`, `M = (2^N)^{(d+2)/2}` and `ε` small enough that
the coefficient of `Ψ(τ)` in `localGehring_step` is at most `½`, Lemma C.6 gives
`∫_{Q_{R/2}} (|g| ∧ m)^{2+ε} ≤ |Q_R| C₆ (M n_g^{2+ε} + c₀ n_f^{2+ε})` for every `m > 0`. -/
theorem localGehring_truncated {q K L R ε c₁ c₀ nf nfe vQr vB M C₆ : ℝ} {N : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q < 2) (hK : 1 ≤ K) (hL : 1 ≤ L) (hN : 5 * L ≤ 2 ^ N) (hR : 0 < R)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hc₁ : c₁ = (2 : ℝ) ^ (N * (d + 2)) * 2 * 2 * (4 * K) ^ 2) (hc₀0 : 0 ≤ c₀)
    (hθ : ε / (2 + ε - q) * (c₁ * (16 * K) ^ (2 + ε - q)) ≤ 1 / 2)
    (hcf : c₁ * (16 * K) ^ ε ≤ c₀) (hM : M = ((2 : ℝ) ^ N) ^ (((d : ℝ) + 2) / 2))
    (hvB : ENNReal.ofReal vB = volume (PDE.euclideanBall (0 : Vec d) 1)) (hvB0 : 0 < vB)
    (hvQr_eq : vQr = R ^ (d + 2) * vB) (hnf0 : 0 ≤ nf) (hnfe0 : 0 ≤ nfe)
    {f g : Vec d × ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g) (hg : MemLp g 2 volume)
    (hRH : IsTruncatedReverseHolder R (1 / (2 * ((2 : ℝ) ^ (N * (d + 2)) * 2))) q K L f g)
    (hIg : ∫⁻ x in parabolicCylinder d R, ‖g x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (vQr * nf ^ 2))
    (hIf : ∫⁻ x in parabolicCylinder d R, ‖f x‖ₑ ^ (2 + ε) =
      ENNReal.ofReal (vQr * nfe ^ (2 + ε)))
    (hC₆ : ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ ((d : ℝ) + 2) / 2 → ∀ (A : ℝ), 0 ≤ A → ∀ ρ : ℝ → ℝ,
      (∀ t ∈ Set.Ico (1 / 2 : ℝ) 1, 0 ≤ ρ t) →
      BddAbove ((fun t => (1 - t) ^ ξ * ρ t) '' Set.Ico (1 / 2 : ℝ) 1) →
      (∀ s t : ℝ, 1 / 2 ≤ s → s < t → t < 1 → ρ s ≤ 1 / 2 * ρ t + (t - s) ^ (-ξ) * A) →
      ρ (1 / 2) ≤ C₆ * A) :
    ∀ m : ℝ, 0 < m → ∫⁻ x in parabolicCylinder d (R / 2), ENNReal.ofReal (min |g x| m ^ (2 + ε)) ≤
      ENNReal.ofReal (vQr * (C₆ * (M * nf ^ (2 + ε) + c₀ * nfe ^ (2 + ε)))) := by
  intro m hm
  have hvQr : 0 < vQr := by rw [hvQr_eq]; positivity
  set A : ℝ := M * nf ^ (2 + ε) + c₀ * nfe ^ (2 + ε) with hA
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by positivity)
  have hA0 : 0 ≤ A := by positivity
  set Ψ : ℝ → ℝ≥0∞ := fun s => ∫⁻ x in parabolicCylinder d (s * R), ‖g x‖ₑ ^ (2 : ℝ) *
    ENNReal.ofReal (min |g x| m ^ ε) with hΨ
  have hQsub : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      parabolicCylinder d (s * R) ⊆ parabolicCylinder d R := fun s hs hs1 =>
    parabolicCylinder_mono (mul_nonneg hs hR.le) (mul_le_of_le_one_left hR.le hs1)
  have hΨle : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Ψ s ≤ ENNReal.ofReal (vQr * nf ^ 2 * m ^ ε) := by
    intro s hs hs1
    calc Ψ s ≤ ∫⁻ x in parabolicCylinder d R, ‖g x‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (m ^ ε) := by
          refine (lintegral_mono_set (hQsub s hs hs1)).trans (lintegral_mono fun x => ?_)
          gcongr
          exact min_le_right _ _
      _ = ENNReal.ofReal (vQr * nf ^ 2 * m ^ ε) := by
          rw [lintegral_mul_const _ (hgm.enorm.pow_const _), hIg,
            ← ENNReal.ofReal_mul (by positivity)]
  have hΨne : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Ψ s ≠ ⊤ := fun s hs hs1 =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hΨle s hs hs1)
  set ρ : ℝ → ℝ := fun s => (Ψ s).toReal / vQr with hρ
  have hρ0 : ∀ t ∈ Ico (1 / 2 : ℝ) 1, 0 ≤ ρ t := fun t _ =>
    div_nonneg ENNReal.toReal_nonneg hvQr.le
  obtain ⟨ξ, hξ⟩ : ∃ x : ℝ, x = ((d : ℝ) + 2) / 2 * ε := ⟨_, rfl⟩
  have hξ0 : 0 ≤ ξ := by rw [hξ]; positivity
  have hξd : ξ ≤ ((d : ℝ) + 2) / 2 := by
    rw [hξ]; exact mul_le_of_le_one_right (by positivity) hε1
  have hρbdd : BddAbove ((fun t => (1 - t) ^ ξ * ρ t) '' Ico (1 / 2 : ℝ) 1) := by
    refine ⟨nf ^ 2 * m ^ ε, ?_⟩
    rintro y ⟨t, ⟨ht1, ht2⟩, rfl⟩
    have h1 : (1 - t) ^ ξ ≤ 1 := Real.rpow_le_one (by linarith) (by linarith) hξ0
    have h2 : ρ t ≤ nf ^ 2 * m ^ ε := by
      rw [hρ, div_le_iff₀ hvQr]
      have := ENNReal.toReal_le_of_le_ofReal (by positivity) (hΨle t (by linarith) ht2.le)
      linarith
    calc (1 - t) ^ ξ * ρ t ≤ 1 * (nf ^ 2 * m ^ ε) :=
          mul_le_mul h1 h2 (hρ0 t ⟨ht1, ht2⟩) zero_le_one
      _ = nf ^ 2 * m ^ ε := one_mul _
  have hiter : ∀ s t : ℝ, 1 / 2 ≤ s → s < t → t < 1 →
      ρ s ≤ 1 / 2 * ρ t + (t - s) ^ (-ξ) * A := by
    intro s t hs hst ht
    have hs0 : 0 ≤ s := by linarith
    have hts : 0 < t - s := by linarith
    obtain ⟨X, hX⟩ : ∃ x : ℝ, x = (t - s)⁻¹ * 2 ^ N := ⟨_, rfl⟩
    have hX0 : 0 < X := by rw [hX]; positivity
    obtain ⟨Y, hY⟩ : ∃ y : ℝ, y = (t - s) * R * (1 / 2) ^ N := ⟨_, rfl⟩
    have hY0 : 0 ≤ Y := by rw [hY]; positivity
    obtain ⟨L₀, hL₀⟩ : ∃ l : ℝ, l = X ^ (((d : ℝ) + 2) / 2) * nf := ⟨_, rfl⟩
    have hL₀0 : 0 ≤ L₀ := by rw [hL₀]; positivity
    have hprod : X * Y = R := by
      have h2 : (2 : ℝ) ^ N * (1 / 2) ^ N = 1 := by rw [← mul_pow]; norm_num
      calc X * Y = ((t - s)⁻¹ * (t - s)) * ((2 : ℝ) ^ N * (1 / 2) ^ N) * R := by
            rw [hX, hY]; ring
        _ = R := by rw [inv_mul_cancel₀ hts.ne', h2, one_mul, one_mul]
    have hsq : L₀ ^ 2 = X ^ (d + 2) * nf ^ 2 := by
      have hXX : (X ^ (((d : ℝ) + 2) / 2)) ^ 2 = X ^ (d + 2) := by
        rw [← Real.rpow_natCast (X ^ _) 2, ← Real.rpow_mul hX0.le, ← Real.rpow_natCast X]
        congr 1
        push_cast
        ring
      rw [hL₀, mul_pow, hXX]
    have hlev : ∀ l : ℝ, L₀ < l → ∫⁻ x in parabolicCylinder d R, ‖g x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (l ^ 2 * ((t - s) * R * (1 / 2) ^ N) ^ (d + 2)) *
          volume (PDE.euclideanBall (0 : Vec d) 1) := by
      intro l hl
      rw [← hY, hIg, ← hvB, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : L₀ ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hL₀0 hl.le 2
      have h2 : vQr * nf ^ 2 = L₀ ^ 2 * Y ^ (d + 2) * vB := by
        rw [hsq, hvQr_eq, ← hprod, mul_pow]
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg hY0 _))
        hvB0.le
    have hstep := localGehring_step (d := d) hq1 hq2 hK hL hN hR hs0 hst ht.le hε0 hm hL₀0 hc₁
      hfm hgm hg hRH hlev
    have hV : ∫⁻ x in parabolicCylinder d (s * R), ‖g x‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (vQr * nf ^ 2) :=
      (lintegral_mono_set (hQsub s hs0 (by linarith))).trans hIg.le
    have hF : ∫⁻ x in parabolicCylinder d (t * R), ‖f x‖ₑ ^ (2 + ε) ≤
        ENNReal.ofReal (vQr * nfe ^ (2 + ε)) :=
      (lintegral_mono_set (hQsub t (by linarith) ht.le)).trans hIf.le
    have hΨt : Ψ t = ENNReal.ofReal (Ψ t).toReal :=
      (ENNReal.ofReal_toReal (hΨne t (by linarith) ht.le)).symm
    have hbig : Ψ s ≤ ENNReal.ofReal (vQr * nf ^ 2 * L₀ ^ ε + 1 / 2 * (Ψ t).toReal +
        c₀ * (vQr * nfe ^ (2 + ε))) := by
      refine hstep.trans ?_
      calc _ ≤ ENNReal.ofReal (vQr * nf ^ 2) * ENNReal.ofReal (L₀ ^ ε) +
            ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Ψ t).toReal +
            ENNReal.ofReal c₀ * ENNReal.ofReal (vQr * nfe ^ (2 + ε)) :=
            add_le_add (add_le_add (mul_le_mul' hV le_rfl)
              (mul_le_mul' (ENNReal.ofReal_le_ofReal hθ) hΨt.le))
              (mul_le_mul' (ENNReal.ofReal_le_ofReal hcf) hF)
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul hc₀0, ← ENNReal.ofReal_add (by positivity)
                (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hψ := ENNReal.toReal_le_of_le_ofReal (by positivity) hbig
    have hρs : ρ s ≤ nf ^ 2 * L₀ ^ ε + 1 / 2 * ρ t + c₀ * nfe ^ (2 + ε) := by
      have h := div_le_div_of_nonneg_right hψ hvQr.le
      have e : (vQr * nf ^ 2 * L₀ ^ ε + 1 / 2 * (Ψ t).toReal + c₀ * (vQr * nfe ^ (2 + ε))) /
          vQr = nf ^ 2 * L₀ ^ ε + 1 / 2 * ((Ψ t).toReal / vQr) + c₀ * nfe ^ (2 + ε) := by
        field_simp
      rw [e] at h
      exact h
    have hLε : L₀ ^ ε = (t - s) ^ (-ξ) * ((2 : ℝ) ^ N) ^ ξ * nf ^ ε := by
      rw [hL₀, Real.mul_rpow (by positivity) hnf0, ← Real.rpow_mul hX0.le, ← hξ, hX,
        Real.mul_rpow (inv_nonneg.2 hts.le) (by positivity), Real.inv_rpow hts.le,
        ← Real.rpow_neg hts.le]
    have hPM : ((2 : ℝ) ^ N) ^ ξ ≤ M := by
      rw [hM]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hξd
    have hnf2 : nf ^ 2 * nf ^ ε = nf ^ (2 + ε) := by
      rw [Real.rpow_add' hnf0 (by linarith), Real.rpow_two]
    have hpos : 0 ≤ (t - s) ^ (-ξ) := Real.rpow_nonneg hts.le _
    have hfirst : nf ^ 2 * L₀ ^ ε ≤ (t - s) ^ (-ξ) * (M * nf ^ (2 + ε)) := by
      rw [hLε, ← hnf2]
      calc nf ^ 2 * ((t - s) ^ (-ξ) * ((2 : ℝ) ^ N) ^ ξ * nf ^ ε)
          = (t - s) ^ (-ξ) * (((2 : ℝ) ^ N) ^ ξ * (nf ^ 2 * nf ^ ε)) := by ring
        _ ≤ (t - s) ^ (-ξ) * (M * (nf ^ 2 * nf ^ ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPM (by positivity)) hpos
    have hone : 1 ≤ (t - s) ^ (-ξ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hts (by linarith) (by linarith)
    have hc0nge : c₀ * nfe ^ (2 + ε) ≤ (t - s) ^ (-ξ) * (c₀ * nfe ^ (2 + ε)) :=
      le_mul_of_one_le_left (by positivity) hone
    rw [hA, mul_add]
    linarith
  have hρhalf := hC₆ ξ hξ0 hξd A hA0 ρ hρ0 hρbdd hiter
  have hhalf : parabolicCylinder d (R / 2) = parabolicCylinder d (1 / 2 * R) := by
    congr 1
    ring
  have hΨhalf : Ψ (1 / 2) = ENNReal.ofReal (vQr * ρ (1 / 2)) := by
    rw [hρ]
    simp only
    rw [mul_div_cancel₀ _ hvQr.ne', ENNReal.ofReal_toReal (hΨne _ (by norm_num) (by norm_num))]
  calc ∫⁻ x in parabolicCylinder d (R / 2), ENNReal.ofReal (min |g x| m ^ (2 + ε))
      ≤ Ψ (1 / 2) := by
        rw [hΨ, hhalf]
        refine lintegral_mono fun x => ?_
        have hmin0 : 0 ≤ min |g x| m := le_min (abs_nonneg _) hm.le
        rw [enorm_rpow_eq_ofReal _ (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_add' hmin0 (by linarith)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hmin0 (min_le_left _ _)
          (by norm_num)) (Real.rpow_nonneg hmin0 _)
    _ = ENNReal.ofReal (vQr * ρ (1 / 2)) := hΨhalf
    _ ≤ ENNReal.ofReal (vQr * (C₆ * A)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hρhalf hvQr.le)

/-! ## The local parabolic Gehring lemma -/

/-- The local parabolic Gehring lemma for a fixed `N` with `2^N ≥ 5L`, with
`θ₀ = 1 / (2 · 2^{N(d+2)} · 2)`. -/
theorem localParabolicGehring_core {L : ℝ} (hL : 1 ≤ L) {N : ℕ} (hN : 5 * L ≤ 2 ^ N)
    {q K : ℝ} (hq1 : 1 ≤ q) (hq2 : q < 2) (hK : 1 ≤ K) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ (p R : ℝ), 2 < p → 0 < R →
      ∀ f g : Vec d × ℝ → ℝ, Measurable f → Measurable g → MemLp g 2 volume →
      MemLp f (ENNReal.ofReal p) (volume.restrict (parabolicCylinder d R)) →
      IsTruncatedReverseHolder R (1 / (2 * ((2 : ℝ) ^ (N * (d + 2)) * 2))) q K L f g →
      spaceTimeMeanLpNorm (parabolicCylinder d (R / 2)) (ENNReal.ofReal (min (2 + δ) p)) g ≤
        ENNReal.ofReal C * (spaceTimeMeanLpNorm (parabolicCylinder d R) 2 g +
          spaceTimeMeanLpNorm (parabolicCylinder d R) (ENNReal.ofReal (min (2 + δ) p)) f) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = (2 : ℝ) ^ (N * (d + 2)) * 2 * 2 * (4 * K) ^ 2 := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  have hκ : 1 ≤ 16 * K := by linarith
  have hκ0 : 0 < 16 * K := by linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = c₁ * (16 * K) ^ (3 : ℝ) := ⟨_, rfl⟩
  have hc₀pos : 0 < c₀ := by rw [hc₀]; exact mul_pos hc₁0 (Real.rpow_pos_of_pos hκ0 _)
  obtain ⟨δ, hδdef⟩ : ∃ x : ℝ, x = min (1 / 2) ((2 - q) / (2 * c₀)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]; exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hδ1 : δ ≤ 1 / 2 := by rw [hδdef]; exact min_le_left _ _
  have hδq : δ ≤ (2 - q) / (2 * c₀) := by rw [hδdef]; exact min_le_right _ _
  obtain ⟨C₆, hC₆⟩ := lemma_C_6_uniform (((d : ℝ) + 2) / 2)
  obtain ⟨M, hM⟩ : ∃ x : ℝ, x = ((2 : ℝ) ^ N) ^ (((d : ℝ) + 2) / 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨CA, hCA⟩ : ∃ x : ℝ, x = M + c₀ := ⟨_, rfl⟩
  have hCA0 : 0 ≤ CA := by rw [hCA]; positivity
  obtain ⟨C, hCdef⟩ : ∃ x : ℝ, x = max 1 (2 ^ (d + 2) * max C₆ 0 * CA) := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hCdef]; exact le_max_left _ _
  refine ⟨δ, C, hδ0, by linarith, by linarith, ?_⟩
  intro p R hp hR f g hfm hgm hg hf hRH
  -- the exponent `2 + ε = (2 + δ) ∧ p`
  obtain ⟨ε, hεdef⟩ : ∃ x : ℝ, x = min δ (p - 2) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; exact lt_min hδ0 (by linarith)
  have hεδ : ε ≤ δ := by rw [hεdef]; exact min_le_left _ _
  have hε1 : ε ≤ 1 / 2 := hεδ.trans hδ1
  have he : min (2 + δ) p = 2 + ε := by
    rw [hεdef]
    rcases le_total δ (p - 2) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · rw [min_eq_right h, min_eq_right (by linarith)]
      ring
  rw [he]
  have hep : 2 + ε ≤ p := by
    have : ε ≤ p - 2 := by rw [hεdef]; exact min_le_right _ _
    linarith
  -- the constants
  have hθ : ε / (2 + ε - q) * (c₁ * (16 * K) ^ (2 + ε - q)) ≤ 1 / 2 := by
    have h1 : ε / (2 + ε - q) ≤ 1 / (2 * c₀) := by
      calc ε / (2 + ε - q) ≤ δ / (2 - q) :=
            div_le_div₀ hδ0.le hεδ (by linarith) (by linarith)
        _ ≤ (2 - q) / (2 * c₀) / (2 - q) := div_le_div_of_nonneg_right hδq (by linarith)
        _ = 1 / (2 * c₀) := by
            have hq' : (2 : ℝ) - q ≠ 0 := by linarith
            field_simp
    have h2 : c₁ * (16 * K) ^ (2 + ε - q) ≤ c₀ := by
      rw [hc₀]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hκ (by linarith)) hc₁0.le
    calc ε / (2 + ε - q) * (c₁ * (16 * K) ^ (2 + ε - q))
        ≤ 1 / (2 * c₀) * c₀ :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 / 2 := by field_simp
  have hcf : c₁ * (16 * K) ^ ε ≤ c₀ := by
    rw [hc₀]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hκ (by linarith))
      hc₁0.le
  -- volumes
  have hB0 : volume (PDE.euclideanBall (0 : Vec d) 1) ≠ 0 := volume_unitBall_ne_zero
  have hBt : volume (PDE.euclideanBall (0 : Vec d) 1) ≠ ⊤ := by
    have h := volume_ball_ne_top' (0 : Vec d) 1
    rwa [volume_ball_eq_unit (0 : Vec d) one_pos, one_pow, ENNReal.ofReal_one, one_mul] at h
  obtain ⟨vB, hvBdef⟩ : ∃ x : ℝ, x = (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal :=
    ⟨_, rfl⟩
  have hvB0 : 0 < vB := by rw [hvBdef]; exact ENNReal.toReal_pos hB0 hBt
  have hvB : ENNReal.ofReal vB = volume (PDE.euclideanBall (0 : Vec d) 1) := by
    rw [hvBdef, ENNReal.ofReal_toReal hBt]
  obtain ⟨vQr, hvQr_eq⟩ : ∃ x : ℝ, x = R ^ (d + 2) * vB := ⟨_, rfl⟩
  have hvQr : 0 < vQr := by rw [hvQr_eq]; positivity
  have hvQ : volume (parabolicCylinder d R) = ENNReal.ofReal vQr := by
    rw [volume_parabolicCylinder_eq hR, ← hvB, ← ENNReal.ofReal_mul (by positivity), hvQr_eq]
  have hvQ0 : volume (parabolicCylinder d R) ≠ 0 := by
    rw [hvQ]; exact (ENNReal.ofReal_pos.2 hvQr).ne'
  have hvQt : volume (parabolicCylinder d R) ≠ ⊤ := by rw [hvQ]; exact ENNReal.ofReal_ne_top
  -- the norms on `Q_R`
  have hIg2 : ∫⁻ x in parabolicCylinder d R, ‖g x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
    have hI : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top hg.integrable_sq.lintegral_lt_top.ne (lintegral_mono fun x => ?_)
      rw [enorm_rpow_two_eq, abs_of_nonneg (sq_nonneg _)]
    exact ne_top_of_le_ne_top hI (setLIntegral_le_lintegral _ _)
  have : IsFiniteMeasure (volume.restrict (parabolicCylinder d R)) :=
    isFiniteMeasure_restrict.mpr hvQt
  have hfe : MemLp f (ENNReal.ofReal (2 + ε)) (volume.restrict (parabolicCylinder d R)) :=
    hf.mono_exponent (ENNReal.ofReal_le_ofReal hep)
  have hIf2 : ∫⁻ x in parabolicCylinder d R, ‖f x‖ₑ ^ (2 + ε) ≠ ⊤ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.2 (by linarith : (0 : ℝ) < 2 + ε)).ne' ENNReal.ofReal_ne_top
      hfe.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal (by linarith)] at h
    exact h.ne
  have hNg_ne : spaceTimeMeanLpNorm (parabolicCylinder d R) 2 g ≠ ⊤ := by
    have h := meanNorm_ne_top hvQ0 two_pos hgm hIg2
    rwa [ENNReal.ofReal_ofNat] at h
  have hNf_ne : spaceTimeMeanLpNorm (parabolicCylinder d R) (ENNReal.ofReal (2 + ε)) f ≠ ⊤ :=
    meanNorm_ne_top hvQ0 (by linarith) hfm hIf2
  obtain ⟨nf, hnf⟩ : ∃ x : ℝ, x = (spaceTimeMeanLpNorm (parabolicCylinder d R) 2 g).toReal :=
    ⟨_, rfl⟩
  obtain ⟨nfe, hnfe⟩ : ∃ x : ℝ,
      x = (spaceTimeMeanLpNorm (parabolicCylinder d R) (ENNReal.ofReal (2 + ε)) f).toReal :=
    ⟨_, rfl⟩
  have hnf0 : 0 ≤ nf := hnf ▸ ENNReal.toReal_nonneg
  have hnfe0 : 0 ≤ nfe := hnfe ▸ ENNReal.toReal_nonneg
  have hNg_eq : spaceTimeMeanLpNorm (parabolicCylinder d R) 2 g = ENNReal.ofReal nf := by
    rw [hnf, ENNReal.ofReal_toReal hNg_ne]
  have hNf_eq : spaceTimeMeanLpNorm (parabolicCylinder d R) (ENNReal.ofReal (2 + ε)) f =
      ENNReal.ofReal nfe := by
    rw [hnfe, ENNReal.ofReal_toReal hNf_ne]
  have hIg : ∫⁻ x in parabolicCylinder d R, ‖g x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (vQr * nf ^ 2) := by
    rw [lintegral_eq_volume_mul_meanNorm hvQ0 hvQt two_pos hgm, ENNReal.ofReal_ofNat, hNg_eq, hvQ,
      ENNReal.ofReal_rpow_of_nonneg hnf0 (by norm_num), Real.rpow_two,
      ← ENNReal.ofReal_mul hvQr.le]
  have hIf : ∫⁻ x in parabolicCylinder d R, ‖f x‖ₑ ^ (2 + ε) =
      ENNReal.ofReal (vQr * nfe ^ (2 + ε)) := by
    rw [lintegral_eq_volume_mul_meanNorm hvQ0 hvQt (by linarith) hfm, hNf_eq, hvQ,
      ENNReal.ofReal_rpow_of_nonneg hnfe0 (by linarith), ← ENNReal.ofReal_mul hvQr.le]
  -- the truncated estimate and monotone convergence
  set A : ℝ := M * nf ^ (2 + ε) + c₀ * nfe ^ (2 + ε) with hA
  have hA0 : 0 ≤ A := by positivity
  set C₆' : ℝ := max C₆ 0 with hC₆'
  have hmain := localGehring_truncated (d := d) hq1 hq2 hK hL hN hR hε0 (by linarith) hc₁
    hc₀pos.le hθ hcf hM hvB hvB0 hvQr_eq hnf0 hnfe0 hfm hgm hg hRH hIg hIf hC₆
  have hlim : ∫⁻ x in parabolicCylinder d (R / 2), ‖g x‖ₑ ^ (2 + ε) ≤
      ENNReal.ofReal (vQr * (C₆' * A)) := by
    have hmeas : ∀ n : ℕ, Measurable fun x =>
        ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ (2 + ε)) :=
      fun n => ENNReal.measurable_ofReal.comp ((hgm.abs.min measurable_const).pow_const _)
    have hmono : Monotone fun (n : ℕ) (x : Vec d × ℝ) =>
        ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ (2 + ε)) := by
      intro n n' hnn' x
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_min (abs_nonneg _) (by positivity))
        (min_le_min le_rfl (by
          have : (n : ℝ) ≤ n' := by exact_mod_cast hnn'
          linarith)) (by linarith))
    calc ∫⁻ x in parabolicCylinder d (R / 2), ‖g x‖ₑ ^ (2 + ε)
        ≤ ∫⁻ x in parabolicCylinder d (R / 2),
            ⨆ n : ℕ, ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ (2 + ε)) := by
          refine lintegral_mono fun x => ?_
          rw [enorm_rpow_eq_ofReal _ (by linarith)]
          refine le_iSup_of_le (Nat.ceil |g x|) (le_of_eq ?_)
          rw [min_eq_left]
          have := Nat.le_ceil |g x|
          linarith
      _ = ⨆ n : ℕ, ∫⁻ x in parabolicCylinder d (R / 2),
            ENNReal.ofReal (min |g x| ((n : ℝ) + 1) ^ (2 + ε)) :=
          lintegral_iSup hmeas hmono
      _ ≤ ENNReal.ofReal (vQr * (C₆' * A)) := iSup_le fun n =>
          (hmain _ (by positivity)).trans (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hA0)
              hvQr.le))
  -- the normalized norm on `Q_{R/2}`
  set S : ℝ := nf + nfe with hS
  have hS0 : 0 ≤ S := by positivity
  have hAS : A ≤ CA * S ^ (2 + ε) := by
    have h1 : nf ^ (2 + ε) ≤ S ^ (2 + ε) := Real.rpow_le_rpow hnf0 (by linarith) (by linarith)
    have h2 : nfe ^ (2 + ε) ≤ S ^ (2 + ε) := Real.rpow_le_rpow hnfe0 (by linarith) (by linarith)
    calc A ≤ M * S ^ (2 + ε) + c₀ * S ^ (2 + ε) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hM0) (mul_le_mul_of_nonneg_left h2 hc₀pos.le)
      _ = CA * S ^ (2 + ε) := by rw [hCA]; ring
  have hR2 : 0 < R / 2 := half_pos hR
  have hvQ2 : volume (parabolicCylinder d (R / 2)) = ENNReal.ofReal ((R / 2) ^ (d + 2) * vB) := by
    rw [volume_parabolicCylinder_eq hR2, ← hvB, ← ENNReal.ofReal_mul (by positivity)]
  have hvQ2r : 0 < (R / 2) ^ (d + 2) * vB := by positivity
  have hvQr2 : vQr = 2 ^ (d + 2) * ((R / 2) ^ (d + 2) * vB) := by
    rw [hvQr_eq, ← mul_assoc, ← mul_pow, show (2 : ℝ) * (R / 2) = R by ring]
  have hC₆'0 : 0 ≤ C₆' := le_max_right _ _
  have hpow : spaceTimeMeanLpNorm (parabolicCylinder d (R / 2)) (ENNReal.ofReal (2 + ε)) g ^
      (2 + ε) ≤ ENNReal.ofReal (2 ^ (d + 2) * C₆' * CA * S ^ (2 + ε)) := by
    rw [spaceTimeMeanLpNorm_eq (by linarith) hgm, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by positivity), ENNReal.rpow_one, hvQ2]
    calc (ENNReal.ofReal ((R / 2) ^ (d + 2) * vB))⁻¹ *
          ∫⁻ x in parabolicCylinder d (R / 2), ‖g x‖ₑ ^ (2 + ε)
        ≤ (ENNReal.ofReal ((R / 2) ^ (d + 2) * vB))⁻¹ * ENNReal.ofReal (vQr * (C₆' * A)) := by
          gcongr
      _ = ENNReal.ofReal (2 ^ (d + 2) * (C₆' * A)) := by
          rw [← ENNReal.ofReal_inv_of_pos hvQ2r, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hne : (R / 2) ^ (d + 2) * vB ≠ 0 := hvQ2r.ne'
          calc ((R / 2) ^ (d + 2) * vB)⁻¹ * (vQr * (C₆' * A))
              = (((R / 2) ^ (d + 2) * vB)⁻¹ * ((R / 2) ^ (d + 2) * vB)) *
                  (2 ^ (d + 2) * (C₆' * A)) := by rw [hvQr2]; ring
            _ = 2 ^ (d + 2) * (C₆' * A) := by rw [inv_mul_cancel₀ hne, one_mul]
      _ ≤ ENNReal.ofReal (2 ^ (d + 2) * C₆' * CA * S ^ (2 + ε)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_left hAS (by positivity : (0 : ℝ) ≤ 2 ^ (d + 2) * C₆')
          calc 2 ^ (d + 2) * (C₆' * A) = 2 ^ (d + 2) * C₆' * A := by ring
            _ ≤ 2 ^ (d + 2) * C₆' * (CA * S ^ (2 + ε)) := this
            _ = 2 ^ (d + 2) * C₆' * CA * S ^ (2 + ε) := by ring
  have hY0 : 0 ≤ 2 ^ (d + 2) * C₆' * CA := by positivity
  have hroot := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / (2 + ε))
  rw [← ENNReal.rpow_mul, mul_one_div_cancel (by positivity), ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.mul_rpow hY0 (by positivity), ← Real.rpow_mul hS0, mul_one_div_cancel (by positivity),
    Real.rpow_one] at hroot
  have hYC : (2 ^ (d + 2) * C₆' * CA) ^ (1 / (2 + ε)) ≤ C := by
    calc (2 ^ (d + 2) * C₆' * CA) ^ (1 / (2 + ε)) ≤ C ^ (1 / (2 + ε)) :=
          Real.rpow_le_rpow hY0 (by rw [hCdef]; exact le_max_right _ _) (by positivity)
      _ ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC1
          (by rw [div_le_one (by linarith)]; linarith)
      _ = C := Real.rpow_one _
  calc spaceTimeMeanLpNorm (parabolicCylinder d (R / 2)) (ENNReal.ofReal (2 + ε)) g
      ≤ ENNReal.ofReal ((2 ^ (d + 2) * C₆' * CA) ^ (1 / (2 + ε)) * S) := hroot
    _ ≤ ENNReal.ofReal (C * S) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hYC hS0)
    _ = ENNReal.ofReal C * (spaceTimeMeanLpNorm (parabolicCylinder d R) 2 g +
          spaceTimeMeanLpNorm (parabolicCylinder d R) (ENNReal.ofReal (2 + ε)) f) := by
        rw [hNg_eq, hNf_eq, ← ENNReal.ofReal_add hnf0 hnfe0,
          ← ENNReal.ofReal_mul (by linarith)]

/-- **The local parabolic Gehring lemma** (Lemma C.4 on parabolic cylinders, with the
hypothesis on the truncated cylinders). For `L ≥ 1` there is `θ₀ > 0` such that for `1 ≤ q < 2`
and `K ≥ 1` there are `δ ∈ (0, 1)` and `C ≥ 0` with the following property. If `p > 2`, `R > 0`,
`g ∈ L²(ℝ^d × ℝ)`, `f ∈ L^p(Q_R)`, and
`‖g‖_{L̲²(D_r(z))} ≤ θ₀ ‖g‖_{L̲²(D_{Lr}(z))} + K (‖g‖_{L̲^q(D_{Lr}(z))} + ‖f‖_{L̲²(D_{Lr}(z))})`
whenever `z.2 ≤ 0` and `D_{Lr}(z) ⊆ Q_R`, then
`‖g‖_{L̲^{(2+δ)∧p}(Q_{R/2})} ≤ C (‖g‖_{L̲²(Q_R)} + ‖f‖_{L̲^{(2+δ)∧p}(Q_R)})`. -/
theorem localParabolicGehring {L : ℝ} (hL : 1 ≤ L) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ q K : ℝ, 1 ≤ q → q < 2 → 1 ≤ K →
      ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 ≤ C ∧ ∀ (p R : ℝ), 2 < p → 0 < R →
        ∀ f g : Vec d × ℝ → ℝ, Measurable f → Measurable g → MemLp g 2 volume →
        MemLp f (ENNReal.ofReal p) (volume.restrict (parabolicCylinder d R)) →
        IsTruncatedReverseHolder R θ₀ q K L f g →
        spaceTimeMeanLpNorm (parabolicCylinder d (R / 2)) (ENNReal.ofReal (min (2 + δ) p)) g ≤
          ENNReal.ofReal C * (spaceTimeMeanLpNorm (parabolicCylinder d R) 2 g +
            spaceTimeMeanLpNorm (parabolicCylinder d R) (ENNReal.ofReal (min (2 + δ) p)) f) := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (5 * L) (by norm_num : (1 : ℝ) < 2)
  exact ⟨1 / (2 * ((2 : ℝ) ^ (N * (d + 2)) * 2)), by positivity,
    fun q K hq1 hq2 hK => localParabolicGehring_core hL hN.le hq1 hq2 hK⟩

end QSH.LocalGehring
