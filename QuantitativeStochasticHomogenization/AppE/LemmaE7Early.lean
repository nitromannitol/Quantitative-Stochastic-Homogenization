import QuantitativeStochasticHomogenization.AppE.LemmaE7Tools

/-!
# Lemma E.7, step 1 for `t < cδ⁻²`: (E.24) and the right-hand side of (E.23)

Armstrong–Kuusi–Mourrat, Appendix E, proof of Lemma E.7 (AKM.txt 30521-30565).

* `Hyp`: the hypotheses of Lemma E.7 on `u` (with `R = 1/δ`, `1 ≤ Λ`, `δ ≤ 1/2`), and their first
  consequences: `u(0, ·) ∈ L²(B_{1/δ})`, `∫ u(0, ·) ≤ M`, `∫ u(0, ·)² ≤ M²|B_δ|⁻¹`, (E.26) on the
  balls `B_r`, `r < 1/δ`, at every time (`Hyp.slice_L1`) and (E.25) (`Hyp.slice_sq_le`);
* `Phi_early`: for almost every `τ ∈ (0, cδ⁻²)`, `c = (16C)⁻¹`,
  `∫ u(τ, ·)² C(τ + δ²)^{d-1} 1{|x|² ≤ C(τ + δ²)} ≤ K M² (τ + δ²)^{d/2-1}`: (E.24) (by (E.25) for
  `τ ≤ δ²`, by Lemma E.5 for `τ > δ²`) times the weight of (E.23);
* `spaceTime_early`: its integral in time, `≤ K M² (2/d)(t + δ²)^{d/2}`.
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH
namespace E7

open MaximumPrinciple

variable {d : ℕ} {Λ : ℝ}

/-- The hypotheses of Lemma E.7 (AKM.txt 30457-30470) on `u`, with `R = 1/δ`, together with
`1 ≤ Λ` and `δ ≤ 1/2`. -/
structure Hyp (Λ δ M : ℝ) (a : CoefficientField d Λ)
    (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)) : Prop where
  hΛ : 1 ≤ Λ
  hδ : 0 < δ
  hδ1 : δ ≤ 1 / 2
  solution : IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ici 0) u (fun _ => 0)
  h01 : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
    H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)
  supp : ∀ᵐ x : Vec d, x ∉ ball (0 : Vec d) δ → u.toFun (x, 0) = 0
  hM : 1 ≤ M
  bd : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
    0 ≤ u.toFun (x, 0) ∧ u.toFun (x, 0) ≤ M * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹

namespace Hyp

variable {δ M : ℝ} {a : CoefficientField d Λ}
  {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)} (h : Hyp Λ δ M a u)
include h

theorem R_pos : 0 < 1 / δ := one_div_pos.2 h.hδ

theorem lt_R : δ < 1 / δ := by
  have h1 := h.hδ
  have h2 := h.hδ1
  rw [lt_div_iff₀ h1]
  nlinarith

theorem compact_sub :
    {x : Vec d | euclideanSq x ≤ δ ^ 2} ⊆ ball (0 : Vec d) (1 / δ) := fun x hx => by
  rw [mem_ball_zero_iff h.R_pos]
  have h1 := h.lt_R
  have h2 := h.hδ
  exact lt_of_le_of_lt hx (by nlinarith)

theorem supp_K :
    ∀ᵐ x : Vec d, x ∉ {x : Vec d | euclideanSq x ≤ δ ^ 2} → u.toFun (x, 0) = 0 := by
  filter_upwards [h.supp] with x hx hxK
  refine hx fun hb => hxK ?_
  exact ((mem_ball_zero_iff h.hδ x).1 hb).le

theorem init_L2 :
    MemLp (fun x => u.toFun (x, 0)) 2 (volume.restrict (ball (0 : Vec d) (1 / δ))) :=
  memLp_init (Set.mem_Ici.2 le_rfl) u (isCompact_closedEuclidean h.hδ) h.compact_sub h.supp_K

theorem vol_eq : (volume (ball (0 : Vec d) δ)).toReal =
    δ ^ d * (volume (ball (0 : Vec d) 1)).toReal := by
  have h1 := E5.volume_ball_one_pos (d := d)
  have h2 := h.hδ
  rw [E5.volume_ball_zero_eq δ h.hδ, ENNReal.toReal_ofReal (by positivity)]

theorem V_pos : 0 < (volume (ball (0 : Vec d) δ)).toReal := by
  rw [h.vol_eq]
  have h1 := E5.volume_ball_one_pos (d := d)
  have h2 := h.hδ
  positivity

theorem init_int_le {p : ℕ} (hp : 0 < p) :
    ∫ x in ball (0 : Vec d) (1 / δ), |u.toFun (x, 0)| ^ p ≤
      (volume (ball (0 : Vec d) δ)).toReal *
        (M * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹) ^ p := by
  set V := (volume (ball (0 : Vec d) δ)).toReal with hV
  have hδm := measurableSet_ball_zero (d := d) δ
  have hsub : ball (0 : Vec d) δ ⊆ ball (0 : Vec d) (1 / δ) := fun x hx => by
    have := h.lt_R
    simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) (1 / δ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_ball_zero_lt_top _⟩
  have hgI : Integrable ((ball (0 : Vec d) δ).indicator (fun _ => (M * V⁻¹) ^ p))
      (volume.restrict (ball (0 : Vec d) (1 / δ))) := (integrable_const _).indicator hδm
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => pow_nonneg (abs_nonneg _) p)
    hgI ?_).trans ?_
  · filter_upwards [h.bd, ae_restrict_of_ae h.supp] with x hb hs
    by_cases hx : x ∈ ball (0 : Vec d) δ
    · rw [Set.indicator_of_mem hx, abs_of_nonneg hb.1]
      exact pow_le_pow_left₀ hb.1 hb.2 p
    · rw [Set.indicator_of_notMem hx, hs hx, abs_zero, zero_pow hp.ne']
  · rw [integral_indicator_const _ hδm, Measure.real, Measure.restrict_apply hδm,
      inter_eq_left.2 hsub, ← hV, smul_eq_mul]

/-- `∫_{B_{1/δ}} u(0, ·) ≤ M` (from (E.19)). -/
theorem init_L1 : ∫ x in ball (0 : Vec d) (1 / δ), |u.toFun (x, 0)| ≤ M := by
  have h1 := h.init_int_le one_pos
  simp only [pow_one] at h1
  have hV := h.V_pos
  refine h1.trans (le_of_eq ?_)
  calc (volume (ball (0 : Vec d) δ)).toReal * (M * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹)
      = M * ((volume (ball (0 : Vec d) δ)).toReal * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹) := by
        ring
    _ = M := by rw [mul_inv_cancel₀ hV.ne', mul_one]

/-- `∫_{B_{1/δ}} u(0, ·)² ≤ M²|B_δ|⁻¹` (from (E.19)). -/
theorem init_sq : ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, 0) ^ 2 ≤
    M ^ 2 / (δ ^ d * (volume (ball (0 : Vec d) 1)).toReal) := by
  have h1 := h.init_int_le two_pos
  simp only [sq_abs] at h1
  have hV := h.V_pos
  rw [← h.vol_eq]
  refine h1.trans (le_of_eq ?_)
  calc (volume (ball (0 : Vec d) δ)).toReal * (M * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹) ^ 2
      = M ^ 2 * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹ *
          ((volume (ball (0 : Vec d) δ)).toReal * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹) := by
        ring
    _ = _ := by rw [mul_inv_cancel₀ hV.ne', mul_one, div_eq_mul_inv]

/-- **(E.26) on `B_r`, at every time**: `u(s, ·) ≥ 0` (minimum principle) and
`∫_{B_r} |u(s, ·)| ≤ M` for `r < 1/δ` (AKM.txt 30580-30599). -/
theorem slice_L1 {s : ℝ} (hs : 0 ≤ s) {r : ℝ} (hr : 0 < r) (hrR : r < 1 / δ) :
    ∫ x in ball (0 : Vec d) r, |u.toFun (x, s)| ≤ M := by
  have hR := h.R_pos
  have hJ : Icc 0 s ⊆ Ici (0 : ℝ) := fun τ hτ => hτ.1
  have hw := isParabolicSolution_restrict subset_rfl hJ h.solution
  have hHJ : ∀ᵐ τ ∂(volume.restrict (Ioo 0 s)),
      H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h.h01
  have hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))), 0 ≤ u.toFun (x, 0) :=
    h.bd.mono fun x hx => hx.1
  have hpos := parabolic_minimum_principle h.hΛ a hR _ hw hHJ hinit ⟨hs, le_rfl⟩
  have hrsub : ball (0 : Vec d) r ⊆ ball (0 : Vec d) (1 / δ) := fun x hx => by
    simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith
  have hK := isCompact_closedEuclidean (d := d) hr
  have hKU : {x : Vec d | euclideanSq x ≤ r ^ 2} ⊆ ball (0 : Vec d) (1 / δ) := fun x hx => by
    rw [mem_ball_zero_iff hR]; exact lt_of_le_of_lt hx (by nlinarith)
  have hBK : ball (0 : Vec d) r ⊆ {x : Vec d | euclideanSq x ≤ r ^ 2} :=
    fun x hx => ((mem_ball_zero_iff hr x).1 hx).le
  have hut : MemLp (fun x => u.toFun (x, s)) 2 (volume.restrict (ball (0 : Vec d) r)) :=
    (u.sliceL2loc s hs _ hK hKU).mono_measure (Measure.restrict_mono hBK le_rfl)
  have hpos' := ae_restrict_of_ae_restrict_of_subset hrsub hpos
  have h1 := E26_ball h.hΛ a hR hw hHJ h.init_L2 ⟨hs, le_rfl⟩ hr hrR hut hpos'
  have h2 : ∫ x in ball (0 : Vec d) r, |u.toFun (x, s)| =
      ∫ x in ball (0 : Vec d) r, u.toFun (x, s) :=
    integral_congr_ae (hpos'.mono fun x hx => abs_of_nonneg hx)
  rw [h2]
  exact h1.trans h.init_L1

/-- **(E.25)** (AKM.txt 30543-30548): `∫_{B_{1/δ}} u(s, ·)² ≤ ∫_{B_{1/δ}} u(0, ·)²` when
`u(s, ·) ∈ L²(B_{1/δ})`; from `E25_ball` (Filled gap there, FORM forced by the library) on the
balls `B_r`, `r < 1/δ`. -/
theorem slice_sq_le {s : ℝ} (hs : 0 ≤ s)
    (hL : MemLp (fun x => u.toFun (x, s)) 2 (volume.restrict (ball (0 : Vec d) (1 / δ)))) :
    ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, s) ^ 2 ≤
      ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, 0) ^ 2 := by
  have hR := h.R_pos
  have hJ : Icc 0 s ⊆ Ici (0 : ℝ) := fun τ hτ => hτ.1
  have hw := isParabolicSolution_restrict subset_rfl hJ h.solution
  have hHJ : ∀ᵐ τ ∂(volume.restrict (Ioo 0 s)),
      H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ) :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h.h01
  refine setIntegral_ball_le_of_forall_lt hR hL.integrable_sq fun r hr hrR => ?_
  have hrsub : ball (0 : Vec d) r ⊆ ball (0 : Vec d) (1 / δ) := fun x hx => by
    simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith
  exact E25_ball h.hΛ a hR hw hHJ h.init_L2 ⟨hs, le_rfl⟩ hr hrR
    (hL.mono_measure (Measure.restrict_mono hrsub le_rfl))

end Hyp

/-! ### The weight of (E.23) on a slice -/

/-- `∫_{B_R} f² w(·, τ) ≤ C(τ + δ²)^{d-1} ∫_{B_ρ} f²` when `{|x|² ≤ C(τ + δ²)} ⊆ B_ρ ⊆ B_R`. -/
theorem Phi_le_ball {C δ τ ρ R : ℝ} (hC : 0 < C) (hσ : 0 < τ + δ ^ 2) (hρ : 0 < ρ)
    (hρC : C * (τ + δ ^ 2) < ρ ^ 2) (hρR : ball (0 : Vec d) ρ ⊆ ball (0 : Vec d) R)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) R))) :
    ∫ x in ball (0 : Vec d) R, f x ^ 2 * wE23 d C δ (x, τ) ≤
      C * (τ + δ ^ 2) ^ ((d : ℝ) - 1) * ∫ x in ball (0 : Vec d) ρ, f x ^ 2 := by
  set c := C * (τ + δ ^ 2) ^ ((d : ℝ) - 1) with hc
  have hc0 : 0 ≤ c := by
    have := Real.rpow_nonneg hσ.le ((d : ℝ) - 1)
    positivity
  have hρm := measurableSet_ball_zero (d := d) ρ
  have hI : Integrable ((ball (0 : Vec d) ρ).indicator fun x => c * f x ^ 2)
      (volume.restrict (ball (0 : Vec d) R)) := (hf.integrable_sq.const_mul c).indicator hρm
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (sq_nonneg _) (wE23_nonneg hC.le δ (show (x, τ) ∈ psiDom d δ from hσ))) hI
    (Eventually.of_forall fun x => ?_)).trans ?_
  · show f x ^ 2 * wE23 d C δ (x, τ) ≤ (ball (0 : Vec d) ρ).indicator (fun x => c * f x ^ 2) x
    by_cases hx : euclideanSq x ≤ C * (τ + δ ^ 2)
    · have hxρ : x ∈ ball (0 : Vec d) ρ := (mem_ball_zero_iff hρ x).2 (lt_of_le_of_lt hx hρC)
      rw [Set.indicator_of_mem hxρ]
      unfold wE23
      split_ifs with hx'
      · exact le_of_eq (by rw [hc]; ring)
      · exact absurd hx hx'
    · unfold wE23
      split_ifs with hx'
      · exact absurd hx' hx
      · rw [mul_zero]
        exact Set.indicator_nonneg (fun y _ => mul_nonneg hc0 (sq_nonneg _)) x
  · rw [integral_indicator hρm, Measure.restrict_restrict hρm, inter_eq_left.2 hρR,
      integral_const_mul]

/-- `∫_{B_R} f² w(·, τ) ≤ C(τ + δ²)^{d-1} ∫_{B_R} f²`. -/
theorem Phi_le_full {C δ τ R : ℝ} (hC : 0 < C) (hσ : 0 < τ + δ ^ 2) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) R))) :
    ∫ x in ball (0 : Vec d) R, f x ^ 2 * wE23 d C δ (x, τ) ≤
      C * (τ + δ ^ 2) ^ ((d : ℝ) - 1) * ∫ x in ball (0 : Vec d) R, f x ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (sq_nonneg _) (wE23_nonneg hC.le δ (show (x, τ) ∈ psiDom d δ from hσ)))
    (hf.integrable_sq.const_mul _) (Eventually.of_forall fun x => ?_)
  show f x ^ 2 * wE23 d C δ (x, τ) ≤ C * (τ + δ ^ 2) ^ ((d : ℝ) - 1) * f x ^ 2
  have hp : 0 ≤ (τ + δ ^ 2) ^ ((d : ℝ) - 1) := Real.rpow_nonneg hσ.le _
  unfold wE23
  split_ifs
  · exact le_of_eq (by ring)
  · rw [mul_zero]; positivity

/-! ### (E.24) times the weight of (E.23) -/

/-- **(E.24) and the weight of (E.23)** (AKM.txt 30521-30551): for `τ ∈ (0, (16C)⁻¹δ⁻²)` with
`u(τ, ·) ∈ L²`, `∫ u(τ, ·)² C(τ + δ²)^{d-1} 1{|x|² ≤ C(τ + δ²)} ≤ K M² (τ + δ²)^{d/2-1}`. For
`τ ≤ δ²` by (E.25) and (E.19); for `τ > δ²` by Lemma E.5 on `((τ - δ²)/2, τ] × B_{2ρ}`,
`ρ² = 2C(τ + δ²)`, and (E.26) (`m_t ≤ M`). -/
theorem Phi_early (hd : 0 < d) {C₁ : ℝ} (hC₁ : 0 < C₁) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (δ M : ℝ) (a : CoefficientField d Λ)
      (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)),
    Hyp Λ δ M a u → ∀ τ : ℝ, 0 < τ → τ < 1 / (16 * C₁ * δ ^ 2) →
    MemLp (fun x => u.toFun (x, τ)) 2 (volume.restrict (ball (0 : Vec d) (1 / δ))) →
    ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, τ) ^ 2 * wE23 d C₁ δ (x, τ) ≤
      K * M ^ 2 * (τ + δ ^ 2) ^ ((d : ℝ) / 2 - 1) := by
  obtain ⟨K₅, hK₅, hE5⟩ := E5_cyl (d := d) (Λ := Λ) (ε := 1 / (16 * C₁)) (by positivity)
  set ω := (volume (ball (0 : Vec d) 1)).toReal with hωdef
  have hω : 0 < ω := E5.volume_ball_one_pos
  have hQ : 0 < (2 * C₁) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : 0 < (2 : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨C₁ * 2 ^ ((d : ℝ) / 2) / ω + C₁ * K₅ / (2 * C₁) ^ ((d : ℝ) / 2), by positivity,
    fun δ M a u h τ hτ hτ₁ hL => ?_⟩
  have hδ := h.hδ
  have hR := h.R_pos
  set σ := τ + δ ^ 2 with hσdef
  have hσ : 0 < σ := by positivity
  have hM0 : 0 ≤ M := by linarith [h.hM]
  have hA : 0 ≤ σ ^ ((d : ℝ) / 2 - 1) := Real.rpow_nonneg hσ.le _
  have hP : 0 < σ ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hσ _
  have hX : 0 ≤ C₁ * 2 ^ ((d : ℝ) / 2) / ω := by positivity
  have hY : 0 ≤ C₁ * K₅ / (2 * C₁) ^ ((d : ℝ) / 2) := by positivity
  rcases le_or_gt τ (δ ^ 2) with hτδ | hτδ
  · -- `τ ≤ δ²`: (E.25) and (E.19)
    have h1 := Phi_le_full hC₁ hσ hL
    have h2' := h.slice_sq_le hτ.le hL
    have h3 := h.init_sq
    rw [← hωdef] at h3
    have hσd : σ ^ ((d : ℝ) / 2) ≤ 2 ^ ((d : ℝ) / 2) * δ ^ d := by
      calc σ ^ ((d : ℝ) / 2) ≤ (2 * δ ^ 2) ^ ((d : ℝ) / 2) :=
            Real.rpow_le_rpow hσ.le (by rw [hσdef]; linarith) (by positivity)
        _ = 2 ^ ((d : ℝ) / 2) * (δ ^ 2) ^ ((d : ℝ) / 2) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = _ := by rw [sq_rpow_half hδ.le]
    have hδd : 0 < δ ^ d := by positivity
    calc _ ≤ C₁ * σ ^ ((d : ℝ) - 1) * (M ^ 2 / (δ ^ d * ω)) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (h2'.trans h3) ?_)
          have := Real.rpow_nonneg hσ.le ((d : ℝ) - 1)
          positivity
      _ = C₁ * σ ^ ((d : ℝ) / 2 - 1) * M ^ 2 / ω * (σ ^ ((d : ℝ) / 2) / δ ^ d) := by
          rw [rpow_sub_one_eq hσ]; ring
      _ ≤ C₁ * σ ^ ((d : ℝ) / 2 - 1) * M ^ 2 / ω * 2 ^ ((d : ℝ) / 2) := by
          gcongr
          rw [div_le_iff₀ hδd]; exact hσd
      _ = C₁ * 2 ^ ((d : ℝ) / 2) / ω * M ^ 2 * σ ^ ((d : ℝ) / 2 - 1) := by ring
      _ ≤ _ := by gcongr; linarith
  · -- `δ² < τ < (16C)⁻¹δ⁻²`: Lemma E.5
    set ρ := Real.sqrt (2 * C₁ * σ) with hρdef
    have hρ2 : ρ ^ 2 = 2 * C₁ * σ := Real.sq_sqrt (by positivity)
    have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
    have hτ₁' : τ * (16 * C₁ * δ ^ 2) < 1 := by
      rwa [lt_div_iff₀ (by positivity)] at hτ₁
    have h4 : (2 * ρ) ^ 2 < (1 / δ) ^ 2 := by
      rw [mul_pow, hρ2, div_pow, one_pow, lt_div_iff₀ (by positivity)]
      have := mul_lt_mul_of_pos_left (show σ < 2 * τ by rw [hσdef]; linarith)
        (mul_pos hC₁ (pow_pos hδ 2))
      nlinarith
    have h2ρ : 2 * ρ < 1 / δ := by nlinarith
    have hεr : 1 / (16 * C₁) * (2 * ρ) ^ 2 ≤ τ := by
      have e : 1 / (16 * C₁) * (2 * ρ) ^ 2 = σ / 2 := by
        rw [mul_pow, hρ2, div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
        ring
      rw [e, hσdef]; linarith
    have hE := hE5 a (1 / δ) u h.solution ρ τ M hρ h2ρ.le hεr hM0 fun s hs =>
      h.slice_L1 hs (by positivity) h2ρ
    have hsub : ball (0 : Vec d) ρ ⊆ ball (0 : Vec d) (1 / δ) := fun x hx => by
      simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith
    have hloc := Phi_le_ball hC₁ hσ hρ (by rw [hρ2]; nlinarith [mul_pos hC₁ hσ]) hsub hL
    have hρd : ρ ^ d = (2 * C₁) ^ ((d : ℝ) / 2) * σ ^ ((d : ℝ) / 2) := by
      rw [hρdef, sqrt_pow_eq (by positivity), Real.mul_rpow (by positivity) hσ.le]
    have hP' := hP.ne'
    have hQ' := hQ.ne'
    calc _ ≤ C₁ * σ ^ ((d : ℝ) - 1) * (K₅ * M ^ 2 / ρ ^ d) := by
          refine hloc.trans (mul_le_mul_of_nonneg_left hE ?_)
          have := Real.rpow_nonneg hσ.le ((d : ℝ) - 1)
          positivity
      _ = C₁ * K₅ / (2 * C₁) ^ ((d : ℝ) / 2) * M ^ 2 * σ ^ ((d : ℝ) / 2 - 1) := by
          rw [hρd, rpow_sub_one_eq hσ]
          field_simp
      _ ≤ _ := by gcongr; linarith

/-! ### The right-hand side of (E.23) integrated in time -/

/-- `∫∫_{B_R × (s, t]} F ≤ ∫_{(s, t]} g` when `∫_{B_R} F(·, τ) ≤ g(τ)` for almost every `τ`
(Fubini). -/
theorem spaceTime_le {R s t : ℝ} {F : Vec d × ℝ → ℝ}
    (hF : IntegrableOn F (ball (0 : Vec d) R ×ˢ Ioc s t)) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc s t))
    (hb : ∀ᵐ τ ∂(volume.restrict (Ioc s t)), ∫ x in ball (0 : Vec d) R, F (x, τ) ≤ g τ) :
    ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, F z ≤ ∫ τ in Ioc s t, g τ := by
  have hF' : Integrable F (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc s t)) := hF
  rw [restrict_prod_eq] at hF'
  rw [restrict_prod_eq, integral_prod_symm _ hF']
  exact integral_mono_ae hF'.integral_prod_right hg hb

/-- **The right-hand side of (E.23) on `(0, t]`, `t < (16C)⁻¹δ⁻²`**: `≤ K M² (2/d)(t + δ²)^{d/2}`
(AKM.txt 30559-30564). -/
theorem spaceTime_early (hd : 0 < d) {C₁ K : ℝ} (hC₁ : 0 < C₁) (hK : 0 ≤ K) {δ M : ℝ}
    {a : CoefficientField d Λ} {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)}
    (h : Hyp Λ δ M a u)
    (hPhi : ∀ τ : ℝ, 0 < τ → τ < 1 / (16 * C₁ * δ ^ 2) →
      MemLp (fun x => u.toFun (x, τ)) 2 (volume.restrict (ball (0 : Vec d) (1 / δ))) →
      ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, τ) ^ 2 * wE23 d C₁ δ (x, τ) ≤
        K * M ^ 2 * (τ + δ ^ 2) ^ ((d : ℝ) / 2 - 1))
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1 / (16 * C₁ * δ ^ 2)) :
    ∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t, u.toFun z ^ 2 * wE23 d C₁ δ z ≤
      K * M ^ 2 * (2 / d * (t + δ ^ 2) ^ ((d : ℝ) / 2)) := by
  have hδ := h.hδ
  have hint := (integrableOn_E23_terms (α := 0) hC₁.le hδ h.R_pos le_rfl
    (fun τ hτ => le_of_lt hτ.1 : Ioc 0 t ⊆ Ici 0) u).1
  have hcont : ContinuousOn (fun τ : ℝ => K * M ^ 2 * (τ + δ ^ 2) ^ ((d : ℝ) / 2 - 1))
      (uIcc 0 t) := by
    refine continuousOn_const.mul ((continuous_id.add continuous_const).continuousOn.rpow_const
      fun τ hτ => Or.inl ?_)
    rw [uIcc_of_le ht.le] at hτ
    have h0 := hτ.1
    exact ne_of_gt (show (0 : ℝ) < τ + δ ^ 2 by nlinarith [pow_pos hδ 2])
  have hg : IntegrableOn (fun τ : ℝ => K * M ^ 2 * (τ + δ ^ 2) ^ ((d : ℝ) / 2 - 1)) (Ioc 0 t) :=
    (hcont.intervalIntegrable (μ := volume)).1
  refine (spaceTime_le hint hg ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h.h01] with τ hτ hH
    exact hPhi τ hτ.1 (lt_of_le_of_lt hτ.2 ht₁) hH.1
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_rpow_le hd hδ ht.le) (by positivity)

end E7
end QSH
