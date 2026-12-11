import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedFrameSteps

/-!
# Lemma 4.21 as printed: the assembly of Steps 2-6

Armstrong–Kuusi–Mourrat, Lemma 4.21, (4.91), pp. 155-161. This file assembles the steps of the
proof for one printed column (Steps 2-5: (4.94), (4.99) with the absorption of Step 3, (4.101) and
(4.102)) into the printed `ρ` of Step 5, and then Step 6.

* `eventually_tail_421`: the deterministic parts of (4.97) and (4.99) are `o(r^{−γ})` after the
  factor `r/S²` of (4.102), since `ε m ≥ d(1 + δ) > γ` ((4.86)).
* `osBound_const_421`: a positive constant is `O_s(c (log 2)^{−1/s})`.
* `printed_column_rho_le`: on the good event, the printed column `j` satisfies (4.102) with
  `ρ_j = K r^{−γ} (Z_j₊/(C S^{1−α}) + 1)`, `Z_j` the random variable of (4.94).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Deterministic tails -/

/-- `r^γ e^{−(r^ε)²/B} → 0` as `r → ∞`. -/
theorem tendsto_rpow_mul_exp_neg_sq_421 (γ : ℝ) {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    Tendsto (fun r : ℝ => r ^ γ * Real.exp (-(r ^ ε) ^ 2 / B)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (γ / ε) (1 / B)
    (by positivity)).comp (tendsto_rpow_atTop hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr0 : 0 < r := by linarith
    have hy : 1 ≤ r ^ ε := Real.one_le_rpow hr hε.le
    simp only [Function.comp]
    rw [← Real.rpow_mul hr0.le, show ε * (γ / ε) = γ by field_simp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hr0.le _)
    have h1 : 1 / B * r ^ ε ≤ (r ^ ε) ^ 2 / B := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hB.le
    rw [neg_div]
    linarith

/-- **The deterministic parts of (4.97) and (4.99) after the factor of (4.102)**: for
`S = r^{1+δ−ε}`, `T = r^{1+δ}`, `t = A S R e^{−(T/S)²/B}` (the tail of (4.97)) and
`E = C_e (S/T)^m S` (the last term of (4.99)), eventually `(r/S²)(t + E) ≤ r^{−γ}` and
`(t + E)/S ≤ 1`, when `γ < ε m`. -/
theorem eventually_tail_421 {δ ε γ : ℝ} (hε : 0 < ε) (hεδ : ε < δ) {m : ℕ} (hm : 1 ≤ m)
    (hγm : γ < ε * m) {A R B Ce : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R) (hB : 0 < B) (hCe : 0 ≤ Ce) :
    ∀ᶠ r : ℝ in atTop,
      r / (r ^ (1 + δ - ε)) ^ 2 * (A * r ^ (1 + δ - ε) * R *
          Real.exp (-(r ^ (1 + δ) / r ^ (1 + δ - ε)) ^ 2 / B) +
        Ce * (r ^ (1 + δ - ε) / r ^ (1 + δ)) ^ m * r ^ (1 + δ - ε)) ≤ r ^ (-γ) ∧
      (A * r ^ (1 + δ - ε) * R * Real.exp (-(r ^ (1 + δ) / r ^ (1 + δ - ε)) ^ 2 / B) +
        Ce * (r ^ (1 + δ - ε) / r ^ (1 + δ)) ^ m * r ^ (1 + δ - ε)) / r ^ (1 + δ - ε) ≤ 1 := by
  have hεm : 0 < ε * m - γ := by linarith
  have hεm' : 0 < ε * m := mul_pos hε (by exact_mod_cast hm)
  have f1 : Tendsto (fun r : ℝ => A * R * (r ^ γ * Real.exp (-(r ^ ε) ^ 2 / B)) +
      Ce * r ^ (-(ε * m - γ))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_sq_421 γ hε hB).const_mul (A * R)).add
      ((tendsto_rpow_neg_atTop hεm).const_mul Ce)
    simpa only [mul_zero, add_zero] using h
  have f2 : Tendsto (fun r : ℝ => A * R * (r ^ (0 : ℝ) * Real.exp (-(r ^ ε) ^ 2 / B)) +
      Ce * r ^ (-(ε * m))) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_sq_421 0 hε hB).const_mul (A * R)).add
      ((tendsto_rpow_neg_atTop hεm').const_mul Ce)
    simpa only [mul_zero, add_zero] using h
  filter_upwards [f1.eventually (Iic_mem_nhds one_pos), f2.eventually (Iic_mem_nhds one_pos),
    eventually_ge_atTop (1 : ℝ)] with r h1 h2 hr
  have hr0 : 0 < r := by linarith
  have hS0 : 0 < r ^ (1 + δ - ε) := Real.rpow_pos_of_pos hr0 _
  have hTS : r ^ (1 + δ) / r ^ (1 + δ - ε) = r ^ ε := by
    rw [← Real.rpow_sub hr0]; congr 1; ring
  have hST : (r ^ (1 + δ - ε) / r ^ (1 + δ)) ^ m = r ^ (-(ε * m)) := by
    rw [← Real.rpow_sub hr0, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1; ring
  have hrS : r ≤ r ^ (1 + δ - ε) := by
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ (1 + δ - ε) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  rw [hTS, hST]
  rw [Real.rpow_zero, one_mul] at h2
  set S := r ^ (1 + δ - ε) with hS
  set e := Real.exp (-(r ^ ε) ^ 2 / B) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hq0 : 0 ≤ r ^ (-(ε * m)) := Real.rpow_nonneg hr0.le _
  have hbr0 : 0 ≤ A * R * e + Ce * r ^ (-(ε * m)) := by positivity
  refine ⟨?_, ?_⟩
  · have e1 : r / S ^ 2 * (A * S * R * e + Ce * r ^ (-(ε * m)) * S) =
        r / S * (A * R * e + Ce * r ^ (-(ε * m))) := by field_simp
    rw [e1]
    have hrS1 : r / S ≤ 1 := (div_le_one hS0).2 hrS
    refine (mul_le_of_le_one_left hbr0 hrS1).trans ?_
    have hγ1 : r ^ (-γ) * r ^ γ = 1 := by
      rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
    have hγ2 : r ^ (-γ) * r ^ (-(ε * m - γ)) = r ^ (-(ε * m)) := by
      rw [← Real.rpow_add hr0]; congr 1; ring
    have e2 : A * R * e + Ce * r ^ (-(ε * m)) =
        r ^ (-γ) * (A * R * (r ^ γ * e) + Ce * r ^ (-(ε * m - γ))) := by
      rw [mul_add, ← hγ2]
      have : r ^ (-γ) * (A * R * (r ^ γ * e)) = A * R * e * (r ^ (-γ) * r ^ γ) := by ring
      rw [this, hγ1]
      ring
    rw [e2]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hr0.le _) h1
  · have e1 : (A * S * R * e + Ce * r ^ (-(ε * m)) * S) / S = A * R * e + Ce * r ^ (-(ε * m)) := by
      field_simp
    rw [e1]
    exact h2

/-- A positive constant is `O_s(c (log 2)^{−1/s})`. -/
theorem osBound_const_421 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    OsBound P (fun _ => c) s (c / Real.log 2 ^ s⁻¹) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨measurable_const, hs, by positivity, ?_⟩
  have key : Real.exp (((c / Real.log 2 ^ s⁻¹)⁻¹ * max c 0) ^ s) = 2 := by
    rw [max_eq_left hc.le, inv_div, div_mul_cancel₀ _ hc.ne', ← Real.rpow_mul hl.le,
      inv_mul_cancel₀ hs.ne', Real.rpow_one, Real.exp_log two_pos]
  simp only [key, lintegral_const, measure_univ, mul_one]
  simp

/-! ## One printed column -/

/-- **The printed column `j` on the good event** (Steps 2-5): if the objective of (4.94) at
`w_j − (v_j + c)` is at most `Z + t` (Step 2, `t` the tail of (4.97)), then (4.99) with the
absorption of Step 3, Step 4 and (4.102) give `u_j ∈ A₁` with
`‖√Φ_r ∇w_j − √Φ_r ∇u_j‖ ≤ K_ρ g (Z₊/(C_z S^{1−α}) + 1)`, under the deterministic conditions of
`column_rhs_le_421` with `E = K₀ C_III C₀ (S/T)^m S`. -/
theorem printed_column_rho_le {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {σ θ : ℝ} (hσ : 0 < σ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C cₑ K₁ K₀ G₁ G₂ : ℝ, 0 < C ∧ 0 < cₑ ∧ 0 ≤ K₁ ∧ 0 < K₀ ∧ 0 ≤ G₁ ∧ 0 ≤ G₂ ∧
    ∀ {P : Measure (CoefficientField d Λ)} (H : HomogenizationData P) (a : CoefficientField d Λ),
      J1Structure H a → ∀ {D : Mat d} {μ C₁ R₀ : ℝ},
      SublinearCorrectorFamily a D μ C₁ R₀ → 0 < μ →
      ∀ (Am : Mat d) (CIm δm CIIIm C20m σ₀m Xm : ℝ) (A1 : Mat d) (CI δ CIII C20 σ₀ θ1 X : ℝ)
      (r S T C₀ C₀' c Z t Cz Ct g p α Kρ : ℝ) (j : Fin d) (v : HarmonicA1 a)
      (w : LocalHarmonic a 0 T) (hr : 0 < r),
      Step3Event a m Am CIm δm CIIIm C20m σ₀m θ Xm → 0 ≤ CIm → 0 < δm → 0 ≤ CIIIm →
      0 ≤ C20m → σ ≤ σ₀m → Xm ≤ S →
      C * (1 + C20m) * K₁ * (1 + CIm) ^ 2 * Real.exp (-(T / S) ^ 2 / (2 * cₑ)) ≤
        volume.real (ball (0 : Vec d) 1) / 2 →
      Step3Event a 1 A1 CI δ CIII C20 σ₀ θ1 X → 0 ≤ CIII → X ≤ r → R₀ ≤ r →
      2 * r ≤ S → S ≤ T → 1 ≤ 2 * T → 0 ≤ C₀ → 0 ≤ C₀' → 0 ≤ C₁ →
      (d : ℝ) * 2 ^ (d + 1) * (C₁ * S ^ (-μ)) ≤ 1 / 2 →
      IsCoordinateMinimizer S σ θ C₀ j w →
      vectorRms volume (ball 0 T) v.grad ≤ C₀' →
      Real.sqrt (localizationObjective 0 T S σ θ
        (fun x => w.potential x - (v.potential x + c))) ≤ Z + t →
      0 ≤ t → 0 < Cz → 0 ≤ Ct → 0 ≤ g → 0 < p → p ≤ 1 → S ^ (1 - α) = S * p →
      r / S * p ≤ g → Real.exp (-(S / (2 * r))) * (T / r) ^ d ≤ Ct * g ^ 2 →
      r / S ^ 2 * (t + K₀ * CIIIm * C₀ * (S / T) ^ m * S) ≤ g →
      (t + K₀ * CIIIm * C₀ * (S / T) ^ m * S) / S ≤ 1 →
      (Cz + 1) * (Real.sqrt (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          volume.real (ball (0 : Vec d) 1) * G₁) * constant4101 d Λ CIII *
          Real.sqrt ((2 * C * (1 + C20m) + 1) / volume.real (ball (0 : Vec d) 1)) +
        Real.sqrt (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * volume.real (ball (0 : Vec d) 1) * G₂ *
          Ct) * (C₀ + C₀' + 64 * Real.sqrt Λ * Real.sqrt (2 ^ d) * ((d : ℝ) * 2 ^ (d + 2)) *
            (CIII + 1) * Real.sqrt ((2 * C * (1 + C20m) + 1) / volume.real (ball (0 : Vec d) 1)) *
              (2 + 2 * C₁))) ≤ Kρ →
      ∃ u : HarmonicA1 a,
        ‖heatTuple hr.ne' w.toPair.2 - heatTuple hr.ne' (u.ballGrad 0 T)‖ ≤
          Kρ * g * (max Z 0 / (Cz * S ^ (1 - α)) + 1) := by
  obtain ⟨C, cₑ, K₁, K₀, G₁, G₂, hC, hcₑ, hK₁, hK₀, hG₁, hG₂, hcol⟩ :=
    printed_column_on_event (d := d) hd hΛ hσ hθ hθ1 hm
  refine ⟨C, cₑ, K₁, K₀, G₁, G₂, hC, hcₑ, hK₁, hK₀, hG₁, hG₂, fun H a hJ D μ C₁ R₀ F hμ Am CIm δm
    CIIIm C20m σ₀m Xm A1 CI δ CIII C20 σ₀ θ1 X r S T C₀ C₀' c Z t Cz Ct g p α Kρ j v w hr hEm hCIm
    hδm hCIIIm hC20m hσm hXmS hexp hE hCIII hXr hRr h2rS hST hT1 hC₀ hC₀' hC₁ hsmall hmin hvT
    hobj ht hCz hCt hg hp hp1 hSa ha hb hc hc' hKρ => ?_⟩
  have hB₀ : 0 ≤ Z + t := (Real.sqrt_nonneg _).trans hobj
  obtain ⟨u, hu⟩ := hcol H a hJ F hμ Am CIm δm CIIIm C20m σ₀m Xm A1 CI δ CIII C20 σ₀ θ1 X r S T C₀
    C₀' c (Z + t) j v w hr hEm hCIm hδm hCIIIm hC20m hσm hXmS hexp hE hCIII hXr hRr h2rS hST hC₀
    hC₀' hC₁ hsmall hB₀ hmin hvT hobj
  have hS : 0 < S := by linarith
  have hT : 0 < T := hS.trans_le hST
  have hvol : 0 ≤ volume.real (ball (0 : Vec d) 1) := measureReal_nonneg
  have hKc : 0 ≤ (2 * C * (1 + C20m) + 1) / volume.real (ball (0 : Vec d) 1) := by positivity
  have hE0 : 0 ≤ K₀ * CIIIm * C₀ * (S / T) ^ m * S := by positivity
  have hZb : Real.sqrt ((2 * C * (1 + C20m) + 1) / volume.real (ball (0 : Vec d) 1) *
      ((Z + t) ^ 2 + (K₀ * CIIIm * C₀) ^ 2 * (S / T) ^ (2 * m) * S ^ 2)) ≤
      Real.sqrt ((2 * C * (1 + C20m) + 1) / volume.real (ball (0 : Vec d) 1)) *
        ((Z + t) + K₀ * CIIIm * C₀ * (S / T) ^ m * S) := by
    have e : (K₀ * CIIIm * C₀) ^ 2 * (S / T) ^ (2 * m) * S ^ 2 =
        (K₀ * CIIIm * C₀ * (S / T) ^ m * S) ^ 2 := by ring
    rw [e, Real.sqrt_mul hKc]
    exact mul_le_mul_of_nonneg_left (sqrt_sq_add_sq_le_421 hB₀ hE0) (Real.sqrt_nonneg _)
  have hK4 : 0 ≤ constant4101 d Λ CIII := by unfold constant4101; positivity
  have hcol' := column_rhs_le_421 (d := d) (c₁ := 2 * (4 * Real.pi) ^ (-(d : ℝ) / 2))
    (vol := volume.real (ball (0 : Vec d) 1)) (K₄ := constant4101 d Λ CIII)
    (k₆ := 64 * Real.sqrt Λ * Real.sqrt (2 ^ d)) (L := (d : ℝ) * 2 ^ (d + 2)) (μ := μ)
    (Z := Z) (B₀ := Z + t) (by positivity) hvol hG₁ hG₂ hK4 hCt hCIII hC₁ hC₀ hC₀'
    (by positivity) (by positivity) hCz hr (by linarith) hT1 hST hμ hg hp hp1 hSa ha hb hc hc'
    (by linarith [le_max_left Z 0]) (Real.sqrt_nonneg _) hZb
  refine ⟨u, hu.trans (hcol'.trans ?_)⟩
  have hW : 0 ≤ max Z 0 / (Cz * S ^ (1 - α)) + 1 := by
    have : 0 ≤ S ^ (1 - α) := Real.rpow_nonneg hS.le _
    have : 0 ≤ max Z 0 := le_max_right _ _
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKρ hg) hW

/-! ## The printed `v_j` -/

theorem euclideanNorm_unitVector_421 (j : Fin d) : euclideanNorm (unitVector j : Vec d) = 1 := by
  have : euclideanSq (unitVector j : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  unfold euclideanNorm
  rw [this, Real.sqrt_one]

/-- **(4.87) for the printed `v_j`**: for the maximizer `v'_j` of `J₁(·, Φ_{0,S}, 0, (2Λ)⁻¹ ā e_j)`
on the event where `J₁` at `Φ_{0,S}` is `ε`-close to `ā`, the Gaussian averages of
Proposition 3.21 hold at `Φ_{0,S}` and (3.86) holds on `B_ρ`, `ρ ≥ S`, the gradient of
`v_j = 2Λ v'_j` satisfies `‖∇v_j‖_{L̲²(B_ρ)} ≤ 4Λ(2Λ)^{1/2}(2d(1 + C₃²))^{1/2}` for `ρ ≥ S`. -/
theorem IsJ1Maximizer.vectorRms_smul_grad_le {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {H : HomogenizationData P} {a : CoefficientField d Λ} {S : ℝ} (hS0 : 0 < S)
    (hJ : J1Structure H a) (hΨ : J1Mask H a (heatKernel 0 S))
    (hA : HomogenizedMatrixBounds H.homogenized Λ) (hΛ : 1 ≤ Λ) {ε ε' C₃ : ℝ}
    (hε : ε ≤ 1 / (4 * Λ))
    (hJε : ∀ p q : Vec d, |J1Heat a 0 S p q - homogenizedJ1 H.homogenized p q| ≤
      ε * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2))
    (hε' : ε' ≤ 1 / 4) (hG : GaussianAverageBounds a H.homogenized (correctedField H a) 0 S ε')
    (h386 : ∀ ρ : ℝ, S ≤ ρ → ∀ i : Fin d,
      IntegrableOn (fun x => euclideanSq ((H.corrector (unitVector i)).grad a x)) (ball 0 ρ) ∧
      ⨍ x in ball 0 ρ, euclideanSq ((H.corrector (unitVector i)).grad a x) ≤ C₃ ^ 2)
    {j : Fin d} {v : HarmonicA1 a}
    (hv : IsJ1Maximizer a (heatKernel 0 S) 0 ((2 * Λ)⁻¹ • H.homogenized.mulVec (unitVector j)) v)
    {ρ : ℝ} (hρ : S ≤ ρ) :
    vectorRms volume (ball 0 ρ) (v.smul (2 * Λ)).grad ≤
      4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) := by
  have hΛ0 : 0 < Λ := by linarith
  have hκ0 : 0 < (2 * Λ)⁻¹ := by positivity
  have hq'2 : euclideanNorm ((2 * Λ)⁻¹ • H.homogenized.mulVec (unitVector j)) ≤ 1 / 2 := by
    rw [euclideanNorm_smul, abs_of_pos hκ0]
    have h := euclideanNorm_mulVec_le_mul_of_bounds hΛ0.le H.symmetric hA (unitVector j)
    rw [euclideanNorm_unitVector_421, mul_one] at h
    calc (2 * Λ)⁻¹ * euclideanNorm (H.homogenized.mulVec (unitVector j)) ≤ (2 * Λ)⁻¹ * Λ :=
          mul_le_mul_of_nonneg_left h hκ0.le
      _ = 1 / 2 := by field_simp
  obtain ⟨ξ, hξ, hξle⟩ := hv.exists_slope_le hS0 hJ hΨ hA hΛ hε hJε hε' hG
  have hucf : (v.smul (2 * Λ)).grad =ᵐ[volume] correctedField H a ((2 * Λ) • ξ) := by
    filter_upwards [hξ] with x hx
    rw [HarmonicA1.smul_grad, hx, correctedField_smul_l417]
  have hM : euclideanNorm ((2 * Λ) • ξ) ≤ 4 * Λ * Real.sqrt (2 * Λ) := by
    rw [euclideanNorm_smul, abs_of_pos (by positivity)]
    have hs2' : Real.sqrt 2 * euclideanNorm ((2 * Λ)⁻¹ • H.homogenized.mulVec (unitVector j)) ≤
        1 := by
      have h2 : Real.sqrt 2 ≤ 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num)
      nlinarith [euclideanNorm_nonneg ((2 * Λ)⁻¹ • H.homogenized.mulVec (unitVector j)),
        Real.sqrt_nonneg 2]
    calc 2 * Λ * euclideanNorm ξ
        ≤ 2 * Λ * ((Real.sqrt 2 * euclideanNorm ((2 * Λ)⁻¹ • H.homogenized.mulVec (unitVector j))
            + 1) * Real.sqrt (2 * Λ)) := mul_le_mul_of_nonneg_left hξle (by positivity)
      _ ≤ 2 * Λ * (2 * Real.sqrt (2 * Λ)) := by
          gcongr
          linarith
      _ = 4 * Λ * Real.sqrt (2 * Λ) := by ring
  have hρ0 : 0 < ρ := hS0.trans_le hρ
  have h := vectorRms_le_of_ae_eq_correctedField hρ0 hucf (fun i => (h386 ρ hρ i).1)
    (fun i => (h386 ρ hρ i).2)
  exact h.trans (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _))

/-- **The printed column `j` on the good event** (Steps 2-5 with the printed `v_j`): for the
maximizer `v'_j` of Step 2 and the constant `c` of (4.96), on the event of (4.94) (the bound
`I[w_j − (v_j + c)]^{1/2} ≤ Z + t`, `t` the tail of (4.97)) and of Step 3, the column `j` of the
localized basis satisfies (4.102) with the printed `ρ_j = K_ρ g (Z₊/(C_z S^{1−α}) + 1)`. -/
theorem printed_column_on_good_event {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {σ θ : ℝ} (hσ : 0 < σ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C cₑ K₁ K₀ G₁ G₂ : ℝ, 0 < C ∧ 0 < cₑ ∧ 0 ≤ K₁ ∧ 0 < K₀ ∧ 0 ≤ G₁ ∧ 0 ≤ G₂ ∧
    ∀ {P : Measure (CoefficientField d Λ)} (H : HomogenizationData P) (a : CoefficientField d Λ),
      J1Structure H a → HomogenizedMatrixBounds H.homogenized Λ → ∀ {D : Mat d} {μ C₁ R₀ : ℝ},
      SublinearCorrectorFamily a D μ C₁ R₀ → 0 < μ →
      ∀ (Am : Mat d) (CIm δm CIIIm C20m σ₀m Xm : ℝ) (A1 : Mat d) (CI δ CIII C20 σ₀ θ1 X : ℝ)
      (r S T C₀ Z Cz ε ε' C₃ Ct g p α Kρ : ℝ) (j : Fin d) (v : HarmonicA1 a)
      (w : LocalHarmonic a 0 T) (hr : 0 < r),
      J1Mask H a (heatKernel 0 S) →
      IsJ1Maximizer a (heatKernel 0 S) 0 ((2 * Λ)⁻¹ • H.homogenized.mulVec (unitVector j)) v →
      ε ≤ 1 / (4 * Λ) →
      (∀ p q : Vec d, |J1Heat a 0 S p q - homogenizedJ1 H.homogenized p q| ≤
        ε * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2)) →
      ε' ≤ 1 / 4 → GaussianAverageBounds a H.homogenized (correctedField H a) 0 S ε' →
      (∀ ρ : ℝ, S ≤ ρ → ∀ i : Fin d,
        IntegrableOn (fun x => euclideanSq ((H.corrector (unitVector i)).grad a x)) (ball 0 ρ) ∧
        ⨍ x in ball 0 ρ, euclideanSq ((H.corrector (unitVector i)).grad a x) ≤ C₃ ^ 2) →
      (∀ c : ℝ, (⨍ x in ball 0 (S / θ), heatSmooth ((σ * S) ^ 2)
          (fun x => (v.smul (2 * Λ)).potential x - dot (unitVector j) x + c) x = 0) →
        Real.sqrt (localizationObjective 0 T S σ θ
          (fun x => w.potential x - ((v.smul (2 * Λ)).potential x + c))) ≤
          Z + Cz * S * (4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) + 1) *
            Real.exp (-(T / S) ^ 2 / Cz)) →
      4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) ≤ C₀ →
      IsCoordinateMinimizer S σ θ C₀ j w →
      Step3Event a m Am CIm δm CIIIm C20m σ₀m θ Xm → 0 ≤ CIm → 0 < δm → 0 ≤ CIIIm →
      0 ≤ C20m → σ ≤ σ₀m → Xm ≤ S →
      C * (1 + C20m) * K₁ * (1 + CIm) ^ 2 * Real.exp (-(T / S) ^ 2 / (2 * cₑ)) ≤
        volume.real (ball (0 : Vec d) 1) / 2 →
      Step3Event a 1 A1 CI δ CIII C20 σ₀ θ1 X → 0 ≤ CIII → X ≤ r → R₀ ≤ r →
      2 * r ≤ S → S ≤ T → 1 ≤ 2 * T → 0 ≤ C₁ →
      (d : ℝ) * 2 ^ (d + 1) * (C₁ * S ^ (-μ)) ≤ 1 / 2 →
      0 < Cz → 0 ≤ Ct → 0 ≤ g → 0 < p → p ≤ 1 → S ^ (1 - α) = S * p →
      r / S * p ≤ g → Real.exp (-(S / (2 * r))) * (T / r) ^ d ≤ Ct * g ^ 2 →
      r / S ^ 2 * (Cz * S * (4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) + 1) *
          Real.exp (-(T / S) ^ 2 / Cz) + K₀ * CIIIm * C₀ * (S / T) ^ m * S) ≤ g →
      (Cz * S * (4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) + 1) *
          Real.exp (-(T / S) ^ 2 / Cz) + K₀ * CIIIm * C₀ * (S / T) ^ m * S) / S ≤ 1 →
      (Cz + 1) * (Real.sqrt (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          volume.real (ball (0 : Vec d) 1) * G₁) * constant4101 d Λ CIII *
          Real.sqrt ((2 * C * (1 + C20m) + 1) / volume.real (ball (0 : Vec d) 1)) +
        Real.sqrt (2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) * volume.real (ball (0 : Vec d) 1) * G₂ *
          Ct) * (C₀ + C₀ + 64 * Real.sqrt Λ * Real.sqrt (2 ^ d) * ((d : ℝ) * 2 ^ (d + 2)) *
            (CIII + 1) * Real.sqrt ((2 * C * (1 + C20m) + 1) / volume.real (ball (0 : Vec d) 1)) *
              (2 + 2 * C₁))) ≤ Kρ →
      ∃ u : HarmonicA1 a,
        ‖heatTuple hr.ne' w.toPair.2 - heatTuple hr.ne' (u.ballGrad 0 T)‖ ≤
          Kρ * g * (max Z 0 / (Cz * S ^ (1 - α)) + 1) := by
  obtain ⟨C, cₑ, K₁, K₀, G₁, G₂, hC, hcₑ, hK₁, hK₀, hG₁, hG₂, hcol⟩ :=
    printed_column_rho_le (d := d) hd hΛ hσ hθ hθ1 hm
  refine ⟨C, cₑ, K₁, K₀, G₁, G₂, hC, hcₑ, hK₁, hK₀, hG₁, hG₂, fun H a hJ hA D μ C₁ R₀ F hμ Am
    CIm δm CIIIm C20m σ₀m Xm A1 CI δ CIII C20 σ₀ θ1 X r S T C₀ Z Cz ε ε' C₃ Ct g p α Kρ j v w hr
    hΨ hv hε hJε hε' hG h386 hev hRC₀ hmin hEm hCIm hδm hCIIIm hC20m hσm hXmS hexp hE hCIII hXr
    hRr h2rS hST hT1 hC₁ hsmall hCz hCt hg hp hp1 hSa ha hb hc hc' hKρ => ?_⟩
  have hS : 0 < S := by linarith
  have hθS : 0 < S / θ := div_pos hS hθ
  obtain ⟨c, hc0⟩ := (v.smul (2 * Λ)).exists_normalization j (t := (σ * S) ^ 2)
    (by positivity) hθS
  have hobj := hev c hc0
  have hvT := hv.vectorRms_smul_grad_le hS hJ hΨ hA hΛ hε hJε hε' hG h386 hST
  have hR0 : 0 ≤ 4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) := by positivity
  have ht : 0 ≤ Cz * S * (4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) + 1) *
      Real.exp (-(T / S) ^ 2 / Cz) := by positivity
  exact hcol H a hJ F hμ Am CIm δm CIIIm C20m σ₀m Xm A1 CI δ CIII C20 σ₀ θ1 X r S T C₀ C₀ c Z
    (Cz * S * (4 * Λ * Real.sqrt (2 * Λ) * Real.sqrt (2 * d * (1 + C₃ ^ 2)) + 1) *
      Real.exp (-(T / S) ^ 2 / Cz)) Cz Ct g p α Kρ j (v.smul (2 * Λ)) w hr hEm hCIm hδm hCIIIm
    hC20m hσm hXmS hexp hE hCIII
    hXr hRr h2rS hST hT1 (hR0.trans hRC₀) (hR0.trans hRC₀) hC₁ hsmall hmin (hvT.trans hRC₀) hobj
    ht hCz hCt hg hp hp1 hSa ha hb hc hc' hKρ

end QSH
