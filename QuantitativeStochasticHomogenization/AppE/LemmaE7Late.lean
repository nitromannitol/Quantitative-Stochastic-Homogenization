import QuantitativeStochasticHomogenization.AppE.LemmaE7Early

/-!
# Lemma E.7, step 1: (E.22) for almost every `t`

Armstrong–Kuusi–Mourrat, Appendix E, proof of Lemma E.7 (AKM.txt 30484-30579).

* `E22_early`: (E.22) for almost every `t ∈ (0, cδ⁻²)`, integrating (E.23) (AKM.txt 30559-30565);
* `late_int`, `late_step`: (E.22) for almost every `t ⩾ cδ⁻²` (erratum E7-1, see `late_step`);
* `E22_ae`: (E.22) for almost every `t ∈ (0, t₂)`, every `t₂`.
-/

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

noncomputable section

namespace QSH
namespace E7

open MaximumPrinciple

variable {d : ℕ} {Λ : ℝ}

/-- **(E.22) for `t < (16C)⁻¹δ⁻²`** (AKM.txt 30559-30565): (E.23) integrated on `(0, t)`
(`E23_zero`), with the initial term `∫ (u ψ)(0)² ≤ C M² δ^d` and the bound
`spaceTime_early` of the right-hand side. -/
theorem E22_early (hd : 0 < d) {α : ℝ} (hα : 0 < α) {C₁ Ke K₁ : ℝ} (hC₁ : 0 < C₁)
    (hKe : 0 ≤ Ke) {δ M : ℝ} {a : CoefficientField d Λ}
    {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)} (h : Hyp Λ δ M a u)
    (hPhi : ∀ τ : ℝ, 0 < τ → τ < 1 / (16 * C₁ * δ ^ 2) →
      MemLp (fun x => u.toFun (x, τ)) 2 (volume.restrict (ball (0 : Vec d) (1 / δ))) →
      ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, τ) ^ 2 * wE23 d C₁ δ (x, τ) ≤
        Ke * M ^ 2 * (τ + δ ^ 2) ^ ((d : ℝ) / 2 - 1))
    (hK : Real.exp (α / 2) / (volume (ball (0 : Vec d) 1)).toReal / 2 + Ke * (2 / d) ≤ K₁)
    {t : ℝ} (ht : 0 < t) (ht₁ : t < 1 / (16 * C₁ * δ ^ 2))
    (hineq :
      (1 / 2) * (∫ x in ball (0 : Vec d) (1 / δ), (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2) -
        (1 / 2) * (∫ x in ball (0 : Vec d) (1 / δ), (u.toFun (x, 0) * psiW d α δ (x, 0)) ^ 2) +
        epsE7 Λ α * (∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t,
          euclideanSq (u.grad z) * psiW d α δ z ^ 2) ≤
      ∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t, u.toFun z ^ 2 * wE23 d C₁ δ z) :
    (1 / 2) * (∫ x in ball (0 : Vec d) (1 / δ), (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2) +
        epsE7 Λ α * (∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t,
          euclideanSq (u.grad z) * psiW d α δ z ^ 2) ≤
      K₁ * M ^ 2 * (t + δ ^ 2) ^ ((d : ℝ) / 2) := by
  have hδ := h.hδ
  have hω := E5.volume_ball_one_pos (d := d)
  have hP : δ ^ d ≤ (t + δ ^ 2) ^ ((d : ℝ) / 2) := by
    rw [← sq_rpow_half hδ.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hinit := init_weighted_le (d := d) hα hδ h.lt_R.le h.supp h.bd
  have hS := spaceTime_early hd hC₁ hKe h hPhi ht ht₁
  have h1 : Real.exp (α / 2) / (volume (ball (0 : Vec d) 1)).toReal * M ^ 2 * δ ^ d ≤
      Real.exp (α / 2) / (volume (ball (0 : Vec d) 1)).toReal * M ^ 2 *
        (t + δ ^ 2) ^ ((d : ℝ) / 2) := by gcongr
  have h2 := mul_le_mul_of_nonneg_right hK
    (by positivity : (0 : ℝ) ≤ M ^ 2 * (t + δ ^ 2) ^ ((d : ℝ) / 2))
  nlinarith

/-- **The right-hand side of (E.23) on `(s, t]` with exponential decay** of
`∫ u(τ, ·)² ≤ e^{-κ(τ-s)} Y`: with `1 ≤ Aκ(s + δ²)`, `(τ + δ²)^{d-1} e^{-κ(τ-s)} ≤
(s + δ²)^{d-1} ((1 + A) 2d)^{d-1} e^{-κ(τ-s)/2}`, integrated in time. -/
theorem late_int (hd : 0 < d) {C₁ δ κ A s t Y R : ℝ} (hC₁ : 0 < C₁) (hδ : 0 < δ) (hκ : 0 < κ)
    (hA : 0 ≤ A) (hs : 0 ≤ s) (hst : s ≤ t) (hκA : 1 ≤ A * κ * (s + δ ^ 2)) (hY : 0 ≤ Y)
    (hR : 0 < R) {I : Set ℝ} (hI : Ioc s t ⊆ I) (u : PDE.ParH1Function (ball (0 : Vec d) R) I)
    (hb : ∀ᵐ τ ∂(volume.restrict (Ioc s t)),
      MemLp (fun x => u.toFun (x, τ)) 2 (volume.restrict (ball (0 : Vec d) R)) ∧
        ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) ^ 2 ≤ Real.exp (-(κ * (τ - s))) * Y) :
    ∫ z in ball (0 : Vec d) R ×ˢ Ioc s t, u.toFun z ^ 2 * wE23 d C₁ δ z ≤
      C₁ * ((1 + A) * (2 * d)) ^ (d - 1) * (s + δ ^ 2) ^ (d - 1) * Y * (2 / κ) := by
  have hnd : d - 1 ≤ d := Nat.sub_le d 1
  have hσs : 0 < s + δ ^ 2 := by positivity
  have hc0 : 0 ≤ C₁ * ((1 + A) * (2 * d)) ^ (d - 1) * (s + δ ^ 2) ^ (d - 1) * Y := by positivity
  have hint := (integrableOn_E23_terms (α := 0) hC₁.le hδ hR hs hI u).1
  have hcont : Continuous (fun τ : ℝ => C₁ * ((1 + A) * (2 * d)) ^ (d - 1) *
      (s + δ ^ 2) ^ (d - 1) * Y * Real.exp (-(κ / 2 * (τ - s)))) := by fun_prop
  have hg := (hcont.intervalIntegrable (μ := volume) s t).1
  refine (spaceTime_le hint hg ?_).trans ?_
  · filter_upwards [hb, ae_restrict_mem measurableSet_Ioc] with τ hτ hτI
    obtain ⟨hL, hdec⟩ := hτ
    have hτs : 0 ≤ τ - s := by linarith [hτI.1]
    have hσ : 0 < τ + δ ^ 2 := by nlinarith [pow_pos hδ 2]
    have hx0 : 0 ≤ κ * (τ - s) := mul_nonneg hκ.le hτs
    have h1 : τ - s ≤ A * (s + δ ^ 2) * (κ * (τ - s)) := by
      calc τ - s = (τ - s) * 1 := by ring
        _ ≤ (τ - s) * (A * κ * (s + δ ^ 2)) := mul_le_mul_of_nonneg_left hκA hτs
        _ = A * (s + δ ^ 2) * (κ * (τ - s)) := by ring
    have hσle : τ + δ ^ 2 ≤ (s + δ ^ 2) * ((1 + A) * (1 + κ * (τ - s))) := by
      nlinarith [mul_nonneg hA hσs.le, mul_nonneg hx0 hσs.le]
    have hpow : (τ + δ ^ 2) ^ ((d : ℝ) - 1) ≤ (s + δ ^ 2) ^ (d - 1) *
        ((1 + A) ^ (d - 1) * ((2 * d) ^ (d - 1) * Real.exp (κ * (τ - s) / 2))) := by
      rw [show (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hd), Nat.cast_one], Real.rpow_natCast]
      calc (τ + δ ^ 2) ^ (d - 1) ≤ ((s + δ ^ 2) * ((1 + A) * (1 + κ * (τ - s)))) ^ (d - 1) :=
            pow_le_pow_left₀ hσ.le hσle _
        _ = (s + δ ^ 2) ^ (d - 1) * ((1 + A) ^ (d - 1) * (1 + κ * (τ - s)) ^ (d - 1)) := by
            rw [mul_pow, mul_pow]
        _ ≤ _ := by gcongr; exact one_add_pow_le_exp hd hnd hx0
    have he : Real.exp (κ * (τ - s) / 2) * Real.exp (-(κ * (τ - s))) =
        Real.exp (-(κ / 2 * (τ - s))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hI0 : 0 ≤ ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) ^ 2 :=
      integral_nonneg fun x => sq_nonneg _
    calc ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) ^ 2 * wE23 d C₁ δ (x, τ)
        ≤ C₁ * (τ + δ ^ 2) ^ ((d : ℝ) - 1) * ∫ x in ball (0 : Vec d) R, u.toFun (x, τ) ^ 2 :=
          Phi_le_full hC₁ hσ hL
      _ ≤ C₁ * ((s + δ ^ 2) ^ (d - 1) *
            ((1 + A) ^ (d - 1) * ((2 * d) ^ (d - 1) * Real.exp (κ * (τ - s) / 2)))) *
            (Real.exp (-(κ * (τ - s))) * Y) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₁.le) hdec hI0 (by positivity)
      _ = C₁ * ((1 + A) * (2 * d)) ^ (d - 1) * (s + δ ^ 2) ^ (d - 1) * Y *
            (Real.exp (κ * (τ - s) / 2) * Real.exp (-(κ * (τ - s)))) := by
          rw [mul_pow (1 + A) (2 * (d : ℝ))]; ring
      _ = _ := by rw [he]
  · rw [integral_const_mul]
    calc C₁ * ((1 + A) * (2 * d)) ^ (d - 1) * (s + δ ^ 2) ^ (d - 1) * Y *
          ∫ τ in Ioc s t, Real.exp (-(κ / 2 * (τ - s)))
        ≤ C₁ * ((1 + A) * (2 * d)) ^ (d - 1) * (s + δ ^ 2) ^ (d - 1) * Y * (1 / (κ / 2)) :=
          mul_le_mul_of_nonneg_left (integral_exp_le (by positivity) hst) hc0
      _ = _ := by rw [one_div_div]

/-- `(∫_{B_R} f²) (s + δ²)^d ≤ ∫_{B_R} (f ψ(s, ·))²`. -/
theorem sq_le_weighted {α δ R s : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ) (hR : 0 < R) (hs : 0 ≤ s)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) R))) :
    (∫ x in ball (0 : Vec d) R, f x ^ 2) * (s + δ ^ 2) ^ (d : ℝ) ≤
      ∫ x in ball (0 : Vec d) R, (f x * psiW d α δ (x, s)) ^ 2 := by
  obtain ⟨Mp, hMp⟩ := psiW_bound (d := d) (α := α) hδ hR s
  have hdom : ∀ x : Vec d, (x, s) ∈ psiDom d δ := fun x => by
    show 0 < s + δ ^ 2; positivity
  have hwc : Continuous fun x : Vec d => psiW d α δ (x, s) :=
    (psiW_contDiffOn α δ).continuousOn.comp_continuous (continuous_id.prodMk continuous_const) hdom
  have hBm := measurableSet_ball_zero (d := d) R
  have hI : IntegrableOn (fun x => (f x * psiW d α δ (x, s)) ^ 2) (ball (0 : Vec d) R) := by
    have h0 : IntegrableOn (fun x => psiW d α δ (x, s) ^ 2 * f x ^ 2) (ball (0 : Vec d) R) :=
      hf.integrable_sq.bdd_mul (c := Mp ^ 2) (hwc.pow 2).aestronglyMeasurable
        ((ae_restrict_mem hBm).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hMp (x, s) ⟨hx, hs, le_rfl⟩) 2)
    exact h0.congr_fun (fun x _ => (mul_comm _ _).trans (mul_pow _ _ _).symm) hBm
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)) hI
    (Eventually.of_forall fun x => ?_)
  show f x ^ 2 * (s + δ ^ 2) ^ (d : ℝ) ≤ (f x * psiW d α δ (x, s)) ^ 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (psiW_sq_ge hα (hdom x)) (sq_nonneg _)

/-- ROUTE DEVIATION (erratum E7-1): **(E.22) for `t ⩾ s`, `s ∈ ((32C)⁻¹δ⁻², (16C)⁻¹δ⁻²)`**. The
printed bound `∫ u(t)² ≤ C e^{-c'δ²t} δ^{-d}` from (E.25) (AKM.txt 30573-30579) does not give
(E.22); instead `∫ u(s, ·)² (s + δ²)^{d/2} ≤ 2K₁M²` from (E.22) at `s` (`ψ(s)² ≥ (s + δ²)^d`), the
decay `∫ u(τ, ·)² ≤ e^{-δ²(τ-s)/64} ∫ u(s, ·)²` (Poincaré and Lemma E.4 with `ψ ≡ 1`,
`late_decay`), and (E.23) integrated on `(0, t] = (0, s] ∪ (s, t]`. -/
theorem late_step (hd : 0 < d) {α : ℝ} (hα : 0 < α) {C₁ Ke K₁ : ℝ} (hC₁ : 0 < C₁)
    (hKe : 0 ≤ Ke) {δ M : ℝ} {a : CoefficientField d Λ}
    {u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)} (h : Hyp Λ δ M a u)
    (hPhi : ∀ τ : ℝ, 0 < τ → τ < 1 / (16 * C₁ * δ ^ 2) →
      MemLp (fun x => u.toFun (x, τ)) 2 (volume.restrict (ball (0 : Vec d) (1 / δ))) →
      ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, τ) ^ 2 * wE23 d C₁ δ (x, τ) ≤
        Ke * M ^ 2 * (τ + δ ^ 2) ^ ((d : ℝ) / 2 - 1))
    (hK : Real.exp (α / 2) / (volume (ball (0 : Vec d) 1)).toReal / 2 + Ke * (2 / d) ≤ K₁)
    {s t : ℝ} (hs0 : 1 / (32 * C₁ * δ ^ 2) < s) (hs₁ : s < 1 / (16 * C₁ * δ ^ 2)) (hst : s ≤ t)
    (hY : (∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, s) ^ 2) * (s + δ ^ 2) ^ ((d : ℝ) / 2) ≤
      2 * K₁ * M ^ 2)
    (hdec : ∀ᵐ τ ∂(volume.restrict (Ioc s t)),
      MemLp (fun x => u.toFun (x, τ)) 2 (volume.restrict (ball (0 : Vec d) (1 / δ))) ∧
        ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, τ) ^ 2 ≤
          Real.exp (-(1 / (32 * (1 / δ) ^ 2) * (τ - s) / 2)) *
            ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, s) ^ 2)
    (hineq :
      (1 / 2) * (∫ x in ball (0 : Vec d) (1 / δ), (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2) -
        (1 / 2) * (∫ x in ball (0 : Vec d) (1 / δ), (u.toFun (x, 0) * psiW d α δ (x, 0)) ^ 2) +
        epsE7 Λ α * (∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t,
          euclideanSq (u.grad z) * psiW d α δ z ^ 2) ≤
      ∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t, u.toFun z ^ 2 * wE23 d C₁ δ z) :
    (1 / 2) * (∫ x in ball (0 : Vec d) (1 / δ), (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2) +
        epsE7 Λ α * (∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t,
          euclideanSq (u.grad z) * psiW d α δ z ^ 2) ≤
      (K₁ + 4 * (2048 * C₁) * C₁ * K₁ * ((1 + 2048 * C₁) * (2 * d)) ^ (d - 1)) * M ^ 2 *
        (t + δ ^ 2) ^ ((d : ℝ) / 2) := by
  have hδ := h.hδ
  have hR := h.R_pos
  have hω := E5.volume_ball_one_pos (d := d)
  have hs0' : 0 < s := lt_trans (by positivity) hs0
  have hσs : 0 < s + δ ^ 2 := by positivity
  have hPs : 0 < (s + δ ^ 2) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hσs _
  have hPsPt : (s + δ ^ 2) ^ ((d : ℝ) / 2) ≤ (t + δ ^ 2) ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow hσs.le (by linarith) (by positivity)
  have hPt : 0 ≤ (t + δ ^ 2) ^ ((d : ℝ) / 2) := hPs.le.trans hPsPt
  have hY0 : 0 ≤ ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, s) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hdec' : ∀ᵐ τ ∂(volume.restrict (Ioc s t)),
      MemLp (fun x => u.toFun (x, τ)) 2 (volume.restrict (ball (0 : Vec d) (1 / δ))) ∧
        ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, τ) ^ 2 ≤
          Real.exp (-(δ ^ 2 / 64 * (τ - s))) *
            ∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, s) ^ 2 := by
    filter_upwards [hdec] with τ hτ
    refine ⟨hτ.1, hτ.2.trans (le_of_eq ?_)⟩
    rw [show 1 / (32 * (1 / δ) ^ 2) * (τ - s) / 2 = δ ^ 2 / 64 * (τ - s) by
      field_simp; ring]
  have hκA : 1 ≤ 2048 * C₁ * (δ ^ 2 / 64) * (s + δ ^ 2) := by
    have h1 : 1 < s * (32 * C₁ * δ ^ 2) := by rwa [div_lt_iff₀ (by positivity)] at hs0
    nlinarith [mul_pos hC₁ (pow_pos hδ 4)]
  have hl := late_int hd (κ := δ ^ 2 / 64) (A := 2048 * C₁) hC₁ hδ (by positivity)
    (by positivity) hs0'.le hst hκA hY0 hR
    (fun τ hτ => (lt_trans hs0' hτ.1).le : Ioc s t ⊆ Ici 0) u hdec'
  have h2κ : 2 / (δ ^ 2 / 64) ≤ 2 * (2048 * C₁) * (s + δ ^ 2) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [hκA]
  have hsd : (s + δ ^ 2) ^ (d - 1) * (s + δ ^ 2) = ((s + δ ^ 2) ^ ((d : ℝ) / 2)) ^ 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hd), rpow_half_sq hσs.le,
      Real.rpow_natCast]
  have hL0 : 0 ≤ ((1 + 2048 * C₁) * (2 * (d : ℝ))) ^ (d - 1) := by positivity
  have hlate : ∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc s t, u.toFun z ^ 2 * wE23 d C₁ δ z ≤
      4 * (2048 * C₁) * C₁ * K₁ * ((1 + 2048 * C₁) * (2 * d)) ^ (d - 1) * M ^ 2 *
        (t + δ ^ 2) ^ ((d : ℝ) / 2) := by
    calc _ ≤ C₁ * ((1 + 2048 * C₁) * (2 * d)) ^ (d - 1) * (s + δ ^ 2) ^ (d - 1) *
          (∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, s) ^ 2) * (2 / (δ ^ 2 / 64)) := hl
      _ ≤ C₁ * ((1 + 2048 * C₁) * (2 * d)) ^ (d - 1) * (s + δ ^ 2) ^ (d - 1) *
          (∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, s) ^ 2) *
            (2 * (2048 * C₁) * (s + δ ^ 2)) :=
          mul_le_mul_of_nonneg_left h2κ
            (mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hL0) (pow_nonneg hσs.le _)) hY0)
      _ = 2 * (2048 * C₁) * C₁ * ((1 + 2048 * C₁) * (2 * d)) ^ (d - 1) *
          ((s + δ ^ 2) ^ (d - 1) * (s + δ ^ 2)) *
            (∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, s) ^ 2) := by ring
      _ = 2 * (2048 * C₁) * C₁ * ((1 + 2048 * C₁) * (2 * d)) ^ (d - 1) *
          (s + δ ^ 2) ^ ((d : ℝ) / 2) * ((∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, s) ^ 2) *
            (s + δ ^ 2) ^ ((d : ℝ) / 2)) := by rw [hsd]; ring
      _ ≤ 2 * (2048 * C₁) * C₁ * ((1 + 2048 * C₁) * (2 * d)) ^ (d - 1) *
          (t + δ ^ 2) ^ ((d : ℝ) / 2) * (2 * K₁ * M ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPsPt (by positivity)) hY
            (mul_nonneg hY0 hPs.le) (mul_nonneg (by positivity) hPt)
      _ = _ := by ring
  -- splitting `(0, t] = (0, s] ∪ (s, t]`
  have hI := (integrableOn_E23_terms (α := 0) hC₁.le hδ hR le_rfl
    (fun τ hτ => le_of_lt hτ.1 : Ioc 0 t ⊆ Ici 0) u).1
  have hU : ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t =
      ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 s ∪ ball (0 : Vec d) (1 / δ) ×ˢ Ioc s t := by
    rw [← Set.prod_union, Ioc_union_Ioc_eq_Ioc hs0'.le hst]
  have hdisj : Disjoint (ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 s)
      (ball (0 : Vec d) (1 / δ) ×ˢ Ioc s t) :=
    Set.disjoint_left.2 fun z h1 h2 => absurd h1.2.2 (not_le.2 h2.2.1)
  have hsplit : ∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t, u.toFun z ^ 2 * wE23 d C₁ δ z =
      (∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 s, u.toFun z ^ 2 * wE23 d C₁ δ z) +
        ∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc s t, u.toFun z ^ 2 * wE23 d C₁ δ z := by
    rw [hU]
    exact setIntegral_union hdisj ((measurableSet_ball_zero _).prod measurableSet_Ioc)
      (hI.mono_set (prod_mono subset_rfl (Ioc_subset_Ioc_right hst)))
      (hI.mono_set (prod_mono subset_rfl (Ioc_subset_Ioc_left hs0'.le)))
  have he := spaceTime_early hd hC₁ hKe h hPhi hs0' hs₁
  have hinit := init_weighted_le (d := d) hα hδ h.lt_R.le h.supp h.bd
  have hP : δ ^ d ≤ (t + δ ^ 2) ^ ((d : ℝ) / 2) := by
    rw [← sq_rpow_half hδ.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have h1 : Real.exp (α / 2) / (volume (ball (0 : Vec d) 1)).toReal * M ^ 2 * δ ^ d ≤
      Real.exp (α / 2) / (volume (ball (0 : Vec d) 1)).toReal * M ^ 2 *
        (t + δ ^ 2) ^ ((d : ℝ) / 2) := by gcongr
  have h1' : Ke * M ^ 2 * (2 / d * (s + δ ^ 2) ^ ((d : ℝ) / 2)) ≤
      Ke * M ^ 2 * (2 / d * (t + δ ^ 2) ^ ((d : ℝ) / 2)) := by gcongr
  have h2 := mul_le_mul_of_nonneg_right hK (mul_nonneg (sq_nonneg M) hPt)
  rw [hsplit] at hineq
  nlinarith

/-- **(E.22) for almost every `t ∈ (0, t₂)`** (AKM.txt 30484-30579; for `t ⩾ cδ⁻²` the route of
erratum E7-1, `late_step`): `C = C(α, d, Λ)` is chosen
before `δ`, `u`, `M` and `t₂`. -/
theorem E22_ae (hd : 0 < d) {α : ℝ} (hα : 0 < α) (hαΛ : Λ * α < 1) (hΛ : 1 ≤ Λ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ M : ℝ) (a : CoefficientField d Λ)
      (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)), Hyp Λ δ M a u →
      ∀ t₂ : ℝ, 0 < t₂ → ∃ T : Set ℝ, T ⊆ Ioo 0 t₂ ∧
        (∀ᵐ τ ∂(volume.restrict (Ioo 0 t₂)), τ ∈ T) ∧ ∀ t ∈ T,
        MemLp (fun x => u.toFun (x, t)) 2 (volume.restrict (ball (0 : Vec d) (1 / δ))) ∧
          (1 / 2) * (∫ x in ball (0 : Vec d) (1 / δ), (u.toFun (x, t) * psiW d α δ (x, t)) ^ 2) +
            epsE7 Λ α * (∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 t,
              euclideanSq (u.grad z) * psiW d α δ z ^ 2) ≤
          K * M ^ 2 * (t + δ ^ 2) ^ ((d : ℝ) / 2) := by
  obtain ⟨C₁, hC₁, hZ⟩ := E23_zero (d := d) hΛ hα hαΛ
  obtain ⟨Ke, hKe, hPhiAll⟩ := Phi_early (Λ := Λ) hd hC₁
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ,
      K₁ = Real.exp (α / 2) / (volume (ball (0 : Vec d) 1)).toReal / 2 + Ke * (2 / d) :=
    ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]; have := E5.volume_ball_one_pos (d := d); positivity
  have hK : Real.exp (α / 2) / (volume (ball (0 : Vec d) 1)).toReal / 2 + Ke * (2 / d) ≤ K₁ :=
    hK₁.ge
  refine ⟨K₁ + 4 * (2048 * C₁) * C₁ * K₁ * ((1 + 2048 * C₁) * (2 * d)) ^ (d - 1), by positivity,
    fun δ M a u h t₂ ht₂ => ?_⟩
  have hδ := h.hδ
  have hR := h.R_pos
  have hPhi := hPhiAll δ M a u h
  have hεpos : 0 < epsE7 Λ α := by unfold epsE7; linarith
  have hae : ∀ {T : Set ℝ} {b : ℝ}, volume (Ioo 0 b \ T) = 0 →
      ∀ᵐ τ ∂(volume.restrict (Ioo 0 b)), τ ∈ T := by
    intro T b hT
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
    refine measure_mono_null (fun τ hτ => ?_) hT
    simp only [Set.mem_ofPred_eq, not_imp] at hτ
    exact hτ
  have ht₁ : 0 < 1 / (16 * C₁ * δ ^ 2) := by positivity
  have hhalf : 0 < 1 / (16 * C₁ * δ ^ 2) / 2 := by positivity
  obtain ⟨T₀, hT₀, hT₀n, hT₀i⟩ := hZ δ (1 / δ) (1 / (16 * C₁ * δ ^ 2)) hδ hR ht₁ a u h.solution
    h.h01 _ (isCompact_closedEuclidean hδ) h.compact_sub h.supp_K h.init_L2
  obtain ⟨T₂, hT₂, hT₂n, hT₂i⟩ := hZ δ (1 / δ) t₂ hδ hR ht₂ a u h.solution h.h01 _
    (isCompact_closedEuclidean hδ) h.compact_sub h.supp_K h.init_L2
  obtain ⟨TL, hTL, hTLae, hTLi⟩ := late_decay hd a hR u h.solution h.h01
    (t₀ := 1 / (16 * C₁ * δ ^ 2) / 2) hhalf.le (t₂ + 1 / (16 * C₁ * δ ^ 2))
  -- the base time `s`
  obtain ⟨s, hs1, hs2, hsT₀, hsTL, hsH⟩ : ∃ s, 1 / (16 * C₁ * δ ^ 2) / 2 < s ∧
      s < 1 / (16 * C₁ * δ ^ 2) ∧ s ∈ T₀ ∧ s ∈ TL ∧
      H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun s) (PDE.parSlice u.grad s) := by
    have hP : ∀ᵐ τ ∂(volume.restrict (Ioo (1 / (16 * C₁ * δ ^ 2) / 2) (1 / (16 * C₁ * δ ^ 2)))),
        τ ∈ T₀ ∧ τ ∈ TL ∧
          H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hhalf.le)
          (hae hT₀n),
        ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (by linarith)) hTLae,
        ae_restrict_of_ae_restrict_of_subset (fun τ hτ => lt_trans hhalf hτ.1 :
          Ioo (1 / (16 * C₁ * δ ^ 2) / 2) (1 / (16 * C₁ * δ ^ 2)) ⊆ Ioi 0) h.h01]
        with τ a1 a2 a3
      exact ⟨a1, a2, a3⟩
    have hne : volume.restrict (Ioo (1 / (16 * C₁ * δ ^ 2) / 2) (1 / (16 * C₁ * δ ^ 2))) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
      linarith
    have := ae_neBot.2 hne
    obtain ⟨s, hs⟩ := (hP.and (ae_restrict_mem measurableSet_Ioo)).exists
    exact ⟨s, hs.2.1, hs.2.2, hs.1.1, hs.1.2.1, hs.1.2.2⟩
  have hs0 : 0 < s := lt_trans hhalf hs1
  have hEs := E22_early hd hα hC₁ hKe h hPhi hK hs0 hs2 (hT₀i s hsT₀)
  have hG0 : 0 ≤ ∫ z in ball (0 : Vec d) (1 / δ) ×ˢ Ioc 0 s,
      euclideanSq (u.grad z) * psiW d α δ z ^ 2 :=
    integral_nonneg fun z => mul_nonneg (euclideanSq_nonneg_mp _) (sq_nonneg _)
  have hσs : 0 < s + δ ^ 2 := by positivity
  have hPs : 0 < (s + δ ^ 2) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hσs _
  have hW := sq_le_weighted (α := α) (f := fun x => u.toFun (x, s)) hα.le hδ hR hs0.le hsH.1
  rw [← rpow_half_sq hσs.le] at hW
  have hY : (∫ x in ball (0 : Vec d) (1 / δ), u.toFun (x, s) ^ 2) *
      (s + δ ^ 2) ^ ((d : ℝ) / 2) ≤ 2 * K₁ * M ^ 2 :=
    le_of_mul_le_mul_right (by nlinarith [mul_nonneg hεpos.le hG0]) hPs
  refine ⟨{t | t ∈ T₂ ∧
      H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)},
    fun t ht => hT₂ ht.1, ?_, fun t ht => ⟨ht.2.1, ?_⟩⟩
  · filter_upwards [hae hT₂n, ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self h.h01]
      with τ a1 a2
    exact ⟨a1, a2⟩
  · obtain ⟨htT₂, -⟩ := ht
    have htI := hT₂ htT₂
    have hi := hT₂i t htT₂
    have hX : 0 ≤ 4 * (2048 * C₁) * C₁ * K₁ * ((1 + 2048 * C₁) * (2 * (d : ℝ))) ^ (d - 1) := by
      positivity
    rcases lt_or_ge t (1 / (16 * C₁ * δ ^ 2)) with htt | htt
    · refine (E22_early hd hα hC₁ hKe h hPhi hK htI.1 htt hi).trans ?_
      have hPt : 0 ≤ (t + δ ^ 2) ^ ((d : ℝ) / 2) :=
        Real.rpow_nonneg (by nlinarith [htI.1, pow_pos hδ 2]) _
      nlinarith [mul_nonneg hX (mul_nonneg (sq_nonneg M) hPt)]
    · refine late_step hd hα hC₁ hKe h hPhi hK (s := s) (t := t) ?_ hs2 (by linarith) hY
        ?_ hi
      · have e : 1 / (16 * C₁ * δ ^ 2) / 2 = 1 / (32 * C₁ * δ ^ 2) := by
          field_simp; ring
        linarith
      · filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun τ hτ =>
            ⟨lt_trans hs1 hτ.1, by linarith [hτ.2, htI.2]⟩ :
              Ioc s t ⊆ Ioo (1 / (16 * C₁ * δ ^ 2) / 2) (t₂ + 1 / (16 * C₁ * δ ^ 2))) hTLae,
          ae_restrict_of_ae_restrict_of_subset (fun τ hτ => lt_trans hs0 hτ.1 :
            Ioc s t ⊆ Ioi 0) h.h01,
          ae_restrict_mem measurableSet_Ioc] with τ a1 a2 a3
        exact ⟨a2.1, hTLi s hsTL τ a1 a3.1.le⟩

end E7
end QSH
