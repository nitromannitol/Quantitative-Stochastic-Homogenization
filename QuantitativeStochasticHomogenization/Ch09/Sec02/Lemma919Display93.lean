import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display91
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.Ch08.Sec05.Lemma819Near

/-!
# Lemma 9.19, Step 1: the semigroup step of (9.97) and the estimate (9.93)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23836-23857 and 23907-23910:

"We next estimate the third integral in (9.87). Expanding the time derivative appearing in (9.87)
as ∂t(K(t′, z, y) − P̄(t′, z − y)) = −∂t m(t′, y) · ∇P̄(t′, z − y) + ∂t(∑_k (φ_{e_k}(x) −
(φ_{e_k} ∗ Φ(t′, ·))(y)) ∂_{z_k}Q(t′, z, y)). (9.92) By (9.64) and (9.65),
|∂t m(t′, y) · ∇P̄(t′, z − y)| ⩽ Oσ(C(t′)^{−3/2}Φ(t′/β, z − y)) [d > 2; with log^{1/2}(1 + t′) if
d = 2]. (9.93) [...] Collecting estimates for the terms appearing in (9.92), that is (9.93), (9.95)
and (9.96), we obtain, by the semigroup property and the Nash–Aronson bound for P, [(9.97)]"

* `abs_integral_mul_green_le`: the step "by the semigroup property and the Nash–Aronson bound for
  P" of (9.97), for one term: if `|f(z)| ≤ MΦ(t′/β, z − y)` then
  `|∫ f(z)P(r, x, z) dz| ≤ CM(r + t′)^{−d/2}exp(−β|x − y|²/(4(r + t′)))`; the Nash–Aronson bound is
  (E.7) (`Lemma918Bridges.green_gaussian_bound`, Proposition E.1) at the exponent `β`, the semigroup
  property is `lintegral_heatKernel_mul_gauss` (Lemma 8.19, Step 3).
* `abs_dtm_grad_le`: (9.93) at one coefficient field,
  `|∂ₜm(t′, y) · ∇P̄(t′, z − y)| ≤ C|∂ₜm(t′, y)|(t′)^{−1/2}Φ(t′/β, z − y)` ((9.90), first display).
* `display_9_93`: (9.93) in the book's sense, with the majorant `X = C|∂ₜm(t′, y)|(t′)^{−1/2}`,
  `X ≤ O_σ(C(t′)^{−3/2})` by (9.64) (`(t′)^{−1/2}(t′)^{−1/2−d/4} ≤ (t′)^{−3/2}` for `t′ ≥ 1`, `d ≥ 2`).
  For `d = 2` this is the printed bound without the factor `log^{1/2}(1 + t′)` (stronger: (9.64)
  has no logarithm).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

namespace Lemma919

open Estimate970

variable {d : ℕ}

theorem euclideanSq_sub_comm_93 (u v : Vec d) : euclideanSq (u - v) = euclideanSq (v - u) := by
  unfold euclideanSq dot
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

/-- **The semigroup step of (9.97)** (AKM.txt 23907-23910, "by the semigroup property and the
Nash–Aronson bound for P"), for one term: if `|f(z)| ≤ MΦ(t′/β, z − y)`, then
`|∫ f(z)P(r, x, z) dz| ≤ CM(r + t′)^{−d/2}exp(−β|x − y|²/(4(r + t′)))`, for every Green function of
every coefficient field (deterministic). -/
theorem abs_integral_mul_green_le {Λ : ℝ} (hE1 : propositionE1_statement d Λ) {β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a P DxP DyP →
      ∀ (f : Vec d → ℝ) (M : ℝ) (x y : Vec d) (r t' : ℝ), 0 < r → 0 < t' → 0 ≤ M →
        (∀ z, |f z| ≤ M * phiShort β t' (z - y)) →
        |∫ z, f z * P r x z| ≤
          M * C * (r + t') ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - y) / (4 * (r + t'))) := by
  obtain ⟨CA, hCA⟩ := Lemma918Bridges.green_gaussian_bound hE1
  set K0 := (4 * Real.pi / β) ^ ((d : ℝ) / 2) with hK0def
  have hK0 : 0 ≤ K0 := by rw [hK0def]; have := hβ.1; positivity
  set C1 := max (CA β) 0
  have hC1 : 0 ≤ C1 := le_max_right _ _
  refine ⟨K0 * C1, mul_nonneg hK0 hC1, fun a P DxP DyP hP f M x y r t' hr ht' hM hf => ?_⟩
  set g : Vec d → ℝ := fun z => r ^ (-(d : ℝ) / 2) * Real.exp (-(β * euclideanSq (z - x)) / (4 * r))
  have hg0 : ∀ z, 0 ≤ g z := fun z => mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le
  have hE0 : ∀ z, 0 ≤ euclideanHeatKernel (t' / β) (y - z) := fun z => by
    unfold euclideanHeatKernel
    exact mul_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity) (div_pos ht' hβ.1).le) _)
      (Real.exp_pos _).le
  have hMC : 0 ≤ M * K0 * C1 := mul_nonneg (mul_nonneg hM hK0) hC1
  have hpt : ∀ z, |f z * P r x z| ≤ M * K0 * C1 * (euclideanHeatKernel (t' / β) (y - z) * g z) := by
    intro z
    have h1 := hf z
    rw [phiShort_eq_heatKernel hβ.1 ht', show z - y = -(y - z) by abel,
      euclideanHeatKernel_neg] at h1
    have h2 : |P r x z| ≤ C1 * g z := by
      refine (hCA a P DxP DyP hP β hβ.1 hβ.2 r hr x z).trans ?_
      rw [euclideanSq_sub_comm_93 x z]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hg0 z)
    rw [abs_mul]
    calc |f z| * |P r x z| ≤ (M * (K0 * euclideanHeatKernel (t' / β) (y - z))) * (C1 * g z) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hM (mul_nonneg hK0 (hE0 z)))
      _ = _ := by ring
  have hchain : ENNReal.ofReal |∫ z, f z * P r x z| ≤
      ENNReal.ofReal (M * K0 * C1) * ENNReal.ofReal ((r + t') ^ (-(d : ℝ) / 2) *
        Real.exp (-(β * euclideanSq (y - x)) / (4 * (r + t')))) := by
    calc ENNReal.ofReal |∫ z, f z * P r x z| = ‖∫ z, f z * P r x z‖ₑ :=
          (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ z, ‖f z * P r x z‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ z, ENNReal.ofReal (M * K0 * C1) *
            (ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z)) * ENNReal.ofReal (g z)) := by
          refine lintegral_mono fun z => ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (hE0 z), ← ENNReal.ofReal_mul hMC]
          exact ENNReal.ofReal_le_ofReal (hpt z)
      _ = ENNReal.ofReal (M * K0 * C1) *
            ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z)) * ENNReal.ofReal (g z) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = _ := by rw [lintegral_heatKernel_mul_gauss hβ.1 hr ht' x y]
  rw [← ENNReal.ofReal_mul hMC] at hchain
  have hR : 0 ≤ M * K0 * C1 * ((r + t') ^ (-(d : ℝ) / 2) *
      Real.exp (-(β * euclideanSq (y - x)) / (4 * (r + t')))) :=
    mul_nonneg hMC (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)
  have h := (ENNReal.ofReal_le_ofReal_iff hR).1 hchain
  refine h.trans (le_of_eq ?_)
  rw [euclideanSq_sub_comm_93 y x, neg_mul]
  ring

/-- **(9.93) at one coefficient field** (AKM.txt 23846-23857):
`|∂ₜm(t′, y) · ∇P̄(t′, z − y)| ≤ 2dK|∂ₜm(t′, y)|(t′)^{−1/2}Φ(t′/β, z − y)`, by (9.90). -/
theorem abs_dtm_grad_le {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹) (v : Vec d) {t' : ℝ}
    (ht' : 0 < t') (y z : Vec d) :
    |dot v (gradient (homogenizedHeatKernel A t') (z - y))| ≤
      (d : ℝ) * (2 * gaussK d Λ β) * euclideanNorm v * t' ^ (-((1 : ℕ) : ℝ) / 2) *
        phiShort β t' (z - y) := by
  have hv0 : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
  unfold dot
  calc |∑ l, v l * gradient (homogenizedHeatKernel A t') (z - y) l|
      ≤ ∑ _l : Fin d, euclideanNorm v *
          (2 * gaussK d Λ β * t' ^ (-((1 : ℕ) : ℝ) / 2) * phiShort β t' (z - y)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul]
        exact mul_le_mul (abs_apply_le_euclideanNorm_91 v l)
          (display_9_90_first hsymm hA hβ ht' (z - y) l) (abs_nonneg _) hv0
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **(9.93)** (AKM.txt 23846-23857), in the book's sense: for `t′ ≥ 1` the majorant
`X = C|∂ₜm(t′, y)|(t′)^{−1/2}` bounds `|∂ₜm(t′, y) · ∇P̄(t′, z − y)| ≤ XΦ(t′/β, z − y)` for every
`z` and every coefficient field, and `X ≤ O_σ(C(t′)^{−3/2})` by (9.64). Lemma 9.14 is a hypothesis,
as in `estimate_9_70_of_lemma_9_14`. -/
theorem display_9_93 (h914 : lemma_9_14_statement) (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 2) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ (y : Vec d) (t' : ℝ), 1 ≤ t' →
        ∃ X : CoefficientField d Λ → ℝ,
          (∀ a z, |dot (deriv (fun τ => greenFirstMoment (G a) τ y) t')
              (gradient (homogenizedHeatKernel (homogenizedMatrix P) t') (z - y))| ≤
            X a * phiShort β t' (z - y)) ∧
          AEOsBound P X σ (C * t' ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨-, h64⟩ := h914 d hd Λ hΛ
  obtain ⟨Cm, hCm⟩ := h64 σ hσ
  set c := (d : ℝ) * (2 * gaussK d Λ β) + 1 with hcdef
  have hc : 0 < c := by
    rw [hcdef]; have := gaussK_nonneg d hβ.2; positivity
  refine ⟨c * Cm, fun P G DxG DyG hG y t' ht' => ?_⟩
  obtain ⟨hsymm, hA⟩ := homogenizedMatrix_symm_bounds hG.law hΛ
  have ht0 : 0 < t' := by linarith
  have hb : AEOsBound P (fun a => euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t'))
      σ (Cm * t' ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := (hCm P G DxG DyG hG t' ht' y).1
  have hCm0 : 0 < Cm :=
    (mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos ht0 _)).1 hb.2.2.1
  have hs : 0 < t' ^ (-((1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
  refine ⟨fun a => (c * t' ^ (-((1 : ℕ) : ℝ) / 2)) *
    euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t'), fun a z => ?_, ?_⟩
  · set v := deriv (fun τ => greenFirstMoment (G a) τ y) t'
    have hv0 : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _
    refine (abs_dtm_grad_le hsymm hA hβ v ht0 y z).trans ?_
    have hp := phiShort_nonneg β ht0 (z - y)
    have hle : (d : ℝ) * (2 * gaussK d Λ β) ≤ c := by rw [hcdef]; linarith
    calc (d : ℝ) * (2 * gaussK d Λ β) * euclideanNorm v * t' ^ (-((1 : ℕ) : ℝ) / 2) *
          phiShort β t' (z - y)
        = ((d : ℝ) * (2 * gaussK d Λ β)) * (euclideanNorm v * t' ^ (-((1 : ℕ) : ℝ) / 2) *
          phiShort β t' (z - y)) := by ring
      _ ≤ c * (euclideanNorm v * t' ^ (-((1 : ℕ) : ℝ) / 2) * phiShort β t' (z - y)) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg (mul_nonneg hv0 hs.le) hp)
      _ = _ := by ring
  · have h := hb.const_mul (mul_pos hc hs)
    refine h.mono_scale ?_
    have hexp : t' ^ (-((1 : ℕ) : ℝ) / 2) * t' ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) ≤
        t' ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add ht0]
      refine Real.rpow_le_rpow_of_exponent_le ht' ?_
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      push_cast
      linarith
    calc c * t' ^ (-((1 : ℕ) : ℝ) / 2) * (Cm * t' ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))
        = (c * Cm) * (t' ^ (-((1 : ℕ) : ℝ) / 2) * t' ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by ring
      _ ≤ (c * Cm) * t' ^ (-(3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (mul_pos hc hCm0).le

end Lemma919

end QSH
