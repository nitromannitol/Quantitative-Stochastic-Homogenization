import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display94
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Heat

/-!
# Lemma 9.19, Step 1: the estimate (9.97) of the third integral of (9.87)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23907-23939:

"Collecting estimates for the terms appearing in (9.92), that is (9.93), (9.95) and (9.96), we
obtain, by the semigroup property and the Nash–Aronson bound for P,
|∫_{R^d} ∂ₜ(K(t′, z, y) − P̄(t′, z − y)) P(t + s − t′, x, z) dz|
⩽ O_{2+δ}(C(t′)^{−3/2}Φ((t + s)/α, x − y)) if d > 2,
  O_σ(C log^{1/2}(1 + t′)(t′)^{−3/2}Φ((t + s)/α, x − y)) if d = 2. (9.97)"

* `display_9_97`: (9.97) in the book's sense, with `T = t + s`: for `1 ≤ t′ < T`, almost surely
  (given the differentiability of `m(·, y)`, Lemma 9.14, as in `abs_integral_le_9_87_time`)
  `|∫(∂ₜK − ∂ₜP̄)(t′, z, y)P(T − t′, x, z) dz| ≤ X` with
  `X ≤ O_σ(C dimLog(1 + t′)(t′)^{−3/2}T^{−d/2}exp(−α|x − y|²/(4T)))`.
  ROUTE DEVIATION (erratum E-9.92-m, approved, RULING c95h): the expansion (9.92) misses the term
  `−m(t′, y) · ∂ₜ∇P̄(t′, z − y)` (`deriv_twoScaleFirstMoment_sub_heatT`); its convolution with
  `P(T − t′, x, ·)` equals minus the integrand of the second term of (9.87), `∇·ā∇²P̄ m`
  (`dot_dtGrad_eq_heatW`), and is bounded by (9.91) (`display_9_91`).
  The terms of (9.92): (9.93) by `display_9_93` and the Nash–Aronson majorant
  (`abs_green_le_greenGauss`) with the semigroup property (`integral_phiShort_mul_gauss_le`); (9.95)
  by (9.90) (`display_9_90_Q`, third conjunct) and `integral_9_95` (Lemma A.4); (9.96) by (9.90)
  (second conjunct), `abs_heatAverageTimeDeriv_le` and `integral_9_96` (Lemma A.4).
  For `d > 2` the printed exponent `2 + δ` is replaced by `σ` (RULING c95h, Q2: "d > 2 proved at
  O_σ (σ < 2); the printed O_{2+δ} is not supported by (9.91)/(9.93), which are O_σ; (9.82) needs
  only O_σ"). For `d = 2` the factor is `dimLog 2 (1 + t′) = log^{1/2}(1 + t′)`, as printed.
  The corrector potentials are assumed almost surely continuous, as in Lemma 9.15 (the transfer to
  the potentials of `lemma_9_19_statement` is part of the assembly of Step 1).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

namespace Lemma919

open Estimate970

variable {d : ℕ}

/-- `t^{−3/2}√t³ = 1` and `t^{−3/2} = t⁻¹(√t)⁻¹`. -/
theorem rpow_neg_three_halves_facts {t : ℝ} (ht : 0 < t) :
    t ^ (-(3 / 2 : ℝ)) * Real.sqrt t ^ 3 = 1 ∧ t ^ (-(3 / 2 : ℝ)) = t⁻¹ * (Real.sqrt t)⁻¹ := by
  have hs : Real.sqrt t ^ 3 = t ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  have h1 : t ^ (-(3 / 2 : ℝ)) * Real.sqrt t ^ 3 = 1 := by
    rw [hs, ← Real.rpow_add ht]
    norm_num
  refine ⟨h1, ?_⟩
  have hp : t ^ (-(3 / 2 : ℝ)) = (Real.sqrt t ^ 3)⁻¹ := eq_inv_of_mul_eq_one_left h1
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have e : Real.sqrt t ^ 3 = t * Real.sqrt t := by linear_combination (Real.sqrt t) * hsq
  rw [hp, e, mul_inv]

/-- **(9.97)** (AKM.txt 23907-23939), in the book's sense `|Y| ⩽ O_σ(θ)`, with `T = t + s`.

ROUTE DEVIATION (erratum E-9.92-m): book location AKM.txt 23836-23845 (display (9.92)) and
23907-23939 ((9.97)). The printed (9.92) expands `∂ₜ(K − P̄)` as `−∂ₜm · ∇P̄ +
∂ₜ(∑_k (φ_{e_k}(x) − (φ_{e_k} ∗ Φ(t′, ·))(y))∂_{z_k}Q)`; since `K − P̄ = −m(t′, y) · ∇P̄(t′, z − y) +
∑_k (…)∂_{z_k}Q`, the product rule gives also the term `−m(t′, y) · ∂ₜ∇P̄(t′, z − y)`, which is
missing. Replacement: the term is added (`deriv_twoScaleFirstMoment_sub_heatT`); it equals
`−∇·ā∇²P̄(t′, z − y)m(t′, y)` (`dot_dtGrad_eq_heatW`), so its convolution with `P(T − t′, x, ·)` is
bounded by (9.91) (`display_9_91`); (9.87) and the statement of Lemma 9.19 are unchanged. Approved
by lc-coord2, 11 Dec 2026 (RULING c95h, `teams/C/errata/E-9.92-m.md`).

The other terms of (9.92): (9.93) (`display_9_93`), (9.95) (`display_9_90_Q`, `integral_9_95`) and
(9.96) (`display_9_90_Q`, `abs_heatAverageTimeDeriv_le`, `integral_9_96`), each against the
Nash–Aronson bound for `P` and by the semigroup property. Filled gap: Lemma A.4 integrates the
pointwise bounds (9.95), (9.96) in `z` (inside `integral_9_95`, `integral_9_96`). For `d > 2` the
exponent is `σ` (RULING c95h, Q2). Inputs: Lemma 9.14 (`h914`), Lemma 8.19 (b25, b26),
Proposition E.1 (`hE1`), and (4.147) of Proposition 4.27 (`h427`, used for `d = 2`); the
potentials are almost surely continuous (as in Lemma 9.15). -/
theorem display_9_97 (h914 : lemma_9_14_statement) (hb25 : greenConvolution_8_19)
    (hb26 : greenConvolution_8_19_noScale)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hE1 : propositionE1_statement d Λ) {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (x y : Vec d) (T t' : ℝ), 1 ≤ t' → t' < T →
        ∃ X : CoefficientField d Λ → ℝ,
          (∀ᵐ a ∂P, (∀ τ, 0 < τ → DifferentiableAt ℝ (fun τ' => greenFirstMoment (G a) τ' y) τ) →
            |∫ z, (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' - heatT (homogenizedMatrix P) t' y z) *
                G a (T - t') x z| ≤ X a) ∧
          AEOsBound P X σ (C * dimLog d (1 + t') * t' ^ (-(3 / 2 : ℝ)) * T ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * T))) := by
  -- the exponents
  set s := max σ 1 with hsdef
  have hs1 : 1 ≤ s := le_max_right _ _
  have hs : s ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, max_lt hσ.2 (by norm_num)⟩
  set β := (α + Λ⁻¹) / 2 with hβdef
  have hαβ : α < β := by rw [hβdef]; linarith [hα.2]
  have hβ' : β < Λ⁻¹ := by rw [hβdef]; linarith [hα.2]
  have hβ0 : 0 < β := hα.1.trans hαβ
  have hΛ0 : 0 < Λ := by linarith
  -- the inputs
  obtain ⟨C93, hC93⟩ := display_9_93 h914 hd hΛ hs hα
  obtain ⟨C91, hC91⟩ := display_9_91 h914 hb25 hb26 hd hΛ hs hα
  obtain ⟨C9a, hC9a0, hC9a⟩ := display_9_90_Q h914 hd hΛ hα
  obtain ⟨C9b, hC9b0, hC9b⟩ := display_9_90_Q h914 hd hΛ ⟨hβ0, hβ'⟩
  obtain ⟨CA, hCA0, hCA⟩ := abs_green_le_greenGauss hE1 hα
  obtain ⟨C95, hC95, h95⟩ := integral_9_95 h427 hd hΛ hσ hα.1 hαβ
  obtain ⟨C96, hC96, h96⟩ := integral_9_96 h427 hd hΛ hσ
  -- the constants
  set CA' := CA + 1 with hCA'
  set Ca := C9a + 1 with hCa
  set Cb := C9b + 1 with hCb
  set D93 := max C93 0 with hD93
  set D91 := max C91 0 with hD91
  set K0 := (4 * Real.pi / α) ^ ((d : ℝ) / 2) with hK0
  set l₀ := Real.sqrt (Real.log 2) with hl₀
  set Bd : ℝ := 2 ^ d * (24 + d) with hBd
  have hCA'0 : 0 < CA' := by rw [hCA']; linarith
  have hCa0 : 0 < Ca := by rw [hCa]; linarith
  have hCb0 : 0 < Cb := by rw [hCb]; linarith
  have hD930 : 0 ≤ D93 := le_max_right _ _
  have hD910 : 0 ≤ D91 := le_max_right _ _
  have hK00 : 0 < K0 := by rw [hK0]; have := hα.1; positivity
  have hl₀0 : 0 < l₀ := Real.sqrt_pos.2 (Real.log_pos one_lt_two)
  have hBd0 : 0 < Bd := by rw [hBd]; positivity
  set κ := (2 * Real.exp 1 - 1) ^ σ⁻¹ with hκ
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  set Ctot := CA' * K0 * D93 / l₀ + D91 + (d : ℝ) * (Cb * CA' * C95) +
    (d : ℝ) * (Bd * Ca * CA' * K0 * C96) with hCtot
  refine ⟨κ * Ctot, fun P G DxG DyG φ hG hφm hφc x y T t' ht' htT => ?_⟩
  have := hG.law.1
  obtain ⟨hsymm, hA⟩ := homogenizedMatrix_symm_bounds hG.law hΛ
  set A := homogenizedMatrix P with hAdef
  have ht'0 : 0 < t' := by linarith
  set r := T - t' with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  have hrt : r + t' = T := by rw [hrdef]; ring
  set L := dimLog d (1 + t') with hLdef
  have hL : 0 < L := dimLog_one_add_pos ht'
  have hlL : l₀ ≤ L := sqrt_log_two_le_dimLog ht'
  set p := t' ^ (-(3 / 2 : ℝ)) with hpdef
  have hp0 : 0 < p := Real.rpow_pos_of_pos ht'0 _
  obtain ⟨hp1, hp2⟩ := rpow_neg_three_halves_facts ht'0
  rw [← hpdef] at hp1 hp2
  set q := (Real.sqrt t')⁻¹ with hqdef
  have hst : 0 < Real.sqrt t' := Real.sqrt_pos.2 ht'0
  have hq0 : 0 < q := inv_pos.2 hst
  have hq1 : q * Real.sqrt t' = 1 := inv_mul_cancel₀ hst.ne'
  set E := T ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * T)) with hEdef
  have hE0 : 0 < E := mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.exp_pos _)
  have hEE : (r + t') ^ (-(d : ℝ) / 2) *
      Real.exp (-(α * euclideanSq (y - x)) / (4 * (r + t'))) = E := by
    rw [hrt, euclideanSq_sub_comm_93 y x, hEdef, neg_mul]
  -- (9.93), (9.91), (9.95), (9.96) at these points
  obtain ⟨X93, hX93pt, hX93⟩ := hC93 P G DxG DyG hG y t' ht'
  obtain ⟨X91, hX91ae, hX91⟩ := hC91 P G DxG DyG hG x y T t' ht' htT
  set Y95 : Fin d → CoefficientField d Λ → ℝ := fun k a => ∫ z, |(φ k).potential a z -
      correctorHeatAverage ((φ k).potential a) t' y| *
        (phiShort β t' (z - y) * greenGauss α r x z) with hY95
  set Y96 : Fin d → CoefficientField d Λ → ℝ := fun k a => ∫ z, |(φ k).potential a z -
      correctorHeatAverage ((φ k).potential a) t' y| *
        euclideanHeatKernel (2 * t') (z - y) with hY96
  have h95k := fun k => h95 P hG.law φ hφm hφc k x y r t' hr ht'
  have h96k := fun k => h96 P hG.law φ hφm hφc k y t' ht'
  set c1 := CA' * K0 * E with hc1
  set c2 := Cb * p * CA' with hc2
  set c3 := Bd * Ca * p * CA' * K0 * E with hc3
  have hc10 : 0 < c1 := by positivity
  have hc20 : 0 < c2 := by positivity
  have hc30 : 0 < c3 := by positivity
  refine ⟨fun a => c1 * X93 a + X91 a + ∑ k : Fin d, c2 * Y95 k a + ∑ k : Fin d, c3 * Y96 k a,
    ?_, ?_⟩
  · -- the pathwise bound
    filter_upwards [hX91ae, ae_all_iff.2 fun k => (h95k k).1, ae_all_iff.2 fun k => (h96k k).1,
      ae_all_iff.2 fun k => (φ k).ae_heatCalculusData hΛ] with a h91a h95a h96a hH hm
    set f : Fin d → Vec d → ℝ := fun k => (φ k).potential a with hfdef
    set hk : Fin d → ℝ := fun k => correctorHeatAverage (f k) t' y with hhkdef
    set h' : Fin d → ℝ := fun k => heatAverageTimeDeriv (f k) t' y with hh'def
    have hh : ∀ k t, 0 < t → HasDerivAt (heatAvg f y k) (heatAverageTimeDeriv (f k) t y) t :=
      fun k => (hasDerivAt_correctorHeatAverage (hH k) y).1
    have h91a' : |∫ z, heatW A (G a) t' y z * G a r x z| ≤ X91 a := h91a
    have h95a' : ∀ k, Integrable fun z =>
        |f k z - hk k| * (phiShort β t' (z - y) * greenGauss α r x z) := h95a
    have h96a' : ∀ k, Integrable fun z =>
        |f k z - correctorHeatAverage (f k) t' y| * euclideanHeatKernel (2 * t') (z - y) := h96a
    have hY95e : ∀ k, Y95 k a = ∫ z, |f k z - hk k| * (phiShort β t' (z - y) * greenGauss α r x z) :=
      fun k => rfl
    have hY96e : ∀ k, Y96 k a = ∫ z, |f k z - correctorHeatAverage (f k) t' y| *
        euclideanHeatKernel (2 * t') (z - y) := fun k => rfl
    have hE2 : ∀ z : Vec d, 0 ≤ euclideanHeatKernel (2 * t') (z - y) := fun z => by
      unfold euclideanHeatKernel
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    -- nonnegativity of the majorant
    have hX93a : 0 ≤ X93 a :=
      le_of_mul_le_mul_right (by rw [zero_mul]; exact (abs_nonneg _).trans (hX93pt a y))
        (phiShort_pos α ht'0 _)
    have hX91a : 0 ≤ X91 a := (abs_nonneg _).trans h91a'
    have hY95a : ∀ k, 0 ≤ Y95 k a := fun k => by
      rw [hY95e k]
      exact integral_nonneg fun z => mul_nonneg (abs_nonneg _)
        (mul_nonneg (phiShort_nonneg β ht'0 _) (greenGauss_pos α hr x z).le)
    have hY96a : ∀ k, 0 ≤ Y96 k a := fun k => by
      rw [hY96e k]
      exact integral_nonneg fun z => mul_nonneg (abs_nonneg _) (hE2 z)
    have hXa : 0 ≤ c1 * X93 a + X91 a + ∑ k : Fin d, c2 * Y95 k a +
        ∑ k : Fin d, c3 * Y96 k a := by
      have : 0 ≤ ∑ k : Fin d, c2 * Y95 k a :=
        Finset.sum_nonneg fun k _ => mul_nonneg hc20.le (hY95a k)
      have : 0 ≤ ∑ k : Fin d, c3 * Y96 k a :=
        Finset.sum_nonneg fun k _ => mul_nonneg hc30.le (hY96a k)
      have := mul_nonneg hc10.le hX93a
      linarith
    -- (9.96): `|h′_k| ≤ 2^d(24 + d)t′⁻¹ Y96_k`
    have hh'le : ∀ k, |h' k| ≤ Bd * t'⁻¹ * Y96 k a := by
      intro k
      have h1 := abs_heatAverageTimeDeriv_le (f k) ht'0 y
      have hlin : ∫⁻ x, ENNReal.ofReal (|f k x - correctorHeatAverage (f k) t' y| *
          euclideanHeatKernel (2 * t') (x - y)) = ENNReal.ofReal (Y96 k a) := by
        rw [hY96e k]
        exact (ofReal_integral_eq_lintegral_ofReal (h96a' k)
          (Eventually.of_forall fun z => mul_nonneg (abs_nonneg _) (hE2 z))).symm
      rw [hlin, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 ^ d * ((24 + d) / t') by positivity)] at h1
      have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (hY96a k))).1 h1
      calc |h' k| = |heatAverageTimeDeriv (f k) t' y| := rfl
        _ ≤ 2 ^ d * ((24 + d) / t') * Y96 k a := h2
        _ = Bd * t'⁻¹ * Y96 k a := by rw [hBd]; ring
    -- the identity (9.92) with the term of erratum E-9.92-m
    have hid : ∀ z, deriv (fun τ => twoScaleFirstMoment A (G a) f τ z y) t' - heatT A t' y z =
        -dot (deriv (fun τ => greenFirstMoment (G a) τ y) t')
            (gradient (homogenizedHeatKernel A t') (z - y)) -
          heatW A (G a) t' y z +
          ∑ k : Fin d, (f k z - hk k) * kernelCoeffBTime A (G a) y k t' z -
          ∑ k : Fin d, h' k * kernelCoeffB A (G a) y k t' z := fun z =>
      deriv_twoScaleFirstMoment_sub_heatT hsymm hA (G a) f y hm hh ht'0 z
    -- the weight of (9.93), (9.96)
    obtain ⟨hw1i, hw1le⟩ := integral_phiShort_mul_gauss_le (d := d) hα.1 hr ht'0 x y
    rw [hEE] at hw1le
    -- the pointwise bound
    have hR : ∀ z, |(deriv (fun τ => twoScaleFirstMoment A (G a) f τ z y) t' -
        heatT A t' y z + heatW A (G a) t' y z) * G a r x z| ≤
        (X93 a * CA') * (phiShort α t' (z - y) * greenGauss α r x z) +
          ∑ k : Fin d, c2 * (|f k z - hk k| * (phiShort β t' (z - y) * greenGauss α r x z)) +
          ∑ k : Fin d, (|h' k| * (Ca * q * CA')) *
            (phiShort α t' (z - y) * greenGauss α r x z) := by
      intro z
      have hgg : 0 ≤ greenGauss α r x z := (greenGauss_pos α hr x z).le
      have hGle : |G a r x z| ≤ CA' * greenGauss α r x z :=
        (hCA a (G a) (DxG a) (DyG a) (hG.family.green a) r hr x z).trans
          (mul_le_mul_of_nonneg_right (by rw [hCA']; linarith) hgg)
      have hφα := phiShort_nonneg α ht'0 (z - y)
      have hφβ := phiShort_nonneg β ht'0 (z - y)
      have h2 : ∀ k, |(f k z - hk k) * kernelCoeffBTime A (G a) y k t' z| ≤
          |f k z - hk k| * (Cb * p * phiShort β t' (z - y)) := by
        intro k
        have hQ : Real.sqrt t' ^ 3 * |kernelCoeffBTime A (G a) y k t' z| ≤
            C9b * phiShort β t' (z - y) := ((hC9b P G DxG DyG hG a t' ht'0 y z).2 k).2
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |kernelCoeffBTime A (G a) y k t' z|
            = p * (Real.sqrt t' ^ 3 * |kernelCoeffBTime A (G a) y k t' z|) := by
              rw [← mul_assoc, hp1, one_mul]
          _ ≤ p * (C9b * phiShort β t' (z - y)) := mul_le_mul_of_nonneg_left hQ hp0.le
          _ ≤ p * (Cb * phiShort β t' (z - y)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by rw [hCb]; linarith) hφβ)
                hp0.le
          _ = _ := by ring
      have h3 : ∀ k, |h' k * kernelCoeffB A (G a) y k t' z| ≤
          |h' k| * (Ca * q * phiShort α t' (z - y)) := by
        intro k
        have hQ : Real.sqrt t' * |kernelCoeffB A (G a) y k t' z| ≤
            C9a * phiShort α t' (z - y) := ((hC9a P G DxG DyG hG a t' ht'0 y z).2 k).1
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc |kernelCoeffB A (G a) y k t' z|
            = q * (Real.sqrt t' * |kernelCoeffB A (G a) y k t' z|) := by
              rw [← mul_assoc, hq1, one_mul]
          _ ≤ q * (C9a * phiShort α t' (z - y)) := mul_le_mul_of_nonneg_left hQ hq0.le
          _ ≤ q * (Ca * phiShort α t' (z - y)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by rw [hCa]; linarith) hφα)
                hq0.le
          _ = _ := by ring
      rw [hid z]
      set T1 := dot (deriv (fun τ => greenFirstMoment (G a) τ y) t')
        (gradient (homogenizedHeatKernel A t') (z - y)) with hT1
      set S3 := ∑ k : Fin d, (f k z - hk k) * kernelCoeffBTime A (G a) y k t' z with hS3
      set S4 := ∑ k : Fin d, h' k * kernelCoeffB A (G a) y k t' z with hS4
      have h1 : |T1| ≤ X93 a * phiShort α t' (z - y) := hX93pt a z
      have e3 : |S3| ≤ ∑ k : Fin d, |f k z - hk k| * (Cb * p * phiShort β t' (z - y)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => h2 k)
      have e4 : |S4| ≤ ∑ k : Fin d, |h' k| * (Ca * q * phiShort α t' (z - y)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => h3 k)
      have e1 : |-T1 + S3| ≤ |T1| + |S3| := by
        have := abs_add_le (-T1) S3
        rwa [abs_neg] at this
      have e0 := abs_sub (-T1 + S3) S4
      have hsum : |-T1 + S3 - S4| ≤ X93 a * phiShort α t' (z - y) +
          ∑ k : Fin d, |f k z - hk k| * (Cb * p * phiShort β t' (z - y)) +
          ∑ k : Fin d, |h' k| * (Ca * q * phiShort α t' (z - y)) := by
        linarith
      have hnn : 0 ≤ X93 a * phiShort α t' (z - y) +
          ∑ k : Fin d, |f k z - hk k| * (Cb * p * phiShort β t' (z - y)) +
          ∑ k : Fin d, |h' k| * (Ca * q * phiShort α t' (z - y)) :=
        (abs_nonneg _).trans hsum
      calc |(-T1 - heatW A (G a) t' y z + S3 - S4 + heatW A (G a) t' y z) * G a r x z|
          = |-T1 + S3 - S4| * |G a r x z| := by rw [abs_mul]; congr 2; ring
        _ ≤ (X93 a * phiShort α t' (z - y) +
              ∑ k : Fin d, |f k z - hk k| * (Cb * p * phiShort β t' (z - y)) +
              ∑ k : Fin d, |h' k| * (Ca * q * phiShort α t' (z - y))) *
            (CA' * greenGauss α r x z) := mul_le_mul hsum hGle (abs_nonneg _) hnn
        _ = _ := by
            rw [add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
            congr 1
            congr 1
            · ring
            · exact Finset.sum_congr rfl fun k _ => by rw [hc2]; ring
            · exact Finset.sum_congr rfl fun k _ => by ring
    -- integrability
    have hGi := SemigroupRegularity.integrable_green_snd (hG.family.green a) hr x
    obtain ⟨hTc, MT, hMT⟩ := heatT_bounded hsymm hA hΛ0 ht'0 y
    obtain ⟨hDc, MD, hMD⟩ := divMulVecGrad_firstMoment_bounded hsymm hA hΛ0 (G a) ht'0 y
    have hWe : heatW A (G a) t' y = fun z => heatT A t' y z -
        divMulVecGrad A (fun x' => firstMomentHeatKernel A (G a) t' x' y) z := by
      funext z
      rw [divMulVecGrad_firstMoment hsymm hA (G a) ht'0 y z]
      ring
    have hWi : Integrable fun z => heatW A (G a) t' y z * G a r x z := by
      rw [hWe]
      exact hGi.bdd_mul (hTc.sub hDc).aestronglyMeasurable (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add (hMT z) (hMD z)))
    have ha1i : Integrable fun z =>
        (X93 a * CA') * (phiShort α t' (z - y) * greenGauss α r x z) := hw1i.const_mul _
    have ha2i : Integrable fun z => ∑ k : Fin d,
        c2 * (|f k z - hk k| * (phiShort β t' (z - y) * greenGauss α r x z)) :=
      integrable_finsetSum _ fun k _ => (h95a' k).const_mul _
    have ha3i : Integrable fun z => ∑ k : Fin d, (|h' k| * (Ca * q * CA')) *
        (phiShort α t' (z - y) * greenGauss α r x z) :=
      integrable_finsetSum _ fun k _ => hw1i.const_mul _
    have ha12 : Integrable fun z =>
        (X93 a * CA') * (phiShort α t' (z - y) * greenGauss α r x z) +
        ∑ k : Fin d, c2 * (|f k z - hk k| * (phiShort β t' (z - y) * greenGauss α r x z)) :=
      ha1i.add ha2i
    have hMi : Integrable fun z =>
        (X93 a * CA') * (phiShort α t' (z - y) * greenGauss α r x z) +
        ∑ k : Fin d, c2 * (|f k z - hk k| * (phiShort β t' (z - y) * greenGauss α r x z)) +
        ∑ k : Fin d, (|h' k| * (Ca * q * CA')) *
          (phiShort α t' (z - y) * greenGauss α r x z) :=
      ha12.add ha3i
    -- the integral of the majorant
    have s2 : ∫ z, ∑ k : Fin d,
        c2 * (|f k z - hk k| * (phiShort β t' (z - y) * greenGauss α r x z)) =
        ∑ k : Fin d, c2 * Y95 k a :=
      (integral_finsetSum Finset.univ fun k _ => (h95a' k).const_mul c2).trans
        (Finset.sum_congr rfl fun k _ => by rw [hY95e k]; exact integral_const_mul _ _)
    have s3 : ∫ z, ∑ k : Fin d, (|h' k| * (Ca * q * CA')) *
        (phiShort α t' (z - y) * greenGauss α r x z) =
        ∑ k : Fin d, (|h' k| * (Ca * q * CA')) *
          ∫ z, phiShort α t' (z - y) * greenGauss α r x z :=
      (integral_finsetSum Finset.univ fun k _ => hw1i.const_mul _).trans
        (Finset.sum_congr rfl fun k _ => integral_const_mul _ _)
    have s1 : ∫ z, (X93 a * CA') * (phiShort α t' (z - y) * greenGauss α r x z) =
        (X93 a * CA') * ∫ z, phiShort α t' (z - y) * greenGauss α r x z :=
      integral_const_mul _ _
    have hMint : ∫ z, ((X93 a * CA') * (phiShort α t' (z - y) * greenGauss α r x z) +
        ∑ k : Fin d, c2 * (|f k z - hk k| * (phiShort β t' (z - y) * greenGauss α r x z)) +
        ∑ k : Fin d, (|h' k| * (Ca * q * CA')) *
          (phiShort α t' (z - y) * greenGauss α r x z)) ≤
        c1 * X93 a + ∑ k : Fin d, c2 * Y95 k a + ∑ k : Fin d, c3 * Y96 k a := by
      rw [integral_add ha12 ha3i, integral_add ha1i ha2i, s1, s2, s3]
      have b1 : (X93 a * CA') * ∫ z, phiShort α t' (z - y) * greenGauss α r x z ≤
          c1 * X93 a := by
        calc (X93 a * CA') * ∫ z, phiShort α t' (z - y) * greenGauss α r x z
            ≤ (X93 a * CA') * (K0 * E) :=
              mul_le_mul_of_nonneg_left hw1le (mul_nonneg hX93a hCA'0.le)
          _ = c1 * X93 a := by rw [hc1]; ring
      have b3 : ∑ k : Fin d, (|h' k| * (Ca * q * CA')) *
          ∫ z, phiShort α t' (z - y) * greenGauss α r x z ≤
          ∑ k : Fin d, c3 * Y96 k a := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hk3 : 0 ≤ Ca * q * CA' := by positivity
        calc |h' k| * (Ca * q * CA') * ∫ z, phiShort α t' (z - y) * greenGauss α r x z
            ≤ (Bd * t'⁻¹ * Y96 k a) * (Ca * q * CA') * (K0 * E) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hh'le k) hk3) hw1le
                (integral_nonneg fun z => mul_nonneg (phiShort_nonneg α ht'0 _)
                  (greenGauss_pos α hr x z).le)
                (mul_nonneg (mul_nonneg (by positivity) (hY96a k)) hk3)
          _ = Bd * Ca * (t'⁻¹ * q) * CA' * K0 * E * Y96 k a := by ring
          _ = c3 * Y96 k a := by rw [hc3, hp2, hqdef]
      linarith
    -- the case distinction on the integrability of the integrand
    show |∫ z, (deriv (fun τ => twoScaleFirstMoment A (G a) f τ z y) t' -
        heatT A t' y z) * G a r x z| ≤
      c1 * X93 a + X91 a + ∑ k : Fin d, c2 * Y95 k a + ∑ k : Fin d, c3 * Y96 k a
    by_cases hFi : Integrable fun z => (deriv (fun τ => twoScaleFirstMoment A (G a) f τ z y) t' -
        heatT A t' y z) * G a r x z
    · have hRi : Integrable fun z => (deriv (fun τ => twoScaleFirstMoment A (G a) f τ z y) t' -
          heatT A t' y z + heatW A (G a) t' y z) * G a r x z :=
        (hFi.add hWi).congr (Eventually.of_forall fun z => by simp only [Pi.add_apply]; ring)
      have e : ∫ z, (deriv (fun τ => twoScaleFirstMoment A (G a) f τ z y) t' -
          heatT A t' y z) * G a r x z =
          (∫ z, (deriv (fun τ => twoScaleFirstMoment A (G a) f τ z y) t' -
            heatT A t' y z + heatW A (G a) t' y z) * G a r x z) -
          ∫ z, heatW A (G a) t' y z * G a r x z := by
        rw [← integral_sub hRi hWi]
        exact integral_congr_ae (Eventually.of_forall fun z => by simp only [sub_eq_add_neg]; ring)
      rw [e]
      have hRle : ∫ z, |(deriv (fun τ => twoScaleFirstMoment A (G a) f τ z y) t' -
          heatT A t' y z + heatW A (G a) t' y z) * G a r x z| ≤
          ∫ z, ((X93 a * CA') * (phiShort α t' (z - y) * greenGauss α r x z) +
            ∑ k : Fin d, c2 * (|f k z - hk k| * (phiShort β t' (z - y) * greenGauss α r x z)) +
            ∑ k : Fin d, (|h' k| * (Ca * q * CA')) *
              (phiShort α t' (z - y) * greenGauss α r x z)) :=
        integral_mono hRi.abs hMi hR
      have hab : |∫ z, (deriv (fun τ => twoScaleFirstMoment A (G a) f τ z y) t' -
          heatT A t' y z + heatW A (G a) t' y z) * G a r x z| ≤
          ∫ z, |(deriv (fun τ => twoScaleFirstMoment A (G a) f τ z y) t' -
            heatT A t' y z + heatW A (G a) t' y z) * G a r x z| :=
        abs_integral_le_integral_abs
      have e0 := abs_sub (∫ z, (deriv (fun τ => twoScaleFirstMoment A (G a) f τ z y) t' -
          heatT A t' y z + heatW A (G a) t' y z) * G a r x z)
        (∫ z, heatW A (G a) t' y z * G a r x z)
      linarith
    · rw [integral_undef hFi, abs_zero]
      exact hXa
  · -- the stochastic bound
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have b93 : AEOsBound P (fun a => c1 * X93 a) s (c1 * (D93 * p)) :=
      (hX93.mono_scale (mul_le_mul_of_nonneg_right (le_max_left _ _) hp0.le)).const_mul hc10
    have hp91 : t' ^ (-((3 : ℕ) : ℝ) / 2) = p := by
      rw [hpdef]; norm_num
    have b91 : AEOsBound P X91 s (D91 * L * p * E) := by
      refine hX91.mono_scale ?_
      have e : C91 * dimLog d (1 + t') * t' ^ (-((3 : ℕ) : ℝ) / 2) * T ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq (x - y) / (4 * T)) = C91 * L * p * E := by
        rw [hp91, hEdef, hLdef]; ring
      exact (le_of_eq e).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hL.le) hp0.le) hE0.le)
    have b95 : AEOsBound P (fun a => ∑ k : Fin d, c2 * Y95 k a) s
        (∑ _k : Fin d, c2 * (C95 * L * E)) :=
      aeOsBound_finset_sum Finset.univ hne hs1 fun k _ => by
        have h := ((h95k k).2).const_mul hc20
        rw [hEE] at h
        exact h
    have b96 : AEOsBound P (fun a => ∑ k : Fin d, c3 * Y96 k a) s
        (∑ _k : Fin d, c3 * (C96 * L)) :=
      aeOsBound_finset_sum Finset.univ hne hs1 fun k _ => ((h96k k).2).const_mul hc30
    have htot := (((b93.add b91 hs1).add b95 hs1).add b96 hs1).mono_exponent hσ.1
      (le_max_left σ 1)
    refine htot.mono_scale ?_
    have hθ : c1 * (D93 * p) + D91 * L * p * E + ∑ _k : Fin d, c2 * (C95 * L * E) +
        ∑ _k : Fin d, c3 * (C96 * L) ≤ Ctot * L * p * E := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have t1 : c1 * (D93 * p) ≤ CA' * K0 * D93 / l₀ * L * p * E := by
        have h1 : 1 ≤ L / l₀ := (one_le_div hl₀0).2 hlL
        have h0 : 0 ≤ CA' * K0 * D93 * p * E := by positivity
        calc c1 * (D93 * p) = CA' * K0 * D93 * p * E * 1 := by rw [hc1]; ring
          _ ≤ CA' * K0 * D93 * p * E * (L / l₀) := mul_le_mul_of_nonneg_left h1 h0
          _ = _ := by ring
      have t3 : (d : ℝ) * (c2 * (C95 * L * E)) = (d : ℝ) * (Cb * CA' * C95) * L * p * E := by
        rw [hc2]; ring
      have t4 : (d : ℝ) * (c3 * (C96 * L)) =
          (d : ℝ) * (Bd * Ca * CA' * K0 * C96) * L * p * E := by
        rw [hc3]; ring
      have t5 : Ctot * L * p * E = CA' * K0 * D93 / l₀ * L * p * E + D91 * L * p * E +
          (d : ℝ) * (Cb * CA' * C95) * L * p * E +
          (d : ℝ) * (Bd * Ca * CA' * K0 * C96) * L * p * E := by
        rw [hCtot]; ring
      linarith [t1, t3, t4, t5]
    calc κ * (c1 * (D93 * p) + D91 * L * p * E + ∑ _k : Fin d, c2 * (C95 * L * E) +
          ∑ _k : Fin d, c3 * (C96 * L))
        ≤ κ * (Ctot * L * p * E) := mul_le_mul_of_nonneg_left hθ hκ0.le
      _ = κ * Ctot * dimLog d (1 + t') * t' ^ (-(3 / 2 : ℝ)) * T ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * T)) := by
          rw [hEdef, hLdef, hpdef]; ring

end Lemma919

end QSH
