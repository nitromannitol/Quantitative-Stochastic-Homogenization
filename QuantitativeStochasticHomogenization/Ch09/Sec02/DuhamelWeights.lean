import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationTail
import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationInitial
import QuantitativeStochasticHomogenization.Ch09.Sec02.DuhamelStatement

/-!
# The Duhamel identity b20: weighted bounds (piece D1 of card c80p)

Filled gap: the proof of the Duhamel identity for the two-scale class, named input b20
(`duhamelTwoScale_statement`), behind (9.74) (AKM.txt 23340–23353) and (9.84) (AKM.txt
23676–23693). The book states (9.74) and (9.84) without proof ("by an integration by parts —
passing the parabolic operator from K̃ to P and using that P is a solution").

This file gives the Gaussian-weighted `L²` bounds of the Green gradient `∇_zP(t, x, z)` that the
pairings of a function of the two-scale class with `P` rest on:

* `lintegral_weight_le_of_ball`: if `∫_{B_ρ(y')} q ≤ B(y')` for every `y'` and `w ≤ v(y')` on
  `B_ρ(y')`, then `|B_ρ| ∫ w q ≤ ∫ v B` (averaging over the centres; the weight `e^{|z|}` of
  `CorrectorRepresentation.lintegral_expWeight_le_of_ball` replaced by a general one);
* `exists_lintegral_gaussWeight_gradY_le`: for every `t > 0` and `x`,
  `∫ e^{β|z - x|²/t} |∇_zP(t, x, z)|² dz ≤ C t^{-d/2-1}`, with `β, C` depending on `d, Λ` only
  (from (9.9), `exists_greenGradient_ball_bound`);
* `exists_lintegral_gaussWeight_gradY_le_Icc`: for `0 < t₁ ≤ t ≤ t₂`,
  `∫ e^{γ|z|²} |∇_zP(t, x, z)|² dz ≤ M`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace Duhamel

variable {d : ℕ}

/-- **Averaging over the centres with a weight**: if `∫_{B_ρ(y')} q ≤ B(y')` for every `y'` and
`w(z) ≤ v(y')` for `z ∈ B_ρ(y')`, then `|B_ρ| ∫ w q ≤ ∫ v(y') B(y') dy'`. -/
theorem lintegral_weight_le_of_ball {q w v : Vec d → ℝ} (hq : Measurable q) (hw : Measurable w)
    (hw0 : ∀ z, 0 ≤ w z) {ρ : ℝ} (hρ : 0 < ρ) (hwv : ∀ y' z, z ∈ ball y' ρ → w z ≤ v y')
    {B : Vec d → ℝ≥0∞} (hb : ∀ y', ∫⁻ z in ball y' ρ, ENNReal.ofReal (q z) ≤ B y') :
    volume (ball (0 : Vec d) ρ) * ∫⁻ z, ENNReal.ofReal (w z * q z) ≤
      ∫⁻ y', ENNReal.ofReal (v y') * B y' := by
  have hm : Measurable (fun z : Vec d => ENNReal.ofReal (w z * q z)) :=
    (hw.mul hq).ennreal_ofReal
  rw [← lintegral_lintegral_ball _ hm hρ]
  refine lintegral_mono fun y' => ?_
  calc ∫⁻ z in ball y' ρ, ENNReal.ofReal (w z * q z)
      ≤ ∫⁻ z in ball y' ρ, ENNReal.ofReal (v y') * ENNReal.ofReal (q z) := by
        refine setLIntegral_mono' (measurableSet_ball y' ρ) fun z hz => ?_
        rcases le_or_gt 0 (q z) with hq0 | hq0
        · rw [← ENNReal.ofReal_mul ((hw0 z).trans (hwv y' z hz))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hwv y' z hz) hq0)
        · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hw0 z) hq0.le)]
          exact bot_le
    _ = ENNReal.ofReal (v y') * ∫⁻ z in ball y' ρ, ENNReal.ofReal (q z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (v y') * B y' := by
        gcongr
        exact hb y'

/-- `|z - x|² ≤ 2|y' - x|² + 2|z - y'|²`. -/
theorem euclideanSq_sub_le_two_mul (x y' z : Vec d) :
    euclideanSq (z - x) ≤ 2 * euclideanSq (y' - x) + 2 * euclideanSq (z - y') := by
  have h := euclideanNorm_add_le_add (z - y') (y' - x)
  rw [show z - y' + (y' - x) = z - x by abel] at h
  rw [← sq_euclideanNorm, ← sq_euclideanNorm, ← sq_euclideanNorm]
  have h0 := euclideanNorm_nonneg (z - x)
  nlinarith [sq_nonneg (euclideanNorm (z - y') - euclideanNorm (y' - x)),
    euclideanNorm_nonneg (z - y'), euclideanNorm_nonneg (y' - x)]

section Green

variable {Λ : ℝ}

/-- **The Gaussian-weighted `L²` bound of the Green gradient** (from (9.9), AKM.txt 21667–21675,
`exists_greenGradient_ball_bound`): there are `β, C > 0` depending on `d, Λ` such that for every
`t > 0` and `x`, `∫ e^{β|z - x|²/t} |∇_zP(t, x, z)|² dz ≤ C t^{-d/2-1}`. -/
theorem exists_lintegral_gaussWeight_gradY_le (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) :
    ∃ β : ℝ, 0 < β ∧ ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ)
      (G : ℝ → Vec d → Vec d → ℝ) (DxG D : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a G DxG D →
      Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2) →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x)) →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d,
        ∫⁻ z, ENNReal.ofReal (Real.exp (β * euclideanSq (z - x) / t) * euclideanSq (D t x z)) ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1)) := by
  obtain ⟨K, hK, hb⟩ := exists_greenGradient_ball_bound hE1 hΛ
  have hΛ0 : 0 < Λ := by linarith
  set α : ℝ := (2 * Λ)⁻¹ with hα
  have hα0 : 0 < α := by positivity
  set β : ℝ := α / 16 with hβ
  have hβ0 : 0 < β := by positivity
  set c : ℝ := 3 * α / 8 with hc
  have hc0 : 0 < c := by positivity
  set C : ℝ := K ^ 2 * Real.exp (β / 8) * (Real.pi / c) ^ ((d : ℝ) / 2) with hC
  have hC0 : 0 < C := by positivity
  refine ⟨β, hβ0, C, hC0, fun a G DxG D hG hm hY t ht x => ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set ρ := Real.sqrt t / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  set V := volume.real (ball (0 : Vec d) ρ) with hV
  have hV0 : 0 < V := volume_real_ball_pos 0 hρ0
  have hVe : volume (ball (0 : Vec d) ρ) = ENNReal.ofReal V := by
    rw [hV, measureReal_def, ENNReal.ofReal_toReal (volume_ball_ne_top' 0 ρ)]
  have hDm : Measurable (fun z => euclideanSq (D t x z)) :=
    continuous_euclideanSq.measurable.comp (hm.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  set w : Vec d → ℝ := fun z => Real.exp (β * euclideanSq (z - x) / t) with hw
  set v : Vec d → ℝ := fun y' => Real.exp (2 * β * euclideanSq (y' - x) / t) * Real.exp (β / 8)
    with hv
  have hwm : Measurable w :=
    (Real.continuous_exp.comp ((continuous_const.mul (continuous_euclideanSq.comp
      (continuous_id.sub continuous_const))).div_const t)).measurable
  have hwv : ∀ y' z, z ∈ ball y' ρ → w z ≤ v y' := by
    intro y' z hz
    have h1 := euclideanSq_sub_le_two_mul x y' z
    have h2 : euclideanNorm (z - y') < ρ := hz
    have h3 : euclideanSq (z - y') ≤ t / 16 := by
      rw [← sq_euclideanNorm]
      have h4 : ρ ^ 2 = t / 16 := by
        rw [hρ, div_pow, Real.sq_sqrt ht.le]
        norm_num
      have h5 := euclideanNorm_nonneg (z - y')
      nlinarith
    show Real.exp (β * euclideanSq (z - x) / t) ≤
      Real.exp (2 * β * euclideanSq (y' - x) / t) * Real.exp (β / 8)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [div_add' _ _ _ ht.ne', div_le_div_iff_of_pos_right ht]
    nlinarith
  have hball := lintegral_weight_le_of_ball hDm hwm (fun z => (Real.exp_pos _).le) hρ0 hwv
    (fun y' => hb a G DxG D hG hm hY t ht x y')
  -- the right side is a Gaussian integral
  set g : Vec d → ℝ := fun y' => t ^ (-(d : ℝ) / 2) * Real.exp (-c * euclideanSq (x - y') / t)
    with hg
  obtain ⟨hgi, hgv⟩ := CorrectorRepresentation.integral_gauss_rpow (d := d) hc0 ht x
  set A : ℝ := V * (K ^ 2 * Real.exp (β / 8) * t ^ (-(d : ℝ) / 2) / t) with hA
  have hA0 : 0 ≤ A := by positivity
  have hpt : ∀ y', ENNReal.ofReal (v y') * ENNReal.ofReal (V * (K * t ^ (-(d : ℝ) / 2) *
      Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - y') / (4 * t)) / Real.sqrt t) ^ 2) =
      ENNReal.ofReal A * ENNReal.ofReal (g y') := by
    intro y'
    rw [← ENNReal.ofReal_mul (by rw [hv]; positivity), ← ENNReal.ofReal_mul hA0]
    congr 1
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hE : Real.exp (2 * β * euclideanSq (y' - x) / t) *
        Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - y') / (4 * t)) ^ 2 =
        Real.exp (-c * euclideanSq (x - y') / t) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, euclideanSq_sub_comm y' x]
      congr 1
      rw [hβ, hc, hα]
      field_simp
      ring
    rw [hv, hA, hg]
    calc Real.exp (2 * β * euclideanSq (y' - x) / t) * Real.exp (β / 8) *
          (V * (K * t ^ (-(d : ℝ) / 2) *
            Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - y') / (4 * t)) / Real.sqrt t) ^ 2)
        = V * (K ^ 2 * Real.exp (β / 8) * t ^ (-(d : ℝ) / 2) / Real.sqrt t ^ 2) *
          (t ^ (-(d : ℝ) / 2) * (Real.exp (2 * β * euclideanSq (y' - x) / t) *
            Real.exp (-(2 * Λ)⁻¹ * euclideanSq (x - y') / (4 * t)) ^ 2)) := by
          field_simp
      _ = _ := by rw [hE, hsq]
  have hgnn : ∀ y', 0 ≤ g y' := fun y' => by rw [hg]; positivity
  have hJ : ∫⁻ y', ENNReal.ofReal (g y') = ENNReal.ofReal ((Real.pi / c) ^ ((d : ℝ) / 2)) := by
    rw [← hgv]
    exact (ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hgnn)).symm
  have h1 : ENNReal.ofReal V * ∫⁻ z, ENNReal.ofReal (w z * euclideanSq (D t x z)) ≤
      ENNReal.ofReal V * ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1)) := by
    calc ENNReal.ofReal V * ∫⁻ z, ENNReal.ofReal (w z * euclideanSq (D t x z))
        = volume (ball (0 : Vec d) ρ) * ∫⁻ z, ENNReal.ofReal (w z * euclideanSq (D t x z)) := by
          rw [hVe]
      _ ≤ _ := hball
      _ = ∫⁻ y', ENNReal.ofReal A * ENNReal.ofReal (g y') := lintegral_congr hpt
      _ = ENNReal.ofReal A * ENNReal.ofReal ((Real.pi / c) ^ ((d : ℝ) / 2)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hJ]
      _ = ENNReal.ofReal V * ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1)) := by
          rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul hV0.le, Real.rpow_sub_one ht.ne',
            hA, hC]
          congr 1
          ring
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hV0).ne' ENNReal.ofReal_ne_top).1 h1

/-- **The Gaussian-weighted `L²` bound of the Green gradient on a compact time interval**: for
`0 < t₁ ≤ t ≤ t₂` and `x`, there are `γ > 0` and `M` with
`∫ e^{γ|z|²} |∇_zP(t, x, z)|² dz ≤ M`. -/
theorem exists_lintegral_gaussWeight_gradY_le_Icc (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ}
    {DxG D : ℝ → Vec d → Vec d → Vec d} (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (x : Vec d) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h12 : t₁ ≤ t₂) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ M : ℝ, ∀ t ∈ Icc t₁ t₂,
      ∫⁻ z, ENNReal.ofReal (Real.exp (γ * euclideanSq z) * euclideanSq (D t x z)) ≤
        ENNReal.ofReal M := by
  obtain ⟨β, hβ, C, hC, hb⟩ := exists_lintegral_gaussWeight_gradY_le hE1 hΛ
  have ht₂ : 0 < t₂ := ht₁.trans_le h12
  set γ : ℝ := β / (4 * t₂) with hγ
  have hγ0 : 0 < γ := by positivity
  refine ⟨γ, hγ0, Real.exp (2 * γ * euclideanSq x) * (C * t₁ ^ (-(d : ℝ) / 2 - 1)),
    fun t ht => ?_⟩
  have ht0 : 0 < t := ht₁.trans_le ht.1
  have hpt : ∀ z, Real.exp (γ * euclideanSq z) * euclideanSq (D t x z) ≤
      Real.exp (2 * γ * euclideanSq x) *
        (Real.exp (β * euclideanSq (z - x) / t) * euclideanSq (D t x z)) := by
    intro z
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (zero_le_euclideanSq _)
    have h1 := euclideanSq_sub_le_two_mul (0 : Vec d) x z
    rw [sub_zero, sub_zero] at h1
    have hS := zero_le_euclideanSq (z - x)
    have h2 : 2 * γ * euclideanSq (z - x) ≤ β * euclideanSq (z - x) / t := by
      have e : 2 * γ * euclideanSq (z - x) = β * euclideanSq (z - x) / (2 * t₂) := by
        rw [hγ]; field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) ht0 (by linarith [ht.2])
    have h3 : γ * euclideanSq z ≤ γ * (2 * euclideanSq x + 2 * euclideanSq (z - x)) :=
      mul_le_mul_of_nonneg_left h1 hγ0.le
    linarith
  calc ∫⁻ z, ENNReal.ofReal (Real.exp (γ * euclideanSq z) * euclideanSq (D t x z))
      ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (2 * γ * euclideanSq x)) *
          ENNReal.ofReal (Real.exp (β * euclideanSq (z - x) / t) * euclideanSq (D t x z)) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal (Real.exp (2 * γ * euclideanSq x)) *
          ∫⁻ z, ENNReal.ofReal (Real.exp (β * euclideanSq (z - x) / t) *
            euclideanSq (D t x z)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (2 * γ * euclideanSq x)) *
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1)) := by
        gcongr
        exact hb a G DxG D hG hm hY t ht0 x
    _ ≤ ENNReal.ofReal (Real.exp (2 * γ * euclideanSq x) * (C * t₁ ^ (-(d : ℝ) / 2 - 1))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ?_ hC.le) (Real.exp_pos _).le)
        exact Real.rpow_le_rpow_of_nonpos ht₁ ht.1 (by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          linarith)

end Green

end Duhamel

end QSH
