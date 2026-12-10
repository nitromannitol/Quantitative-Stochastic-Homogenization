import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Iteration
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38IOne
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination

/-!
# Lemma 3.17: the steps of (3.88)

The deterministic steps of the proof of (3.88) from statement `(i)₁` of Theorem 3.8. Fix `r` and
apply `(i)₁` to `u := ℓ_e + φ_e - (φ_e)_{B_r} ∈ A₁`, which gives `p = c + q·x ∈ Ā₁` with
`‖u - p‖_{L̲²(B_R)} ≤ A R^{-δ} ‖p‖_{L̲²(B_R)}` for every `R ≥ X`.

* `slope_eq_of_approx`: the slope `q` of `p` is `e`. In the book the corrector `φ_e` is defined
  through the bijection of Lemma 3.16 between `A₁` and `Ā₁`, so that `p = ℓ_e` up to a constant;
  here the corrector carries the sublinearity of `φ_e`, and `q = e` follows from it.
* `sqrt_ballOscillation_le_of_approx`: with `q = e`, at `R = r`,
  `‖φ_e - (φ_e)_{B_r}‖_{L̲²(B_r)} ≤ 2 A r^{1-δ}` once `A r^{-δ} ≤ ½`, which is (3.88).
-/

open MeasureTheory Filter Set Topology

namespace QSH

variable {d : ℕ}

open Lemma415Energy

/-- **The slope in `(i)₁` for the corrected affine function.** If `φ` has sublinear oscillation
and `‖ℓ_e + φ - m - (c + q·x)‖_{L̲²(B_R)} ≤ A R^{-δ} ‖c + q·x‖_{L̲²(B_R)}` for every `R ≥ X`, then
`q = e`.

FORM (checked lc-chk3, qa-0r24b): the book defines `φ_e` through the bijection of Lemma 3.16
(AKM 6937-6946), so there `p = ℓ_e + c` by definition; the library's `Corrector` carries the
characterization (membership in `A₁`, sublinearity) instead, and `q = e` is derived here by the
book's uniqueness argument for that bijection. -/
theorem slope_eq_of_approx {φ : Vec d → ℝ}
    (hφ : ∀ R : ℝ, 0 < R → MemLp φ 2 (volume.restrict (ball 0 R)))
    (hsub : Tendsto (fun R : ℝ => R⁻¹ * Real.sqrt (ballOscillation φ R)) atTop (𝓝 0))
    {e q : Vec d} {m c A δ X : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (h : ∀ R : ℝ, X ≤ R →
      scalarRms volume (ball 0 R) (fun x => (dot e x + φ x - m) - (c + dot q x)) ≤
        A * R ^ (-δ) * scalarRms volume (ball 0 R) (fun x => c + dot q x)) :
    q = e := by
  set N := euclideanNorm (e - q) with hNdef
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hbound : ∀ R : ℝ, max X 1 ≤ R → N ≤ 2 * 2 ^ d *
      (A * R ^ (-δ) * (|c| * R⁻¹ + euclideanNorm q) + R⁻¹ * Real.sqrt (ballOscillation φ R)) := by
    intro R hR
    have hR0 : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hR)
    set K := (⨍ y in ball 0 R, φ y) - m - c
    have hlow := le_scalarRms_affine_sq 0 (e - q) K hR0
    have hfun : (fun y => K + dot (e - q) (y - 0)) =
        fun y => ((dot e y + φ y - m) - (c + dot q y)) - (φ y - ⨍ z in ball 0 R, φ z) := by
      funext y
      rw [sub_zero, dot_sub_left]
      ring
    rw [hfun] at hlow
    have hm1 : MemLp (fun y => (dot e y + φ y - m) - (c + dot q y)) 2
        (volume.restrict (ball 0 R)) :=
      (((memLp_dot_ball e R).add (hφ R hR0)).sub (memLp_const m)).sub (memLp_affine_ball c q R)
    have hm2 : MemLp (fun y => φ y - ⨍ z in ball 0 R, φ z) 2 (volume.restrict (ball 0 R)) :=
      (hφ R hR0).sub (memLp_const _)
    have htri := scalarRms_sub_le hm1 hm2
    have hosc : scalarRms volume (ball 0 R) (fun y => φ y - ⨍ z in ball 0 R, φ z) =
        Real.sqrt (ballOscillation φ R) := rfl
    rw [hosc] at htri
    have hup := h R ((le_max_left _ _).trans hR)
    have hp : scalarRms volume (ball 0 R) (fun x => c + dot q x) ≤ |c| + R * euclideanNorm q := by
      have := scalarRms_affine_le 0 q c hR0
      simpa only [sub_zero] using this
    have hRd : 0 ≤ A * R ^ (-δ) := mul_nonneg hA (Real.rpow_nonneg hR0.le _)
    have hup' := hup.trans (mul_le_mul_of_nonneg_left hp hRd)
    set S := scalarRms volume (ball 0 R)
      (fun y => ((dot e y + φ y - m) - (c + dot q y)) - (φ y - ⨍ z in ball 0 R, φ z))
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have h4 : (0 : ℝ) < 4 ^ d := by positivity
    have hRN : R * N ≤ 2 * 2 ^ d * S := by
      have h1 : (R * N) ^ 2 ≤ 4 * 4 ^ d * S ^ 2 := by
        have := (div_le_iff₀ h4).mp hlow
        nlinarith [sq_nonneg K]
      have h2 : 4 * 4 ^ d * S ^ 2 = (2 * 2 ^ d * S) ^ 2 := by
        rw [show (4 : ℝ) ^ d = (2 ^ d) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        ring
      rw [h2] at h1
      have h3 : 0 ≤ 2 * 2 ^ d * S := by positivity
      nlinarith [mul_nonneg hR0.le hN0]
    have hRinv : 0 < R⁻¹ := inv_pos.mpr hR0
    have key : N ≤ R⁻¹ * (2 * 2 ^ d * S) := by
      rw [le_inv_mul_iff₀ hR0]
      exact hRN
    refine key.trans ?_
    have hS : S ≤ A * R ^ (-δ) * (|c| + R * euclideanNorm q) +
        Real.sqrt (ballOscillation φ R) := by
      have := htri
      linarith
    have e1 : R⁻¹ * (A * R ^ (-δ) * (|c| + R * euclideanNorm q) +
        Real.sqrt (ballOscillation φ R)) = A * R ^ (-δ) * (|c| * R⁻¹ + euclideanNorm q) +
        R⁻¹ * Real.sqrt (ballOscillation φ R) := by
      field_simp
    calc R⁻¹ * (2 * 2 ^ d * S) = 2 * 2 ^ d * (R⁻¹ * S) := by ring
      _ ≤ 2 * 2 ^ d * (R⁻¹ * (A * R ^ (-δ) * (|c| + R * euclideanNorm q) +
          Real.sqrt (ballOscillation φ R))) := by
        gcongr
      _ = _ := by rw [e1]
  have hlim : Tendsto (fun R : ℝ => 2 * 2 ^ d *
      (A * R ^ (-δ) * (|c| * R⁻¹ + euclideanNorm q) + R⁻¹ * Real.sqrt (ballOscillation φ R)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => R ^ (-δ)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hδ
    have h2 : Tendsto (fun R : ℝ => |c| * R⁻¹ + euclideanNorm q) atTop
        (𝓝 (|c| * 0 + euclideanNorm q)) :=
      (tendsto_inv_atTop_zero.const_mul _).add_const _
    have h3 := ((h1.const_mul A).mul h2).add hsub
    have h4 := h3.const_mul (2 * 2 ^ d)
    simpa only [mul_zero, zero_mul, zero_add, add_zero] using h4
  have hN : N ≤ 0 := ge_of_tendsto hlim (eventually_atTop.mpr ⟨max X 1, hbound⟩)
  have hsq : ∑ i, (e - q) i * (e - q) i = 0 := by
    have h0 : N = 0 := le_antisymm hN hN0
    rw [hNdef, euclideanNorm, Real.sqrt_eq_zero'] at h0
    exact le_antisymm h0 (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  have hi : ∀ i ∈ Finset.univ, (e - q) i * (e - q) i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).mp hsq
  funext i
  have := mul_self_eq_zero.mp (hi i (Finset.mem_univ _))
  rw [Pi.sub_apply, sub_eq_zero] at this
  exact this.symm

/-- **(3.88) at one radius.** If `|e| = 1`, `m = (φ)_{B_r}`, `A r^{-δ} ≤ ½` and
`‖ℓ_e + φ - m - (c + e·x)‖_{L̲²(B_r)} ≤ A r^{-δ} ‖c + e·x‖_{L̲²(B_r)}`, then
`‖φ - (φ)_{B_r}‖_{L̲²(B_r)} ≤ 2 A r^{-δ} r`.

The bound `|c| ≤ ‖u - p‖` and the absorption once `A r^{-δ} ≤ ½` are a fill of the printed
one-line step, as the print's `H` in (3.43). -/
theorem sqrt_ballOscillation_le_of_approx {φ : Vec d → ℝ} {e : Vec d} {r m c A δ : ℝ}
    (he : euclideanNorm e = 1) (hr : 0 < r) (hφ : MemLp φ 2 (volume.restrict (ball 0 r)))
    (hm : m = ⨍ y in ball 0 r, φ y) (hA : 0 ≤ A) (hε : A * r ^ (-δ) ≤ 1 / 2)
    (h : scalarRms volume (ball 0 r) (fun x => (dot e x + φ x - m) - (c + dot e x)) ≤
      A * r ^ (-δ) * scalarRms volume (ball 0 r) (fun x => c + dot e x)) :
    Real.sqrt (ballOscillation φ r) ≤ 2 * A * r ^ (-δ) * r := by
  set ε := A * r ^ (-δ) with hεdef
  have hε0 : 0 ≤ ε := mul_nonneg hA (Real.rpow_nonneg hr.le _)
  have hfun : (fun x => (dot e x + φ x - m) - (c + dot e x)) = fun x => φ x - (m + c) := by
    funext x
    ring
  rw [hfun] at h
  set F := scalarRms volume (ball 0 r) (fun x => φ x - (m + c))
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hp : scalarRms volume (ball 0 r) (fun x => c + dot e x) ≤ |c| + r := by
    have := scalarRms_affine_le 0 e c hr
    simpa only [sub_zero, he, mul_one] using this
  have hc : |c| ≤ F := by
    have hJ := abs_setAverage_le_scalarRms (volume_ball_ne_zero' 0 hr) (volume_ball_ne_top' 0 r)
      (f := fun x => φ x - (m + c)) (hφ.sub (memLp_const (m + c)))
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 r)
    have hav : ⨍ x in ball 0 r, (φ x - (m + c)) = -c := by
      have : NeZero (volume.restrict (ball (0 : Vec d) r)) :=
        ⟨by rw [Ne, Measure.restrict_eq_zero]; exact volume_ball_ne_zero' 0 hr⟩
      have h1 : ⨍ x in ball 0 r, (φ x - (m + c)) = (⨍ x in ball 0 r, φ x) - (m + c) := by
        have h := average_sub (μ := volume.restrict (ball (0 : Vec d) r))
          (hφ.integrable (by norm_num)) (integrable_const (m + c))
        have hc : ⨍ _ in ball (0 : Vec d) r, (m + c) = m + c := average_const _ _
        rw [hc] at h
        exact h
      rw [h1, ← hm]
      ring
    rw [hav, abs_neg] at hJ
    exact hJ
  have hosc : Real.sqrt (ballOscillation φ r) ≤ F := by
    have := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' 0 r) hφ (m + c)
    exact this
  have hFle : F ≤ ε * (F + r) :=
    h.trans (mul_le_mul_of_nonneg_left (hp.trans (by linarith)) hε0)
  have hF : F ≤ 2 * ε * r := by nlinarith [mul_le_mul_of_nonneg_right hε hF0]
  calc Real.sqrt (ballOscillation φ r) ≤ F := hosc
    _ ≤ 2 * ε * r := hF
    _ = 2 * A * r ^ (-δ) * r := by rw [hεdef]; ring

end QSH
