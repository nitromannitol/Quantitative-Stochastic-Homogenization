import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317OscillationGradient
import QuantitativeStochasticHomogenization.Ch11.Sec04.BallHolder
import QuantitativeStochasticHomogenization.AppC.BallIntegralContinuity
import QuantitativeStochasticHomogenization.Ch03.Sec03.ExcessIteration
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStepReduction
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientCentering
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch01.Sec05.HarmonicInterior
import QuantitativeStochasticHomogenization.Ch01.Sec05.SmoothCutoff
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Energy

/-!
# Remark 3.19: pointwise bounds for the first-order correctors

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Remark 3.19 (AKM 7082-7115): in the notation of Lemma 3.17 and after shrinking the exponent `β`,
for every `e ∈ ∂B₁` and `r ≥ X_s`,
`‖φ_e - (φ_e)_{B_r}‖_{L^∞(B_r)} ≤ C r^{1-β(d-s)}` (3.94).

The proof is the printed one.
* (3.95): the De Giorgi–Nash estimate (3.2) (`exists_ball_holder`, on a ball, `d ≥ 2`) for
  `w = ℓ_e + φ_e - (φ_e)_{B_{4r}}`, which solves `-∇·(a∇w) = 0`
  (`ae_exists_harmonicA1_correctedAffine`),
  on `B_{4r}`, with `‖w‖_{L̲²(B_{4r})} ≤ 4r + ‖φ_e - (φ_e)_{B_{4r}}‖_{L̲²(B_{4r})} ≤ Cr` by the
  triangle inequality and (3.85) (`lemma_3_17_oscillation_gradient`). Subtracting `ℓ_e` gives a
  representative `V` of `φ_e - (φ_e)_{B_{4r}}` on `B_{2r}` with
  `|V(x) - V(y)| ≤ C (ρ/r)^α r + ρ` for `|x - y| < ρ ≤ r`.
* (3.96): the interpolation of `L^∞` between `L²` and `C^{0,α}` (Exercise 3.20), in the form
  `|V(x₀)| ≤ (4r/ρ)^{d/2} ‖V‖_{L̲²(B_{4r})} + osc_{B_ρ(x₀)} V` for `B_ρ(x₀) ⊆ B_{4r}`
  (`abs_le_sqrt_mul_scalarRms_add`), at the radius `ρ = r^{1-τ}`, `τ = β₁(d-s)/(d/2+α)`, which
  balances the two terms. The `L²` and Hölder norms are taken on `B_{4r} ⊇ B_ρ(x₀)`, so that no
  boundary geometry of `B_r` enters (FILL: the sketch of Exercise 3.20 on `B_r` itself).
* The new exponent is `β = α β₁ / (d/2 + α)` with `β₁ = β₃.₁₇`, the printed
  "after shrinking"; `β` and `C` depend on `(d, Λ)` only.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

namespace Remark319

variable {d : ℕ}

/-- **The interpolation step (3.96)** at a point: if `V = f` almost everywhere on
`B_ρ(x₀) ⊆ B_R` and `|V(x₀) - V(y)| ≤ K` on `B_ρ(x₀)`, then
`|V(x₀)| ≤ (R/ρ)^{d/2} ‖f‖_{L̲²(B_R)} + K`. -/
theorem abs_le_sqrt_mul_scalarRms_add {V f : Vec d → ℝ} {x₀ : Vec d} {ρ R K : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hsub : ball x₀ ρ ⊆ ball 0 R)
    (hf : IntegrableOn (fun x => f x ^ 2) (ball 0 R))
    (hVf : ∀ᵐ x ∂volume, x ∈ ball x₀ ρ → V x = f x)
    (hK : ∀ y ∈ ball x₀ ρ, |V x₀ - V y| ≤ K) :
    |V x₀| ≤ Real.sqrt ((R / ρ) ^ d) * scalarRms volume (ball 0 R) f + K := by
  have hrms0 : 0 ≤ Real.sqrt ((R / ρ) ^ d) * scalarRms volume (ball 0 R) f :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rcases le_or_gt (|V x₀| - K) 0 with hc | hc
  · linarith
  have hBm : MeasurableSet (ball x₀ ρ) := measurableSet_ball' x₀ ρ
  have hB0 : volume (ball x₀ ρ) ≠ 0 := volume_ball_ne_zero' x₀ hρ
  have hBt : volume (ball x₀ ρ) ≠ ⊤ := volume_ball_ne_top' x₀ ρ
  have hBpos : 0 < volume.real (ball x₀ ρ) := ENNReal.toReal_pos hB0 hBt
  -- `(|V(x₀)| - K)² ≤ f(y)²` almost everywhere on `B_ρ(x₀)`
  have hpt : ∀ᵐ y ∂(volume.restrict (ball x₀ ρ)), (|V x₀| - K) ^ 2 ≤ f y ^ 2 := by
    rw [ae_restrict_iff' hBm]
    filter_upwards [hVf] with y hy hyB
    have h1 := hK y hyB
    have h2 : |V x₀| ≤ |V x₀ - V y| + |V y| := by
      calc |V x₀| = |(V x₀ - V y) + V y| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [← hy hyB, ← sq_abs (V y)]
    exact pow_le_pow_left₀ hc.le (by linarith) 2
  have hfB : IntegrableOn (fun x => f x ^ 2) (ball x₀ ρ) := hf.mono_set hsub
  have hI : (|V x₀| - K) ^ 2 * volume.real (ball x₀ ρ) ≤ ∫ y in ball x₀ ρ, f y ^ 2 := by
    have := setIntegral_mono_ae_restrict (integrableOn_const hBt) hfB hpt
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  have hAvg : (|V x₀| - K) ^ 2 ≤ ⨍ y in ball x₀ ρ, f y ^ 2 := by
    rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hBpos]
    linarith
  have hcB : |V x₀| - K ≤ scalarRms volume (ball x₀ ρ) f := by
    unfold scalarRms
    exact Real.le_sqrt_of_sq_le hAvg
  -- from `B_ρ(x₀)` to `B_R`
  have hκ : volume.real (ball (0 : Vec d) R) ≤ (R / ρ) ^ d * volume.real (ball x₀ ρ) := by
    rw [volume_real_ball_eq_pow_mul 0 hR, volume_real_ball_eq_pow_mul x₀ hρ, div_pow,
      ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hρ.ne')]
  have hBR := scalarRms_le_sqrt_mul_of_subset hsub hB0 (volume_ball_ne_top' 0 R) hκ
    (by positivity) hf
  linarith

/-- An almost-everywhere bound `|φ - k| ≤ M` on a ball gives `|φ - (φ)_B| ≤ 2M` there. -/
theorem abs_sub_average_le {φ : Vec d → ℝ} {k M : ℝ} {r : ℝ} (hr : 0 < r)
    (hφ : IntegrableOn φ (ball 0 r))
    (hM : ∀ᵐ x ∂volume, x ∈ ball (0 : Vec d) r → |φ x - k| ≤ M) :
    ∀ᵐ x ∂volume, x ∈ ball (0 : Vec d) r →
      |φ x - ⨍ y in ball (0 : Vec d) r, φ y| ≤ 2 * M := by
  have hBm : MeasurableSet (ball (0 : Vec d) r) := measurableSet_ball' 0 r
  have hB0 : volume (ball (0 : Vec d) r) ≠ 0 := volume_ball_ne_zero' 0 hr
  have hBt : volume (ball (0 : Vec d) r) ≠ ⊤ := volume_ball_ne_top' 0 r
  have hBpos : 0 < volume.real (ball (0 : Vec d) r) := ENNReal.toReal_pos hB0 hBt
  have hMr : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) r)), ‖φ x - k‖ ≤ M := by
    rw [ae_restrict_iff' hBm]
    filter_upwards [hM] with x hx hxB
    rw [Real.norm_eq_abs]
    exact hx hxB
  have hint := norm_setIntegral_le_of_norm_le_const_ae hBt.lt_top hMr
  have heq : ∫ y in ball (0 : Vec d) r, (φ y - k) =
      (∫ y in ball (0 : Vec d) r, φ y) - volume.real (ball (0 : Vec d) r) * k := by
    rw [integral_sub hφ (integrableOn_const hBt), setIntegral_const, smul_eq_mul]
  have havg : |(⨍ y in ball (0 : Vec d) r, φ y) - k| ≤ M := by
    have h1 : (⨍ y in ball (0 : Vec d) r, φ y) - k =
        (volume.real (ball (0 : Vec d) r))⁻¹ * ∫ y in ball (0 : Vec d) r, (φ y - k) := by
      rw [setAverage_eq, smul_eq_mul, heq]
      field_simp
    rw [h1, abs_mul, abs_inv, abs_of_pos hBpos, inv_mul_le_iff₀ hBpos, mul_comm]
    rw [Real.norm_eq_abs] at hint
    exact hint
  filter_upwards [hM] with x hx hxB
  have h1 := hx hxB
  calc |φ x - ⨍ y in ball (0 : Vec d) r, φ y|
      = |(φ x - k) - ((⨍ y in ball (0 : Vec d) r, φ y) - k)| := by ring_nf
    _ ≤ |φ x - k| + |(⨍ y in ball (0 : Vec d) r, φ y) - k| := abs_sub _ _
    _ ≤ 2 * M := by linarith

/-- **(3.95) and (3.96) at one scale.** If `w = ℓ_e + φ` solves `-∇·(a∇w) = 0` on `ℝ^d` and the
De Giorgi–Nash estimate holds for `a` with exponent `α` and constant `C_h`, then for
`0 < ρ ≤ r` and `‖φ - (φ)_{B_{4r}}‖_{L̲²(B_{4r})} ≤ M`, almost everywhere on `B_r`,
`|φ - (φ)_{B_{4r}}| ≤ (4r/ρ)^{d/2} M + C_h (ρ/r)^α (4r + M) + dρ`. -/
theorem abs_sub_average_le_of_holder {Λ : ℝ} {a : CoefficientField d Λ} {α Ch : ℝ}
    (hα : 0 < α) (hCh : 0 < Ch)
    (hH : ∀ (x₀ : Vec d) (r : ℝ), 0 < r →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 (ball x₀ r) u g →
        HasWeakDivergence (ball x₀ r) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
        ∃ v : Vec d → ℝ, (∀ᵐ x ∂volume, x ∈ ball x₀ (r / 2) → v x = u x) ∧
          (∀ x ∈ ball x₀ (r / 2), |v x| ≤ Ch * scalarRms volume (ball x₀ r) u) ∧
          ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ ball x₀ (r / 2),
            |v x - v y| ≤ Ch * (euclideanNorm (x - y) / r) ^ α * scalarRms volume (ball x₀ r) u)
    (w : HarmonicA1 a) {e : Vec d} (he : euclideanNorm e = 1) {φ : Vec d → ℝ}
    (hwφ : ∀ x, w.potential x = dot e x + φ x) {r ρ M : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hρr : ρ ≤ r) (hM : Real.sqrt (ballOscillation φ (4 * r)) ≤ M) :
    ∀ᵐ x ∂volume, x ∈ ball (0 : Vec d) r →
      |φ x - ⨍ y in ball (0 : Vec d) (4 * r), φ y| ≤
        Real.sqrt ((4 * r / ρ) ^ d) * M + (Ch * (ρ / r) ^ α * (4 * r + M) + d * ρ) := by
  have h4r : (0 : ℝ) < 4 * r := by positivity
  have hφeq : φ = fun x => w.potential x - dot e x := by
    funext x
    rw [hwφ]
    ring
  have hφL : MemLp φ 2 (volume.restrict (ball 0 (4 * r))) := by
    rw [hφeq]
    exact (w.local_energy _ h4r).1.sub (memLp_dot_ball e _)
  obtain ⟨k, hk⟩ : ∃ k, k = ⨍ y in ball (0 : Vec d) (4 * r), φ y := ⟨_, rfl⟩
  rw [← hk]
  have hH1 : H1 (ball (0 : Vec d) (4 * r)) (fun x => w.potential x - k) w.grad :=
    ⟨(w.local_energy (4 * r) h4r).1.sub (memLp_const k),
      Lemma415Energy.memLp_grad_ball' w 0 (4 * r),
      hasWeakGradient_sub_const _ (HasWeakGradient.mono_univ w.weak_gradient) k⟩
  have hdiv : HasWeakDivergence (ball (0 : Vec d) (4 * r))
      (fun x => (a x).mulVec (w.grad x)) (fun _ => 0) :=
    TwoScale.hasWeakDivergence_mono (subset_univ _) w.harmonic
  obtain ⟨v, hvu, -, hvH⟩ := hH 0 (4 * r) h4r _ w.grad hH1 hdiv
  have h42 : 4 * r / 2 = 2 * r := by ring
  rw [h42] at hvu hvH
  -- `‖w - k‖_{L̲²(B_{4r})} ≤ 4r + M`
  have hrmsφ : scalarRms volume (ball (0 : Vec d) (4 * r)) (fun x => φ x - k) =
      Real.sqrt (ballOscillation φ (4 * r)) := by
    rw [hk]
    rfl
  have hrms : scalarRms volume (ball (0 : Vec d) (4 * r)) (fun x => w.potential x - k) ≤
      4 * r + M := by
    have hsplit : (fun x => w.potential x - k) = fun x => dot e x + (φ x - k) := by
      funext x
      rw [hwφ]
      ring
    rw [hsplit]
    refine (scalarRms_add_le (memLp_dot_ball e _) (hφL.sub (memLp_const k))).trans ?_
    have hdt := scalarRms_dot_ball_le e h4r.le
    rw [he, one_mul] at hdt
    rw [show (φ - fun _ => k) = fun x => φ x - k from rfl, hrmsφ]
    linarith
  have hsumE : ∑ i, |e i| ≤ d := by
    calc ∑ i, |e i| ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have := coordinate_abs_le_euclideanNorm e i
          rwa [he] at this
      _ = d := by simp
  have hfint : IntegrableOn (fun x => (φ x - k) ^ 2) (ball (0 : Vec d) (4 * r)) :=
    (hφL.sub (memLp_const k)).integrable_sq
  -- (3.96) at every point of `B_r`
  have hpt : ∀ x₀ ∈ ball (0 : Vec d) r, |v x₀ - dot e x₀| ≤
      Real.sqrt ((4 * r / ρ) ^ d) * M + (Ch * (ρ / r) ^ α * (4 * r + M) + d * ρ) := by
    intro x₀ hx₀
    have hx₀' : euclideanNorm (x₀ - 0) < r := hx₀
    have hsub2 : ball x₀ ρ ⊆ ball (0 : Vec d) (2 * r) := fun y hy => by
      have hy' : euclideanNorm (y - x₀) < ρ := hy
      show euclideanNorm (y - 0) < 2 * r
      have := euclideanNorm_add_le (y - x₀) (x₀ - 0)
      rw [show y - x₀ + (x₀ - 0) = y - 0 by abel] at this
      linarith
    have hsub4 : ball x₀ ρ ⊆ ball (0 : Vec d) (4 * r) := fun y hy => by
      have h' : euclideanNorm (y - 0) < 2 * r := hsub2 hy
      show euclideanNorm (y - 0) < 4 * r
      linarith
    have hx₀2 : x₀ ∈ ball (0 : Vec d) (2 * r) := by
      show euclideanNorm (x₀ - 0) < 2 * r
      linarith
    have hVf : ∀ᵐ x ∂volume, x ∈ ball x₀ ρ → v x - dot e x = φ x - k := by
      filter_upwards [hvu] with x hx hxB
      rw [hx (hsub2 hxB), hwφ]
      ring
    have hK : ∀ y ∈ ball x₀ ρ, |(v x₀ - dot e x₀) - (v y - dot e y)| ≤
        Ch * (ρ / r) ^ α * (4 * r + M) + d * ρ := by
      intro y hy
      have hy' : euclideanNorm (y - x₀) < ρ := hy
      have hxy : euclideanNorm (x₀ - y) < ρ := by rwa [euclideanNorm_sub_comm]
      have h1 := hvH x₀ hx₀2 y (hsub2 hy)
      have hle : euclideanNorm (x₀ - y) / (4 * r) ≤ ρ / r := by
        rw [div_le_div_iff₀ h4r hr]
        have h0 : 0 ≤ euclideanNorm (x₀ - y) := Real.sqrt_nonneg _
        nlinarith
      have hratio : (euclideanNorm (x₀ - y) / (4 * r)) ^ α ≤ (ρ / r) ^ α :=
        Real.rpow_le_rpow (div_nonneg (Real.sqrt_nonneg _) h4r.le) hle hα.le
      have h2 : |v x₀ - v y| ≤ Ch * (ρ / r) ^ α * (4 * r + M) := by
        refine h1.trans ?_
        have hrms0 : 0 ≤ scalarRms volume (ball (0 : Vec d) (4 * r))
            (fun x => w.potential x - k) := Real.sqrt_nonneg _
        have hp : 0 ≤ (euclideanNorm (x₀ - y) / (4 * r)) ^ α :=
          Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) h4r.le) _
        calc Ch * (euclideanNorm (x₀ - y) / (4 * r)) ^ α *
              scalarRms volume (ball (0 : Vec d) (4 * r)) (fun x => w.potential x - k)
            ≤ Ch * (ρ / r) ^ α *
              scalarRms volume (ball (0 : Vec d) (4 * r)) (fun x => w.potential x - k) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hCh.le) hrms0
          _ ≤ Ch * (ρ / r) ^ α * (4 * r + M) :=
              mul_le_mul_of_nonneg_left hrms
                (mul_nonneg hCh.le (Real.rpow_nonneg (div_nonneg hρ.le hr.le) _))
      have h3 : |dot e x₀ - dot e y| ≤ d * ρ := by
        have hmem : x₀ - y ∈ ball (0 : Vec d) ρ := by
          show euclideanNorm (x₀ - y - 0) < ρ
          rwa [sub_zero]
        have hlin : dot e x₀ - dot e y = dot e (x₀ - y) := by
          simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        rw [hlin]
        exact (abs_dot_le_mul_of_mem_ball e hmem).trans
          (mul_le_mul_of_nonneg_right hsumE hρ.le)
      calc |(v x₀ - dot e x₀) - (v y - dot e y)| = |(v x₀ - v y) - (dot e x₀ - dot e y)| := by
            ring_nf
        _ ≤ |v x₀ - v y| + |dot e x₀ - dot e y| := abs_sub _ _
        _ ≤ _ := add_le_add h2 h3
    have hA := abs_le_sqrt_mul_scalarRms_add (V := fun x => v x - dot e x)
      (f := fun x => φ x - k) hρ h4r hsub4 hfint hVf hK
    rw [hrmsφ] at hA
    have hsq0 : 0 ≤ Real.sqrt ((4 * r / ρ) ^ d) := Real.sqrt_nonneg _
    have := mul_le_mul_of_nonneg_left hM hsq0
    linarith
  filter_upwards [hvu] with x hx hxB
  have hx2 : x ∈ ball (0 : Vec d) (2 * r) := by
    have h' : euclideanNorm (x - 0) < r := hxB
    show euclideanNorm (x - 0) < 2 * r
    linarith
  have heq : φ x - k = v x - dot e x := by
    rw [hx hx2, hwφ]
    ring
  rw [heq]
  exact hpt x hxB

/-- **The scale bookkeeping**: with `D = d/2 + α`, `ρ = r^{1 - b/D}` balances the two terms of
(3.96), and the three terms of `abs_sub_average_le_of_holder` with `M = 4 C₀ r^{1-b}` are
bounded by a constant times `r^{1 - αb/D}`. -/
theorem scale_bound {α b C₀ Ch r D ρ : ℝ} (hα1 : α ≤ 1) (hb0 : 0 < b)
    (hC₀ : 0 < C₀) (hCh : 0 < Ch) (hr1 : 1 ≤ r) (hDpos : 0 < D) (hD : (d : ℝ) = 2 * (D - α))
    (hρ : ρ = r ^ (1 - b / D)) :
    Real.sqrt ((4 * r / ρ) ^ d) * (4 * C₀ * r ^ (1 - b)) +
        (Ch * (ρ / r) ^ α * (4 * r + 4 * C₀ * r ^ (1 - b)) + d * ρ) ≤
      (Real.sqrt (4 ^ d) * (4 * C₀) + Ch * (4 + 4 * C₀) + d) * r ^ (1 - α * b / D) := by
  have hr0 : 0 < r := by linarith
  have hrρ : r / ρ = r ^ (b / D) := by
    rw [hρ, div_eq_iff (Real.rpow_pos_of_pos hr0 _).ne', ← Real.rpow_add hr0,
      show b / D + (1 - b / D) = (1 : ℝ) by ring, Real.rpow_one]
  have h1 : Real.sqrt ((4 * r / ρ) ^ d) * (4 * C₀ * r ^ (1 - b)) =
      Real.sqrt (4 ^ d) * (4 * C₀) * r ^ (1 - α * b / D) := by
    rw [mul_div_assoc, hrρ, mul_pow, Real.sqrt_mul (by positivity),
      ← Real.rpow_natCast (r ^ (b / D)), ← Real.rpow_mul hr0.le,
      Real.sqrt_eq_rpow (r ^ (b / D * (d : ℝ))), ← Real.rpow_mul hr0.le]
    have : r ^ (b / D * (d : ℝ) * (1 / 2)) * r ^ (1 - b) = r ^ (1 - α * b / D) := by
      rw [← Real.rpow_add hr0]
      congr 1
      rw [hD]
      field_simp
      ring
    rw [← this]
    ring
  have hrb : r ^ (1 - b) ≤ r := by
    have := Real.rpow_le_rpow_of_exponent_le hr1 (show 1 - b ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have h2 : Ch * (ρ / r) ^ α * (4 * r + 4 * C₀ * r ^ (1 - b)) ≤
      Ch * (4 + 4 * C₀) * r ^ (1 - α * b / D) := by
    have hρr : ρ / r = r ^ (-(b / D)) := by
      rw [← inv_div, hrρ, Real.rpow_neg hr0.le]
    have hE : r ^ (-(b / D) * α) * r = r ^ (1 - α * b / D) := by
      rw [← Real.rpow_add_one hr0.ne']
      congr 1
      ring
    rw [hρr, ← Real.rpow_mul hr0.le]
    have hp : 0 ≤ Ch * r ^ (-(b / D) * α) := mul_nonneg hCh.le (Real.rpow_nonneg hr0.le _)
    calc Ch * r ^ (-(b / D) * α) * (4 * r + 4 * C₀ * r ^ (1 - b))
        ≤ Ch * r ^ (-(b / D) * α) * ((4 + 4 * C₀) * r) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hp
      _ = Ch * (4 + 4 * C₀) * (r ^ (-(b / D) * α) * r) := by ring
      _ = _ := by rw [hE]
  have h3 : (d : ℝ) * ρ ≤ d * r ^ (1 - α * b / D) := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg d)
    rw [hρ]
    refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
    have : α * b / D ≤ b / D := by
      rw [mul_div_assoc]
      exact mul_le_of_le_one_left (by positivity) hα1
    linarith
  rw [h1]
  nlinarith

end Remark319

open Remark319

/-- **Remark 3.19**, (3.94), for `d ≥ 2` and `Λ > 1`: there are `β(d, Λ) > 0` and `C(d, Λ)` such
that, for every `s ∈ (0, d)`, there is a scale `X_s ≥ 1` with `X_s ≤ O_s(C(s, d, Λ))` such that,
almost surely, for every `e ∈ ∂B₁` and `r ≥ X_s`, the bound of (3.85) on
`‖φ_e − (φ_e)_{B_r}‖_{L̲²(B_r)}` holds (the scale of Lemma 3.17) and
`‖φ_e − (φ_e)_{B_r}‖_{L^∞(B_r)} ≤ C r^{1−β(d−s)}` (3.94). -/
theorem remark_3_19 (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s < d → ∃ Cs : ℝ, 0 < Cs ∧
      ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P →
      ∀ S : HomogenizationData P,
        ∃ X : CoefficientField d Λ → ℝ, Measurable X ∧ OsBound P X s Cs ∧
          ∀ᵐ a ∂P, 1 ≤ X a ∧ ∀ e : Vec d, euclideanNorm e = 1 → ∀ r : ℝ, X a ≤ r →
            Real.sqrt (ballOscillation ((S.linearize.corrector e).potential a) r) ≤
              C * r ^ (1 - β * ((d : ℝ) - s)) ∧
            ∀ᵐ x ∂volume, x ∈ ball (0 : Vec d) r →
              |(S.linearize.corrector e).potential a x -
                  ⨍ y in ball (0 : Vec d) r, (S.linearize.corrector e).potential a y| ≤
                C * r ^ (1 - β * ((d : ℝ) - s)) := by
  obtain ⟨β₀, C₀, hβ₀, hC₀, hL⟩ := lemma_3_17_oscillation_gradient d hd Λ hΛ
  obtain ⟨α, Ch, hα, hα1, hCh, hH⟩ := exists_ball_holder (d := d) hd hΛ.le
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨β₁, hβ₁def⟩ : ∃ β₁ : ℝ, β₁ = β₀ := ⟨_, rfl⟩
  have hβ₁ : 0 < β₁ := hβ₁def ▸ hβ₀
  have hβ₁β₀ : β₁ ≤ β₀ := hβ₁def.le
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (d : ℝ) / 2 + α := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := by rw [hDdef]; linarith
  have hDpos : 0 < D := by linarith
  have hdD : (d : ℝ) = 2 * (D - α) := by rw [hDdef]; ring
  have hββ₁ : α * β₁ / D ≤ β₁ := by
    rw [div_le_iff₀ hDpos]
    nlinarith
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = Real.sqrt (4 ^ d) * (4 * C₀) + Ch * (4 + 4 * C₀) + d :=
    ⟨_, rfl⟩
  have hK₀pos : 0 < K₀ := by rw [hK₀]; positivity
  refine ⟨α * β₁ / D, C₀ + 2 * K₀, by positivity, by positivity, fun s hs hsd => ?_⟩
  obtain ⟨Cs, hCs, hLs⟩ := hL s hs hsd
  refine ⟨Cs, hCs, fun P hP S => ?_⟩
  obtain ⟨X, hXm, hXos, hXae⟩ := hLs P hP S
  refine ⟨X, hXm, hXos, ?_⟩
  filter_upwards [hXae, ae_exists_harmonicA1_correctedAffine S] with a ha hw
  refine ⟨ha.1, fun e he r hr => ?_⟩
  obtain ⟨w, hwp, -⟩ := hw e
  have hwφ : ∀ x, w.potential x = dot e x + (S.linearize.corrector e).potential a x :=
    fun x => by
      rw [hwp]
      rfl
  have hr1 : 1 ≤ r := ha.1.trans hr
  have hr0 : 0 < r := by linarith
  have hds : 0 < (d : ℝ) - s := by linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = β₁ * ((d : ℝ) - s) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hbdef]; positivity
  have hexp : α * β₁ / D * ((d : ℝ) - s) = α * b / D := by
    rw [hbdef]
    ring
  rw [hexp]
  have hE0 : 0 ≤ r ^ (1 - α * b / D) := Real.rpow_nonneg hr0.le _
  -- (3.85) above the scale, with the exponent `b = β₁(d - s)`
  have hosc : ∀ t : ℝ, X a ≤ t →
      Real.sqrt (ballOscillation ((S.linearize.corrector e).potential a) t) ≤
        C₀ * t ^ (1 - b) := by
    intro t ht
    have ht1 : 1 ≤ t := ha.1.trans ht
    refine ((ha.2 e he t ht).1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht1 ?_) hC₀.le)
    have := mul_le_mul_of_nonneg_right hβ₁β₀ hds.le
    rw [hbdef]
    linarith
  have hbE : r ^ (1 - b) ≤ r ^ (1 - α * b / D) := by
    refine Real.rpow_le_rpow_of_exponent_le hr1 ?_
    have : α * b / D ≤ b := by
      have := mul_le_mul_of_nonneg_right hββ₁ hds.le
      rw [hexp, ← hbdef] at this
      exact this
    linarith
  refine ⟨(hosc r hr).trans ?_, ?_⟩
  · calc C₀ * r ^ (1 - b) ≤ C₀ * r ^ (1 - α * b / D) := mul_le_mul_of_nonneg_left hbE hC₀.le
      _ ≤ (C₀ + 2 * K₀) * r ^ (1 - α * b / D) :=
          mul_le_mul_of_nonneg_right (by linarith) hE0
  -- (3.95) and (3.96) at the radius `ρ = r^{1 - b/D}`
  have hosc4 : Real.sqrt (ballOscillation ((S.linearize.corrector e).potential a) (4 * r)) ≤
      4 * C₀ * r ^ (1 - b) := by
    refine (hosc (4 * r) (hr.trans (by linarith))).trans ?_
    rw [Real.mul_rpow (by norm_num) hr0.le]
    have h4 : (4 : ℝ) ^ (1 - b) ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 4 by norm_num)
        (show 1 - b ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have := Real.rpow_nonneg hr0.le (1 - b)
    have := mul_le_mul_of_nonneg_right h4 this
    nlinarith
  have hρ0 : 0 < r ^ (1 - b / D) := Real.rpow_pos_of_pos hr0 _
  have hρr : r ^ (1 - b / D) ≤ r := by
    have := Real.rpow_le_rpow_of_exponent_le hr1
      (show 1 - b / D ≤ 1 by have : 0 ≤ b / D := by positivity
                             linarith)
    rwa [Real.rpow_one] at this
  have hstep := abs_sub_average_le_of_holder hα hCh (hH a) w he hwφ hr0 hρ0 hρr hosc4
  have hsc := scale_bound (d := d) hα1 hb0 hC₀ hCh hr1 hDpos hdD rfl
  rw [← hK₀] at hsc
  have hM : ∀ᵐ x ∂volume, x ∈ ball (0 : Vec d) r →
      |(S.linearize.corrector e).potential a x -
        ⨍ y in ball (0 : Vec d) (4 * r), (S.linearize.corrector e).potential a y| ≤
        K₀ * r ^ (1 - α * b / D) := by
    filter_upwards [hstep] with x hx hxB
    exact (hx hxB).trans hsc
  have hφL : MemLp ((S.linearize.corrector e).potential a) 2 (volume.restrict (ball 0 r)) := by
    have hφeq : (S.linearize.corrector e).potential a = fun x => w.potential x - dot e x := by
      funext x
      rw [hwφ]
      ring
    rw [hφeq]
    exact (w.local_energy _ hr0).1.sub (memLp_dot_ball e _)
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' 0 r)
  filter_upwards [abs_sub_average_le hr0 (hφL.integrable one_le_two) hM] with x hx hxB
  refine (hx hxB).trans ?_
  nlinarith

end QSH
