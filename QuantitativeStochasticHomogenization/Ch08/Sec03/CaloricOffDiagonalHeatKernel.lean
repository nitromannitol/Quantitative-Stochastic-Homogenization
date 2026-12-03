import QuantitativeStochasticHomogenization.AppD.HeatKernelMajorant
import QuantitativeStochasticHomogenization.AppD.HeatEquation

/-!
# Off-diagonal estimates for the heat kernel

Spatial derivatives of the Euclidean heat kernel decay faster than any power of time away
from the origin. On time intervals bounded away from zero they are uniformly bounded.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem exp_neg_div_le_pow {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (N : ℕ) :
    Real.exp (-(a / t)) ≤ (Nat.factorial N : ℝ) / a ^ N * t ^ N := by
  have hf : (0 : ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hp : (a / t) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp (a / t) :=
    Real.pow_div_factorial_le_exp (a / t) (by positivity) N
  have hp' : (a / t) ^ N ≤ (Nat.factorial N : ℝ) * Real.exp (a / t) := by
    rw [div_le_iff₀ hf] at hp
    simpa only [mul_comm] using hp
  have he : Real.exp (a / t) * Real.exp (-(a / t)) = 1 := by
    rw [← Real.exp_add]
    simp only [add_neg_cancel, Real.exp_zero]
  have h := mul_le_mul_of_nonneg_right hp' (Real.exp_pos (-(a / t))).le
  rw [mul_assoc, he, mul_one] at h
  have haN : 0 < a ^ N := pow_pos ha N
  have htN : 0 < t ^ N := pow_pos ht N
  rw [div_pow] at h
  have h' : a ^ N * Real.exp (-(a / t)) ≤ (Nat.factorial N : ℝ) * t ^ N := by
    apply (div_le_iff₀ htN).1
    calc
      a ^ N * Real.exp (-(a / t)) / t ^ N =
          a ^ N / t ^ N * Real.exp (-(a / t)) := by ring
      _ ≤ (Nat.factorial N : ℝ) := h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ haN).2
  nlinarith [h']

private theorem heatKernelDerivative_natural_majorant {k : ℕ}
    (β : Fin d → Fin (k + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : Vec d,
      |multiIndexDerivative β (euclideanHeatKernel (d := d) t) z| ≤
        C * t⁻¹ ^ (d + ∑ i, (β i).val) *
          Real.exp (-(euclideanSq z / (8 * t))) := by
  obtain ⟨C, hC, hCbound⟩ := abs_multiIndexDerivative_euclideanHeatKernel_le β
  refine ⟨C, hC, fun t ht ht1 z => ?_⟩
  have hsqrt : t ≤ Real.sqrt (2 * t) := by
    have hs := Real.sq_sqrt (show 0 ≤ 2 * t by positivity)
    have hs0 := Real.sqrt_nonneg (2 * t)
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]
  have hinv : (Real.sqrt (2 * t))⁻¹ ≤ t⁻¹ :=
    (inv_le_inv₀ (Real.sqrt_pos.mpr (by positivity)) ht).2 hsqrt
  have hπ : (1 : ℝ) ≤ 8 * Real.pi := by nlinarith [Real.pi_gt_three]
  have hbase : t ≤ 4 * Real.pi * (2 * t) := by
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hπ)]
  have hpow : (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) ≤ t⁻¹ ^ d := by
    calc
      (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) ≤ t ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos ht hbase (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
      _ ≤ t ^ (-(d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge ht ht1 (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
      _ = t⁻¹ ^ d := by rw [Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow]
  have hder : (Real.sqrt (2 * t))⁻¹ ^ (∑ i, (β i).val) ≤
      t⁻¹ ^ (∑ i, (β i).val) :=
    pow_le_pow_left₀ (by positivity) hinv _
  have hk : euclideanHeatKernel (2 * t) z =
      (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
        Real.exp (-(euclideanSq z / (8 * t))) := by
    unfold euclideanHeatKernel
    congr 1
    congr 1
    ring
  calc
    |multiIndexDerivative β (euclideanHeatKernel (d := d) t) z| ≤
        C * (Real.sqrt (2 * t))⁻¹ ^ (∑ i, (β i).val) * euclideanHeatKernel (2 * t) z :=
      hCbound t ht z
    _ = C * (Real.sqrt (2 * t))⁻¹ ^ (∑ i, (β i).val) *
        (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) *
          Real.exp (-(euclideanSq z / (8 * t))) := by rw [hk]; ring
    _ ≤ C * t⁻¹ ^ (∑ i, (β i).val) * t⁻¹ ^ d *
        Real.exp (-(euclideanSq z / (8 * t))) := by gcongr
    _ = C * t⁻¹ ^ (d + ∑ i, (β i).val) *
        Real.exp (-(euclideanSq z / (8 * t))) := by rw [pow_add]; ring

/-- Every spatial derivative of the heat kernel vanishes to arbitrary order in time,
uniformly at a fixed positive distance from the origin. -/
theorem abs_multiIndexDerivative_euclideanHeatKernel_le_pow_of_norm_ge {k : ℕ}
    (β : Fin d → Fin (k + 1)) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : Vec d, δ ≤ euclideanNorm z →
      |multiIndexDerivative β (euclideanHeatKernel (d := d) t) z| ≤ C * t ^ m := by
  obtain ⟨C, hC, hbound⟩ := heatKernelDerivative_natural_majorant β
  let n := d + ∑ i, (β i).val
  let a := δ ^ 2 / 8
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨C * (Nat.factorial (m + n) : ℝ) / a ^ (m + n), by positivity,
    fun t ht ht1 z hz => ?_⟩
  have hzsq := pow_le_pow_left₀ hδ.le hz 2
  rw [euclideanNorm, Real.sq_sqrt ((sq_nonneg ‖z‖).trans (norm_sq_le_euclideanSq z))] at hzsq
  have hexp : Real.exp (-(euclideanSq z / (8 * t))) ≤ Real.exp (-(a / t)) := by
    apply Real.exp_le_exp.mpr
    dsimp [a]
    apply neg_le_neg
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)
  have hdecay := exp_neg_div_le_pow ha ht (m + n)
  calc
    |multiIndexDerivative β (euclideanHeatKernel (d := d) t) z| ≤
        C * t⁻¹ ^ n * Real.exp (-(euclideanSq z / (8 * t))) := hbound t ht ht1 z
    _ ≤ C * t⁻¹ ^ n * ((Nat.factorial (m + n) : ℝ) / a ^ (m + n) * t ^ (m + n)) := by
      gcongr
      exact hexp.trans hdecay
    _ = C * (Nat.factorial (m + n) : ℝ) / a ^ (m + n) * t ^ m := by
      have hcancel : t⁻¹ ^ n * t ^ n = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt ht), one_pow]
      rw [show t ^ (m + n) = t ^ m * t ^ n from pow_add t m n]
      calc
        _ = (C * (Nat.factorial (m + n) : ℝ) / a ^ (m + n) * t ^ m) *
            (t⁻¹ ^ n * t ^ n) := by ring
        _ = _ := by rw [hcancel, mul_one]

/-- Spatial derivatives of the heat kernel are uniformly bounded when time is separated
from zero. -/
theorem abs_multiIndexDerivative_euclideanHeatKernel_le_of_pos_le {k : ℕ}
    (β : Fin d → Fin (k + 1)) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, η ≤ t → t ≤ 1 → ∀ z : Vec d,
      |multiIndexDerivative β (euclideanHeatKernel (d := d) t) z| ≤ C := by
  obtain ⟨C, hC, hbound⟩ := heatKernelDerivative_natural_majorant β
  refine ⟨C * η⁻¹ ^ (d + ∑ i, (β i).val), by positivity, fun t ht ht1 z => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le hη ht
  have hinv : t⁻¹ ≤ η⁻¹ := (inv_le_inv₀ ht0 hη).2 ht
  have hs : 0 ≤ euclideanSq z := (sq_nonneg ‖z‖).trans (norm_sq_le_euclideanSq z)
  have he : Real.exp (-(euclideanSq z / (8 * t))) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (div_nonneg hs (by positivity)))
  calc
    |multiIndexDerivative β (euclideanHeatKernel (d := d) t) z| ≤
        C * t⁻¹ ^ (d + ∑ i, (β i).val) *
          Real.exp (-(euclideanSq z / (8 * t))) := hbound t ht0 ht1 z
    _ ≤ C * η⁻¹ ^ (d + ∑ i, (β i).val) := by
      calc
        _ ≤ C * η⁻¹ ^ (d + ∑ i, (β i).val) * 1 := by
          gcongr
        _ = _ := mul_one _

/-- Spatial derivatives of the heat kernel are uniformly bounded for times between
one half and one. -/
theorem abs_multiIndexDerivative_euclideanHeatKernel_le_of_half_le {k : ℕ}
    (β : Fin d → Fin (k + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, (1 : ℝ) / 2 ≤ t → t ≤ 1 → ∀ z : Vec d,
      |multiIndexDerivative β (euclideanHeatKernel (d := d) t) z| ≤ C :=
  abs_multiIndexDerivative_euclideanHeatKernel_le_of_pos_le β (η := (1 : ℝ) / 2)
    (by norm_num)

end QSH
