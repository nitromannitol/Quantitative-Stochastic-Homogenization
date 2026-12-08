import QuantitativeStochasticHomogenization.Ch10.Sec04.Correctors
import QuantitativeStochasticHomogenization.Ch10.Sec04.Theorem117General

/-!
# Section 10.4: the bound of `E'(ε)` for the correctors

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.4, with (1.56)-(1.57) of Section 1.5.

For `d ≥ 2`, the exponent `α` of `exists_correctors` and every `s ∈ (0, d)` there is `C` such
that, for every law `P` with `GeneralLawHypotheses P`, every `ā` with `IsEffectiveMatrix P ā` and
every `m`, the random variable `Y = Y_m` of `exists_correctors` (`Y = O₁(C 3^{m - ms})`,
`Y ≥ 0`, one for each scale `m`) is such that, for every `ε ∈ (0, 1]` with `m(ε) = m` and every
field `a`, there are correctors `φ_k, Dφ_k ∈ H¹(□_m)` with `∇·(a(e_k + Dφ_k)) = 0` weakly in
`□_m` and `E'(ε) ≤ C (3^{-2mα(d-s)} + (3^{-m} Y(a))²)`
(`exists_generalTwoScaleDeviation_le`). The proof is that of (1.57) (`twoScaleDeviation_le`):
the normalized norms scale as `‖ε φ(·/ε)‖_{L̲²(ε□_m)} = ε ‖φ‖_{L̲²(□_m)}`
(`scalarRms_rescaled`) and `‖f(·/ε)‖_{H̲⁻¹(ε□_m)} ≤ ε ‖f‖_{H̲⁻¹(□_m)}`
(`negativeSobolevOneNorm_comp_inv_smul_le`), the `H̲⁻¹` norm is at most the `Ĥ̲⁻¹` norm, and
`ε ≤ 3 · 3^{-m}`. The same correctors also have `E'(ε) ≤ C(d, Λ)`, the analogue of the fact
`E(m) ≤ C(d, Λ)` used in the proof of Theorem 2.18: the maximizer and its flux are bounded in
`L̲²(□_m)` by `C J^{1/2} ≤ C`, so `‖φ_k‖_{L̲²(□_m)}` and the flux error in `Ĥ⁻¹(□_m)` are at most
`C 3^m` (`exists_correctors`), and `ε 3^m ≤ 3`.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal Pointwise

noncomputable section

namespace QSH

namespace TwoScale

variable {d : ℕ} {Λ : ℝ}

/-- The real inequality of the bound of `E'(ε)`. -/
theorem generalTwoScaleDeviation_real_le {ε q C T Y : ℝ} (hε : 0 ≤ ε) (hεq : ε ≤ 3 * q)
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hY : 0 ≤ Y) :
    (2 * ε * (C * T + C * Y)) ^ 2 ≤ 72 * C ^ 2 * ((q * T) ^ 2 + (q * Y) ^ 2) := by
  have hB : 0 ≤ C * T + C * Y := by positivity
  have h1 : 2 * ε * (C * T + C * Y) ≤ 6 * q * (C * T + C * Y) := by
    nlinarith [mul_le_mul_of_nonneg_right hεq hB]
  have h0 : 0 ≤ 2 * ε * (C * T + C * Y) := by positivity
  calc (2 * ε * (C * T + C * Y)) ^ 2 ≤ (6 * q * (C * T + C * Y)) ^ 2 :=
        pow_le_pow_left₀ h0 h1 2
    _ = 36 * C ^ 2 * (q * T + q * Y) ^ 2 := by ring
    _ ≤ 72 * C ^ 2 * ((q * T) ^ 2 + (q * Y) ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (q * T - q * Y))]

/-- One term of `E'(ε)`: if `‖φ‖_{L̲²(□_m)}` and the `Ĥ̲⁻¹(□_m)` norm of the flux error are at
most `B`, then the term is at most `(2 ε B)²`. -/
theorem generalTwoScaleDeviation_term_le (hd : 0 < d) {a : GeneralCoefficientField d Λ} {A : Mat d}
    {ε : ℝ} (hε : 0 < ε) (k : Fin d) {φ : Vec d → ℝ} {Dφ : Vec d → Vec d} {B : ℝ} (hB : 0 ≤ B)
    (hrms : ENNReal.ofReal (scalarRms volume (triadicCube d (triadicScale ε)) φ) ≤
      ENNReal.ofReal B)
    (hflux : vectorHatNegativeSobolevNorm (triadicCube d (triadicScale ε))
        (fun x => (a x).mulVec (unitVector k + Dφ x) - A.mulVec (unitVector k)) ≤
      ENNReal.ofReal B) :
    (ENNReal.ofReal (scalarRms volume (ε • triadicCube d (triadicScale ε))
        (fun x => ε * φ (ε⁻¹ • x))) +
      vectorNegativeSobolevOneNorm 2 (ε • triadicCube d (triadicScale ε))
        (fun x => (a (ε⁻¹ • x)).mulVec (unitVector k + Dφ (ε⁻¹ • x)) -
          A.mulVec (unitVector k))) ^ 2 ≤ ENNReal.ofReal ((2 * ε * B) ^ 2) := by
  obtain ⟨T, hT⟩ : ∃ T : Set (Vec d), T = triadicCube d (triadicScale ε) := ⟨_, rfl⟩
  rw [← hT] at hrms hflux ⊢
  have hT0 : volume T ≠ 0 := by rw [hT]; exact volume_triadicCube_ne_zero d _
  have hTt : volume T ≠ ⊤ := by rw [hT]; exact volume_triadicCube_ne_top d _
  have hR : ENNReal.ofReal (scalarRms volume (ε • T) (fun x => ε * φ (ε⁻¹ • x))) ≤
      ENNReal.ofReal (ε * B) := by
    rw [scalarRms_rescaled hε, ENNReal.ofReal_mul hε.le, ENNReal.ofReal_mul hε.le]
    exact mul_le_mul_right hrms _
  have hN : vectorNegativeSobolevOneNorm 2 (ε • T)
      (fun x => (a (ε⁻¹ • x)).mulVec (unitVector k + Dφ (ε⁻¹ • x)) - A.mulVec (unitVector k)) ≤
        ENNReal.ofReal (ε * B) := by
    calc _ ≤ ∑ i : Fin d, ENNReal.ofReal ε * hatNegativeSobolevNorm T
          (fun x => ((a x).mulVec (unitVector k + Dφ x) - A.mulVec (unitVector k)) i) := by
          unfold vectorNegativeSobolevOneNorm
          refine Finset.sum_le_sum fun i _ => ?_
          exact (negativeSobolevOneNorm_comp_inv_smul_le hd hT0 hε
            (fun x => ((a x).mulVec (unitVector k + Dφ x) - A.mulVec (unitVector k)) i)).trans
            (mul_le_mul_right
              (negativeSobolevOneNorm_two_zero_le_hatNegativeSobolevNorm hT0 hTt _) _)
      _ = ENNReal.ofReal ε * vectorHatNegativeSobolevNorm T
          (fun x => (a x).mulVec (unitVector k + Dφ x) - A.mulVec (unitVector k)) := by
          rw [vectorHatNegativeSobolevNorm, Finset.mul_sum]
      _ ≤ ENNReal.ofReal ε * ENNReal.ofReal B := mul_le_mul_right hflux _
      _ = ENNReal.ofReal (ε * B) := (ENNReal.ofReal_mul hε.le).symm
  calc _ ≤ (ENNReal.ofReal (ε * B) + ENNReal.ofReal (ε * B)) ^ 2 :=
        pow_le_pow_left₀ (zero_le) (add_le_add hR hN) 2
    _ = ENNReal.ofReal ((2 * ε * B) ^ 2) := by
        have h0 : 0 ≤ ε * B := mul_nonneg hε.le hB
        rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_pow (add_nonneg h0 h0)]
        congr 1
        ring

/-- `3^{-m} · 3^{m - mα(d-s)} = (3^{-m})^{α(d-s)}`. -/
theorem inv_three_pow_mul_rpow_sub_eq (m : ℕ) (x : ℝ) :
    ((3 : ℝ) ^ m)⁻¹ * (3 : ℝ) ^ ((m : ℝ) - m * x) = ((3 : ℝ) ^ m)⁻¹ ^ x := by
  have h1 : (3 : ℝ) ^ ((m : ℝ) - m * x) = (3 : ℝ) ^ (m : ℝ) / (3 : ℝ) ^ ((m : ℝ) * x) := by
    rw [← Real.rpow_sub (by norm_num)]
  have h2 : ((3 : ℝ) ^ m)⁻¹ ^ x = ((3 : ℝ) ^ ((m : ℝ) * x))⁻¹ := by
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [h1, h2, Real.rpow_natCast]
  have : (0 : ℝ) < (3 : ℝ) ^ ((m : ℝ) * x) := by positivity
  field_simp

/-- **The bound of `E'(ε)` for the correctors of Section 10.4**, (1.57) with the homogenized matrix
`ā` and the correctors of `exists_correctors` on `□_m`, `m = m(ε)`: for every `s ∈ (0, d)` there
is `C` such that for every law `P`, every `ā` and every scale `m` there is a random variable
`Y = O₁(C 3^{m - ms})`, `Y ≥ 0`, such that for every `ε ∈ (0, 1]` with `m(ε) = m` and every field
`a` there are correctors `φ_k, Dφ_k ∈ H¹(□_m)` with `∇·(a(e_k + Dφ_k)) = 0` weakly in `□_m` and
`E'(ε) ≤ C (3^{-2mα(d-s)} + (3^{-m} Y(a))²)`. The random variable depends on the scale only, so
that countably many of them can be summed over the scales. -/
theorem exists_generalTwoScaleDeviation_le (hd : 2 ≤ d) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / d ∧ ∃ CE : ℝ, 0 ≤ CE ∧
      ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      ∀ abar : Mat d, IsEffectiveMatrix P abar → ∀ m : ℕ,
      ∃ Y : GeneralCoefficientField d Λ → ℝ,
        OsBound P Y 1 (C * (3 : ℝ) ^ ((m : ℝ) - m * s)) ∧ (∀ a, 0 ≤ Y a) ∧
        ∀ a : GeneralCoefficientField d Λ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → triadicScale ε = m →
          ∃ (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d),
            (∀ k, H1 (triadicCube d (triadicScale ε)) (φ k) (Dφ k)) ∧
            (∀ k, HasWeakDivergence (triadicCube d (triadicScale ε))
              (fun x => (a x).mulVec (unitVector k + Dφ k x)) (fun _ => 0)) ∧
            generalTwoScaleDeviation a abar ε φ Dφ ≤
              ENNReal.ofReal (C * (((3 : ℝ) ^ triadicScale ε)⁻¹ ^ (2 * α * ((d : ℝ) - s)) +
                (((3 : ℝ) ^ triadicScale ε)⁻¹ * Y a) ^ 2)) ∧
            generalTwoScaleDeviation a abar ε φ Dφ ≤ ENNReal.ofReal CE := by
  have hd0 : 0 < d := by omega
  obtain ⟨α, hα0, hα1, Cd, hCd, hmain⟩ := exists_correctors (Λ := Λ) hd
  refine ⟨α, hα0, hα1, 36 * d * Cd ^ 2, by positivity, fun s hs hsd => ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := hmain s hs hsd
  have hdC : (0 : ℝ) ≤ 72 * d * C₀ ^ 2 := by positivity
  refine ⟨C₀ + 72 * d * C₀ ^ 2, by positivity, fun P hP abar hrep m => ?_⟩
  obtain ⟨Y, hY, hY0, hex⟩ := h P hP abar hrep m
  refine ⟨Y, hY.mono_scale (mul_le_mul_of_nonneg_right (by linarith) (by positivity)), hY0,
    fun a ε hε hε1 hεm => ?_⟩
  subst hεm
  choose φ Dφ hH1 hdiv _ hflux hrms hdetf hdetr using hex a
  -- `E'(ε) ≤ C(d, Λ)`: `‖φ_k‖_{L̲²(□_m)}` and the flux error in `Ĥ⁻¹(□_m)` are at most
  -- `C 3^m`, and `ε ≤ 3 · 3^{-m}`
  have hε3 : ε * (3 : ℝ) ^ triadicScale ε ≤ 3 := by
    have h3 : ((3 : ℝ) ^ triadicScale ε)⁻¹ * (3 : ℝ) ^ triadicScale ε = 1 :=
      inv_mul_cancel₀ (by positivity)
    calc ε * (3 : ℝ) ^ triadicScale ε
        ≤ 3 * ((3 : ℝ) ^ triadicScale ε)⁻¹ * (3 : ℝ) ^ triadicScale ε :=
          mul_le_mul_of_nonneg_right (three_pow_triadicScale_bounds hε hε1).2.le (by positivity)
      _ = 3 := by rw [mul_assoc, h3, mul_one]
  have hEc : generalTwoScaleDeviation a abar ε φ Dφ ≤ ENNReal.ofReal (36 * d * Cd ^ 2) := by
    have hterm : ∀ k, (ENNReal.ofReal (scalarRms volume (ε • triadicCube d (triadicScale ε))
          (fun x => ε * φ k (ε⁻¹ • x))) +
        vectorNegativeSobolevOneNorm 2 (ε • triadicCube d (triadicScale ε))
          (fun x => (a (ε⁻¹ • x)).mulVec (unitVector k + Dφ k (ε⁻¹ • x)) -
            abar.mulVec (unitVector k))) ^ 2 ≤ ENNReal.ofReal (36 * Cd ^ 2) := fun k => by
      have hB : (0 : ℝ) ≤ Cd * (3 : ℝ) ^ triadicScale ε := mul_nonneg hCd (by positivity)
      refine (generalTwoScaleDeviation_term_le hd0 hε k hB (hdetr k)
        (le_add_self.trans (hdetf k))).trans (ENNReal.ofReal_le_ofReal ?_)
      have h0 : 0 ≤ 2 * ε * (Cd * (3 : ℝ) ^ triadicScale ε) :=
        mul_nonneg (mul_nonneg zero_le_two hε.le) hB
      have h6 : 2 * ε * (Cd * (3 : ℝ) ^ triadicScale ε) ≤ 6 * Cd := by
        calc 2 * ε * (Cd * (3 : ℝ) ^ triadicScale ε)
            = 2 * Cd * (ε * (3 : ℝ) ^ triadicScale ε) := by ring
          _ ≤ 2 * Cd * 3 := mul_le_mul_of_nonneg_left hε3 (by linarith)
          _ = 6 * Cd := by ring
      calc (2 * ε * (Cd * (3 : ℝ) ^ triadicScale ε)) ^ 2 ≤ (6 * Cd) ^ 2 :=
            pow_le_pow_left₀ h0 h6 2
        _ = 36 * Cd ^ 2 := by ring
    unfold generalTwoScaleDeviation
    calc _ ≤ ∑ _k : Fin d, ENNReal.ofReal (36 * Cd ^ 2) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = ENNReal.ofReal (36 * d * Cd ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
          congr 1
          ring
  refine ⟨φ, Dφ, hH1, hdiv, ?_, hEc⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = triadicScale ε := ⟨_, rfl⟩
  rw [← hm] at hflux hrms ⊢
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = α * ((d : ℝ) - s) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((3 : ℝ) ^ m)⁻¹ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (3 : ℝ) ^ ((m : ℝ) - m * α * ((d : ℝ) - s)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hT0 : 0 < T := by rw [hT]; positivity
  have hεq : ε ≤ 3 * q := by
    have := (three_pow_triadicScale_bounds hε hε1).2
    rw [← hm] at this
    rw [hq]; exact this.le
  have hqT : q * T = q ^ x := by
    rw [hq, hT, hx, ← inv_three_pow_mul_rpow_sub_eq m (α * ((d : ℝ) - s))]
    congr 2
    ring
  have hqT2 : (q * T) ^ 2 = q ^ (2 * α * ((d : ℝ) - s)) := by
    rw [hqT, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    congr 1
    rw [hx]
    push_cast
    ring
  have hterm : ∀ k, (ENNReal.ofReal (scalarRms volume (ε • triadicCube d m)
        (fun x => ε * φ k (ε⁻¹ • x))) +
      vectorNegativeSobolevOneNorm 2 (ε • triadicCube d m)
        (fun x => (a (ε⁻¹ • x)).mulVec (unitVector k + Dφ k (ε⁻¹ • x)) -
          abar.mulVec (unitVector k))) ^ 2 ≤
      ENNReal.ofReal (72 * C₀ ^ 2 * (q ^ (2 * α * ((d : ℝ) - s)) + (q * Y a) ^ 2)) := fun k => by
    subst hm
    have hBdef : (0 : ℝ) ≤ C₀ * T + C₀ * Y a := by
      have := hY0 a; positivity
    have h1 : vectorHatNegativeSobolevNorm (triadicCube d (triadicScale ε))
        (fun x => (a x).mulVec (unitVector k + Dφ k x) - abar.mulVec (unitVector k)) ≤
        ENNReal.ofReal (C₀ * T + C₀ * Y a) := by
      have h := hflux k
      rw [← hT] at h
      exact le_add_self.trans h
    have h2 : ENNReal.ofReal (scalarRms volume (triadicCube d (triadicScale ε)) (φ k)) ≤
        ENNReal.ofReal (C₀ * T + C₀ * Y a) := by
      have h := hrms k
      rw [← hT] at h
      exact h
    refine (generalTwoScaleDeviation_term_le hd0 hε k hBdef h2 h1).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← hqT2]
    exact generalTwoScaleDeviation_real_le hε.le hεq hC₀.le hT0.le (hY0 a)
  unfold generalTwoScaleDeviation
  rw [← hm]
  rw [← hq]
  calc _ ≤ ∑ _k : Fin d, ENNReal.ofReal (72 * C₀ ^ 2 *
          (q ^ (2 * α * ((d : ℝ) - s)) + (q * Y a) ^ 2)) := Finset.sum_le_sum fun k _ => hterm k
    _ = ENNReal.ofReal (72 * d * C₀ ^ 2 *
          (q ^ (2 * α * ((d : ℝ) - s)) + (q * Y a) ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
        ring_nf
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ q ^ (2 * α * ((d : ℝ) - s)) + (q * Y a) ^ 2 := by
          have := hY0 a
          positivity
        nlinarith

end TwoScale

end QSH
