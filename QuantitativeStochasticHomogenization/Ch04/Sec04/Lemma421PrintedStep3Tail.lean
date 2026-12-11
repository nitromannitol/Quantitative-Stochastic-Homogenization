import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep3Regularity
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Round
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus

/-!
# Lemma 4.21 by the printed route: Step 3, the remainder of (4.93) for `ũ_j - v_j`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21, Step 3 (AKM.txt 10370-10375).
Filled gap (audit qa-310): Lemma 4.20 bounds `‖ũ_j - v_j‖_{L²(Ψ_S)}` by the average of
`|Φ_{σS} ∗ (ũ_j - v_j)|²` without the localization `1_{B_T}` of `I`; the passage to
`I[ũ_j - v_j]` is (4.93) of Step 1, whose remainder
`∫_{T/S}^∞ t^{d+1} e^{-t²/c} ‖ũ_j - v_j‖²_{L̲²(B_{tS})} dt` is bounded here by printed tools:
* the growth of `f = ũ_j - v_j ∈ A_m` above `T` from Theorem 3.8 (i)_m (the polynomial `p` with
  (3.40)) and the growth of polynomials (3.27) (`scalarRms_growth_of_statementI`);
* the Gaussian tail at the growth exponent `d + 2m` (`lintegral_tail_le_of_growth_pow`, the
  tool of Step 2's tail term at a general exponent).
The result (`remainder_4_93_le_of_statementI`) is `≤ C ‖f‖²_{L̲²(B_T)} (S/T)^{2m} e^{-(T/S)²/(2c)}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The Gaussian tail at growth exponent `d + 2n`**: if `F(t) ≤ A (tS)^{d+2n}` for `t > τ`, then
`∫_τ^∞ t^{d+1} e^{-t²/C} (tS)^{-d} F(t) dt ≤ M A S^{2n} e^{-τ²/(2C)}` with `M(d, n, C)`. -/
theorem lintegral_tail_le_of_growth_pow {C : ℝ} (hC : 0 < C) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (S A τ : ℝ), 0 < S → 0 ≤ A → 0 ≤ τ → ∀ F : ℝ → ℝ≥0∞,
      (∀ t, τ < t → F t ≤ ENNReal.ofReal (A * (t * S) ^ (d + 2 * n))) →
      ∫⁻ t in Ioi τ, ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / C) *
          (t * S) ^ (-(d : ℝ))) * F t ≤
        ENNReal.ofReal (M * A * S ^ (2 * n) * Real.exp (-τ ^ 2 / (2 * C))) := by
  set b : ℝ := 1 / (2 * C) with hbdef
  have hb : 0 < b := by positivity
  have hint : IntegrableOn (fun t : ℝ => t ^ ((d : ℝ) + 2 * n + 1) * Real.exp (-b * t ^ 2))
      (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hb (by
      have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      linarith)
  set M : ℝ := ∫ t in Ioi (0 : ℝ), t ^ ((d : ℝ) + 2 * n + 1) * Real.exp (-b * t ^ 2) with hMdef
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have ht0 : 0 < t := ht
    positivity
  refine ⟨M, hM, fun S A τ hS hA hτ F hF => ?_⟩
  set K : ℝ := A * S ^ (2 * n) * Real.exp (-τ ^ 2 / (2 * C)) with hKdef
  have hK : 0 ≤ K := by positivity
  calc ∫⁻ t in Ioi τ, ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / C) *
          (t * S) ^ (-(d : ℝ))) * F t
      ≤ ∫⁻ t in Ioi τ, ENNReal.ofReal (K * (t ^ ((d : ℝ) + 2 * n + 1) *
          Real.exp (-b * t ^ 2))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := lt_of_le_of_lt hτ ht
        have htS : 0 < t * S := mul_pos ht0 hS
        have hW : 0 ≤ t ^ (d + 1) * Real.exp (-t ^ 2 / C) * (t * S) ^ (-(d : ℝ)) := by positivity
        refine (mul_le_mul_of_nonneg_left (hF t ht) zero_le).trans ?_
        rw [← ENNReal.ofReal_mul hW]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : (t * S) ^ (-(d : ℝ)) * (t * S) ^ (d + 2 * n) = (t * S) ^ (2 * n) := by
          rw [← Real.rpow_natCast (t * S) (d + 2 * n), ← Real.rpow_add htS,
            show (-(d : ℝ)) + ((d + 2 * n : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
        have e2 : t ^ ((d : ℝ) + 2 * n + 1) = t ^ (d + 1) * t ^ (2 * n) := by
          rw [show (d : ℝ) + 2 * n + 1 = ((d + 1 + 2 * n : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast, pow_add]
        have e3 : Real.exp (-t ^ 2 / C) =
            Real.exp (-t ^ 2 / (2 * C)) * Real.exp (-b * t ^ 2) := by
          rw [← Real.exp_add, hbdef]
          congr 1
          field_simp
          ring
        have e4 : Real.exp (-t ^ 2 / (2 * C)) ≤ Real.exp (-τ ^ 2 / (2 * C)) := by
          refine Real.exp_le_exp.mpr ?_
          have htτ : τ < t := ht
          have h1 : τ ^ 2 ≤ t ^ 2 := by nlinarith
          have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * C)
          rw [neg_div, neg_div]
          linarith
        have hX : 0 ≤ A * S ^ (2 * n) * (t ^ ((d : ℝ) + 2 * n + 1) * Real.exp (-b * t ^ 2)) := by
          positivity
        calc t ^ (d + 1) * Real.exp (-t ^ 2 / C) * (t * S) ^ (-(d : ℝ)) *
              (A * (t * S) ^ (d + 2 * n))
            = t ^ (d + 1) * Real.exp (-t ^ 2 / C) * A *
                ((t * S) ^ (-(d : ℝ)) * (t * S) ^ (d + 2 * n)) := by ring
          _ = A * S ^ (2 * n) * (t ^ ((d : ℝ) + 2 * n + 1) * Real.exp (-b * t ^ 2)) *
                Real.exp (-t ^ 2 / (2 * C)) := by
              rw [e1, e3, e2, mul_pow]
              ring
          _ ≤ A * S ^ (2 * n) * (t ^ ((d : ℝ) + 2 * n + 1) * Real.exp (-b * t ^ 2)) *
                Real.exp (-τ ^ 2 / (2 * C)) := mul_le_mul_of_nonneg_left e4 hX
          _ = K * (t ^ ((d : ℝ) + 2 * n + 1) * Real.exp (-b * t ^ 2)) := by rw [hKdef]; ring
    _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (K * (t ^ ((d : ℝ) + 2 * n + 1) *
          Real.exp (-b * t ^ 2))) :=
        lintegral_mono_set (Ioi_subset_Ioi hτ)
    _ = ENNReal.ofReal (K * M) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul K)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => by
            have ht0 : 0 < t := ht
            positivity)), integral_const_mul]
    _ = _ := by rw [hKdef]; ring_nf

/-- **Growth of `f ∈ A_m` above `T`** from Theorem 3.8 (i)_m (the polynomial `p` with (3.40)
above `X`) and the growth (3.27) of polynomials: if `X ≤ T` and `C T^{-δ} ≤ ½`, then
`‖f‖_{L̲²(B_R)} ≤ G (1 + C) (R/T)^m ‖f‖_{L̲²(B_T)}` for `R ≥ T`, with `G(d, m)`. -/
theorem scalarRms_growth_of_statementI (m : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (A : Mat d) (C δ X T : ℝ) (f p : Vec d → ℝ), 0 ≤ C → 0 < δ → 1 ≤ X →
      X ≤ T → C * T ^ (-δ) ≤ 1 / 2 → (∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R))) →
      p ∈ harmonicPolys A m →
      (∀ R : ℝ, X ≤ R → scalarRms volume (ball 0 R) (fun x => f x - p x) ≤
        C * R ^ (-δ) * scalarRms volume (ball 0 R) p) →
      ∀ R : ℝ, T ≤ R → scalarRms volume (ball 0 R) f ≤
        G * (1 + C) * (R / T) ^ m * scalarRms volume (ball 0 T) f := by
  obtain ⟨Cp, hCp, hgrow⟩ := scalarRms_poly_growth (d := d) m
  refine ⟨2 * Cp, by positivity,
    fun A C δ X T f p hC hδ hX1 hXT hsmall hf hp hI R hTR => ?_⟩
  have hT : 0 < T := lt_of_lt_of_le (by linarith) hXT
  have hR : 0 < R := lt_of_lt_of_le hT hTR
  obtain ⟨P, hP, hPe⟩ := hp.1
  have hpe : p = fun x => MvPolynomial.eval x P := funext hPe
  have hpm : ∀ ρ, MemLp p 2 (volume.restrict (ball (0 : Vec d) ρ)) := fun ρ =>
    memLp_ball_of_mem_harmonicPolys hp 0 ρ
  -- `‖p‖_{B_T} ≤ 2 ‖f‖_{B_T}`
  have hNT : scalarRms volume (ball 0 T) p ≤ 2 * scalarRms volume (ball 0 T) f := by
    have h1 := scalarRms_le_add_of_sub (hf T hT) (hpm T)
    have h2 := hI T hXT
    have h3 : C * T ^ (-δ) * scalarRms volume (ball 0 T) p ≤
        1 / 2 * scalarRms volume (ball 0 T) p :=
      mul_le_mul_of_nonneg_right hsmall (scalarRms_nonneg _ _)
    linarith
  -- `‖f‖_{B_R} ≤ (1 + C) ‖p‖_{B_R}`
  have hNR : scalarRms volume (ball 0 R) f ≤ (1 + C) * scalarRms volume (ball 0 R) p := by
    have h1 := scalarRms_le_add_of_sub (hpm R) (hf R hR)
    have h1' : scalarRms volume (ball 0 R) (fun x => p x - f x) =
        scalarRms volume (ball 0 R) (fun x => f x - p x) := by
      have e : (fun x => p x - f x) = fun x => -1 * (f x - p x) := by
        funext x
        ring
      rw [e, scalarRms_const_mul, abs_neg, abs_one, one_mul]
    have h2 := hI R (hXT.trans hTR)
    have hRd : R ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    have h3 : C * R ^ (-δ) * scalarRms volume (ball 0 R) p ≤ C * scalarRms volume (ball 0 R) p :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hRd) (scalarRms_nonneg _ _)
    linarith
  -- (3.27): `‖p‖_{B_R} ≤ Cp (R/T)^m ‖p‖_{B_T}`
  have hPR : scalarRms volume (ball 0 R) p ≤ Cp * (R / T) ^ m * scalarRms volume (ball 0 T) p := by
    rw [hpe]
    exact hgrow P hP T R hT hTR
  have hq : 0 ≤ (R / T) ^ m := by positivity
  calc scalarRms volume (ball 0 R) f ≤ (1 + C) * scalarRms volume (ball 0 R) p := hNR
    _ ≤ (1 + C) * (Cp * (R / T) ^ m * (2 * scalarRms volume (ball 0 T) f)) := by
        refine mul_le_mul_of_nonneg_left (hPR.trans ?_) (by linarith)
        exact mul_le_mul_of_nonneg_left hNT (by positivity)
    _ = 2 * Cp * (1 + C) * (R / T) ^ m * scalarRms volume (ball 0 T) f := by ring

/-- **The remainder of (4.93) for `ũ_j - v_j`** (filled gap of Step 3, audit qa-310,
AKM.txt 10374): under the hypotheses of `scalarRms_growth_of_statementI` for `f = ũ_j - v_j`
and `S ≤ T`, `∫_{T/S}^∞ t^{d+1} e^{-t²/c} (tS)^{-d} ∫_{B_{tS}} f² dt
  ≤ K ‖f‖²_{L̲²(B_T)} (S/T)^{2m} e^{-(T/S)²/(2c)}` with `K(d, m, c, C)`. -/
theorem remainder_4_93_le_of_statementI {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ (A : Mat d) (C δ X S T : ℝ) (f p : Vec d → ℝ), 0 ≤ C → 0 < δ →
      1 ≤ X → X ≤ T → 0 < S → S ≤ T → C * T ^ (-δ) ≤ 1 / 2 →
      (∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R))) → p ∈ harmonicPolys A m →
      (∀ R : ℝ, X ≤ R → scalarRms volume (ball 0 R) (fun x => f x - p x) ≤
        C * R ^ (-δ) * scalarRms volume (ball 0 R) p) →
      ∫⁻ t in Ioi (T / S), ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / c) *
          (t * S) ^ (-(d : ℝ))) * ∫⁻ x in ball 0 (t * S), ENNReal.ofReal (f x ^ 2) ≤
        ENNReal.ofReal (K₁ * (1 + C) ^ 2 * scalarRms volume (ball 0 T) f ^ 2 *
          (S / T) ^ (2 * m) * Real.exp (-(T / S) ^ 2 / (2 * c))) := by
  obtain ⟨G, hG, hgrowth⟩ := scalarRms_growth_of_statementI (d := d) m
  obtain ⟨M, hM, htail⟩ := lintegral_tail_le_of_growth_pow (d := d) hc m
  set ω : ℝ := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 ≤ ω := ENNReal.toReal_nonneg
  refine ⟨M * ω * G ^ 2, by positivity,
    fun A C δ X S T f p hC hδ hX1 hXT hS hST hsmall hf hp hI => ?_⟩
  have hT : 0 < T := lt_of_lt_of_le hS hST
  set N : ℝ := scalarRms volume (ball 0 T) f with hN
  have hN0 : 0 ≤ N := scalarRms_nonneg _ _
  set Aco : ℝ := ω * (G * (1 + C) * N) ^ 2 * (T ^ m)⁻¹ ^ 2 with hAco
  have hAco0 : 0 ≤ Aco := by positivity
  have hF : ∀ t, T / S < t → ∫⁻ x in ball 0 (t * S), ENNReal.ofReal (f x ^ 2) ≤
      ENNReal.ofReal (Aco * (t * S) ^ (d + 2 * m)) := by
    intro t ht
    have hTt : T < t * S := by rwa [div_lt_iff₀ hS] at ht
    have htS : 0 < t * S := lt_trans hT hTt
    rw [lintegral_ball_sq_eq_scalarRms (hf _ htS)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hvol : volume.real (ball (0 : Vec d) (t * S)) = (t * S) ^ d * ω := by
      rw [measureReal_def, volume_ball_eq_unit_mul 0 htS, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), hω]
    have hg := hgrowth A C δ X T f p hC hδ hX1 hXT hsmall hf hp hI (t * S) hTt.le
    have hg0 : 0 ≤ scalarRms volume (ball 0 (t * S)) f := scalarRms_nonneg _ _
    have hsq := pow_le_pow_left₀ hg0 hg 2
    rw [hvol]
    have e : Aco * (t * S) ^ (d + 2 * m) =
        (t * S) ^ d * ω * (G * (1 + C) * (t * S / T) ^ m * N) ^ 2 := by
      rw [hAco, div_pow, pow_add, pow_mul]
      field_simp
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have h := htail S Aco (T / S) hS hAco0 (by positivity) _ hF
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  have h1 : T ^ (m * 2) * T⁻¹ ^ (m * 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hT.ne', one_pow]
  rw [hAco, div_pow, pow_mul]
  field_simp
  linear_combination (-(M * ω * G ^ 2 * N ^ 2 * S ^ (m * 2))) * h1

end QSH
