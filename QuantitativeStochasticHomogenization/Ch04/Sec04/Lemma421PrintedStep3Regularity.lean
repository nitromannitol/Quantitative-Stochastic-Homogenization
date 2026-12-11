import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38IIOne
import QuantitativeStochasticHomogenization.Ch03.Sec03.Implication348
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientCentering
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallPoincareFromPDE
import QuantitativeStochasticHomogenization.AppD.MaximalFunction
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates

/-!
# Lemma 4.21 by the printed route: Step 3, the estimate (4.100)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21, Step 3 (AKM.txt 10319-10327): "Since `w_j ∈ K` and
`r ⩾ Y_{γs}`, we have, by Theorem 3.8, that there exists `ũ_j ∈ A_m` such that, for every
`t ∈ [S, T]`,
`‖w_j - ũ_j‖_{L̲²(B_t)} ⩽ C (t/T)^{m+1} ‖w_j - (w_j)_{B_T}‖_{L̲²(B_T)} ⩽ C (t/T)^{m+1} T`."  (4.100)

`estimate_4_100` is this step for one coefficient field: Theorem 3.8 (iii)_m enters as the
hypothesis `hIII` (its conclusion above the scale `X`, at the origin, in the form of
`StatementIII`), applied to `w_j - (w_j)_{B_T}` on `B_T`; the second inequality is the Poincaré
inequality on `B_T` and `w_j ∈ K` (`IsLocalizationAdmissible`). The conclusion is written with the
lower integrals `∫_{B_t} (w_j - ũ_j)² ≤ t^d (K (t/T)^{m+1} T)²` used by
`objective_le_of_estimate_4_100` (the factor `|B_1|` is part of `K`).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `∫_{B_t} f² = |B_t| ‖f‖²_{L̲²(B_t)}` as a lower integral, for `f ∈ L²(B_t)`. -/
theorem lintegral_ball_sq_eq_scalarRms {t : ℝ} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) t))) :
    ∫⁻ x in ball 0 t, ENNReal.ofReal (f x ^ 2) =
      ENNReal.ofReal (volume.real (ball (0 : Vec d) t) * scalarRms volume (ball 0 t) f ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg (f x))]
  congr 1
  unfold scalarRms
  rw [Real.sq_sqrt (setAverage_nonneg_of_nonneg fun x => sq_nonneg (f x)), setAverage_eq,
    smul_eq_mul]
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := ball (0 : Vec d) t)) with h0 | hpos
  · rw [← h0, zero_mul]
    have h0' : volume (ball (0 : Vec d) t) = 0 := by
      rw [measureReal_def] at h0
      exact (ENNReal.toReal_eq_zero_iff _).mp h0.symm |>.resolve_right (volume_ball_ne_top' 0 t)
    rw [Measure.restrict_zero_set h0', integral_zero_measure]
  · field_simp

/-- **(4.100)** (AKM.txt 10319-10327), for one coefficient field. If Theorem 3.8 (iii)_m holds
above the scale `X` (hypothesis `hIII`) and `X ≤ S ≤ T`, then for `w ∈ K` (normalized gradient
`L̲²(B_T)` norm at most `C_w`) there is `ũ ∈ A_m` with
`∫_{B_t} (w - ũ)² ≤ t^d (K₀ C C_w (t/T)^{m+1} T)²` for every `t ∈ [S, T]`, where `K₀(d)`.

Proof as printed: (iii)_m applied to the solution `w - (w)_{B_T}` of `B_T` gives `φ ∈ A_m`, and
`ũ = (w)_{B_T} + φ ∈ A_m`; then the Poincaré inequality bounds `‖w - (w)_{B_T}‖_{L̲²(B_T)}` by
`C T ‖∇w‖_{L̲²(B_T)} ≤ C C_w T`. -/
theorem estimate_4_100 (hd : 2 ≤ d) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {Λ : ℝ} (a : CoefficientField d Λ) (m : ℕ) (C X S T Cw : ℝ),
      0 ≤ C → 0 < S → X ≤ S → S ≤ T →
      (∀ R : ℝ, X ≤ R → ∀ u, IsSolutionBall a R u → ∃ φ ∈ solutionGrowthSpace a m,
        ∀ r : ℝ, X ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
          C * (r / R) ^ (m + 1) * scalarRms volume (ball 0 R) u) →
      ∀ w : LocalHarmonic a 0 T, IsLocalizationAdmissible Cw w →
      ∃ u ∈ solutionGrowthSpace a m, ∀ t, S ≤ t → t ≤ T →
        ∫⁻ x in ball 0 t, ENNReal.ofReal ((w.potential x - u x) ^ 2) ≤
          ENNReal.ofReal (t ^ d * (K₀ * C * Cw * (t / T) ^ (m + 1) * T) ^ 2) := by
  obtain ⟨CP, hCP, hP⟩ := ballPoincareEstimate_from_pde d hd
  set ω : ℝ := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 ≤ ω := ENNReal.toReal_nonneg
  refine ⟨Real.sqrt ω * CP + 1, by positivity,
    fun a m C X S T Cw hC hS hXS hST hIII w hw => ?_⟩
  have hT : 0 < T := lt_of_lt_of_le hS hST
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) T)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 T)
  set c : ℝ := ⨍ z in ball 0 T, w.potential z with hc
  set u₀ : Vec d → ℝ := fun x => w.potential x - c with hu₀
  have hg : MemLp w.grad 2 (volume.restrict (ball (0 : Vec d) T)) :=
    MemLp.of_eval fun i => w.memLp_grad i
  have hsol : IsSolutionBall a T u₀ :=
    ⟨w.square_integrable.sub (memLp_const c), w.grad, fun i => w.memLp_grad i,
      hasWeakGradient_sub_const _ w.weak_gradient c, w.harmonic⟩
  obtain ⟨φ, hφ, hbd⟩ := hIII T (hXS.trans hST) u₀ hsol
  refine ⟨fun x => c + φ x, add_mem_solutionGrowthSpace
    (solutionGrowthSpace_mono (Nat.zero_le m) (const_mem_solutionGrowthSpace a c)) hφ,
    fun t hSt htT => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le hS hSt
  have hCw : 0 ≤ Cw := (Real.sqrt_nonneg _).trans hw
  -- the Poincaré inequality: `‖u₀‖_{L̲²(B_T)} ≤ CP T C_w`
  have hpoinc : scalarRms volume (ball 0 T) u₀ ≤ CP * T * Cw := by
    have h := hP 0 T hT w.potential w.grad w.square_integrable hg w.weak_gradient
    simp only [sq_abs] at h
    have hV : 0 ≤ (volume.real (ball (0 : Vec d) T))⁻¹ := inv_nonneg.2 measureReal_nonneg
    have hrms : vectorRms volume (ball 0 T) w.grad ≤ Cw := hw
    unfold vectorRms at hrms
    unfold scalarRms
    rw [setAverage_eq, smul_eq_mul, Real.sqrt_mul hV] at hrms ⊢
    calc Real.sqrt (volume.real (ball (0 : Vec d) T))⁻¹ * Real.sqrt (∫ x in ball 0 T, u₀ x ^ 2)
        ≤ Real.sqrt (volume.real (ball (0 : Vec d) T))⁻¹ *
            (CP * T * Real.sqrt (∫ x in ball 0 T, euclideanSq (w.grad x))) :=
          mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      _ = CP * T * (Real.sqrt (volume.real (ball (0 : Vec d) T))⁻¹ *
            Real.sqrt (∫ x in ball 0 T, euclideanSq (w.grad x))) := by ring
      _ ≤ CP * T * Cw := mul_le_mul_of_nonneg_left hrms (by positivity)
  -- (iii)_m at `t`
  have hq : 0 ≤ (t / T) ^ (m + 1) := by positivity
  have hrms : scalarRms volume (ball 0 t) (fun x => u₀ x - φ x) ≤
      C * (t / T) ^ (m + 1) * (CP * T * Cw) :=
    (hbd t (hXS.trans hSt) htT).trans (mul_le_mul_of_nonneg_left hpoinc (by positivity))
  have hmem : MemLp (fun x => u₀ x - φ x) 2 (volume.restrict (ball (0 : Vec d) t)) := by
    have hsub := ball_zero_subset_ball_zero (d := d) htT
    exact (hsol.1.mono_measure (Measure.restrict_mono hsub le_rfl)).sub (hφ.1 t ht).1
  refine (le_of_eq ?_).trans (ENNReal.ofReal_le_ofReal (?_ : volume.real (ball (0 : Vec d) t) *
    scalarRms volume (ball 0 t) (fun x => u₀ x - φ x) ^ 2 ≤ _))
  · rw [← lintegral_ball_sq_eq_scalarRms hmem]
    refine lintegral_congr fun x => ?_
    simp only [hu₀]
    congr 1
    ring
  have hvol : volume.real (ball (0 : Vec d) t) = t ^ d * ω := by
    rw [measureReal_def, volume_ball_eq_unit_mul 0 ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), hω]
  rw [hvol]
  have h0 : 0 ≤ scalarRms volume (ball 0 t) (fun x => u₀ x - φ x) := scalarRms_nonneg _ _
  set Q : ℝ := C * Cw * (t / T) ^ (m + 1) * T with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have h1 : scalarRms volume (ball 0 t) (fun x => u₀ x - φ x) ≤ CP * Q := by
    rw [hQ]
    nlinarith [hrms]
  have h2 : ω * scalarRms volume (ball 0 t) (fun x => u₀ x - φ x) ^ 2 ≤
      ((Real.sqrt ω * CP + 1) * Q) ^ 2 := by
    have hs := Real.sq_sqrt hω0
    have h3 : Real.sqrt ω * scalarRms volume (ball 0 t) (fun x => u₀ x - φ x) ≤
        (Real.sqrt ω * CP + 1) * Q := by
      have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg ω)
      nlinarith
    have h4 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg ω) h0) h3 2
    rw [mul_pow, hs] at h4
    exact h4
  have e : (Real.sqrt ω * CP + 1) * C * Cw * (t / T) ^ (m + 1) * T =
      (Real.sqrt ω * CP + 1) * Q := by
    rw [hQ]
    ring
  rw [e]
  calc t ^ d * ω * scalarRms volume (ball 0 t) (fun x => u₀ x - φ x) ^ 2
      = t ^ d * (ω * scalarRms volume (ball 0 t) (fun x => u₀ x - φ x) ^ 2) := by ring
    _ ≤ t ^ d * ((Real.sqrt ω * CP + 1) * Q) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

end QSH
