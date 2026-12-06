import QuantitativeStochasticHomogenization.Ch04.Sec04.BallCaccioppoli
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallPoincareFromPDE
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38RoundIII
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Translate
import QuantitativeStochasticHomogenization.Ch03.Sec03.LinearCoefficients
import QuantitativeStochasticHomogenization.Ch03.Sec03.Implication348
import QuantitativeStochasticHomogenization.Ch04.Sec04.SlopeLocalization
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationPerturbation
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses

/-!
# Step 3 of the proof of Lemma 4.15: the Gaussian energy of `v` at every centre, (4.54)–(4.55)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Step 3 of the proof of Lemma 4.15. The statements are deterministic: the conclusion of
Theorem 3.8 `(i)₁` at a centre `x` above a scale `Y` (the field `thm38_i` of `IsMinimalScale` at
`x`) is a hypothesis.

* `HarmonicA1.potential_mem_solutionGrowthSpace`: an element of `A₁` given with its gradient is in
  the space `A₁` of (3.38) used by Theorem 3.8.
* `gradient_estimate_at_centre`, the large-scale gradient estimate (3.19) at the centre `x` used in
  Step 3: if `‖∇w‖_{L̲²(B_t(x))} ≤ K` for all large `t`, then `‖∇w‖_{L̲²(B_ρ(x))} ≤ C K` for every
  `ρ ≥ Y`. It is derived from `(i)₁` at `x`: the slope `g` of the affine function `p` of `(i)₁`
  satisfies `|g| ≤ C K` (Poincaré on large balls), and Caccioppoli on `B_ρ(x) ⊆ B_{2ρ}(x)` with
  Poincaré gives `‖∇w‖_{L̲²(B_ρ(x))} ≤ C|g| + C ρ^{-δ} ‖∇w‖_{L̲²(B_{2ρ}(x))}`, which is iterated.
* `energy_growth_at_centre`, (4.55): on `R ≥ Y(0)`, `‖∇w‖_{L̲²(B_t)} ≤ C ‖∇w‖_{L²(Φ_R)}` for all
  `t ≥ R` (Theorem 3.8 at `0` with `(w)_{B_R}` removed, Poincaré and Caccioppoli).
* `gaussian_energy_le_of_gradient_bound` and `gaussian_energy_at_centre`, (4.54):
  `∫ Φ_{x,r} |∇w|² ≤ C (1 + (Y(x)/r)^d) K²`, from the ball bounds and the Gaussian shell sum
  `integral_heatKernel_mul_le_of_ball_growth_univ`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

namespace Lemma415Energy

/-! ## Normalized integrals on balls -/

theorem volume_real_ball_pos' (x : Vec d) {t : ℝ} (ht : 0 < t) : 0 < volume.real (ball x t) := by
  rw [volume_real_ball_eq_mul x ht]
  have h1 : 0 < volume.real (ball (0 : Vec d) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' 0 1)
  positivity

theorem scalarRms_sq_eq (U : Set (Vec d)) (f : Vec d → ℝ) :
    scalarRms volume U f ^ 2 = (volume.real U)⁻¹ * ∫ y in U, f y ^ 2 := by
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul, Real.sq_sqrt]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
    (integral_nonneg_of_ae (Eventually.of_forall fun y => sq_nonneg _))

theorem vectorRms_sq_eq (U : Set (Vec d)) (G : Vec d → Vec d) :
    vectorRms volume U G ^ 2 = (volume.real U)⁻¹ * ∫ y in U, euclideanSq (G y) := by
  unfold vectorRms
  rw [setAverage_eq, smul_eq_mul, Real.sq_sqrt]
  exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
    (integral_nonneg_of_ae (Eventually.of_forall fun y => euclideanSq_nonneg _))

/-! ## Affine functions -/

private theorem dot_sub_right'' (v y x : Vec d) : dot v (y - x) = dot v y - dot v x := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem dot_add_right'' (v y x : Vec d) : dot v (y + x) = dot v y + dot v x := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem dot_smul_right'' (v y : Vec d) (c : ℝ) : dot v (c • y) = c * dot v y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- An element of `Ā₁` is affine: `p(y) = p(x) + g·(y - x)`. -/
theorem exists_affine_of_mem_harmonicPolys_one {A : Mat d} {p : Vec d → ℝ}
    (hp : p ∈ harmonicPolys A 1) (x : Vec d) : ∃ g : Vec d, ∀ y, p y = p x + dot g (y - x) := by
  obtain ⟨⟨P, hdeg, hPe⟩, -⟩ := hp
  obtain ⟨v, hv⟩ := exists_dot_eq_homogeneousComponent_one P
  have hP : ∑ i ∈ Finset.range 2, MvPolynomial.homogeneousComponent i P = P := by
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    symm
    refine Finset.sum_subset (fun i hi => ?_) (fun i hi2 hi => ?_)
    · rw [Finset.mem_range] at hi ⊢
      omega
    · rw [Finset.mem_range] at hi hi2
      exact MvPolynomial.homogeneousComponent_eq_zero i P (by omega)
  have hsum : ∀ y, p y = P.coeff 0 + dot v y := by
    intro y
    rw [hPe, ← hv y, ← MvPolynomial.eval_C (σ := Fin d) (f := y) (P.coeff 0),
      ← MvPolynomial.homogeneousComponent_zero, ← map_add]
    conv_lhs => rw [← hP]
    simp [Finset.sum_range_succ]
  refine ⟨v, fun y => ?_⟩
  rw [hsum y, hsum x, dot_sub_right'']
  ring

/-- `‖k + g·(· - x)‖_{L̲²(B_t(x))} ≤ |k| + t|g|`. -/
theorem scalarRms_affine_le (x g : Vec d) (k : ℝ) {t : ℝ} (ht : 0 < t) :
    scalarRms volume (ball x t) (fun y => k + dot g (y - x)) ≤ |k| + t * euclideanNorm g := by
  set M := |k| + t * euclideanNorm g with hM
  have hM0 : 0 ≤ M := by have := zero_le_euclideanNorm g; positivity
  have hcont : Continuous fun y : Vec d => (k + dot g (y - x)) ^ 2 := by
    unfold dot; fun_prop
  have hpt : ∀ y ∈ ball x t, (k + dot g (y - x)) ^ 2 ≤ M ^ 2 := by
    intro y hy
    have hy' : euclideanNorm (y - x) < t := hy
    have h1 := abs_dot_le_euclideanNorm_mul g (y - x)
    have h2 : |k + dot g (y - x)| ≤ M := by
      refine (abs_add_le _ _).trans ?_
      have := mul_le_mul_of_nonneg_left hy'.le (zero_le_euclideanNorm g)
      rw [hM]; nlinarith
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hV := volume_real_ball_pos' x ht
  have hI : ∫ y in ball x t, (k + dot g (y - x)) ^ 2 ≤ M ^ 2 * volume.real (ball x t) := by
    have := setIntegral_mono_on (integrableOn_ball_of_continuous (z := x) hcont ht)
      (integrableOn_const (C := M ^ 2) (volume_ball_ne_top' x t)) (measurableSet_ball x t) hpt
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  have hsq : scalarRms volume (ball x t) (fun y => k + dot g (y - x)) ^ 2 ≤ M ^ 2 := by
    rw [scalarRms_sq_eq]
    calc (volume.real (ball x t))⁻¹ * ∫ y in ball x t, (k + dot g (y - x)) ^ 2
        ≤ (volume.real (ball x t))⁻¹ * (M ^ 2 * volume.real (ball x t)) :=
          mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hV.le)
      _ = M ^ 2 := by field_simp
  exact (pow_le_pow_iff_left₀ (scalarRms_nonneg _ _) hM0 two_ne_zero).1 hsq

private theorem lower_aux (x g : Vec d) {k : ℝ} (hk : 0 ≤ k) {t : ℝ} (ht : 0 < t) :
    (k ^ 2 + (t * euclideanNorm g) ^ 2 / 4) * volume.real (ball x (t / 4)) ≤
      ∫ y in ball x t, (k + dot g (y - x)) ^ 2 := by
  set N := euclideanNorm g with hN
  have hN0 : 0 ≤ N := zero_le_euclideanNorm g
  set c : Vec d := x + (3 * t / 4) • (N⁻¹ • g) with hc
  have hgg : dot g (N⁻¹ • g) = N := by
    rw [dot_smul_right'']
    have : dot g g = N ^ 2 := by rw [hN, sq_euclideanNorm]; rfl
    rw [this]
    rcases eq_or_lt_of_le hN0 with h0 | hpos
    · rw [← h0]; simp
    · field_simp
  have hcx : euclideanNorm (c - x) ≤ 3 * t / 4 := by
    rw [hc, add_sub_cancel_left, euclideanNorm_smul, euclideanNorm_smul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * t / 4), abs_of_nonneg (inv_nonneg.2 hN0)]
    have : N⁻¹ * N ≤ 1 := by
      rcases eq_or_lt_of_le hN0 with h0 | hpos
      · rw [← h0]; simp
      · rw [inv_mul_cancel₀ hpos.ne']
    have h34 : (0 : ℝ) ≤ 3 * t / 4 := by positivity
    calc 3 * t / 4 * (N⁻¹ * euclideanNorm g) = 3 * t / 4 * (N⁻¹ * N) := by rw [hN]
      _ ≤ 3 * t / 4 * 1 := mul_le_mul_of_nonneg_left this h34
      _ = 3 * t / 4 := mul_one _
  have hsub : ball c (t / 4) ⊆ ball x t := ball_subset_ball_of_add_le (by linarith)
  have hpt : ∀ y ∈ ball c (t / 4), k ^ 2 + (t * N) ^ 2 / 4 ≤ (k + dot g (y - x)) ^ 2 := by
    intro y hy
    have hy' : euclideanNorm (y - c) < t / 4 := hy
    have hsplit : y - x = (3 * t / 4) • (N⁻¹ • g) + (y - c) := by
      rw [hc]; abel
    have hdot : dot g (y - x) = 3 * t / 4 * N + dot g (y - c) := by
      rw [hsplit, dot_add_right'', dot_smul_right'', hgg]
    have h1 := abs_dot_le_euclideanNorm_mul g (y - c)
    have h2 : -(N * (t / 4)) ≤ dot g (y - c) := by
      have := mul_le_mul_of_nonneg_left hy'.le hN0
      rw [← hN] at h1
      linarith [neg_abs_le (dot g (y - c))]
    have h3 : k + t * N / 2 ≤ k + dot g (y - x) := by rw [hdot]; nlinarith
    have h4 : 0 ≤ k + t * N / 2 := by positivity
    have h5 := mul_le_mul h3 h3 h4 (h4.trans h3)
    have h6 : 0 ≤ k * (t * N) := mul_nonneg hk (mul_nonneg ht.le hN0)
    nlinarith
  have hcont : Continuous fun y : Vec d => (k + dot g (y - x)) ^ 2 := by
    unfold dot; fun_prop
  have hint := integrableOn_ball_of_continuous (z := x) hcont ht
  have h1 := setIntegral_ge_of_const_le (measurableSet_ball c (t / 4))
    (volume_ball_ne_top' c (t / 4)) hpt (hint.mono_set hsub)
  have h2 : ∫ y in ball c (t / 4), (k + dot g (y - x)) ^ 2 ≤
      ∫ y in ball x t, (k + dot g (y - x)) ^ 2 :=
    setIntegral_mono_set hint (Eventually.of_forall fun y => sq_nonneg _) hsub.eventuallyLE
  have hvol : volume.real (ball c (t / 4)) = volume.real (ball x (t / 4)) := by
    rw [volume_real_ball_eq_mul c (by positivity), volume_real_ball_eq_mul x (by positivity)]
  calc (k ^ 2 + (t * N) ^ 2 / 4) * volume.real (ball x (t / 4))
      = volume.real (ball c (t / 4)) • (k ^ 2 + (t * N) ^ 2 / 4) := by
        rw [hvol, smul_eq_mul, mul_comm]
    _ ≤ _ := h1
    _ ≤ _ := h2

/-- `4^{-d} (k² + (t|g|)²/4) ≤ ‖k + g·(· - x)‖²_{L̲²(B_t(x))}`. -/
theorem le_scalarRms_affine_sq (x g : Vec d) (k : ℝ) {t : ℝ} (ht : 0 < t) :
    (k ^ 2 + (t * euclideanNorm g) ^ 2 / 4) / 4 ^ d ≤
      scalarRms volume (ball x t) (fun y => k + dot g (y - x)) ^ 2 := by
  have hI : (k ^ 2 + (t * euclideanNorm g) ^ 2 / 4) * volume.real (ball x (t / 4)) ≤
      ∫ y in ball x t, (k + dot g (y - x)) ^ 2 := by
    rcases le_total 0 k with hk | hk
    · exact lower_aux x g hk ht
    · have h := lower_aux x (-g) (neg_nonneg.2 hk) ht
      have e1 : euclideanNorm (-g) = euclideanNorm g := by
        rw [show -g = (-1 : ℝ) • g by simp, euclideanNorm_smul]; simp
      have e2 : ∀ y, (-k + dot (-g) (y - x)) ^ 2 = (k + dot g (y - x)) ^ 2 := fun y => by
        rw [show -g = (-1 : ℝ) • g by simp]
        simp only [dot, Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib]
        ring_nf
      simp only [e1, e2, neg_sq] at h
      exact h
  have hV := volume_real_ball_pos' x ht
  rw [scalarRms_sq_eq, volume_real_ball_eq_mul x (by positivity : 0 < t / 4)] at *
  rw [volume_real_ball_eq_mul x ht] at hV ⊢
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) := by
    have := volume_real_ball_pos' (0 : Vec d) one_pos
    rwa [volume_real_ball_eq_mul 0 one_pos, one_pow, one_mul] at this
  have htd : 0 < t ^ d := pow_pos ht d
  rw [div_pow] at hI
  rw [div_le_iff₀ (by positivity)]
  calc (k ^ 2 + (t * euclideanNorm g) ^ 2 / 4)
      = (t ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ *
          ((k ^ 2 + (t * euclideanNorm g) ^ 2 / 4) *
            (t ^ d / 4 ^ d * volume.real (ball (0 : Vec d) 1))) * 4 ^ d := by
        field_simp
    _ ≤ ((t ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ *
          ∫ y in ball x t, (k + dot g (y - x)) ^ 2) * 4 ^ d := by gcongr

/-! ## Elements of `A₁` -/

/-- An element of `A₁` given with its gradient belongs to the space `A₁` of (3.38) used in
Theorem 3.8. -/
theorem _root_.QSH.HarmonicA1.potential_mem_solutionGrowthSpace {a : CoefficientField d Λ}
    (w : HarmonicA1 a) : w.potential ∈ solutionGrowthSpace a 1 := by
  refine ⟨fun R hR => ⟨(w.local_energy R hR).1, w.grad, fun i => w.memLp_grad_ball i,
    hasWeakGradient_mono (subset_univ _) w.weak_gradient, w.harmonic.mono' (subset_univ _)⟩, ?_⟩
  refine w.growth.congr fun r => ?_
  have e : (fun x => |w.potential x| ^ 2) = fun x => w.potential x ^ 2 := funext fun x => sq_abs _
  rw [e, zpow_neg, zpow_ofNat]
  rfl

theorem memLp_potential_ball {a : CoefficientField d Λ} (w : HarmonicA1 a) (x : Vec d) (t : ℝ) :
    MemLp w.potential 2 (volume.restrict (ball x t)) :=
  memLp_ball_of_mem_solutionGrowthSpace w.potential_mem_solutionGrowthSpace x t

theorem memLp_grad_ball' {a : CoefficientField d Λ} (w : HarmonicA1 a) (x : Vec d) (t : ℝ) :
    MemLp w.grad 2 (volume.restrict (ball x t)) :=
  MemLp.of_eval fun i => w.memLp_grad_ball (z := x) (T := t) i

/-- `w - c ∈ A₁` for a constant `c`. -/
theorem potential_sub_const_mem {a : CoefficientField d Λ} (w : HarmonicA1 a) (c : ℝ) :
    (fun y => w.potential y - c) ∈ solutionGrowthSpace a 1 := by
  have h := add_mem_solutionGrowthSpace w.potential_mem_solutionGrowthSpace
    (solutionGrowthSpace_mono (zero_le_one) (const_mem_solutionGrowthSpace a (-c)))
  simpa only [← sub_eq_add_neg] using h

/-- The normalized form of an inequality `(∫_U f²)^{1/2} ≤ c (∫_U |G|²)^{1/2}`. -/
theorem scalarRms_le_of_sqrt_integral_le {U : Set (Vec d)} {f : Vec d → ℝ} {G : Vec d → Vec d}
    {c : ℝ}
    (h : Real.sqrt (∫ y in U, f y ^ 2) ≤ c * Real.sqrt (∫ y in U, euclideanSq (G y))) :
    scalarRms volume U f ≤ c * vectorRms volume U G := by
  unfold scalarRms vectorRms
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    Real.sqrt_mul (inv_nonneg.2 measureReal_nonneg),
    Real.sqrt_mul (inv_nonneg.2 measureReal_nonneg)]
  calc Real.sqrt (volume.real U)⁻¹ * Real.sqrt (∫ y in U, f y ^ 2)
      ≤ Real.sqrt (volume.real U)⁻¹ * (c * Real.sqrt (∫ y in U, euclideanSq (G y))) :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- **Poincaré** on `B_t(x)` for an element of `A₁`, normalized. -/
theorem poincare_rms (hd : 2 ≤ d) :
    ∃ CP : ℝ, 0 < CP ∧ ∀ {a : CoefficientField d Λ} (w : HarmonicA1 a) (x : Vec d) {t : ℝ},
      0 < t → scalarRms volume (ball x t)
        (fun y => w.potential y - ⨍ z in ball x t, w.potential z) ≤
          CP * t * vectorRms volume (ball x t) w.grad := by
  obtain ⟨CP, hCP, hP⟩ := ballPoincareEstimate_from_pde d hd
  refine ⟨CP, hCP, fun w x t ht => ?_⟩
  have h := hP x t ht w.potential w.grad (memLp_potential_ball w x t) (memLp_grad_ball' w x t)
    (hasWeakGradient_mono (subset_univ _) w.weak_gradient)
  simp only [sq_abs] at h
  exact scalarRms_le_of_sqrt_integral_le h

/-- The Caccioppoli constant `64 √(Λ 2^d)` of `caccioppoli_rms`. -/
def caccioppoliRmsConstant (d : ℕ) (Λ : ℝ) : ℝ := 64 * Real.sqrt (Λ * 2 ^ d)

theorem caccioppoliRmsConstant_nonneg (d : ℕ) (Λ : ℝ) : 0 ≤ caccioppoliRmsConstant d Λ := by
  unfold caccioppoliRmsConstant; positivity

/-- **Caccioppoli** on `B_ρ(x) ⊆ B_{2ρ}(x)` for an element of `A₁`, normalized:
`‖∇w‖_{L̲²(B_ρ(x))} ≤ (64 √(Λ 2^d) / ρ) ‖w - k‖_{L̲²(B_{2ρ}(x))}`. -/
theorem caccioppoli_rms (hΛ : 1 ≤ Λ) {a : CoefficientField d Λ} (w : HarmonicA1 a) (x : Vec d)
    {ρ : ℝ} (hρ : 0 < ρ) (k : ℝ) :
    vectorRms volume (ball x ρ) w.grad ≤
      caccioppoliRmsConstant d Λ / ρ *
        scalarRms volume (ball x (2 * ρ)) (fun y => w.potential y - k) := by
  have hc := caccioppoli_ball hΛ a (z := x) hρ (by linarith : ρ < 2 * ρ)
    (memLp_potential_ball w x (2 * ρ)) (fun i => w.memLp_grad_ball i)
    (hasWeakGradient_mono (subset_univ _) w.weak_gradient) (w.harmonic.mono' (subset_univ _)) k
  rw [show 2 * ρ - ρ = ρ by ring] at hc
  have hV := volume_real_ball_pos' x hρ
  have hV2 : volume.real (ball x (2 * ρ)) = 2 ^ d * volume.real (ball x ρ) := by
    rw [volume_real_ball_eq_mul x (by positivity : 0 < 2 * ρ), volume_real_ball_eq_mul x hρ,
      mul_pow]
    ring
  have hK0 : 0 ≤ caccioppoliRmsConstant d Λ / ρ :=
    div_nonneg (caccioppoliRmsConstant_nonneg d Λ) hρ.le
  refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (mul_nonneg hK0 (scalarRms_nonneg _ _))
    two_ne_zero).1 ?_
  show vectorRms volume (ball x ρ) w.grad ^ 2 ≤ (caccioppoliRmsConstant d Λ / ρ *
    scalarRms volume (ball x (2 * ρ)) (fun y => w.potential y - k)) ^ 2
  have hΛ2 : 0 ≤ Λ * 2 ^ d := by have : (0 : ℝ) ≤ Λ := by linarith
                                 positivity
  rw [vectorRms_sq_eq, mul_pow, scalarRms_sq_eq, hV2, div_pow, caccioppoliRmsConstant, mul_pow,
    Real.sq_sqrt hΛ2]
  have hI0 : 0 ≤ ∫ y in ball x (2 * ρ), (w.potential y - k) ^ 2 :=
    integral_nonneg fun y => sq_nonneg _
  calc (volume.real (ball x ρ))⁻¹ * ∫ y in ball x ρ, euclideanSq (w.grad y)
      ≤ (volume.real (ball x ρ))⁻¹ *
          (4 * Λ * (32 / ρ) ^ 2 * ∫ y in ball x (2 * ρ), (w.potential y - k) ^ 2) :=
        mul_le_mul_of_nonneg_left hc (inv_nonneg.2 hV.le)
    _ = 64 ^ 2 * (Λ * 2 ^ d) / ρ ^ 2 *
          ((2 ^ d * volume.real (ball x ρ))⁻¹ *
            ∫ y in ball x (2 * ρ), (w.potential y - k) ^ 2) := by
        field_simp
        ring

theorem integrableOn_euclideanSq_grad {a : CoefficientField d Λ} (w : HarmonicA1 a) (x : Vec d)
    (t : ℝ) : IntegrableOn (fun y => euclideanSq (w.grad y)) (ball x t) := by
  have h : ∀ y, euclideanSq (w.grad y) = ∑ i, (w.grad y i) ^ 2 := fun y => by
    simp [euclideanSq, dot, sq]
  simp_rw [h]
  exact integrable_finsetSum _ fun i _ => (w.memLp_grad_ball (z := x) (T := t) i).integrable_sq

/-- `‖∇w‖_{L̲²(B_ρ(x))} ≤ ((ρ'/ρ)^d)^{1/2} ‖∇w‖_{L̲²(B_{ρ'}(y))}` for `B_ρ(x) ⊆ B_{ρ'}(y)`. -/
theorem vectorRms_le_of_subset {a : CoefficientField d Λ} (w : HarmonicA1 a) {x y : Vec d}
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (hsub : ball x ρ ⊆ ball y ρ') :
    vectorRms volume (ball x ρ) w.grad ≤
      Real.sqrt ((ρ' / ρ) ^ d) * vectorRms volume (ball y ρ') w.grad := by
  have hI : ∫ z in ball x ρ, euclideanSq (w.grad z) ≤ ∫ z in ball y ρ', euclideanSq (w.grad z) :=
    setIntegral_mono_set (integrableOn_euclideanSq_grad w y ρ')
      (Eventually.of_forall fun z => euclideanSq_nonneg _) hsub.eventuallyLE
  refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  show vectorRms volume (ball x ρ) w.grad ^ 2 ≤
    (Real.sqrt ((ρ' / ρ) ^ d) * vectorRms volume (ball y ρ') w.grad) ^ 2
  rw [mul_pow, Real.sq_sqrt (by positivity), vectorRms_sq_eq, vectorRms_sq_eq,
    volume_real_ball_eq_mul x hρ, volume_real_ball_eq_mul y hρ']
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) := by
    have := volume_real_ball_pos' (0 : Vec d) one_pos
    rwa [volume_real_ball_eq_mul 0 one_pos, one_pow, one_mul] at this
  calc (ρ ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ z in ball x ρ, euclideanSq (w.grad z)
      ≤ (ρ ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * ∫ z in ball y ρ', euclideanSq (w.grad z) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = (ρ' / ρ) ^ d * ((ρ' ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ *
          ∫ z in ball y ρ', euclideanSq (w.grad z)) := by
        rw [div_pow]
        field_simp

/-- `‖∇w‖_{L̲²(B_ρ(x))} ≤ ((ρ'/ρ)^d)^{1/2} ‖∇w‖_{L̲²(B_{ρ'}(x))}` for `ρ ≤ ρ'`. -/
theorem vectorRms_le_of_le {a : CoefficientField d Λ} (w : HarmonicA1 a) (x : Vec d) {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρρ' : ρ ≤ ρ') :
    vectorRms volume (ball x ρ) w.grad ≤
      Real.sqrt ((ρ' / ρ) ^ d) * vectorRms volume (ball x ρ') w.grad :=
  vectorRms_le_of_subset w hρ (hρ.trans_le hρρ') fun y (hy : euclideanNorm (y - x) < ρ) =>
    (lt_of_lt_of_le hy hρρ' : euclideanNorm (y - x) < ρ')

/-- `C ρ^{-δ} ≤ 1/2` as soon as `ρ ≥ (2C)^{1/δ}`. -/
theorem mul_rpow_neg_le_half' {C δ ρ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hρ : (2 * C) ^ δ⁻¹ ≤ ρ) (hρ0 : 0 < ρ) : C * ρ ^ (-δ) ≤ 1 / 2 := by
  have h1 : 2 * C ≤ ρ ^ δ := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hρ hδ.le
    rwa [Real.rpow_inv_rpow (by linarith) hδ.ne'] at this
  have hp : 0 < ρ ^ δ := Real.rpow_pos_of_pos hρ0 δ
  rw [Real.rpow_neg hρ0.le, ← div_eq_mul_inv, div_le_iff₀ hp]
  linarith

/-! ## The gradient estimate at a centre -/

/-- **The slope of the affine approximation.** If `w - c` is `(i)₁`-close to `p(y) = p(x) + g·(y-x)`
on all `B_R(x)`, `R ≥ Y`, and `‖∇w‖_{L̲²(B_t(x))} ≤ K` for all `t ≥ ρ₁`, then
`|g| ≤ 2^{d+1} C_P K`: Poincaré on `B_t(x)` and the lower bound for affine functions, as `t → ∞`. -/
theorem slope_le {a : CoefficientField d Λ} (w : HarmonicA1 a) {x : Vec d} {Y C δ CP K ρ₁ c : ℝ}
    {p : Vec d → ℝ} {g : Vec d} (hC : 0 ≤ C) (hδ : 0 < δ) (hCP : 0 ≤ CP)
    (hPo : ∀ t : ℝ, 0 < t → scalarRms volume (ball x t)
      (fun y => w.potential y - ⨍ z in ball x t, w.potential z) ≤
        CP * t * vectorRms volume (ball x t) w.grad)
    (hpg : ∀ y, p y = p x + dot g (y - x)) (hp2 : ∀ t, MemLp p 2 (volume.restrict (ball x t)))
    (hcl : ∀ R : ℝ, Y ≤ R → scalarRms volume (ball x R) (fun y => (w.potential y - c) - p y) ≤
      C * R ^ (-δ) * scalarRms volume (ball x R) p)
    (hK : ∀ t : ℝ, ρ₁ ≤ t → vectorRms volume (ball x t) w.grad ≤ K) :
    euclideanNorm g ≤ 2 ^ (d + 1) * (CP * K) := by
  set N := euclideanNorm g with hN
  have hN0 : 0 ≤ N := zero_le_euclideanNorm g
  have hbound : ∀ t : ℝ, max (max ρ₁ Y) 1 ≤ t →
      N ≤ 2 ^ (d + 1) * (CP * K + C * t ^ (-δ) * (|p x| * t⁻¹ + N)) := by
    intro t ht
    have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
    have ht0 : 0 < t := by linarith
    have htρ : ρ₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    have htY : Y ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    set m := ⨍ z in ball x t, w.potential z with hm
    set f1 : Vec d → ℝ := fun y => (p x - (m - c)) + dot g (y - x) with hf1
    have hL := le_scalarRms_affine_sq x g (p x - (m - c)) ht0
    have hL' : t * N ≤ 2 * 2 ^ d * scalarRms volume (ball x t) f1 := by
      have h1 : (t * N) ^ 2 ≤ (2 * 2 ^ d * scalarRms volume (ball x t) f1) ^ 2 := by
        have h4 : (0 : ℝ) < 4 ^ d := by positivity
        have h2 : (t * N) ^ 2 / 4 / 4 ^ d ≤ scalarRms volume (ball x t) f1 ^ 2 := by
          refine le_trans ?_ hL
          gcongr
          linarith [sq_nonneg (p x - (m - c))]
        rw [div_div, div_le_iff₀ (by positivity)] at h2
        calc (t * N) ^ 2 ≤ scalarRms volume (ball x t) f1 ^ 2 * (4 * 4 ^ d) := h2
          _ = (2 * 2 ^ d * scalarRms volume (ball x t) f1) ^ 2 := by
            rw [show (4 : ℝ) ^ d = (2 ^ d) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
            ring
      exact (pow_le_pow_iff_left₀ (by positivity)
        (mul_nonneg (by positivity) (scalarRms_nonneg _ _)) two_ne_zero).1 h1
    have hsplit : f1 = fun y => (w.potential y - m) - ((w.potential y - c) - p y) := by
      funext y
      rw [hf1, hpg y]
      ring
    have hm1 : MemLp (fun y => w.potential y - m) 2 (volume.restrict (ball x t)) := by
      have : IsFiniteMeasure (volume.restrict (ball x t)) :=
        isFiniteMeasure_restrict.mpr (volume_ball_ne_top' x t)
      exact (memLp_potential_ball w x t).sub (memLp_const m)
    have hm2 : MemLp (fun y => (w.potential y - c) - p y) 2 (volume.restrict (ball x t)) := by
      have : IsFiniteMeasure (volume.restrict (ball x t)) :=
        isFiniteMeasure_restrict.mpr (volume_ball_ne_top' x t)
      exact ((memLp_potential_ball w x t).sub (memLp_const c)).sub (hp2 t)
    have hT := scalarRms_sub_le hm1 hm2
    rw [← hsplit] at hT
    have hP1 : scalarRms volume (ball x t) (fun y => w.potential y - m) ≤ CP * t * K :=
      (hPo t ht0).trans (mul_le_mul_of_nonneg_left (hK t htρ) (by positivity))
    have hpaff : scalarRms volume (ball x t) p ≤ |p x| + t * N := by
      calc scalarRms volume (ball x t) p
          = scalarRms volume (ball x t) (fun y => p x + dot g (y - x)) :=
            congrArg (scalarRms volume (ball x t)) (funext hpg)
        _ ≤ _ := scalarRms_affine_le x g (p x) ht0
    have hP2 : scalarRms volume (ball x t) (fun y => (w.potential y - c) - p y) ≤
        C * t ^ (-δ) * (|p x| + t * N) := by
      exact (hcl t htY).trans (mul_le_mul_of_nonneg_left hpaff
        (mul_nonneg hC (Real.rpow_nonneg ht0.le _)))
    have htot : t * N ≤ 2 * 2 ^ d * (CP * t * K + C * t ^ (-δ) * (|p x| + t * N)) :=
      hL'.trans (mul_le_mul_of_nonneg_left (hT.trans (add_le_add hP1 hP2)) (by positivity))
    have e : 2 * 2 ^ d * (CP * t * K + C * t ^ (-δ) * (|p x| + t * N)) =
        t * (2 ^ (d + 1) * (CP * K + C * t ^ (-δ) * (|p x| * t⁻¹ + N))) := by
      rw [pow_succ]
      field_simp
    rw [e] at htot
    exact le_of_mul_le_mul_left htot ht0
  have hlim : Tendsto (fun t : ℝ => 2 ^ (d + 1) * (CP * K + C * t ^ (-δ) * (|p x| * t⁻¹ + N)))
      atTop (𝓝 (2 ^ (d + 1) * (CP * K + C * 0 * (|p x| * 0 + N)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.add ((tendsto_const_nhds.mul
      (tendsto_rpow_neg_atTop hδ)).mul ((tendsto_const_nhds.mul tendsto_inv_atTop_zero).add
        tendsto_const_nhds)))
  have h := ge_of_tendsto hlim ((eventually_ge_atTop (max (max ρ₁ Y) 1)).mono hbound)
  simpa using h

/-- **One step of the iteration**: with `c` a constant, `w - c` `(i)₁`-close to
`p(y) = p(x) + g·(y - x)` on `B_{2ρ}(x)` with `C (2ρ)^{-δ} ≤ 1/2`, Caccioppoli with the constant
`c + p(x)` and Poincaré give
`‖∇w‖_{L̲²(B_ρ(x))} ≤ L (4 C (2ρ)^{-δ} C_P ‖∇w‖_{L̲²(B_{2ρ}(x))} + 2|g|)`. -/
theorem one_step (hΛ : 1 ≤ Λ) {a : CoefficientField d Λ} (w : HarmonicA1 a) {x : Vec d}
    {C δ CP c : ℝ} {p : Vec d → ℝ} {g : Vec d} {ρ : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hPo : scalarRms volume (ball x (2 * ρ)) (fun y => w.potential y - c) ≤
      CP * (2 * ρ) * vectorRms volume (ball x (2 * ρ)) w.grad)
    (hpg : ∀ y, p y = p x + dot g (y - x)) (hp2 : MemLp p 2 (volume.restrict (ball x (2 * ρ))))
    (hcl : scalarRms volume (ball x (2 * ρ)) (fun y => (w.potential y - c) - p y) ≤
      C * (2 * ρ) ^ (-δ) * scalarRms volume (ball x (2 * ρ)) p)
    (hhalf : C * (2 * ρ) ^ (-δ) ≤ 1 / 2) :
    vectorRms volume (ball x ρ) w.grad ≤ caccioppoliRmsConstant d Λ *
      (4 * (C * (2 * ρ) ^ (-δ)) * CP * vectorRms volume (ball x (2 * ρ)) w.grad +
        2 * euclideanNorm g) := by
  set L := caccioppoliRmsConstant d Λ with hL
  set ε := C * (2 * ρ) ^ (-δ) with hε
  set G2 := vectorRms volume (ball x (2 * ρ)) w.grad with hG2
  have h2ρ : 0 < 2 * ρ := by linarith
  have hε0 : 0 ≤ ε := mul_nonneg hC (Real.rpow_nonneg h2ρ.le _)
  have : IsFiniteMeasure (volume.restrict (ball x (2 * ρ))) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' x (2 * ρ))
  have hm1 : MemLp (fun y => w.potential y - c) 2 (volume.restrict (ball x (2 * ρ))) :=
    (memLp_potential_ball w x (2 * ρ)).sub (memLp_const c)
  have hm2 : MemLp (fun y => (w.potential y - c) - p y) 2 (volume.restrict (ball x (2 * ρ))) :=
    hm1.sub hp2
  have hm3 : MemLp (fun y => p y - p x) 2 (volume.restrict (ball x (2 * ρ))) :=
    hp2.sub (memLp_const (p x))
  -- `‖p‖ ≤ 2 ‖w - c‖` on `B_{2ρ}(x)`
  have hp1 : scalarRms volume (ball x (2 * ρ)) p ≤
      scalarRms volume (ball x (2 * ρ)) (fun y => w.potential y - c) +
        scalarRms volume (ball x (2 * ρ)) (fun y => (w.potential y - c) - p y) := by
    have h := scalarRms_sub_le hm1 hm2
    have e : (fun y => (w.potential y - c) - ((w.potential y - c) - p y)) = p :=
      funext fun y => by ring
    rwa [e] at h
  have hpn := scalarRms_nonneg (ball x (2 * ρ)) p
  have hp2' : scalarRms volume (ball x (2 * ρ)) p ≤
      2 * scalarRms volume (ball x (2 * ρ)) (fun y => w.potential y - c) := by
    have := mul_le_mul_of_nonneg_right hhalf hpn
    linarith
  have hd1 : scalarRms volume (ball x (2 * ρ)) (fun y => (w.potential y - c) - p y) ≤
      ε * (2 * (CP * (2 * ρ) * G2)) :=
    hcl.trans (mul_le_mul_of_nonneg_left (hp2'.trans (mul_le_mul_of_nonneg_left hPo
      (by norm_num))) hε0)
  have hd2 : scalarRms volume (ball x (2 * ρ)) (fun y => p y - p x) ≤ 2 * ρ * euclideanNorm g := by
    calc scalarRms volume (ball x (2 * ρ)) (fun y => p y - p x)
        = scalarRms volume (ball x (2 * ρ)) (fun y => 0 + dot g (y - x)) :=
          congrArg (scalarRms volume (ball x (2 * ρ))) (funext fun y => by rw [hpg y]; ring)
      _ ≤ |0| + 2 * ρ * euclideanNorm g := scalarRms_affine_le x g 0 h2ρ
      _ = _ := by simp
  have hsum := scalarRms_add_le hm2 hm3
  have e : (fun y => (w.potential y - c - p y) + (p y - p x)) =
      fun y => w.potential y - (c + p x) := funext fun y => by ring
  rw [e] at hsum
  have hcac := caccioppoli_rms hΛ w x hρ (c + p x)
  have hL0 : 0 ≤ L / ρ := div_nonneg (caccioppoliRmsConstant_nonneg d Λ) hρ.le
  calc vectorRms volume (ball x ρ) w.grad
      ≤ L / ρ * scalarRms volume (ball x (2 * ρ)) (fun y => w.potential y - (c + p x)) := hcac
    _ ≤ L / ρ * (ε * (2 * (CP * (2 * ρ) * G2)) + 2 * ρ * euclideanNorm g) :=
        mul_le_mul_of_nonneg_left (hsum.trans (add_le_add hd1 hd2)) hL0
    _ = L * (4 * ε * CP * G2 + 2 * euclideanNorm g) := by
        field_simp
        ring

/-- **The large-scale gradient estimate (3.19) at a centre `x`**, from Theorem 3.8 `(i)₁` at `x`.
If every `u ∈ A₁` is `(i)₁`-close, on all balls `B_R(x)` with `R ≥ Y`, to some `p ∈ Ā₁`, and
`w ∈ A₁` satisfies `‖∇w‖_{L̲²(B_t(x))} ≤ K` for all `t ≥ ρ₁` (any `ρ₁`), then
`‖∇w‖_{L̲²(B_ρ(x))} ≤ C' K` for every `ρ ≥ Y`. The constant `C'` depends only on `d`, `Λ`, `C`
and `δ`. -/
theorem gradient_estimate_at_centre (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {C δ : ℝ} (hC : 0 ≤ C)
    (hδ : 0 < δ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (A : Mat d) (a : CoefficientField d Λ) (x : Vec d) (Y : ℝ), 1 ≤ Y →
      (∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys A 1, ∀ R : ℝ, Y ≤ R →
        scalarRms volume (ball x R) (fun y => u y - p y) ≤
          C * R ^ (-δ) * scalarRms volume (ball x R) p) →
      ∀ (w : HarmonicA1 a) (K ρ₁ : ℝ),
        (∀ t : ℝ, ρ₁ ≤ t → vectorRms volume (ball x t) w.grad ≤ K) →
        ∀ ρ : ℝ, Y ≤ ρ → vectorRms volume (ball x ρ) w.grad ≤ C' * K := by
  obtain ⟨CP, hCP, hPo⟩ := poincare_rms (Λ := Λ) hd
  set L := caccioppoliRmsConstant d Λ with hL
  have hL0 : 0 ≤ L := caccioppoliRmsConstant_nonneg d Λ
  set M := C * (1 + 4 * L * CP) with hM
  have h4LC : 0 ≤ 4 * L * CP := by positivity
  have hM0 : 0 ≤ M := mul_nonneg hC (by linarith)
  set ρ₀ := max 1 ((2 * M) ^ δ⁻¹) with hρ₀
  have hρ₀1 : 1 ≤ ρ₀ := le_max_left _ _
  set B := 2 ^ (d + 3) * L * CP + 1 with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ 2 ^ (d + 3) * L * CP := by positivity
    linarith
  refine ⟨Real.sqrt (ρ₀ ^ d) * B, mul_pos (Real.sqrt_pos.2 (by positivity)) (by linarith), ?_⟩
  intro A a x Y hY hi w K ρ₁ hK
  have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans (hK (max ρ₁ 1) (le_max_left _ _))
  have hstep : ∀ ρ : ℝ, max Y ρ₀ ≤ ρ → vectorRms volume (ball x ρ) w.grad ≤
      2 ^ (d + 2) * L * CP * K + 1 / 2 * vectorRms volume (ball x (2 * ρ)) w.grad := by
    intro ρ hρ
    have hρY : Y ≤ ρ := (le_max_left _ _).trans hρ
    have hρρ₀ : ρ₀ ≤ ρ := (le_max_right _ _).trans hρ
    have hρ0 : 0 < ρ := by linarith
    set c := ⨍ z in ball x (2 * ρ), w.potential z with hc
    obtain ⟨p, hp, hpcl⟩ := hi _ (potential_sub_const_mem w c)
    obtain ⟨g, hpg⟩ := exists_affine_of_mem_harmonicPolys_one hp x
    have hp2 : ∀ t, MemLp p 2 (volume.restrict (ball x t)) := fun t =>
      memLp_ball_of_mem_harmonicPolys hp x t
    have hg := slope_le w hC hδ hCP.le (fun t ht => hPo w x ht) hpg hp2 hpcl hK
    have h2ρ : 0 < 2 * ρ := by linarith
    have hM2 : M * (2 * ρ) ^ (-δ) ≤ 1 / 2 :=
      mul_rpow_neg_le_half' hM0 hδ ((le_max_right _ _).trans (hρρ₀.trans (by linarith))) h2ρ
    have hε0 : 0 ≤ (2 * ρ) ^ (-δ) := Real.rpow_nonneg h2ρ.le _
    have hCM : C ≤ M := le_mul_of_one_le_right hC (by linarith)
    have hhalf : C * (2 * ρ) ^ (-δ) ≤ 1 / 2 := (mul_le_mul_of_nonneg_right hCM hε0).trans hM2
    have hos := one_step hΛ w hρ0 hC (hPo w x h2ρ) hpg (hp2 _) (hpcl _ (by linarith)) hhalf
    have hfac : L * (4 * (C * (2 * ρ) ^ (-δ)) * CP) ≤ 1 / 2 := by
      have e : M * (2 * ρ) ^ (-δ) = C * (2 * ρ) ^ (-δ) + L * (4 * (C * (2 * ρ) ^ (-δ)) * CP) := by
        rw [hM]; ring
      linarith [mul_nonneg hC hε0]
    have hG2 : 0 ≤ vectorRms volume (ball x (2 * ρ)) w.grad := Real.sqrt_nonneg _
    calc vectorRms volume (ball x ρ) w.grad
        ≤ L * (4 * (C * (2 * ρ) ^ (-δ)) * CP * vectorRms volume (ball x (2 * ρ)) w.grad +
            2 * euclideanNorm g) := hos
      _ = L * (4 * (C * (2 * ρ) ^ (-δ)) * CP) * vectorRms volume (ball x (2 * ρ)) w.grad +
            2 * L * euclideanNorm g := by ring
      _ ≤ 1 / 2 * vectorRms volume (ball x (2 * ρ)) w.grad + 2 * L * (2 ^ (d + 1) * (CP * K)) :=
          add_le_add (mul_le_mul_of_nonneg_right hfac hG2)
            (mul_le_mul_of_nonneg_left hg (by positivity))
      _ = _ := by ring
  have hiter : ∀ n : ℕ, ∀ ρ : ℝ, max Y ρ₀ ≤ ρ → ρ₁ ≤ 2 ^ n * ρ →
      vectorRms volume (ball x ρ) w.grad ≤ B * K := by
    intro n
    induction n with
    | zero =>
      intro ρ _ h1
      rw [pow_zero, one_mul] at h1
      exact (hK ρ h1).trans (le_mul_of_one_le_left hK0 hB1)
    | succ n ih =>
      intro ρ hρ h1
      have hρ0 : 0 < ρ := by linarith [le_max_right Y ρ₀]
      have h2 := ih (2 * ρ) (by linarith) (le_of_le_of_eq h1 (by ring))
      have e : B * K = 2 * (2 ^ (d + 2) * L * CP * K) + K := by rw [hB]; ring
      calc vectorRms volume (ball x ρ) w.grad
          ≤ 2 ^ (d + 2) * L * CP * K + 1 / 2 * vectorRms volume (ball x (2 * ρ)) w.grad :=
            hstep ρ hρ
        _ ≤ 2 ^ (d + 2) * L * CP * K + 1 / 2 * (B * K) := by gcongr
        _ ≤ B * K := by linarith
  have hlarge : ∀ ρ : ℝ, max Y ρ₀ ≤ ρ → vectorRms volume (ball x ρ) w.grad ≤ B * K := by
    intro ρ hρ
    have hρ0 : 0 < ρ := by linarith [le_max_right Y ρ₀]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ρ₁ / ρ) (by norm_num : (1 : ℝ) < 2)
    rw [div_lt_iff₀ hρ0] at hn
    exact hiter n ρ hρ hn.le
  intro ρ hρ
  have hρ1 : 1 ≤ ρ := hY.trans hρ
  have hρ0 : 0 < ρ := by linarith
  have h1 := vectorRms_le_of_le w x hρ0 (le_max_left ρ ρ₀)
  have h2 := hlarge (max ρ ρ₀) (max_le_max hρ le_rfl)
  have hratio : (max ρ ρ₀ / ρ) ^ d ≤ ρ₀ ^ d := by
    refine pow_le_pow_left₀ (div_nonneg (hρ0.le.trans (le_max_left _ _)) hρ0.le) ?_ d
    rw [div_le_iff₀ hρ0]
    exact max_le (by nlinarith) (by nlinarith)
  calc vectorRms volume (ball x ρ) w.grad
      ≤ Real.sqrt ((max ρ ρ₀ / ρ) ^ d) * vectorRms volume (ball x (max ρ ρ₀)) w.grad := h1
    _ ≤ Real.sqrt (ρ₀ ^ d) * (B * K) :=
        mul_le_mul (Real.sqrt_le_sqrt hratio) h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (ρ₀ ^ d) * B * K := by ring

/-! ## (4.54): the Gaussian energy from ball bounds -/

theorem heatShellConstant_pos (d k : ℕ) : 0 < heatShellConstant d k := by
  have h1 : 1 ≤ heatShellSum (k + d) := by
    have h := (summable_heatShell (k + d)).le_tsum 0 (fun j _ => by positivity)
    simpa [heatShellSum] using h
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) := by
    have := volume_real_ball_pos' (0 : Vec d) one_pos
    rwa [volume_real_ball_eq_mul 0 one_pos, one_pow, one_mul] at this
  unfold heatShellConstant
  have : 0 < (4 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have : 0 < heatShellSum (k + d) := by linarith
  positivity

theorem integral_ball_eq_mul_vectorRms_sq {a : CoefficientField d Λ} (w : HarmonicA1 a)
    (x : Vec d) {t : ℝ} (ht : 0 < t) :
    ∫ y in ball x t, euclideanSq (w.grad y) =
      volume.real (ball x t) * vectorRms volume (ball x t) w.grad ^ 2 := by
  rw [vectorRms_sq_eq]
  have := (volume_real_ball_pos' x ht).ne'
  field_simp

/-- **(4.54) from ball bounds.** If `‖∇w‖_{L̲²(B_ρ(x))} ≤ K` for every `ρ ≥ Y`, then
`Φ_{x,r} |∇w|²` is integrable and `∫ Φ_{x,r} |∇w|² ≤ S (1 + (Y/r)^d) K²`, where
`S = heatShellConstant d 0` depends only on `d`. For `t ≥ r`, `∫_{B_t(x)} |∇w|²` is at most
`K² |B_t|` if `t ≥ Y`, and at most `K² |B_Y| = (Y/t)^d K² |B_t|` otherwise; the Gaussian shell sum
`integral_heatKernel_mul_le_of_ball_growth_univ` concludes. -/
theorem gaussian_energy_le_of_gradient_bound {a : CoefficientField d Λ} (w : HarmonicA1 a)
    {x : Vec d} {Y K r : ℝ} (hr : 0 < r) (hY : 0 < Y)
    (hb : ∀ ρ : ℝ, Y ≤ ρ → vectorRms volume (ball x ρ) w.grad ≤ K) :
    Integrable (fun y => heatKernel x r y * euclideanSq (w.grad y)) ∧
      ∫ y, heatKernel x r y * euclideanSq (w.grad y) ≤
        heatShellConstant d 0 * ((1 + (Y / r) ^ d) * K ^ 2) := by
  set A := (1 + (Y / r) ^ d) * K ^ 2 with hA
  have hYr : 0 ≤ (Y / r) ^ d := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hf0 : ∀ y, 0 ≤ euclideanSq (w.grad y) := fun y => euclideanSq_nonneg _
  have hfi : ∀ R : ℝ, IntegrableOn (fun y => euclideanSq (w.grad y)) (ball x R) :=
    integrableOn_euclideanSq_grad w x
  have hgrowth : ∀ t : ℝ, r ≤ t →
      ∫ y in ball x t, euclideanSq (w.grad y) ≤ A * (t / r) ^ 0 * volume.real (ball x t) := by
    intro t ht
    have ht0 : 0 < t := hr.trans_le ht
    have hVt := volume_real_ball_pos' x ht0
    rw [pow_zero, mul_one]
    rcases le_total Y t with hYt | htY
    · rw [integral_ball_eq_mul_vectorRms_sq w x ht0]
      have h1 : vectorRms volume (ball x t) w.grad ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb t hYt) 2
      have h2 : K ^ 2 ≤ A := le_mul_of_one_le_left (sq_nonneg K) (by linarith)
      calc volume.real (ball x t) * vectorRms volume (ball x t) w.grad ^ 2
          ≤ volume.real (ball x t) * A := mul_le_mul_of_nonneg_left (h1.trans h2) hVt.le
        _ = A * volume.real (ball x t) := mul_comm _ _
    · have hsub : ball x t ⊆ ball x Y := fun y (hy : euclideanNorm (y - x) < t) =>
        (lt_of_lt_of_le hy htY : euclideanNorm (y - x) < Y)
      have hI : ∫ y in ball x t, euclideanSq (w.grad y) ≤ ∫ y in ball x Y, euclideanSq (w.grad y) :=
        setIntegral_mono_set (hfi Y) (Eventually.of_forall fun y => hf0 y) hsub.eventuallyLE
      rw [integral_ball_eq_mul_vectorRms_sq w x hY] at hI
      have h1 : vectorRms volume (ball x Y) w.grad ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (hb Y le_rfl) 2
      have hVY : volume.real (ball x Y) = (Y / t) ^ d * volume.real (ball x t) := by
        rw [volume_real_ball_eq_mul x hY, volume_real_ball_eq_mul x ht0, div_pow]
        field_simp
      have hYt : (Y / t) ^ d ≤ (Y / r) ^ d :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hY.le hr ht) d
      calc ∫ y in ball x t, euclideanSq (w.grad y)
          ≤ volume.real (ball x Y) * vectorRms volume (ball x Y) w.grad ^ 2 := hI
        _ ≤ volume.real (ball x Y) * K ^ 2 :=
            mul_le_mul_of_nonneg_left h1 measureReal_nonneg
        _ = (Y / t) ^ d * K ^ 2 * volume.real (ball x t) := by rw [hVY]; ring
        _ ≤ (Y / r) ^ d * K ^ 2 * volume.real (ball x t) := by gcongr
        _ ≤ A * volume.real (ball x t) := by
            gcongr
            rw [hA]
            nlinarith [sq_nonneg K]
  have hball : ∀ n : ℕ, ∫ y in ball x n, heatKernel x r y * euclideanSq (w.grad y) ≤
      heatShellConstant d 0 * A := fun n =>
    integral_heatKernel_mul_le_of_ball_growth hf0 (hfi n) hr hA0 0 fun t ht =>
      (setIntegral_mono_set (hfi t) (Eventually.of_forall fun y => hf0 y)
        Set.inter_subset_right.eventuallyLE).trans (hgrowth t ht)
  have hKfn : ∀ n : ℕ, IntegrableOn (fun y => heatKernel x r y * euclideanSq (w.grad y))
      (ball x n) := fun n => by
    refine (hfi n).bdd_mul (c := heatKernelPeak d r)
      (continuous_heatKernel_right x r).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (heatKernel_pos_of_ne x hr.ne' y).le]
    exact heatKernel_le_peak x hr.ne' y
  have hsq : Continuous (euclideanSq : Vec d → ℝ) := by
    unfold euclideanSq dot; fun_prop
  have hmeas : AEStronglyMeasurable (fun y => heatKernel x r y * euclideanSq (w.grad y)) volume :=
    (continuous_heatKernel_right x r).aestronglyMeasurable.mul
      (hsq.measurable.comp_aemeasurable w.aemeasurable_grad).aestronglyMeasurable
  have hnn : ∀ y, 0 ≤ heatKernel x r y * euclideanSq (w.grad y) := fun y =>
    mul_nonneg (heatKernel_nonneg x r y) (hf0 y)
  have hKf : Integrable (fun y => heatKernel x r y * euclideanSq (w.grad y)) := by
    refine ⟨hmeas, ?_⟩
    have hmono : Monotone fun n : ℕ => ball x (n : ℝ) := fun n m hnm y hy =>
      (lt_of_lt_of_le hy (Nat.cast_le.mpr hnm) : euclideanNorm (y - x) < m)
    have hU : (⋃ n : ℕ, ball x (n : ℝ)) = Set.univ := by
      refine Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm (y - x))
      exact ⟨n, hn⟩
    unfold HasFiniteIntegral
    have e : ∫⁻ y, ‖heatKernel x r y * euclideanSq (w.grad y)‖ₑ =
        ⨆ n : ℕ, ∫⁻ y in ball x n, ‖heatKernel x r y * euclideanSq (w.grad y)‖ₑ := by
      rw [← setLIntegral_iUnion_of_directed _ hmono.directed_le, hU, Measure.restrict_univ]
    rw [e]
    refine lt_of_le_of_lt (iSup_le fun n => ?_)
      (ENNReal.ofReal_lt_top (r := heatShellConstant d 0 * A))
    calc ∫⁻ y in ball x n, ‖heatKernel x r y * euclideanSq (w.grad y)‖ₑ
        = ∫⁻ y in ball x n, ENNReal.ofReal (heatKernel x r y * euclideanSq (w.grad y)) :=
          lintegral_congr fun y => Real.enorm_of_nonneg (hnn y)
      _ = ENNReal.ofReal (∫ y in ball x n, heatKernel x r y * euclideanSq (w.grad y)) :=
          (ofReal_integral_eq_lintegral_ofReal (hKfn n) (Eventually.of_forall fun y => hnn y)).symm
      _ ≤ ENNReal.ofReal (heatShellConstant d 0 * A) := ENNReal.ofReal_le_ofReal (hball n)
  exact ⟨hKf, integral_heatKernel_mul_le_of_ball_growth_univ hf0 hr hKf hfi hA0 0 hgrowth⟩

/-- On `B_{R'}(z)` with `R ≤ R' ≤ M R`, the mask `Φ_{z,R}` is at least `e^{-M²/4}` times its peak,
so `‖∇w‖²_{L̲²(B_{R'}(z))} ≤ ((4π)^{-d/2}|B_1|)^{-1} e^{M²/4} ∫ Φ_{z,R} |∇w|²`. -/
theorem vectorRms_sq_le_gaussian {a : CoefficientField d Λ} (w : HarmonicA1 a) (z : Vec d)
    {R R' M : ℝ} (hR : 0 < R) (hRR' : R ≤ R') (hM : R' ≤ M * R)
    (hE : Integrable (fun y => heatKernel z R y * euclideanSq (w.grad y))) :
    vectorRms volume (ball z R') w.grad ^ 2 ≤
      ((4 * Real.pi) ^ (-(d : ℝ) / 2) * volume.real (ball (0 : Vec d) 1))⁻¹ *
        Real.exp (M ^ 2 / 4) * ∫ y, heatKernel z R y * euclideanSq (w.grad y) := by
  set P := heatKernelPeak d R with hP
  have hP0 : 0 < P := heatKernelPeak_pos hR.ne'
  have hR'0 : 0 < R' := hR.trans_le hRR'
  have hM0 : 0 ≤ M := by
    by_contra h
    push Not at h
    nlinarith
  set m := P * Real.exp (-(M ^ 2 / 4)) with hm
  have hm0 : 0 < m := mul_pos hP0 (Real.exp_pos _)
  have hlow : ∀ y ∈ ball z R', m ≤ heatKernel z R y := by
    intro y hy
    have hy' : euclideanNorm (y - z) < R' := hy
    rw [heatKernel_eq, hm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hP0.le
    have h1 : euclideanSq (y - z) ≤ (M * R) ^ 2 := by
      rw [← sq_euclideanNorm]
      exact pow_le_pow_left₀ (zero_le_euclideanNorm _) (hy'.le.trans hM) 2
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hpt : ∀ y ∈ ball z R', euclideanSq (w.grad y) ≤
      m⁻¹ * (heatKernel z R y * euclideanSq (w.grad y)) := by
    intro y hy
    rw [le_inv_mul_iff₀ hm0]
    exact mul_le_mul_of_nonneg_right (hlow y hy) (euclideanSq_nonneg _)
  have hEn : 0 ≤ᵐ[volume] fun y => heatKernel z R y * euclideanSq (w.grad y) :=
    Eventually.of_forall fun y => mul_nonneg (heatKernel_nonneg z R y) (euclideanSq_nonneg _)
  have hI : ∫ y in ball z R', euclideanSq (w.grad y) ≤
      m⁻¹ * ∫ y, heatKernel z R y * euclideanSq (w.grad y) := by
    calc ∫ y in ball z R', euclideanSq (w.grad y)
        ≤ ∫ y in ball z R', m⁻¹ * (heatKernel z R y * euclideanSq (w.grad y)) :=
          setIntegral_mono_on (integrableOn_euclideanSq_grad w z R')
            (hE.integrableOn.const_mul m⁻¹) (measurableSet_ball z R') hpt
      _ = m⁻¹ * ∫ y in ball z R', heatKernel z R y * euclideanSq (w.grad y) :=
          integral_const_mul _ _
      _ ≤ m⁻¹ * ∫ y, heatKernel z R y * euclideanSq (w.grad y) :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hE hEn) (inv_nonneg.2 hm0.le)
  have hI0 : 0 ≤ ∫ y in ball z R', euclideanSq (w.grad y) :=
    integral_nonneg fun y => euclideanSq_nonneg _
  have hVR := volume_real_ball_pos' z hR
  have hVV : volume.real (ball z R) ≤ volume.real (ball z R') := by
    rw [volume_real_ball_eq_mul z hR, volume_real_ball_eq_mul z hR'0]
    have : R ^ d ≤ R' ^ d := pow_le_pow_left₀ hR.le hRR' d
    exact mul_le_mul_of_nonneg_right this measureReal_nonneg
  have hPV := heatKernelPeak_mul_volume_real_ball z hR
  rw [vectorRms_sq_eq]
  calc (volume.real (ball z R'))⁻¹ * ∫ y in ball z R', euclideanSq (w.grad y)
      ≤ (volume.real (ball z R))⁻¹ * ∫ y in ball z R', euclideanSq (w.grad y) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hVR hVV) hI0
    _ ≤ (volume.real (ball z R))⁻¹ * (m⁻¹ * ∫ y, heatKernel z R y * euclideanSq (w.grad y)) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hVR.le)
    _ = (P * volume.real (ball z R))⁻¹ * Real.exp (M ^ 2 / 4) *
          ∫ y, heatKernel z R y * euclideanSq (w.grad y) := by
        rw [hm, Real.exp_neg]
        field_simp
    _ = _ := by rw [hPV]

/-- The doubling estimate for `A_1` at the centre `z`: `scalarRms_growth_of_close` applied to
`φ(z + ·)` and `q(z + ·)`, with `scalarRms_translate_ball`. -/
theorem scalarRms_growth_at_centre {K : ℝ}
    (hK : ∀ {a : CoefficientField d Λ} {A : Mat d} {φ q : Vec d → ℝ} {δ C₀ ρ s : ℝ},
      φ ∈ solutionGrowthSpace a 1 → q ∈ harmonicPolys A 1 →
      0 ≤ δ → 0 ≤ C₀ → C₀ * ρ ^ (-δ) ≤ 1 / 2 → 0 < ρ → ρ ≤ s →
      (∀ t : ℝ, ρ ≤ t → scalarRms volume (ball 0 t) (fun y => φ y - q y) ≤
        C₀ * t ^ (-δ) * scalarRms volume (ball 0 t) q) →
      scalarRms volume (ball 0 s) φ ≤ K * (s / ρ) * scalarRms volume (ball 0 ρ) φ)
    {a : CoefficientField d Λ} {A : Mat d} {z : Vec d} {φ q : Vec d → ℝ} {δ C₀ ρ s : ℝ}
    (hφ : φ ∈ solutionGrowthSpace a 1) (hq : q ∈ harmonicPolys A 1)
    (hδ : 0 ≤ δ) (hC₀ : 0 ≤ C₀) (hρ2 : C₀ * ρ ^ (-δ) ≤ 1 / 2) (hρ : 0 < ρ) (hρs : ρ ≤ s)
    (hcl : ∀ t : ℝ, ρ ≤ t → scalarRms volume (ball z t) (fun y => φ y - q y) ≤
      C₀ * t ^ (-δ) * scalarRms volume (ball z t) q) :
    scalarRms volume (ball z s) φ ≤ K * (s / ρ) * scalarRms volume (ball z ρ) φ := by
  have h := hK (a := translate z a) (comp_add_mem_solutionGrowthSpace hφ z)
    (comp_add_mem_harmonicPolys hq z) hδ hC₀ hρ2 hρ hρs (fun t ht => by
      rw [scalarRms_translate_ball z t (fun y => φ y - q y), scalarRms_translate_ball z t q]
      exact hcl t ht)
  rwa [scalarRms_translate_ball z s φ, scalarRms_translate_ball z ρ φ] at h

/-- **(4.55) at the centre `z`**: on `R ≥ Y`, where Theorem 3.8 `(i)₁` holds at `z` above `Y`,
`‖∇w‖_{L̲²(B_t(z))} ≤ C ‖∇w‖_{L²(Φ_{z,R})}` for every `t ≥ R`. With `R' = max(R, ρ₀)`, `c = (w)_{B_{R'}}`
and `p` the affine function of `(i)₁` for `w - c`: Caccioppoli, the doubling estimate
`scalarRms_growth_at_centre` and Poincaré for `t ≥ R'`, the volume factor for `R ≤ t < R'`, and the
lower bound of `Φ_{z,R}` on `B_{R'}(z)`. -/
theorem energy_growth_at_centre (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ (A : Mat d) (a : CoefficientField d Λ) (z : Vec d) (Y : ℝ), 1 ≤ Y →
      (∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys A 1, ∀ R : ℝ, Y ≤ R →
        scalarRms volume (ball z R) (fun y => u y - p y) ≤
          C * R ^ (-δ) * scalarRms volume (ball z R) p) →
      ∀ (w : HarmonicA1 a) (R : ℝ), Y ≤ R →
        Integrable (fun y => heatKernel z R y * euclideanSq (w.grad y)) →
        ∀ t : ℝ, R ≤ t → vectorRms volume (ball z t) w.grad ≤
          C₅ * Real.sqrt (∫ y, heatKernel z R y * euclideanSq (w.grad y)) := by
  obtain ⟨CP, hCP, hPo⟩ := poincare_rms (Λ := Λ) hd
  obtain ⟨K₀, hK₀, hgr⟩ := scalarRms_growth_of_close (d := d) (Λ := Λ)
  set L := caccioppoliRmsConstant d Λ with hL
  have hL0 : 0 ≤ L := caccioppoliRmsConstant_nonneg d Λ
  set ρ₀ := max 1 ((2 * C) ^ δ⁻¹) with hρ₀
  have hρ₀1 : 1 ≤ ρ₀ := le_max_left _ _
  have hρ₀0 : 0 < ρ₀ := by linarith
  set κ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * volume.real (ball (0 : Vec d) 1) with hκ
  have hκ0 : 0 < κ := by
    have h1 : 0 < (4 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hV1 : 0 < volume.real (ball (0 : Vec d) 1) := by
      have := volume_real_ball_pos' (0 : Vec d) one_pos
      rwa [volume_real_ball_eq_mul 0 one_pos, one_pow, one_mul] at this
    positivity
  set Bg := Real.sqrt (κ⁻¹ * Real.exp (ρ₀ ^ 2 / 4)) with hBg
  have hBg0 : 0 < Bg := Real.sqrt_pos.2 (by positivity)
  set D := Real.sqrt (ρ₀ ^ d) * (2 * L * K₀ * CP + 1) with hD
  have hS1 : 1 ≤ Real.sqrt (ρ₀ ^ d) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (one_le_pow₀ hρ₀1)
  have hD1 : Real.sqrt (ρ₀ ^ d) ≤ D := by
    have : 0 ≤ 2 * L * K₀ * CP := by positivity
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hD0 : 0 < D := by linarith
  refine ⟨D * Bg, mul_pos hD0 hBg0, ?_⟩
  intro A a z Y hY hi w R hYR hE t hRt
  set E := ∫ y, heatKernel z R y * euclideanSq (w.grad y) with hEdef
  have hR1 : 1 ≤ R := hY.trans hYR
  have hR0 : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  set R' := max R ρ₀ with hR'
  have hRR' : R ≤ R' := le_max_left _ _
  have hR'0 : 0 < R' := hR0.trans_le hRR'
  have hR'M : R' ≤ ρ₀ * R := max_le (by nlinarith) (by nlinarith)
  have hG' : vectorRms volume (ball z R') w.grad ≤ Bg * Real.sqrt E := by
    have h := vectorRms_sq_le_gaussian w z hR0 hRR' hR'M hE
    rw [hBg, ← Real.sqrt_mul (by positivity)]
    calc vectorRms volume (ball z R') w.grad
        = Real.sqrt (vectorRms volume (ball z R') w.grad ^ 2) :=
          (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt h
  have hG'0 : 0 ≤ vectorRms volume (ball z R') w.grad := Real.sqrt_nonneg _
  have hgo : vectorRms volume (ball z t) w.grad ≤ D * vectorRms volume (ball z R') w.grad := by
    rcases le_total R' t with h | h
    · set c := ⨍ y in ball z R', w.potential y with hc
      obtain ⟨p, hp, hpcl⟩ := hi _ (potential_sub_const_mem w c)
      have hcac := caccioppoli_rms hΛ w z ht0 c
      have hhalf : C * R' ^ (-δ) ≤ 1 / 2 :=
        mul_rpow_neg_le_half' hC hδ ((le_max_right _ _).trans (le_max_right _ _)) hR'0
      have hgrow := scalarRms_growth_at_centre hgr (potential_sub_const_mem w c) hp hδ.le hC hhalf hR'0
        (by linarith : R' ≤ 2 * t) (fun t' ht' => hpcl t' (hYR.trans (hRR'.trans ht')))
      have hP := hPo w z hR'0
      have hLt : 0 ≤ L / t := div_nonneg hL0 ht0.le
      calc vectorRms volume (ball z t) w.grad
          ≤ L / t * scalarRms volume (ball z (2 * t)) (fun y => w.potential y - c) := hcac
        _ ≤ L / t * (K₀ * (2 * t / R') *
              scalarRms volume (ball z R') (fun y => w.potential y - c)) :=
            mul_le_mul_of_nonneg_left hgrow hLt
        _ ≤ L / t * (K₀ * (2 * t / R') * (CP * R' * vectorRms volume (ball z R') w.grad)) := by
            gcongr
        _ = (2 * L * K₀ * CP) * vectorRms volume (ball z R') w.grad := by
            field_simp
        _ ≤ D * vectorRms volume (ball z R') w.grad := by
            gcongr
            rw [hD]
            have : 0 ≤ 2 * L * K₀ * CP := by positivity
            nlinarith
    · have h1 := vectorRms_le_of_le w z ht0 h
      have hratio : (R' / t) ^ d ≤ ρ₀ ^ d := by
        refine pow_le_pow_left₀ (div_nonneg hR'0.le ht0.le) ?_ d
        rw [div_le_iff₀ ht0]
        nlinarith
      calc vectorRms volume (ball z t) w.grad
          ≤ Real.sqrt ((R' / t) ^ d) * vectorRms volume (ball z R') w.grad := h1
        _ ≤ Real.sqrt (ρ₀ ^ d) * vectorRms volume (ball z R') w.grad :=
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hratio) hG'0
        _ ≤ D * vectorRms volume (ball z R') w.grad := mul_le_mul_of_nonneg_right hD1 hG'0
  calc vectorRms volume (ball z t) w.grad ≤ D * vectorRms volume (ball z R') w.grad := hgo
    _ ≤ D * (Bg * Real.sqrt E) := mul_le_mul_of_nonneg_left hG' hD0.le
    _ = D * Bg * Real.sqrt E := by ring

/-- **(4.55)** at the origin: `energy_growth_at_centre` with `z = 0`. -/
theorem energy_growth_at_origin (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ (A : Mat d) (a : CoefficientField d Λ) (Y : ℝ), 1 ≤ Y →
      (∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys A 1, ∀ R : ℝ, Y ≤ R →
        scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
          C * R ^ (-δ) * scalarRms volume (ball 0 R) p) →
      ∀ (w : HarmonicA1 a) (R : ℝ), Y ≤ R →
        Integrable (fun y => heatKernel 0 R y * euclideanSq (w.grad y)) →
        ∀ t : ℝ, R ≤ t → vectorRms volume (ball 0 t) w.grad ≤
          C₅ * Real.sqrt (∫ y, heatKernel 0 R y * euclideanSq (w.grad y)) := by
  obtain ⟨C₅, hC₅, h⟩ := energy_growth_at_centre hd hΛ hC hδ
  exact ⟨C₅, hC₅, fun A a Y hY hi => h A a 0 Y hY hi⟩

/-- **(4.54) with the base centre `z`, Step 3 of the proof of Lemma 4.15.** Suppose Theorem 3.8 `(i)₁`
holds at `z` above `Y₀` and at `x` above `Y_x` (the field `thm38_i` of `IsMinimalScale`), `R ≥ Y₀`, and
`‖∇w‖²_{L²(Φ_{z,R})} < ∞`. Then `Φ_{x,r} |∇w|²` is integrable and
`∫ Φ_{x,r} |∇w|² ≤ C (1 + (Y_x/r)^d) ‖∇w‖²_{L²(Φ_{z,R})}`: (4.55) at `z` bounds `‖∇w‖_{L̲²(B_t(x))}` for large
`t`, the gradient estimate at `x` brings the bound down to every `ρ ≥ Y_x`, and
`gaussian_energy_le_of_gradient_bound` concludes. -/
theorem gaussian_energy_at_base_centre (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {C δ : ℝ} (hC : 0 ≤ C)
    (hδ : 0 < δ) :
    ∃ C₆ : ℝ, 0 < C₆ ∧ ∀ (A : Mat d) (a : CoefficientField d Λ) (z x : Vec d) (Y₀ Yx : ℝ),
      1 ≤ Y₀ → 1 ≤ Yx →
      (∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys A 1, ∀ R : ℝ, Y₀ ≤ R →
        scalarRms volume (ball z R) (fun y => u y - p y) ≤
          C * R ^ (-δ) * scalarRms volume (ball z R) p) →
      (∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys A 1, ∀ R : ℝ, Yx ≤ R →
        scalarRms volume (ball x R) (fun y => u y - p y) ≤
          C * R ^ (-δ) * scalarRms volume (ball x R) p) →
      ∀ (w : HarmonicA1 a) (R r : ℝ), Y₀ ≤ R → 0 < r →
        Integrable (fun y => heatKernel z R y * euclideanSq (w.grad y)) →
        Integrable (fun y => heatKernel x r y * euclideanSq (w.grad y)) ∧
          ∫ y, heatKernel x r y * euclideanSq (w.grad y) ≤
            C₆ * (1 + (Yx / r) ^ d) * ∫ y, heatKernel z R y * euclideanSq (w.grad y) := by
  obtain ⟨C₅, hC₅, h455⟩ := energy_growth_at_centre hd hΛ hC hδ
  obtain ⟨C', hC', h319⟩ := gradient_estimate_at_centre hd hΛ hC hδ
  set S := heatShellConstant d 0 with hS
  have hS0 : 0 < S := heatShellConstant_pos d 0
  set C₆ := S * (C' * (Real.sqrt (2 ^ d) * C₅)) ^ 2 with hC₆
  have h2d : 0 < Real.sqrt (2 ^ d) := Real.sqrt_pos.2 (by positivity)
  refine ⟨C₆, by positivity, ?_⟩
  intro A a z x Y₀ Yx hY₀ hYx h0 hx w R r hR hr hE
  set E := ∫ y, heatKernel z R y * euclideanSq (w.grad y) with hEdef
  have hE0 : 0 ≤ E := integral_nonneg fun y =>
    mul_nonneg (heatKernel_nonneg z R y) (euclideanSq_nonneg _)
  have hR0 : 0 < R := by linarith
  set K := Real.sqrt (2 ^ d) * (C₅ * Real.sqrt E) with hK
  have hKx : ∀ t : ℝ, max R (euclideanNorm (x - z)) ≤ t → vectorRms volume (ball x t) w.grad ≤ K := by
    intro t ht
    have htR : R ≤ t := (le_max_left _ _).trans ht
    have htx : euclideanNorm (x - z) ≤ t := (le_max_right _ _).trans ht
    have ht0 : 0 < t := hR0.trans_le htR
    have hsub : ball x t ⊆ ball z (2 * t) :=
      ball_subset_ball_of_add_le (by linarith)
    have h1 := vectorRms_le_of_subset w ht0 (by linarith) hsub
    have e : (2 * t / t) ^ d = 2 ^ d := by rw [mul_div_assoc, div_self ht0.ne', mul_one]
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (h455 A a z Y₀ hY₀ h0 w R hR hE (2 * t) (by linarith))
      h2d.le)
  have hb := h319 A a x Yx hYx hx w K (max R (euclideanNorm (x - z))) hKx
  obtain ⟨hint, hbound⟩ := gaussian_energy_le_of_gradient_bound w hr (by linarith : 0 < Yx) hb
  refine ⟨hint, hbound.trans (le_of_eq ?_)⟩
  rw [hK, hC₆]
  have : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE0
  calc S * ((1 + (Yx / r) ^ d) * (C' * (Real.sqrt (2 ^ d) * (C₅ * Real.sqrt E))) ^ 2)
      = S * (C' * (Real.sqrt (2 ^ d) * C₅)) ^ 2 * (1 + (Yx / r) ^ d) * Real.sqrt E ^ 2 := by ring
    _ = _ := by rw [this]

/-- **(4.54), Step 3 of the proof of Lemma 4.15** with the base centre `0`:
`gaussian_energy_at_base_centre` with `z = 0`. -/
theorem gaussian_energy_at_centre (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {C δ : ℝ} (hC : 0 ≤ C)
    (hδ : 0 < δ) :
    ∃ C₆ : ℝ, 0 < C₆ ∧ ∀ (A : Mat d) (a : CoefficientField d Λ) (x : Vec d) (Y₀ Yx : ℝ),
      1 ≤ Y₀ → 1 ≤ Yx →
      (∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys A 1, ∀ R : ℝ, Y₀ ≤ R →
        scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
          C * R ^ (-δ) * scalarRms volume (ball 0 R) p) →
      (∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys A 1, ∀ R : ℝ, Yx ≤ R →
        scalarRms volume (ball x R) (fun y => u y - p y) ≤
          C * R ^ (-δ) * scalarRms volume (ball x R) p) →
      ∀ (w : HarmonicA1 a) (R r : ℝ), Y₀ ≤ R → 0 < r →
        Integrable (fun y => heatKernel 0 R y * euclideanSq (w.grad y)) →
        Integrable (fun y => heatKernel x r y * euclideanSq (w.grad y)) ∧
          ∫ y, heatKernel x r y * euclideanSq (w.grad y) ≤
            C₆ * (1 + (Yx / r) ^ d) * ∫ y, heatKernel 0 R y * euclideanSq (w.grad y) := by
  obtain ⟨C₆, hC₆, h⟩ := gaussian_energy_at_base_centre hd hΛ hC hδ
  exact ⟨C₆, hC₆, fun A a x Y₀ Yx hY₀ hYx h0 hx => h A a 0 x Y₀ Yx hY₀ hYx h0 hx⟩

end Lemma415Energy

end QSH

end
