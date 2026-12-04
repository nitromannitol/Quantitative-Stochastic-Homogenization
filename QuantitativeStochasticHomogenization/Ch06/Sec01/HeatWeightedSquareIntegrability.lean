import QuantitativeStochasticHomogenization.Front.Notation
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch03.Sec01.HalfBallMeyers
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStep
import QuantitativeStochasticHomogenization.Ch03.Sec04.BallPoincareFromPDE
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import QuantitativeStochasticHomogenization.Ch04.Opening
import QuantitativeStochasticHomogenization.Ch04.Sec03.PeriodicAverages
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy

/-!
# Square integrability against a heat kernel from a wider Gaussian gradient energy

Let `f` have a weak gradient `g` on `ℝᵈ`, both locally square integrable, and suppose that the
gradient energy `∫ Φ_{z,2√T} |g|²` against the heat kernel at the doubled scale is finite. Then
`f` is square integrable against the heat kernel `Φ_{z,√T}`.

The Poincaré inequality on the balls `B(z,R)` and the Gaussian lower bound of `Φ_{z,2√T}` on them
give `∫_{B(z,R)} f² ≤ A R^{d+2} exp (R²/(16T))` for `R ≥ 1`. The upper bound
`Φ_{z,√T} ≤ (4πT)^{-d/2} exp (-n²/(4T))` on the annulus `n ≤ |x - z| < n + 1` makes the series over
the annuli summable.
-/

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

theorem heatWeightedSq_euclideanSq_nonneg (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem heatWeightedSq_heatKernel_nonneg (z : Vec d) (r : ℝ) (x : Vec d) :
    0 ≤ heatKernel z r x := by
  unfold heatKernel euclideanHeatKernel
  positivity

theorem heatWeightedSq_heatKernel_sqrt {T : ℝ} (hT : 0 < T) (z x : Vec d) :
    heatKernel z (Real.sqrt T) x =
      (4 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-(euclideanNorm (x - z)) ^ 2 / (4 * T)) := by
  unfold heatKernel euclideanHeatKernel
  rw [Real.sq_sqrt hT.le, euclideanSq_eq_euclideanNorm_sq]

theorem heatWeightedSq_heatKernel_two_sqrt {T : ℝ} (hT : 0 < T) (z x : Vec d) :
    heatKernel z (2 * Real.sqrt T) x =
      (16 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-(euclideanNorm (x - z)) ^ 2 / (16 * T)) := by
  unfold heatKernel euclideanHeatKernel
  have h : (2 * Real.sqrt T) ^ 2 = 4 * T := by
    rw [mul_pow, Real.sq_sqrt hT.le]; norm_num
  rw [h, euclideanSq_eq_euclideanNorm_sq]
  congr 2 <;> ring_nf

theorem heatWeightedSq_integrable_euclideanSq {s : Set (Vec d)} {g : Vec d → Vec d}
    (hg : MemLp g 2 (volume.restrict s)) :
    Integrable (fun x => euclideanSq (g x)) (volume.restrict s) := by
  have h : ∀ x, euclideanSq (g x) = ∑ i, (g x i) ^ 2 := fun x => by
    simp [euclideanSq, dot, sq]
  simp_rw [h]
  exact integrable_finsetSum _ fun i _ => ((memLp_pi_iff.mp hg) i).integrable_sq

theorem heatWeightedSq_memLp_ball {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hloc : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball (0 : Vec d) R)) ∧
      MemLp g 2 (volume.restrict (ball (0 : Vec d) R))) (z : Vec d) {R : ℝ} (hR : 0 < R) :
    MemLp f 2 (volume.restrict (ball z R)) ∧ MemLp g 2 (volume.restrict (ball z R)) := by
  have hsub : ball z R ⊆ ball (0 : Vec d) (euclideanNorm z + R) := by
    intro x hx
    have hx' : euclideanNorm (x - z) < R := hx
    change euclideanNorm (x - 0) < euclideanNorm z + R
    have := euclideanNorm_sub_le_add x z 0
    simp only [sub_zero] at this ⊢
    linarith
  have h := hloc (euclideanNorm z + R) (by have := euclideanNorm_nonneg z; linarith)
  exact ⟨h.1.mono_measure (Measure.restrict_mono hsub le_rfl),
    h.2.mono_measure (Measure.restrict_mono hsub le_rfl)⟩

theorem heatWeightedSq_volume_real_ball {z : Vec d} {R : ℝ} (hR : 0 < R) :
    volume.real (ball z R) = R ^ d * volume.real (ball z 1) := by
  have h := volume_ball_zero_mul (d := d) hR 1
  rw [mul_one] at h
  rw [measureReal_def, measureReal_def, volume_ball_eq_zero_center z R,
    volume_ball_eq_zero_center z 1, h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Gaussian lower bound of the doubled kernel gives a ball bound for the gradient energy. -/
theorem heatWeightedSq_gradient_ball_le {T : ℝ} (hT : 0 < T) (z : Vec d) {g : Vec d → Vec d}
    (hgenergy : Integrable fun x => heatKernel z (2 * Real.sqrt T) x * euclideanSq (g x)) :
    ∃ S : ℝ, 0 < S ∧ ∀ R : ℝ, 0 < R → MemLp g 2 (volume.restrict (ball z R)) →
      ∫ x in ball z R, euclideanSq (g x) ≤
        S * Real.exp (R ^ 2 / (16 * T)) * ∫ x, heatKernel z (2 * Real.sqrt T) x * euclideanSq (g x) := by
  set S := ((16 * Real.pi * T) ^ (-(d : ℝ) / 2))⁻¹ with hS
  have hS0 : 0 < S := by rw [hS]; positivity
  refine ⟨S, hS0, fun R hR hgR => ?_⟩
  set c := (16 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-(R ^ 2) / (16 * T)) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have hint := heatWeightedSq_integrable_euclideanSq hgR
  have hlow : ∀ x ∈ ball z R, c ≤ heatKernel z (2 * Real.sqrt T) x := by
    intro x hx
    have hx' : euclideanNorm (x - z) < R := hx
    rw [heatWeightedSq_heatKernel_two_sqrt hT, hc]
    have h0 := euclideanNorm_nonneg (x - z)
    have h1 : euclideanNorm (x - z) ^ 2 ≤ R ^ 2 := by nlinarith
    have h16 : 0 < 16 * T := by positivity
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right h1 h16.le
  have h1 : ∫ x in ball z R, c * euclideanSq (g x) ≤
      ∫ x in ball z R, heatKernel z (2 * Real.sqrt T) x * euclideanSq (g x) :=
    setIntegral_mono_on (hint.const_mul c) hgenergy.integrableOn (measurableSet_ball' z R)
      fun x hx => mul_le_mul_of_nonneg_right (hlow x hx) (heatWeightedSq_euclideanSq_nonneg _)
  have h2 : ∫ x in ball z R, heatKernel z (2 * Real.sqrt T) x * euclideanSq (g x) ≤
      ∫ x, heatKernel z (2 * Real.sqrt T) x * euclideanSq (g x) :=
    setIntegral_le_integral hgenergy (Filter.Eventually.of_forall fun x =>
      mul_nonneg (heatWeightedSq_heatKernel_nonneg _ _ _) (heatWeightedSq_euclideanSq_nonneg _))
  rw [integral_const_mul] at h1
  have h3 : c * ∫ x in ball z R, euclideanSq (g x) ≤ ∫ x, heatKernel z (2 * Real.sqrt T) x *
      euclideanSq (g x) := h1.trans h2
  have hcinv : c⁻¹ = S * Real.exp (R ^ 2 / (16 * T)) := by
    rw [hc, mul_inv, ← Real.exp_neg, hS]
    congr 2
    rw [neg_div, neg_neg]
  have h4 : ∫ x in ball z R, euclideanSq (g x) ≤
      c⁻¹ * ∫ x, heatKernel z (2 * Real.sqrt T) x * euclideanSq (g x) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc0, mul_comm]
    exact h3
  rw [hcinv] at h4
  exact h4

theorem heatWeightedSq_integral_sq_le {s : Set (Vec d)} (hs : volume s ≠ ⊤) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict s)) (m : ℝ) :
    ∫ x in s, f x ^ 2 ≤ 2 * (∫ x in s, (f x - m) ^ 2) + 2 * (m ^ 2 * volume.real s) := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs
  have h1 : Integrable (fun x => (f x - m) ^ 2) (volume.restrict s) :=
    (hf.sub (memLp_const m)).integrable_sq
  have h2 : Integrable (fun x => 2 * (f x - m) ^ 2 + 2 * m ^ 2) (volume.restrict s) :=
    (h1.const_mul 2).add (integrable_const _)
  calc ∫ x in s, f x ^ 2 ≤ ∫ x in s, (2 * (f x - m) ^ 2 + 2 * m ^ 2) :=
        integral_mono hf.integrable_sq h2 fun x => by nlinarith [sq_nonneg (f x - 2 * m)]
    _ = _ := by
        rw [integral_add (h1.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
        simp only [Measure.real]
        rw [mul_comm (volume s).toReal]; ring

theorem heatWeightedSq_sq_mul_volume_le {s : Set (Vec d)} (hs : volume s ≠ ⊤) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict s)) (m : ℝ) :
    m ^ 2 * volume.real s ≤ 2 * (∫ x in s, f x ^ 2) + 2 * (∫ x in s, (f x - m) ^ 2) := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hs
  have h1 : Integrable (fun x => (f x - m) ^ 2) (volume.restrict s) :=
    (hf.sub (memLp_const m)).integrable_sq
  have h2 : Integrable (fun x => 2 * f x ^ 2 + 2 * (f x - m) ^ 2) (volume.restrict s) :=
    (hf.integrable_sq.const_mul 2).add (h1.const_mul 2)
  have h3 : ∫ x in s, m ^ 2 = m ^ 2 * volume.real s := by
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
    simp only [Measure.real]
    rw [mul_comm]
  calc m ^ 2 * volume.real s = ∫ x in s, m ^ 2 := h3.symm
    _ ≤ ∫ x in s, (2 * f x ^ 2 + 2 * (f x - m) ^ 2) :=
        integral_mono (integrable_const _) h2 fun x => by nlinarith [sq_nonneg (f x + (f x - m))]
    _ = _ := by
        rw [integral_add (hf.integrable_sq.const_mul 2) (h1.const_mul 2), integral_const_mul,
          integral_const_mul]

/-- Growth of the ball integrals of `f²`, with the Gaussian rate `1 / (16 T)`. -/
theorem heatWeightedSq_ball_sq_integral_le (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T) (z : Vec d)
    {f : Vec d → ℝ} {g : Vec d → Vec d} (hweak : HasWeakGradient Set.univ f g)
    (hloc : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball (0 : Vec d) R)) ∧
      MemLp g 2 (volume.restrict (ball (0 : Vec d) R)))
    (hgenergy : Integrable fun x => heatKernel z (2 * Real.sqrt T) x * euclideanSq (g x)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ x in ball z R, f x ^ 2 ≤ A * R ^ (d + 2) * Real.exp (R ^ 2 / (16 * T)) := by
  obtain ⟨CP, hCP, hP⟩ := ballPoincareEstimate_from_pde d hd
  obtain ⟨S, hS0, hS⟩ := heatWeightedSq_gradient_ball_le hT z hgenergy
  set E := ∫ x, heatKernel z (2 * Real.sqrt T) x * euclideanSq (g x) with hE
  have hE0 : 0 ≤ E := integral_nonneg fun x =>
    mul_nonneg (heatWeightedSq_heatKernel_nonneg _ _ _) (heatWeightedSq_euclideanSq_nonneg _)
  set F1 := ∫ x in ball z 1, f x ^ 2 with hF1
  have hF10 : 0 ≤ F1 := setIntegral_nonneg (measurableSet_ball' z 1) fun x _ => sq_nonneg _
  refine ⟨6 * (CP ^ 2 * S * E) + 4 * F1, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  obtain ⟨hfR, hgR⟩ := heatWeightedSq_memLp_ball hloc z hR0
  obtain ⟨hf1, -⟩ := heatWeightedSq_memLp_ball hloc z (zero_lt_one : (0 : ℝ) < 1)
  have hfin : ∀ r : ℝ, volume (ball z r) ≠ ⊤ := fun r => (volume_ball_lt_top z r).ne
  set m := ⨍ x in ball z R, f x with hm
  have hweakR : HasWeakGradient (ball z R) f g := hasWeakGradient_mono (Set.subset_univ _) hweak
  have hPo := hP z R hR0 f g hfR hgR hweakR
  simp only [sq_abs] at hPo
  set P := ∫ x in ball z R, (f x - m) ^ 2 with hPdef
  set G := ∫ x in ball z R, euclideanSq (g x) with hG
  have hG0 : 0 ≤ G := setIntegral_nonneg (measurableSet_ball' z R) fun x _ =>
    heatWeightedSq_euclideanSq_nonneg _
  have hPle : P ≤ (CP * R) ^ 2 * G := by
    have := (Real.sqrt_le_iff.mp hPo).2
    rwa [mul_pow, Real.sq_sqrt hG0] at this
  have hGle := hS R hR0 hgR
  have hsub : ball z 1 ⊆ ball z R := by
    intro x hx
    have hx' : euclideanNorm (x - z) < 1 := hx
    exact lt_of_lt_of_le hx' hR
  have hint2 : Integrable (fun x => (f x - m) ^ 2) (volume.restrict (ball z R)) := by
    have : IsFiniteMeasure (volume.restrict (ball z R)) := isFiniteMeasure_restrict.mpr (hfin R)
    exact (hfR.sub (memLp_const m)).integrable_sq
  have hP1 : ∫ x in ball z 1, (f x - m) ^ 2 ≤ P :=
    setIntegral_mono_set hint2 (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)
  have hA := heatWeightedSq_integral_sq_le (hfin R) hfR m
  have hB := heatWeightedSq_sq_mul_volume_le (hfin 1) hf1 m
  have hvol := heatWeightedSq_volume_real_ball (z := z) hR0
  have hP0 : 0 ≤ P := setIntegral_nonneg (measurableSet_ball' z R) fun x _ => sq_nonneg _
  have hRd : (1 : ℝ) ≤ R ^ d := one_le_pow₀ hR
  have hR2 : (1 : ℝ) ≤ R ^ 2 := one_le_pow₀ hR
  have he : (1 : ℝ) ≤ Real.exp (R ^ 2 / (16 * T)) := Real.one_le_exp (by positivity)
  set e := Real.exp (R ^ 2 / (16 * T)) with he_def
  set Q := CP ^ 2 * S * E with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hPQ : P ≤ R ^ 2 * e * Q := by
    calc P ≤ (CP * R) ^ 2 * G := hPle
      _ ≤ (CP * R) ^ 2 * (S * e * E) := by gcongr
      _ = R ^ 2 * e * Q := by rw [hQ]; ring
  have hm1 : m ^ 2 * volume.real (ball z 1) ≤ 2 * F1 + 2 * P := by linarith
  have hmR : m ^ 2 * volume.real (ball z R) ≤ R ^ d * (2 * F1 + 2 * P) := by
    rw [hvol, ← mul_assoc, mul_comm (m ^ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left hm1 (by positivity)
  have hFR : ∫ x in ball z R, f x ^ 2 ≤ (2 + 4 * R ^ d) * P + 4 * R ^ d * F1 := by
    linarith
  have hXY : R ^ d * R ^ 2 = R ^ (d + 2) := (pow_add R d 2).symm
  have h1 : 4 * R ^ d * F1 ≤ 4 * F1 * (R ^ d * R ^ 2) * e := by
    have h2 : 1 ≤ R ^ 2 * e := one_le_mul_of_one_le_of_one_le hR2 he
    calc 4 * R ^ d * F1 = 4 * R ^ d * F1 * 1 := by ring
      _ ≤ 4 * R ^ d * F1 * (R ^ 2 * e) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h3 : (2 + 4 * R ^ d) * P ≤ (6 * R ^ d) * (R ^ 2 * e * Q) :=
    calc (2 + 4 * R ^ d) * P ≤ (6 * R ^ d) * P :=
          mul_le_mul_of_nonneg_right (by linarith) hP0
      _ ≤ _ := mul_le_mul_of_nonneg_left hPQ (by positivity)
  calc ∫ x in ball z R, f x ^ 2 ≤ (2 + 4 * R ^ d) * P + 4 * R ^ d * F1 := hFR
    _ ≤ (6 * R ^ d) * (R ^ 2 * e * Q) + 4 * F1 * (R ^ d * R ^ 2) * e := add_le_add h3 h1
    _ = _ := by rw [← hXY]; ring

/-- The weighted lintegral is bounded by the sum over the balls `B(z, n + 1)` of the maximal
kernel value on the annulus `n ≤ |x - z|`. -/
theorem heatWeightedSq_lintegral_le_tsum {T : ℝ} (hT : 0 < T) (z : Vec d) {F : Vec d → ℝ≥0∞}
    (hF : AEMeasurable F volume) :
    ∫⁻ x, ENNReal.ofReal (heatKernel z (Real.sqrt T) x) * F x ≤
      ∑' n : ℕ, ENNReal.ofReal ((4 * Real.pi * T) ^ (-(d : ℝ) / 2) *
        Real.exp (-((n : ℝ) ^ 2) / (4 * T))) * ∫⁻ x in ball z ((n : ℝ) + 1), F x := by
  set c : ℕ → ℝ := fun n => (4 * Real.pi * T) ^ (-(d : ℝ) / 2) *
    Real.exp (-((n : ℝ) ^ 2) / (4 * T)) with hc
  calc ∫⁻ x, ENNReal.ofReal (heatKernel z (Real.sqrt T) x) * F x
      ≤ ∫⁻ x, ∑' n : ℕ, (ball z ((n : ℝ) + 1)).indicator
          (fun x => ENNReal.ofReal (c n) * F x) x := by
        refine lintegral_mono fun x => ?_
        set n := ⌊euclideanNorm (x - z)⌋₊ with hn
        have h0 := euclideanNorm_nonneg (x - z)
        have hn1 : (n : ℝ) ≤ euclideanNorm (x - z) := Nat.floor_le h0
        have hn2 : euclideanNorm (x - z) < (n : ℝ) + 1 := Nat.lt_floor_add_one _
        have hmem : x ∈ ball z ((n : ℝ) + 1) := hn2
        have hk : heatKernel z (Real.sqrt T) x ≤ c n := by
          rw [heatWeightedSq_heatKernel_sqrt hT, hc]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [neg_div, neg_div, neg_le_neg_iff]
          have : (n : ℝ) ^ 2 ≤ euclideanNorm (x - z) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg n) hn1 2
          exact div_le_div_of_nonneg_right this (by positivity)
        refine le_trans ?_ (ENNReal.le_tsum n)
        rw [Set.indicator_of_mem hmem]
        gcongr
    _ = ∑' n : ℕ, ∫⁻ x, (ball z ((n : ℝ) + 1)).indicator
          (fun x => ENNReal.ofReal (c n) * F x) x :=
        lintegral_tsum fun n => (hF.const_mul _).indicator (measurableSet_ball' z _)
    _ = _ := by
        refine tsum_congr fun n => ?_
        rw [lintegral_indicator (measurableSet_ball' z _), lintegral_const_mul'' _ hF.restrict]

/-- The series over annuli is summable. -/
theorem heatWeightedSq_summable {T : ℝ} (hT : 0 < T) (k : ℕ) (K : ℝ) :
    Summable fun n : ℕ => K * (((n : ℝ) + 1) ^ k * Real.exp (-(1 / (16 * T)) * n)) := by
  have hr : 0 < 1 / (16 * T) := by positivity
  have h := Real.summable_pow_mul_exp_neg_nat_mul k hr
  have h1 := (summable_nat_add_iff 1).mpr h
  have h2 := h1.mul_right (Real.exp (1 / (16 * T)))
  refine (h2.congr fun n => ?_).mul_left K
  push_cast
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Square integrability against the heat kernel at the scale `√T`.** -/
theorem memLp_heatMeasure_of_weakGradient (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T) (z : Vec d)
    {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hweak : HasWeakGradient Set.univ f g)
    (hloc : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball (0 : Vec d) R)) ∧
      MemLp g 2 (volume.restrict (ball (0 : Vec d) R)))
    (hgenergy : Integrable fun x => heatKernel z (2 * Real.sqrt T) x * euclideanSq (g x)) :
    MemLp f 2 (volume.withDensity fun x => ENNReal.ofReal (heatKernel z (Real.sqrt T) x)) := by
  obtain ⟨A, hA0, hA⟩ := heatWeightedSq_ball_sq_integral_le hd hT z hweak hloc hgenergy
  have hAE : AEStronglyMeasurable f volume := by
    have := ((hweak ⟨0, by omega⟩).1).aestronglyMeasurable
    rwa [Measure.restrict_univ] at this
  have hac := withDensity_absolutelyContinuous (volume : Measure (Vec d))
    (fun x => ENNReal.ofReal (heatKernel z (Real.sqrt T) x))
  have hAEw : AEStronglyMeasurable f
      (volume.withDensity fun x => ENNReal.ofReal (heatKernel z (Real.sqrt T) x)) :=
    hAE.mono_ac hac
  refine (memLp_two_iff_integrable_sq hAEw).2 ⟨hAEw.pow 2, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg (f x))]
  have hdens : AEMeasurable (fun x => ENNReal.ofReal (heatKernel z (Real.sqrt T) x)) volume :=
    (measurable_heatKernel_fixed z _).ennreal_ofReal.aemeasurable
  have hFm : AEMeasurable (fun x => ENNReal.ofReal (f x ^ 2)) volume :=
    (hAE.pow 2).aemeasurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ hdens hFm]
  refine lt_of_le_of_lt (heatWeightedSq_lintegral_le_tsum hT z hFm) ?_
  set K := (4 * Real.pi * T) ^ (-(d : ℝ) / 2) * A * Real.exp (2 / (16 * T)) with hK
  have hsum := heatWeightedSq_summable hT (d + 2) K
  have hterm : ∀ n : ℕ, ENNReal.ofReal ((4 * Real.pi * T) ^ (-(d : ℝ) / 2) *
        Real.exp (-((n : ℝ) ^ 2) / (4 * T))) * ∫⁻ x in ball z ((n : ℝ) + 1),
          ENNReal.ofReal (f x ^ 2) ≤
      ENNReal.ofReal (K * (((n : ℝ) + 1) ^ (d + 2) * Real.exp (-(1 / (16 * T)) * n))) := by
    intro n
    have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hR0 : 0 < (n : ℝ) + 1 := by linarith
    obtain ⟨hfR, -⟩ := heatWeightedSq_memLp_ball hloc z hR0
    have hl : ∫⁻ x in ball z ((n : ℝ) + 1), ENNReal.ofReal (f x ^ 2) =
        ENNReal.ofReal (∫ x in ball z ((n : ℝ) + 1), f x ^ 2) :=
      (ofReal_integral_eq_lintegral_ofReal hfR.integrable_sq
        (Filter.Eventually.of_forall fun x => sq_nonneg (f x))).symm
    rw [hl, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := hA _ hR
    have hc0 : 0 ≤ (4 * Real.pi * T) ^ (-(d : ℝ) / 2) := by positivity
    have hexp : Real.exp (-((n : ℝ) ^ 2) / (4 * T)) * Real.exp (((n : ℝ) + 1) ^ 2 / (16 * T)) ≤
        Real.exp (2 / (16 * T)) * Real.exp (-(1 / (16 * T)) * n) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have key : 2 / (16 * T) + -(1 / (16 * T)) * n -
          (-((n : ℝ) ^ 2) / (4 * T) + ((n : ℝ) + 1) ^ 2 / (16 * T)) =
          (3 * (n : ℝ) ^ 2 - 3 * n + 1) / (16 * T) := by
        field_simp
        ring
      have : 0 ≤ (3 * (n : ℝ) ^ 2 - 3 * n + 1) / (16 * T) :=
        div_nonneg (by nlinarith [sq_nonneg ((n : ℝ) - 1 / 2)]) (by positivity)
      linarith
    calc (4 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-((n : ℝ) ^ 2) / (4 * T)) *
          ∫ x in ball z ((n : ℝ) + 1), f x ^ 2
        ≤ (4 * Real.pi * T) ^ (-(d : ℝ) / 2) * Real.exp (-((n : ℝ) ^ 2) / (4 * T)) *
          (A * ((n : ℝ) + 1) ^ (d + 2) * Real.exp (((n : ℝ) + 1) ^ 2 / (16 * T))) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (4 * Real.pi * T) ^ (-(d : ℝ) / 2) * A * ((n : ℝ) + 1) ^ (d + 2) *
          (Real.exp (-((n : ℝ) ^ 2) / (4 * T)) * Real.exp (((n : ℝ) + 1) ^ 2 / (16 * T))) := by
          ring
      _ ≤ (4 * Real.pi * T) ^ (-(d : ℝ) / 2) * A * ((n : ℝ) + 1) ^ (d + 2) *
          (Real.exp (2 / (16 * T)) * Real.exp (-(1 / (16 * T)) * n)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by rw [hK]; ring
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
  have hnn : ∀ n : ℕ, 0 ≤ K * (((n : ℝ) + 1) ^ (d + 2) * Real.exp (-(1 / (16 * T)) * n)) :=
    fun n => by have : 0 ≤ K := by rw [hK]; positivity
                positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact ENNReal.ofReal_lt_top

end QSH
