import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Gradient
import QuantitativeStochasticHomogenization.Ch09.Sec02.Estimates966970Of
import QuantitativeStochasticHomogenization.Ch05.Sec05.GaussianTail

/-!
# The representation (9.3) of the corrector: weights and growth (library, piece P1 of card c80)

Filled gap: the derivation of (9.3), which the book gives only formally, behind
`correctorRepresentation_9_3_statement` (named input b23, AKM.txt 21580–21595,
used at AKM.txt 23239–23256). The book writes (9.3) "formally"; its proof by the Duhamel formula
pairs the corrector `φ_e` with Gaussian functions: the Green function `P(t, y, ·)`, its gradient,
and the kernel `P̄(s', x − ·) − P̄(s, x − ·)`. This file gathers the integrability facts these
pairings rest on.
b23 in its restated form (b23r, RULING b23-R4): the limit `T → ∞` in probability
(`TendstoInMeasure`) for every `x, s, s'`; the integrability conjuncts almost surely, as before.

* `integrable_mul_of_weight`: `u k` is integrable if `w u²` is, for a positive weight `w`, and
  `k²/w` is below an integrable function (`2|uk| ≤ w u² + k²/w`).
* `exists_gaussBound_of_le`: a bound `M exp(-c|x - y|²)` gives a bound `C exp(-|y|²/C)`.
* `corrector_ae_expWeight`: almost surely `∫ e^{-|y|} φ_e² < ∞` (the sublinearity of the corrector,
  through `Corrector.ae_heatCalculusData` of Section 4.4).
* `corrector_ae_gaussWeight_grad`: almost surely `∫ Φ(s, z) |e + ∇φ_e(z)|² dz < ∞` for every
  `s > 0` (the Caccioppoli inequality for `e·x + φ_e`,
  `HarmonicA1.integrable_heatKernel_mul_euclideanSq_grad`).
* `corrector_ae_integrable_mul_kernelDiff`: almost surely, for every `x` and `s, s' > 0`,
  `φ_e(y) (P̄(s', x − y) − P̄(s, x − y))` is integrable (the first conjunct of b23).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace CorrectorRepresentation

variable {d : ℕ}

theorem euclideanSq_nonneg_cr (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- `|y|² ≤ 2|x - y|² + 2|x|²`. -/
theorem euclideanSq_le_two_mul_sub_add (x y : Vec d) :
    euclideanSq y ≤ 2 * euclideanSq (x - y) + 2 * euclideanSq x := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (x i - y i + x i)]

/-- `|y|² = ‖y‖²` for the Euclidean norm `euclideanNorm`. -/
theorem euclideanNorm_sq_cr (y : Vec d) : euclideanNorm y ^ 2 = euclideanSq y :=
  Real.sq_sqrt (euclideanSq_nonneg_cr y)

theorem euclideanNorm_nonneg_cr (y : Vec d) : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _

/-- **Products through a weight**: `2|u k| ≤ w u² + k²/w`. If `w > 0`, `w u²` is integrable and
`k²/w ≤ h` with `h` integrable, then `u k` is integrable. -/
theorem integrable_mul_of_weight {u k w h : Vec d → ℝ} (hu : AEStronglyMeasurable u volume)
    (hk : AEStronglyMeasurable k volume) (hw : ∀ y, 0 < w y)
    (hwu : Integrable (fun y => w y * u y ^ 2)) (hh : Integrable h)
    (hkh : ∀ y, k y ^ 2 / w y ≤ h y) : Integrable (fun y => u y * k y) := by
  refine ((hwu.add hh).div_const 2).mono' (hu.mul hk) (Eventually.of_forall fun y => ?_)
  have hw0 := hw y
  have h1 := hkh y
  have e1 : k y ^ 2 / w y * w y = k y ^ 2 := div_mul_cancel₀ _ hw0.ne'
  have hA : 2 * (u y * k y) * w y ≤ (w y * u y ^ 2 + k y ^ 2 / w y) * w y := by
    rw [add_mul, e1]; nlinarith [sq_nonneg (w y * u y - k y)]
  have hB : -(2 * (u y * k y)) * w y ≤ (w y * u y ^ 2 + k y ^ 2 / w y) * w y := by
    rw [add_mul, e1]; nlinarith [sq_nonneg (w y * u y + k y)]
  have hA' := le_of_mul_le_mul_right hA hw0
  have hB' := le_of_mul_le_mul_right hB hw0
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **A Gaussian bound around `x` is a Gaussian bound around `0`**:
`|k(y)| ≤ M e^{-c|x - y|²}` gives `|k(y)| ≤ C e^{-|y|²/C}`. -/
theorem exists_gaussBound_of_le {k : Vec d → ℝ} {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) (x : Vec d)
    (hk : ∀ y, |k y| ≤ M * Real.exp (-c * euclideanSq (x - y))) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, |k y| ≤ C * Real.exp (-euclideanSq y / C) := by
  set C := max (M * Real.exp (c * euclideanSq x) + 1) (2 / c) with hCdef
  have hC1 : M * Real.exp (c * euclideanSq x) + 1 ≤ C := le_max_left _ _
  have hC2 : 2 / c ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le (by positivity) hC1
  refine ⟨C, hCpos, fun y => ?_⟩
  have hy0 := euclideanSq_nonneg_cr y
  have hsq := euclideanSq_le_two_mul_sub_add x y
  have hcC : 1 ≤ c / 2 * C := by
    have h := mul_le_mul_of_nonneg_left hC2 (by positivity : 0 ≤ c / 2)
    rwa [show c / 2 * (2 / c) = 1 by field_simp] at h
  have h1 : euclideanSq y / C ≤ c / 2 * euclideanSq y := by
    rw [div_le_iff₀ hCpos]
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hsq hc.le
  have hexp : -c * euclideanSq (x - y) ≤ c * euclideanSq x + -(euclideanSq y / C) := by
    linarith
  calc |k y| ≤ M * Real.exp (-c * euclideanSq (x - y)) := hk y
    _ ≤ M * (Real.exp (c * euclideanSq x) * Real.exp (-euclideanSq y / C)) := by
        rw [← Real.exp_add, neg_div]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp) hM
    _ = M * Real.exp (c * euclideanSq x) * Real.exp (-euclideanSq y / C) := by ring
    _ ≤ C * Real.exp (-euclideanSq y / C) := by
        gcongr
        linarith

/-- **Products with a function of exponential `L²` growth**: if `∫ e^{-|y|} u² < ∞` and
`|k(y)| ≤ C e^{-|y|²/C}`, then `u k` is integrable (`k² e^{|y|} ≤ C² e^{C/4} e^{-|y|²/C}`). -/
theorem integrable_mul_of_expWeight {u k : Vec d → ℝ} (hu : AEStronglyMeasurable u volume)
    (hw : ∫⁻ y, ENNReal.ofReal (Real.exp (-euclideanNorm y) * u y ^ 2) < ⊤)
    (hk : AEStronglyMeasurable k volume) {C : ℝ} (hC : 0 < C)
    (hkb : ∀ y, |k y| ≤ C * Real.exp (-euclideanSq y / C)) :
    Integrable (fun y => u y * k y) := by
  have hcont : Continuous (fun y : Vec d => Real.exp (-euclideanNorm y)) :=
    Real.continuous_exp.comp euclideanNorm_continuous.neg
  have hwu : Integrable (fun y => Real.exp (-euclideanNorm y) * u y ^ 2) := by
    refine ⟨hcont.aestronglyMeasurable.mul (hu.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact hw
  refine integrable_mul_of_weight hu hk (fun y => Real.exp_pos _) hwu
    ((integrable_exp_neg_euclideanSq_div_gt (d := d) hC).const_mul
      (C ^ 2 * Real.exp (C / 4))) fun y => ?_
  have hr := euclideanNorm_nonneg_cr y
  have hr2 := euclideanNorm_sq_cr y
  have hk2 : k y ^ 2 ≤ (C * Real.exp (-euclideanSq y / C)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hkb y) 2
  rw [div_le_iff₀ (Real.exp_pos _)]
  have hsq : 0 ≤ (euclideanNorm y - C / 2) ^ 2 / C := div_nonneg (sq_nonneg _) hC.le
  have e : (euclideanNorm y - C / 2) ^ 2 / C =
      euclideanSq y / C - euclideanNorm y + C / 4 := by
    rw [← hr2]
    field_simp
    ring
  have hexp : -euclideanSq y / C + -euclideanSq y / C ≤
      C / 4 + -euclideanSq y / C + -euclideanNorm y := by
    rw [neg_div]
    linarith
  calc k y ^ 2 ≤ (C * Real.exp (-euclideanSq y / C)) ^ 2 := hk2
    _ = C ^ 2 * Real.exp (-euclideanSq y / C + -euclideanSq y / C) := by
        rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    _ ≤ C ^ 2 * Real.exp (C / 4 + -euclideanSq y / C + -euclideanNorm y) := by
        gcongr
    _ = C ^ 2 * Real.exp (C / 4) * Real.exp (-euclideanSq y / C) *
          Real.exp (-euclideanNorm y) := by
        rw [Real.exp_add, Real.exp_add]; ring

/-- The Gaussian `C e^{-|y|²/C}` is integrable against `exp(-|y|)`-weighted `L²` functions, and
the heat-kernel weight: `k² / Φ(C, ·) ≤ C² (4πC)^{d/2} e^{-|y|²/C}`. -/
theorem integrable_mul_of_heatWeight {u k : Vec d → ℝ} (hu : AEStronglyMeasurable u volume)
    (hk : AEStronglyMeasurable k volume) {C : ℝ} (hC : 0 < C)
    (hwu : Integrable (fun y => euclideanHeatKernel C y * u y ^ 2))
    (hkb : ∀ y, |k y| ≤ C * Real.exp (-euclideanSq y / C)) :
    Integrable (fun y => u y * k y) := by
  have hpos : ∀ y : Vec d, 0 < euclideanHeatKernel C y := fun y => by
    unfold euclideanHeatKernel
    exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  refine integrable_mul_of_weight hu hk hpos hwu
    ((integrable_exp_neg_euclideanSq_div_gt (d := d) hC).const_mul
      (C ^ 2 * (4 * Real.pi * C) ^ ((d : ℝ) / 2))) fun y => ?_
  have hy0 := euclideanSq_nonneg_cr y
  have hk2 : k y ^ 2 ≤ C ^ 2 * Real.exp (-euclideanSq y / C) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hkb y) 2
  have hA : 0 < (4 * Real.pi * C) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hAinv : (4 * Real.pi * C) ^ ((d : ℝ) / 2) * (4 * Real.pi * C) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  rw [div_le_iff₀ (hpos y)]
  unfold euclideanHeatKernel
  refine hk2.trans ?_
  have hexp : Real.exp (-euclideanSq y / C) ^ 2 ≤
      Real.exp (-euclideanSq y / C) * Real.exp (-euclideanSq y / (4 * C)) := by
    rw [sq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hy0 hC (by linarith)
  calc C ^ 2 * Real.exp (-euclideanSq y / C) ^ 2
      ≤ C ^ 2 * (Real.exp (-euclideanSq y / C) * Real.exp (-euclideanSq y / (4 * C))) := by
        gcongr
    _ = C ^ 2 * (4 * Real.pi * C) ^ ((d : ℝ) / 2) * Real.exp (-euclideanSq y / C) *
          ((4 * Real.pi * C) ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq y / (4 * C))) := by
        rw [show C ^ 2 * (4 * Real.pi * C) ^ ((d : ℝ) / 2) * Real.exp (-euclideanSq y / C) *
          ((4 * Real.pi * C) ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq y / (4 * C))) =
          C ^ 2 * ((4 * Real.pi * C) ^ ((d : ℝ) / 2) * (4 * Real.pi * C) ^ (-(d : ℝ) / 2)) *
            (Real.exp (-euclideanSq y / C) * Real.exp (-euclideanSq y / (4 * C))) by ring,
          hAinv, mul_one]

/-! ## The corrector -/

section Corrector

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {e : Vec d}

/-- **Exponential `L²` growth of the corrector**: almost surely `φ_e` is a.e. strongly measurable
and `∫ e^{-|y|} φ_e(y)² dy < ∞` (sublinearity, `Corrector.ae_heatCalculusData`). -/
theorem corrector_ae_expWeight (hΛ : 1 ≤ Λ) (φ : Corrector P e) :
    ∀ᵐ a ∂P, AEStronglyMeasurable (φ.potential a) volume ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp (-euclideanNorm y) * φ.potential a y ^ 2) < ⊤ := by
  filter_upwards [φ.ae_heatCalculusData hΛ] with a H
  refine ⟨H.aestronglyMeasurable, ?_⟩
  have h := H.lintegral_expMask_lt_top 1 one_pos
  simpa [expMask, Real.one_rpow, div_one] using h

/-- **Gaussian `L²` bound of `e + ∇φ_e`**: almost surely, for every `s > 0`,
`∫ Φ(s, z) |e + ∇φ_e(z)|² dz < ∞` (Caccioppoli for `e·x + φ_e ∈ A₁`). -/
theorem corrector_ae_gaussWeight_grad (hΛ : 1 ≤ Λ) (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ s : ℝ, 0 < s →
      Integrable (fun z => euclideanHeatKernel s z * euclideanSq (e + φ.grad a z)) := by
  filter_upwards [φ.weak_gradient, φ.locally_square_integrable, φ.harmonic, φ.sublinear]
    with a hw hloc hharm hsub s hs
  obtain ⟨w, -, hwg⟩ := exists_harmonicA1_of_corrector a e hw hloc hharm hsub
  have h := w.integrable_heatKernel_mul_euclideanSq_grad hΛ (0 : Vec d) (Real.sqrt_pos.2 hs)
  simpa [heatKernel, Real.sq_sqrt hs.le, hwg] using h

end Corrector

/-! ## The kernel `P̄(s', x − ·) − P̄(s, x − ·)` -/

/-- The kernel of (9.69): `P̄(s', x − y) − P̄(s, x − y)`. -/
def kernelDiff (A : Mat d) (x : Vec d) (s s' : ℝ) (y : Vec d) : ℝ :=
  homogenizedHeatKernel A s' (x - y) - homogenizedHeatKernel A s (x - y)

theorem continuous_kernelDiff (A : Mat d) (x : Vec d) (s s' : ℝ) :
    Continuous (kernelDiff A x s s') := by
  unfold kernelDiff
  exact ((contDiff_homogenizedHeatKernel A s').continuous.comp
    (continuous_const.sub continuous_id)).sub
    ((contDiff_homogenizedHeatKernel A s).continuous.comp (continuous_const.sub continuous_id))

/-- **Gaussian bound of the kernel**: for a symmetric `A` with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²`, `Λ ≥ 1`,
`|P̄(s', x − y) − P̄(s, x − y)| ≤ C e^{-|y|²/C}`. -/
theorem exists_kernelDiff_gaussBound {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hA : HomogenizedMatrixBounds A Λ) (x : Vec d) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') :
    ∃ C : ℝ, 0 < C ∧ ∀ y, |kernelDiff A x s s' y| ≤ C * Real.exp (-euclideanSq y / C) := by
  have hΛ0 : 0 < Λ := by linarith
  set α : ℝ := (2 * Λ)⁻¹ with hαdef
  have hα : α ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  obtain ⟨C, hC, hb⟩ := exists_homogenizedHeatKernel_le hsymm hA hα
  obtain ⟨Q, lam, -, hlam, hdet, -⟩ := exists_inverse_eigenframe hsymm hA
  have hdet0 : 0 ≤ A.det := le_trans zero_le_one (one_le_det_of_frame hlam hdet)
  set m := max s s' with hm
  have hm0 : 0 < m := lt_of_lt_of_le hs (le_max_left _ _)
  set c := α / (4 * m) with hc
  have hc0 : 0 < c := by positivity
  set M := C * s' ^ (-(d : ℝ) / 2) + C * s ^ (-(d : ℝ) / 2) with hM
  have hM0 : 0 ≤ M := by positivity
  refine exists_gaussBound_of_le hM0 hc0 x fun y => ?_
  have hv := euclideanSq_nonneg_cr (x - y)
  have hexp : ∀ t : ℝ, 0 < t → t ≤ m →
      Real.exp (-α * euclideanSq (x - y) / (4 * t)) ≤ Real.exp (-c * euclideanSq (x - y)) := by
    intro t ht htm
    apply Real.exp_le_exp.2
    have h := div_le_div_of_nonneg_left (by positivity : 0 ≤ α * euclideanSq (x - y))
      (by positivity : 0 < 4 * t) (by linarith : 4 * t ≤ 4 * m)
    rw [hc]
    calc -α * euclideanSq (x - y) / (4 * t) = -(α * euclideanSq (x - y) / (4 * t)) := by ring
      _ ≤ -(α * euclideanSq (x - y) / (4 * m)) := neg_le_neg h
      _ = -(α / (4 * m)) * euclideanSq (x - y) := by ring
  have h1 := hb s' hs' (x - y)
  have h2 := hb s hs (x - y)
  have n1 := homogenizedHeatKernel_nonneg hdet0 hs' (x - y)
  have n2 := homogenizedHeatKernel_nonneg hdet0 hs (x - y)
  have e1 := hexp s' hs' (le_max_right _ _)
  have e2 := hexp s hs (le_max_left _ _)
  unfold kernelDiff
  calc |homogenizedHeatKernel A s' (x - y) - homogenizedHeatKernel A s (x - y)|
      ≤ homogenizedHeatKernel A s' (x - y) + homogenizedHeatKernel A s (x - y) := by
        rw [abs_le]; constructor <;> linarith
    _ ≤ C * s' ^ (-(d : ℝ) / 2) * Real.exp (-c * euclideanSq (x - y)) +
          C * s ^ (-(d : ℝ) / 2) * Real.exp (-c * euclideanSq (x - y)) := by
        exact add_le_add (h1.trans (mul_le_mul_of_nonneg_left e1 (by positivity)))
          (h2.trans (mul_le_mul_of_nonneg_left e2 (by positivity)))
    _ = M * Real.exp (-c * euclideanSq (x - y)) := by rw [hM]; ring

/-- **The first conjunct of b23**: almost surely, for every `x` and `s, s' > 0`,
`y ↦ φ_e(y) (P̄(s', x − y) − P̄(s, x − y))` is integrable, `P̄` the heat kernel of `ā`. -/
theorem corrector_ae_integrable_mul_kernelDiff {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 1 ≤ Λ) {e : Vec d} (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ x : Vec d, ∀ s s' : ℝ, 0 < s → 0 < s' →
      Integrable (fun y => φ.potential a y *
        (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
          homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) := by
  obtain ⟨hsymm, hA⟩ := Estimate970.homogenizedMatrix_symm_bounds hP hΛ
  filter_upwards [corrector_ae_expWeight hΛ φ] with a ⟨hum, hw⟩ x s s' hs hs'
  obtain ⟨C, hC, hkb⟩ := exists_kernelDiff_gaussBound hsymm hΛ hA x hs hs'
  exact integrable_mul_of_expWeight hum hw
    (continuous_kernelDiff _ x s s').aestronglyMeasurable hC hkb

end CorrectorRepresentation

end QSH
