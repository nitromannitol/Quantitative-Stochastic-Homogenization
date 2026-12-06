import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Jensen
import QuantitativeStochasticHomogenization.Ch04.Sec01.MinimalScaleMaximizers
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Gradient

/-!
# Lemma 4.15, Steps 0 and 1: the quantity `X` and the reduction (4.48)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, the proof of Lemma 4.15. With `T = √(R² - r²)`, the random variable of Step 1 is
`X = sup_{w ∈ A₁(Φ_{z,R})} inf_{ξ ∈ ℝᵈ} ‖∇w ∗ Φ_r - ξ‖²_{L²(Φ_{z,T})}` (`smoothingDefect`), with
`A₁(Φ_{z,R}) = {w ∈ A₁ : ‖∇w‖_{L²(Φ_{z,R})} ≤ 1}`; the book prints the centre `z = 0`.

* `smoothingDefect_nonneg`, `smoothingDefect_le_one`: `0 ≤ X ≤ 1`. The set of the supremum is
  nonempty (`smoothingDefect_set_nonempty`, the zero element of `A₁`) and bounded by `1`
  (`bddAbove_smoothingDefect_set`): with `ξ = 0`, Jensen's inequality and the semigroup property
  give `‖∇w ∗ Φ_r‖²_{L²(Φ_{z,T})} ≤ ‖∇w‖²_{L²(Φ_{z,R})} ≤ 1`.
* `sInf_le_smoothingDefect`: the bound `inf_ξ ‖∇w ∗ Φ_r - ξ‖²_{L²(Φ_{z,T})} ≤ X` for each
  `w ∈ A₁(Φ_{z,R})`.
* `smoothingDefect_le_sum_maximizers`: (4.48) on the event of (4.27) at `(z, R)` (the conclusion
  (4.10) of Proposition 4.3 at `Φ_{z,R}` with error at most `1/(4Λ)`, and the description of `A₁`
  and of the mask used by Lemma 4.4): `∇A₁(Φ_{z,R}) ⊆ {∇v(·, Φ_{z,R}, 0, q) : |q| ≤ √2 Λ}`, and by
  linearity, `∇v(·, Φ_{z,R}, 0, q) = Σⱼ qⱼ ∇v(·, Φ_{z,R}, 0, eⱼ)`, so
  `X ≤ 2Λ² Σⱼ inf_ξ ‖∇v(·, Φ_{z,R}, 0, eⱼ) ∗ Φ_r - ξ‖²_{L²(Φ_{z,T})}`. The constant comes from
  `inf_ξ ‖Σⱼ qⱼ fⱼ - ξ‖² ≤ |q|² Σⱼ inf_ξ ‖fⱼ - ξ‖²` (Cauchy–Schwarz, with `ξ = Σⱼ qⱼ ξⱼ` for
  near-minimizers `ξⱼ`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## The quantity of (4.47) -/

/-- The left side of (4.47): `sup_{w ∈ A₁(Φ_{z,R})} inf_{ξ ∈ ℝ^d} ‖∇w ∗ Φ_r − ξ‖²_{L²(Φ_{z,T})}`, `T = √(R² − r²)`, with
`A₁(Φ_{z,R}) = {w ∈ A₁ : ‖∇w‖_{L²(Φ_{z,R})} ≤ 1}` (as in `commutatorSup`; the book prints the centre `z = 0`) and
`(∇w ∗ Φ_r)(y) = ∫ Φ_{y,r}(x) ∇w(x) dx`. The set is nonempty (w = 0) and bounded by 1 (ξ = 0, Jensen and the
semigroup), so `sSup` is the supremum; the infimum is over a set bounded below by 0. -/
def smoothingDefect (a : CoefficientField d Λ) (z : Vec d) (R r : ℝ) : ℝ :=
  sSup {e : ℝ | ∃ w : HarmonicA1 a,
    Integrable (fun x => heatKernel z R x * euclideanNorm (w.grad x) ^ 2) ∧
    Real.sqrt (∫ x, heatKernel z R x * euclideanNorm (w.grad x) ^ 2) ≤ 1 ∧
    e = sInf (Set.range fun ξ : Vec d =>
      ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
        euclideanNorm ((∫ x, heatKernel y r x • w.grad x) - ξ) ^ 2)}

section Defect

variable {a : CoefficientField d Λ}

/-- The gradient of an element of `A₁` is measurable. -/
private theorem aestronglyMeasurable_grad_defect (w : HarmonicA1 a) :
    AEStronglyMeasurable w.grad volume :=
  (aemeasurable_pi_iff.mpr fun i =>
    (w.aestronglyMeasurable_grad_apply i).aemeasurable).aestronglyMeasurable

/-- The integrals `∫ Φ_{z,T}(y) |(f ∗ Φ_r)(y) - ξ|² dy` are nonnegative. -/
private theorem integral_smoothed_defect_nonneg (z : Vec d) (T r : ℝ) (f : Vec d → Vec d)
    (ξ : Vec d) :
    0 ≤ ∫ y, heatKernel z T y * euclideanNorm ((∫ x, heatKernel y r x • f x) - ξ) ^ 2 :=
  integral_nonneg fun y => mul_nonneg (heatKernel_nonneg z T y) (sq_nonneg _)

/-- The infimum over `ξ` is nonnegative. -/
private theorem sInf_smoothed_defect_nonneg (z : Vec d) (T r : ℝ) (f : Vec d → Vec d) :
    0 ≤ sInf (Set.range fun ξ : Vec d =>
      ∫ y, heatKernel z T y * euclideanNorm ((∫ x, heatKernel y r x • f x) - ξ) ^ 2) :=
  Real.sInf_nonneg (by
    rintro _ ⟨ξ, rfl⟩
    exact integral_smoothed_defect_nonneg z T r f ξ)

/-- The set of the infimum over `ξ` is bounded below by `0`. -/
private theorem bddBelow_smoothed_defect (z : Vec d) (T r : ℝ) (f : Vec d → Vec d) :
    BddBelow (Set.range fun ξ : Vec d =>
      ∫ y, heatKernel z T y * euclideanNorm ((∫ x, heatKernel y r x • f x) - ξ) ^ 2) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨ξ, rfl⟩
  exact integral_smoothed_defect_nonneg z T r f ξ

/-- `T = √(R² - r²)` is positive and `R² = T² + r²` for `0 < r < R`. -/
private theorem sqrt_sub_sq_data {R r : ℝ} (hr : 0 < r) (hrR : r < R) :
    0 < Real.sqrt (R ^ 2 - r ^ 2) ∧ 0 < R ∧
      R ^ 2 = Real.sqrt (R ^ 2 - r ^ 2) ^ 2 + r ^ 2 := by
  have h : 0 < R ^ 2 - r ^ 2 := by nlinarith
  refine ⟨Real.sqrt_pos.mpr h, hr.trans hrR, ?_⟩
  rw [Real.sq_sqrt h.le]
  ring

/-- **Step 0, `ξ = 0`**: by Jensen's inequality and the semigroup property,
`inf_ξ ‖f ∗ Φ_r - ξ‖²_{L²(Φ_{z,T})} ≤ ‖f‖²_{L²(Φ_{z,R})}` for `T = √(R² - r²)`. -/
private theorem sInf_smoothed_defect_le (z : Vec d) {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    {f : Vec d → Vec d} (hfm : AEStronglyMeasurable f volume)
    (hf : Integrable fun x => heatKernel z R x * euclideanSq (f x)) :
    sInf (Set.range fun ξ : Vec d =>
      ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
        euclideanNorm ((∫ x, heatKernel y r x • f x) - ξ) ^ 2) ≤
      ∫ x, heatKernel z R x * euclideanSq (f x) := by
  obtain ⟨hT, hR, hRTr⟩ := sqrt_sub_sq_data hr hrR
  refine (csInf_le (bddBelow_smoothed_defect z _ r f) ⟨0, rfl⟩).trans ?_
  have h := integral_heatKernel_mul_euclideanSq_smoothed_sub_le z hr hT hR hRTr hfm hf 0
  simp only [sub_zero] at h ⊢
  simpa only [euclideanNorm_sq] using h

/-- The Gaussian energy of an element of the set of `smoothingDefect` is at most `1`. -/
private theorem integral_heatKernel_mul_euclideanSq_grad_le_one {z : Vec d} {R : ℝ}
    (w : HarmonicA1 a)
    (hw : Real.sqrt (∫ x, heatKernel z R x * euclideanNorm (w.grad x) ^ 2) ≤ 1) :
    ∫ x, heatKernel z R x * euclideanSq (w.grad x) ≤ 1 := by
  have h0 : 0 ≤ ∫ x, heatKernel z R x * euclideanNorm (w.grad x) ^ 2 :=
    integral_nonneg fun x => mul_nonneg (heatKernel_nonneg z R x) (sq_nonneg _)
  have h1 : ∫ x, heatKernel z R x * euclideanNorm (w.grad x) ^ 2 ≤ 1 := by
    have hs := Real.sq_sqrt h0
    nlinarith [Real.sqrt_nonneg (∫ x, heatKernel z R x * euclideanNorm (w.grad x) ^ 2)]
  simpa only [euclideanNorm_sq] using h1

/-- **Step 0**: the set of `smoothingDefect` is nonempty: it contains the value at the zero
element of `A₁`. -/
theorem smoothingDefect_set_nonempty (a : CoefficientField d Λ) (z : Vec d) (R r : ℝ) :
    {e : ℝ | ∃ w : HarmonicA1 a,
      Integrable (fun x => heatKernel z R x * euclideanNorm (w.grad x) ^ 2) ∧
      Real.sqrt (∫ x, heatKernel z R x * euclideanNorm (w.grad x) ^ 2) ≤ 1 ∧
      e = sInf (Set.range fun ξ : Vec d =>
        ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
          euclideanNorm ((∫ x, heatKernel y r x • w.grad x) - ξ) ^ 2)}.Nonempty := by
  have h0 : ∀ x : Vec d, heatKernel z R x * euclideanNorm ((zeroHarmonicA1 a).grad x) ^ 2 = 0 :=
    fun x => by simp [zeroHarmonicA1, euclideanNorm, euclideanSq, dot]
  refine ⟨_, zeroHarmonicA1 a, ?_, ?_, rfl⟩
  · simp only [h0]
    exact integrable_zero _ _ _
  · simp only [h0, integral_zero, Real.sqrt_zero, zero_le_one]

/-- **Step 0**: the set of `smoothingDefect` is bounded above by `1`, for `0 < r < R`. -/
theorem bddAbove_smoothingDefect_set (a : CoefficientField d Λ) (z : Vec d) {R r : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    BddAbove {e : ℝ | ∃ w : HarmonicA1 a,
      Integrable (fun x => heatKernel z R x * euclideanNorm (w.grad x) ^ 2) ∧
      Real.sqrt (∫ x, heatKernel z R x * euclideanNorm (w.grad x) ^ 2) ≤ 1 ∧
      e = sInf (Set.range fun ξ : Vec d =>
        ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
          euclideanNorm ((∫ x, heatKernel y r x • w.grad x) - ξ) ^ 2)} := by
  refine ⟨1, ?_⟩
  rintro _ ⟨w, hi, hw, rfl⟩
  have hi' : Integrable fun x => heatKernel z R x * euclideanSq (w.grad x) := by
    simpa only [euclideanNorm_sq] using hi
  exact (sInf_smoothed_defect_le z hr hrR (aestronglyMeasurable_grad_defect w) hi').trans
    (integral_heatKernel_mul_euclideanSq_grad_le_one w hw)

/-- **Step 0, `0 ≤ X`**: `smoothingDefect` is nonnegative. -/
theorem smoothingDefect_nonneg (a : CoefficientField d Λ) (z : Vec d) (R r : ℝ) :
    0 ≤ smoothingDefect a z R r := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨w, -, -, rfl⟩
  exact sInf_smoothed_defect_nonneg z _ r w.grad

/-- **Step 0, `X ≤ 1`**: `smoothingDefect` is at most `1`, for `0 < r < R`. -/
theorem smoothingDefect_le_one (a : CoefficientField d Λ) (z : Vec d) {R r : ℝ} (hr : 0 < r)
    (hrR : r < R) : smoothingDefect a z R r ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨w, hi, hw, rfl⟩
  have hi' : Integrable fun x => heatKernel z R x * euclideanSq (w.grad x) := by
    simpa only [euclideanNorm_sq] using hi
  exact (sInf_smoothed_defect_le z hr hrR (aestronglyMeasurable_grad_defect w) hi').trans
    (integral_heatKernel_mul_euclideanSq_grad_le_one w hw)

/-- The bound for one `w ∈ A₁(Φ_{z,R})`: `inf_ξ ‖∇w ∗ Φ_r - ξ‖²_{L²(Φ_{z,T})} ≤ X`, for
`0 < r < R` and `T = √(R² - r²)`. The Gaussian energy of `w` is finite by
`HarmonicA1.integrable_heatKernel_mul_euclideanSq_grad`. -/
theorem sInf_le_smoothingDefect (hΛ : 1 ≤ Λ) (z : Vec d) {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (w : HarmonicA1 a)
    (hw : Real.sqrt (∫ x, heatKernel z R x * euclideanNorm (w.grad x) ^ 2) ≤ 1) :
    sInf (Set.range fun ξ : Vec d =>
      ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
        euclideanNorm ((∫ x, heatKernel y r x • w.grad x) - ξ) ^ 2) ≤
      smoothingDefect a z R r := by
  have hi : Integrable fun x => heatKernel z R x * euclideanNorm (w.grad x) ^ 2 := by
    simpa only [euclideanNorm_sq] using
      w.integrable_heatKernel_mul_euclideanSq_grad hΛ z (hr.trans hrR)
  exact le_csSup (bddAbove_smoothingDefect_set a z hr hrR) ⟨w, hi, hw, rfl⟩

/-- Cauchy–Schwarz: `|Σⱼ qⱼ hⱼ|² ≤ |q|² Σⱼ |hⱼ|²`. -/
private theorem euclideanSq_sum_smul_le_euclideanSq_mul (q : Vec d) (h : Fin d → Vec d) :
    euclideanSq (∑ j, q j • h j) ≤ euclideanSq q * ∑ j, euclideanSq (h j) := by
  simp only [euclideanSq, dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm (f := fun j i => h j i * h j i), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ q (fun j => h j i)
  simpa only [sq] using hcs

/-- **Step 1, (4.48)**, on the event of (4.27) at `(z, R)`: if (4.10) holds at `Φ_{z,R}` with
error `ε ≤ 1/(4Λ)`, `A₁` and the mask `Φ_{z,R}` are as in Lemma 4.4, and `v j` is a maximizer
`v(·, Φ_{z,R}, 0, eⱼ)`, then for `0 < r < R` and `T = √(R² - r²)`,
`X ≤ 2Λ² Σⱼ inf_ξ ‖∇v(·, Φ_{z,R}, 0, eⱼ) ∗ Φ_r - ξ‖²_{L²(Φ_{z,T})}`. -/
theorem smoothingDefect_le_sum_maximizers {P : Measure (CoefficientField d Λ)}
    {S : HomogenizationData P} {z : Vec d} {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hS : J1Structure S a) (hΨ : J1Mask S a (heatKernel z R))
    (hA : HomogenizedMatrixBounds S.homogenized Λ) (hΛ : 1 ≤ Λ) {ε : ℝ} (hε : ε ≤ 1 / (4 * Λ))
    (hJ : ∀ p q : Vec d, |J1Heat a z R p q - homogenizedJ1 S.homogenized p q| ≤
      ε * (euclideanNorm p ^ 2 + euclideanNorm q ^ 2))
    {v : Fin d → HarmonicA1 a}
    (hv : ∀ j, IsJ1Maximizer a (heatKernel z R) 0 (unitVector j) (v j)) :
    smoothingDefect a z R r ≤ 2 * Λ ^ 2 * ∑ j, sInf (Set.range fun ξ : Vec d =>
      ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
        euclideanNorm ((∫ x, heatKernel y r x • (v j).grad x) - ξ) ^ 2) := by
  obtain ⟨hT, hR, hRTr⟩ := sqrt_sub_sq_data hr hrR
  set T := Real.sqrt (R ^ 2 - r ^ 2) with hTdef
  set B : Fin d → ℝ := fun j => sInf (Set.range fun ξ : Vec d =>
      ∫ y, heatKernel z T y *
        euclideanNorm ((∫ x, heatKernel y r x • (v j).grad x) - ξ) ^ 2) with hBdef
  have hB0 : ∀ j, 0 ≤ B j := fun j => sInf_smoothed_defect_nonneg z T r (v j).grad
  have hsum0 : 0 ≤ ∑ j, B j := Finset.sum_nonneg fun j _ => hB0 j
  refine Real.sSup_le ?_ (mul_nonneg (by positivity) hsum0)
  rintro _ ⟨w, -, hw, rfl⟩
  obtain ⟨q, hq, ⟨u, hu⟩, hall⟩ := exists_isJ1Maximizer_grad_eq_heatKernel hS hΨ hA hΛ hε hJ w hw
  -- `|q|² ≤ 2Λ²`
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hq2 : euclideanSq q ≤ 2 * Λ ^ 2 := by
    rw [← euclideanNorm_sq]
    have h := pow_le_pow_left₀ (euclideanNorm_nonneg q) hq 2
    rwa [mul_pow, Real.sq_sqrt two_pos.le] at h
  -- the Gaussian averages of the gradients of the maximizers are integrable
  have hgrad : ∀ j (y : Vec d), Integrable fun x => heatKernel y r x • (v j).grad x := fun j y =>
    integrable_heatKernel_smul_of_euclideanSq y hr (aestronglyMeasurable_grad_defect (v j))
      ((v j).integrable_heatKernel_mul_euclideanSq_grad hΛ y hr)
  -- linearity: `∇w ∗ Φ_r = Σⱼ qⱼ ∇vⱼ ∗ Φ_r`
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), w.grad x = ∑ j, q j • (v j).grad x := by
    filter_upwards [hall u hu, hu.grad_ae_eq_sum hS hΨ hv] with x h1 h2
    rw [h1, h2]
  have hsm : ∀ y : Vec d, (∫ x, heatKernel y r x • w.grad x) =
      ∑ j, q j • ∫ x, heatKernel y r x • (v j).grad x := by
    intro y
    have hfun : (fun x => heatKernel y r x • w.grad x) =ᵐ[volume]
        fun x => ∑ j, q j • (heatKernel y r x • (v j).grad x) := by
      filter_upwards [hae] with x hx
      rw [hx, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    rw [integral_congr_ae hfun, integral_finsetSum
      (f := fun j x => q j • (heatKernel y r x • (v j).grad x)) _
      fun j _ => (hgrad j y).smul (q j)]
    exact Finset.sum_congr rfl fun j _ => integral_smul (q j) _
  -- the smoothed integrands of the maximizers are integrable
  have hsmooth : ∀ j (ξ : Vec d), Integrable fun y => heatKernel z T y *
      euclideanSq ((∫ x, heatKernel y r x • (v j).grad x) - ξ) := fun j ξ =>
    integrable_heatKernel_mul_euclideanSq_smoothed_sub z hr hT hR hRTr
      (aestronglyMeasurable_grad_defect (v j))
      ((v j).integrable_heatKernel_mul_euclideanSq_grad hΛ z hR) ξ
  -- the bound for every choice of constants `ξⱼ`
  have hkey : ∀ ξs : Fin d → Vec d,
      sInf (Set.range fun ξ : Vec d => ∫ y, heatKernel z T y *
        euclideanNorm ((∫ x, heatKernel y r x • w.grad x) - ξ) ^ 2) ≤
      euclideanSq q * ∑ j, ∫ y, heatKernel z T y *
        euclideanNorm ((∫ x, heatKernel y r x • (v j).grad x) - ξs j) ^ 2 := by
    intro ξs
    refine (csInf_le (bddBelow_smoothed_defect z T r w.grad) ⟨∑ j, q j • ξs j, rfl⟩).trans ?_
    simp only [euclideanNorm_sq, hsm]
    rw [← integral_finsetSum _ fun j _ => hsmooth j (ξs j), ← integral_const_mul]
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun y => mul_nonneg (heatKernel_nonneg z T y)
        (euclideanSq_nonneg _))
      ((integrable_finsetSum _ fun j _ => hsmooth j (ξs j)).const_mul _)
      (Filter.Eventually.of_forall fun y => ?_)
    have hdiff : (∑ j, q j • ∫ x, heatKernel y r x • (v j).grad x) - ∑ j, q j • ξs j =
        ∑ j, q j • ((∫ x, heatKernel y r x • (v j).grad x) - ξs j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => (smul_sub _ _ _).symm
    have hcs := mul_le_mul_of_nonneg_left
      (euclideanSq_sum_smul_le_euclideanSq_mul q
        fun j => (∫ x, heatKernel y r x • (v j).grad x) - ξs j)
      (heatKernel_nonneg z T y)
    simp only [hdiff, Finset.mul_sum] at hcs ⊢
    calc heatKernel z T y * euclideanSq
          (∑ j, q j • ((∫ x, heatKernel y r x • (v j).grad x) - ξs j))
        ≤ ∑ j, heatKernel z T y * (euclideanSq q *
            euclideanSq ((∫ x, heatKernel y r x • (v j).grad x) - ξs j)) := hcs
      _ = ∑ j, euclideanSq q * (heatKernel z T y *
            euclideanSq ((∫ x, heatKernel y r x • (v j).grad x) - ξs j)) :=
          Finset.sum_congr rfl fun j _ => by ring
  -- near-minimizers `ξⱼ`
  have hinf : sInf (Set.range fun ξ : Vec d => ∫ y, heatKernel z T y *
        euclideanNorm ((∫ x, heatKernel y r x • w.grad x) - ξ) ^ 2) ≤
      euclideanSq q * ∑ j, B j := by
    have hq0 : 0 ≤ euclideanSq q := euclideanSq_nonneg q
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set η := δ / (euclideanSq q * d + 1) with hη
    have hη0 : 0 < η := div_pos hδ (by positivity)
    have hex : ∀ j, ∃ ξ : Vec d, ∫ y, heatKernel z T y *
        euclideanNorm ((∫ x, heatKernel y r x • (v j).grad x) - ξ) ^ 2 < B j + η := by
      intro j
      obtain ⟨_, ⟨ξ, rfl⟩, h⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
        (lt_add_of_pos_right (B j) hη0)
      exact ⟨ξ, h⟩
    choose ξs hξs using hex
    have hsumle : ∑ j, ∫ y, heatKernel z T y *
        euclideanNorm ((∫ x, heatKernel y r x • (v j).grad x) - ξs j) ^ 2 ≤
        ∑ j, B j + d * η := by
      refine (Finset.sum_le_sum fun j _ => (hξs j).le).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have h1 : euclideanSq q * d / (euclideanSq q * d + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith)
    have h2 : euclideanSq q * (d * η) = δ * (euclideanSq q * d / (euclideanSq q * d + 1)) := by
      rw [hη]
      ring
    have h3 : euclideanSq q * (d * η) ≤ δ := by
      rw [h2]
      exact mul_le_of_le_one_right hδ.le h1
    calc _ ≤ euclideanSq q * ∑ j, ∫ y, heatKernel z T y *
          euclideanNorm ((∫ x, heatKernel y r x • (v j).grad x) - ξs j) ^ 2 := hkey ξs
      _ ≤ euclideanSq q * (∑ j, B j + d * η) := mul_le_mul_of_nonneg_left hsumle hq0
      _ ≤ euclideanSq q * ∑ j, B j + δ := by rw [mul_add]; linarith
  exact hinf.trans (mul_le_mul_of_nonneg_right hq2 hsum0)

end Defect

end QSH
