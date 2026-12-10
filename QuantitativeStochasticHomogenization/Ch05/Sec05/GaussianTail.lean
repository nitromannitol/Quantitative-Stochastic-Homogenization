import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Duality
import QuantitativeStochasticHomogenization.Ch05.Sec02.ConstantCoefficientGreen
import QuantitativeStochasticHomogenization.AppD.HeatSemigroupDerivatives
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses

/-!
# Theorem 5.32: vector fields with Gaussian tails

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32 (AKM 15125-15137). The field `F_m = F - Φ_m ∫F` of (5.144) "is not
compactly supported. However, it has Gaussian tails, and therefore it is elementary to verify that
the arguments exposed above also apply to `F_m`".

Filled gap: (AKM 15134-15137) the class of fields with Gaussian tails. `HasGaussianTail F`: `F` is
smooth and every iterated coordinate derivative of every component of `F` is bounded by
`C e^{-|x|²/C}`. The class contains `C_c^∞` (`hasGaussianTail_of_hasCompactSupport`) and
`Φ_m v` (`hasGaussianTail_heatKernel_smul`), and is closed under sums, scalar multiples and
coordinate derivatives, so it contains `F_m`. Its fields and their derivatives are bounded and
integrable.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Gaussian decay of a function**: `g` is smooth and, for every word `l` of coordinate
directions, `|∂_{l₁} ⋯ ∂_{lₙ} g(x)| ≤ C e^{-|x|²/C}` for some `C > 0`. -/
def HasGaussianDecay (g : Vec d → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ l : List (Fin d), ∃ C : ℝ, 0 < C ∧ ∀ x : Vec d,
    |l.foldr coordinateDerivative g x| ≤ C * Real.exp (-euclideanSq x / C)

/-- **Gaussian tails** of a vector field: every component has Gaussian decay. -/
def HasGaussianTail (F : Vec d → Vec d) : Prop :=
  ∀ i : Fin d, HasGaussianDecay fun y => F y i

theorem euclideanSq_nonneg_gt (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem continuous_euclideanSq_gt : Continuous (euclideanSq : Vec d → ℝ) := by
  unfold euclideanSq dot
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)

/-- `e^{-|x|²/C}` increases with `C`. -/
theorem exp_neg_euclideanSq_div_mono {C C' : ℝ} (hC : 0 < C) (hCC' : C ≤ C') (x : Vec d) :
    Real.exp (-euclideanSq x / C) ≤ Real.exp (-euclideanSq x / C') := by
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (euclideanSq_nonneg_gt x) hC hCC'

/-- The Gaussian bounds increase with the constant. -/
theorem gaussianBound_mono {C C' : ℝ} (hC : 0 < C) (hCC' : C ≤ C') (x : Vec d) :
    C * Real.exp (-euclideanSq x / C) ≤ C' * Real.exp (-euclideanSq x / C') :=
  mul_le_mul hCC' (exp_neg_euclideanSq_div_mono hC hCC' x) (Real.exp_pos _).le (hC.le.trans hCC')

theorem gaussianBound_pos {C : ℝ} (hC : 0 < C) (x : Vec d) :
    0 < C * Real.exp (-euclideanSq x / C) :=
  mul_pos hC (Real.exp_pos _)

namespace HasGaussianDecay

variable {f g : Vec d → ℝ}

theorem contDiff (hf : HasGaussianDecay f) : ContDiff ℝ ∞ f := hf.1

theorem continuous (hf : HasGaussianDecay f) : Continuous f := hf.1.continuous

theorem exists_abs_le (hf : HasGaussianDecay f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Vec d, |f x| ≤ C * Real.exp (-euclideanSq x / C) := by
  obtain ⟨C, hC, h⟩ := hf.2 []
  exact ⟨C, hC, fun x => by simpa using h x⟩

theorem add (hf : HasGaussianDecay f) (hg : HasGaussianDecay g) :
    HasGaussianDecay fun x => f x + g x := by
  refine ⟨hf.1.add hg.1, fun l => ?_⟩
  obtain ⟨C₁, hC₁, h₁⟩ := hf.2 l
  obtain ⟨C₂, hC₂, h₂⟩ := hg.2 l
  refine ⟨C₁ + C₂, by positivity, fun x => ?_⟩
  rw [foldr_coordinateDerivative_add hf.1 hg.1]
  have e₁ := exp_neg_euclideanSq_div_mono hC₁ (by linarith : C₁ ≤ C₁ + C₂) x
  have e₂ := exp_neg_euclideanSq_div_mono hC₂ (by linarith : C₂ ≤ C₁ + C₂) x
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ C₁ * Real.exp (-euclideanSq x / C₁) + C₂ * Real.exp (-euclideanSq x / C₂) :=
        add_le_add (h₁ x) (h₂ x)
    _ ≤ C₁ * Real.exp (-euclideanSq x / (C₁ + C₂)) + C₂ * Real.exp (-euclideanSq x / (C₁ + C₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left e₁ hC₁.le) (mul_le_mul_of_nonneg_left e₂ hC₂.le)
    _ = _ := by ring

theorem const_mul (hf : HasGaussianDecay f) (c : ℝ) : HasGaussianDecay fun x => c * f x := by
  refine ⟨contDiff_const.mul hf.1, fun l => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 l
  refine ⟨(|c| + 1) * C, by positivity, fun x => ?_⟩
  rw [foldr_coordinateDerivative_const_mul hf.1, abs_mul]
  have e₁ := exp_neg_euclideanSq_div_mono hC (by nlinarith [abs_nonneg c] : C ≤ (|c| + 1) * C) x
  calc |c| * |l.foldr coordinateDerivative f x|
      ≤ (|c| + 1) * (C * Real.exp (-euclideanSq x / C)) :=
        mul_le_mul (by linarith) (h x) (abs_nonneg _) (by positivity)
    _ ≤ (|c| + 1) * (C * Real.exp (-euclideanSq x / ((|c| + 1) * C))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e₁ hC.le) (by positivity)
    _ = _ := by ring

/-- `∂_l (∂ₖ f) = ∂_{l ++ [k]} f`. -/
theorem coordinateDerivative (hf : HasGaussianDecay f) (k : Fin d) :
    HasGaussianDecay (coordinateDerivative k f) := by
  refine ⟨contDiff_coordinateDerivative hf.1 k, fun l => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 (l ++ [k])
  refine ⟨C, hC, fun x => ?_⟩
  simpa [List.foldr_append] using h x

theorem foldr (hf : HasGaussianDecay f) (l : List (Fin d)) :
    HasGaussianDecay (l.foldr QSH.coordinateDerivative f) := by
  induction l with
  | nil => exact hf
  | cons j l ih => exact ih.coordinateDerivative j

end HasGaussianDecay

namespace HasGaussianTail

variable {F G : Vec d → Vec d}

theorem contDiff (hF : HasGaussianTail F) : ContDiff ℝ ∞ F := contDiff_pi.2 fun i => (hF i).1

theorem continuous (hF : HasGaussianTail F) : Continuous F := hF.contDiff.continuous

theorem add (hF : HasGaussianTail F) (hG : HasGaussianTail G) : HasGaussianTail (F + G) :=
  fun i => (hF i).add (hG i)

theorem const_smul (hF : HasGaussianTail F) (c : ℝ) : HasGaussianTail (c • F) :=
  fun i => (hF i).const_mul c

theorem neg (hF : HasGaussianTail F) : HasGaussianTail (-F) := by
  simpa using hF.const_smul (-1)

theorem sub (hF : HasGaussianTail F) (hG : HasGaussianTail G) : HasGaussianTail (F - G) := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

theorem coordDerivField (hF : HasGaussianTail F) (k : Fin d) :
    HasGaussianTail (WhiteNoise.coordDerivField k F) :=
  fun i => (hF i).coordinateDerivative k

end HasGaussianTail

/-! ## Compactly supported fields -/

/-- **`C_c^∞ ⊆` Gaussian decay**: a bounded function vanishing outside `|x|² ≤ R` is below
`C e^{-|x|²/C}` once `C ≥ R` and `C e^{-1} ≥ sup|g|`. -/
theorem hasGaussianDecay_of_hasCompactSupport {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) : HasGaussianDecay g := by
  refine ⟨hg, fun l => ?_⟩
  obtain ⟨R, hR⟩ := (hgc.isCompact.image continuous_euclideanSq_gt).bddAbove
  obtain ⟨B, hB⟩ := (foldr_coordinateDerivative_contDiff hg l).continuous
      |>.bounded_above_of_compact_support
      (hgc.mono' ((subset_tsupport _).trans (tsupport_foldr_coordinateDerivative_subset _ l)))
  set C : ℝ := 1 + |R| + |B| * Real.exp 1 with hCdef
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun x => ?_⟩
  by_cases hx : l.foldr coordinateDerivative g x = 0
  · rw [hx, abs_zero]
    exact (gaussianBound_pos hC x).le
  · have hxs : x ∈ tsupport g :=
      tsupport_foldr_coordinateDerivative_subset _ l (subset_tsupport _ hx)
    have hxR : euclideanSq x ≤ C := (hR (Set.mem_image_of_mem _ hxs)).trans
      (by linarith [le_abs_self R, mul_nonneg (abs_nonneg B) (Real.exp_pos 1).le])
    have he : Real.exp (-1) ≤ Real.exp (-euclideanSq x / C) := by
      refine Real.exp_le_exp.2 ?_
      rw [neg_div, neg_le_neg_iff, div_le_one hC]
      exact hxR
    have h1 : |l.foldr coordinateDerivative g x| ≤ |B| :=
      ((Real.norm_eq_abs _).symm.le.trans (hB x)).trans (le_abs_self _)
    have h2 : |B| ≤ C * Real.exp (-1) := by
      have : |B| = |B| * Real.exp 1 * Real.exp (-1) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [this]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      linarith [abs_nonneg R]
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left he hC.le))

theorem hasGaussianTail_of_hasCompactSupport {F : Vec d → Vec d} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) : HasGaussianTail F := fun i =>
  hasGaussianDecay_of_hasCompactSupport (contDiff_pi.1 hF i)
    (WhiteNoise.hasCompactSupport_apply_of hFc i)

/-! ## The heat kernel -/

/-- `|∂ᵏ e^{-u²/2}| ≤ K e^{-u²/4}`: Hermite polynomial times `e^{-u²/2}`. -/
theorem exists_abs_iteratedDeriv_stdGaussian1_le_exp (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u, |iteratedDeriv k stdGaussian1 u| ≤ K * Real.exp (-(u ^ 2 / 4)) := by
  obtain ⟨K, hK, hb⟩ := abs_eval_le ((Polynomial.hermite k).map (algebraMap ℤ ℝ))
  refine ⟨2 * K, by positivity, fun u => ?_⟩
  rw [iteratedDeriv_stdGaussian1, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    stdGaussian1, abs_of_pos (Real.exp_pos _)]
  have h1 : (1 + Real.exp (u ^ 2 / 4)) * Real.exp (-(u ^ 2 / 2)) ≤
      2 * Real.exp (-(u ^ 2 / 4)) := by
    have e1 : Real.exp (-(u ^ 2 / 2)) ≤ Real.exp (-(u ^ 2 / 4)) :=
      Real.exp_le_exp.2 (by nlinarith [sq_nonneg u])
    have e2 : Real.exp (u ^ 2 / 4) * Real.exp (-(u ^ 2 / 2)) = Real.exp (-(u ^ 2 / 4)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    nlinarith
  calc _ ≤ K * (1 + Real.exp (u ^ 2 / 4)) * Real.exp (-(u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right (hb u) (Real.exp_pos _).le
    _ ≤ K * (2 * Real.exp (-(u ^ 2 / 4))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 hK
    _ = _ := by ring

theorem exists_abs_iteratedDeriv_heatKernel1_le_exp {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |iteratedDeriv k (heatKernel1 t) y| ≤
      C * Real.exp (-(y * y) / (8 * t)) := by
  obtain ⟨K, hK, hb⟩ := exists_abs_iteratedDeriv_stdGaussian1_le_exp k
  have hA : 0 ≤ (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) := by positivity
  have hB : 0 ≤ (Real.sqrt (2 * t))⁻¹ ^ k := by positivity
  refine ⟨(4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (Real.sqrt (2 * t))⁻¹ ^ k * K, by positivity,
    fun y => ?_⟩
  have he : ((Real.sqrt (2 * t))⁻¹ * y) ^ 2 / 4 = y * y / (8 * t) := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hD := hb ((Real.sqrt (2 * t))⁻¹ * y)
  rw [he, ← neg_div] at hD
  rw [iteratedDeriv_heatKernel1 ht, abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
  calc _ ≤ (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * ((Real.sqrt (2 * t))⁻¹ ^ k *
        (K * Real.exp (-(y * y) / (8 * t)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hB) hA
    _ = _ := by ring

theorem exists_abs_foldr_euclideanHeatKernel_le_exp {t : ℝ} (ht : 0 < t) (l : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |l.foldr coordinateDerivative (euclideanHeatKernel (d := d) t) x| ≤
      C * Real.exp (-euclideanSq x / (8 * t)) := by
  have hb := fun i : Fin d => exists_abs_iteratedDeriv_heatKernel1_le_exp ht (l.count i)
  choose C hC hCb using hb
  refine ⟨∏ i, C i, Finset.prod_nonneg fun i _ => hC i, fun x => ?_⟩
  rw [euclideanHeatKernel_eq_prodFun ht, foldr_coordinateDerivative_prodFun
    (fun _ => contDiff_heatKernel1 t), prodFun, Finset.abs_prod]
  have he : Real.exp (-euclideanSq x / (8 * t)) = ∏ i, Real.exp (-(x i * x i) / (8 * t)) := by
    rw [← Real.exp_sum]
    congr 1
    unfold euclideanSq dot
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [he, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hCb i (x i)

/-- **The heat kernel at time `t > 0` has Gaussian decay.** -/
theorem hasGaussianDecay_euclideanHeatKernel {t : ℝ} (ht : 0 < t) :
    HasGaussianDecay (euclideanHeatKernel (d := d) t) := by
  refine ⟨contDiff_euclideanHeatKernel t, fun l => ?_⟩
  obtain ⟨C, hC, hb⟩ := exists_abs_foldr_euclideanHeatKernel_le_exp (d := d) ht l
  set C' : ℝ := C + 1 + 8 * t with hC'def
  have hC' : 0 < C' := by positivity
  refine ⟨C', hC', fun x => (hb x).trans ?_⟩
  exact mul_le_mul (by linarith) (exp_neg_euclideanSq_div_mono (by positivity) (by linarith) x)
    (Real.exp_pos _).le hC'.le

/-- **`Φ_m v` has Gaussian tails.** -/
theorem hasGaussianTail_heatKernel_smul {m : ℝ} (hm : 0 < m) (v : Vec d) :
    HasGaussianTail fun x : Vec d => heatKernel (0 : Vec d) m x • v := by
  intro i
  have hfun : (fun y : Vec d => (heatKernel (0 : Vec d) m y • v) i) =
      fun y : Vec d => v i * euclideanHeatKernel (m ^ 2) y := by
    funext y
    simp only [heatKernel, sub_zero, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hfun]
  exact (hasGaussianDecay_euclideanHeatKernel (by positivity)).const_mul (v i)

/-! ## Integrability -/

theorem integrable_exp_neg_euclideanSq_div_gt {C : ℝ} (hC : 0 < C) :
    Integrable fun x : Vec d => Real.exp (-euclideanSq x / C) := by
  have h := (integrable_euclideanHeatKernel (d := d) (by positivity : 0 < C / 4)).const_mul
    ((4 * Real.pi * (C / 4)) ^ ((d : ℝ) / 2))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [euclideanHeatKernel]
  rw [← mul_assoc, ← Real.rpow_add (by positivity)]
  have : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
  rw [this, Real.rpow_zero, one_mul, show 4 * (C / 4) = C by ring]

/-- A continuous function below a Gaussian bound is integrable. -/
theorem integrable_of_abs_le_gaussianBound {g : Vec d → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : 0 < C) (hb : ∀ x, |g x| ≤ C * Real.exp (-euclideanSq x / C)) : Integrable g :=
  ((integrable_exp_neg_euclideanSq_div_gt (d := d) hC).const_mul C).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

theorem HasGaussianDecay.integrable {g : Vec d → ℝ} (hg : HasGaussianDecay g) :
    Integrable g := by
  obtain ⟨C, hC, hb⟩ := hg.exists_abs_le
  exact integrable_of_abs_le_gaussianBound hg.continuous hC hb

theorem HasGaussianTail.integrable_apply {F : Vec d → Vec d} (hF : HasGaussianTail F)
    (i : Fin d) : Integrable fun x => F x i :=
  (hF i).integrable

end QSH
