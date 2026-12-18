import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma72Center

/-!
# Summing the boundary layers for Proposition B.16

For the Laplacian with zero boundary trace, a one-sided shift estimates
the energy in the strip of width 2⁻ⁿr by a constant times 2⁻ⁿ. Outside
the strip the gradient is bounded by 2ⁿ times the local energy scale.
The resulting ratio 2^(q-3) gives the range needed in Lemma 7.2.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace QSH.Dirichlet

def stripSumConstant (q : ℝ) : ℝ :=
  1 + 2 ^ (q - 2) * (1 - 2 ^ (q - 3))⁻¹

theorem stripSumConstant_pos {q : ℝ} (hq : q < 3) : 0 < stripSumConstant q := by
  have ht : (2 : ℝ) ^ (q - 3) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have : 0 < 1 - (2 : ℝ) ^ (q - 3) := sub_pos.mpr ht
  unfold stripSumConstant
  positivity

/-- A dyadic collection of exceptional sets with decaying energy suffices.
They need not be nested, and the pointwise bound is required only a.e. -/
theorem strip_sum {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {q M : ℝ} (hq : 2 < q) (hq3 : q < 3) (hM : 0 < M)
    (hf : AEMeasurable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    {B : ℝ≥0∞} (hB : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) ≤ B)
    (E : ℕ → Set X) (hE : ∀ n, MeasurableSet (E n))
    (hstrip : ∀ n : ℕ, (∫⁻ x in E n, ENNReal.ofReal (f x ^ 2) ∂μ) ≤
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) * B)
    (hgrad : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∉ E n → f x < M * 2 ^ n) :
    (∫⁻ x, ENNReal.ofReal (f x ^ q) ∂μ) ≤
      ENNReal.ofReal (stripSumConstant q * M ^ (q - 2)) * B := by
  have hs : 0 < q - 2 := by linarith
  let F := fun x => ENNReal.ofReal (f x ^ 2)
  let W := fun n : ℕ => (M * 2 ^ (n+1)) ^ (q - 2)
  let H := fun (n : ℕ) x => ENNReal.ofReal (W n) * (E n).indicator F x
  have hF : AEMeasurable F μ := (hf.pow_const (2 : ℕ)).ennreal_ofReal
  have hH : ∀ n, AEMeasurable (H n) μ :=
    fun n => aemeasurable_const.mul (hF.indicator (hE n))
  have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal (f x ^ q) ≤
      ENNReal.ofReal (M ^ (q - 2)) * F x + ∑' n, H n x := by
    filter_upwards [hf0, ae_all_iff.2 hgrad] with x hx h
    have he : ENNReal.ofReal (f x ^ q) = ENNReal.ofReal (f x ^ (q - 2)) * F x := by
      dsimp [F]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx _), ← Real.rpow_two,
        ← Real.rpow_add_of_nonneg hx hs.le (by norm_num : (0 : ℝ) ≤ 2), sub_add_cancel]
    rw [he]
    by_cases hm : f x < M
    · exact le_add_right (mul_le_mul_left
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hx hm.le hs.le)) _)
    obtain ⟨n,hn,hnext⟩ := exists_nat_pow_near ((one_le_div hM).2 (le_of_not_gt hm)) one_lt_two
    have hmem : x ∈ E n := by
      by_contra hnot
      exact (not_lt.mpr ((le_div_iff₀ hM).1 hn))
        (by simpa only [mul_comm] using h n hnot)
    refine le_add_left ((le_trans ?_ (ENNReal.le_tsum (f := fun j => H j x) n)))
    dsimp only [H]
    rw [indicator_of_mem hmem]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hx
      (by simpa only [mul_comm] using ((div_lt_iff₀ hM).1 hnext).le) hs.le)) _
  let ρ := (2 : ℝ) ^ (q - 3)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hI (n : ℕ) : (∫⁻ x, H n x ∂μ) ≤
      ENNReal.ofReal (M ^ (q - 2) * 2 ^ (q - 2) * ρ ^ n) * B := by
    dsimp only [H]
    rw [lintegral_const_mul'' _ (hF.indicator (hE n)), lintegral_indicator (hE n)]
    refine (mul_le_mul_right (hstrip n) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by unfold W; positivity)]
    have he : W n * (2 : ℝ)⁻¹ ^ n = M ^ (q - 2) * 2 ^ (q - 2) * ρ ^ n := by
      have hr : ρ = (2 : ℝ) ^ (q - 2) * 2⁻¹ := by
        unfold ρ
        rw [show q - 3 = q - 2 - 1 by ring, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
          Real.rpow_one, div_eq_mul_inv]
      rw [hr, mul_pow, Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]
      unfold W
      rw [pow_succ, Real.mul_rpow hM.le (by positivity), Real.mul_rpow (by positivity)
        (by positivity)]
      ring
    rw [he]
  have hsum := (summable_geometric_of_lt_one hρ.le hρ1).mul_left (M ^ (q - 2) * 2 ^ (q - 2))
  refine (lintegral_mono_ae hpt).trans ?_
  have hprod : AEMeasurable (fun x => ENNReal.ofReal (M ^ (q - 2)) * F x) μ :=
    aemeasurable_const.mul hF
  rw [lintegral_add_left' hprod, lintegral_const_mul'' _ hF,
    lintegral_tsum hH]
  refine (add_le_add (mul_le_mul_right hB _) (ENNReal.tsum_le_tsum hI)).trans ?_
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum,
    tsum_mul_left, tsum_geometric_of_lt_one hρ.le hρ1, ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by have := sub_pos.mpr hρ1; positivity)]
  unfold stripSumConstant
  dsimp [ρ]
  exact le_of_eq (by congr 2; ring)

end QSH.Dirichlet
