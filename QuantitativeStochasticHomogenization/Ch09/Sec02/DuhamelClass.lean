import QuantitativeStochasticHomogenization.Ch09.Sec02.DuhamelPairing
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919QBounds
import QuantitativeStochasticHomogenization.Ch08.Sec02.Expansion
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Dimension

/-!
# The Duhamel identity b20: the two-scale class as test functions (piece D2 of card c80p)

Filled gap: the proof of the Duhamel identity for the two-scale class, named input b20
(`duhamelTwoScale_statement`), behind (9.74) (AKM.txt 23340–23353) and (9.84) (AKM.txt
23676–23693), which the book states without proof.

Step R2 of the plan (tasks/c80.report.md, 'c80p plan'): a function `W(r, ·) = A(r, ·) +
∑_k B_k(r, ·) φ_k` of the two-scale class at a fixed time is a test function for the pairing R1
(`green_pairing_sub_eq_general`):

* `hasWeakGradient_twoScaleClass`: `∇W(r, ·) = twoScaleClassGrad … r` weakly in `ℝ^d` (product
  rule with a `C¹` factor, `HasWeakGradient.mul_contDiff_one`);
* `abs_twoScaleClass_le`, `euclideanNorm_twoScaleClassGrad_le`: `|W|, |∇W| ≤ M(1 + |z|)^N m(z)`
  with the majorant `m = 1 + ∑_k (|φ_k| + |∇φ_k|)` (`twoScaleMajorant`), from the growth bound;
* `integrable_gauss_mul_twoScaleMajorant_sq`: `∫ e^{-γ|z|²} ((1 + |z|)^N m)² < ∞` for every
  `γ > 0`, when `φ_k, ∇φ_k` have Gaussian-weighted `L²` bounds;
* `integrable_gauss_mul_sq_of_expWeight`, `integrable_gauss_mul_grad_sq_of_heatWeight`: these
  bounds for the corrector, from `∫ e^{-|z|} φ_k² < ∞` (`corrector_ae_expWeight`) and
  `∫ Φ(s, z)|e_k + ∇φ_k|² < ∞` (`corrector_ae_gaussWeight_grad`);
* `memLp_ball_of_gauss`, `memLp_ball_vec_of_gauss`: local `L²` from the Gaussian-weighted bounds.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace Duhamel

open CorrectorRepresentation

variable {d : ℕ}

/-! ## Elementary bounds -/

private theorem euclideanNorm_smul_cr (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  have h : euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [euclideanNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclideanNorm]

private theorem euclideanNorm_sum_le_cr {ι : Type*} (s : Finset ι) (v : ι → Vec d) :
    euclideanNorm (∑ k ∈ s, v k) ≤ ∑ k ∈ s, euclideanNorm (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [euclideanNorm, euclideanSq, dot]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (euclideanNorm_add_le_add _ _).trans (by linarith)

/-- The Gaussian `e^{-γ|z|²}` is integrable. -/
theorem integrable_gauss {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun z : Vec d => Real.exp (-γ * euclideanSq z)) :=
  (integrable_exp_neg_euclideanSq_div_gt (d := d) (inv_pos.2 hγ)).congr
    (Eventually.of_forall fun z => by
      show Real.exp (-euclideanSq z / γ⁻¹) = Real.exp (-γ * euclideanSq z)
      rw [div_inv_eq_mul]
      congr 1
      ring)

/-- **Absorbing a polynomial factor**: if `∫ e^{-γ|z|²} f² < ∞` for every `γ > 0`, then also
`∫ e^{-γ|z|²} ((1 + |z|)^N f)² < ∞`. -/
theorem integrable_gauss_mul_poly_sq {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfw : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) * f z ^ 2))
    (N : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun z => Real.exp (-γ * euclideanSq z) *
      ((1 + euclideanNorm z) ^ N * f z) ^ 2) := by
  have hγ2 : 0 < γ / 2 := by positivity
  set C : ℝ := Real.exp (((2 * N : ℕ) : ℝ) ^ 2 / (4 * (γ / 2))) with hC
  refine ((hfw (γ / 2) hγ2).const_mul C).mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((Real.continuous_exp.comp (continuous_const.mul
      continuous_euclideanSq)).aestronglyMeasurable).mul
        (((((continuous_const.add euclideanNorm_continuous).pow N).aestronglyMeasurable).mul
          hf).pow 2)
  have hn := zero_le_euclideanNorm z
  have hS : euclideanSq z = euclideanNorm z ^ 2 := (sq_euclideanNorm z).symm
  have hP := Lemma919.pow_mul_exp_neg_sq_le (2 * N) hγ2 hn
  have e : Real.exp (-γ * euclideanSq z) * ((1 + euclideanNorm z) ^ N * f z) ^ 2 =
      ((1 + euclideanNorm z) ^ (2 * N) * Real.exp (-(γ / 2) * euclideanNorm z ^ 2)) *
        (Real.exp (-(γ / 2) * euclideanSq z) * f z ^ 2) := by
    rw [hS]
    have : Real.exp (-γ * euclideanNorm z ^ 2) = Real.exp (-(γ / 2) * euclideanNorm z ^ 2) *
        Real.exp (-(γ / 2) * euclideanNorm z ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), e]
  exact mul_le_mul_of_nonneg_right (by simpa [hC] using hP)
    (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))

/-! ## The majorant of the class -/

/-- **The majorant** `m = 1 + ∑_k (|φ_k| + |∇φ_k|)`. -/
def twoScaleMajorant (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d) (z : Vec d) : ℝ :=
  1 + ∑ k : Fin d, (|φ k z| + euclideanNorm (Dφ k z))

theorem one_le_twoScaleMajorant (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    (z : Vec d) : 1 ≤ twoScaleMajorant φ Dφ z := by
  unfold twoScaleMajorant
  have : 0 ≤ ∑ k : Fin d, (|φ k z| + euclideanNorm (Dφ k z)) :=
    Finset.sum_nonneg fun k _ => add_nonneg (abs_nonneg _) (zero_le_euclideanNorm _)
  linarith

theorem aestronglyMeasurable_twoScaleMajorant {φ : Fin d → Vec d → ℝ}
    {Dφ : Fin d → Vec d → Vec d} (hφm : ∀ k, AEStronglyMeasurable (φ k) volume)
    (hDm : ∀ k, AEStronglyMeasurable (Dφ k) volume) :
    AEStronglyMeasurable (twoScaleMajorant φ Dφ) volume := by
  unfold twoScaleMajorant
  exact aestronglyMeasurable_const.add (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
    (continuous_abs.comp_aestronglyMeasurable (hφm k)).add
      (euclideanNorm_continuous.comp_aestronglyMeasurable (hDm k)))

/-- `m² ≤ 2 + 4d ∑_k (φ_k² + |∇φ_k|²)`. -/
theorem twoScaleMajorant_sq_le (φ : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    (z : Vec d) : twoScaleMajorant φ Dφ z ^ 2 ≤
      2 + 4 * d * ∑ k : Fin d, (φ k z ^ 2 + euclideanSq (Dφ k z)) := by
  unfold twoScaleMajorant
  set S := ∑ k : Fin d, (|φ k z| + euclideanNorm (Dφ k z)) with hS
  have h1 : (1 + S) ^ 2 ≤ 2 + 2 * S ^ 2 := by nlinarith [sq_nonneg (S - 1)]
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun k => |φ k z| + euclideanNorm (Dφ k z))
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have h3 : ∀ k, (|φ k z| + euclideanNorm (Dφ k z)) ^ 2 ≤
      2 * (φ k z ^ 2 + euclideanSq (Dφ k z)) := fun k => by
    rw [← sq_abs (φ k z), ← sq_euclideanNorm]
    nlinarith [sq_nonneg (|φ k z| - euclideanNorm (Dφ k z))]
  have h4 : ∑ k : Fin d, (|φ k z| + euclideanNorm (Dφ k z)) ^ 2 ≤
      ∑ k : Fin d, 2 * (φ k z ^ 2 + euclideanSq (Dφ k z)) := Finset.sum_le_sum fun k _ => h3 k
  rw [← Finset.mul_sum] at h4
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h5 := mul_le_mul_of_nonneg_left h4 hd
  nlinarith

/-- **The Gaussian-weighted `L²` bound of the majorant**, with a polynomial factor. -/
theorem integrable_gauss_mul_twoScaleMajorant_sq {φ : Fin d → Vec d → ℝ}
    {Dφ : Fin d → Vec d → Vec d} (hφm : ∀ k, AEStronglyMeasurable (φ k) volume)
    (hDm : ∀ k, AEStronglyMeasurable (Dφ k) volume)
    (hφw : ∀ k, ∀ γ : ℝ, 0 < γ →
      Integrable (fun z => Real.exp (-γ * euclideanSq z) * φ k z ^ 2))
    (hDw : ∀ k, ∀ γ : ℝ, 0 < γ →
      Integrable (fun z => Real.exp (-γ * euclideanSq z) * euclideanSq (Dφ k z)))
    (N : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun z => Real.exp (-γ * euclideanSq z) *
      ((1 + euclideanNorm z) ^ N * twoScaleMajorant φ Dφ z) ^ 2) := by
  have hmw : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) *
      twoScaleMajorant φ Dφ z ^ 2) := by
    intro γ hγ
    have hsum : Integrable (fun z => Real.exp (-γ * euclideanSq z) * 2 +
        4 * d * ∑ k : Fin d, (Real.exp (-γ * euclideanSq z) * φ k z ^ 2 +
          Real.exp (-γ * euclideanSq z) * euclideanSq (Dφ k z))) :=
      ((integrable_gauss hγ).mul_const 2).add ((integrable_finsetSum _ fun k _ =>
        (hφw k γ hγ).add (hDw k γ hγ)).const_mul _)
    refine hsum.mono' (((Real.continuous_exp.comp (continuous_const.mul
      continuous_euclideanSq)).aestronglyMeasurable).mul
        ((aestronglyMeasurable_twoScaleMajorant hφm hDm).pow 2))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have h := mul_le_mul_of_nonneg_left (twoScaleMajorant_sq_le φ Dφ z)
      (Real.exp_pos (-γ * euclideanSq z)).le
    have e : Real.exp (-γ * euclideanSq z) *
        ∑ k : Fin d, (φ k z ^ 2 + euclideanSq (Dφ k z)) =
        ∑ k : Fin d, (Real.exp (-γ * euclideanSq z) * φ k z ^ 2 +
          Real.exp (-γ * euclideanSq z) * euclideanSq (Dφ k z)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : Real.exp (-γ * euclideanSq z) *
        (2 + 4 * d * ∑ k : Fin d, (φ k z ^ 2 + euclideanSq (Dφ k z))) =
        Real.exp (-γ * euclideanSq z) * 2 + 4 * d * (Real.exp (-γ * euclideanSq z) *
          ∑ k : Fin d, (φ k z ^ 2 + euclideanSq (Dφ k z))) := by ring
    rw [e2, e] at h
    exact h
  exact integrable_gauss_mul_poly_sq (aestronglyMeasurable_twoScaleMajorant hφm hDm) hmw N hγ

/-! ## Pointwise bounds of the class -/

/-- `|W(r, z)| ≤ M(1 + |z|)^N m(z)`. -/
theorem abs_twoScaleClass_le {A : ℝ → Vec d → ℝ} {B : Fin d → ℝ → Vec d → ℝ}
    {φ : Fin d → Vec d → ℝ} (Dφ : Fin d → Vec d → Vec d) {r M : ℝ} {N : ℕ} {z : Vec d}
    (hA : |A r z| ≤ M * (1 + euclideanNorm z) ^ N)
    (hB : ∀ k, |B k r z| ≤ M * (1 + euclideanNorm z) ^ N) :
    |twoScaleClass A B φ r z| ≤ M * (1 + euclideanNorm z) ^ N * twoScaleMajorant φ Dφ z := by
  set P := M * (1 + euclideanNorm z) ^ N with hP
  have hP0 : 0 ≤ P := (abs_nonneg _).trans hA
  unfold twoScaleClass twoScaleMajorant
  have hs : |∑ k : Fin d, B k r z * φ k z| ≤ ∑ k : Fin d, P * (|φ k z| + euclideanNorm (Dφ k z)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hB k) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_euclideanNorm _)) hP0))
  rw [← Finset.mul_sum] at hs
  calc |A r z + ∑ k : Fin d, B k r z * φ k z|
      ≤ |A r z| + |∑ k : Fin d, B k r z * φ k z| := abs_add_le _ _
    _ ≤ P + P * ∑ k : Fin d, (|φ k z| + euclideanNorm (Dφ k z)) := add_le_add hA hs
    _ = P * (1 + ∑ k : Fin d, (|φ k z| + euclideanNorm (Dφ k z))) := by ring

/-- `|∇W(r, z)| ≤ M(1 + |z|)^N m(z)`. -/
theorem euclideanNorm_twoScaleClassGrad_le {A : ℝ → Vec d → ℝ} {B : Fin d → ℝ → Vec d → ℝ}
    {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d} {r M : ℝ} {N : ℕ} {z : Vec d}
    (hA : euclideanNorm (gradient (A r) z) ≤ M * (1 + euclideanNorm z) ^ N)
    (hB : ∀ k, |B k r z| + euclideanNorm (gradient (B k r) z) ≤ M * (1 + euclideanNorm z) ^ N) :
    euclideanNorm (twoScaleClassGrad A B φ Dφ r z) ≤
      M * (1 + euclideanNorm z) ^ N * twoScaleMajorant φ Dφ z := by
  set P := M * (1 + euclideanNorm z) ^ N with hP
  have hP0 : 0 ≤ P := (zero_le_euclideanNorm _).trans hA
  unfold twoScaleClassGrad twoScaleMajorant
  have hk : ∀ k, euclideanNorm (φ k z • gradient (B k r) z + B k r z • Dφ k z) ≤
      P * (|φ k z| + euclideanNorm (Dφ k z)) := by
    intro k
    have hb := hB k
    have h1 := zero_le_euclideanNorm (gradient (B k r) z)
    have h2 := zero_le_euclideanNorm (Dφ k z)
    have h3 := abs_nonneg (B k r z)
    have h4 := abs_nonneg (φ k z)
    refine (euclideanNorm_add_le_add _ _).trans ?_
    rw [euclideanNorm_smul_cr, euclideanNorm_smul_cr]
    nlinarith
  have hs := (euclideanNorm_sum_le_cr Finset.univ fun k =>
    φ k z • gradient (B k r) z + B k r z • Dφ k z).trans (Finset.sum_le_sum fun k _ => hk k)
  rw [← Finset.mul_sum] at hs
  calc euclideanNorm (gradient (A r) z +
        ∑ k : Fin d, (φ k z • gradient (B k r) z + B k r z • Dφ k z))
      ≤ euclideanNorm (gradient (A r) z) +
        euclideanNorm (∑ k : Fin d, (φ k z • gradient (B k r) z + B k r z • Dφ k z)) :=
        euclideanNorm_add_le_add _ _
    _ ≤ P + P * ∑ k : Fin d, (|φ k z| + euclideanNorm (Dφ k z)) := add_le_add hA hs
    _ = P * (1 + ∑ k : Fin d, (|φ k z| + euclideanNorm (Dφ k z))) := by ring

/-! ## The weak gradient -/

/-- **The weak gradient of `W(r, ·)`**: for `A(r, ·), B_k(r, ·) ∈ C¹` and `∇φ_k = Dφ_k` weakly,
`∇W(r, ·) = ∇A + ∑_k (φ_k ∇B_k + B_k ∇φ_k)` weakly in `ℝ^d`. -/
theorem hasWeakGradient_twoScaleClass {A : ℝ → Vec d → ℝ} {B : Fin d → ℝ → Vec d → ℝ}
    {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d}
    (hφ : ∀ k, HasWeakGradient univ (φ k) (Dφ k)) {r : ℝ} (hA : ContDiff ℝ 1 (A r))
    (hB : ∀ k, ContDiff ℝ 1 (B k r)) :
    HasWeakGradient univ (twoScaleClass A B φ r) (twoScaleClassGrad A B φ Dφ r) := by
  have h1 : HasWeakGradient univ (fun _ : Vec d => (1 : ℝ)) (fun _ => 0) := by
    have h := hasWeakGradient_of_contDiff (U := univ) (H := fun _ : Vec d => (1 : ℝ))
      contDiff_const
    have e : gradient (fun _ : Vec d => (1 : ℝ)) = fun _ => 0 := by
      funext z
      funext i
      simp [gradient, coordinateDerivative]
    rwa [e] at h
  have hA' : HasWeakGradient univ (A r) (gradient (A r)) := by
    have h := h1.mul_contDiff_one hA
    simp only [mul_one, smul_zero, one_smul, zero_add] at h
    exact h
  have hBk : ∀ k ∈ (Finset.univ : Finset (Fin d)), HasWeakGradient univ
      (fun z => B k r z * φ k z) (fun z => φ k z • gradient (B k r) z + B k r z • Dφ k z) :=
    fun k _ => by
      have h := (hφ k).mul_contDiff_one (hB k)
      simpa only [add_comm] using h
  have hsum := hasWeakGradient_finset_sum_const_mul (U := univ) Finset.univ (fun _ => (1 : ℝ))
    hBk
  simp only [one_mul, one_smul] at hsum
  exact hasWeakGradient_add hA' hsum

/-! ## The corrector -/

/-- From `∫ e^{-|z|} f² < ∞` to `∫ e^{-γ|z|²} f² < ∞` for every `γ > 0`
(`e^{-γ|z|²} ≤ e^{1/(4γ)} e^{-|z|}`). -/
theorem integrable_gauss_mul_sq_of_expWeight {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume)
    (hfw : ∫⁻ z, ENNReal.ofReal (Real.exp (-euclideanNorm z) * f z ^ 2) < ⊤)
    {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun z => Real.exp (-γ * euclideanSq z) * f z ^ 2) := by
  have hc1 : Continuous (fun z : Vec d => Real.exp (-euclideanNorm z)) :=
    Real.continuous_exp.comp euclideanNorm_continuous.neg
  have hI := integrable_of_lintegral_ofReal
    (f := fun z => Real.exp (-euclideanNorm z) * f z ^ 2) (hc1.aestronglyMeasurable.mul (hf.pow 2))
    (fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hfw
  refine (hI.const_mul (Real.exp (1 / (4 * γ)))).mono'
    (((Real.continuous_exp.comp (continuous_const.mul continuous_euclideanSq)).aestronglyMeasurable
      ).mul (hf.pow 2)) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)),
    ← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
  rw [← sq_euclideanNorm]
  have hn := zero_le_euclideanNorm z
  have h : euclideanNorm z ≤ γ * euclideanNorm z ^ 2 + 1 / (4 * γ) := by
    have h5 : 0 ≤ (2 * γ * euclideanNorm z - 1) ^ 2 / (4 * γ) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have e : (2 * γ * euclideanNorm z - 1) ^ 2 / (4 * γ) =
        γ * euclideanNorm z ^ 2 - euclideanNorm z + 1 / (4 * γ) := by
      field_simp
      ring
    linarith
  linarith

/-- From `∫ Φ(s, z)|e + g|² < ∞` for every `s > 0` to `∫ e^{-γ|z|²} |g|² < ∞` for every `γ > 0`
(`s = 1/(4γ)`, `|g|² ≤ 2|e + g|² + 2|e|²`). -/
theorem integrable_gauss_mul_grad_sq_of_heatWeight (e : Vec d) {g : Vec d → Vec d}
    (hg : AEStronglyMeasurable g volume)
    (hgw : ∀ s : ℝ, 0 < s → Integrable (fun z => euclideanHeatKernel s z * euclideanSq (e + g z)))
    {γ : ℝ} (hγ : 0 < γ) :
    Integrable (fun z => Real.exp (-γ * euclideanSq z) * euclideanSq (g z)) := by
  set s : ℝ := 1 / (4 * γ) with hs
  have hs0 : 0 < s := by positivity
  set c : ℝ := (4 * Real.pi * s) ^ ((d : ℝ) / 2) with hc
  have hk : ∀ z : Vec d, Real.exp (-γ * euclideanSq z) = c * euclideanHeatKernel s z := by
    intro z
    unfold euclideanHeatKernel
    rw [hc, ← mul_assoc, ← Real.rpow_add (by positivity)]
    have e1 : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
    rw [e1, Real.rpow_zero, one_mul]
    congr 1
    rw [hs]
    field_simp
  have hmaj : Integrable (fun z : Vec d =>
      2 * c * (euclideanHeatKernel s z * euclideanSq (e + g z)) +
      2 * euclideanSq e * Real.exp (-γ * euclideanSq z)) :=
    ((hgw s hs0).const_mul (2 * c)).add ((integrable_gauss hγ).const_mul _)
  refine hmaj.mono' (((Real.continuous_exp.comp (continuous_const.mul
    continuous_euclideanSq)).aestronglyMeasurable).mul
      (continuous_euclideanSq.comp_aestronglyMeasurable hg)) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (zero_le_euclideanSq _))]
  have hsq : euclideanSq (g z) ≤ 2 * euclideanSq (e + g z) + 2 * euclideanSq e := by
    have h := euclideanSq_sub_le_two_mul (g z) (-e) 0
    have hneg : euclideanSq (-e) = euclideanSq e := by simp [euclideanSq, dot]
    rw [sub_zero, sub_zero, sub_neg_eq_add, add_comm (g z) e, hneg] at h
    exact h
  have hE := (Real.exp_pos (-γ * euclideanSq z)).le
  calc Real.exp (-γ * euclideanSq z) * euclideanSq (g z)
      ≤ Real.exp (-γ * euclideanSq z) * (2 * euclideanSq (e + g z) + 2 * euclideanSq e) :=
        mul_le_mul_of_nonneg_left hsq hE
    _ = 2 * c * (euclideanHeatKernel s z * euclideanSq (e + g z)) +
          2 * euclideanSq e * Real.exp (-γ * euclideanSq z) := by
        rw [hk z]; ring

/-! ## Local `L²` -/

/-- `L²` on balls from the Gaussian-weighted bound. -/
theorem memLp_ball_of_gauss {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    (hfw : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) * f z ^ 2))
    (r : ℝ) : MemLp f 2 (volume.restrict (ball 0 r)) := by
  refine (memLp_two_iff_integrable_sq hf.restrict).2 ?_
  have hI := ((hfw 1 one_pos).const_mul (Real.exp (r ^ 2))).integrableOn (s := ball 0 r)
  refine hI.mono' (hf.restrict.pow 2)
    (ae_restrict_of_forall_mem (measurableSet_ball 0 r) fun z hz => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_assoc, ← Real.exp_add]
  refine le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_exp (by
    have h1 : euclideanNorm (z - 0) < r := hz
    rw [sub_zero] at h1
    have h2 := zero_le_euclideanNorm z
    rw [← sq_euclideanNorm]
    nlinarith))

/-- Vector-valued `L²` on balls from the Gaussian-weighted bound. -/
theorem memLp_ball_vec_of_gauss {g : Vec d → Vec d} (hg : AEStronglyMeasurable g volume)
    (hgw : ∀ γ : ℝ, 0 < γ →
      Integrable (fun z => Real.exp (-γ * euclideanSq z) * euclideanSq (g z)))
    (r : ℝ) : MemLp g 2 (volume.restrict (ball 0 r)) := by
  refine memLp_pi_iff.2 fun i =>
    memLp_ball_of_gauss ((continuous_apply i).comp_aestronglyMeasurable hg) (fun γ hγ => ?_) r
  refine (hgw γ hγ).mono' (((Real.continuous_exp.comp (continuous_const.mul
    continuous_euclideanSq)).aestronglyMeasurable).mul
      (((continuous_apply i).comp_aestronglyMeasurable hg).pow 2))
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have h := abs_apply_le_euclideanNorm (g z) i
  rw [← sq_euclideanNorm, ← sq_abs (g z i)]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

end Duhamel

end QSH
