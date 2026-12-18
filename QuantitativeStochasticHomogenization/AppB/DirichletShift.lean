import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity

/-!
# A one-sided shift estimate for the Laplacian on a Lipschitz graph

For Proposition B.16, test harmonicity with χ(x) (u(x) − u(x−v)).
The translated energy integrates to the original weighted energy by
translation invariance. Young's inequality keeps both remaining terms
local. A choice of v pointing into the graph forces the translated
gradient to vanish in a thin strip.
-/
open MeasureTheory Set Filter
noncomputable section
namespace QSH.Dirichlet
variable {d : ℕ}

def shiftTestGradient (u χ : Vec d → ℝ) (g Dχ : Vec d → Vec d)
    (v x : Vec d) : Vec d :=
  χ x • (g x - g (x - v)) + (u x - u (x - v)) • Dχ x

private theorem shift_identity (g w z : Vec d) (a b : ℝ) :
    a * euclideanSq (g - w) =
    a * euclideanSq w - a * euclideanSq g +
      2 * dot g (a • (g - w) + b • z) - 2 * b * dot g z := by
  simp only [euclideanSq, dot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem shift_remainder (g z : Vec d) {h K a : ℝ} (b : ℝ)
    (hh : 0 < h) (hz : euclideanNorm z ≤ K) (ha : a ≤ K * h) :
    a * euclideanSq g - 2 * b * dot g z ≤
      K * (2 * h * euclideanSq g + h⁻¹ * b^2) := by
  have hg : 0 ≤ euclideanSq g := euclideanSq_nonneg _
  have hg' : 0 ≤ euclideanNorm g := Real.sqrt_nonneg _
  have hK : 0 ≤ K := le_trans (Real.sqrt_nonneg _) hz
  have he : euclideanNorm g ^ 2 = euclideanSq g := Real.sq_sqrt hg
  have hy : 2 * |b| * euclideanNorm g ≤ h * euclideanSq g + h⁻¹ * b^2 := by
    rw [inv_mul_eq_div, add_comm (h * euclideanSq g), ← sub_le_iff_le_add, le_div_iff₀ hh]
    nlinarith [sq_nonneg (|b| - h * euclideanNorm g),
      show h^2 * euclideanNorm g ^ 2 = h^2 * euclideanSq g by rw [he], sq_abs b]
  have hb : -(2 * b * dot g z) ≤ K * (h * euclideanSq g + h⁻¹ * b^2) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left ((abs_dot_le_euclideanNorm_mul g z).trans
      (mul_le_mul_of_nonneg_left hz hg')) (by positivity : 0 ≤ 2 * |b|)).trans ?_
    exact le_trans (le_of_eq (by ring : 2 * |b| * (euclideanNorm g * K) =
      K * (2 * |b| * euclideanNorm g))) (mul_le_mul_of_nonneg_left hy hK)
  linarith [mul_le_mul_of_nonneg_right ha hg]

/-- Local energy estimate. The set D contains both cutoff supports and the
strip E lies in the region where the cutoff is one. Use the larger set U
to control the difference on D by the gradient on U. The hypotheses on the
test pairing are supplied by the weak equation. -/
theorem strip_energy_of_shift {E D U : Set (Vec d)} (hDU : D ⊆ U)
    (hE : MeasurableSet E) (hD : MeasurableSet D)
    {u χ : Vec d → ℝ} {g Dχ : Vec d → Vec d} {v : Vec d} {h K : ℝ}
    (hh : 0 < h) (hK : 0 ≤ K) (hχ : ∀ x, 0 ≤ χ x)
    (hχE : ∀ x ∈ E, χ x = 1)
    (hinc : ∀ x, χ (x + v) - χ x ≤ K * h) (hder : ∀ x, euclideanNorm (Dχ x) ≤ K)
    (hsupp : ∀ x ∉ D, χ x = 0 ∧ χ (x + v) = 0 ∧ Dχ x = 0)
    (hzero : ∀ᵐ x ∂volume, x ∈ E → g (x - v) = 0)
    (hg : Integrable (fun x => euclideanSq (g x)))
    (hw : Integrable (fun x => χ (x + v) * euclideanSq (g x)))
    (hu : IntegrableOn (fun x => (u x - u (x - v))^2) D)
    (ht : Integrable (fun x => dot (g x) (shiftTestGradient u χ g Dχ v x)))
    (htest : (∫ x, dot (g x) (shiftTestGradient u χ g Dχ v x)) = 0)
    (hdiff : (∫ x in D, (u x - u (x - v))^2) ≤ h^2 * ∫ x in U, euclideanSq (g x)) :
    (∫ x in E, euclideanSq (g x)) ≤ 3 * K * h * ∫ x in U, euclideanSq (g x) := by
  let W := fun x => χ (x + v) * euclideanSq (g x)
  let A := fun x => dot (g x) (shiftTestGradient u χ g Dχ v x)
  let B := fun x => D.indicator (fun z => euclideanSq (g z)) x
  let F := fun x => D.indicator (fun z => (u z - u (z - v))^2) x
  have hB : Integrable B := hg.indicator hD
  have hF : Integrable F := (integrable_indicator_iff hD).2 hu
  have hi : Integrable (fun x => W (x-v) - W x + 2*A x) :=
    ((hw.comp_sub_right v).sub hw).add (ht.const_mul 2)
  have hj : Integrable (fun x => K*(2*h*B x + h⁻¹*F x)) :=
    ((hB.const_mul (2*h)).add (hF.const_mul h⁻¹)).const_mul K
  have hdiffW : Integrable (fun x => W (x-v) - W x) := (hw.comp_sub_right v).sub hw
  have hle : (∫ x, E.indicator (fun z => euclideanSq (g z)) x) ≤
      ∫ x, W (x-v) - W x + 2*A x + K*(2*h*B x + h⁻¹*F x) := by
    apply integral_mono_ae (hg.indicator hE) (hi.add hj)
    filter_upwards [hzero] with x hx
    have he : E.indicator (fun z => euclideanSq (g z)) x ≤
        χ x * euclideanSq (g x - g (x-v)) := by
      by_cases hmem : x ∈ E
      · rw [indicator_of_mem hmem, hx hmem, sub_zero, hχE x hmem, one_mul]
      · rw [indicator_of_notMem hmem]
        exact mul_nonneg (hχ x) (euclideanSq_nonneg _)
    refine he.trans ?_
    simp only [Pi.add_apply, W, A, B, F, shiftTestGradient]
    rw [sub_add_cancel, shift_identity (g x) (g (x-v)) (Dχ x) (χ x) (u x - u (x-v))]
    by_cases hmem : x ∈ D
    · rw [indicator_of_mem hmem, indicator_of_mem hmem]
      linarith [shift_remainder (g x) (Dχ x) (u x - u (x-v)) hh (hder x) (hinc x)]
    · obtain ⟨h1,h2,h3⟩ := hsupp x hmem
      simp [indicator_of_notMem hmem,h1,h2,h3,dot]
  rw [integral_indicator hE, integral_add hi hj, integral_add hdiffW
    (ht.const_mul 2), integral_sub (hw.comp_sub_right v) hw, integral_sub_right_eq_self W v,
    sub_self, integral_const_mul, show (∫ x, A x) = 0 from htest, mul_zero, zero_add, zero_add,
    integral_const_mul, integral_add (hB.const_mul _) (hF.const_mul _),
    integral_const_mul, integral_const_mul] at hle
  unfold B F at hle
  rw [integral_indicator hD, integral_indicator hD] at hle
  have hlocal : (∫ x in D, euclideanSq (g x)) ≤ ∫ x in U, euclideanSq (g x) :=
    setIntegral_mono_set hg.integrableOn
      (Eventually.of_forall fun _ => euclideanSq_nonneg _) (Eventually.of_forall hDU)
  refine hle.trans ?_
  calc
    _ ≤ K * (2*h*(∫ x in U, euclideanSq (g x)) +
          h⁻¹ * (h^2 * ∫ x in U, euclideanSq (g x))) := by gcongr
    _ = _ := by field_simp; ring

end QSH.Dirichlet
