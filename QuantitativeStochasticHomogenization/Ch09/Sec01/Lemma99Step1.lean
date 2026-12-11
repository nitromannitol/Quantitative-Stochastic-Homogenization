import QuantitativeStochasticHomogenization.Ch09.Sec01.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma824Identity
import QuantitativeStochasticHomogenization.Ch08.Sec06.CorrectorHeatAverage
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma822
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityGaussianTests
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianTestExtension
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Identity

/-!
# Lemma 9.9, Step 1: the integrations by parts

Armstrong–Kuusi–Mourrat, proof of Lemma 9.9, Step 1 (AKM.txt 22486-22520). After the decomposition
of `(a − ā)∇ₓH` (`Lemma99Of.step1_decomposition`), the print writes

* "By the definition of the flux correctors, see (6.6), we have that
  `a(z)(e_k + ∇φ_{e_k}(z)) − āe_k = ∇·S_{e_k}(z)`, and hence, reorganizing the terms, ...", and
* "Therefore, after integrating by parts, we obtain ...".

This file proves the two integrations by parts on `ℝ^d`, against a smooth test `ψ` with Gaussian
bounds (in Step 1, `ψ(z) = P̄(s, x − z)`):

* `flux_ibp`: the flux term. For a skew matrix field `M` (`S̃_{e_k}`) whose rows have the weak
  divergences `f_i` (the identity (6.6)), and a smooth `g` (`∂_kP̄(t, · − y)`),
  `∫ g f·∇ψ = −∫ Σ_{i,j} M_ij ∂_jg ∂_iψ`. The rows of the skew field `gM` have the weak
  divergences `g f_i + Σ_j M_ij ∂_jg` (product rule), so this field is divergence free
  (`hasWeakDivergence_zero_of_skew_rows`, as in Lemma 6.7), and its pairing with `∇ψ` vanishes
  (`HasWeakDivergence.integral_dot_gradient_eq_zero_of_gaussian`). The term `g M : ∇²ψ` the
  print does not write vanishes in this form, since only `∇g` is paired with `M`.
* `corrector_ibp`: the middle term. For `u ∈ H¹_loc` (`φ̃_{e_k}`, weak gradient `Du`), a smooth `g`
  and a smooth field `W` (`ā∇ψ`), `∫ (g Du + u ∇g)·W = −∫ u g ∇·W`, that is
  `∫ ∇(u g)·W = −∫ u g ∇·W` (`integral_mul_grad_eq_neg`, coordinate by coordinate).
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

namespace Lemma99Step1

variable {d : ℕ}

/-- `|∂_iψ| ≤ |∇ψ|`. -/
theorem abs_coordinateDerivative_le (ψ : Vec d → ℝ) (z : Vec d) (i : Fin d) :
    |coordinateDerivative i ψ z| ≤ euclideanNorm (gradient ψ z) :=
  abs_component_le_euclideanNorm (gradient ψ z) i

/-- **The flux term of Step 1, integrated by parts** (AKM.txt 22494-22520, with (6.6)): for a skew
matrix field `M` whose rows have weak divergences `f_i`, a smooth `g` and a smooth test `ψ` with
Gaussian bounds, `∫ g f·∇ψ = −∫ Σ_{i,j} M_ij ∂_jg ∂_iψ`. -/
theorem flux_ibp {M : Vec d → Mat d} {f : Vec d → Vec d} {g ψ : Vec d → ℝ}
    (hskew : ∀ z i j, M z i j = -M z j i)
    (hrow : ∀ i, HasWeakDivergence univ (fun z m => M z i m) (fun z => f z i))
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) {x₀ : Vec d} {s B B' : ℝ}
    (hs : 0 < s) (hψb : ∀ z, |ψ z| ≤ B * euclideanHeatKernel s (x₀ - z))
    (hψg : ∀ z, euclideanNorm (gradient ψ z) ≤ B' * euclideanHeatKernel s (x₀ - z))
    (hfi : ∀ i, Integrable (fun z => euclideanHeatKernel s (x₀ - z) * |g z * f z i|))
    (hMi : ∀ i j, Integrable
      (fun z => euclideanHeatKernel s (x₀ - z) * |M z i j * coordinateDerivative j g z|)) :
    ∫ z, g z * dot (f z) (gradient ψ z) =
      -∫ z, ∑ i, ∑ j, M z i j * coordinateDerivative j g z * coordinateDerivative i ψ z := by
  set G : Vec d → Vec d := fun z i => g z * f z i + ∑ j, M z i j * coordinateDerivative j g z
    with hGdef
  have hrow' : ∀ i, HasWeakDivergence univ (fun z m => g z * M z i m) (fun z => G z i) := by
    intro i
    have h := (hrow i).smul_smooth hg
    convert h using 1
    · funext z
      simp only [hGdef, dot, gradient]
  have hdiv := hasWeakDivergence_zero_of_skew_rows (M := fun z i m => g z * M z i m)
    (fun z i j => by show g z * M z i j = -(g z * M z j i); rw [hskew z i j]; ring) hrow'
  have hdiv' : HasWeakDivergence univ G (fun _ => 0) := hdiv
  have hΦ0 : ∀ z, 0 ≤ euclideanHeatKernel s (x₀ - z) := fun z =>
    (euclideanHeatKernel_pos' hs _).le
  have hGi : ∀ i, Integrable (fun z => euclideanHeatKernel s (x₀ - z) * |G z i|) := by
    intro i
    have hsum : Integrable (fun z => euclideanHeatKernel s (x₀ - z) * |g z * f z i| +
        ∑ j, euclideanHeatKernel s (x₀ - z) * |M z i j * coordinateDerivative j g z|) :=
      (hfi i).add (integrable_finsetSum _ fun j _ => hMi i j)
    refine hsum.mono' ?_ (Eventually.of_forall fun z => ?_)
    · have hGm : AEStronglyMeasurable (fun z => G z i) volume :=
        (locallyIntegrableOn_univ.mp (hdiv'.1 i)).aestronglyMeasurable
      exact ((continuous_euclideanHeatKernel_space s).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hGm.norm
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ0 z), abs_abs, ← Finset.mul_sum, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hΦ0 z)
      show |g z * f z i + ∑ j, M z i j * coordinateDerivative j g z| ≤ _
      exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs
        (fun j => M z i j * coordinateDerivative j g z) Finset.univ))
  have h0 := hdiv'.integral_dot_gradient_eq_zero_of_gaussian hψ hs hψb hψg hGi
  have hΦc : Continuous fun z => euclideanHeatKernel s (x₀ - z) :=
    (continuous_euclideanHeatKernel_space s).comp (continuous_const.sub continuous_id)
  have hψd : ∀ i, Continuous fun z => coordinateDerivative i ψ z := fun i =>
    (contDiff_coordinateDerivative_top hψ i).continuous
  have hgd : ∀ j, Continuous fun z => coordinateDerivative j g z := fun j =>
    (contDiff_coordinateDerivative_top hg j).continuous
  have hfm : ∀ i, AEStronglyMeasurable (fun z => f z i) volume := fun i =>
    (locallyIntegrableOn_univ.mp (hrow i).2.1).aestronglyMeasurable
  have hMm : ∀ i j, AEStronglyMeasurable (fun z => M z i j) volume := fun i j =>
    (locallyIntegrableOn_univ.mp ((hrow i).1 j)).aestronglyMeasurable
  have hψle : ∀ i z, |coordinateDerivative i ψ z| ≤ B' * euclideanHeatKernel s (x₀ - z) :=
    fun i z => (abs_coordinateDerivative_le ψ z i).trans (hψg z)
  -- the term `g f·∇ψ`
  have hI1 : Integrable fun z => g z * dot (f z) (gradient ψ z) := by
    have hsum : Integrable fun z => ∑ i, B' * (euclideanHeatKernel s (x₀ - z) * |g z * f z i|) :=
      integrable_finsetSum _ fun i _ => (hfi i).const_mul B'
    refine hsum.mono' ?_ (Eventually.of_forall fun z => ?_)
    · have : AEStronglyMeasurable (fun z => ∑ i, g z * f z i * coordinateDerivative i ψ z) volume :=
        Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
          (hg.continuous.aestronglyMeasurable.mul (hfm i)).mul (hψd i).aestronglyMeasurable
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only [dot, gradient, Finset.mul_sum, mul_assoc]
    · have he : g z * dot (f z) (gradient ψ z) = ∑ i, g z * f z i * coordinateDerivative i ψ z := by
        simp only [dot, gradient, Finset.mul_sum, mul_assoc]
      rw [Real.norm_eq_abs, he]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      calc |g z * f z i| * |coordinateDerivative i ψ z|
          ≤ |g z * f z i| * (B' * euclideanHeatKernel s (x₀ - z)) :=
            mul_le_mul_of_nonneg_left (hψle i z) (abs_nonneg _)
        _ = B' * (euclideanHeatKernel s (x₀ - z) * |g z * f z i|) := by ring
  -- the term `Σ M ∂g ∂ψ`
  have hI2 : Integrable fun z =>
      ∑ i, ∑ j, M z i j * coordinateDerivative j g z * coordinateDerivative i ψ z := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    refine ((hMi i j).const_mul B').mono'
      (((hMm i j).mul (hgd j).aestronglyMeasurable).mul (hψd i).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |M z i j * coordinateDerivative j g z| * |coordinateDerivative i ψ z|
        ≤ |M z i j * coordinateDerivative j g z| * (B' * euclideanHeatKernel s (x₀ - z)) :=
          mul_le_mul_of_nonneg_left (hψle i z) (abs_nonneg _)
      _ = B' * (euclideanHeatKernel s (x₀ - z) * |M z i j * coordinateDerivative j g z|) := by
          ring
  have hpt : ∀ z, dot (G z) (gradient ψ z) = g z * dot (f z) (gradient ψ z) +
      ∑ i, ∑ j, M z i j * coordinateDerivative j g z * coordinateDerivative i ψ z := by
    intro z
    simp only [hGdef, dot, gradient, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, Finset.sum_mul]
    ring
  rw [integral_congr_ae (Eventually.of_forall hpt), integral_add hI1 hI2] at h0
  linarith

/-- **The middle term of Step 1, integrated by parts** (AKM.txt 22504-22520): for `u` with weak
gradient `Du` on `ℝ^d`, a smooth `g` and a smooth field `W`,
`∫ (g Du + u ∇g)·W = −∫ u g ∇·W`. -/
theorem corrector_ibp {u : Vec d → ℝ} {Du : Vec d → Vec d} (hw : HasWeakGradient univ u Du)
    {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {W : Vec d → Vec d}
    (hW : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => W z i))
    (h1 : ∀ i, Integrable fun z => g z * W z i * Du z i)
    (h2 : ∀ i, Integrable fun z => u z * (coordinateDerivative i g z * W z i))
    (h3 : ∀ i, Integrable fun z => u z * (g z * coordinateDerivative i (fun w => W w i) z))
    (h4 : ∀ i, Integrable fun z => g z * W z i * u z) :
    ∫ z, dot (g z • Du z + u z • gradient g z) (W z) =
      -∫ z, u z * g z * ∑ i, coordinateDerivative i (fun w => W w i) z := by
  have hgd : Differentiable ℝ g := (hg.of_le (by simp)).differentiable one_ne_zero
  have hWd : ∀ i, Differentiable ℝ (fun z => W z i) := fun i =>
    ((hW i).of_le (by simp)).differentiable one_ne_zero
  have hder : ∀ i z, coordinateDerivative i (fun w => g w * W w i) z =
      g z * coordinateDerivative i (fun w => W w i) z + W z i * coordinateDerivative i g z :=
    fun i z => coordinateDerivative_mul' hgd (hWd i) i z
  have hi : ∀ i, ∫ z, g z * W z i * Du z i =
      -(∫ z, u z * (g z * coordinateDerivative i (fun w => W w i) z)) -
        ∫ z, u z * (coordinateDerivative i g z * W z i) := by
    intro i
    have hF : Integrable fun z => u z * coordinateDerivative i (fun w => g w * W w i) z := by
      have := (h3 i).add (h2 i)
      refine this.congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.add_apply, hder]
      ring
    have h := integral_mul_grad_eq_neg hw i (Φ := fun z => g z * W z i) (hg.mul (hW i)) (h1 i) hF
      (h4 i)
    rw [h]
    have hpt : (fun z => u z * coordinateDerivative i (fun w => g w * W w i) z) =
        fun z => u z * (g z * coordinateDerivative i (fun w => W w i) z) +
          u z * (coordinateDerivative i g z * W z i) := by
      funext z
      rw [hder]
      ring
    rw [hpt, integral_add (h3 i) (h2 i)]
    ring
  have hpt : (fun z => dot (g z • Du z + u z • gradient g z) (W z)) =
      fun z => ∑ i, (g z * W z i * Du z i + u z * (coordinateDerivative i g z * W z i)) := by
    funext z
    simp only [dot, gradient, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hpt' : (fun z => u z * g z * ∑ i, coordinateDerivative i (fun w => W w i) z) =
      fun z => ∑ i, u z * (g z * coordinateDerivative i (fun w => W w i) z) := by
    funext z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hpt, hpt', integral_finsetSum _ fun i _ => ((h1 i).add (h2 i) : Integrable fun z =>
      g z * W z i * Du z i + u z * (coordinateDerivative i g z * W z i)),
    integral_finsetSum _ fun i _ => h3 i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (h1 i) (h2 i), hi i]
  ring

end Lemma99Step1

end QSH
