import QuantitativeStochasticHomogenization.Ch09.Sec01.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma824Identity
import QuantitativeStochasticHomogenization.Ch08.Sec06.CorrectorHeatAverage
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma822
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityGaussianTests
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianTestExtension
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Identity
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820StepThreeHolds
import QuantitativeStochasticHomogenization.Ch03.Sec03.SolutionLimit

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
theorem abs_coordinateDerivative_le_gradNorm (ψ : Vec d → ℝ) (z : Vec d) (i : Fin d) :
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
    fun i z => (abs_coordinateDerivative_le_gradNorm ψ z i).trans (hψg z)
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

/-! ## Hölder's inequality against the two Gaussians (AKM.txt 22521-22545) -/

theorem euclideanSq_sub_comm_l99 (u v : Vec d) : euclideanSq (u - v) = euclideanSq (v - u) := by
  unfold euclideanSq dot
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem continuous_gaussianDecay_l99 (α t : ℝ) : Continuous (gaussianDecay α t : Vec d → ℝ) := by
  show Continuous fun x : Vec d => t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq x) / (4 * t))
  unfold euclideanSq dot
  fun_prop

theorem gaussianDecay_sub_comm (β t : ℝ) (u v : Vec d) :
    gaussianDecay β t (u - v) = gaussianDecay β t (v - u) := by
  unfold gaussianDecay
  rw [euclideanSq_sub_comm_l99]

theorem euclideanHeatKernel_sub_comm (t : ℝ) (u v : Vec d) :
    euclideanHeatKernel t (u - v) = euclideanHeatKernel t (v - u) := by
  unfold euclideanHeatKernel
  rw [euclideanSq_sub_comm_l99]

/-- **The Gaussian convolution** (8.62) is integrable:
`z ↦ G_β(t, z − y) G_β(s, x − z)`, `G_β(t, w) = t^{-d/2} e^{-β|w|²/(4t)}`. Its value is main's
`QSH.integral_gaussianDecay_mul` (`Ch08/Sec06/GreenInputs.lean`), used in `integral_gaussianDecay_mul_comm`. -/
theorem integrable_gaussianDecay_mul {β t s : ℝ} (hβ : 0 < β) (ht : 0 < t) (hs : 0 < s)
    (x y : Vec d) :
    Integrable (fun z => gaussianDecay β t (z - y) * gaussianDecay β s (x - z)) := by
  set c := (4 * Real.pi / β) ^ ((d : ℝ) / 2) with hc
  have hpt : ∀ z, gaussianDecay β t (z - y) * gaussianDecay β s (x - z) =
      c * (euclideanHeatKernel (t / β) (y - z) * gaussianDecay β s (z - x)) := by
    intro z
    rw [gaussianDecay_eq_mul_euclideanHeatKernel hβ ht, euclideanHeatKernel_sub_comm,
      gaussianDecay_sub_comm β s x z]
    ring
  have hlin := lintegral_heatKernel_mul_gaussianDecay (d := d) hβ ht hs x y
  have hcont : Continuous fun z => euclideanHeatKernel (t / β) (y - z) * gaussianDecay β s (z - x) :=
    ((continuous_euclideanHeatKernel_space _).comp (continuous_const.sub continuous_id)).mul
      ((continuous_gaussianDecay_l99 β s).comp (continuous_id.sub continuous_const))
  have hnn : ∀ z, 0 ≤ euclideanHeatKernel (t / β) (y - z) * gaussianDecay β s (z - x) := fun z =>
    mul_nonneg (euclideanHeatKernel_pos' (div_pos ht hβ) _).le (gaussianDecay_pos hs _).le
  have hlin' : ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / β) (y - z) *
      gaussianDecay β s (z - x)) = ENNReal.ofReal (gaussianDecay β (t + s) (y - x)) := by
    rw [← hlin]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_mul (euclideanHeatKernel_pos' (div_pos ht hβ) _).le]
  have hint : Integrable fun z => euclideanHeatKernel (t / β) (y - z) * gaussianDecay β s (z - x) := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), hlin']
    exact ENNReal.ofReal_lt_top
  exact (hint.const_mul c).congr (Eventually.of_forall fun z => (hpt z).symm)

/-- Main's Gaussian convolution `QSH.integral_gaussianDecay_mul`, with the arguments in the order of
Step 1: `∫ G_β(t, z − y) G_β(s, x − z) dz = (4π/β)^{d/2} G_β(t + s, y − x)`. -/
theorem integral_gaussianDecay_mul_comm {β t s : ℝ} (hβ : 0 < β) (ht : 0 < t) (hs : 0 < s)
    (x y : Vec d) :
    ∫ z, gaussianDecay β t (z - y) * gaussianDecay β s (x - z) =
      (4 * Real.pi / β) ^ ((d : ℝ) / 2) * gaussianDecay β (t + s) (y - x) := by
  rw [← QSH.integral_gaussianDecay_mul hβ ht hs y x]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [gaussianDecay_sub_comm β t z y, gaussianDecay_sub_comm β s x z]

/-- `G_{2α}(t, v) G_γ(t, v) = G_{α+γ/2}(t, v)²`. -/
theorem gaussianDecay_mul_eq_sq (α γ t : ℝ) (v : Vec d) :
    gaussianDecay (2 * α) t v * gaussianDecay γ t v = gaussianDecay (α + γ / 2) t v ^ 2 := by
  unfold gaussianDecay
  have he : Real.exp (-(2 * α * euclideanSq v) / (4 * t)) * Real.exp (-(γ * euclideanSq v) / (4 * t)) =
      Real.exp (-((α + γ / 2) * euclideanSq v) / (4 * t)) *
        Real.exp (-((α + γ / 2) * euclideanSq v) / (4 * t)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc t ^ (-(d : ℝ) / 2) * Real.exp (-(2 * α * euclideanSq v) / (4 * t)) *
        (t ^ (-(d : ℝ) / 2) * Real.exp (-(γ * euclideanSq v) / (4 * t)))
      = t ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * (Real.exp (-(2 * α * euclideanSq v) / (4 * t)) *
          Real.exp (-(γ * euclideanSq v) / (4 * t))) := by ring
    _ = _ := by rw [he]; ring

/-- `G_{α'}(s, u)² ≤ s^{-d/2} G_{2α}(s, u)` for `α ≤ α'`. -/
theorem gaussianDecay_sq_le_mul {α α' s : ℝ} (hαα' : α ≤ α') (hs : 0 < s) (u : Vec d) :
    gaussianDecay α' s u ^ 2 ≤ s ^ (-(d : ℝ) / 2) * gaussianDecay (2 * α) s u := by
  unfold gaussianDecay
  have hq : 0 ≤ euclideanSq u := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have he : Real.exp (-(α' * euclideanSq u) / (4 * s)) ^ 2 ≤
      Real.exp (-(2 * α * euclideanSq u) / (4 * s)) := by
    rw [sq, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← add_div, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  have hp : 0 ≤ s ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hs.le _
  calc (s ^ (-(d : ℝ) / 2) * Real.exp (-(α' * euclideanSq u) / (4 * s))) ^ 2
      = s ^ (-(d : ℝ) / 2) * (s ^ (-(d : ℝ) / 2) * Real.exp (-(α' * euclideanSq u) / (4 * s)) ^ 2) := by
        ring
    _ ≤ s ^ (-(d : ℝ) / 2) * (s ^ (-(d : ℝ) / 2) * Real.exp (-(2 * α * euclideanSq u) / (4 * s))) := by
        gcongr

/-- **Hölder's inequality of Step 1** (AKM.txt 22521-22545), in the form `ab ≤ λa²/2 + b²/(2λ)`
with `a = F Φ(t/γ, · − y)^{1/2}` (the factor bounded by Lemma 3.17, Proposition 6.2 and (8.61))
and `b` the rest of the two Gaussians: for `α' = α + γ/2`,
`∫ F G_{α'}(t, · − y) G_{α'}(s, x − ·) ≤ (λ/2) ∫ Φ(t/γ, · − y) F² +
  (2λ)⁻¹ (4π/γ)^{d/2} (4π/(2α))^{d/2} s^{-d/2} G_{2α}(t + s, y − x)`, with the integrability. -/
theorem gaussian_amgm {α γ t s lam : ℝ} (hα : 0 < α) (hγ : 0 < γ) (ht : 0 < t) (hs : 0 < s)
    (hlam : 0 < lam) (x y : Vec d) {F : Vec d → ℝ} (hF0 : ∀ z, 0 ≤ F z)
    (hFm : AEStronglyMeasurable F volume)
    (hF2 : Integrable fun z => euclideanHeatKernel (t / γ) (z - y) * F z ^ 2) :
    Integrable (fun z => F z * gaussianDecay (α + γ / 2) t (z - y) *
      gaussianDecay (α + γ / 2) s (x - z)) ∧
    ∫ z, F z * gaussianDecay (α + γ / 2) t (z - y) * gaussianDecay (α + γ / 2) s (x - z) ≤
      lam / 2 * (∫ z, euclideanHeatKernel (t / γ) (z - y) * F z ^ 2) +
        (2 * lam)⁻¹ * ((4 * Real.pi / γ) ^ ((d : ℝ) / 2) * s ^ (-(d : ℝ) / 2) *
          ((4 * Real.pi / (2 * α)) ^ ((d : ℝ) / 2) * gaussianDecay (2 * α) (t + s) (y - x))) := by
  set α' := α + γ / 2 with hα'
  set cγ := (4 * Real.pi / γ) ^ ((d : ℝ) / 2) with hcγ
  have hcγ0 : 0 ≤ cγ := Real.rpow_nonneg (by positivity) _
  have hsd : 0 ≤ s ^ (-(d : ℝ) / 2) := Real.rpow_nonneg hs.le _
  have hQi := integrable_gaussianDecay_mul (d := d) (by positivity : 0 < 2 * α) ht hs x y
  have hQv := integral_gaussianDecay_mul_comm (d := d) (by positivity : 0 < 2 * α) ht hs x y
  set Q : Vec d → ℝ := fun z => cγ * s ^ (-(d : ℝ) / 2) *
    (gaussianDecay (2 * α) t (z - y) * gaussianDecay (2 * α) s (x - z)) with hQ
  have hQi' : Integrable Q := hQi.const_mul _
  -- the pointwise inequality
  have hpt : ∀ z, F z * gaussianDecay α' t (z - y) * gaussianDecay α' s (x - z) ≤
      lam / 2 * (euclideanHeatKernel (t / γ) (z - y) * F z ^ 2) + (2 * lam)⁻¹ * Q z := by
    intro z
    set w := euclideanHeatKernel (t / γ) (z - y)
    have hw : 0 < w := euclideanHeatKernel_pos' (div_pos ht hγ) _
    set P := gaussianDecay α' t (z - y) * gaussianDecay α' s (x - z)
    have hE1 : cγ * gaussianDecay (2 * α) t (z - y) * w = gaussianDecay α' t (z - y) ^ 2 := by
      rw [← gaussianDecay_mul_eq_sq α γ t (z - y), gaussianDecay_eq_mul_euclideanHeatKernel hγ ht]
      ring
    have hE2 := gaussianDecay_sq_le_mul (d := d) (α := α) (α' := α') (by linarith) hs (x - z)
    have hQw : P ^ 2 ≤ Q z * w := by
      have h0 : 0 ≤ gaussianDecay α' t (z - y) ^ 2 := sq_nonneg _
      calc P ^ 2 = gaussianDecay α' t (z - y) ^ 2 * gaussianDecay α' s (x - z) ^ 2 := by ring
        _ ≤ gaussianDecay α' t (z - y) ^ 2 *
            (s ^ (-(d : ℝ) / 2) * gaussianDecay (2 * α) s (x - z)) :=
          mul_le_mul_of_nonneg_left hE2 h0
        _ = Q z * w := by rw [← hE1]; simp only [hQ]; ring
    have hkey : 2 * lam * w * (F z * P) ≤ lam ^ 2 * w ^ 2 * F z ^ 2 + Q z * w := by
      nlinarith [sq_nonneg (lam * w * F z - P)]
    have h2 : 0 < 2 * lam * w := by positivity
    have : F z * P ≤ (lam ^ 2 * w ^ 2 * F z ^ 2 + Q z * w) / (2 * lam * w) := by
      rw [le_div_iff₀ h2]
      linarith
    calc F z * gaussianDecay α' t (z - y) * gaussianDecay α' s (x - z) = F z * P := by ring
      _ ≤ (lam ^ 2 * w ^ 2 * F z ^ 2 + Q z * w) / (2 * lam * w) := this
      _ = lam / 2 * (w * F z ^ 2) + (2 * lam)⁻¹ * Q z := by
          field_simp
  have hRi : Integrable fun z => lam / 2 * (euclideanHeatKernel (t / γ) (z - y) * F z ^ 2) +
      (2 * lam)⁻¹ * Q z := (hF2.const_mul _).add (hQi'.const_mul _)
  have hLm : AEStronglyMeasurable (fun z => F z * gaussianDecay α' t (z - y) *
      gaussianDecay α' s (x - z)) volume :=
    (hFm.mul ((continuous_gaussianDecay_l99 α' t).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
      ((continuous_gaussianDecay_l99 α' s).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hLi : Integrable fun z => F z * gaussianDecay α' t (z - y) * gaussianDecay α' s (x - z) := by
    refine hRi.mono' hLm (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hF0 z)
      (gaussianDecay_pos ht _).le) (gaussianDecay_pos hs _).le)]
    exact hpt z
  refine ⟨hLi, ?_⟩
  calc ∫ z, F z * gaussianDecay α' t (z - y) * gaussianDecay α' s (x - z)
      ≤ ∫ z, (lam / 2 * (euclideanHeatKernel (t / γ) (z - y) * F z ^ 2) + (2 * lam)⁻¹ * Q z) :=
        integral_mono hLi hRi hpt
    _ = lam / 2 * (∫ z, euclideanHeatKernel (t / γ) (z - y) * F z ^ 2) + (2 * lam)⁻¹ * ∫ z, Q z := by
        rw [integral_add (hF2.const_mul _) (hQi'.const_mul _), integral_const_mul,
          integral_const_mul]
    _ = _ := by
        simp only [hQ]
        rw [integral_const_mul, hQv]

/-! ## The weighted bound of `f` (AKM.txt 22528-22531: "By Lemma 3.17, Proposition 6.2 and the fact
that `Y_σ(y) ⩽ t^{1/2}`, we have that `‖f‖_{L̲²(B_{rt^{1/2}}(y))} ⩽ C(r t^{1/2})^{1-δ(d-σ)}`"), integrated
against `Φ(t/γ, · − y)` with the layer cake (8.61) (`exists_integral_heatKernel_mul_sq_sub_ballAverage_le`). -/

/-- Moving the centring constant: `∫ w (g − c)² ≤ 2 ∫ w (g − m)² + 2 (m − c)²` for a probability
density `w`. -/
theorem integral_mul_sq_sub_const_le {w g : Vec d → ℝ} (hw0 : ∀ z, 0 ≤ w z) (hw : Integrable w)
    (hw1 : ∫ z, w z = 1) {m c : ℝ} (hgm : AEStronglyMeasurable g volume)
    (hi : Integrable fun z => w z * (g z - m) ^ 2) :
    Integrable (fun z => w z * (g z - c) ^ 2) ∧
    ∫ z, w z * (g z - c) ^ 2 ≤ 2 * (∫ z, w z * (g z - m) ^ 2) + 2 * (m - c) ^ 2 := by
  have hpt : ∀ z, w z * (g z - c) ^ 2 ≤ 2 * (w z * (g z - m) ^ 2) + 2 * (m - c) ^ 2 * w z := by
    intro z
    have h : (g z - c) ^ 2 ≤ 2 * (g z - m) ^ 2 + 2 * (m - c) ^ 2 := by
      nlinarith [sq_nonneg (g z - m - (m - c))]
    nlinarith [hw0 z]
  have hR : Integrable fun z => 2 * (w z * (g z - m) ^ 2) + 2 * (m - c) ^ 2 * w z :=
    (hi.const_mul 2).add (hw.const_mul _)
  have hL : Integrable fun z => w z * (g z - c) ^ 2 := by
    refine hR.mono' (hw.aestronglyMeasurable.mul ((hgm.sub aestronglyMeasurable_const).pow 2))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 z) (sq_nonneg _))]
    exact hpt z
  refine ⟨hL, ?_⟩
  calc ∫ z, w z * (g z - c) ^ 2 ≤ ∫ z, (2 * (w z * (g z - m) ^ 2) + 2 * (m - c) ^ 2 * w z) :=
        integral_mono hL hR hpt
    _ = 2 * (∫ z, w z * (g z - m) ^ 2) + 2 * (m - c) ^ 2 := by
        rw [integral_add (hi.const_mul 2) (hw.const_mul _), integral_const_mul, integral_const_mul,
          hw1, mul_one]

/-- **The weighted bound of `f`**, for one entry, centred at the ball mean on `B_{√t}(y)` (the `S̃`
of the print) or at the heat average `(g ∗ Φ(t, ·))(y)` (the `φ̃`): for `t ≥ X²` and `γ > 0`,
`∫ Φ(t/γ, z − y)(g(z) − c)² dz ≤ C (K √t^{1-θ})²`, `C(d, γ)`, with the integrability. -/
theorem exists_weighted_sq_le (hd : 1 ≤ d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec d → ℝ) (y : Vec d) (X θ K t : ℝ), 0 < θ → θ ≤ 1 → 0 ≤ K →
      0 < X → X ^ 2 ≤ t → L2OscillationAbove g y X θ K →
      ∀ c ∈ ({(⨍ z in ball y (Real.sqrt t), g z), heatKernelConvolution t g y} : Set ℝ),
      Integrable (fun z => euclideanHeatKernel (t / γ) (z - y) * (g z - c) ^ 2) ∧
      ∫ z, euclideanHeatKernel (t / γ) (z - y) * (g z - c) ^ 2 ≤
        C * (K * Real.sqrt t ^ (1 - θ)) ^ 2 := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_integral_heatKernel_mul_sq_sub_ballAverage_le hd hγ
  obtain ⟨C₂, hC₂, h₂⟩ := exists_heatAverage_sub_ballAverage_sq_le (d := d) hd
  refine ⟨2 * C₁ + 2 * C₂, by positivity, fun g y X θ K t hθ0 hθ1 hK hX hXt hg c hc => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hXt
  have hXs : X ≤ Real.sqrt t := Real.le_sqrt_of_sq_le hXt
  obtain ⟨hi, hle⟩ := h₁ g y X θ K (Real.sqrt t) hθ0 hθ1 hK hX hXs hg
  rw [Real.sq_sqrt ht.le] at hi hle
  have hB : 0 ≤ C₁ * (K * Real.sqrt t ^ (1 - θ)) ^ 2 := by positivity
  rcases hc with rfl | hc
  · exact ⟨hi, hle.trans (by nlinarith [sq_nonneg (K * Real.sqrt t ^ (1 - θ))])⟩
  · rw [Set.mem_singleton_iff] at hc
    subst hc
    have hw0 : ∀ z, 0 ≤ euclideanHeatKernel (t / γ) (z - y) := fun z =>
      (euclideanHeatKernel_pos' (div_pos ht hγ) _).le
    have hw : Integrable fun z => euclideanHeatKernel (t / γ) (z - y) :=
      (integrable_euclideanHeatKernel (div_pos ht hγ)).comp_sub_right y
    obtain ⟨hL, hLle⟩ := integral_mul_sq_sub_const_le hw0 hw
      (integral_euclideanHeatKernel_sub_right (div_pos ht hγ) y) hg.aestronglyMeasurable
      (c := heatKernelConvolution t g y) hi
    refine ⟨hL, hLle.trans ?_⟩
    have h2 := h₂ g y X θ K t hθ0 hθ1 hK hX hXt hg
    have h2' : ((⨍ z in ball y (Real.sqrt t), g z) - heatKernelConvolution t g y) ^ 2 ≤
        C₂ * (K * Real.sqrt t ^ (1 - θ)) ^ 2 := by
      rw [show ((⨍ z in ball y (Real.sqrt t), g z) - heatKernelConvolution t g y) ^ 2 =
        (heatKernelConvolution t g y - ⨍ z in ball y (Real.sqrt t), g z) ^ 2 by ring]
      exact h2
    linarith

/-! ## The gradient of a corrector against a Gaussian -/

/-- **`∇φ_e` against a Gaussian centred at `y`**: for a corrector `φ` with the oscillation bound of
Lemma 3.17 at `y` above `X ≥ 1`, `z ↦ Φ(τ, z − y) (∂_iφ(z))²` is integrable for every `τ > 0`. The
Caccioppoli inequality (`corrector_grad_bound_of_correctorL2`, AKM 21428-21432) bounds
`‖∇φ‖_{L̲²(B_R(y))}` for `R ≥ X`, and the layer cake (8.61) integrates it against the Gaussian.
Filled gap (integrability; not printed): this justifies the splitting of the integral in Step 1 (the print
integrates by parts without comment). -/
theorem integrable_heatKernel_mul_grad_sq (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) (e : Vec d) {φ : Vec d → ℝ} {Dφ : Vec d → Vec d}
    (hw : HasWeakGradient univ φ Dφ)
    (hloc : ∀ R : ℝ, 0 < R → MemLp Dφ 2 (volume.restrict (ball 0 R)))
    (hdiv : HasWeakDivergence univ (fun z => (a z).mulVec (e + Dφ z)) (fun _ => 0))
    {y : Vec d} {X θ K : ℝ} (hX : 1 ≤ X) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hL2 : ∀ ρ : ℝ, X ≤ ρ → MemLp φ 2 (volume.restrict (ball y ρ)) ∧
      scalarRms volume (ball y ρ) (fun z => φ z - ⨍ w in ball y ρ, φ w) ≤ K * ρ ^ (1 - θ))
    {τ : ℝ} (hτ : 0 < τ) (i : Fin d) :
    Integrable fun z => euclideanHeatKernel τ (z - y) * Dφ z i ^ 2 := by
  set M := euclideanNorm e + Lemma415Energy.caccioppoliRmsConstant d Λ * ((∑ j, |e j|) * 2 + max K 0 * 2) with hM
  have hX0 : 0 < X := by linarith
  have hosc : L2OscillationAbove (fun z => Dφ z i) y X θ M ∧ 0 ≤ M := by
    obtain ⟨hm, hb⟩ := corrector_grad_bound_of_correctorL2 hΛ a e hw hloc hdiv hX hθ0.le hL2
      (le_refl X)
    have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans hb
    refine ⟨fun R hR => ?_, hM0⟩
    obtain ⟨hm, hb⟩ := corrector_grad_bound_of_correctorL2 hΛ a e hw hloc hdiv hX hθ0.le hL2 hR
    refine ⟨hm i, ?_⟩
    have hR1 : 1 ≤ R := hX.trans hR
    calc scalarRms volume (ball y R) (fun z => Dφ z i - ⨍ w in ball y R, Dφ w i)
        ≤ scalarRms volume (ball y R) (fun z => Dφ z i - 0) :=
          scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' y R) (hm i) 0
      _ = scalarRms volume (ball y R) (fun z => Dφ z i) := by simp
      _ ≤ vectorRms volume (ball y R) Dφ := scalarRms_coord_le_vectorRms hm i
      _ ≤ M := hb
      _ ≤ M * R ^ (1 - θ) :=
          le_mul_of_one_le_right hM0 (Real.one_le_rpow hR1 (by linarith))
  obtain ⟨hosc, hM0⟩ := hosc
  obtain ⟨C, -, h⟩ := exists_integral_heatKernel_mul_sq_sub_ballAverage_le hd
    (by positivity : 0 < X ^ 2 / τ)
  obtain ⟨hi, -⟩ := h _ y X θ M X hθ0 hθ1 hM0 hX0 le_rfl hosc
  rw [show X ^ 2 / (X ^ 2 / τ) = τ by field_simp] at hi
  set c := ⨍ w in ball y X, Dφ w i
  have hw0 : ∀ z, 0 ≤ euclideanHeatKernel τ (z - y) := fun z => (euclideanHeatKernel_pos' hτ _).le
  have hK : Integrable fun z => euclideanHeatKernel τ (z - y) :=
    (integrable_euclideanHeatKernel hτ).comp_sub_right y
  refine ((hi.const_mul 2).add (hK.const_mul (2 * c ^ 2))).mono'
    (hK.aestronglyMeasurable.mul ((hosc.aestronglyMeasurable).pow 2))
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 z) (sq_nonneg _))]
  have h : Dφ z i ^ 2 ≤ 2 * (Dφ z i - c) ^ 2 + 2 * c ^ 2 := by
    nlinarith [sq_nonneg (Dφ z i - 2 * c)]
  have := mul_le_mul_of_nonneg_left h (hw0 z)
  simp only [Pi.add_apply]
  nlinarith

end Lemma99Step1

end QSH
