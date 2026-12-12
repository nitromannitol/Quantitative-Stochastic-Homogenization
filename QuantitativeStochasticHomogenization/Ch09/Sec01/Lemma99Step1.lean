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

After the integrations by parts, the print bounds the two Gaussian integrals in this order
(AKM.txt 22521-22562; ruling L99-Q, Q1: the printed order):

* `exists_ballAverage_sq_sub_le_l99`: "By Lemma 3.17, Proposition 6.2 and the fact that
  `Y_σ(y) ⩽ t^{1/2}`, ... `‖f‖_{L̲²(B_{rt^{1/2}}(y))} ⩽ C(rt^{1/2})^{1-δ(d-σ)}`", for one entry of
  `f`;
* `exists_printed_holder`: "Step 1 of the proof of Lemma 8.19" ((8.61) on `f Φ(s/β, · − x)` around
  `y`), "Hölder's inequality" on each ball `B_{r√t}(y)`, "another application of Hölder's
  inequality" in `r`, and (8.61)/(8.62) at `2α`;
* `exists_step1_f_bound`: the two together for `f = Σ_k |φ̃_k| + Σ_{k,i,j} |S̃_{k,ij}|`, and
  `sqrt_gaussian_le_l99`: the passage from (9.42) to (9.40) for `t ≤ s`.
-/

open MeasureTheory Filter Set
open scoped ENNReal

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
      = s ^ (-(d : ℝ) / 2) * (s ^ (-(d : ℝ) / 2) * Real.exp (-(α' * euclideanSq u) / (4 * s)) ^
          2) := by
        ring
    _ ≤ s ^ (-(d : ℝ) / 2) * (s ^ (-(d : ℝ) / 2) * Real.exp
        (-(2 * α * euclideanSq u) / (4 * s))) := by
        gcongr

/-- **Hölder's inequality on a ball**, normalized:
`⨍_B f g ≤ (⨍_B f²)^{1/2} (⨍_B g²)^{1/2}`, in `ℝ≥0∞`. -/
theorem ballAverage_mul_le_l99 (B : Set (Vec d)) {f g : Vec d → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict B)) (hg : AEMeasurable g (volume.restrict B)) :
    (volume B)⁻¹ * ∫⁻ z in B, f z * g z ≤
      ((volume B)⁻¹ * ∫⁻ z in B, f z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
        ((volume B)⁻¹ * ∫⁻ z in B, g z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict
      B) Real.HolderConjugate.two_two hf hg
  set v := (volume B)⁻¹
  have hv : v ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ) = v := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  calc v * ∫⁻ z in B, f z * g z
      ≤ v * ((∫⁻ z in B, f z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ z in B, g z ^ (2 : ℝ)) ^
          (1 / 2 : ℝ)) := by
        gcongr
        exact hH
    _ = _ := by
        rw [mul_mul_mul_comm, hv]

/-- The radial weight of the first Hölder factor is integrable on `(0, ∞)`. -/
theorem lintegral_radialWeight_lt_top_l99 {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ n * Real.exp (-c * r ^ 2)) < ⊤ := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_sq hc (s := (n : ℝ))
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n))
  have hi' : IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-c * r ^ 2)) (Ioi 0) :=
    hi.congr_fun (fun r _ => by simp only [Real.rpow_natCast]) measurableSet_Ioi
  exact lt_of_le_of_lt (lintegral_mono_set (Ioi_subset_Ioi zero_le_one)) hi'.lintegral_lt_top

/-- `r ↦ (|B_{r√t}(y)|)⁻¹ ∫_{B_{r√t}(y)} g` is measurable (the volume and the integral are monotone
in `r`). -/
theorem measurable_ballAverage_l99 (y : Vec d) (t : ℝ) (g : Vec d → ℝ≥0∞) :
    Measurable fun r : ℝ => (volume (ball y (r * Real.sqrt t)))⁻¹ *
      ∫⁻ w in ball y (r * Real.sqrt t), g w := by
  have hmono : Monotone fun r : ℝ => ball y (r * Real.sqrt t) := fun r r' h => by
    show ball y (r * Real.sqrt t) ⊆ ball y (r' * Real.sqrt t)
    exact fun z (hz : euclideanNorm (z - y) < r * Real.sqrt t) =>
      show euclideanNorm (z - y) < r' * Real.sqrt t from
        hz.trans_le (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg t))
  have h1 : Antitone fun r : ℝ => (volume (ball y (r * Real.sqrt t)))⁻¹ := fun r r' h =>
    ENNReal.inv_le_inv.2 (measure_mono (hmono h))
  have h2 : Monotone fun r : ℝ => ∫⁻ w in ball y (r * Real.sqrt t), g w := fun r r' h =>
    lintegral_mono_set (hmono h)
  exact h1.measurable.mul h2.measurable

/-- **Step 1 of Lemma 9.9 in the printed order** (AKM.txt 22521-22562). Let `0 < α < β` and `m ∈ ℕ`.
If `F ≥ 0` has `‖F‖²_{L̲²(B_{r√t}(y))} ≤ (A r^m)²` for every `r ≥ 1`, then
`∫ F(z) G_β(t, z − y) G_β(s, x − z) dz ≤ C A (s^{-d/2} G_{2α}(t + s, y − x))^{1/2}`, with
`G_β(τ, w) = τ^{-d/2} e^{-β|w|²/(4τ)}` and `C(d, α, β, m)`. The steps, as printed:
* "Step 1 of the proof of Lemma 8.19", the layer cake (8.61) (`heatKernel_layerCake`, at `β`, on
  `(1, ∞)`) applied to `F G_β(s, x − ·)` around `y`, with the `L¹(B_{r√t}(y))` norms;
* "by Hölder's inequality", on each ball `B_{r√t}(y)`: the `L̲²` norm of `F` by the hypothesis (in
  Step 1 of Lemma 9.9, Lemma 3.17 and Proposition 6.2 at `y`), and
  `G_β(s, ·)² ≤ s^{-d/2} G_{2α}(s, ·)` (`gaussianDecay_sq_le_mul`);
* "another application of Hölder's inequality", in `r`, with
  `r^{d+1} e^{-βr²/4} r^m = (r^{2m+d+1} e^{-(β−α)r²/2})^{1/2} (r^{d+1} e^{-2αr²/4})^{1/2}`;
* "Step 1 of the proof of Lemma 8.19" again, the identity (8.61) at `2α` on `(0, ∞)`, and the
  Gaussian convolution (8.62) (`lintegral_heatKernel_mul_gaussianDecay`). -/
theorem exists_printed_holder (hd : 1 ≤ d) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Vec d → ℝ) (x y : Vec d) (t s A : ℝ), 0 < t → 0 < s → 0 ≤ A →
      AEStronglyMeasurable F volume → (∀ z, 0 ≤ F z) →
      (∀ r : ℝ, 1 ≤ r → (volume (ball y (r * Real.sqrt t)))⁻¹ *
          ∫⁻ z in ball y (r * Real.sqrt t), ENNReal.ofReal (F z ^ 2) ≤
            ENNReal.ofReal ((A * r ^ m) ^ 2)) →
      Integrable (fun z => F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z)) ∧
      ∫ z, F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z) ≤
        C * A * Real.sqrt (s ^ (-(d : ℝ) / 2) * gaussianDecay (2 * α) (t + s) (y - x)) := by
  have hβ : 0 < β := hα.trans hαβ
  have h2α : 0 < 2 * α := by positivity
  obtain ⟨Cb, Cb', -, hCb', hLb⟩ := heatKernel_layerCake d β hd hβ
  obtain ⟨Ca, Ca', hCa, -, hLa⟩ := heatKernel_layerCake d (2 * α) hd h2α
  set c : ℝ := (β - α) / 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  set n : ℕ := 2 * m + (d + 1) with hn
  set U : ℝ → ℝ := fun r => r ^ n * Real.exp (-c * r ^ 2) with hU
  set W : ℝ → ℝ := fun r => r ^ (d + 1) * Real.exp (-(2 * α * r ^ 2) / 4) with hW
  set IU : ℝ≥0∞ := ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (U r) with hIU
  have hIU : IU ≠ ⊤ := (lintegral_radialWeight_lt_top_l99 hc n).ne
  set CU : ℝ := IU.toReal with hCU
  have hCU0 : 0 ≤ CU := ENNReal.toReal_nonneg
  set Kβ : ℝ := (4 * Real.pi / β) ^ ((d : ℝ) / 2) with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  set C₀ : ℝ := Kβ * Cb' * Real.sqrt CU * Real.sqrt (1 / Ca) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨C₀ + 1, by linarith, fun F x y t s A ht hs hA hFm hF0 hFL => ?_⟩
  set Gs : Vec d → ℝ := fun z => gaussianDecay β s (x - z) with hGs
  set G2 : Vec d → ℝ := fun z => gaussianDecay (2 * α) s (z - x) with hG2
  have hGsc : Continuous Gs := (continuous_gaussianDecay_l99 β s).comp (continuous_const.sub
      continuous_id)
  have hG2c : Continuous G2 := (continuous_gaussianDecay_l99 _ s).comp (continuous_id.sub
      continuous_const)
  have hGs0 : ∀ z, 0 ≤ Gs z := fun z => (gaussianDecay_pos hs _).le
  have hG20 : ∀ z, 0 ≤ G2 z := fun z => (gaussianDecay_pos hs _).le
  set S : ℝ := s ^ (-(d : ℝ) / 2) with hS
  have hS0 : 0 ≤ S := Real.rpow_nonneg hs.le _
  have hGsq : ∀ z, Gs z ^ 2 ≤ S * G2 z := fun z => by
    have h := gaussianDecay_sq_le_mul (d := d) (α := α) (α' := β) hαβ.le hs (x - z)
    simpa only [hGs, hG2, gaussianDecay_sub_comm (2 * α) s x z] using h
  -- the function of the layer cake and a measurable version
  set f : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (F z * Gs z) with hf
  have hFae := hFm.aemeasurable
  set F₀ := hFae.mk F
  have hF₀m : Measurable F₀ := hFae.measurable_mk
  set f₀ : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (F₀ z * Gs z) with hf₀
  have hf₀m : Measurable f₀ := ENNReal.measurable_ofReal.comp (hF₀m.mul hGsc.measurable)
  have hff₀ : f₀ =ᵐ[volume] f := hFae.ae_eq_mk.mono fun z hz => by
    show ENNReal.ofReal (F₀ z * Gs z) = ENNReal.ofReal (F z * Gs z)
    rw [hz]
  -- the layer cake (8.61) at `β` on `(1, ∞)`
  have hL1 := (hLb t ht f₀ hf₀m y).2
  have hL1' : ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (t / β) (y - w)) * f w ≤
      ENNReal.ofReal Cb' * ∫⁻ r in Ioi (1 : ℝ),
        ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
          ((volume (ball y (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball y (r * Real.sqrt t), f w) := by
    have e1 : ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (t / β) (y - w)) * f w =
        ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (t / β) (y - w)) * f₀ w :=
      lintegral_congr_ae (hff₀.mono fun w hw => by
        show _ * f w = _ * f₀ w
        rw [hw])
    have e2 : ∀ r : ℝ, ∫⁻ w in ball y (r * Real.sqrt t), f w =
        ∫⁻ w in ball y (r * Real.sqrt t), f₀ w := fun r =>
      lintegral_congr_ae (ae_restrict_of_ae (hff₀.mono fun w hw => hw.symm))
    simp only [e1, e2]
    exact hL1
  -- the layer cake (8.61) at `2α` on `(0, ∞)` and the Gaussian convolution (8.62)
  set Q : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (W r) *
    ((volume (ball y (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball y (r * Real.sqrt t), ENNReal.ofReal
        (G2 w))
    with hQ
  have hQm : Measurable Q := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul (measurable_ballAverage_l99 y t _)
    simp only [hW]
    fun_prop
  have hQ0 : ∫⁻ r in Ioi (0 : ℝ), Q r =
      ENNReal.ofReal (1 / Ca) * ENNReal.ofReal (gaussianDecay (2 * α) (t + s) (y - x)) := by
    have hG2m : Measurable fun w => ENNReal.ofReal (G2 w) :=
      ENNReal.measurable_ofReal.comp hG2c.measurable
    have h := (hLa t ht (fun w => ENNReal.ofReal (G2 w)) hG2m y).1
    have hconv := lintegral_heatKernel_mul_gaussianDecay (d := d) h2α ht hs x y
    rw [hconv] at h
    rw [h, ← mul_assoc, ← ENNReal.ofReal_mul (one_div_pos.2 hCa).le, one_div_mul_cancel hCa.ne',
      ENNReal.ofReal_one, one_mul]
  -- the pointwise bound in `r`, Hölder on each ball
  have hpt : ∀ r : ℝ, 1 < r →
      ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
          ((volume (ball y (r * Real.sqrt t)))⁻¹ * ∫⁻ w in ball y (r * Real.sqrt t), f w) ≤
        ENNReal.ofReal A * (ENNReal.ofReal (Real.sqrt (U r)) *
          (ENNReal.ofReal S * Q r) ^ (1 / 2 : ℝ)) := by
    intro r hr
    have hr0 : 0 < r := by linarith
    set B := ball y (r * Real.sqrt t)
    set v := (volume B)⁻¹
    have hFB : v * ∫⁻ w in B, ENNReal.ofReal (F w) ^ (2 : ℝ) ≤ ENNReal.ofReal ((A * r ^ m) ^
        2) := by
      refine le_trans (le_of_eq ?_) (hFL r hr.le)
      congr 1
      refine lintegral_congr fun w => ?_
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (hF0 w)]
    have hGB : v * ∫⁻ w in B, ENNReal.ofReal (Gs w) ^ (2 : ℝ) ≤
        ENNReal.ofReal S * (v * ∫⁻ w in B, ENNReal.ofReal (G2 w)) := by
      have : ∫⁻ w in B, ENNReal.ofReal (Gs w) ^ (2 : ℝ) ≤
          ENNReal.ofReal S * ∫⁻ w in B, ENNReal.ofReal (G2 w) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun w => ?_
        rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (hGs0 w), ← ENNReal.ofReal_mul hS0]
        exact ENNReal.ofReal_le_ofReal (hGsq w)
      calc v * ∫⁻ w in B, ENNReal.ofReal (Gs w) ^ (2 : ℝ)
          ≤ v * (ENNReal.ofReal S * ∫⁻ w in B, ENNReal.ofReal (G2 w)) := by gcongr
        _ = _ := by ring
    have hH := ballAverage_mul_le_l99 B (f := fun w => ENNReal.ofReal (F w))
      (g := fun w => ENNReal.ofReal (Gs w))
      (ENNReal.measurable_ofReal.comp_aemeasurable hFae.restrict)
      (ENNReal.measurable_ofReal.comp hGsc.measurable).aemeasurable
    have hfB : ∫⁻ w in B, f w = ∫⁻ w in B, ENNReal.ofReal (F w) * ENNReal.ofReal (Gs w) :=
      lintegral_congr fun w => by
        show ENNReal.ofReal (F w * Gs w) = _
        rw [ENNReal.ofReal_mul (hF0 w)]
    have hArm : 0 ≤ A * r ^ m := mul_nonneg hA (pow_nonneg hr0.le _)
    have hsq1 : ENNReal.ofReal ((A * r ^ m) ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal (A * r ^ m) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hArm]
    have hball : v * ∫⁻ w in B, f w ≤
        ENNReal.ofReal (A * r ^ m) * (ENNReal.ofReal S * (v * ∫⁻ w in B, ENNReal.ofReal (G2 w))) ^
          (1 / 2 : ℝ) := by
      rw [hfB]
      refine hH.trans ?_
      rw [← hsq1]
      gcongr
    -- the weights: `r^{d+1} e^{-βr²/4} r^m = √U √W`
    have hU0 : 0 ≤ U r := by simp only [hU]; positivity
    have hW0 : 0 ≤ W r := by simp only [hW]; positivity
    have hwt : r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4) * r ^ m = Real.sqrt (U r) * Real.sqrt (W
        r) := by
      rw [← Real.sqrt_mul hU0]
      have he : Real.exp (-c * r ^ 2) * Real.exp (-(2 * α * r ^ 2) / 4) =
          Real.exp (-(β * r ^ 2) / 4) * Real.exp (-(β * r ^ 2) / 4) := by
        rw [← Real.exp_add, ← Real.exp_add, hcdef]
        congr 1
        ring
      have hUW : U r * W r = (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4) * r ^ m) ^ 2 := by
        simp only [hU, hW, hn]
        calc r ^ (2 * m + (d + 1)) * Real.exp (-c * r ^ 2) * (r ^ (d + 1) * Real.exp
            (-(2 * α * r ^ 2) / 4))
            = r ^ (2 * m + (d + 1)) * r ^ (d + 1) *
                (Real.exp (-c * r ^ 2) * Real.exp (-(2 * α * r ^ 2) / 4)) := by ring
          _ = _ := by rw [he]; ring
      rw [hUW, Real.sqrt_sq (by positivity)]
    have hsW : ENNReal.ofReal (Real.sqrt (W r)) = ENNReal.ofReal (W r) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hW0 (by norm_num), Real.sqrt_eq_rpow]
    calc ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) * (v * ∫⁻ w in B, f w)
        ≤ ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
            (ENNReal.ofReal (A * r ^ m) *
              (ENNReal.ofReal S * (v * ∫⁻ w in B, ENNReal.ofReal (G2 w))) ^ (1 / 2 : ℝ)) := by
          gcongr
      _ = ENNReal.ofReal A * (ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4) * r ^ m) *
            (ENNReal.ofReal S * (v * ∫⁻ w in B, ENNReal.ofReal (G2 w))) ^ (1 / 2 : ℝ)) := by
          rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ (d + 1) *
            Real.exp (-(β * r ^ 2) / 4))]
          ring
      _ = ENNReal.ofReal A * (ENNReal.ofReal (Real.sqrt (U r)) *
            (ENNReal.ofReal S * Q r) ^ (1 / 2 : ℝ)) := by
          rw [hwt, ENNReal.ofReal_mul (Real.sqrt_nonneg _), hsW, mul_assoc,
            ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          show _ = ENNReal.ofReal A * (ENNReal.ofReal (Real.sqrt (U r)) * (ENNReal.ofReal S *
            (ENNReal.ofReal (W r) * (v * ∫⁻ w in B, ENNReal.ofReal (G2 w)))) ^ (1 / 2 : ℝ))
          ring
  -- Hölder in `r`
  have hHr : ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (Real.sqrt (U r)) *
        (ENNReal.ofReal S * Q r) ^ (1 / 2 : ℝ) ≤
      IU ^ (1 / 2 : ℝ) * (ENNReal.ofReal S * ∫⁻ r in Ioi (1 : ℝ), Q r) ^ (1 / 2 : ℝ) := by
    have hm1 : AEMeasurable (fun r => ENNReal.ofReal (Real.sqrt (U r))) (volume.restrict
        (Ioi 1)) := by
      refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
      simp only [hU]
      fun_prop
    have hm2 : AEMeasurable (fun r => (ENNReal.ofReal S * Q r) ^ (1 / 2 : ℝ))
        (volume.restrict (Ioi 1)) :=
      ((hQm.const_mul _).pow_const _).aemeasurable
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioi (1 : ℝ)))
      Real.HolderConjugate.two_two hm1 hm2
    refine h.trans (le_of_eq ?_)
    congr 1
    · congr 1
      refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun r (hr : 1 < r) => ?_))
      have hr0 : 0 < r := by linarith
      have hU0 : 0 ≤ U r := by simp only [hU]; positivity
      show ENNReal.ofReal (Real.sqrt (U r)) ^ (2 : ℝ) = ENNReal.ofReal (U r)
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hU0]
    · congr 1
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun r => ?_
      rw [← ENNReal.rpow_mul]
      norm_num
  -- assembly
  have hint_pt : ∀ z, F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z) =
      Kβ * (euclideanHeatKernel (t / β) (y - z) * (F z * Gs z)) := fun z => by
    rw [gaussianDecay_eq_mul_euclideanHeatKernel hβ ht, euclideanHeatKernel_sub_comm]
    simp only [hGs, hKβ]
    ring
  have hnn : ∀ z, 0 ≤ F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z) := fun z =>
    mul_nonneg (mul_nonneg (hF0 z) (gaussianDecay_pos ht _).le) (gaussianDecay_pos hs _).le
  have hlin : ∫⁻ z, ENNReal.ofReal (F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z)) =
      ENNReal.ofReal Kβ * ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (t / β) (y - w)) * f w := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [hint_pt, ENNReal.ofReal_mul hKβ0,
      ENNReal.ofReal_mul (euclideanHeatKernel_pos' (div_pos ht hβ) _).le]
  set Gf : ℝ := gaussianDecay (2 * α) (t + s) (y - x) with hGf
  have hGf0 : 0 ≤ Gf := (gaussianDecay_pos (add_pos ht hs) _).le
  have hQ1 : ∫⁻ r in Ioi (1 : ℝ), Q r ≤ ENNReal.ofReal (1 / Ca) * ENNReal.ofReal Gf := by
    rw [← hQ0]
    exact lintegral_mono_set (Ioi_subset_Ioi zero_le_one)
  have hmain : ∫⁻ z, ENNReal.ofReal (F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z)) ≤
      ENNReal.ofReal (C₀ * A * Real.sqrt (S * Gf)) := by
    rw [hlin]
    calc ENNReal.ofReal Kβ * ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (t / β) (y - w)) * f w
        ≤ ENNReal.ofReal Kβ * (ENNReal.ofReal Cb' * ∫⁻ r in Ioi (1 : ℝ),
            ENNReal.ofReal A * (ENNReal.ofReal (Real.sqrt (U r)) *
              (ENNReal.ofReal S * Q r) ^ (1 / 2 : ℝ))) := by
          exact mul_le_mul_right (hL1'.trans (mul_le_mul_right
            (setLIntegral_mono' measurableSet_Ioi fun r hr => hpt r hr) _)) _
      _ = ENNReal.ofReal Kβ * ENNReal.ofReal Cb' * ENNReal.ofReal A *
            ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (Real.sqrt (U r)) *
              (ENNReal.ofReal S * Q r) ^ (1 / 2 : ℝ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          ring
      _ ≤ ENNReal.ofReal Kβ * ENNReal.ofReal Cb' * ENNReal.ofReal A *
            (IU ^ (1 / 2 : ℝ) * (ENNReal.ofReal S * (ENNReal.ofReal (1 / Ca) * ENNReal.ofReal Gf)) ^
              (1 / 2 : ℝ)) := by
          exact mul_le_mul_right (hHr.trans (mul_le_mul_right
            (ENNReal.rpow_le_rpow (mul_le_mul_right hQ1 _) (by norm_num)) _)) _
      _ = ENNReal.ofReal (C₀ * A * Real.sqrt (S * Gf)) := by
          have hIU' : IU = ENNReal.ofReal CU := (ENNReal.ofReal_toReal hIU).symm
          have hCa0 : (0 : ℝ) ≤ 1 / Ca := (one_div_pos.2 hCa).le
          rw [hIU', ← ENNReal.ofReal_mul hCa0, ← ENNReal.ofReal_mul hS0,
            ENNReal.ofReal_rpow_of_nonneg hCU0 (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hS0 (mul_nonneg hCa0 hGf0)) (by norm_num),
            ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg CU), ← ENNReal.ofReal_mul hKβ0,
            ← ENNReal.ofReal_mul (mul_nonneg hKβ0 hCb'.le),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hKβ0 hCb'.le) hA)]
          congr 1
          rw [hC₀, show S * (1 / Ca * Gf) = 1 / Ca * (S * Gf) by ring, Real.sqrt_mul hCa0 (S * Gf)]
          ring
  have hmeas : AEStronglyMeasurable
      (fun z => F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z)) volume :=
    (hFm.mul ((continuous_gaussianDecay_l99 β t).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable).mul hGsc.aestronglyMeasurable
  have hint : Integrable (fun z => F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z)) :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).2
      (hmain.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  have hle : ∫ z, F z * gaussianDecay β t (z - y) * gaussianDecay β s (x - z) ≤
      C₀ * A * Real.sqrt (S * Gf) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC₀0 hA) (Real.sqrt_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]
    exact hmain
  refine hle.trans ?_
  have : 0 ≤ A * Real.sqrt (S * Gf) := by positivity
  nlinarith

/-! ## The `L̲²` bound of `f` on the balls `B_{r√t}(y)` (AKM.txt 22528-22531: "By Lemma 3.17,
Proposition 6.2 and the fact that `Y_σ(y) ⩽ t^{1/2}`, we have that
`‖f‖_{L̲²(B_{rt^{1/2}}(y))} ⩽ C(r t^{1/2})^{1-δ(d-σ)}`") -/

/-- **The `L̲²` bound of one entry of `f` on `B_{r√t}(y)`**, `r ≥ 1`, with the centring of the
print: the mean on `B_{√t}(y)` (the `S̃_{e_k}`, print slip Q3) or the heat average
`(g ∗ Φ(t, ·))(y)` (the `φ̃_{e_k}`). For `t ≥ X²` and the bound (3.85) / (6.8) of `g` at `y` above
`X`: `⨍_{B_{r√t}(y)} (g − c)² ≤ C r^{d+2} (K √t^{1-θ})²`, `C(d)`. The oscillation on `B_{r√t}(y)` is
the print's `C(r√t)^{1-θ}`; moving the centring constant from the ball `B_{r√t}(y)` to `B_{√t}(y)`
(`setAverage_sq_sub_ballAverage_le`) and to the heat average
(`exists_heatAverage_sub_ballAverage_sq_le`) costs the factor `r^{d+1}` (Filled gap: the print does
not write the centring; the power of `r` is absorbed by the Gaussian weight in
`exists_printed_holder`). -/
theorem exists_ballAverage_sq_sub_le_l99 (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec d → ℝ) (y : Vec d) (X θ K t : ℝ), 0 < θ → θ ≤ 1 → 0 ≤ K →
      0 < X → X ^ 2 ≤ t → L2OscillationAbove g y X θ K →
      ∀ c ∈ ({(⨍ z in ball y (Real.sqrt t), g z), heatKernelConvolution t g y} : Set ℝ),
      ∀ r : ℝ, 1 ≤ r →
      (volume (ball y (r * Real.sqrt t)))⁻¹ * ∫⁻ z in ball y (r * Real.sqrt t),
          ENNReal.ofReal ((g z - c) ^ 2) ≤
        ENNReal.ofReal (C * r ^ (d + 2) * (K * Real.sqrt t ^ (1 - θ)) ^ 2) := by
  obtain ⟨C₂, hC₂, h₂⟩ := exists_heatAverage_sub_ballAverage_sq_le (d := d) hd
  refine ⟨8 + 2 * C₂, by positivity, fun g y X θ K t hθ0 hθ1 hK hX hXt hg c hc r hr => ?_⟩
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hXt
  have hρ : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hXρ : X ≤ Real.sqrt t := Real.le_sqrt_of_sq_le hXt
  set ρ := Real.sqrt t with hρdef
  set R := r * ρ with hRdef
  have hR : 0 < R := by positivity
  have hρR : ρ ≤ R := le_mul_of_one_le_left hρ.le hr
  have hXR : X ≤ R := hXρ.trans hρR
  set Q := (K * ρ ^ (1 - θ)) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := sq_nonneg _
  obtain ⟨hgR, hosc⟩ := hg R hXR
  have hA : ⨍ z in ball y R, (g z - ⨍ w in ball y R, g w) ^ 2 ≤ (K * R ^ (1 - θ)) ^ 2 :=
    (Real.sqrt_le_left (by positivity)).1 hosc
  have hshift := setAverage_sq_sub_ballAverage_le hρ hρR hgR hA
  -- `2 (1 + (R/ρ)^d) (K R^{1-θ})² ≤ 4 r^{d+2} Q`
  have hRρ : R / ρ = r := by rw [hRdef]; field_simp
  have hr1 : r ^ (1 - θ) ≤ r := by
    calc r ^ (1 - θ) ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
      _ = r := Real.rpow_one r
  have hKR : (K * R ^ (1 - θ)) ^ 2 ≤ r ^ 2 * Q := by
    have h0 : 0 ≤ r ^ (1 - θ) := Real.rpow_nonneg (by linarith) _
    calc (K * R ^ (1 - θ)) ^ 2 = (r ^ (1 - θ)) ^ 2 * Q := by
          rw [hRdef, Real.mul_rpow (by linarith) hρ.le, hQ]
          ring
      _ ≤ r ^ 2 * Q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hr1 2) hQ0
  have hrd : 1 + r ^ d ≤ 2 * r ^ d := by
    have : 1 ≤ r ^ d := one_le_pow₀ hr
    linarith
  have hm : ⨍ z in ball y R, (g z - ⨍ w in ball y ρ, g w) ^ 2 ≤ 4 * r ^ (d + 2) * Q := by
    refine hshift.trans ?_
    rw [hRρ]
    calc 2 * (1 + r ^ d) * (K * R ^ (1 - θ)) ^ 2 ≤ 2 * (2 * r ^ d) * (r ^ 2 * Q) := by
          gcongr
      _ = 4 * r ^ (d + 2) * Q := by ring
  have hint : ∀ c' : ℝ, IntegrableOn (fun z => (g z - c') ^ 2) (ball y R) := fun c' => by
    have : IsFiniteMeasure (volume.restrict (ball y R)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_lt_top y R).ne
    exact (hgR.sub (memLp_const c')).integrable_sq
  have hconv : ∀ c' : ℝ, (volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal ((g z - c') ^ 2) =
      ENNReal.ofReal (⨍ z in ball y R, (g z - c') ^ 2) := fun c' =>
    (ofReal_setAverage_ball_eq y hR (hint c') fun _ => sq_nonneg _).symm
  have hC4 : 4 * r ^ (d + 2) * Q ≤ (8 + 2 * C₂) * r ^ (d + 2) * Q := by
    have : 0 ≤ r ^ (d + 2) * Q := mul_nonneg (pow_nonneg (by linarith) _) hQ0
    nlinarith
  rcases hc with rfl | hc
  · rw [hconv]
    exact ENNReal.ofReal_le_ofReal (hm.trans hC4)
  · rw [Set.mem_singleton_iff] at hc
    subst hc
    set m := ⨍ w in ball y ρ, g w
    set c := heatKernelConvolution t g y
    have hmc : (m - c) ^ 2 ≤ C₂ * Q := by
      rw [show (m - c) ^ 2 = (c - m) ^ 2 by ring]
      exact h₂ g y X θ K t hθ0 hθ1 hK hX hXt hg
    have hV0 : volume (ball y R) ≠ 0 := (volume_ball_pos y hR).ne'
    have hVt : volume (ball y R) ≠ ⊤ := (volume_ball_lt_top y R).ne
    have hpt : ∀ z, ENNReal.ofReal ((g z - c) ^ 2) ≤
        ENNReal.ofReal (2 * (g z - m) ^ 2) + ENNReal.ofReal (2 * (m - c) ^ 2) := fun z => by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (g z - m - (m - c))])
    calc (volume (ball y R))⁻¹ * ∫⁻ z in ball y R, ENNReal.ofReal ((g z - c) ^ 2)
        ≤ (volume (ball y R))⁻¹ * ∫⁻ z in ball y R,
            (ENNReal.ofReal (2 * (g z - m) ^ 2) + ENNReal.ofReal (2 * (m - c) ^ 2)) := by
          gcongr with z
          exact hpt z
      _ = ENNReal.ofReal 2 * ((volume (ball y R))⁻¹ * ∫⁻ z in ball y R,
            ENNReal.ofReal ((g z - m) ^ 2)) + ENNReal.ofReal (2 * (m - c) ^ 2) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const, mul_add]
          congr 1
          · have e : ∫⁻ z in ball y R, ENNReal.ofReal (2 * (g z - m) ^ 2) =
                ENNReal.ofReal 2 * ∫⁻ z in ball y R, ENNReal.ofReal ((g z - m) ^ 2) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              exact lintegral_congr fun z => ENNReal.ofReal_mul zero_le_two
            rw [e]
            ring
          · rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
      _ ≤ ENNReal.ofReal ((8 + 2 * C₂) * r ^ (d + 2) * Q) := by
          rw [hconv]
          have hq : 0 ≤ 4 * r ^ (d + 2) * Q :=
            mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) _)) hQ0
          refine (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal hm) _)
            (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmc zero_le_two))).trans ?_
          rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (mul_nonneg zero_le_two hq)
            (mul_nonneg zero_le_two (mul_nonneg hC₂.le hQ0))]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : C₂ * Q ≤ C₂ * r ^ (d + 2) * Q := by
            have : 1 ≤ r ^ (d + 2) := one_le_pow₀ hr
            have := mul_le_mul_of_nonneg_left this (mul_nonneg hC₂.le hQ0)
            nlinarith
          nlinarith

/-- **The Gaussian integral of `f` in Step 1** (AKM.txt 22521-22562, the printed order): for a
finite family `g_ι` of entries of the correctors and flux correctors, each with the bound (3.85) /
(6.8) at `y` above `X` (Lemma 3.17, Proposition 6.2), `t ≥ X²`, and the centring constants of the
print (`c_ι` the mean on `B_{√t}(y)` or the heat average at `y`), `f = Σ_ι |g_ι − c_ι|` satisfies
`∫ f(z) G_β(t, z − y) G_β(s, x − z) dz ≤ C #ι K √t^{1-θ} (s^{-d/2} G_{2α}(t + s, y − x))^{1/2}`.
The `L̲²` bound of `f` on `B_{r√t}(y)` (`exists_ballAverage_sq_sub_le_l99`, with
`(Σ_ι |a_ι|)² ≤ #ι Σ_ι a_ι²`), then `exists_printed_holder`. -/
theorem exists_step1_f_bound (hd : 1 ≤ d) {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (g : ι → Vec d → ℝ) (c : ι → ℝ) (x y : Vec d)
      (X θ K t s : ℝ), 0 < θ → θ ≤ 1 → 0 ≤ K → 0 < X → X ^ 2 ≤ t → 0 < s →
      (∀ i, L2OscillationAbove (g i) y X θ K) →
      (∀ i, c i ∈ ({(⨍ z in ball y (Real.sqrt t), g i z), heatKernelConvolution t (g i) y} :
        Set ℝ)) →
      Integrable (fun z => (∑ i, |g i z - c i|) * gaussianDecay β t (z - y) *
        gaussianDecay β s (x - z)) ∧
      ∫ z, (∑ i, |g i z - c i|) * gaussianDecay β t (z - y) * gaussianDecay β s (x - z) ≤
        C * (Fintype.card ι : ℝ) * (K * Real.sqrt t ^ (1 - θ)) *
          Real.sqrt (s ^ (-(d : ℝ) / 2) * gaussianDecay (2 * α) (t + s) (y - x)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_ballAverage_sq_sub_le_l99 (d := d) hd
  obtain ⟨C₂, hC₂, h₂⟩ := exists_printed_holder (d := d) hd hα hαβ (2 * (d + 2))
  refine ⟨C₂ * Real.sqrt C₁, by positivity, fun ι _ g c x y X θ K t s hθ0 hθ1 hK hX hXt hs hg hc =>
      ?_⟩
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hXt
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set Q : ℝ := K * Real.sqrt t ^ (1 - θ) with hQ
  have hQ0 : 0 ≤ Q := mul_nonneg hK (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  set F : Vec d → ℝ := fun z => ∑ i, |g i z - c i| with hF
  have hF0 : ∀ z, 0 ≤ F z := fun z => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hFm : AEStronglyMeasurable F volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      ((hg i).aestronglyMeasurable.sub aestronglyMeasurable_const).norm
  set A : ℝ := N * Real.sqrt C₁ * Q with hA
  have hA0 : 0 ≤ A := by positivity
  have hball : ∀ r : ℝ, 1 ≤ r → (volume (ball y (r * Real.sqrt t)))⁻¹ *
      ∫⁻ z in ball y (r * Real.sqrt t), ENNReal.ofReal (F z ^ 2) ≤
        ENNReal.ofReal ((A * r ^ (2 * (d + 2))) ^ 2) := by
    intro r hr
    set B := ball y (r * Real.sqrt t)
    have hpt : ∀ z, ENNReal.ofReal (F z ^ 2) ≤
        ENNReal.ofReal N * ∑ i, ENNReal.ofReal ((g i z - c i) ^ 2) := fun z => by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _), ← ENNReal.ofReal_mul hN0]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |g i z - c i|)
      simp only [Finset.card_univ, sq_abs] at h
      exact h
    have hmeas : ∀ i, AEMeasurable (fun z => ENNReal.ofReal ((g i z - c i) ^ 2))
        (volume.restrict B) := fun i =>
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (((hg i).aestronglyMeasurable.aemeasurable.sub aemeasurable_const).pow_const 2)).restrict
    calc (volume B)⁻¹ * ∫⁻ z in B, ENNReal.ofReal (F z ^ 2)
        ≤ (volume B)⁻¹ * ∫⁻ z in B, ENNReal.ofReal N * ∑ i, ENNReal.ofReal ((g i z - c i) ^ 2) := by
          gcongr with z
          exact hpt z
      _ = ENNReal.ofReal N * ∑ i, (volume B)⁻¹ * ∫⁻ z in B, ENNReal.ofReal ((g i z - c i) ^ 2) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_finsetSum' _ fun i _ => hmeas i, Finset.mul_sum, Finset.mul_sum,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ ENNReal.ofReal N * ∑ _i : ι, ENNReal.ofReal (C₁ * r ^ (d + 2) * Q ^ 2) := by
          gcongr with i
          exact h₁ (g i) y X θ K t hθ0 hθ1 hK hX hXt (hg i) (c i) (hc i) r hr
      _ = ENNReal.ofReal (N * (N * (C₁ * r ^ (d + 2) * Q ^ 2))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul hN0, ← ENNReal.ofReal_mul hN0]
      _ ≤ ENNReal.ofReal ((A * r ^ (2 * (d + 2))) ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hr1 : r ^ (d + 2) ≤ (r ^ (2 * (d + 2))) ^ 2 := by
            rw [← pow_mul]
            exact pow_le_pow_right₀ hr (by omega)
          have e : (A * r ^ (2 * (d + 2))) ^ 2 = N * (N *
              (C₁ * (r ^ (2 * (d + 2))) ^ 2 * Q ^ 2)) := by
            rw [hA, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₁.le]
            ring
          rw [e]
          gcongr
  obtain ⟨hint, hle⟩ := h₂ F x y t s A ht hs hA0 hFm hF0 hball
  refine ⟨hint, hle.trans (le_of_eq ?_)⟩
  rw [hA]
  ring

/-- **From (9.42) to (9.40)** (AKM.txt 22545-22562 and the L99-ts repair, its second use of
`t ≤ s`): `(s^{-d/2} G_{2α}(t + s, u))^{1/2} ≤ 2^{d/4} (t + s)^{-d/2} e^{-α|u|²/(4(t+s))}` for
`0 < t ≤ s`. -/
theorem sqrt_gaussian_le_l99 {α t s : ℝ} (ht : 0 < t) (hts : t ≤ s) (u : Vec d) :
    Real.sqrt (s ^ (-(d : ℝ) / 2) * gaussianDecay (2 * α) (t + s) u) ≤
      2 ^ ((d : ℝ) / 4) * ((t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq u) / (4 * (t + s)))) := by
  have hs : 0 < s := ht.trans_le hts
  have hts' : 0 < t + s := by linarith
  have hE : Real.exp (-(2 * α * euclideanSq u) / (4 * (t + s))) =
      Real.exp (-(α * euclideanSq u) / (4 * (t + s))) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hP : s ^ (-(d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2) =
      (s ^ (-(d : ℝ) / 4) * (t + s) ^ (-(d : ℝ) / 4)) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hs.le,
      ← Real.rpow_mul hts'.le]
    norm_num
    ring_nf
  unfold gaussianDecay
  rw [hE, show s ^ (-(d : ℝ) / 2) * ((t + s) ^ (-(d : ℝ) / 2) *
      Real.exp (-(α * euclideanSq u) / (4 * (t + s))) ^ 2) =
      (s ^ (-(d : ℝ) / 4) * (t + s) ^ (-(d : ℝ) / 4) *
        Real.exp (-(α * euclideanSq u) / (4 * (t + s)))) ^ 2 by rw [← mul_assoc, hP]; ring,
    Real.sqrt_sq (by positivity)]
  -- `s^{-d/4} ≤ 2^{d/4} (t + s)^{-d/4}`
  have hs4 : s ^ (-(d : ℝ) / 4) ≤ 2 ^ ((d : ℝ) / 4) * (t + s) ^ (-(d : ℝ) / 4) := by
    have h2 : t + s ≤ 2 * s := by linarith
    have hd4 : 0 ≤ (d : ℝ) / 4 := by positivity
    rw [show -(d : ℝ) / 4 = -((d : ℝ) / 4) by ring, Real.rpow_neg hs.le, Real.rpow_neg hts'.le,
      ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hts' _),
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hs _), ← Real.mul_rpow hs.le zero_le_two]
    exact Real.rpow_le_rpow hts'.le (by linarith) hd4
  have hq : (t + s) ^ (-(d : ℝ) / 4) * (t + s) ^ (-(d : ℝ) / 4) = (t + s) ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add hts']
    ring_nf
  calc s ^ (-(d : ℝ) / 4) * (t + s) ^ (-(d : ℝ) / 4) * Real.exp (-(α * euclideanSq u) /
      (4 * (t + s)))
      ≤ 2 ^ ((d : ℝ) / 4) * (t + s) ^ (-(d : ℝ) / 4) * (t + s) ^ (-(d : ℝ) / 4) *
          Real.exp (-(α * euclideanSq u) / (4 * (t + s))) := by
        gcongr
    _ = _ := by rw [mul_assoc (2 ^ _), hq]; ring

/-! ## The gradient of a corrector against a Gaussian -/

/-- **`∇φ_e` against a Gaussian centred at `y`**: for a corrector `φ` with the oscillation bound of
Lemma 3.17 at `y` above `X ≥ 1`, `z ↦ Φ(τ, z − y) (∂_iφ(z))²` is integrable for every `τ > 0`. The
Caccioppoli inequality (`corrector_grad_bound_of_correctorL2`, AKM 21428-21432) bounds
`‖∇φ‖_{L̲²(B_R(y))}` for `R ≥ X`, and the layer cake (8.61) integrates it against the Gaussian.
Filled gap (integrability; not printed): this justifies the splitting of the integral in Step 1 (the
print integrates by parts without comment). -/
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
  set M := euclideanNorm e + Lemma415Energy.caccioppoliRmsConstant d Λ * ((∑ j, |e j|) * 2 + max K 0
      * 2) with hM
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
