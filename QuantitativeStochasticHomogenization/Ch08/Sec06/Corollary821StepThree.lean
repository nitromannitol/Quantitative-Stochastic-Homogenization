import QuantitativeStochasticHomogenization.Ch08.Sec06.EllipticStepThree
import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821GreenBar
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma823
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Iteration
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatConvolutionMeasurability

/-!
# Section 8.6: Corollary 8.21, (8.75), the elliptic Step 3 for small radii

Armstrong–Kuusi–Mourrat, the proof of Corollary 8.21 (AKM.txt 21443–21445: "we can obtain (8.75)
from (8.74) by repeating the argument of Step 2 in the proof of Theorem 8.20 above, using the
(elliptic) `C^{1,1}` regularity estimate. The details are left to the reader."). The argument
repeated is Step 3 (AKM.txt 21270–21432); this module covers its small radii (21270–21420).
Filled gap: the details, deterministic, for a fixed coefficient field:

* `norm_sub_le_of_correctedAffine_ball`: the step from (8.93) to the bound on `∇Ḡ(x - y) - ξ`.
  If `u` is within `E` of `U` (in the application `U = Ḡ(· - y)`, `u = G(·, y) - c(y)`, and `E`
  the bound (8.74)), if `U` is within `T` of its first-order expansion `U(x) + p·(z - x)` on
  `B_ρ(x)`, and if `u` is within `A` (in `L̲²(B_ρ(x))`) of a corrected affine function
  `c + ξ·(z - x) + ∑ ξ_i φ_i`, with `‖φ_i - (φ_i)_{B_ρ(x)}‖ ⩽ B`, then
  `ρ ‖p - ξ‖ ⩽ K (E + T + A + d ‖ξ‖ B)`;
* `vectorRms_corrector_grad_le`: `‖∇φ_e‖_{L̲²(B_r(x))} ⩽ |e| + (C/r)(2r ∑|e_i| + B)` for a corrector
  with `‖φ_e - (φ_e)_{B_{2r}(x)}‖_{L̲²(B_{2r}(x))} ⩽ B` (Caccioppoli for `e·x + φ_e`; the factor
  `sup_e ‖∇φ_e‖` of Step 3);
* `abs_setAverage_sub_heatKernelConvolution_le`, `ae_abs_corrector_sub_heatKernelConvolution_le`:
  under (3.94) at `y` above `X ⩽ R/2`, the heat averages `(φ_{e_k} ∗ Φ(s, ·))(y)` for
  `√s ∈ [R/2, 3R/2]` are within `C|K|R^{1-θ}` of `(φ_{e_k})_{B_R(y)}`, and
  `|φ_{e_k}(z) - (φ_{e_k} ∗ Φ(|z - y|², ·))(y)| ⩽ C|K|R^{1-θ}` for almost every `z` with
  `R/2 ⩽ |z - y| ⩽ 3R/2` (the heat average at the variable scale `|z - y|²` of `F`, from (8.82));
* `vectorRms_sub_twoScaleGrad_le`: the end of Step 3 in elliptic form (AKM.txt 21374–21416: the
  bound on `∇P - ξ`, the comparison with `∇H`, and the final combination): with
  `p = ∇f(x - y)`, the `L̲²(B_r(x))` distance of `g` to
  `∇f(z - y) + ∑_k (∂_kf(z - y) ∇φ_k + (φ_k - h_k) ∇∂_kf(z - y))` (the gradient `∇F` of (8.75) for
  `f = Ḡ`, `h_k` the heat averages) is at most `‖g - ξ - ∑ ξ_k ∇φ_k‖ + |ξ - p| + d(L r + W M)
  + d(‖ξ - p‖ + L r) sup_k ‖∇φ_k‖`, if `|∂_kf(x - y) - ∂_kf(z - y)| ⩽ L r`, `|∇∂_kf(z - y)| ⩽ M`
  and `|φ_k - h_k| ⩽ W` on `B_r(x)`;
* `vectorRms_grad_sub_ellipticTwoScale_small_le`: Step 3 assembled (elliptic form), for radii
  `r ∈ [X, R^{1-δ₁}]`, `R = |x - y|`: with the `C^{1,1}` approximation `c + ξ·(z - x) + ∑ ξ_k φ_k`
  of
  `u` above `X` (Theorem 3.8 (iii)₁), (8.74) in the form `|f(z - y) - u(z)| ⩽ C_E R^{-δ} R^{2-d}`,
  bounds on the derivatives of `f` (`f = Ḡ`) on `B_{R/2}(x)` and (3.85), (3.94) at `x`, `y`,
  the `L̲²(B_r(x))` distance of `∇u` to `∇F` is at most `C R^{-e} R^{1-d}`,
  `e = min(θ', δ - θ', θ(1 - θ'), δ₁)`; the slope step is taken at the radius `ρ = R^{1-θ'}`;
* `measurable_heatKernelConvolution_euclideanSq`: for measurable `f`, the heat average at the
  variable scale, `z ↦ (f ∗ Φ(|z - y|², ·))(y)`, is measurable (the measurability of the last term
  of `∇F`).
-/

open MeasureTheory Set Filter
open QSH.Lemma415Energy QSH.Lemma415Iteration

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem isFiniteMeasure_ball_c821s (x : Vec d) (ρ : ℝ) :
    IsFiniteMeasure (volume.restrict (ball x ρ)) :=
  isFiniteMeasure_restrict.2 (volume_ball_lt_top x ρ).ne

private theorem abs_apply_le_euclideanNorm_c821s (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  have h1 : |v i| ≤ ‖v‖ := by
    have := norm_le_pi_norm v i
    rwa [Real.norm_eq_abs] at this
  exact h1.trans (norm_le_euclideanNorm' v)

private theorem abs_dot_le_c821s (p v : Vec d) :
    |dot p v| ≤ (∑ i, |p i|) * euclideanNorm v := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_apply_le_euclideanNorm_c821s v i) (abs_nonneg _)

/-- The linear function `z ↦ p·(z - x)` is in `L²(B_ρ(x))`. -/
private theorem memLp_dot_sub_c821s (p x : Vec d) (ρ : ℝ) :
    MemLp (fun z => dot p (z - x)) 2 (volume.restrict (ball x ρ)) := by
  have := isFiniteMeasure_ball_c821s x ρ
  have hc : Continuous (fun z : Vec d => dot p (z - x)) := by
    unfold dot
    fun_prop
  refine MemLp.of_bound hc.aestronglyMeasurable ((∑ i, |p i|) * |ρ|) ?_
  refine (ae_restrict_iff' (measurableSet_ball x ρ)).2 (ae_of_all _ fun z hz => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_dot_le_c821s p (z - x)).trans (mul_le_mul_of_nonneg_left ?_
    (Finset.sum_nonneg fun i _ => abs_nonneg _))
  exact (le_of_lt hz).trans (le_abs_self ρ)

/-- **An `L̲²` norm bounded by a constant**: `‖f‖_{L̲²(B_ρ(x))} ⩽ T` if `|f| ⩽ T` a.e. there. -/
theorem scalarRms_le_of_ae_abs_le_const {x : Vec d} {ρ T : ℝ} (hρ : 0 < ρ) (hT : 0 ≤ T)
    {f : Vec d → ℝ} (h : ∀ᵐ z ∂(volume.restrict (ball x ρ)), |f z| ≤ T) :
    scalarRms volume (ball x ρ) f ≤ T := by
  have := isFiniteMeasure_ball_c821s x ρ
  have hV : 0 < volume.real (ball x ρ) :=
    ENNReal.toReal_pos (volume_ball_pos x hρ).ne' (volume_ball_lt_top x ρ).ne
  unfold scalarRms
  rw [← Real.sqrt_sq hT]
  refine Real.sqrt_le_sqrt ?_
  rw [setAverage_eq, smul_eq_mul]
  have hI : ∫ z in ball x ρ, f z ^ 2 ≤ ∫ _z in ball x ρ, T ^ 2 :=
    integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg (f z)) (integrable_const _)
      (h.mono fun z hz => by nlinarith [abs_nonneg (f z), sq_abs (f z)])
  rw [setIntegral_const, smul_eq_mul] at hI
  calc (volume.real (ball x ρ))⁻¹ * ∫ z in ball x ρ, f z ^ 2
      ≤ (volume.real (ball x ρ))⁻¹ * (volume.real (ball x ρ) * T ^ 2) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hV.le)
    _ = T ^ 2 := by field_simp

/-- The `L̲²` norm of a finite sum is at most the sum of the norms. -/
private theorem scalarRms_sum_le_c821s {U : Set (Vec d)} {ι : Type*} (s : Finset ι)
    {f : ι → Vec d → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 (volume.restrict U)) :
    scalarRms volume U (fun z => ∑ i ∈ s, f i z) ≤ ∑ i ∈ s, scalarRms volume U (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold scalarRms
    simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hs : MemLp (fun z => ∑ i ∈ s, f i z) 2 (volume.restrict U) := by
      simpa [Finset.sum_apply] using
        memLp_finsetSum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (scalarRms_add_le (hf j (Finset.mem_insert_self j s)) hs).trans
      (add_le_add le_rfl (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- **The slope `ξ` against `∇Ḡ(x - y)`** (the step after (8.94) in Step 3, elliptic form). There
is `K` such that for `ρ > 0`, `x`, functions `U`, `u`, `φ_i`, slopes `p`, `ξ` and a constant `c`:
if `|U - u| ⩽ E` a.e. on `B_ρ(x)`, `|U(z) - U(x) - p·(z - x)| ⩽ T` on `B_ρ(x)`,
`‖u - (c + ξ·(z - x) + ∑ ξ_i φ_i)‖_{L̲²(B_ρ(x))} ⩽ A` and
`‖φ_i - (φ_i)_{B_ρ(x)}‖_{L̲²(B_ρ(x))} ⩽ B`,
then `ρ ‖p - ξ‖ ⩽ K (E + T + A + d ‖ξ‖ B)`. -/
theorem norm_sub_le_of_correctedAffine_ball :
    ∃ K : ℝ, 0 < K ∧ ∀ (x p ξ : Vec d) (ρ c E T A B : ℝ) (U u : Vec d → ℝ)
      (φ : Fin d → Vec d → ℝ), 0 < ρ → 0 ≤ E → 0 ≤ T → 0 ≤ B →
      MemLp u 2 (volume.restrict (ball x ρ)) →
      (∀ i, MemLp (φ i) 2 (volume.restrict (ball x ρ))) →
      (∀ᵐ z ∂(volume.restrict (ball x ρ)), |U z - u z| ≤ E) →
      (∀ z ∈ ball x ρ, |U z - U x - dot p (z - x)| ≤ T) →
      scalarRms volume (ball x ρ)
        (fun z => u z - (c + dot ξ (z - x) + ∑ i, ξ i * φ i z)) ≤ A →
      (∀ i, scalarRms volume (ball x ρ) (fun z => φ i z - ⨍ w in ball x ρ, φ i w) ≤ B) →
      ρ * ‖p - ξ‖ ≤ K * (E + T + A + d * ‖ξ‖ * B) := by
  obtain ⟨K, hK, h⟩ := norm_le_of_affine_eq_add (d := d)
  refine ⟨K, hK, fun x p ξ ρ c E T A B U u φ hρ hE hT hB hu hφ hUu hTay hA hφB => ?_⟩
  have := isFiniteMeasure_ball_c821s x ρ
  set av : Fin d → ℝ := fun i => ⨍ w in ball x ρ, φ i w with hav
  -- the two pieces
  set h₁ : Vec d → ℝ := fun z => (u z - (c + dot ξ (z - x) + ∑ i, ξ i * φ i z)) +
    (U x + dot p (z - x) - u z) with hh₁
  set h₂ : Vec d → ℝ := fun z => ∑ i, ξ i * (φ i z - av i) with hh₂
  have hψ : MemLp (fun z => c + dot ξ (z - x) + ∑ i, ξ i * φ i z) 2
      (volume.restrict (ball x ρ)) := by
    refine ((memLp_const c).add (memLp_dot_sub_c821s ξ x ρ)).add ?_
    simpa [Finset.sum_apply] using memLp_finsetSum Finset.univ
      (fun i _ => (hφ i).const_mul (ξ i))
  have hm₁a : MemLp (fun z => u z - (c + dot ξ (z - x) + ∑ i, ξ i * φ i z)) 2
      (volume.restrict (ball x ρ)) := hu.sub hψ
  have hm₁b : MemLp (fun z => U x + dot p (z - x) - u z) 2 (volume.restrict (ball x ρ)) :=
    ((memLp_const (U x)).add (memLp_dot_sub_c821s p x ρ)).sub hu
  have hm₁ : MemLp h₁ 2 (volume.restrict (ball x ρ)) := hm₁a.add hm₁b
  have hmi : ∀ i, MemLp (fun z => ξ i * (φ i z - av i)) 2 (volume.restrict (ball x ρ)) :=
    fun i => ((hφ i).sub (memLp_const (av i))).const_mul (ξ i)
  have hm₂ : MemLp h₂ 2 (volume.restrict (ball x ρ)) := by
    simpa [Finset.sum_apply, hh₂] using memLp_finsetSum Finset.univ (fun i _ => hmi i)
  -- the decomposition
  have hrep : ∀ᵐ z ∂(volume.restrict (ball x ρ)),
      dot (p - ξ) (z - x) + (U x - c - ∑ i, ξ i * av i) = h₁ z + h₂ z := by
    refine ae_of_all _ fun z => ?_
    simp only [hh₁, hh₂, mul_sub, Finset.sum_sub_distrib]
    have : dot (p - ξ) (z - x) = dot p (z - x) - dot ξ (z - x) := by
      unfold dot
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [this]
    ring
  have hmain := h (p - ξ) x ρ _ h₁ h₂ hρ hm₁ hm₂ hrep
  -- the bounds on the pieces
  have hb₁b : scalarRms volume (ball x ρ) (fun z => U x + dot p (z - x) - u z) ≤ E + T := by
    refine scalarRms_le_of_ae_abs_le_const hρ (by linarith) ?_
    filter_upwards [hUu, ae_restrict_mem (measurableSet_ball x ρ)] with z hz hzB
    have h2 := hTay z hzB
    rw [abs_le] at hz h2 ⊢
    constructor <;> linarith [hz.1, hz.2, h2.1, h2.2]
  have hb₁ : scalarRms volume (ball x ρ) h₁ ≤ A + (E + T) :=
    (scalarRms_add_le hm₁a hm₁b).trans (add_le_add hA hb₁b)
  have hb₂ : scalarRms volume (ball x ρ) h₂ ≤ d * ‖ξ‖ * B := by
    refine (scalarRms_sum_le_c821s Finset.univ (fun i _ => hmi i)).trans ?_
    have hi : ∀ i, scalarRms volume (ball x ρ) (fun z => ξ i * (φ i z - av i)) ≤ ‖ξ‖ * B := by
      intro i
      rw [scalarRms_const_mul]
      have hξi : |ξ i| ≤ ‖ξ‖ := by
        have := norm_le_pi_norm ξ i
        rwa [Real.norm_eq_abs] at this
      exact mul_le_mul hξi (hφB i) (scalarRms_nonneg _ _) (norm_nonneg _)
    calc ∑ i, scalarRms volume (ball x ρ) (fun z => ξ i * (φ i z - av i))
        ≤ ∑ _i : Fin d, ‖ξ‖ * B := Finset.sum_le_sum fun i _ => hi i
      _ = d * ‖ξ‖ * B := by simp [Finset.sum_const, Finset.card_univ]; ring
  calc ρ * ‖p - ξ‖ ≤ K * (scalarRms volume (ball x ρ) h₁ + scalarRms volume (ball x ρ) h₂) :=
        hmain
    _ ≤ K * (A + (E + T) + d * ‖ξ‖ * B) :=
        mul_le_mul_of_nonneg_left (add_le_add hb₁ hb₂) hK.le
    _ = K * (E + T + A + d * ‖ξ‖ * B) := by ring

/-! ## The gradient of a corrector -/

variable {Λ : ℝ}

/-- **`‖∇φ_e‖_{L̲²(B_r(x))}`** for a corrector `φ_e` (`-∇·a(e + ∇φ_e) = 0`) with
`‖φ_e - (φ_e)_{B_{2r}(x)}‖_{L̲²(B_{2r}(x))} ⩽ B`: Caccioppoli for `z ↦ e·z + φ_e(z)` gives
`‖∇φ_e‖_{L̲²(B_r(x))} ⩽ |e| + (C/r)(2r ∑_i |e_i| + B)`. -/
theorem vectorRms_corrector_grad_le (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) (x e : Vec d)
    {r B : ℝ} (hr : 0 < r) {φ : Vec d → ℝ} {Dφ : Vec d → Vec d}
    (hw : HasWeakGradient univ φ Dφ) (hφ : MemLp φ 2 (volume.restrict (ball x (2 * r))))
    (hDφ : ∀ i, MemLp (fun z => Dφ z i) 2 (volume.restrict (ball x (2 * r))))
    (hdiv : HasWeakDivergence univ (fun z => (a z).mulVec (e + Dφ z)) (fun _ => 0))
    (hosc : scalarRms volume (ball x (2 * r)) (fun z => φ z - ⨍ w in ball x (2 * r), φ w) ≤ B) :
    vectorRms volume (ball x r) Dφ ≤
      euclideanNorm e + caccioppoliRmsConstant d Λ / r * ((∑ i, |e i|) * (2 * r) + B) := by
  have hr2 : 0 < 2 * r := by linarith
  have := isFiniteMeasure_ball_c821s x (2 * r)
  set m := ⨍ w in ball x (2 * r), φ w with hm
  have hgrad : HasWeakGradient (ball x (2 * r)) (fun z => dot e z + φ z) (fun z => e + Dφ z) :=
    hasWeakGradient_mono (subset_univ _) (hasWeakGradient_add (hasWeakGradient_dot e) hw)
  have hv : MemLp (fun z => dot e z + φ z) 2 (volume.restrict (ball x (2 * r))) := by
    have h1 : MemLp (fun z => dot e (z - x) + dot e x) 2 (volume.restrict (ball x (2 * r))) :=
      (memLp_dot_sub_c821s e x (2 * r)).add (memLp_const _)
    have h2 : (fun z => dot e (z - x) + dot e x) = fun z => dot e z := by
      funext z
      unfold dot
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [h2] at h1
    exact h1.add hφ
  have hg : ∀ i, MemLp (fun z => (e + Dφ z) i) 2 (volume.restrict (ball x (2 * r))) :=
    fun i => (memLp_const (e i)).add (hDφ i)
  have hc := vectorRms_le_caccioppoli_of_solution hΛ a x hr hv hg hgrad
    (hdiv.mono' (subset_univ _)) (dot e x + m)
  -- the right side
  have hsplit : (fun z => dot e z + φ z - (dot e x + m)) =
      fun z => dot e (z - x) + (φ z - m) := by
    funext z
    have : dot e (z - x) = dot e z - dot e x := by
      unfold dot
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [this]
    ring
  have hlin : scalarRms volume (ball x (2 * r)) (fun z => dot e (z - x)) ≤
      (∑ i, |e i|) * (2 * r) := by
    refine scalarRms_le_of_ae_abs_le_const hr2
      (mul_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) hr2.le) ?_
    refine (ae_restrict_iff' (measurableSet_ball x (2 * r))).2 (ae_of_all _ fun z hz => ?_)
    exact (abs_dot_le_c821s e (z - x)).trans (mul_le_mul_of_nonneg_left (le_of_lt hz)
      (Finset.sum_nonneg fun i _ => abs_nonneg _))
  have hrhs : scalarRms volume (ball x (2 * r)) (fun z => dot e z + φ z - (dot e x + m)) ≤
      (∑ i, |e i|) * (2 * r) + B := by
    rw [hsplit]
    exact (scalarRms_add_le (memLp_dot_sub_c821s e x (2 * r)) (hφ.sub (memLp_const m))).trans
      (add_le_add hlin hosc)
  have hK0 : 0 ≤ caccioppoliRmsConstant d Λ / r :=
    div_nonneg (caccioppoliRmsConstant_nonneg d Λ) hr.le
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hrhs hK0)
  -- `∇φ = (e + ∇φ) - e`
  have h0 : volume (ball x r) ≠ 0 := (volume_ball_pos x hr).ne'
  have ht : volume (ball x r) ≠ ⊤ := (volume_ball_lt_top x r).ne
  have hsub : ball x r ⊆ ball x (2 * r) := fun z hz => by
    show euclideanNorm (z - x) < 2 * r
    have : euclideanNorm (z - x) < r := hz
    linarith
  have hF : MemLp (fun z => e + Dφ z) 2 (volume.restrict (ball x r)) :=
    (MemLp.of_eval fun i => hg i).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hE : MemLp (fun _ : Vec d => -e) 2 (volume.restrict (ball x r)) := by
    have := isFiniteMeasure_ball_c821s x r
    exact memLp_const _
  have htri := vectorRms_add_le h0 ht hF hE
  have heq : (fun z => e + Dφ z + -e) = Dφ := by
    funext z
    abel
  rw [heq, vectorRms_const h0 ht] at htri
  have hne : euclideanNorm (-e) = euclideanNorm e := by
    unfold euclideanNorm euclideanSq dot
    simp
  rw [hne] at htri
  linarith

/-! ## Heat averages at the scales `√s ∈ [R/2, 3R/2]` -/

variable {φ : Vec d → Vec d → ℝ} {y : Vec d} {X θ K : ℝ}

private theorem exists_mem_ball_of_ae_c821s {P Q : Vec d → Prop} {R : ℝ} (hR : 0 < R)
    (hP : ∀ᵐ z, P z) (hQ : ∀ᵐ z, Q z) : ∃ z ∈ ball y R, P z ∧ Q z := by
  have hne : volume.restrict (ball y R) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (volume_ball_pos y hR).ne'
  have : NeBot (ae (volume.restrict (ball y R))) := ae_neBot.2 hne
  have h := ((ae_restrict_mem (measurableSet_ball y R)).and
    ((ae_restrict_of_ae hP).and (ae_restrict_of_ae hQ))).exists
  obtain ⟨z, hz, hPz, hQz⟩ := h
  exact ⟨z, hz, hPz, hQz⟩

/-- **The heat averages at the scales `√s ∈ [R/2, 3R/2]`** (from (8.82)): under (3.94) at `y`
above `X ⩽ R/2`, `|(φ_{e_k})_{B_R(y)} - (φ_{e_k} ∗ Φ(s, ·))(y)| ⩽ (4 + 9(1 + C_d))|K|R^{1-θ}`. -/
theorem abs_setAverage_sub_heatKernelConvolution_le (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hosc : CorrectorOscillationAbove φ y X θ K) {R : ℝ} (hR : 0 < R) (hXR : X ≤ R / 2)
    (k : Fin d) {s : ℝ} (hs : 0 < s) (hs1 : R / 2 ≤ Real.sqrt s) (hs2 : Real.sqrt s ≤ 3 * R / 2) :
    |(⨍ w in ball y R, φ (unitVector k) w) - heatKernelConvolution s (φ (unitVector k)) y| ≤
      (4 + 9 * (1 + correctorHeatAverageConst d)) * |K| * R ^ (1 - θ) := by
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hA := ae_abs_sub_setAverage_le hθ0 hosc hR (by linarith) k
  have hH := (hasHeatAverage_and_ae_abs_sub_heatKernelConvolution_le hθ0 hosc hs
    (by linarith) k).2
  obtain ⟨z, hz, h1, h2⟩ := exists_mem_ball_of_ae_c821s (y := y) hR hA hH
  have hzy : euclideanNorm (z - y) < R := hz
  have hzy0 : 0 ≤ euclideanNorm (z - y) := Real.sqrt_nonneg _
  have hC0 := correctorHeatAverageConst_nonneg (d := d)
  have hK0 := abs_nonneg K
  have hRθ : 0 ≤ R ^ (1 - θ) := Real.rpow_nonneg hR.le _
  -- `1 + |z - y|/R ⩽ 2`, `1 + |z - y|/√s ⩽ 3`
  have hq1 : 1 + euclideanNorm (z - y) / R ≤ 2 := by
    have : euclideanNorm (z - y) / R ≤ 1 := (div_le_one hR).2 hzy.le
    linarith
  have hq2 : 1 + euclideanNorm (z - y) / Real.sqrt s ≤ 3 := by
    have : euclideanNorm (z - y) / Real.sqrt s ≤ 2 := by
      rw [div_le_iff₀ hq]
      linarith
    linarith
  -- `√s^{1-θ} ⩽ (3/2) R^{1-θ}`
  have hsθ : Real.sqrt s ^ (1 - θ) ≤ 3 / 2 * R ^ (1 - θ) := by
    have h1θ : 0 ≤ 1 - θ := by linarith
    calc Real.sqrt s ^ (1 - θ) ≤ (3 / 2 * R) ^ (1 - θ) :=
          Real.rpow_le_rpow hq.le (by linarith) h1θ
      _ = (3 / 2) ^ (1 - θ) * R ^ (1 - θ) := Real.mul_rpow (by norm_num) hR.le
      _ ≤ (3 / 2) ^ (1 : ℝ) * R ^ (1 - θ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by linarith)) hRθ
      _ = 3 / 2 * R ^ (1 - θ) := by rw [Real.rpow_one]
  have hb1 : |φ (unitVector k) z - ⨍ w in ball y R, φ (unitVector k) w| ≤
      4 * |K| * R ^ (1 - θ) := by
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left hq1 (by positivity : 0 ≤ 2 * |K| * R ^ (1 - θ))
    linarith
  have hb2 : |φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y| ≤
      9 * (1 + correctorHeatAverageConst d) * |K| * R ^ (1 - θ) := by
    refine h2.trans ?_
    have e1 : 0 ≤ 2 * |K| * (1 + correctorHeatAverageConst d) := by positivity
    have e2 := mul_le_mul_of_nonneg_left hsθ e1
    have e3 : 0 ≤ 2 * |K| * (1 + correctorHeatAverageConst d) * Real.sqrt s ^ (1 - θ) :=
      mul_nonneg e1 (Real.rpow_nonneg hq.le _)
    have e4 := mul_le_mul e2 hq2 (by positivity) (by positivity)
    nlinarith
  calc |(⨍ w in ball y R, φ (unitVector k) w) - heatKernelConvolution s (φ (unitVector k)) y|
      ≤ |φ (unitVector k) z - ⨍ w in ball y R, φ (unitVector k) w| +
          |φ (unitVector k) z - heatKernelConvolution s (φ (unitVector k)) y| := by
        rw [abs_sub_comm (φ (unitVector k) z)]
        exact abs_sub_le _ _ _
    _ ≤ 4 * |K| * R ^ (1 - θ) + 9 * (1 + correctorHeatAverageConst d) * |K| * R ^ (1 - θ) :=
        add_le_add hb1 hb2
    _ = (4 + 9 * (1 + correctorHeatAverageConst d)) * |K| * R ^ (1 - θ) := by ring

/-- **The corrector against its heat average at the scale `|z - y|²`** (the factor
`φ_{e_k}(z) - (φ_{e_k} ∗ Φ(|z - y|², ·))(y)` of `∇F`): under (3.94) at `y` above `X ⩽ R/2`, for
almost every `z` with `R/2 ⩽ |z - y| ⩽ 3R/2`, it is at most `(10 + 9(1 + C_d))|K|R^{1-θ}`. -/
theorem ae_abs_corrector_sub_heatKernelConvolution_le (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hosc : CorrectorOscillationAbove φ y X θ K) {R : ℝ} (hR : 0 < R) (hXR : X ≤ R / 2)
    (k : Fin d) :
    ∀ᵐ z, R / 2 ≤ euclideanNorm (z - y) → euclideanNorm (z - y) ≤ 3 * R / 2 →
      |φ (unitVector k) z -
          heatKernelConvolution (euclideanSq (z - y)) (φ (unitVector k)) y| ≤
        (10 + 9 * (1 + correctorHeatAverageConst d)) * |K| * R ^ (1 - θ) := by
  have hA := ae_abs_sub_setAverage_le hθ0 hosc hR (by linarith) k
  filter_upwards [hA] with z hz h1 h2
  have hsq : Real.sqrt (euclideanSq (z - y)) = euclideanNorm (z - y) := rfl
  have hs : 0 < euclideanSq (z - y) := by
    by_contra hc
    have h0 : euclideanSq (z - y) = 0 :=
      le_antisymm (not_lt.1 hc) (by unfold euclideanSq dot
                                    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    have : euclideanNorm (z - y) = 0 := by rw [← hsq, h0, Real.sqrt_zero]
    linarith
  have hb := abs_setAverage_sub_heatKernelConvolution_le hθ0 hθ1 hosc hR hXR k hs
    (by rw [hsq]; exact h1) (by rw [hsq]; exact h2)
  have hRθ : 0 ≤ R ^ (1 - θ) := Real.rpow_nonneg hR.le _
  have hq : 1 + euclideanNorm (z - y) / R ≤ 3 := by
    have : euclideanNorm (z - y) / R ≤ 2 := by
      rw [div_le_iff₀ hR]
      linarith
    linarith
  have hb1 : |φ (unitVector k) z - ⨍ w in ball y R, φ (unitVector k) w| ≤
      6 * |K| * R ^ (1 - θ) := by
    refine hz.trans ?_
    have := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * |K| * R ^ (1 - θ))
    linarith
  calc |φ (unitVector k) z - heatKernelConvolution (euclideanSq (z - y)) (φ (unitVector k)) y|
      ≤ |φ (unitVector k) z - ⨍ w in ball y R, φ (unitVector k) w| +
          |(⨍ w in ball y R, φ (unitVector k) w) -
            heatKernelConvolution (euclideanSq (z - y)) (φ (unitVector k)) y| :=
        abs_sub_le _ _ _
    _ ≤ 6 * |K| * R ^ (1 - θ) +
          (4 + 9 * (1 + correctorHeatAverageConst d)) * |K| * R ^ (1 - θ) := add_le_add hb1 hb
    _ = (10 + 9 * (1 + correctorHeatAverageConst d)) * |K| * R ^ (1 - θ) := by ring

/-! ## The comparison of `∇F` with `ξ + ∇φ_ξ` -/

private theorem euclideanNorm_sum_le_c821s {ι : Type*} (s : Finset ι) (v : ι → Vec d) :
    euclideanNorm (∑ k ∈ s, v k) ≤ ∑ k ∈ s, euclideanNorm (v k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold euclideanNorm euclideanSq dot
    simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (euclideanNorm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem euclideanNorm_le_sum_abs_c821s (v : Vec d) : euclideanNorm v ≤ ∑ j, |v j| := by
  rw [euclideanNorm, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun j _ => abs_nonneg _, ?_⟩
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun j => |v j|)
    fun j _ => abs_nonneg _
  simp only [sq_abs] at h
  simpa [euclideanSq, dot, pow_two] using h

private theorem euclideanNorm_le_card_mul_norm_c821s (v : Vec d) :
    euclideanNorm v ≤ d * ‖v‖ := by
  refine (euclideanNorm_le_sum_abs_c821s v).trans ?_
  calc ∑ j, |v j| ≤ ∑ _j : Fin d, ‖v‖ := Finset.sum_le_sum fun j _ => by
        have := norm_le_pi_norm v j
        rwa [Real.norm_eq_abs] at this
    _ = d * ‖v‖ := by simp

private theorem euclideanNorm_sq_c821s (v : Vec d) : euclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (by unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)

/-- **`L̲²` norm of a vector field below that of a pointwise bound**: if `|G| ⩽ b` a.e. on `B_r(x)`
with `G` measurable and `b ∈ L²`, then `G ∈ L²(B_r(x))` and `‖G‖_{L̲²} ⩽ ‖b‖_{L̲²}`. -/
theorem vectorRms_le_scalarRms_of_ae_le {x : Vec d} {r : ℝ} {G : Vec d → Vec d} {b : Vec d → ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (ball x r)))
    (hb : MemLp b 2 (volume.restrict (ball x r)))
    (h : ∀ᵐ z ∂(volume.restrict (ball x r)), euclideanNorm (G z) ≤ b z) :
    MemLp G 2 (volume.restrict (ball x r)) ∧
      vectorRms volume (ball x r) G ≤ scalarRms volume (ball x r) b := by
  have hGm : MemLp G 2 (volume.restrict (ball x r)) := by
    refine hb.of_le hG (h.mono fun z hz => ?_)
    rw [Real.norm_eq_abs]
    exact (norm_le_euclideanNorm' (G z)).trans (hz.trans (le_abs_self _))
  refine ⟨hGm, ?_⟩
  unfold vectorRms scalarRms
  refine Real.sqrt_le_sqrt ?_
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 measureReal_nonneg)
  refine integral_mono_of_nonneg (ae_of_all _ fun z => ?_) hb.integrable_sq
    (h.mono fun z hz => ?_)
  · show (0 : ℝ) ≤ euclideanSq (G z)
    rw [← euclideanNorm_sq_c821s]
    exact sq_nonneg _
  · show euclideanSq (G z) ≤ b z ^ 2
    rw [← euclideanNorm_sq_c821s]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2

/-- **`∇F` against `ξ + ∇φ_ξ` on `B_r(x)`** (Step 3, elliptic form). With `p = ∇f(x - y)`:
`G = g - (∇f(· - y) + ∑_k (∂_kf(· - y) ∇φ_k + (φ_k - h_k) ∇∂_kf(· - y)))` is in `L²(B_r(x))` and
`‖G‖_{L̲²(B_r(x))} ⩽ N + (|ξ - p| + d L r + d W M) + d (‖ξ - p‖ + L r) D`, where
`N ⩾ ‖g - ξ - ∑ ξ_k ∇φ_k‖_{L̲²(B_r(x))}`, `D ⩾ ‖∇φ_k‖_{L̲²(B_r(x))}`, and on `B_r(x)`:
`|∂_kf(x - y) - ∂_kf(z - y)| ⩽ L r`, `|∇∂_kf(z - y)| ⩽ M`, `|φ_k - h_k| ⩽ W` (a.e.). -/
theorem vectorRms_sub_twoScaleGrad_le {f : Vec d → ℝ} {x y ξ : Vec d} {r L M W N D : ℝ}
    (hr : 0 < r) (hL : 0 ≤ L) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (g : Vec d → Vec d) (φ h : Fin d → Vec d → ℝ) (Dφ : Fin d → Vec d → Vec d)
    (hgm : AEStronglyMeasurable g (volume.restrict (ball x r)))
    (hDφ : ∀ k, MemLp (Dφ k) 2 (volume.restrict (ball x r)))
    (hφm : ∀ k, AEStronglyMeasurable (φ k) (volume.restrict (ball x r)))
    (hhm : ∀ k, AEStronglyMeasurable (h k) (volume.restrict (ball x r)))
    (hN0 : MemLp (fun z => g z - (ξ + ∑ k, ξ k • Dφ k z)) 2 (volume.restrict (ball x r)))
    (hN : vectorRms volume (ball x r) (fun z => g z - (ξ + ∑ k, ξ k • Dφ k z)) ≤ N)
    (hD : ∀ k, vectorRms volume (ball x r) (Dφ k) ≤ D)
    (hLr : ∀ z ∈ ball x r, ∀ k,
      |coordinateDerivative k f (x - y) - coordinateDerivative k f (z - y)| ≤ L * r)
    (hMb : ∀ z ∈ ball x r, ∀ k, euclideanNorm (gradient (coordinateDerivative k f) (z - y)) ≤ M)
    (hWb : ∀ k, ∀ᵐ z ∂(volume.restrict (ball x r)), |φ k z - h k z| ≤ W) :
    MemLp (fun z => g z - (gradient f (z - y) + ∑ k, (coordinateDerivative k f (z - y) • Dφ k z +
        (φ k z - h k z) • gradient (coordinateDerivative k f) (z - y))))
      2 (volume.restrict (ball x r)) ∧
    vectorRms volume (ball x r) (fun z => g z - (gradient f (z - y) +
        ∑ k, (coordinateDerivative k f (z - y) • Dφ k z +
          (φ k z - h k z) • gradient (coordinateDerivative k f) (z - y)))) ≤
      N + (euclideanNorm (ξ - gradient f (x - y)) + d * (L * r) + d * (W * M)) +
        d * ((‖ξ - gradient f (x - y)‖ + L * r) * D) := by
  have := isFiniteMeasure_ball_c821s x r
  have hB := measurableSet_ball x r
  have hgm' : ∀ f' : Vec d → ℝ, Measurable (fun z => gradient f' (z - y)) := fun f' =>
    Measurable.of_eval fun i =>
      (measurable_fderiv_apply_const ℝ f' (unitVector i)).comp (measurable_id.sub_const y)
  have hgc := (hgm' f).aestronglyMeasurable (μ := volume.restrict (ball x r))
  have hHc : ∀ k, AEStronglyMeasurable (fun z => gradient (coordinateDerivative k f) (z - y))
      (volume.restrict (ball x r)) := fun k => (hgm' _).aestronglyMeasurable
  set p := gradient f (x - y) with hp
  set c₂ := ‖ξ - p‖ + L * r with hc₂
  have hc₂0 : 0 ≤ c₂ := add_nonneg (norm_nonneg _) (mul_nonneg hL hr.le)
  set c₁ := euclideanNorm (ξ - p) + d * (L * r) + d * (W * M) with hc₁
  set b : Vec d → ℝ := fun z => euclideanNorm (g z - (ξ + ∑ k, ξ k • Dφ k z)) + c₁ +
    ∑ k, c₂ * euclideanNorm (Dφ k z) with hb
  -- the norm of an `L²` vector field is in `L²`
  have hcont : Continuous (fun v : Vec d => euclideanNorm v) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  have hnorm : ∀ {V : Vec d → Vec d}, MemLp V 2 (volume.restrict (ball x r)) →
      MemLp (fun z => euclideanNorm (V z)) 2 (volume.restrict (ball x r)) := by
    intro V hV
    refine (hV.const_smul (d : ℝ)).of_le (hcont.comp_aestronglyMeasurable
      hV.aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ euclideanNorm (V z) from Real.sqrt_nonneg _),
        Pi.smul_apply,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
    exact euclideanNorm_le_card_mul_norm_c821s _
  have hbm : MemLp b 2 (volume.restrict (ball x r)) := by
    refine ((hnorm hN0).add (memLp_const c₁)).add ?_
    simpa [Finset.sum_apply] using
      memLp_finsetSum Finset.univ (fun k _ => (hnorm (hDφ k)).const_mul c₂)
  -- measurability
  have hpart : ∀ k, AEStronglyMeasurable (fun z => coordinateDerivative k f (z - y))
      (volume.restrict (ball x r)) := fun k =>
    (continuous_apply k).comp_aestronglyMeasurable hgc
  have hGm : AEStronglyMeasurable (fun z => g z - (gradient f (z - y) +
      ∑ k, (coordinateDerivative k f (z - y) • Dφ k z +
        (φ k z - h k z) • gradient (coordinateDerivative k f) (z - y))))
      (volume.restrict (ball x r)) := by
    refine hgm.sub (hgc.add ?_)
    refine Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    exact ((hpart k).smul (hDφ k).aestronglyMeasurable).add
      (((hφm k).sub (hhm k)).smul (hHc k))
  -- the pointwise bound
  have hpt : ∀ᵐ z ∂(volume.restrict (ball x r)),
      euclideanNorm (g z - (gradient f (z - y) + ∑ k, (coordinateDerivative k f (z - y) •
        Dφ k z + (φ k z - h k z) • gradient (coordinateDerivative k f) (z - y)))) ≤ b z := by
    filter_upwards [ae_restrict_mem hB, ae_all_iff.2 hWb] with z hz hWz
    have hdec : g z - (gradient f (z - y) + ∑ k, (coordinateDerivative k f (z - y) • Dφ k z +
        (φ k z - h k z) • gradient (coordinateDerivative k f) (z - y))) =
        (g z - (ξ + ∑ k, ξ k • Dφ k z)) + (ξ - p) + (p - gradient f (z - y)) +
          ∑ k, (ξ k - coordinateDerivative k f (z - y)) • Dφ k z +
          ∑ k, (-(φ k z - h k z)) • gradient (coordinateDerivative k f) (z - y) := by
      simp only [sub_smul, neg_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      abel
    rw [hdec]
    have e1 := euclideanNorm_add_le (g z - (ξ + ∑ k, ξ k • Dφ k z) + (ξ - p) +
      (p - gradient f (z - y)) + ∑ k, (ξ k - coordinateDerivative k f (z - y)) • Dφ k z)
      (∑ k, (-(φ k z - h k z)) • gradient (coordinateDerivative k f) (z - y))
    have e2 := euclideanNorm_add_le (g z - (ξ + ∑ k, ξ k • Dφ k z) + (ξ - p) +
      (p - gradient f (z - y))) (∑ k, (ξ k - coordinateDerivative k f (z - y)) • Dφ k z)
    have e3 := euclideanNorm_add_le (g z - (ξ + ∑ k, ξ k • Dφ k z) + (ξ - p))
      (p - gradient f (z - y))
    have e4 := euclideanNorm_add_le (g z - (ξ + ∑ k, ξ k • Dφ k z)) (ξ - p)
    -- `|p - ∇f(z - y)| ⩽ d L r`
    have e5 : euclideanNorm (p - gradient f (z - y)) ≤ d * (L * r) := by
      refine (euclideanNorm_le_sum_abs_c821s _).trans ?_
      calc ∑ j, |(p - gradient f (z - y)) j| ≤ ∑ _j : Fin d, L * r :=
            Finset.sum_le_sum fun j _ => hLr z hz j
        _ = d * (L * r) := by simp
    -- the `∇φ` sum
    have e6 : euclideanNorm (∑ k, (ξ k - coordinateDerivative k f (z - y)) • Dφ k z) ≤
        ∑ k, c₂ * euclideanNorm (Dφ k z) := by
      refine (euclideanNorm_sum_le_c821s _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [euclideanNorm_smul_abs]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have h1 : |ξ k - p k| ≤ ‖ξ - p‖ := by
        have := norm_le_pi_norm (ξ - p) k
        rwa [Real.norm_eq_abs, Pi.sub_apply] at this
      have h2 := hLr z hz k
      have h3 : p k = coordinateDerivative k f (x - y) := rfl
      calc |ξ k - coordinateDerivative k f (z - y)|
          ≤ |ξ k - p k| + |p k - coordinateDerivative k f (z - y)| := abs_sub_le _ _ _
        _ ≤ ‖ξ - p‖ + L * r := by rw [h3]; exact add_le_add h1 h2
    -- the heat-average sum
    have e7 : euclideanNorm (∑ k, (-(φ k z - h k z)) •
        gradient (coordinateDerivative k f) (z - y)) ≤ d * (W * M) := by
      refine (euclideanNorm_sum_le_c821s _ _).trans ?_
      calc ∑ k, euclideanNorm ((-(φ k z - h k z)) • gradient (coordinateDerivative k f) (z - y))
          ≤ ∑ _k : Fin d, W * M := Finset.sum_le_sum fun k _ => by
            rw [euclideanNorm_smul_abs, abs_neg]
            exact mul_le_mul (hWz k) (hMb z hz k) (Real.sqrt_nonneg _) hW
        _ = d * (W * M) := by simp
    simp only [hb, hc₁]
    linarith
  obtain ⟨hm, hle⟩ := vectorRms_le_scalarRms_of_ae_le hGm hbm hpt
  refine ⟨hm, hle.trans ?_⟩
  -- `‖b‖ ⩽ N + c₁ + d c₂ D`
  have hb1 : scalarRms volume (ball x r) b ≤
      scalarRms volume (ball x r) (fun z => euclideanNorm (g z - (ξ + ∑ k, ξ k • Dφ k z))) +
        scalarRms volume (ball x r) (fun _ => c₁) +
        ∑ k, scalarRms volume (ball x r) (fun z => c₂ * euclideanNorm (Dφ k z)) := by
    have hs : MemLp (fun z => ∑ k, c₂ * euclideanNorm (Dφ k z)) 2
        (volume.restrict (ball x r)) := by
      simpa [Finset.sum_apply] using
        memLp_finsetSum Finset.univ (fun k _ => (hnorm (hDφ k)).const_mul c₂)
    refine (scalarRms_add_le ((hnorm hN0).add (memLp_const c₁)) hs).trans (add_le_add
      (scalarRms_add_le (hnorm hN0) (memLp_const c₁)) ?_)
    exact scalarRms_sum_le_c821s Finset.univ (fun k _ => (hnorm (hDφ k)).const_mul c₂)
  have hrms : ∀ V : Vec d → Vec d, scalarRms volume (ball x r) (fun z => euclideanNorm (V z)) =
      vectorRms volume (ball x r) V := by
    intro V
    unfold scalarRms vectorRms
    simp only [euclideanNorm_sq_c821s]
  have hc₁0 : 0 ≤ c₁ := by
    have : 0 ≤ euclideanNorm (ξ - p) := Real.sqrt_nonneg _
    positivity
  have hconst : scalarRms volume (ball x r) (fun _ => c₁) ≤ c₁ :=
    scalarRms_le_of_ae_abs_le_const hr hc₁0 (ae_of_all _ fun z => (abs_of_nonneg hc₁0).le)
  have hsum : ∑ k, scalarRms volume (ball x r) (fun z => c₂ * euclideanNorm (Dφ k z)) ≤
      d * (c₂ * D) := by
    calc ∑ k, scalarRms volume (ball x r) (fun z => c₂ * euclideanNorm (Dφ k z))
        ≤ ∑ _k : Fin d, c₂ * D := Finset.sum_le_sum fun k _ => by
          rw [scalarRms_const_mul, abs_of_nonneg hc₂0, hrms]
          exact mul_le_mul_of_nonneg_left (hD k) hc₂0
      _ = d * (c₂ * D) := by simp
  rw [hrms] at hb1
  linarith

/-! ## Measurability of the heat average at the scale `|z - y|²` -/

/-- **The heat average at the scale `|z - y|²` is measurable in `z`** for measurable `f`: the map
`s ↦ ∫ f(w) Φ(s, w - y) dw` is measurable (parametric integral of a jointly measurable function),
and `heatKernelConvolution` takes the value `f(y)` at `s = 0`. -/
theorem measurable_heatKernelConvolution_euclideanSq {f : Vec d → ℝ} (hf : Measurable f)
    (y : Vec d) :
    Measurable (fun z => heatKernelConvolution (euclideanSq (z - y)) f y) := by
  have hj : Measurable (fun q : ℝ × Vec d => f q.2 * euclideanHeatKernel q.1 (q.2 - y)) :=
    (hf.comp measurable_snd).mul (measurable_euclideanHeatKernel_joint.comp
      (measurable_fst.prodMk (measurable_snd.sub_const y)))
  have hH : Measurable (fun s : ℝ => ∫ w, f w * euclideanHeatKernel s (w - y)) :=
    (hj.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have hT : Measurable (fun s : ℝ => heatKernelConvolution s f y) := by
    unfold heatKernelConvolution
    exact Measurable.ite (measurableSet_singleton 0) measurable_const hH
  have hsq : Measurable (fun z : Vec d => euclideanSq (z - y)) := by
    unfold euclideanSq dot
    fun_prop
  exact hT.comp hsq

/-! ## Step 3 assembled (small radii) -/

private theorem sum_abs_unitVector_c821s (k : Fin d) : ∑ i, |unitVector k i| = 1 := by
  unfold unitVector
  simp [Pi.single_apply, apply_ite (fun t : ℝ => |t|)]

private theorem ball_subset_ball_c821s {x : Vec d} {s t : ℝ} (h : s ≤ t) :
    ball x s ⊆ ball x t := fun z hz => by
  show euclideanNorm (z - x) < t
  have : euclideanNorm (z - x) < s := hz
  linarith

/-- **`vectorRms_grad_sub_ellipticTwoScale_small_le_of_scales` with `K₀` first**: the same proof;
the constant `K₀` depends only on `d` (the constant of `norm_sub_le_of_correctedAffine_ball`), and
it is chosen before `Λ` and the constants `θ, θ', δ, δ₁, K, C₁, C_E, G₁, G₂` (a quantifier
reorder, no route change). -/
theorem vectorRms_grad_sub_ellipticTwoScale_small_le_of_scales_uniform :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ (Λ θ θ' δ δ₁ K C₁ CE G₁ G₂ : ℝ), 1 ≤ Λ → 0 < θ → θ ≤ 1 → 0 ≤ θ' →
      0 ≤ K → 0 ≤ C₁ → 0 ≤ CE → 0 ≤ G₁ → 0 ≤ G₂ →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (x y ξ : Vec d) (R c X Xy r : ℝ)
      (f u : Vec d → ℝ) (g : Vec d → Vec d) (φ : Vec d → Vec d → ℝ)
      (Dφ : Vec d → Vec d → Vec d),
      R = euclideanNorm (x - y) → 1 ≤ R → 1 ≤ X → X ≤ r → r ≤ R ^ (1 - δ₁) →
      4 * R ^ (1 - δ₁) ≤ R → X ≤ R ^ (1 - θ') → 2 * R ^ (1 - θ') ≤ R →
      2 * K₀ * d * K ≤ (R ^ (1 - θ')) ^ θ → Xy ≤ R / 2 →
      MemLp u 2 (volume.restrict (ball x (R / 2))) →
      (∀ i, MemLp (fun z => (g z - (ξ + ∑ k, ξ k • Dφ (unitVector k) z)) i) 2
        (volume.restrict (ball x (R / 2)))) →
      HasWeakGradient (ball x (R / 2))
        (fun z => u z - (c + dot ξ (z - x) + ∑ k, ξ k * φ (unitVector k) z))
        (fun z => g z - (ξ + ∑ k, ξ k • Dφ (unitVector k) z)) →
      HasWeakDivergence (ball x (R / 2))
        (fun z => (a z).mulVec (g z - (ξ + ∑ k, ξ k • Dφ (unitVector k) z))) (fun _ => 0) →
      (∀ s, X ≤ s → s ≤ R / 2 → scalarRms volume (ball x s)
        (fun z => u z - (c + dot ξ (z - x) + ∑ k, ξ k * φ (unitVector k) z)) ≤
          C₁ * (s / R) ^ 2 * R ^ (2 - (d : ℝ))) →
      (∀ᵐ z ∂(volume.restrict (ball x (R / 2))),
        |f (z - y) - u z| ≤ CE * R ^ (-δ) * R ^ (2 - (d : ℝ))) →
      (∀ z ∈ ball x (R / 2), ∀ k, |coordinateDerivative k f (x - y) -
        coordinateDerivative k f (z - y)| ≤ G₂ * R ^ (-(d : ℝ)) * euclideanNorm (z - x)) →
      (∀ z ∈ ball x (R / 2), |f (z - y) - f (x - y) - dot (gradient f (x - y)) (z - x)| ≤
        G₂ * R ^ (-(d : ℝ)) * euclideanNorm (z - x) ^ 2) →
      (∀ z ∈ ball x (R / 2), ∀ k,
        euclideanNorm (gradient (coordinateDerivative k f) (z - y)) ≤ G₂ * R ^ (-(d : ℝ))) →
      ‖gradient f (x - y)‖ ≤ G₁ * R ^ (1 - (d : ℝ)) →
      (∀ k, HasWeakGradient univ (φ (unitVector k)) (Dφ (unitVector k))) →
      (∀ k, HasWeakDivergence univ
        (fun z => (a z).mulVec (unitVector k + Dφ (unitVector k) z)) (fun _ => 0)) →
      (∀ k i, MemLp (fun z => Dφ (unitVector k) z i) 2 (volume.restrict (ball x (R / 2)))) →
      CorrectorL2Above φ x X θ K → CorrectorOscillationAbove φ y Xy θ K →
      (∀ k, Measurable (φ (unitVector k))) →
      MemLp (fun z => g z - (gradient f (z - y) + ∑ k,
          (coordinateDerivative k f (z - y) • Dφ (unitVector k) z +
            (φ (unitVector k) z -
              heatKernelConvolution (euclideanSq (z - y)) (φ (unitVector k)) y) •
              gradient (coordinateDerivative k f) (z - y))))
        2 (volume.restrict (ball x r)) ∧
      vectorRms volume (ball x r) (fun z => g z - (gradient f (z - y) + ∑ k,
          (coordinateDerivative k f (z - y) • Dφ (unitVector k) z +
            (φ (unitVector k) z -
              heatKernelConvolution (euclideanSq (z - y)) (φ (unitVector k)) y) •
              gradient (coordinateDerivative k f) (z - y)))) ≤
        C * R ^ (-min θ' (min (δ - θ') (min (θ * (1 - θ')) δ₁))) * R ^ (1 - (d : ℝ)) := by
  obtain ⟨K₀, hK₀, hslope⟩ := norm_sub_le_of_correctedAffine_ball (d := d)
  refine ⟨K₀, hK₀, fun Λ θ θ' δ δ₁ K C₁ CE G₁ G₂ hΛ hθ hθ1 hθ' hK hC₁ hCE hG₁ hG₂ => ?_⟩
  set Cc := caccioppoliRmsConstant d Λ with hCc
  have hCc0 : 0 ≤ Cc := caccioppoliRmsConstant_nonneg d Λ
  set CW := 10 + 9 * (1 + correctorHeatAverageConst d) with hCW
  have hCW0 : 0 ≤ CW := by have := correctorHeatAverageConst_nonneg (d := d); rw [hCW]; linarith
  set S := 2 * K₀ * (CE + G₂ + C₁ + d * K * G₁) with hS
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  set D₀ := 1 + Cc * (2 + 2 * K) with hD₀
  have hD₀0 : 0 ≤ D₀ := by rw [hD₀]; positivity
  refine ⟨4 * Cc * C₁ + d * S + d * G₂ + d * (CW * K * G₂) + d * ((S + G₂) * D₀),
    by positivity, ?_⟩
  intro a x y ξ R c X Xy r f u g φ Dφ hRdef hR1 hX1 hXr hr hr4 hXρ hρR habs hXyR hu hgL hw hdiv hC
    hE hB1 hB2 hB3 hB4 hφw hφdiv hDφL hL2 hosc hφm
  set e := min θ' (min (δ - θ') (min (θ * (1 - θ')) δ₁)) with he
  have he1 : e ≤ θ' := min_le_left _ _
  have he2 : e ≤ δ - θ' := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ θ * (1 - θ') := (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))
  have he4 : e ≤ δ₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR0 : 0 < R := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hadd : ∀ s t : ℝ, R ^ s * R ^ t = R ^ (s + t) := fun s t => (Real.rpow_add hR0 s t).symm
  have hmono : ∀ s t : ℝ, s ≤ t → R ^ s ≤ R ^ t := fun s t h =>
    Real.rpow_le_rpow_of_exponent_le hR1 h
  set Qd := R ^ (1 - (d : ℝ)) with hQd
  set Z := R ^ (-e) * Qd with hZ
  have hZ0 : 0 ≤ Z := by positivity
  have hle : ∀ s : ℝ, -s ≤ -e → ∀ A : ℝ, 0 ≤ A → A * (R ^ (-s) * Qd) ≤ A * Z := fun s hs A hA =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hmono _ _ hs) (by positivity)) hA
  set ρ := R ^ (1 - θ') with hρdef
  have hρ0 : 0 < ρ := by positivity
  have hr0 : 0 < r := by linarith
  have hrR : r ≤ R / 4 := by linarith
  have hρR' : ρ ≤ R / 2 := by linarith
  set p := gradient f (x - y) with hp
  ------------------------------------------------------------------
  -- Step A: the slope at the radius `ρ`
  have hsubρ := ball_subset_ball_c821s (x := x) hρR'
  have hslope' := hslope x p ξ ρ c (CE * R ^ (-δ) * R ^ (2 - (d : ℝ)))
    (G₂ * R ^ (-(d : ℝ)) * ρ ^ 2) (C₁ * (ρ / R) ^ 2 * R ^ (2 - (d : ℝ))) (K * ρ ^ (1 - θ))
    (fun z => f (z - y)) u (fun i => φ (unitVector i)) hρ0 (by positivity) (by positivity)
    (by positivity) (hu.mono_measure (Measure.restrict_mono hsubρ le_rfl))
    (fun i => (hL2 ρ hXρ i).1) (ae_restrict_of_ae_restrict_of_subset hsubρ hE)
    (fun z hz => by
      refine (hB2 z (hsubρ hz)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h1 : euclideanNorm (z - x) < ρ := hz
      have h0 : 0 ≤ euclideanNorm (z - x) := Real.sqrt_nonneg _
      exact pow_le_pow_left₀ h0 h1.le 2)
    (hC ρ hXρ hρR') (fun i => (hL2 ρ hXρ i).2)
  -- absorption
  have hξ : ‖ξ‖ ≤ ‖p‖ + ‖p - ξ‖ := by
    have := norm_sub_le p (p - ξ)
    simpa using this
  have hKB : K₀ * d * (K * ρ ^ (1 - θ)) ≤ ρ / 2 := by
    have h1 : ρ ^ θ * ρ ^ (1 - θ) = ρ := by
      rw [← Real.rpow_add hρ0, add_sub_cancel, Real.rpow_one]
    have h2 := mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg hρ0.le (1 - θ))
    rw [h1] at h2
    have h3 : K₀ * d * (K * ρ ^ (1 - θ)) = 2 * K₀ * d * K * ρ ^ (1 - θ) / 2 := by ring
    rw [h3]
    linarith
  have hpξ : ρ * ‖p - ξ‖ ≤ 2 * K₀ * (CE * R ^ (-δ) * R ^ (2 - (d : ℝ)) +
      G₂ * R ^ (-(d : ℝ)) * ρ ^ 2 + C₁ * (ρ / R) ^ 2 * R ^ (2 - (d : ℝ)) +
      d * (K * ρ ^ (1 - θ)) * ‖p‖) := by
    set B' := K * ρ ^ (1 - θ) with hB'
    set V := CE * R ^ (-δ) * R ^ (2 - (d : ℝ)) + G₂ * R ^ (-(d : ℝ)) * ρ ^ 2 +
      C₁ * (ρ / R) ^ 2 * R ^ (2 - (d : ℝ)) with hV
    have h0 : K₀ * (V + d * ‖ξ‖ * B') = K₀ * V + (K₀ * d * B') * ‖ξ‖ := by ring
    have h1 : (K₀ * d * B') * ‖ξ‖ ≤ (K₀ * d * B') * ‖p‖ + (K₀ * d * B') * ‖p - ξ‖ := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hξ (by positivity)
    have h2 : (K₀ * d * B') * ‖p - ξ‖ ≤ ρ / 2 * ‖p - ξ‖ :=
      mul_le_mul_of_nonneg_right hKB (norm_nonneg _)
    have h3 : 2 * K₀ * (V + d * B' * ‖p‖) = 2 * (K₀ * V) + 2 * ((K₀ * d * B') * ‖p‖) := by
      ring
    have h4 := hslope'
    rw [h0] at h4
    rw [h3]
    linarith
  -- each term over `ρ`
  have hρinv : ρ⁻¹ = R ^ (θ' - 1) := by
    rw [hρdef, ← Real.rpow_neg hR0.le]
    congr 1
    ring
  have t1 : CE * R ^ (-δ) * R ^ (2 - (d : ℝ)) * ρ⁻¹ ≤ CE * Z := by
    rw [hρinv, mul_assoc, mul_assoc, hadd, hadd]
    have : -δ + (2 - (d : ℝ) + (θ' - 1)) = -(δ - θ') + (1 - d) := by ring
    rw [this, ← hadd]
    exact hle _ (by linarith) _ hCE
  have t2 : G₂ * R ^ (-(d : ℝ)) * ρ ^ 2 * ρ⁻¹ ≤ G₂ * Z := by
    have : ρ ^ 2 * ρ⁻¹ = ρ := by field_simp
    rw [mul_assoc, this, hρdef, mul_assoc, hadd]
    have h' : -(d : ℝ) + (1 - θ') = -θ' + (1 - d) := by ring
    rw [h', ← hadd]
    exact hle _ (by linarith) _ hG₂
  have t3 : C₁ * (ρ / R) ^ 2 * R ^ (2 - (d : ℝ)) * ρ⁻¹ ≤ C₁ * Z := by
    have : (ρ / R) ^ 2 * R ^ (2 - (d : ℝ)) * ρ⁻¹ = ρ * R ^ (-(2 : ℝ)) * R ^ (2 - (d : ℝ)) := by
      rw [Real.rpow_neg hR0.le, Real.rpow_two]
      field_simp
    rw [mul_assoc, mul_assoc, ← mul_assoc ((ρ / R) ^ 2), this, hρdef, hadd, hadd]
    have h' : 1 - θ' + -2 + (2 - (d : ℝ)) = -θ' + (1 - d) := by ring
    rw [h', ← hadd]
    exact hle _ (by linarith) _ hC₁
  have t4 : d * (K * ρ ^ (1 - θ)) * ‖p‖ * ρ⁻¹ ≤ d * K * G₁ * Z := by
    have h1 : ρ ^ (1 - θ) * ρ⁻¹ = R ^ (-(θ * (1 - θ'))) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hρ0, hρdef, ← Real.rpow_mul hR0.le]
      congr 1
      ring
    calc d * (K * ρ ^ (1 - θ)) * ‖p‖ * ρ⁻¹ = d * K * (ρ ^ (1 - θ) * ρ⁻¹) * ‖p‖ := by ring
      _ ≤ d * K * (ρ ^ (1 - θ) * ρ⁻¹) * (G₁ * Qd) :=
          mul_le_mul_of_nonneg_left hB4 (by positivity)
      _ = d * K * G₁ * (R ^ (-(θ * (1 - θ'))) * Qd) := by rw [h1]; ring
      _ ≤ d * K * G₁ * Z := hle _ (by linarith) _ (by positivity)
  have hpξ' : ‖ξ - p‖ ≤ S * Z := by
    rw [norm_sub_rev]
    have h := mul_le_mul_of_nonneg_right hpξ (inv_nonneg.2 hρ0.le)
    rw [mul_comm ρ, mul_assoc, mul_inv_cancel₀ hρ0.ne', mul_one] at h
    refine h.trans ?_
    have e1 : 2 * K₀ * (CE * R ^ (-δ) * R ^ (2 - (d : ℝ)) + G₂ * R ^ (-(d : ℝ)) * ρ ^ 2 +
        C₁ * (ρ / R) ^ 2 * R ^ (2 - (d : ℝ)) + d * (K * ρ ^ (1 - θ)) * ‖p‖) * ρ⁻¹ =
        2 * K₀ * (CE * R ^ (-δ) * R ^ (2 - (d : ℝ)) * ρ⁻¹ + G₂ * R ^ (-(d : ℝ)) * ρ ^ 2 * ρ⁻¹ +
          C₁ * (ρ / R) ^ 2 * R ^ (2 - (d : ℝ)) * ρ⁻¹ + d * (K * ρ ^ (1 - θ)) * ‖p‖ * ρ⁻¹) := by
      ring
    have e2 : S * Z = 2 * K₀ * (CE * Z + G₂ * Z + C₁ * Z + d * K * G₁ * Z) := by rw [hS]; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add t1 t2) t3) t4)
      (by positivity)
  ------------------------------------------------------------------
  -- Step B: Caccioppoli at `r`
  have h2r : 2 * r ≤ R / 2 := by linarith
  have hsub2r := ball_subset_ball_c821s (x := x) h2r
  have hsubr := ball_subset_ball_c821s (x := x) (show r ≤ 2 * r by linarith)
  have hψ2r : MemLp (fun z => c + dot ξ (z - x) + ∑ k, ξ k * φ (unitVector k) z) 2
      (volume.restrict (ball x (2 * r))) := by
    refine ((memLp_const c).add (memLp_dot_sub_c821s ξ x (2 * r))).add ?_
    simpa [Finset.sum_apply] using memLp_finsetSum Finset.univ
      (fun k _ => (hL2 (2 * r) (by linarith) k).1.const_mul (ξ k))
  have hcac := vectorRms_le_caccioppoli_of_solution hΛ a x hr0
    ((hu.mono_measure (Measure.restrict_mono hsub2r le_rfl)).sub hψ2r)
    (fun i => (hgL i).mono_measure (Measure.restrict_mono hsub2r le_rfl))
    (hasWeakGradient_mono hsub2r hw) (hdiv.mono' hsub2r) 0
  simp only [sub_zero] at hcac
  have hN : vectorRms volume (ball x r) (fun z => g z - (ξ + ∑ k, ξ k • Dφ (unitVector k) z)) ≤
      4 * Cc * C₁ * Z := by
    refine hcac.trans ?_
    have h1 := hC (2 * r) (by linarith) h2r
    have h2 : Cc / r * (C₁ * (2 * r / R) ^ 2 * R ^ (2 - (d : ℝ))) =
        4 * Cc * C₁ * (r * (R ^ (-(2 : ℝ)) * R ^ (2 - (d : ℝ)))) := by
      rw [Real.rpow_neg hR0.le, Real.rpow_two]
      field_simp
      ring
    calc Cc / r * scalarRms volume (ball x (2 * r))
          (fun z => u z - (c + dot ξ (z - x) + ∑ k, ξ k * φ (unitVector k) z))
        ≤ Cc / r * (C₁ * (2 * r / R) ^ 2 * R ^ (2 - (d : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg hCc0 hr0.le)
      _ = 4 * Cc * C₁ * (r * (R ^ (-(2 : ℝ)) * R ^ (2 - (d : ℝ)))) := h2
      _ ≤ 4 * Cc * C₁ * (R ^ (1 - δ₁) * (R ^ (-(2 : ℝ)) * R ^ (2 - (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (by positivity))
            (by positivity)
      _ = 4 * Cc * C₁ * (R ^ (-δ₁) * Qd) := by
          rw [hadd, hadd, hQd, hadd]
          congr 2
          ring
      _ ≤ 4 * Cc * C₁ * Z := hle _ (by linarith) _ (by positivity)
  ------------------------------------------------------------------
  -- Step C: the corrector gradients
  have hD : ∀ k, vectorRms volume (ball x r) (Dφ (unitVector k)) ≤ D₀ := by
    intro k
    have hc := vectorRms_corrector_grad_le hΛ a x (unitVector k) hr0 (hφw k)
      (hL2 (2 * r) (by linarith) k).1
      (fun i => (hDφL k i).mono_measure (Measure.restrict_mono hsub2r le_rfl)) (hφdiv k)
      (hL2 (2 * r) (by linarith) k).2
    rw [sum_abs_unitVector_c821s, one_mul] at hc
    have he : euclideanNorm (unitVector k) ≤ 1 :=
      (euclideanNorm_le_sum_abs_c821s _).trans (sum_abs_unitVector_c821s k).le
    have hpow : (2 * r) ^ (1 - θ) ≤ 2 * r := by
      have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 * r by linarith)
        (show 1 - θ ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have h3 : Cc / r * (2 * r + K * (2 * r) ^ (1 - θ)) ≤ Cc * (2 + 2 * K) := by
      have h4 : 2 * r + K * (2 * r) ^ (1 - θ) ≤ r * (2 + 2 * K) := by
        have := mul_le_mul_of_nonneg_left hpow hK
        linarith
      calc Cc / r * (2 * r + K * (2 * r) ^ (1 - θ)) ≤ Cc / r * (r * (2 + 2 * K)) :=
            mul_le_mul_of_nonneg_left h4 (div_nonneg hCc0 hr0.le)
        _ = Cc * (2 + 2 * K) := by field_simp
    rw [hD₀]
    linarith
  ------------------------------------------------------------------
  -- Step D: the heat averages
  have hW : ∀ k, ∀ᵐ z ∂(volume.restrict (ball x r)), |φ (unitVector k) z -
      heatKernelConvolution (euclideanSq (z - y)) (φ (unitVector k)) y| ≤
        CW * K * R ^ (1 - θ) := by
    intro k
    have h := ae_abs_corrector_sub_heatKernelConvolution_le hθ.le hθ1 hosc hR0 hXyR k
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (measurableSet_ball x r)] with z hz hzB
    have hzx : euclideanNorm (z - x) < r := hzB
    have t1 := euclideanNorm_add_le (x - z) (z - y)
    have t2 := euclideanNorm_add_le (z - x) (x - y)
    have e1 : x - z + (z - y) = x - y := by abel
    have e2 : z - x + (x - y) = z - y := by abel
    have e3 : euclideanNorm (x - z) = euclideanNorm (z - x) := by
      unfold euclideanNorm euclideanSq dot
      congr 1
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
    rw [e1, e3, ← hRdef] at t1
    rw [e2, ← hRdef] at t2
    have := hz (by linarith) (by linarith)
    rwa [abs_of_nonneg hK] at this
  ------------------------------------------------------------------
  -- Step E: the comparison
  have hsubR := ball_subset_ball_c821s (x := x) (show r ≤ R / 2 by linarith)
  have hgv : MemLp (fun z => g z - (ξ + ∑ k, ξ k • Dφ (unitVector k) z)) 2
      (volume.restrict (ball x r)) :=
    MemLp.of_eval fun i => (hgL i).mono_measure (Measure.restrict_mono hsubR le_rfl)
  have hDv : ∀ k, MemLp (Dφ (unitVector k)) 2 (volume.restrict (ball x r)) := fun k =>
    MemLp.of_eval fun i => (hDφL k i).mono_measure (Measure.restrict_mono hsubR le_rfl)
  have hgm : AEStronglyMeasurable g (volume.restrict (ball x r)) := by
    have h1 : AEStronglyMeasurable (fun z => ξ + ∑ k, ξ k • Dφ (unitVector k) z)
        (volume.restrict (ball x r)) :=
      aestronglyMeasurable_const.add (Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
        (hDv k).aestronglyMeasurable.const_smul (ξ k))
    have h2 := hgv.aestronglyMeasurable.add h1
    have e : ((fun z => g z - (ξ + ∑ k, ξ k • Dφ (unitVector k) z)) +
        fun z => ξ + ∑ k, ξ k • Dφ (unitVector k) z) = g := by
      funext z
      simp only [Pi.add_apply]
      abel
    rwa [e] at h2
  have hcmp := vectorRms_sub_twoScaleGrad_le (f := f) (x := x) (y := y) (ξ := ξ) (r := r)
    (L := G₂ * R ^ (-(d : ℝ))) (M := G₂ * R ^ (-(d : ℝ))) (W := CW * K * R ^ (1 - θ))
    (N := 4 * Cc * C₁ * Z) (D := D₀) hr0 (by positivity) (by positivity) (by positivity) g
    (fun k => φ (unitVector k))
    (fun k z => heatKernelConvolution (euclideanSq (z - y)) (φ (unitVector k)) y)
    (fun k => Dφ (unitVector k)) hgm hDv (fun k => (hφm k).aestronglyMeasurable)
    (fun k => (measurable_heatKernelConvolution_euclideanSq (hφm k) y).aestronglyMeasurable)
    hgv hN hD
    (fun z hz k => (hB1 z (hsubR hz) k).trans (mul_le_mul_of_nonneg_left
      (le_of_lt (show euclideanNorm (z - x) < r from hz)) (by positivity)))
    (fun z hz k => hB3 z (hsubR hz) k) hW
  refine ⟨hcmp.1, hcmp.2.trans ?_⟩
  -- the final count
  have f1 : euclideanNorm (ξ - p) ≤ d * (S * Z) :=
    (euclideanNorm_le_card_mul_norm_c821s _).trans (mul_le_mul_of_nonneg_left hpξ' hd0)
  have f2 : G₂ * R ^ (-(d : ℝ)) * r ≤ G₂ * Z := by
    calc G₂ * R ^ (-(d : ℝ)) * r ≤ G₂ * R ^ (-(d : ℝ)) * R ^ (1 - δ₁) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = G₂ * (R ^ (-δ₁) * Qd) := by
          rw [mul_assoc, hadd, hQd, hadd]
          congr 2
          ring
      _ ≤ G₂ * Z := hle _ (by linarith) _ hG₂
  have f3 : CW * K * R ^ (1 - θ) * (G₂ * R ^ (-(d : ℝ))) ≤ CW * K * G₂ * Z := by
    have h : R ^ (1 - θ) * R ^ (-(d : ℝ)) = R ^ (-θ) * Qd := by
      rw [hadd, hQd, hadd]
      congr 1
      ring
    calc CW * K * R ^ (1 - θ) * (G₂ * R ^ (-(d : ℝ))) =
          CW * K * G₂ * (R ^ (1 - θ) * R ^ (-(d : ℝ))) := by ring
      _ = CW * K * G₂ * (R ^ (-θ) * Qd) := by rw [h]
      _ ≤ CW * K * G₂ * Z := hle θ (by
          have h0 := mul_nonneg hθ.le hθ'
          linarith [show θ * (1 - θ') = θ - θ * θ' by ring]) _ (by positivity)
  have f4 : (‖ξ - p‖ + G₂ * R ^ (-(d : ℝ)) * r) * D₀ ≤ ((S + G₂) * Z) * D₀ :=
    mul_le_mul_of_nonneg_right (by
      have := add_le_add hpξ' f2
      linarith [show (S + G₂) * Z = S * Z + G₂ * Z by ring]) hD₀0
  have f5 := mul_le_mul_of_nonneg_left f2 hd0
  have f6 := mul_le_mul_of_nonneg_left f3 hd0
  have f7 := mul_le_mul_of_nonneg_left f4 hd0
  have hfin : (4 * Cc * C₁ + d * S + d * G₂ + d * (CW * K * G₂) + d * ((S + G₂) * D₀)) *
      R ^ (-e) * Qd = 4 * Cc * C₁ * Z + d * (S * Z) + d * (G₂ * Z) + d * (CW * K * G₂ * Z) +
        d * ((S + G₂) * Z * D₀) := by rw [hZ]; ring
  rw [hfin]
  linarith [f1, f5, f6, f7]

/-- **Step 3 of the proof of Theorem 8.20 in elliptic form, small radii, with the scale at `y`
apart**: `vectorRms_grad_sub_ellipticTwoScale_small_le` with (3.94) at `y` above a second scale
`X_y ⩽ R/2` (the oscillation at `y` enters only on the balls `B_s(y)`, `s ⩾ R/2`). -/
theorem vectorRms_grad_sub_ellipticTwoScale_small_le_of_scales {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {θ θ' δ δ₁ K C₁ CE G₁ G₂ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθ' : 0 ≤ θ') (hK : 0 ≤ K) (hC₁ : 0 ≤
        C₁)
    (hCE : 0 ≤ CE) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) :
    ∃ K₀ C : ℝ, 0 < K₀ ∧ 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (x y ξ : Vec d) (R c X Xy r : ℝ)
      (f u : Vec d → ℝ) (g : Vec d → Vec d) (φ : Vec d → Vec d → ℝ)
      (Dφ : Vec d → Vec d → Vec d),
      R = euclideanNorm (x - y) → 1 ≤ R → 1 ≤ X → X ≤ r → r ≤ R ^ (1 - δ₁) →
      4 * R ^ (1 - δ₁) ≤ R → X ≤ R ^ (1 - θ') → 2 * R ^ (1 - θ') ≤ R →
      2 * K₀ * d * K ≤ (R ^ (1 - θ')) ^ θ → Xy ≤ R / 2 →
      MemLp u 2 (volume.restrict (ball x (R / 2))) →
      (∀ i, MemLp (fun z => (g z - (ξ + ∑ k, ξ k • Dφ (unitVector k) z)) i) 2
        (volume.restrict (ball x (R / 2)))) →
      HasWeakGradient (ball x (R / 2))
        (fun z => u z - (c + dot ξ (z - x) + ∑ k, ξ k * φ (unitVector k) z))
        (fun z => g z - (ξ + ∑ k, ξ k • Dφ (unitVector k) z)) →
      HasWeakDivergence (ball x (R / 2))
        (fun z => (a z).mulVec (g z - (ξ + ∑ k, ξ k • Dφ (unitVector k) z))) (fun _ => 0) →
      (∀ s, X ≤ s → s ≤ R / 2 → scalarRms volume (ball x s)
        (fun z => u z - (c + dot ξ (z - x) + ∑ k, ξ k * φ (unitVector k) z)) ≤
          C₁ * (s / R) ^ 2 * R ^ (2 - (d : ℝ))) →
      (∀ᵐ z ∂(volume.restrict (ball x (R / 2))),
        |f (z - y) - u z| ≤ CE * R ^ (-δ) * R ^ (2 - (d : ℝ))) →
      (∀ z ∈ ball x (R / 2), ∀ k, |coordinateDerivative k f (x - y) -
        coordinateDerivative k f (z - y)| ≤ G₂ * R ^ (-(d : ℝ)) * euclideanNorm (z - x)) →
      (∀ z ∈ ball x (R / 2), |f (z - y) - f (x - y) - dot (gradient f (x - y)) (z - x)| ≤
        G₂ * R ^ (-(d : ℝ)) * euclideanNorm (z - x) ^ 2) →
      (∀ z ∈ ball x (R / 2), ∀ k,
        euclideanNorm (gradient (coordinateDerivative k f) (z - y)) ≤ G₂ * R ^ (-(d : ℝ))) →
      ‖gradient f (x - y)‖ ≤ G₁ * R ^ (1 - (d : ℝ)) →
      (∀ k, HasWeakGradient univ (φ (unitVector k)) (Dφ (unitVector k))) →
      (∀ k, HasWeakDivergence univ
        (fun z => (a z).mulVec (unitVector k + Dφ (unitVector k) z)) (fun _ => 0)) →
      (∀ k i, MemLp (fun z => Dφ (unitVector k) z i) 2 (volume.restrict (ball x (R / 2)))) →
      CorrectorL2Above φ x X θ K → CorrectorOscillationAbove φ y Xy θ K →
      (∀ k, Measurable (φ (unitVector k))) →
      MemLp (fun z => g z - (gradient f (z - y) + ∑ k,
          (coordinateDerivative k f (z - y) • Dφ (unitVector k) z +
            (φ (unitVector k) z -
              heatKernelConvolution (euclideanSq (z - y)) (φ (unitVector k)) y) •
              gradient (coordinateDerivative k f) (z - y))))
        2 (volume.restrict (ball x r)) ∧
      vectorRms volume (ball x r) (fun z => g z - (gradient f (z - y) + ∑ k,
          (coordinateDerivative k f (z - y) • Dφ (unitVector k) z +
            (φ (unitVector k) z -
              heatKernelConvolution (euclideanSq (z - y)) (φ (unitVector k)) y) •
              gradient (coordinateDerivative k f) (z - y)))) ≤
        C * R ^ (-min θ' (min (δ - θ') (min (θ * (1 - θ')) δ₁))) * R ^ (1 - (d : ℝ)) := by
  obtain ⟨K₀, hK₀, h⟩ := vectorRms_grad_sub_ellipticTwoScale_small_le_of_scales_uniform (d := d)
  obtain ⟨C, hC, h'⟩ := h Λ θ θ' δ δ₁ K C₁ CE G₁ G₂ hΛ hθ hθ1 hθ' hK hC₁ hCE hG₁ hG₂
  exact ⟨K₀, C, hK₀, hC, h'⟩

/-- **Step 3 of the proof of Theorem 8.20 in elliptic form, small radii** (filled gap of
AKM.txt 21443–21445). Constants: `K₀` of the slope step and `C`, depending on `d, Λ, K, C₁, C_E,
G₁, G₂, θ` only. For `R = |x - y| ⩾ 1`, a scale `X ⩾ 1` and the radius `r ∈ [X, R^{1-δ₁}]`, with
`4R^{1-δ₁} ⩽ R`, `X ⩽ R^{1-θ'}`, `2R^{1-θ'} ⩽ R` and `2K₀dK ⩽ (R^{1-θ'})^θ`:
if `u - ψ`, `ψ = c + ξ·(· - x) + ∑ ξ_k φ_k`, is an `a`-harmonic function on `B_{R/2}(x)` with
`‖u - ψ‖_{L̲²(B_s(x))} ⩽ C₁ (s/R)² R^{2-d}` for `s ∈ [X, R/2]` (the `C^{1,1}` estimate),
`|f(z - y) - u(z)| ⩽ C_E R^{-δ} R^{2-d}` on `B_{R/2}(x)` ((8.74)), the derivatives of `f` satisfy
the bounds of `Ḡ` on `B_{R/2}(x)` (constants `G₁`, `G₂`), and the correctors satisfy (3.85) at `x`
and (3.94) at `y` above `X`, then
`‖g - ∇F‖_{L̲²(B_r(x))} ⩽ C R^{-e} R^{1-d}`, `e = min(θ', δ - θ', θ(1 - θ'), δ₁)`, where
`∇F = ∇f(· - y) + ∑_k (∂_kf(· - y) ∇φ_k + (φ_k - (φ_k ∗ Φ(|· - y|², ·))(y)) ∇∂_kf(· - y))`. -/
theorem vectorRms_grad_sub_ellipticTwoScale_small_le {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {θ θ' δ δ₁ K C₁ CE G₁ G₂ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθ' : 0 ≤ θ') (hK : 0 ≤ K) (hC₁ : 0 ≤
        C₁)
    (hCE : 0 ≤ CE) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂) :
    ∃ K₀ C : ℝ, 0 < K₀ ∧ 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (x y ξ : Vec d) (R c X r : ℝ)
      (f u : Vec d → ℝ) (g : Vec d → Vec d) (φ : Vec d → Vec d → ℝ)
      (Dφ : Vec d → Vec d → Vec d),
      R = euclideanNorm (x - y) → 1 ≤ R → 1 ≤ X → X ≤ r → r ≤ R ^ (1 - δ₁) →
      4 * R ^ (1 - δ₁) ≤ R → X ≤ R ^ (1 - θ') → 2 * R ^ (1 - θ') ≤ R →
      2 * K₀ * d * K ≤ (R ^ (1 - θ')) ^ θ →
      MemLp u 2 (volume.restrict (ball x (R / 2))) →
      (∀ i, MemLp (fun z => (g z - (ξ + ∑ k, ξ k • Dφ (unitVector k) z)) i) 2
        (volume.restrict (ball x (R / 2)))) →
      HasWeakGradient (ball x (R / 2))
        (fun z => u z - (c + dot ξ (z - x) + ∑ k, ξ k * φ (unitVector k) z))
        (fun z => g z - (ξ + ∑ k, ξ k • Dφ (unitVector k) z)) →
      HasWeakDivergence (ball x (R / 2))
        (fun z => (a z).mulVec (g z - (ξ + ∑ k, ξ k • Dφ (unitVector k) z))) (fun _ => 0) →
      (∀ s, X ≤ s → s ≤ R / 2 → scalarRms volume (ball x s)
        (fun z => u z - (c + dot ξ (z - x) + ∑ k, ξ k * φ (unitVector k) z)) ≤
          C₁ * (s / R) ^ 2 * R ^ (2 - (d : ℝ))) →
      (∀ᵐ z ∂(volume.restrict (ball x (R / 2))),
        |f (z - y) - u z| ≤ CE * R ^ (-δ) * R ^ (2 - (d : ℝ))) →
      (∀ z ∈ ball x (R / 2), ∀ k, |coordinateDerivative k f (x - y) -
        coordinateDerivative k f (z - y)| ≤ G₂ * R ^ (-(d : ℝ)) * euclideanNorm (z - x)) →
      (∀ z ∈ ball x (R / 2), |f (z - y) - f (x - y) - dot (gradient f (x - y)) (z - x)| ≤
        G₂ * R ^ (-(d : ℝ)) * euclideanNorm (z - x) ^ 2) →
      (∀ z ∈ ball x (R / 2), ∀ k,
        euclideanNorm (gradient (coordinateDerivative k f) (z - y)) ≤ G₂ * R ^ (-(d : ℝ))) →
      ‖gradient f (x - y)‖ ≤ G₁ * R ^ (1 - (d : ℝ)) →
      (∀ k, HasWeakGradient univ (φ (unitVector k)) (Dφ (unitVector k))) →
      (∀ k, HasWeakDivergence univ
        (fun z => (a z).mulVec (unitVector k + Dφ (unitVector k) z)) (fun _ => 0)) →
      (∀ k i, MemLp (fun z => Dφ (unitVector k) z i) 2 (volume.restrict (ball x (R / 2)))) →
      CorrectorL2Above φ x X θ K → CorrectorOscillationAbove φ y X θ K →
      (∀ k, Measurable (φ (unitVector k))) →
      MemLp (fun z => g z - (gradient f (z - y) + ∑ k,
          (coordinateDerivative k f (z - y) • Dφ (unitVector k) z +
            (φ (unitVector k) z -
              heatKernelConvolution (euclideanSq (z - y)) (φ (unitVector k)) y) •
              gradient (coordinateDerivative k f) (z - y))))
        2 (volume.restrict (ball x r)) ∧
      vectorRms volume (ball x r) (fun z => g z - (gradient f (z - y) + ∑ k,
          (coordinateDerivative k f (z - y) • Dφ (unitVector k) z +
            (φ (unitVector k) z -
              heatKernelConvolution (euclideanSq (z - y)) (φ (unitVector k)) y) •
              gradient (coordinateDerivative k f) (z - y)))) ≤
        C * R ^ (-min θ' (min (δ - θ') (min (θ * (1 - θ')) δ₁))) * R ^ (1 - (d : ℝ)) := by
  obtain ⟨K₀, C, hK₀, hC0, h⟩ := vectorRms_grad_sub_ellipticTwoScale_small_le_of_scales (d := d) hΛ
    hθ hθ1 hθ' hK hC₁ hCE hG₁ hG₂
  refine ⟨K₀, C, hK₀, hC0, fun a x y ξ R c X r f u g φ Dφ hRdef hR1 hX1 hXr hr hr4 hXρ hρR habs =>
    h a x y ξ R c X X r f u g φ Dφ hRdef hR1 hX1 hXr hr hr4 hXρ hρR habs ?_⟩
  linarith

end QSH
