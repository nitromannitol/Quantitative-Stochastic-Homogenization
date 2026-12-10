import QuantitativeStochasticHomogenization.Ch08.Sec06.EllipticStepThree
import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821GreenBar
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma823
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Iteration

/-!
# Section 8.6: Corollary 8.21, (8.75), the elliptic Step 3 for small radii

Armstrong–Kuusi–Mourrat, the proof of Corollary 8.21 (AKM.txt 21443–21445: "we can obtain (8.75)
from (8.74) by repeating the argument of Step 2 in the proof of Theorem 8.20 above, using the
(elliptic) `C^{1,1}` regularity estimate. The details are left to the reader."). The argument
repeated is Step 3 (AKM.txt 21274–21426). Filled gap: the details, deterministic, for a fixed
coefficient field:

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
  `R/2 ⩽ |z - y| ⩽ 3R/2` (the heat average at the variable scale `|z - y|²` of `F`, from (8.82)).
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
`‖u - (c + ξ·(z - x) + ∑ ξ_i φ_i)‖_{L̲²(B_ρ(x))} ⩽ A` and `‖φ_i - (φ_i)_{B_ρ(x)}‖_{L̲²(B_ρ(x))} ⩽ B`,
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

end QSH
