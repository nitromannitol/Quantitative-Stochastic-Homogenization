import QuantitativeStochasticHomogenization.Ch08.Sec06.EllipticStepThree
import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821GreenBar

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
  `ρ ‖p - ξ‖ ⩽ K (E + T + A + d ‖ξ‖ B)`.
-/

open MeasureTheory Set Filter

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

end QSH
