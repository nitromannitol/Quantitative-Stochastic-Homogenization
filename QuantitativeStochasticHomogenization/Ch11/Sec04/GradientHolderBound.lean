import QuantitativeStochasticHomogenization.Ch11.Sec04.BallTranslation
import QuantitativeStochasticHomogenization.Ch11.Sec04.HolderGluing
import QuantitativeStochasticHomogenization.Ch03.Sec01.HalfBallMeyers
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34

/-!
# The Hölder bound for the gradient of a minimizer on a half ball

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of (11.75).

Let `u` be an `L̄`-minimizer in `B_R` with weak gradient `g`, and let `q` and `c` be arbitrary.
At every `x₀ ∈ B_{R/2}`, the Caccioppoli inequality on `B_{R/2}(x₀)` bounds the normalized `L²`
norm of `g - q` on `B_{R/4}(x₀)` by `C R⁻¹` times the normalized `L²` norm of
`u - (q · x + c)` on `B_R`. A local Hölder estimate on balls, applied on `B_{R/16}(x₀)`, then
gives a representative of `g` there that is bounded by `q` and Hölder continuous. These local
representatives are glued by `exists_holder_of_local`.

* `exists_gradient_holder_of_local`: the resulting bound on `B_{R/2}`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem h1_sub_dot {R : ℝ} {u : Vec d → ℝ} {g : Vec d → Vec d} (q : Vec d)
    (hu : H1 (ball (0 : Vec d) R) u g) :
    H1 (ball (0 : Vec d) R) (fun x => u x - dot q x) (fun x => g x - q) := by
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.2 (volume_ball_zero_lt_top R).ne
  exact hu.sub ⟨memLp_dot_ball q R, memLp_const q,
    hasWeakGradient_mono (subset_univ _) (hasWeakGradient_dot q)⟩

private theorem memLp_sub_affine {R : ℝ} {u : Vec d → ℝ} {g : Vec d → Vec d} (q : Vec d) (c : ℝ)
    (hu : H1 (ball (0 : Vec d) R) u g) :
    MemLp (fun x => u x - (dot q x + c)) 2 (volume.restrict (ball (0 : Vec d) R)) := by
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.2 (volume_ball_zero_lt_top R).ne
  exact hu.1.sub ((memLp_dot_ball q R).add (memLp_const c))

private theorem ball_subset_ball_origin_of_mem {x₀ : Vec d} {R t : ℝ}
    (hx : x₀ ∈ ball (0 : Vec d) (R / 2)) (ht : t ≤ R / 2) : ball x₀ t ⊆ ball 0 R := by
  refine ball_subset_ball_of_norm ?_
  have h : euclideanNorm (x₀ - 0) < R / 2 := hx
  linarith

private theorem ball_subset_ball_radius {z : Vec d} {s t : ℝ} (h : s ≤ t) :
    ball z s ⊆ ball z t := fun _ hy => lt_of_lt_of_le hy h

private theorem volume_real_ball_zero_le {x₀ : Vec d} {R : ℝ} :
    volume.real (ball (0 : Vec d) R) ≤ (2 : ℝ) ^ d * volume.real (ball x₀ (R / 2)) := by
  have h := volume_ball_zero_mul (d := d) (L := 2) two_pos (R / 2)
  rw [show 2 * (R / 2) = R by ring] at h
  rw [measureReal_def, measureReal_def, volume_ball_eq_zero_center x₀ (R / 2), h,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Step 1 of the proof of (11.75): the Caccioppoli inequality on `B_{R/2}(x₀)` bounds the
normalized `L²` norm of `g - q` on `B_{R/4}(x₀)` by the normalized `L²` distance of `u` to the
affine function `q · x + c` on `B_R`. -/
private theorem exists_vectorRms_sub_le [NeZero d] (Λ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K),
      LagrangianLawHypotheses P → ∀ R : ℝ, 0 < R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H1 (ball (0 : Vec d) R) u g →
      HasWeakDivergence (ball (0 : Vec d) R) (fun x => effFlux P (g x)) (fun _ => 0) →
      ∀ (q : Vec d) (c : ℝ), ∀ x₀ ∈ ball (0 : Vec d) (R / 2),
        vectorRms volume (ball x₀ (R / 2 / 2)) (fun x => g x - q) ≤
          A / R * scalarRms volume (ball (0 : Vec d) R) (fun x => u x - (dot q x + c)) := by
  obtain ⟨C₁, hC₁, hcac⟩ := caccioppoli_of_monotoneFlux_ball (d := d)
    (Λ := max (Λ ^ 2) 1) (le_max_right _ _)
  refine ⟨2 * C₁ * Real.sqrt ((2 : ℝ) ^ d), by positivity, ?_⟩
  intro K hK P hP R hR u g hu hdiv q c x₀ hx₀
  have hsub : ball x₀ (R / 2) ⊆ ball 0 R := ball_subset_ball_origin_of_mem hx₀ le_rfl
  have hH : H1 (ball x₀ (R / 2)) (fun x => u x - dot q x) (fun x => g x - q) :=
    (h1_sub_dot q hu).mono hsub
  have hdiv' : HasWeakDivergence (ball x₀ (R / 2))
      (fun x => effFlux P (g x) - effFlux P q) (fun _ => (0 : ℝ) - 0) :=
    hasWeakDivergence_sub (hasWeakDivergence_mono_set hsub hdiv)
      (hasWeakDivergence_mono_set (subset_univ _) (hasWeakDivergence_const_field _))
  rw [sub_self] at hdiv'
  have key := hcac x₀ (R / 2) (by positivity) _ _ _ hH.1
    (fun ρ hρ => hH.2.1.mono_measure
      (Measure.restrict_mono (ball_subset_ball_radius hρ.le) le_rfl))
    hH.2.2 hdiv'
    (ae_of_all _ fun x => euclideanSq_sub_le_dot_effFlux_sub hK hP q (g x))
    (ae_of_all _ fun x => (euclideanNorm_effFlux_sub_le_mul hK hP q (g x)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
  have hfin : volume (ball x₀ (R / 2)) ≠ ⊤ :=
    ((volume_ball_eq_zero_center x₀ _).trans_lt (volume_ball_zero_lt_top _)).ne
  have hmean := scalarRms_sub_setAverage_le_sub_const hfin hH.1 c
  have e : (fun x => u x - dot q x - c) = fun x => u x - (dot q x + c) := by
    funext x
    ring
  rw [e] at hmean
  have hint : IntegrableOn (fun x => (u x - (dot q x + c)) ^ 2) (ball 0 R) volume :=
    (memLp_sub_affine q c hu).integrable_sq
  have hcomp := scalarRms_le_sqrt_mul_of_subset hsub (volume_ball_ne_zero' x₀ (by positivity))
    (volume_ball_zero_lt_top R).ne volume_real_ball_zero_le (by positivity) hint
  have hS := scalarRms_nonneg (ball (0 : Vec d) R) (fun x => u x - (dot q x + c))
  calc vectorRms volume (ball x₀ (R / 2 / 2)) (fun x => g x - q)
      ≤ C₁ / (R / 2) * scalarRms volume (ball x₀ (R / 2))
          (fun x => u x - dot q x - ⨍ y in ball x₀ (R / 2), (u y - dot q y)) := key
    _ ≤ C₁ / (R / 2) * (Real.sqrt ((2 : ℝ) ^ d) *
          scalarRms volume (ball (0 : Vec d) R) (fun x => u x - (dot q x + c))) :=
        mul_le_mul_of_nonneg_left (hmean.trans hcomp) (by positivity)
    _ = 2 * C₁ * Real.sqrt ((2 : ℝ) ^ d) / R *
          scalarRms volume (ball (0 : Vec d) R) (fun x => u x - (dot q x + c)) := by
        field_simp

private theorem holder_constant_le {A C₀ S R β e : ℝ} (hA : 0 < A) (hC₀ : 0 < C₀) (hS : 0 ≤ S)
    (hR : 0 < R) (hβ : 0 < β) (he : 0 ≤ e) :
    max (C₀ * (R / 16) ^ (-β) * (A / R * S)) (2 * (C₀ * (A / R * S)) * (2 / (R / 16)) ^ β) *
        e ^ β ≤ 2 * 32 ^ β * C₀ * A / R * (e / R) ^ β * S := by
  have hb : 0 < R ^ β := Real.rpow_pos_of_pos hR β
  have hp : 0 < (16 : ℝ) ^ β := Real.rpow_pos_of_pos (by norm_num) β
  have hps : (16 : ℝ) ^ β ≤ 32 ^ β := Real.rpow_le_rpow (by norm_num) (by norm_num) hβ.le
  have ha : 0 ≤ e ^ β := Real.rpow_nonneg he β
  have e1 : (R / 16) ^ (-β) = 16 ^ β / R ^ β := by
    rw [Real.rpow_neg (by positivity), Real.div_rpow hR.le (by norm_num), inv_div]
  have e2 : (2 / (R / 16)) ^ β = 32 ^ β / R ^ β := by
    rw [show 2 / (R / 16) = 32 / R by field_simp; norm_num, Real.div_rpow (by norm_num) hR.le]
  rw [e1, e2, Real.div_rpow he hR.le, max_mul_of_nonneg _ _ ha]
  refine max_le ?_ ?_
  · rw [← sub_nonneg]
    have h : 2 * 32 ^ β * C₀ * A / R * (e ^ β / R ^ β) * S -
        C₀ * (16 ^ β / R ^ β) * (A / R * S) * e ^ β =
        C₀ * A * S * e ^ β / (R * R ^ β) * (2 * 32 ^ β - 16 ^ β) := by
      field_simp
    rw [h]
    exact mul_nonneg (by positivity) (by linarith)
  · apply le_of_eq
    field_simp

private theorem sup_bound_le {A C₀ S R β : ℝ} (hA : 0 < A) (hC₀ : 0 < C₀) (hS : 0 ≤ S)
    (hR : 0 < R) (hβ : 0 < β) : C₀ * (A / R * S) ≤ 2 * 32 ^ β * C₀ * A / R * S := by
  have h1 : (1 : ℝ) ≤ 32 ^ β := Real.one_le_rpow (by norm_num) hβ.le
  rw [← sub_nonneg]
  have h : 2 * 32 ^ β * C₀ * A / R * S - C₀ * (A / R * S) =
      C₀ * A * S / R * (2 * 32 ^ β - 1) := by
    field_simp
  rw [h]
  exact mul_nonneg (by positivity) (by linarith)

private theorem euclideanNorm_eq_zero_of_isEmpty (x : Vec 0) : euclideanNorm x = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

/-- **The Hölder bound for the gradient of an `L̄`-minimizer on a half ball.** The hypothesis
`hloc` is the local estimate on balls; this derives from it the bound on `B_{R/2}` in terms of
the affine approximation of `u` on `B_R`. -/
theorem exists_gradient_holder_of_local {Λ β C₀ : ℝ} (hβ : 0 < β) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K),
      LagrangianLawHypotheses P →
      (∀ (x₀ : Vec d) (ρ : ℝ), 0 < ρ → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H1 (ball x₀ (4 * ρ)) u g →
        HasWeakDivergence (ball x₀ (4 * ρ)) (fun x => effFlux P (g x)) (fun _ => 0) →
        ∀ q : Vec d, ∃ G : Vec d → Vec d, (∀ᵐ y ∂volume, y ∈ ball x₀ ρ → G y = g y) ∧
          (∀ y ∈ ball x₀ ρ,
            euclideanNorm (G y - q) ≤ C₀ * vectorRms volume (ball x₀ (4 * ρ)) (fun x => g x - q)) ∧
          ∀ y ∈ ball x₀ ρ, ∀ z ∈ ball x₀ ρ, euclideanNorm (G y - G z) ≤
            C₀ * ρ ^ (-β) * vectorRms volume (ball x₀ (4 * ρ)) (fun x => g x - q) *
              euclideanNorm (y - z) ^ β) →
      ∀ R : ℝ, 0 < R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H1 (ball 0 R) u g → HasWeakDivergence (ball 0 R) (fun x => effFlux P (g x)) (fun _ => 0) →
        ∀ (q : Vec d) (c : ℝ), ∃ G : Vec d → Vec d,
          (∀ᵐ x ∂volume, x ∈ ball (0 : Vec d) (R / 2) → G x = g x) ∧
          (∀ x ∈ ball (0 : Vec d) (R / 2), euclideanNorm (G x - q) ≤
            C / R * scalarRms volume (ball (0 : Vec d) R) (fun x => u x - (dot q x + c))) ∧
          ∀ x ∈ ball (0 : Vec d) (R / 2), ∀ y ∈ ball (0 : Vec d) (R / 2),
            euclideanNorm (G x - G y) ≤ C / R * (euclideanNorm (x - y) / R) ^ β *
              scalarRms volume (ball (0 : Vec d) R) (fun x => u x - (dot q x + c)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun K _ P _ _ R hR u g _ _ q c => ⟨g, ae_of_all _ fun _ _ => rfl,
      fun x _ => ?_, fun x _ y _ => ?_⟩⟩
    · rw [euclideanNorm_eq_zero_of_isEmpty]
      exact mul_nonneg (by positivity) (scalarRms_nonneg _ _)
    · rw [euclideanNorm_eq_zero_of_isEmpty]
      exact mul_nonneg (mul_nonneg (by positivity)
        (Real.rpow_nonneg (div_nonneg (Real.sqrt_nonneg _) hR.le) β)) (scalarRms_nonneg _ _)
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨A, hA, hvec⟩ := exists_vectorRms_sub_le (d := d) Λ
  refine ⟨2 * 32 ^ β * C₀ * A, by positivity, ?_⟩
  intro K hK P hP hloc R hR u g hu hdiv q c
  have hS := scalarRms_nonneg (ball (0 : Vec d) R) (fun x => u x - (dot q x + c))
  set S := scalarRms volume (ball (0 : Vec d) R) (fun x => u x - (dot q x + c)) with hSdef
  have hlocal : ∀ x₀ ∈ ball (0 : Vec d) (R / 2), ∃ G : Vec d → Vec d,
      (∀ᵐ y ∂volume, y ∈ ball x₀ (R / 16) → G y = g y) ∧
      (∀ y ∈ ball x₀ (R / 16), euclideanNorm (G y - q) ≤ C₀ * (A / R * S)) ∧
      ∀ y ∈ ball x₀ (R / 16), ∀ z ∈ ball x₀ (R / 16), euclideanNorm (G y - G z) ≤
        C₀ * (R / 16) ^ (-β) * (A / R * S) * euclideanNorm (y - z) ^ β := by
    intro x₀ hx₀
    have hsub : ball x₀ (4 * (R / 16)) ⊆ ball 0 R :=
      ball_subset_ball_origin_of_mem hx₀ (by linarith)
    obtain ⟨G, hG1, hG2, hG3⟩ := hloc x₀ (R / 16) (by positivity) u g (hu.mono hsub)
      (hasWeakDivergence_mono_set hsub hdiv) q
    have hV : vectorRms volume (ball x₀ (4 * (R / 16))) (fun x => g x - q) ≤ A / R * S := by
      rw [show 4 * (R / 16) = R / 2 / 2 by ring]
      exact hvec K hK P hP R hR u g hu hdiv q c x₀ hx₀
    have hρ : 0 ≤ C₀ * (R / 16) ^ (-β) := by positivity
    exact ⟨G, hG1, fun y hy => (hG2 y hy).trans (mul_le_mul_of_nonneg_left hV hC₀.le),
      fun y hy z hz => (hG3 y hy z hz).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hV hρ) (Real.rpow_nonneg (Real.sqrt_nonneg _) β))⟩
  obtain ⟨G, hGg, hGq, hGh⟩ := exists_holder_of_local (U := ball (0 : Vec d) (R / 2))
    (δ := R / 16) (by positivity) hβ q hlocal
  refine ⟨G, hGg, fun x hx => (hGq x hx).trans (sup_bound_le hA hC₀ hS hR hβ),
    fun x hx y hy => (hGh x hx y hy).trans ?_⟩
  exact holder_constant_le hA hC₀ hS hR hβ (Real.sqrt_nonneg _)

end QSH
