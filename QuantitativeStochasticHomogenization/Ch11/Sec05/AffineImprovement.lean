import QuantitativeStochasticHomogenization.Ch11.Sec05.EffectiveAffineDecay
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus

/-!
# One-step improvement of affine flatness

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.13.

If `u` is close in `B_{t/2}` to a solution `ū` of the homogenized equation, then the decay
estimate for `ū` of (11.106) and the triangle inequality for the normalized `L²` norm show that
the affine flatness of `u` improves by a factor `1/2` from `B_t` to `B_{θt}`, up to the
approximation error.

* `affineFlatness_le_of_decay`: the deterministic comparison of the affine flatness of `u` and `ū`.
* `exists_affineFlatness_improvement`: the one-step improvement.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem memLp_dot_add_const (q : Vec d) (c R : ℝ) :
    MemLp (fun x => dot q x + c) 2 (volume.restrict (ball (0 : Vec d) R)) :=
  (memLp_dot_ball q R).add (memLp_const c)

private theorem memLp_ball_of_le {r R : ℝ} (hrR : r ≤ R) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball (0 : Vec d) R))) :
    MemLp f 2 (volume.restrict (ball (0 : Vec d) r)) :=
  hf.mono_measure (Measure.restrict_mono (ball_zero_subset_ball_zero hrR) le_rfl)

private theorem iInf_affine_nonneg (U : Set (Vec d)) (f : Vec d → ℝ) :
    0 ≤ ⨅ qc : Vec d × ℝ, scalarRms volume U (fun x => f x - (dot qc.1 x + qc.2)) :=
  Real.iInf_nonneg fun _ => scalarRms_nonneg _ _

private theorem iInf_affine_le (U : Set (Vec d)) (f : Vec d → ℝ) (qc : Vec d × ℝ) :
    ⨅ qc : Vec d × ℝ, scalarRms volume U (fun x => f x - (dot qc.1 x + qc.2)) ≤
      scalarRms volume U (fun x => f x - (dot qc.1 x + qc.2)) :=
  ciInf_le ⟨0, by rintro _ ⟨qc', rfl⟩; exact scalarRms_nonneg _ _⟩ qc

/-- **Comparison of affine flatness.**  If `ū` has affine flatness on `B_{θt}` controlled by `D`
times that on `B_{t/2}`, then the affine flatness of `u` on `B_{θt}` is controlled by `D` times
that of `u` on `B_t` plus the distance from `u` to `ū` on `B_{t/2}`. -/
theorem affineFlatness_le_of_decay {θ t D : ℝ} (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (ht : 0 < t)
    (hD : 0 ≤ D) {u ubar : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) t)))
    (hubar : MemLp ubar 2 (volume.restrict (ball (0 : Vec d) (t / 2))))
    (hdecay : ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) (θ * t))
        (fun x => ubar x - (dot qc.1 x + qc.2)) ≤
      D * ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) (t / 2))
        (fun x => ubar x - (dot qc.1 x + qc.2))) :
    ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) (θ * t))
        (fun x => u x - (dot qc.1 x + qc.2)) ≤
      D * (Real.sqrt (2 ^ d) * (⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) t)
        (fun x => u x - (dot qc.1 x + qc.2))) +
          scalarRms volume (ball (0 : Vec d) (t / 2)) (fun x => u x - ubar x)) +
        Real.sqrt ((1 / (2 * θ)) ^ d) *
          scalarRms volume (ball (0 : Vec d) (t / 2)) (fun x => u x - ubar x) := by
  have hθt : θ * t ≤ t / 2 := by nlinarith
  have hθt0 : 0 < θ * t := mul_pos hθ ht
  have ht2 : 0 < t / 2 := by positivity
  have hu2 : MemLp u 2 (volume.restrict (ball (0 : Vec d) (t / 2))) :=
    memLp_ball_of_le (by linarith) hu
  have hdiff : MemLp (fun x => u x - ubar x) 2 (volume.restrict (ball (0 : Vec d) (t / 2))) :=
    hu2.sub hubar
  set E := scalarRms volume (ball (0 : Vec d) (t / 2)) (fun x => u x - ubar x) with hE
  have hE0 : 0 ≤ E := scalarRms_nonneg _ _
  set S := Real.sqrt ((1 / (2 * θ)) ^ d) with hS
  set s := Real.sqrt (2 ^ d : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hr : (t / 2) / (θ * t) = 1 / (2 * θ) := by field_simp
  have hErr : scalarRms volume (ball (0 : Vec d) (θ * t)) (fun x => u x - ubar x) ≤ S * E := by
    have := scalarRms_ball_le (d := d) hθt0 hθt hdiff
    rwa [hr] at this
  have hr2 : t / (t / 2) = 2 := by field_simp
  set Ib := ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) (θ * t))
    (fun x => ubar x - (dot qc.1 x + qc.2)) with hIb
  set Ih := ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) (t / 2))
    (fun x => ubar x - (dot qc.1 x + qc.2)) with hIh
  set It := ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) t)
    (fun x => u x - (dot qc.1 x + qc.2)) with hIt
  have hIt0 : 0 ≤ It := iInf_affine_nonneg _ _
  have hA : ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) (θ * t))
      (fun x => u x - (dot qc.1 x + qc.2)) ≤ Ib + S * E := by
    have h1 : (⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) (θ * t))
        (fun x => u x - (dot qc.1 x + qc.2))) - S * E ≤ Ib := by
      refine le_ciInf fun qc => ?_
      have hf : MemLp (fun x => ubar x - (dot qc.1 x + qc.2)) 2
          (volume.restrict (ball (0 : Vec d) (θ * t))) :=
        memLp_ball_of_le hθt (hubar.sub (memLp_dot_add_const qc.1 qc.2 _))
      have hg : MemLp (fun x => u x - ubar x) 2 (volume.restrict (ball (0 : Vec d) (θ * t))) :=
        memLp_ball_of_le hθt hdiff
      have h2 := scalarRms_add_le hf hg
      have e : (fun x => (ubar x - (dot qc.1 x + qc.2)) + (u x - ubar x)) =
          fun x => u x - (dot qc.1 x + qc.2) := funext fun x => by ring
      rw [e] at h2
      have h3 := iInf_affine_le (ball (0 : Vec d) (θ * t)) u qc
      linarith
    linarith
  have hB : Ih ≤ s * It + E := by
    have h1 : (Ih - E) / s ≤ It := by
      refine le_ciInf fun qc => ?_
      have hf : MemLp (fun x => u x - (dot qc.1 x + qc.2)) 2
          (volume.restrict (ball (0 : Vec d) (t / 2))) :=
        hu2.sub (memLp_dot_add_const qc.1 qc.2 _)
      have h2 := scalarRms_sub_le hf hdiff
      have e : (fun x => (u x - (dot qc.1 x + qc.2)) - (u x - ubar x)) =
          fun x => ubar x - (dot qc.1 x + qc.2) := funext fun x => by ring
      rw [e] at h2
      have h3 := iInf_affine_le (ball (0 : Vec d) (t / 2)) ubar qc
      have hfu : MemLp (fun x => u x - (dot qc.1 x + qc.2)) 2
          (volume.restrict (ball (0 : Vec d) t)) := hu.sub (memLp_dot_add_const qc.1 qc.2 t)
      have h4 := scalarRms_ball_le (d := d) ht2 (by linarith : t / 2 ≤ t) hfu
      rw [hr2] at h4
      rw [div_le_iff₀ hs0]
      linarith
    rw [div_le_iff₀ hs0] at h1
    linarith
  calc _ ≤ Ib + S * E := hA
    _ ≤ D * Ih + S * E := by linarith
    _ ≤ _ := by nlinarith

/-- **One-step improvement of affine flatness** (proof of Theorem 11.13): there are
`θ ∈ (0, 1/4]` and `C` depending only on `d` and `Λ` such that, if `ū` solves the homogenized
equation in `B_{t/2}`, then
`(θt)⁻¹ inf_{P₁} ‖u - p‖_{L̲²(B_{θt})} ≤ ½ t⁻¹ inf_{P₁} ‖u - p‖_{L̲²(B_t)}
  + C t⁻¹ ‖u - ū‖_{L̲²(B_{t/2})}`. -/
theorem exists_affineFlatness_improvement (hd : 2 ≤ d) (Λ : ℝ) :
    ∃ θ C : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 ≤ C ∧ ∀ K : ℝ, 1 ≤ K →
      ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P → ∀ t : ℝ, 0 < t →
      ∀ (u ubar : Vec d → ℝ) (gbar : Vec d → Vec d),
      MemLp u 2 (volume.restrict (ball 0 t)) → H1 (ball 0 (t / 2)) ubar gbar →
      HasWeakDivergence (ball 0 (t / 2)) (fun x => effFlux P (gbar x)) (fun _ => 0) →
      1 / (θ * t) * ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) (θ * t))
          (fun x => u x - (dot qc.1 x + qc.2)) ≤
        1 / 2 * (1 / t * ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) t)
          (fun x => u x - (dot qc.1 x + qc.2))) +
        C * (1 / t * scalarRms volume (ball (0 : Vec d) (t / 2)) (fun x => u x - ubar x)) := by
  obtain ⟨β, C₁, hβ, hC₁, hdec⟩ := exists_affine_decay_effFlux hd Λ
  set s := Real.sqrt (2 ^ d : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set A := 2 * C₁ * 2 ^ β * s with hA
  have hA0 : 0 ≤ A := by positivity
  set M := 2 * A + 1 with hM
  have hM0 : 0 < M := by positivity
  set θ := min (1 / 4) (M ^ (-(1 / β))) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (Real.rpow_pos_of_pos hM0 _)
  have hθ4 : θ ≤ 1 / 4 := min_le_left _ _
  have hθβ : θ ^ β ≤ M⁻¹ := by
    have h1 : θ ^ β ≤ (M ^ (-(1 / β))) ^ β :=
      Real.rpow_le_rpow hθ0.le (min_le_right _ _) hβ.le
    rwa [← Real.rpow_mul hM0.le, neg_mul, one_div, inv_mul_cancel₀ hβ.ne', Real.rpow_neg_one]
      at h1
  have hkey : A * θ ^ β ≤ 1 / 2 := by
    calc A * θ ^ β ≤ A * M⁻¹ := mul_le_mul_of_nonneg_left hθβ hA0
      _ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hM0]
        linarith
  set S := Real.sqrt ((1 / (2 * θ)) ^ d) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set D := C₁ * (2 * θ) ^ (1 + β) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨θ, θ⁻¹ * (D + S), hθ0, hθ4, by positivity, ?_⟩
  intro K hK P hP t ht u ubar gbar hu hubar hdiv
  have hdecay := hdec K hK P hP (2 * θ) (by positivity) (by linarith) (t / 2) (by positivity)
    ubar gbar hubar hdiv
  have e : 2 * θ * (t / 2) = θ * t := by ring
  rw [e] at hdecay
  have hmain := affineFlatness_le_of_decay hθ0 hθ4 ht hD0 hu hubar.1 hdecay
  set It := ⨅ qc : Vec d × ℝ, scalarRms volume (ball (0 : Vec d) t)
    (fun x => u x - (dot qc.1 x + qc.2)) with hIt
  set E := scalarRms volume (ball (0 : Vec d) (t / 2)) (fun x => u x - ubar x) with hE
  have hIt0 : 0 ≤ It := iInf_affine_nonneg _ _
  have hE0 : 0 ≤ E := scalarRms_nonneg _ _
  have hDs : D * s / θ ≤ 1 / 2 := by
    have : D * s / θ = A * θ ^ β := by
      rw [hD, hA, Real.rpow_add (by positivity), Real.rpow_one, Real.mul_rpow (by norm_num)
        hθ0.le]
      field_simp
    rwa [this]
  have hpos : 0 < θ * t := mul_pos hθ0 ht
  calc 1 / (θ * t) * _ ≤ 1 / (θ * t) * (D * (s * It + E) + S * E) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = D * s / θ * (1 / t * It) + θ⁻¹ * (D + S) * (1 / t * E) := by
        field_simp
        ring
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_right hDs (by positivity : 0 ≤ 1 / t * It)
        linarith

end QSH
