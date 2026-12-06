import QuantitativeStochasticHomogenization.Ch11.Sec05.AffineImprovement
import QuantitativeStochasticHomogenization.Ch11.Sec05.OscillationIteration
import QuantitativeStochasticHomogenization.Ch11.Sec05.HalfBallMeyersFlux
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition115
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch01.Sec05.HarmonicInterior

/-!
# The gradient bound from the harmonic approximation at a fixed level

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.13 (deterministic part).

If every solution with normalized oscillation at most `H (M' + K)` on a ball `B_t`, `t ≥ X`, is
approximated on `B_{t/2}` by a solution of the homogenized equation with the error
`C_P t^{-γ} (K + H (M' + K))`, then the improvement of the affine flatness
(`exists_affineFlatness_improvement`) and the downward iteration of the oscillation
(`exists_oscillation_le_of_flatness_improvement`) keep the oscillation at the scales `θ^j R`
below `H (M' + K)`, and the Meyers estimate on the half ball (`meyers_halfBall_flux`) bounds the
gradient.

* `exists_gradient_bound_of_harmonicApprox`: the gradient bound.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A geometric sequence with ratio `1 / q` has partial sums bounded by the next term over
`1 - q`. -/
private theorem sum_range_le_of_geometric {ε : ℕ → ℝ} {q : ℝ} (hq1 : q < 1)
    (hε : ∀ j, 0 ≤ ε j) (hrec : ∀ j, q * ε (j + 1) = ε j) (J : ℕ) :
    ∑ j ∈ Finset.range J, ε j ≤ ε J / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  induction J with
  | zero => simpa using div_nonneg (hε 0) h1q.le
  | succ J ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    rw [div_add' _ _ _ h1q.ne', div_le_div_iff_of_pos_right h1q, ← hrec J]
    nlinarith [hε (J + 1), mul_nonneg (hε (J + 1)) (sq_nonneg (1 - q))]

/-- A solution on a ball is a solution on every smaller ball. -/
private theorem isSolution_mono_ball {K Λ : ℝ} {L : Lagrangian d Λ K} {U V : Set (Vec d)}
    (hVU : V ⊆ U) {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H1 U u g)
    (hsol : L.IsSolution U u g) : L.IsSolution V u g := by
  have hV := hu.mono hVU
  refine ⟨⟨hV.2.2, fun W _ hWV => ⟨hV.1.mono_measure (Measure.restrict_mono hWV le_rfl),
    hV.2.1.mono_measure (Measure.restrict_mono hWV le_rfl)⟩⟩, ?_⟩
  exact TwoScale.hasWeakDivergence_mono hVU hsol.2

/-- **Gradient bound on `B_r` from the Meyers estimate on `B_{2r}`**: the normalized `L²` norm of
`∇u` on `B_r` is at most `C ((2r)⁻¹ ‖u - (u)_{B_{2r}}‖_{L̲²(B_{2r})} + K)`. -/
private theorem exists_vectorRms_le_osc (hd : 2 ≤ d) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K : ℝ} (L : Lagrangian d Λ K), 0 ≤ K → ∀ r : ℝ, 0 < r →
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 (ball 0 (2 * r)) u g →
      HasWeakDivergence (ball 0 (2 * r)) (fun x => L.flux (g x) x) (fun _ => 0) →
      vectorRms volume (ball 0 r) g ≤ C * (1 / (2 * r) * scalarRms volume (ball 0 (2 * r))
        (fun x => u x - ⨍ y in ball 0 (2 * r), u y) + K) := by
  obtain ⟨δ, C, hδ, hC, hM⟩ := meyers_halfBall_flux hd Λ
  refine ⟨C, hC, fun {K} L hK r hr u g hug hdiv => ?_⟩
  have h := hM L (2 * r) (by linarith) u g hug hdiv
  rw [show 2 * r / 2 = r by ring] at h
  have hU0 : volume (ball (0 : Vec d) r) ≠ 0 := (volume_ball_pos_of_pos 0 hr).ne'
  have hUt : volume (ball (0 : Vec d) r) ≠ ⊤ := volume_ball_ne_top' 0 r
  have hg : MemLp g 2 (volume.restrict (ball (0 : Vec d) r)) :=
    (hug.mono (ball_zero_subset_ball_zero (by linarith))).2.1
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn (ball (0 : Vec d) r)) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hU0)
      (lt_top_iff_ne_top.2 hUt)
  have h2 : PDE.eLpMeanNormOn (ball (0 : Vec d) r) 2 (fun x => euclideanNorm (g x)) ≤
      PDE.eLpMeanNormOn (ball (0 : Vec d) r) (ENNReal.ofReal (2 + δ))
        (fun x => euclideanNorm (g x)) :=
    eLpNorm_le_eLpNorm_of_exponent_le
      (by rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal (by linarith))
  rw [eLpMeanNormOn_two_euclideanNorm_eq_vectorRms hU0 hg] at h2
  have hnn : 0 ≤ C * ((2 * r)⁻¹ * scalarRms volume (ball 0 (2 * r))
      (fun x => u x - ⨍ y in ball 0 (2 * r), u y) + K) :=
    mul_nonneg hC (add_nonneg (mul_nonneg (inv_nonneg.2 (by linarith)) (scalarRms_nonneg _ _)) hK)
  rw [one_div]
  exact (ENNReal.ofReal_le_ofReal_iff hnn).1 (h2.trans h)

/-- **The oscillation at the scale `θ^J R`** from the approximation at the scales `θ^j R`,
`j < J`: the oscillation stays below the threshold `B` at the scale `θ^J R`. -/
private theorem exists_oscillation_core (hd : 2 ≤ d) (Λ : ℝ) :
    ∃ θ c₁ c₂ CI : ℝ, 0 < θ ∧ θ ≤ 1 / 4 ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ CI ∧ ∀ K : ℝ, 1 ≤ K →
      ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (L : Lagrangian d Λ K) (X CP γ B E : ℝ), 0 ≤ CP → 0 ≤ B →
      ∀ R : ℝ, 0 < R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      H1 (ball 0 R) u g → L.IsSolution (ball 0 R) u g → ∀ J : ℕ, X ≤ θ ^ J * R →
      (∀ t : ℝ, X ≤ t → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H1 (ball 0 t) u g → L.IsSolution (ball 0 t) u g →
        1 / t * scalarRms volume (ball 0 t) (fun x => u x - ⨍ y in ball 0 t, u y) ≤ B →
        ∃ (ubar : Vec d → ℝ) (gbar : Vec d → Vec d), H1 (ball 0 (t / 2)) ubar gbar ∧
          HasWeakDivergence (ball 0 (t / 2)) (fun x => effFlux P (gbar x)) (fun _ => 0) ∧
          1 / t * scalarRms volume (ball 0 (t / 2)) (fun x => u x - ubar x) ≤
            CP * t ^ (-γ) * (K + B)) →
      ∑ j ∈ Finset.range J, (θ ^ j * R) ^ (-γ) ≤ E →
      c₁ * (1 / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y)) +
        c₂ * (CI * CP * (K + B)) * E ≤ B →
      1 / (θ ^ J * R) * scalarRms volume (ball 0 (θ ^ J * R))
          (fun x => u x - ⨍ y in ball 0 (θ ^ J * R), u y) ≤ B := by
  obtain ⟨θ, CI, hθ, hθ4, hCI, hI⟩ := exists_affineFlatness_improvement hd Λ
  obtain ⟨c₁, c₂, hc₁, hc₂, hT2⟩ := exists_oscillation_le_of_flatness_improvement (d := d) hθ hθ4
  refine ⟨θ, c₁, c₂, CI, hθ, hθ4, hc₁, hc₂, hCI, fun K hK P hP L X CP γ B E hCP hB R hR u g hu
    hsol J hXJ hyp hsum hBE => ?_⟩
  have hθ1 : θ ≤ 1 := by linarith
  have hA : 0 ≤ CI * CP * (K + B) := by
    have : 0 ≤ K := by linarith
    positivity
  have hstep := hT2 R hR u hu.1 J (fun j => (θ ^ j * R) ^ (-γ)) (CI * CP * (K + B)) B E
    (fun j => Real.rpow_nonneg (by positivity) _) hA hsum
  refine (hstep ?_ hBE J le_rfl).trans hBE
  intro j hj hosc
  have hjR : θ ^ j * R ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ1)
  have hjJ : θ ^ J * R ≤ θ ^ j * R :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ.le hθ1 hj.le) hR.le
  have ht0 : 0 < θ ^ j * R := by positivity
  have hug := hu.mono (ball_zero_subset_ball_zero hjR)
  obtain ⟨ubar, gbar, h1, h2, h3⟩ := hyp (θ ^ j * R) (hXJ.trans hjJ) u g hug
    (isSolution_mono_ball (ball_zero_subset_ball_zero hjR) hu hsol) hosc
  have h := hI K hK P hP (θ ^ j * R) ht0 u ubar gbar hug.1 h1 h2
  rw [show θ ^ (j + 1) * R = θ * (θ ^ j * R) by ring]
  have h4 := mul_le_mul_of_nonneg_left h3 hCI
  refine h.trans ?_
  have e : (θ ^ j * R) ^ (-γ) * (CI * CP * (K + B)) =
      CI * (CP * (θ ^ j * R) ^ (-γ) * (K + B)) := by ring
  rw [e]
  linarith

/-- There is a scale above which `Cst Y^{-γ}` is at most `H / 2`. -/
private theorem exists_scale_mul_rpow_le {Cst H γ : ℝ} (hCst : 0 ≤ Cst) (hH : 0 < H) (hγ : 0 < γ) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ Y : ℝ, X₀ ≤ Y → Cst * Y ^ (-γ) ≤ H / 2 := by
  refine ⟨max 1 ((2 * Cst / H) ^ (1 / γ)), le_max_left _ _, fun Y hY => ?_⟩
  have hY0 : 0 < Y := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hY
  have h1 : ((2 * Cst / H) ^ (1 / γ)) ^ γ = 2 * Cst / H := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one]
  have hYγ : 2 * Cst / H ≤ Y ^ γ := by
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hY) hγ.le
  rw [Real.rpow_neg hY0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hY0 _)]
  rw [div_le_iff₀ hH] at hYγ
  nlinarith

/-- The bookkeeping of constants: the oscillation budget is at most `H (M' + K)`. -/
private theorem budget_le {c₁ c₂ CI CP K M' H o ε q : ℝ} (hc₂ : 0 ≤ c₂) (hCI : 0 ≤ CI)
    (hCP : 0 ≤ CP) (hK : 0 ≤ K) (hM : 0 ≤ M') (hH : 4 * c₁ ≤ H) (hc₁ : 0 ≤ c₁) (hq : q < 1)
    (ho : o ≤ M') (hε : 0 ≤ ε) (hCst : c₂ * CI * CP * (1 + H) / (1 - q) * ε ≤ H / 2) :
    c₁ * o + c₂ * (CI * CP * (K + H * (M' + K))) * (ε / (1 - q)) ≤ H * (M' + K) := by
  have h1q : 0 < 1 - q := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hKB : K + H * (M' + K) ≤ (1 + H) * (M' + K) := by nlinarith
  have h1 : c₂ * (CI * CP * (K + H * (M' + K))) * (ε / (1 - q)) ≤
      c₂ * (CI * CP * ((1 + H) * (M' + K))) * (ε / (1 - q)) := by gcongr
  have h2 : c₂ * (CI * CP * ((1 + H) * (M' + K))) * (ε / (1 - q)) =
      c₂ * CI * CP * (1 + H) / (1 - q) * ε * (M' + K) := by
    field_simp
  have h3 : c₂ * CI * CP * (1 + H) / (1 - q) * ε * (M' + K) ≤ H / 2 * (M' + K) :=
    mul_le_mul_of_nonneg_right hCst (by linarith)
  have h4 : c₁ * o ≤ c₁ * M' := mul_le_mul_of_nonneg_left ho hc₁
  nlinarith

/-- The partial sums of `(θ^j R)^{-γ}` are bounded by `(θ^J R)^{-γ} / (1 - θ^γ)`. -/
private theorem sum_rpow_le {θ R γ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hR : 0 < R) (hγ : 0 < γ)
    (J : ℕ) :
    ∑ j ∈ Finset.range J, (θ ^ j * R) ^ (-γ) ≤ (θ ^ J * R) ^ (-γ) / (1 - θ ^ γ) := by
  refine sum_range_le_of_geometric
    (Real.rpow_lt_one hθ.le hθ1 hγ) (fun j => Real.rpow_nonneg (by positivity) _)
    (fun j => ?_) J
  rw [show θ ^ (j + 1) * R = θ * (θ ^ j * R) by ring, Real.mul_rpow hθ.le (by positivity),
    ← mul_assoc, ← Real.rpow_add hθ, add_neg_cancel, Real.rpow_zero, one_mul]

/-- The scale `θ^J R` with `θ^{J+1} R < 2 r ≤ θ^J R`. -/
private theorem exists_pow_scale {θ R r : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hr : 0 < r)
    (hrR : 2 * r ≤ R) : ∃ J : ℕ, 2 * r ≤ θ ^ J * R ∧ θ * (θ ^ J * R) < 2 * r := by
  have hR0 : 0 < R := by linarith
  obtain ⟨J, hJ1, hJ2⟩ := exists_nat_pow_near_of_lt_one (x := 2 * r / R) (y := θ)
    (by positivity) ((div_le_one hR0).2 hrR) hθ hθ1
  rw [lt_div_iff₀ hR0] at hJ1
  rw [div_le_iff₀ hR0] at hJ2
  exact ⟨J, hJ2, by rw [show θ * (θ ^ J * R) = θ ^ (J + 1) * R by ring]; exact hJ1⟩

/-- The oscillation at the scale `2r` is controlled by that at a comparable larger scale `t`. -/
private theorem oscillation_two_mul_le {θ t r B : ℝ} (hθ : 0 < θ) (hr : 0 < r) (h1 : 2 * r ≤ t)
    (h2 : θ * t < 2 * r) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) t)))
    (hB : 1 / t * scalarRms volume (ball 0 t) (fun x => u x - ⨍ y in ball 0 t, u y) ≤ B) :
    1 / (2 * r) * scalarRms volume (ball 0 (2 * r)) (fun x => u x - ⨍ y in ball 0 (2 * r), u y) ≤
      Real.sqrt ((1 / θ) ^ d) * (1 / θ) * B := by
  have ht : 0 < t := by linarith
  have hcmp := one_div_mul_scalarRms_sub_setAverage_le (d := d) (r := 2 * r) (t := t)
    (by positivity) h1 hu
  have hratio : t / (2 * r) ≤ 1 / θ := by
    rw [div_le_div_iff₀ (by positivity) hθ]
    nlinarith
  have hsq : Real.sqrt ((t / (2 * r)) ^ d) ≤ Real.sqrt ((1 / θ) ^ d) :=
    sqrt_pow_le_sqrt_pow (by positivity) hratio
  have hN' : Real.sqrt ((t / (2 * r)) ^ d) * (t / (2 * r)) ≤ Real.sqrt ((1 / θ) ^ d) * (1 / θ) :=
    mul_le_mul hsq hratio (by positivity) (by positivity)
  have hosc0 : 0 ≤ 1 / t * scalarRms volume (ball 0 t) (fun x => u x - ⨍ y in ball 0 t, u y) :=
    mul_nonneg (by positivity) (scalarRms_nonneg _ _)
  exact hcmp.trans (mul_le_mul hN' hB hosc0 (by positivity))

/-- **Gradient bound from the harmonic approximation at a fixed level** (proof of Theorem 11.13):
there are `H ≥ 1`, `C` and `X₀ ≥ 1` such that, if every solution on `B_t`, `t ≥ X`, with
normalized oscillation at most `H (M' + K)` is approximated on `B_{t/2}` by a solution of the
homogenized equation up to `C_P t^{-γ} (K + H (M' + K))`, then every solution on `B_R` with
normalized oscillation at most `M'` satisfies `‖∇u‖_{L̲²(B_r)} ≤ C (M' + K)` for `X ≤ r ≤ R/2`. -/
theorem exists_gradient_bound_of_harmonicApprox (hd : 2 ≤ d) (Λ : ℝ) {γ CP : ℝ} (hγ : 0 < γ)
    (hCP : 0 ≤ CP) :
    ∃ H C X₀ : ℝ, 1 ≤ H ∧ 0 ≤ C ∧ 1 ≤ X₀ ∧ ∀ K : ℝ, 1 ≤ K →
      ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (L : Lagrangian d Λ K) (M' X : ℝ), 1 ≤ M' → X₀ ≤ X →
      (∀ t : ℝ, X ≤ t → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H1 (ball 0 t) u g → L.IsSolution (ball 0 t) u g →
        1 / t * scalarRms volume (ball 0 t) (fun x => u x - ⨍ y in ball 0 t, u y) ≤
          H * (M' + K) →
        ∃ (ubar : Vec d → ℝ) (gbar : Vec d → Vec d), H1 (ball 0 (t / 2)) ubar gbar ∧
          HasWeakDivergence (ball 0 (t / 2)) (fun x => effFlux P (gbar x)) (fun _ => 0) ∧
          1 / t * scalarRms volume (ball 0 (t / 2)) (fun x => u x - ubar x) ≤
            CP * t ^ (-γ) * (K + H * (M' + K))) →
      ∀ R : ℝ, X ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H1 (ball 0 R) u g → L.IsSolution (ball 0 R) u g →
        1 / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) ≤ M' →
        ∀ r : ℝ, X ≤ r → 2 * r ≤ R → vectorRms volume (ball 0 r) g ≤ C * (M' + K) := by
  obtain ⟨θ, c₁, c₂, CI, hθ, hθ4, hc₁, hc₂, hCI, hcore⟩ := exists_oscillation_core hd Λ
  obtain ⟨CM, hCM, hMey⟩ := exists_vectorRms_le_osc hd Λ
  have hθ1 : θ < 1 := by linarith
  have hq1 : θ ^ γ < 1 := Real.rpow_lt_one hθ.le hθ1 hγ
  set H : ℝ := max (4 * c₁) 1 with hH
  have hH1 : 1 ≤ H := le_max_right _ _
  have hH4 : 4 * c₁ ≤ H := le_max_left _ _
  have hH0 : 0 < H := by linarith
  have hCst0 : 0 ≤ c₂ * CI * CP * (1 + H) / (1 - θ ^ γ) := by
    have : 0 < 1 - θ ^ γ := by linarith
    positivity
  obtain ⟨X₀, hX₀1, hX₀⟩ := exists_scale_mul_rpow_le hCst0 hH0 hγ
  set N : ℝ := Real.sqrt ((1 / θ) ^ d) * (1 / θ) with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨H, CM * (N * H + 1), X₀, hH1, by positivity, hX₀1, fun K hK P hP L M' X hM' hX hyp
    R hXR u g hu hsol hosc r hrX h2r => ?_⟩
  have hK0 : 0 ≤ K := by linarith
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨J, hJ2, hJ1⟩ := exists_pow_scale hθ hθ1 hr0 h2r
  have hXJ : X ≤ θ ^ J * R := by linarith
  have hB0 : 0 ≤ H * (M' + K) := by positivity
  have hsum := sum_rpow_le hθ hθ1 hR0 hγ J
  have hBE := budget_le (c₁ := c₁) (c₂ := c₂) (CI := CI) (CP := CP) (K := K) (M' := M') (H := H)
    (o := 1 / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y))
    (ε := (θ ^ J * R) ^ (-γ)) (q := θ ^ γ) hc₂ hCI hCP hK0 (by linarith) hH4 hc₁ hq1 hosc
    (Real.rpow_nonneg (by positivity) _) (hX₀ _ (hX.trans hXJ))
  have hoscJ := hcore K hK P hP L X CP γ (H * (M' + K)) _ hCP hB0 R hR0 u g hu hsol J hXJ hyp
    hsum hBE
  have hJR : θ ^ J * R ≤ R := mul_le_of_le_one_left hR0.le (pow_le_one₀ hθ.le hθ1.le)
  have hosc2 := oscillation_two_mul_le hθ hr0 hJ2 hJ1
    (hu.mono (ball_zero_subset_ball_zero hJR)).1 hoscJ
  have hm := hMey L hK0 r hr0 u g (hu.mono (ball_zero_subset_ball_zero h2r))
    (TwoScale.hasWeakDivergence_mono (ball_zero_subset_ball_zero h2r) hsol.2)
  calc vectorRms volume (ball 0 r) g
      ≤ CM * (N * (H * (M' + K)) + K) := hm.trans (mul_le_mul_of_nonneg_left (by linarith) hCM)
    _ ≤ CM * ((N * H + 1) * (M' + K)) := by
        refine mul_le_mul_of_nonneg_left ?_ hCM
        nlinarith
    _ = CM * (N * H + 1) * (M' + K) := by ring

end QSH
