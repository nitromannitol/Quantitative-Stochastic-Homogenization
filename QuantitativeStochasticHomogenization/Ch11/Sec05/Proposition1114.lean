import QuantitativeStochasticHomogenization.Ch11.Sec04.Theorem1110
import QuantitativeStochasticHomogenization.Ch11.Sec05.BallLipschitzDomain
import QuantitativeStochasticHomogenization.Ch11.Sec05.HalfBallMeyersFlux
import QuantitativeStochasticHomogenization.Ch11.Sec05.NonlinearHarmonicApprox

/-!
# Proposition 11.14: harmonic approximation for the nonlinear equation

Armstrong–Kuusi–Mourrat, Chapter 11, Proposition 11.14.  For `s ∈ (0, d)` and every law `P`, there
is a stochastic scale `X_s = O_s(C (K^{1/s} + M^{1/s}))` such that, almost surely, every solution
`u` of `-∇·D_p L(∇u, ·) = 0` in `B_R`, `R ≥ X_s`, with `(1/R) ‖u - (u)_{B_R}‖_{L̲²(B_R)} ≤ M`
is approximated in `B_{R/2}` by a solution `ū` of the homogenized equation
`-∇·D L̄(∇ū) = 0`, with
`(1/R) ‖u - ū‖_{L̲²(B_{R/2})} ≤ C R^{-α(d-s)} (K + M)`.

## Interpretations and departures

* `X_s` is real valued with values in `[1, ∞)` and the estimate holds for almost every `L`; `2 ≤ d`
  is the standing assumption and `1 < Λ` is not assumed, as in `theorem_11_10`.
* The OCR-garbled scale of (11.101) is read `C (K^{1/s} + M^{1/s})`.
* The exponent `α` is chosen before `s`, as `α(d, Λ)` in `theorem_11_10` is chosen after the
  domain `B_{1/2}` and before `s`.
* The approximating solution is given with its weak gradient: `H1 (ball 0 (R / 2)) ubar gbar` and
  `HasWeakDivergence (effFlux P ∘ gbar) = 0`, where `D L̄ = effFlux P`.

## Proof outline

* The Meyers estimate on the half ball (`meyers_halfBall_flux`) bounds the
  `L̲^{2+δ}(B_{R/2})` norm of `∇u` by `max C_M 1 * (K + M)`, after lowering the exponent to
  `2 + δ` with `δ = min δ₀ (1/d)`.
* `theorem_11_10` on the domain `B_{1/2}` (`isLipschitzDomain_ball`), with the data bound
  `max C_M 1 * (K + M)` and at the exponent `(s + d) / 2`, gives a random variable `X` with
  `X ≤ O_1(C₁ (K + M₁))`; the deterministic harmonic approximation
  (`exists_nonlinear_harmonicApprox_of_bound`) turns it into the estimate on `B_{R/2}` for `R ≥ 2`.
* `X_s = max (X^{1/s}) 2` satisfies the stochastic bound (`OsBound.rpow`, `osBound_max`), and for
  `R ≥ X_s` one has `X ≤ R^s`, so that `X R^{-(s+d)/2} ≤ R^{-(d-s)/2}`; both error terms are
  bounded by `R^{-α(d-s)}` for `α = min α₁ 1 / 2`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

-- private copy of ball_half_subset_triadicCube_zero (Ch08/Sec03), kept to avoid a heavy import
/-- The ball `B_{1/2}` is contained in the unit cube `□_0`. -/
private lemma ball_half_subset_triadicCube_zero [NeZero d] :
    ball (0 : Vec d) (1 / 2) ⊆ triadicCube d 0 := fun x hx => by
  have h := mem_ball_zero_iff'.1 hx
  refine Set.mem_pi.2 fun i _ => ?_
  have hi := (abs_coord_le_euclideanNorm x i).trans_lt h
  rw [abs_lt] at hi
  simp only [pow_zero, Set.mem_Ioo]
  constructor <;> linarith [hi.1, hi.2]

/-- The normalized `L̲^p` norm on `B_{R/2}` is nondecreasing in the exponent `p = 2 + δ`. -/
private lemma eLpMeanNormOn_ball_half_mono {R δ δ' : ℝ} (hR : 0 < R) (hδ : δ ≤ δ')
    (f : Vec d → ℝ) :
    PDE.eLpMeanNormOn (ball (0 : Vec d) (R / 2)) (ENNReal.ofReal (2 + δ)) f ≤
      PDE.eLpMeanNormOn (ball (0 : Vec d) (R / 2)) (ENNReal.ofReal (2 + δ')) f := by
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn (ball (0 : Vec d) (R / 2))) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top
      (pos_iff_ne_zero.2 (volume_ball_ne_zero' 0 (by positivity)))
      (lt_top_iff_ne_top.2 (volume_ball_ne_top' 0 _))
  exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (by linarith))

/-- The scale of `max (X^{1/s}) 2` is at most a constant multiple of `K^{1/s} + M^{1/s}`. -/
private lemma exists_scale_le {s A : ℝ} (hs : 0 < s) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ K M : ℝ, 1 ≤ K → 1 ≤ M →
      (2 : ℝ) ^ s⁻¹ * max ((A * (K + M)) ^ (1 / s)) (2 / Real.log 2 ^ s⁻¹) ≤
        C * (K ^ (1 / s) + M ^ (1 / s)) := by
  have ht : 0 < 1 / s := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : ℝ, Θ = 2 / Real.log 2 ^ s⁻¹ := ⟨_, rfl⟩
  have hΘ : 0 ≤ Θ := by rw [hΘdef]; positivity
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℝ, m₀ = max (A ^ (1 / s) * 2 ^ (1 / s)) Θ := ⟨_, rfl⟩
  have hm₀0 : 0 ≤ m₀ := by rw [hm₀]; exact le_max_of_le_right hΘ
  refine ⟨(2 : ℝ) ^ s⁻¹ * m₀ + 1, by positivity, fun K M hK hM => ?_⟩
  rw [← hΘdef]
  have hK0 : 0 ≤ K := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hS : 1 ≤ K ^ (1 / s) + M ^ (1 / s) := by
    have := Real.one_le_rpow hK ht.le
    have := Real.rpow_nonneg hM0 (1 / s)
    linarith
  have hmax : (max K M) ^ (1 / s) ≤ K ^ (1 / s) + M ^ (1 / s) := by
    have h1 := Real.rpow_nonneg hK0 (1 / s)
    have h2 := Real.rpow_nonneg hM0 (1 / s)
    rcases le_total K M with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hKM : (K + M) ^ (1 / s) ≤ 2 ^ (1 / s) * (K ^ (1 / s) + M ^ (1 / s)) := by
    have h1 : K + M ≤ 2 * max K M := by
      rcases le_total K M with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    calc (K + M) ^ (1 / s) ≤ (2 * max K M) ^ (1 / s) := Real.rpow_le_rpow (by positivity) h1 ht.le
      _ = 2 ^ (1 / s) * (max K M) ^ (1 / s) :=
          Real.mul_rpow (by norm_num) (le_max_of_le_left hK0)
      _ ≤ 2 ^ (1 / s) * (K ^ (1 / s) + M ^ (1 / s)) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
  have hS0 : 0 ≤ K ^ (1 / s) + M ^ (1 / s) := by linarith
  have hmaxle : max ((A * (K + M)) ^ (1 / s)) Θ ≤ m₀ * (K ^ (1 / s) + M ^ (1 / s)) := by
    refine max_le ?_ ?_
    · rw [Real.mul_rpow hA.le (by linarith)]
      calc A ^ (1 / s) * (K + M) ^ (1 / s)
          ≤ A ^ (1 / s) * (2 ^ (1 / s) * (K ^ (1 / s) + M ^ (1 / s))) :=
            mul_le_mul_of_nonneg_left hKM (by positivity)
        _ = (A ^ (1 / s) * 2 ^ (1 / s)) * (K ^ (1 / s) + M ^ (1 / s)) := by ring
        _ ≤ m₀ * (K ^ (1 / s) + M ^ (1 / s)) :=
            mul_le_mul_of_nonneg_right (by rw [hm₀]; exact le_max_left _ _) hS0
    · calc Θ ≤ m₀ := by rw [hm₀]; exact le_max_right _ _
        _ = m₀ * 1 := (mul_one _).symm
        _ ≤ m₀ * (K ^ (1 / s) + M ^ (1 / s)) := mul_le_mul_of_nonneg_left hS hm₀0
  calc (2 : ℝ) ^ s⁻¹ * max ((A * (K + M)) ^ (1 / s)) Θ
      ≤ (2 : ℝ) ^ s⁻¹ * (m₀ * (K ^ (1 / s) + M ^ (1 / s))) :=
        mul_le_mul_of_nonneg_left hmaxle (by positivity)
    _ = ((2 : ℝ) ^ s⁻¹ * m₀) * (K ^ (1 / s) + M ^ (1 / s)) := by ring
    _ ≤ ((2 : ℝ) ^ s⁻¹ * m₀ + 1) * (K ^ (1 / s) + M ^ (1 / s)) :=
        mul_le_mul_of_nonneg_right (by linarith) hS0

/-- For `R ≥ 1` and `X ≤ R^s`, the two error terms of the rescaled Dirichlet estimate are bounded
by `R^{-α(d-s)}` with `α = min α₁ 1 / 2`. -/
private lemma rate_le {R X s D α₁ : ℝ} (hR : 1 ≤ R) (hXR : X ≤ R ^ s) (hsD : s < D) :
    R⁻¹ ^ (α₁ * (D - (s + D) / 2)) ≤ R ^ (-(min α₁ 1 / 2 * (D - s))) ∧
      X * R⁻¹ ^ ((s + D) / 2) ≤ R ^ (-(min α₁ 1 / 2 * (D - s))) := by
  have hR0 : 0 < R := by linarith
  have hDs : 0 ≤ D - s := by linarith
  have hm1 : min α₁ 1 ≤ α₁ := min_le_left _ _
  have hm2 : min α₁ 1 ≤ 1 := min_le_right _ _
  constructor
  · rw [Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le]
    refine Real.rpow_le_rpow_of_exponent_le hR ?_
    nlinarith [mul_le_mul_of_nonneg_right hm1 hDs]
  · rw [Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le]
    calc X * R ^ (-((s + D) / 2)) ≤ R ^ s * R ^ (-((s + D) / 2)) :=
          mul_le_mul_of_nonneg_right hXR (Real.rpow_nonneg hR0.le _)
      _ = R ^ (s + -((s + D) / 2)) := (Real.rpow_add hR0 _ _).symm
      _ ≤ R ^ (-(min α₁ 1 / 2 * (D - s))) := by
          refine Real.rpow_le_rpow_of_exponent_le hR ?_
          nlinarith [mul_le_mul_of_nonneg_right hm2 hDs]

/-- **Proposition 11.14** (harmonic approximation), (11.101)-(11.104).  Fix `s ∈ (0, d)`.  There are
`α(d, Λ) > 0` and `C(s, d, Λ) < ∞` such that, for every `K ∈ [1, ∞)`, every law `P` and every
`M ∈ [1, ∞)`, there is a random variable `X_s : Ω → [1, ∞)` with `X_s = O_s(C (K^{1/s} + M^{1/s}))`
such that, for almost every `L`, every `R ≥ X_s` and weak solution `u ∈ H¹(B_R)` of
`-∇·D_p L(∇u, ·) = 0` in `B_R` with `(1/R) ‖u - (u)_{B_R}‖_{L̲²(B_R)} ≤ M`, there is a solution
`ū ∈ H¹(B_{R/2})` of `-∇·D L̄(∇ū) = 0` in `B_{R/2}` with
`(1/R) ‖u - ū‖_{L̲²(B_{R/2})} ≤ C R^{-α(d-s)} (K + M)`.

Departures and interpretations: as in Theorem 11.13 (real valued `X_s`, almost every `L`,
`2 ≤ d`, no `1 < Λ`, the OCR-garbled scale of (11.101) read `C (K^{1/s} + M^{1/s})`), and `α` is
quantified before `s` as in `proposition_3_2`.  `ū` is given (as `ubar`) with its weak gradient
(`gbar`): `H1` on
`B_{R/2}` and `HasWeakDivergence (effFlux P ∘ gbar) = 0`, `D L̄ = effFlux P`. -/
theorem proposition_11_14 (hd : 2 ≤ d) {Λ : ℝ} :
    ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M →
      ∃ X : Lagrangian d Λ K → ℝ,
        OsBound P X s (C * (K ^ (1 / s) + M ^ (1 / s))) ∧ (∀ L, 1 ≤ X L) ∧ ∀ᵐ L ∂P,
        ∀ R : ℝ, X L ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H1 (ball 0 R) u g → L.IsSolution (ball 0 R) u g →
        1 / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) ≤ M →
        ∃ (ubar : Vec d → ℝ) (gbar : Vec d → Vec d), H1 (ball 0 (R / 2)) ubar gbar ∧
          HasWeakDivergence (ball 0 (R / 2)) (fun x => effFlux P (gbar x)) (fun _ => 0) ∧
          1 / R * scalarRms volume (ball 0 (R / 2)) (fun x => u x - ubar x) ≤
            C * R ^ (-(α * ((d : ℝ) - s))) * (K + M) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨δ₀, CM, hδ₀, hCM, hMey⟩ := meyers_halfBall_flux hd Λ
  obtain ⟨C₀, hC₀, hharm⟩ := exists_nonlinear_harmonicApprox_of_bound (d := d) hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hδ : 0 < min δ₀ (1 / (d : ℝ)) := lt_min hδ₀ (by positivity)
  obtain ⟨α₁, hα₁, h110⟩ := theorem_11_10 (Λ := Λ) hd hδ (ball (0 : Vec d) (1 / 2))
    (isLipschitzDomain_ball 0 (by norm_num)) ball_half_subset_triadicCube_zero
  refine ⟨min α₁ 1 / 2, by positivity, fun s hs hsd => ?_⟩
  obtain ⟨C₁, hC₁, h1⟩ := h110 ((s + d) / 2) (by linarith) (by linarith)
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = max CM 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by rw [hmdef]; exact le_max_right _ _
  have hCMm : CM ≤ m := by rw [hmdef]; exact le_max_left _ _
  obtain ⟨CX, hCX, hscale⟩ := exists_scale_le (s := s) hs (A := C₁ * (1 + m)) (by positivity)
  refine ⟨C₀ * (C₁ * (1 + m) + 1) + CX, by positivity, fun K hK P hP M hM => ?_⟩
  have hK0 : 0 ≤ K := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hM₁ : 1 ≤ m * (K + M) := by nlinarith
  obtain ⟨X, hX, hX0, hae⟩ := h1 K hK P hP (m * (K + M)) hM₁
  have hX' : OsBound P X 1 (C₁ * (1 + m) * (K + M)) :=
    hX.mono_scale (by nlinarith [mul_nonneg hC₁.le hM0])
  have hP1 : IsProbabilityMeasure P := hP.1
  have h1' := hX'.rpow hX0 (one_div_pos.2 hs)
  rw [one_div_one_div] at h1'
  have h2 := osBound_of_le_const (P := P) (X := fun _ : Lagrangian d Λ K => (2 : ℝ))
    measurable_const hs two_pos (Filter.Eventually.of_forall fun _ => le_rfl)
  have hS0 : 0 ≤ K ^ (1 / s) + M ^ (1 / s) :=
    add_nonneg (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg hM0 _)
  refine ⟨fun L => max (X L ^ (1 / s)) 2,
    (osBound_max h1' h2).mono_scale ((hscale K M hK hM).trans
      (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hC₀ (by positivity :
        0 ≤ C₁ * (1 + m) + 1)]) hS0)),
    fun L => le_max_of_le_right (by norm_num), ?_⟩
  filter_upwards [hae] with L hL
  intro R hR u g hug hsol hrms
  have hR2 : 2 ≤ R := (le_max_right _ _).trans hR
  have hR0 : 0 < R := by linarith
  have hXR : X L ≤ R ^ s := by
    have h := (le_max_left _ _).trans hR
    have e : X L = (X L ^ (1 / s)) ^ s := by
      rw [← Real.rpow_mul (hX0 L), one_div_mul_cancel hs.ne', Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (hX0 L) _) h hs.le
  have hr0 : 0 ≤ R⁻¹ * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) :=
    mul_nonneg (inv_nonneg.2 hR0.le) (scalarRms_nonneg _ _)
  rw [one_div] at hrms
  have hG : PDE.eLpMeanNormOn (ball (0 : Vec d) (R / 2))
      (ENNReal.ofReal (2 + min δ₀ (1 / (d : ℝ)))) (fun x => euclideanNorm (g x)) ≤
        ENNReal.ofReal (m * (K + M)) := by
    refine (eLpMeanNormOn_ball_half_mono hR0 (min_le_left _ _) _).trans
      ((hMey L R hR0 u g hug hsol.2).trans (ENNReal.ofReal_le_ofReal ?_))
    calc CM * (R⁻¹ * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) + K)
        ≤ m * (R⁻¹ * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) + K) :=
          mul_le_mul_of_nonneg_right hCMm (by linarith)
      _ ≤ m * (K + M) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  obtain ⟨ubar, gbar, h1b, h2b, h3b⟩ := hharm (δ := min δ₀ (1 / (d : ℝ))) (M₁ := m * (K + M))
    (C := C₁) (α := α₁) (s := (s + d) / 2) (X := X L) hK P hP L hδ (min_le_right _ _)
    (by linarith) hC₁.le (hX0 L) hL R hR2 u g hug hsol hG
  refine ⟨ubar, gbar, h1b, h2b, ?_⟩
  obtain ⟨hrate1, hrate2⟩ := rate_le (D := (d : ℝ)) (by linarith) hXR hsd
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = R ^ (-(min α₁ 1 / 2 * ((d : ℝ) - s))) := ⟨_, rfl⟩
  rw [← hEdef] at hrate1 hrate2 ⊢
  have hE : 0 ≤ E := by rw [hEdef]; exact Real.rpow_nonneg hR0.le _
  have ha : C₁ * (K + m * (K + M)) ≤ C₁ * (1 + m) * (K + M) := by
    nlinarith [mul_nonneg hC₁.le hM0]
  have hb : C₁ * (K + m * (K + M)) * E + E ≤ (C₁ * (1 + m) + 1) * (K + M) * E := by
    nlinarith [mul_le_mul_of_nonneg_right ha hE,
      mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ K + M) hE]
  calc 1 / R * scalarRms volume (ball 0 (R / 2)) (fun x => u x - ubar x)
      ≤ C₀ * (C₁ * (K + m * (K + M)) * R⁻¹ ^ (α₁ * ((d : ℝ) - (s + d) / 2)) +
          X L * R⁻¹ ^ ((s + d) / 2)) := h3b
    _ ≤ C₀ * (C₁ * (K + m * (K + M)) * E + E) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hrate1
          (by positivity)) hrate2) hC₀
    _ ≤ C₀ * ((C₁ * (1 + m) + 1) * (K + M) * E) := mul_le_mul_of_nonneg_left hb hC₀
    _ ≤ (C₀ * (C₁ * (1 + m) + 1) + CX) * E * (K + M) := by
        nlinarith [mul_nonneg (mul_nonneg hCX.le hE) (by linarith : 0 ≤ K + M)]

end QSH
