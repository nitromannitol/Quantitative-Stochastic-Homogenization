import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317PrintedSteps
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorSlopeBounds

/-!
# Common-scale oscillation and energy bounds

The scalar corrector estimates (3.88) and (3.86) of the proof of Lemma 3.17 hold on one event for
every unit slope. The proof follows the printed proof: (3.88) from statement `(i)₁` of
Theorem 3.8 with `δ = α(d - s) ∧ ½` (3.44), applied to `ℓ_e + φ_e - (φ_e)_{B_r} ∈ A₁`; then
(3.86) from the Caccioppoli inequality for `ℓ_e + φ_e ∈ A₁` on `B_r ⊆ B_{2r}` and
`‖∇φ_e‖ ≤ 1 + ‖∇(ℓ_e + φ_e)‖`.
-/

open MeasureTheory Filter Topology

namespace QSH

/-- The linearized correctors satisfy the scalar parts of (3.85) and (3.86) above one scale.

Follows the printed proof of Lemma 3.17. (3.88): for `r` above the scale, statement `(i)₁` of
Theorem 3.8 applied to `ℓ_e + φ_e - (φ_e)_{B_r}` gives `p = c + q·x ∈ Ā₁`; the slope is `q = e`,
and then `‖φ_e - (φ_e)_{B_r}‖_{L̲²(B_r)} ≤ C r^{1-δ}`. (3.86): Caccioppoli for
`ℓ_e + φ_e ∈ A₁` with `‖ℓ_e + φ_e - (φ_e)_{B_{2r}}‖_{L̲²(B_{2r})} ≤ Cr`.

FORM (checked lc-chk3, qa-0r24b): the book defines `φ_e` through the bijection of Lemma 3.16
(AKM 6937-6946), so there `p = ℓ_e + c` by definition; the library's `Corrector` carries the
characterization (membership in `A₁`, sublinearity) instead, and `q = e` is derived by the book's
uniqueness argument for that bijection (`slope_eq_of_approx`).

The absorption of the constant `c` and the scale `max(X_s, M + 1)`, `M = (2A + 1)^{2/δ}` (so that
`A r^{-δ} ≤ ½` and `2A r^{-δ/2} ≤ 1`, which costs the exponent `δ/2 ≥ β(d - s)`), are a fill of
the printed step, as the print's `H` in (3.43). -/
theorem lemma_3_17_oscillation_gradient (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ s : ℝ, 0 < s → s < d → ∃ Cs : ℝ, 0 < Cs ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ S : HomogenizationData P,
        ∃ X : CoefficientField d K → ℝ, Measurable X ∧ OsBound P X s Cs ∧
          ∀ᵐ a ∂P, 1 ≤ X a ∧ ∀ e : Vec d, euclideanNorm e = 1 → ∀ r : ℝ, X a ≤ r →
            Real.sqrt (ballOscillation ((S.linearize.corrector e).potential a) r) ≤
              C * r ^ (1 - β * ((d : ℝ) - s)) ∧
            Real.sqrt (⨍ x in ball 0 r, euclideanSq ((S.linearize.corrector e).grad a x)) ≤ C := by
  have hK1 : (1 : ℝ) ≤ K := hK.le
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  -- (3.88) comes from statement `(i)₁` of Theorem 3.8, with `δ := α(d - s) ∧ ½` (3.44).
  obtain ⟨α, hα, hT⟩ := theorem_3_8_i_one_exponent hd hK
  set Cc := Lemma415Energy.caccioppoliRmsConstant d K with hCc
  have hCc0 : 0 ≤ Cc := Lemma415Energy.caccioppoliRmsConstant_nonneg d K
  set β : ℝ := min (α / 2) (1 / (4 * d)) with hβdef
  have hβ : 0 < β := lt_min (by positivity) (by positivity)
  refine ⟨β, 4 * Cc + 2, hβ, by positivity, fun s hs hsd => ?_⟩
  obtain ⟨A, CX, hA, hCX, hT⟩ := hT s hs hsd
  set δ : ℝ := min (α * ((d : ℝ) - s)) (1 / 2) with hδdef
  have hds : 0 < (d : ℝ) - s := by linarith
  have hδ : 0 < δ := lt_min (mul_pos hα hds) (by norm_num)
  have hβ0 : 0 ≤ β * ((d : ℝ) - s) := (mul_pos hβ hds).le
  have hβδ : β * ((d : ℝ) - s) ≤ δ / 2 := by
    rw [hδdef]
    rcases min_choice (α * ((d : ℝ) - s)) (1 / 2) with h | h <;> rw [h]
    · have := mul_le_mul_of_nonneg_right (min_le_left (α / 2) (1 / (4 * (d : ℝ)))) hds.le
      linarith
    · have h1 := mul_le_mul_of_nonneg_right (min_le_right (α / 2) (1 / (4 * (d : ℝ)))) hds.le
      have h2 : 1 / (4 * (d : ℝ)) * ((d : ℝ) - s) ≤ 1 / 4 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith
      linarith
  have hβ1 : β * ((d : ℝ) - s) ≤ 1 := by
    have : δ ≤ 1 / 2 := min_le_right _ _
    linarith
  set M : ℝ := (2 * A + 1) ^ (2 / δ) with hMdef
  have hM0 : 0 ≤ M := Real.rpow_nonneg (by linarith) _
  refine ⟨(2 : ℝ) ^ s⁻¹ * max CX ((M + 1) / Real.log 2 ^ s⁻¹), by positivity,
    fun P hP S => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X, hXos, hX1, hXae⟩ := hT P hP
  have hMos : OsBound P (fun _ => M + 1) s ((M + 1) / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs (by positivity) (Eventually.of_forall fun _ => le_rfl)
  have hos := osBound_max hXos hMos
  refine ⟨fun a => max (X a) (M + 1), hos.1, hos, ?_⟩
  filter_upwards [hXae, ae_exists_harmonicA1_correctedAffine S,
    ae_all_iff.mpr (fun i : Fin d => (S.corrector (unitVector i)).sublinear),
    ae_all_iff.mpr (fun i : Fin d => (S.corrector (unitVector i)).locally_square_integrable)]
    with a ha hw hsl hl
  refine ⟨(hX1 a).trans (le_max_left _ _), fun e he r hr => ?_⟩
  -- the corrector `φ_e = ∑ᵢ eᵢ φ_{eᵢ}` and the corrected affine function `ℓ_e + φ_e ∈ A₁`
  set φ : Vec d → ℝ := (S.linearize.corrector e).potential a with hφdef
  have hφsum : φ = fun x => ∑ i, e i * (S.corrector (unitVector i)).potential a x := rfl
  have hφL : ∀ R : ℝ, 0 < R → MemLp φ 2 (volume.restrict (ball 0 R)) := fun R hR => by
    rw [hφsum]
    exact memLp_finsetSum Finset.univ fun i _ => (hl i R hR).1.const_mul (e i)
  have hφsub : Tendsto (fun R : ℝ => R⁻¹ * Real.sqrt (ballOscillation φ R)) atTop (𝓝 0) := by
    rw [hφsum]
    exact tendsto_sublinear_finsetSum e (fun i R hR => (hl i R hR).1) hsl
  obtain ⟨w, hwp, hwg⟩ := hw e
  have hwφ : ∀ x, w.potential x = dot e x + φ x := fun x => by
    rw [hwp]
    rfl
  -- (3.88): for every `ρ` above the scale, `‖φ_e - (φ_e)_{B_ρ}‖_{L̲²(B_ρ)} ≤ ρ^{1-β(d-s)}`
  have hosc : ∀ ρ : ℝ, max (X a) (M + 1) ≤ ρ →
      Real.sqrt (ballOscillation φ ρ) ≤ ρ ^ (1 - β * ((d : ℝ) - s)) := by
    intro ρ hρ
    have hρ1 : 1 ≤ ρ := (hX1 a).trans ((le_max_left _ _).trans hρ)
    have hρ0 : 0 < ρ := lt_of_lt_of_le one_pos hρ1
    have hρM : M ≤ ρ := by linarith [le_max_right (X a) (M + 1)]
    set m := ⨍ y in ball 0 ρ, φ y with hm
    obtain ⟨p, hp, hpR⟩ := ha _ (Lemma415Energy.potential_sub_const_mem w m)
    obtain ⟨q, hq⟩ := Lemma415Energy.exists_affine_of_mem_harmonicPolys_one hp 0
    have hup : ∀ R : ℝ, X a ≤ R →
        scalarRms volume (ball 0 R) (fun x => (dot e x + φ x - m) - (p 0 + dot q x)) ≤
          A * R ^ (-δ) * scalarRms volume (ball 0 R) (fun x => p 0 + dot q x) := by
      intro R hR
      have h := hpR R hR
      have e1 : (fun x => w.potential x - m - p x) =
          fun x => (dot e x + φ x - m) - (p 0 + dot q x) := by
        funext x
        rw [hwφ x, hq x, sub_zero]
      have e2 : p = fun x => p 0 + dot q x := by
        funext x
        rw [hq x, sub_zero]
      rw [e1] at h
      refine h.trans_eq ?_
      rw [← e2]
    -- the slope of `p` is `e` (sublinearity of `φ_e`)
    have hqe : q = e := slope_eq_of_approx hφL hφsub hA hδ hup
    rw [hqe] at hup
    -- `A ρ^{-δ} ≤ ½` and `2 A ρ^{-δ} ≤ ρ^{-δ/2}` above `M = (2A + 1)^{2/δ}`
    have hρδ2 : 2 * A + 1 ≤ ρ ^ (δ / 2) := by
      have h := Real.rpow_le_rpow hM0 hρM (by positivity : 0 ≤ δ / 2)
      rwa [hMdef, ← Real.rpow_mul (by linarith), show 2 / δ * (δ / 2) = 1 by field_simp,
        Real.rpow_one] at h
    have hρδ : ρ ^ (δ / 2) ≤ ρ ^ δ :=
      Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
    have hpos2 : 0 < ρ ^ (δ / 2) := Real.rpow_pos_of_pos hρ0 _
    have hε : A * ρ ^ (-δ) ≤ 1 / 2 := by
      rw [Real.rpow_neg hρ0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have hO := sqrt_ballOscillation_le_of_approx he hρ0 (hφL ρ hρ0) hm hA hε (hup ρ
      ((le_max_left _ _).trans hρ))
    have e3a : ρ ^ (-δ) * ρ = ρ ^ (-(δ / 2)) * ρ ^ (1 - δ / 2) := by
      rw [← Real.rpow_add_one hρ0.ne', ← Real.rpow_add hρ0]
      ring_nf
    have e3 : 2 * A * ρ ^ (-δ) * ρ = (2 * A / ρ ^ (δ / 2)) * ρ ^ (1 - δ / 2) := by
      rw [mul_assoc, e3a, Real.rpow_neg hρ0.le]
      ring
    have hfac : 2 * A / ρ ^ (δ / 2) ≤ 1 := by
      rw [div_le_one hpos2]
      linarith
    calc Real.sqrt (ballOscillation φ ρ) ≤ 2 * A * ρ ^ (-δ) * ρ := hO
      _ = (2 * A / ρ ^ (δ / 2)) * ρ ^ (1 - δ / 2) := e3
      _ ≤ 1 * ρ ^ (1 - δ / 2) :=
        mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hρ0.le _)
      _ = ρ ^ (1 - δ / 2) := one_mul _
      _ ≤ ρ ^ (1 - β * ((d : ℝ) - s)) :=
        Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
  have hr1 : 1 ≤ r := (hX1 a).trans ((le_max_left _ _).trans hr)
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  constructor
  · calc Real.sqrt (ballOscillation φ r) ≤ r ^ (1 - β * ((d : ℝ) - s)) := hosc r hr
      _ ≤ (4 * Cc + 2) * r ^ (1 - β * ((d : ℝ) - s)) :=
        le_mul_of_one_le_left (Real.rpow_nonneg hr0.le _) (by linarith)
  · -- (3.86): the Caccioppoli inequality for `ℓ_e + φ_e ∈ A₁` on `B_r ⊆ B_{2r}`
    set k := ⨍ y in ball 0 (2 * r), φ y
    have hcac := Lemma415Energy.caccioppoli_rms hK1 w 0 hr0 k
    have h2r : max (X a) (M + 1) ≤ 2 * r := hr.trans (by linarith)
    have hO2 := hosc (2 * r) h2r
    have hO2' : (2 * r) ^ (1 - β * ((d : ℝ) - s)) ≤ 2 * r := by
      have := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2 * r by linarith)
        (show 1 - β * ((d : ℝ) - s) ≤ 1 by linarith)
      rwa [Real.rpow_one] at this
    have hsplit : (fun y => w.potential y - k) = fun y => dot e y + (φ y - k) := by
      funext y
      rw [hwφ y]
      ring
    have hrms : scalarRms volume (ball 0 (2 * r)) (fun y => w.potential y - k) ≤ 4 * r := by
      rw [hsplit]
      refine (scalarRms_add_le (memLp_dot_ball e _) ((hφL _ (by linarith)).sub
        (memLp_const k))).trans ?_
      have hd := scalarRms_dot_ball_le e (show (0 : ℝ) ≤ 2 * r by linarith)
      rw [he, one_mul] at hd
      have hk : scalarRms volume (ball 0 (2 * r)) (φ - fun _ => k) =
          Real.sqrt (ballOscillation φ (2 * r)) := rfl
      rw [hk]
      linarith
    have hgradw : vectorRms volume (ball 0 r) w.grad ≤ 4 * Cc := by
      refine hcac.trans ?_
      calc Cc / r * scalarRms volume (ball 0 (2 * r)) (fun y => w.potential y - k)
          ≤ Cc / r * (4 * r) := mul_le_mul_of_nonneg_left hrms (by positivity)
        _ = 4 * Cc := by field_simp
    have hgrad : (S.linearize.corrector e).grad a = fun y => w.grad y + -e := by
      funext y
      rw [hwg, HomogenizationData.linearize_grad]
      simp only [correctedAffineGrad]
      abel
    have hnorm : Real.sqrt (⨍ x in ball 0 r, euclideanSq ((S.linearize.corrector e).grad a x)) =
        vectorRms volume (ball 0 r) (fun y => w.grad y + -e) := by
      rw [hgrad]
      rfl
    rw [hnorm]
    refine (Lemma415Iteration.vectorRms_add_le (volume_ball_ne_zero' 0 hr0)
      (volume_ball_ne_top' 0 r) (Lemma415Energy.memLp_grad_ball' w 0 r) (memLp_const _)).trans ?_
    rw [Lemma415Iteration.vectorRms_const (volume_ball_ne_zero' 0 hr0) (volume_ball_ne_top' 0 r),
      show euclideanNorm (-e) = euclideanNorm e by
        simp only [euclideanNorm, euclideanSq, dot, Pi.neg_apply, neg_mul_neg], he]
    linarith

end QSH
