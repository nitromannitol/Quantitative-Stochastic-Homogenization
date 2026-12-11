import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep2
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.Ch01.Sec04.SubcubeAverages

/-!
# Lemma 4.21 by the printed route: Step 2 on the good event

Armstrong–Kuusi–Mourrat, Section 4.4, proof of Lemma 4.21, Step 2 (pp. 158-159).

On the event where the scale `S` lies above the minimal scales, the competitor `v_j` of the book is
an element `u` of `A₁` whose gradient is a corrected field `∇u = Σ ξ_i (e_i + ∇φ_{e_i})` with
`|ξ| ≤ M` (by (4.27) and the first-order Liouville theorem), and the correctors satisfy (3.86) on
the balls `B_ρ`, `ρ ≥ S`. With `c` the normalization constant of (4.96):

* (4.87): `‖∇u‖_{L̲²(B_T)} ≤ M (2d(1 + C₃²))^{1/2}`, so `u - c` restricted to `B_T` is admissible;
* (4.95): `I[w_j - ℓ_{e_j}] ≤ I[u - c - ℓ_{e_j}]`;
* (4.97): `I[u + c - ℓ_{e_j}]^{1/2} ≤ C S (X₁^{1/2} + X₂^{1/2} + (M' + 1) exp(-(T/S)²/C))`, where
  `X₁ = ∫ Φ_S |∇u - (e_j + ∇φ_{e_j})|²` is the quantity of Lemma 4.17 and
  `X₂ = ∫ Φ_{√(S² - (σS)²)} |Φ_{σS} ∗ ∇φ_{e_j}|²` that of Lemma 4.16; the tail term uses the growth
  `‖∇u - e_j‖²_{L̲²(B_ρ)} ≤ 2 (M' + 1)²` for `ρ ≥ S` (the book's "by (4.27)");
* (4.98) and the triangle inequality: `I[w_j - (u + c)]^{1/2} ≤ 2 I[u + c - ℓ_{e_j}]^{1/2}`.

`sqrt_objective_le_on_event` is this chain; the bound of `X₁` and `X₂` in `O_s` by Lemmas 4.16
and 4.17 is the probabilistic part of (4.94).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanSq_nonneg_ev (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem euclideanSq_sub_le_ev (a b : Vec d) :
    euclideanSq (a - b) ≤ 2 * euclideanSq a + 2 * euclideanSq b := by
  simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i + b i)]

private theorem euclideanSq_unitVector_ev (i : Fin d) :
    euclideanSq (unitVector i : Vec d) = 1 := by
  simp [euclideanSq, dot, unitVector, Pi.single_apply]

/-- A vector field in `L²(B_R)` for every `R` is almost everywhere strongly measurable. -/
private theorem aestronglyMeasurable_of_memLp_ball_ev {f : Vec d → Vec d}
    (hloc : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R))) :
    AEStronglyMeasurable f volume := by
  have hU : (Set.univ : Set (Vec d)) = ⋃ n : ℕ, ball (0 : Vec d) ((n : ℝ) + 1) := by
    refine (Set.eq_univ_of_forall fun y => ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm y)
    exact Set.mem_iUnion.mpr ⟨n, show euclideanNorm (y - 0) < (n : ℝ) + 1 by
      rw [sub_zero]; linarith⟩
  rw [← Measure.restrict_univ (μ := volume), hU, aestronglyMeasurable_iUnion_iff]
  exact fun n => (hloc _ (by positivity)).aestronglyMeasurable

/-- `⨍_{B_ρ} |g - e|² ≤ 2 ⨍_{B_ρ} |g|² + 2` for a unit vector `e`. -/
private theorem setAverage_euclideanSq_sub_unit_le {ρ : ℝ} (hρ : 0 < ρ) {g : Vec d → Vec d}
    (hg : IntegrableOn (fun x => euclideanSq (g x)) (ball 0 ρ)) (j : Fin d) :
    ⨍ x in ball 0 ρ, euclideanSq (g x - unitVector j) ≤
      2 * (⨍ x in ball 0 ρ, euclideanSq (g x)) + 2 := by
  have hB0 : volume (ball (0 : Vec d) ρ) ≠ 0 := volume_ball_ne_zero' 0 hρ
  have hBt : volume (ball (0 : Vec d) ρ) ≠ ⊤ := volume_ball_ne_top' 0 ρ
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ)) :=
    isFiniteMeasure_restrict.mpr hBt
  have hv : 0 < volume.real (ball (0 : Vec d) ρ) := ENNReal.toReal_pos hB0 hBt
  have hR : IntegrableOn (fun x => 2 * euclideanSq (g x) + 2) (ball 0 ρ) :=
    ((hg.const_mul 2).add (integrable_const (2 : ℝ))).congr (ae_of_all _ fun x => rfl)
  have hpt : ∀ x, euclideanSq (g x - unitVector j) ≤ 2 * euclideanSq (g x) + 2 := fun x => by
    have := euclideanSq_sub_le_ev (g x) (unitVector j)
    rwa [euclideanSq_unitVector_ev, mul_one] at this
  have heq : (volume.real (ball (0 : Vec d) ρ))⁻¹ *
      ∫ x in ball 0 ρ, (2 * euclideanSq (g x) + 2) =
      2 * ((volume.real (ball (0 : Vec d) ρ))⁻¹ * ∫ x in ball 0 ρ, euclideanSq (g x)) + 2 := by
    rw [integral_add (hg.const_mul 2) (integrable_const _), integral_const_mul,
      setIntegral_const, smul_eq_mul]
    field_simp
  simp only [setAverage_eq, smul_eq_mul]
  by_cases hi : IntegrableOn (fun x => euclideanSq (g x - unitVector j)) (ball 0 ρ)
  · calc (volume.real (ball (0 : Vec d) ρ))⁻¹ * ∫ x in ball 0 ρ, euclideanSq (g x - unitVector j)
        ≤ (volume.real (ball (0 : Vec d) ρ))⁻¹ *
            ∫ x in ball 0 ρ, (2 * euclideanSq (g x) + 2) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hi hR (measurableSet_ball 0 ρ) fun x _ => hpt x)
            (inv_nonneg.2 hv.le)
      _ = _ := heq
  · rw [integral_undef hi, mul_zero]
    have : 0 ≤ (volume.real (ball (0 : Vec d) ρ))⁻¹ * ∫ x in ball 0 ρ, euclideanSq (g x) :=
      mul_nonneg (inv_nonneg.2 hv.le) (integral_nonneg fun x => euclideanSq_nonneg_ev _)
    linarith

/-- **Step 2 of the proof of Lemma 4.21 on the good event** ((4.87), (4.95)-(4.98), pp. 158-159).
Let `u ∈ A₁` with `∇u = Σ ξ_i (e_i + ∇φ_{e_i})` a.e., `|ξ| ≤ M`, let the correctors satisfy (3.86)
(`⨍_{B_ρ} |∇φ_{e_i}|² ≤ C₃²`) for `ρ ≥ S`, let `c` be the normalization constant (4.96) of
`u - ℓ_{e_j} + c`, and let `w` be a coordinate minimizer of the class `K` with constant
`C₀ ≥ M (2d(1 + C₃²))^{1/2}`. Then
`I[w - (u + c)]^{1/2} ≤ C S (X₁^{1/2} + X₂^{1/2} + (M (2d(1 + C₃²))^{1/2} + 1) e^{-(T/S)²/C})`,
with `X₁`, `X₂` the quantities of Lemmas 4.17 and 4.16. -/
theorem sqrt_objective_le_on_event {σ θ : ℝ} (hσ : 0 < σ) (hσ2 : 2 * σ ^ 2 ≤ 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : ℝ} {P : Measure (CoefficientField d Λ)} (H : HomogenizationData P)
      (a : CoefficientField d Λ), 1 ≤ Λ → ∀ S T : ℝ, 0 < S → S ≤ T → ∀ C₃ M : ℝ, 0 ≤ M →
      (∀ ρ : ℝ, S ≤ ρ → ∀ i : Fin d,
        IntegrableOn (fun x => euclideanSq ((H.corrector (unitVector i)).grad a x)) (ball 0 ρ) ∧
        ⨍ x in ball 0 ρ, euclideanSq ((H.corrector (unitVector i)).grad a x) ≤ C₃ ^ 2) →
      ∀ (u : HarmonicA1 a) (ξ : Vec d), u.grad =ᵐ[volume] correctedField H a ξ →
      euclideanNorm ξ ≤ M → ∀ (j : Fin d) (c : ℝ),
      (⨍ x in ball 0 (S / θ),
        heatSmooth ((σ * S) ^ 2) (fun x => u.potential x - dot (unitVector j) x + c) x = 0) →
      ∀ (C₀ : ℝ) (w : LocalHarmonic a 0 T), IsCoordinateMinimizer S σ θ C₀ j w →
      M * Real.sqrt (2 * d * (1 + C₃ ^ 2)) ≤ C₀ →
      Integrable (fun x => heatKernel 0 S x *
        euclideanSq (u.grad x - (unitVector j + (H.corrector (unitVector j)).grad a x))) →
      Integrable (fun y => heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y *
        euclideanSq (∫ x, heatKernel y (σ * S) x • (H.corrector (unitVector j)).grad a x)) →
      Real.sqrt (localizationObjective 0 T S σ θ (fun x => w.potential x - (u.potential x + c))) ≤
        C * S * (Real.sqrt (∫ x, heatKernel 0 S x *
            euclideanSq (u.grad x - (unitVector j + (H.corrector (unitVector j)).grad a x))) +
          Real.sqrt (∫ y, heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y *
            euclideanSq (∫ x, heatKernel y (σ * S) x • (H.corrector (unitVector j)).grad a x)) +
          (M * Real.sqrt (2 * d * (1 + C₃ ^ 2)) + 1) * Real.exp (-(T / S) ^ 2 / C)) := by
  obtain ⟨C₁, hC₁, h497⟩ := estimate_4_97_det (d := d) hσ hσ2 hθ
  obtain ⟨C₂, hC₂, htail⟩ := tail_growth_4_97 (d := d) hσ hσ2 hθ
  set q : ℝ := Real.sqrt (2 * C₂) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨2 * C₁ * (1 + q), by positivity, ?_⟩
  intro Λ P H a hΛ S T hS hST C₃ M hM h386 u ξ hu hξ j c hnorm C₀ w hw hadm hX1 hX2
  have hT : 0 < T := hS.trans_le hST
  set R : ℝ := M * Real.sqrt (2 * d * (1 + C₃ ^ 2)) with hRdef
  have hR0 : 0 ≤ R := mul_nonneg hM (Real.sqrt_nonneg _)
  set φ : Vec d → Vec d := (H.corrector (unitVector j)).grad a with hφ
  -- (4.87): the gradient bound on `B_ρ`, `ρ ≥ S`
  have hrms : ∀ ρ : ℝ, S ≤ ρ → vectorRms volume (ball 0 ρ) u.grad ≤ R := fun ρ hρ =>
    (vectorRms_le_of_ae_eq_correctedField (hS.trans_le hρ) hu (fun i => (h386 ρ hρ i).1)
      (fun i => (h386 ρ hρ i).2)).trans (mul_le_mul_of_nonneg_right hξ (Real.sqrt_nonneg _))
  -- the growth `⨍_{B_ρ} |∇u - e_j|² ≤ (√2 (R + 1))²` for `ρ ≥ S`
  set K : ℝ := Real.sqrt 2 * (R + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKbd : ∀ ρ : ℝ, S ≤ ρ → ⨍ x in ball 0 ρ, euclideanSq (u.grad x - unitVector j) ≤ K ^ 2 := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hS.trans_le hρ
    have hint : IntegrableOn (fun x => euclideanSq (u.grad x)) (ball 0 ρ) := by
      have := (u.local_energy ρ hρ0).2.integrable_sq
      simp only [BaseExponent.euclideanNorm_sq] at this
      exact this
    have h0 : 0 ≤ ⨍ x in ball 0 ρ, euclideanSq (u.grad x) := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (integral_nonneg fun x => euclideanSq_nonneg_ev _)
    have hav : ⨍ x in ball 0 ρ, euclideanSq (u.grad x) ≤ R ^ 2 := by
      have h1 := hrms ρ hρ
      unfold vectorRms at h1
      calc ⨍ x in ball 0 ρ, euclideanSq (u.grad x)
          = Real.sqrt (⨍ x in ball 0 ρ, euclideanSq (u.grad x)) ^ 2 := (Real.sq_sqrt h0).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hK2 : K ^ 2 = 2 * (R + 1) ^ 2 := by
      rw [hK, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc ⨍ x in ball 0 ρ, euclideanSq (u.grad x - unitVector j)
        ≤ 2 * (⨍ x in ball 0 ρ, euclideanSq (u.grad x)) + 2 :=
          setAverage_euclideanSq_sub_unit_le hρ0 hint j
      _ ≤ K ^ 2 := by rw [hK2]; nlinarith
  -- the deterministic (4.97) for `F = u - ℓ_{e_j} + c`
  have hFG := u.heatCalculusData_sub_affine hΛ (unitVector j) c
  have hgrowth := htail S hS (fun x => u.potential x - dot (unitVector j) x + c)
    (fun x => u.grad x - unitVector j) K hK0 hFG
    (fun R hR => (u.memLp_sub_dot (unitVector j) hR).2) hnorm hKbd
  have hGm : AEStronglyMeasurable (fun x => u.grad x - unitVector j) volume :=
    aestronglyMeasurable_of_memLp_ball_ev fun R hR => (u.memLp_sub_dot (unitVector j) hR).2
  have hφm : AEStronglyMeasurable φ volume :=
    ((H.corrector (unitVector j)).measurable_grad.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hAm : AEStronglyMeasurable (fun x => u.grad x - (unitVector j + φ x)) volume :=
    (hGm.sub hφm).congr (ae_of_all _ fun x => by simp only [Pi.sub_apply]; abel)
  have hGA : ∀ x, (u.grad x - unitVector j) - (u.grad x - (unitVector j + φ x)) = φ x :=
    fun x => by abel
  have h97 := h497 S T hS hT (fun x => u.potential x - dot (unitVector j) x + c)
    (fun x => u.grad x - unitVector j) (fun x => u.grad x - (unitVector j + φ x)) (C₂ * K ^ 2)
    (by positivity) hFG hnorm hAm hX1 (by simp only [hGA]; exact hX2)
    (fun t ht => hgrowth t ((one_le_div hS).2 hST |>.trans ht.le))
  simp only [hGA] at h97
  -- (4.95)
  have hlin : ∀ x : Vec d, (x - 0) j = dot (unitVector j) x := fun x => by
    rw [sub_zero, dot_unitVector_left_eq_apply]
  have hadmT : vectorRms volume (ball 0 T) u.grad ≤ C₀ := (hrms T hST).trans hadm
  have h95 := hw.le_of_harmonicA1 u hT (-c) hadmT
  simp only [hlin] at h95
  -- the triangle inequality in `I^{1/2}`
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) T)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 T)
  have hdotT : Integrable (fun x => dot (unitVector j) x) (volume.restrict (ball 0 T)) :=
    (memLp_dot_ball (unitVector j) T).integrable one_le_two
  have hf : IntegrableOn (fun x => w.potential x - dot (unitVector j) x) (ball 0 T) :=
    ((w.square_integrable.integrable one_le_two).sub hdotT).congr (ae_of_all _ fun x => rfl)
  have hg : IntegrableOn (fun x => u.potential x - -c - dot (unitVector j) x) (ball 0 T) :=
    ((((u.local_energy T hT).1.integrable one_le_two).sub (integrable_const (-c))).sub
      hdotT).congr (ae_of_all _ fun x => rfl)
  have htri := sqrt_localizationObjective_sub_le (σ := σ) hS hθ hf hg
  have hfg : (fun x => (w.potential x - dot (unitVector j) x) -
      (u.potential x - -c - dot (unitVector j) x)) =
      fun x => w.potential x - (u.potential x + c) := funext fun x => by ring
  have hgF : (fun x => u.potential x - -c - dot (unitVector j) x) =
      fun x => u.potential x - dot (unitVector j) x + c := funext fun x => by ring
  rw [hfg, hgF] at htri
  rw [hgF] at h95
  -- the constants
  have he : Real.exp (-(T / S) ^ 2 / C₁) ≤ Real.exp (-(T / S) ^ 2 / (2 * C₁ * (1 + q))) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hC₁ (by nlinarith)
  have hsq : Real.sqrt (C₂ * K ^ 2) = q * (R + 1) := by
    rw [hK, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      show C₂ * (2 * (R + 1) ^ 2) = (2 * C₂) * (R + 1) ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsq] at h97
  set X₁ := Real.sqrt (∫ x, heatKernel 0 S x * euclideanSq (u.grad x - (unitVector j + φ x)))
  set X₂ := Real.sqrt (∫ y, heatKernel 0 (Real.sqrt (S ^ 2 - (σ * S) ^ 2)) y *
    euclideanSq (∫ x, heatKernel y (σ * S) x • φ x))
  set e₁ := Real.exp (-(T / S) ^ 2 / C₁)
  set e := Real.exp (-(T / S) ^ 2 / (2 * C₁ * (1 + q)))
  have hX : 0 ≤ X₁ + X₂ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hIf := Real.sqrt_le_sqrt h95
  calc Real.sqrt (localizationObjective 0 T S σ θ fun x => w.potential x - (u.potential x + c))
      ≤ 2 * Real.sqrt (localizationObjective 0 T S σ θ
          fun x => u.potential x - dot (unitVector j) x + c) := by linarith
    _ ≤ 2 * (C₁ * S * (X₁ + X₂ + q * (R + 1) * e₁)) := by linarith
    _ ≤ 2 * (C₁ * S * (X₁ + X₂ + q * (R + 1) * e)) := by gcongr
    _ ≤ 2 * C₁ * (1 + q) * S * (X₁ + X₂ + (R + 1) * e) := by
        have key : 2 * C₁ * (1 + q) * S * (X₁ + X₂ + (R + 1) * e) -
            2 * (C₁ * S * (X₁ + X₂ + q * (R + 1) * e)) =
            2 * C₁ * S * ((R + 1) * e + q * (X₁ + X₂)) := by ring
        have : 0 ≤ 2 * C₁ * S * ((R + 1) * e + q * (X₁ + X₂)) := by positivity
        linarith

end QSH
