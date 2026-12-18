import QuantitativeStochasticHomogenization.Ch07.Sec01.Statements
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma72
import QuantitativeStochasticHomogenization.Ch07.Sec01.Prop73Freeze
import QuantitativeStochasticHomogenization.Ch07.Sec01.ConstantGradientBound
import QuantitativeStochasticHomogenization.AppB.DivergenceRepresentation
import QuantitativeStochasticHomogenization.AppC.ReverseHolderRatio
import QuantitativeStochasticHomogenization.AppC.GlobalMeyers
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates
import QuantitativeStochasticHomogenization.Ch04.Sec04.SlopeFromObservation
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition115
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch01.Sec05.ConvexBoundaryDensity

/-!
# Proposition 7.3

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.1, Proposition 7.3 (7.16): if `a` is within `δ ≤ δ₀` of a constant symmetric matrix `a₀` on
`B_1`, then `‖∇u‖_{L̲^p(B_{1/2})} ≤ C (‖∇u‖_{L̲²(B_1)} + ‖∇·(a∇u)‖_{W̲^{-1,p}(B_1)})`.

The proof is the book's. If the `W^{-1,p}` norm is infinite there is nothing to prove. Otherwise the
Riesz representation of Remark B.6 (`remark_B_6`, with a constant `C(d)`) gives `H ∈ L^p(B_1; ℝ^d)`
with `∇·(a∇u) = ∇·H`, that is `-∇·(a∇u) = ∇·F` for `F = -H`, and `‖H‖_{L̲^p(B_1)} ≤ C(d) ‖∇·(a∇u)‖_{W̲^{-1,p}(B_1)}`.
On every ball `B_{2r}(x) ⊆ B_1`, the frozen solution `u_{x,r}` of `exists_frozen_solution` (`R = 2r`)
satisfies `‖∇u - ∇u_{x,r}‖ ≤ 3 (δ ‖∇u‖ + ‖F‖)` and `‖∇u_{x,r}‖ ≤ 4 (‖∇u‖ + ‖F‖)` in the normalized
`L²(B_{2r}(x))` norms; with (7.17) (`constantCoefficient_gradient_bound_half`, whose constant
depends on `Λ` through the bound `a₀ ≤ Λ + 1/2`) this gives the hypotheses (7.6) with `q = ∞` and (7.7) of
Lemma 7.2 for `f = |∇u|`, `f_{x,r} = |∇u_{x,r}|`, `g = |F|`, where the `δ` of (7.7) is
`3 · 2^d · δ` (the factor `2^d` is the passage from the normalized `L²(B_r(x))` norm to that of `B_{2r}(x)`).
`lemma_7_2_ball` with `R = 1` concludes.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

private theorem abs_dot_le_norm_mul_prop73 (x y : Vec d) :
    |dot x y| ≤ euclideanNorm x * euclideanNorm y := by
  have h : dot x y ^ 2 ≤ euclideanSq x * euclideanSq y :=
    calc dot x y ^ 2 = (∑ i, x i * y i) ^ 2 := rfl
      _ ≤ (∑ i, x i ^ 2) * ∑ i, y i ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = euclideanSq x * euclideanSq y := by simp only [euclideanSq, dot, sq]
  rw [euclideanNorm, euclideanNorm, ← Real.sqrt_mul (euclideanSq_nonneg x)]
  exact Real.abs_le_sqrt h

private theorem euclideanNorm_sq_eq_prop73 (v : Vec d) : euclideanNorm v ^ 2 = euclideanSq v :=
  Real.sq_sqrt (euclideanSq_nonneg v)

private theorem euclideanSq_neg_prop73 (v : Vec d) : euclideanSq (-v) = euclideanSq v := by
  simp [euclideanSq, dot]

private theorem euclideanNorm_neg_prop73 (v : Vec d) : euclideanNorm (-v) = euclideanNorm v := by
  simp [euclideanNorm, euclideanSq, dot]

/-- The reverse triangle inequality for the Euclidean norm. -/
private theorem abs_euclideanNorm_sub_le_prop73 (u v : Vec d) :
    |euclideanNorm u - euclideanNorm v| ≤ euclideanNorm (u - v) := by
  have h1 := euclideanNorm_add_le' (u - v) v
  rw [sub_add_cancel] at h1
  have h2 := euclideanNorm_add_le' (-(u - v)) u
  have e : -(u - v) + u = v := by abel
  rw [e, euclideanNorm_neg_prop73] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- The ellipticity of a constant matrix `a₀` within `δ ≤ 1/2` of an elliptic matrix `M` with
bounds `1` and `Λ`: `(1/2) |ξ|² ≤ ξ·a₀ξ ≤ (Λ + 1/2) |ξ|²`. -/
private theorem const_elliptic_prop73 {Λ δ : ℝ} {M a₀ : Mat d}
    (hM : ∀ ξ, euclideanSq ξ ≤ dot ξ (M.mulVec ξ) ∧ dot ξ (M.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (hδ : δ ≤ 1 / 2)
    (hclose : ∀ ξ, euclideanNorm ((M - a₀).mulVec ξ) ≤ δ * euclideanNorm ξ) (ξ : Vec d) :
    1 / 2 * euclideanSq ξ ≤ dot ξ (a₀.mulVec ξ) ∧
      dot ξ (a₀.mulVec ξ) ≤ (Λ + 1 / 2) * euclideanSq ξ := by
  have h1 := abs_dot_le_norm_mul_prop73 ξ ((M - a₀).mulVec ξ)
  have h2 : euclideanNorm ξ * euclideanNorm ((M - a₀).mulVec ξ) ≤
      euclideanNorm ξ * (δ * euclideanNorm ξ) :=
    mul_le_mul_of_nonneg_left (hclose ξ) (euclideanNorm_nonneg ξ)
  have h3 : euclideanNorm ξ * (δ * euclideanNorm ξ) = δ * euclideanSq ξ := by
    rw [← euclideanNorm_sq_eq_prop73 ξ]; ring
  have e : dot ξ ((M - a₀).mulVec ξ) = dot ξ (M.mulVec ξ) - dot ξ (a₀.mulVec ξ) := by
    rw [Matrix.sub_mulVec]
    simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have h4 := abs_le.1 (h1.trans (h2.trans_eq h3))
  rw [e] at h4
  have h5 := hM ξ
  have h6 := mul_nonneg (sub_nonneg.2 hδ) (euclideanSq_nonneg ξ)
  constructor <;> nlinarith [h4.1, h4.2, h5.1, h5.2, h6]

/-- Pointwise domination of the integrand gives domination of the normalized norms. -/
private theorem eLpMeanNormOn_mono_pointwise_prop73 {U : Set (Vec d)} {s : ℝ≥0∞}
    {f h : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict U))
    (hle : ∀ x, |f x| ≤ h x) : PDE.eLpMeanNormOn U s f ≤ PDE.eLpMeanNormOn U s h := by
  have hf' : AEStronglyMeasurable f (PDE.normalizedVolumeOn U) := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact hf.smul_measure _
  unfold PDE.eLpMeanNormOn
  exact eLpNorm_mono_real hf' fun x => by rw [Real.norm_eq_abs]; exact hle x

/-- `‖f‖_{L̲²(B_r(x))} ≤ 2^d ‖f‖_{L̲²(B_{2r}(x))}`. -/
private theorem eLpMeanNormOn_ball_le_two_pow_prop73 (x : Vec d) {r : ℝ} (hr : 0 < r)
    (f : Vec d → ℝ) :
    PDE.eLpMeanNormOn (ball x r) 2 f ≤
      ENNReal.ofReal (2 ^ d) * PDE.eLpMeanNormOn (ball x (2 * r)) 2 f := by
  have h := eLpMeanNormOn_half_ball_le (x := x) (z := x) (r := 2 * r) (by linarith)
    (by rw [mul_div_cancel_left₀ r two_ne_zero]; exact ball_subset_ball_two_mul x hr) one_le_two f
  rwa [mul_div_cancel_left₀ r two_ne_zero] at h

/-! ## Proposition 7.3 -/

/-- Departure from the printed proof (erratum E2): p. 282 prints `‖F‖_{L^p(B_1)} ⩽ ‖∇·(a∇u)‖_{W^{-1,p}(B_1)}` with
constant 1, citing Remark B.6; Remark B.6 gives only a constant `C(U, d)`, since the norm of Definition B.4
includes the zero-order term. Here `remark_B_6` gives `C₁(d)` (`U = B_1`), absorbed in the constant of (7.16),
whose dependence on `d, Λ, p` is unchanged.

**Proposition 7.3** (7.16), in the form of `proposition_7_3_statement`. -/
theorem proposition_7_3 : proposition_7_3_statement := by
  intro d Λ p hd hΛ hp
  have hd0 : 0 < d := Nat.lt_of_lt_of_le zero_lt_one hd
  have hp1 : 1 < p := by linarith
  obtain ⟨C₁, hC₁, hB6⟩ := remark_B_6 (d := d) hd0
  obtain ⟨C₇, hC₇, h717⟩ := constantCoefficient_gradient_bound_half (d := d) hd0 (Λ := Λ)
    (by linarith)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 2 ^ d := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hKdef]; exact one_le_pow₀ (by norm_num)
  have hK0 : 0 < K := by linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = max 1 (max (4 * C₇) (3 * K)) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hAdef]; exact le_max_left _ _
  have hA4 : 4 * C₇ ≤ A := by
    rw [hAdef]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hA3 : 3 * K ≤ A := by
    rw [hAdef]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨δL, CL, hδL, hCL, hlem⟩ :=
    lemma_7_2_ball (d := d) (p := p) (q := ⊤) hp ENNReal.ofReal_lt_top hA1
  have hm1 : 1 ≤ max 1 C₁ := le_max_left _ _
  have hCpos : 0 < CL * max 1 C₁ + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hCL (zero_le_one.trans hm1)) one_pos
  refine ⟨min (1 / 2) (δL / (3 * K)), CL * max 1 C₁ + 1,
    lt_min (by norm_num) (div_pos hδL (by linarith)), hCpos, ?_⟩
  intro δ hδ hδ₀ a a₀ hsym hclose u g hu
  have hδhalf : δ ≤ 1 / 2 := hδ₀.trans (min_le_left _ _)
  have hδK : 3 * K * δ ≤ δL := by
    have h := hδ₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  by_cases hNtop :
      negativeSobolevOneNorm p (ball (0 : Vec d) 1) (fun _ => 0) (fun x => (a x).mulVec (g x)) = ⊤
  · rw [hNtop, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne']
    exact le_top
  -- the Riesz representation
  have hgmem : MemLp g 2 (volume.restrict (ball (0 : Vec d) 1)) := hu.2.1
  have hgc : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball (0 : Vec d) 1)) :=
    fun i => hgmem.eval i
  have hflux : ∀ i, MemLp (fun x => (a x).mulVec (g x) i) 2
      (volume.restrict (ball (0 : Vec d) 1)) :=
    fun i => memLp_coefficient_mulVec_apply_of_coord (by linarith) a hgc i
  have hfluxI : ∀ i, IntegrableOn (fun x => (a x).mulVec (g x) i) (ball (0 : Vec d) 1) :=
    fun i => (hflux i).integrable one_le_two
  obtain ⟨H, hHmem, hrep, -, hHup⟩ := hB6 p hp1 0 1 one_pos (fun _ => 0)
    (fun x => (a x).mulVec (g x)) integrableOn_zero hfluxI hNtop
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hH2 : ∀ i, MemLp (fun x => H x i) 2 (volume.restrict (ball (0 : Vec d) 1)) :=
    fun i => (hHmem i).mono_exponent hp2
  have hHI : ∀ i, IntegrableOn (fun x => H x i) (ball (0 : Vec d) 1) :=
    fun i => (hH2 i).integrable one_le_two
  have hdiv : HasWeakDivergence (ball (0 : Vec d) 1)
      (fun y => (a y).mulVec (g y) + -(H y)) (fun _ => 0) := by
    refine ⟨fun i => ?_, locallyIntegrableOn_zero, fun φ hφ => ?_⟩
    · exact ((hfluxI i).add (hHI i).neg).locallyIntegrableOn
    · have hI1 := integrableOn_dot_gradient_of_locallyIntegrableOn
        (fun i => (hfluxI i).locallyIntegrableOn) hφ
      have hI2 := integrableOn_dot_gradient_of_locallyIntegrableOn
        (fun i => (hHI i).locallyIntegrableOn) hφ
      have hs : (fun x => dot ((a x).mulVec (g x) + -(H x)) (gradient φ x)) =
          fun x => dot ((a x).mulVec (g x)) (gradient φ x) - dot (H x) (gradient φ x) := by
        funext x
        simp only [dot, Pi.add_apply, Pi.neg_apply, add_mul, neg_mul, Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
        ring
      have h := hrep φ hφ
      simp only [zero_mul, zero_sub, integral_neg, neg_inj] at h
      rw [hs, integral_sub hI1 hI2, h]
      simp
  -- the hypotheses of Lemma 7.2
  have hhyp : ∀ (x : Vec d) (r : ℝ), 0 < r → 2 * r < 1 →
      ball x (2 * r) ⊆ ball (0 : Vec d) 1 →
      ∃ fxr : Vec d → ℝ, MemLp fxr ⊤ (volume.restrict (ball x r)) ∧
        PDE.eLpMeanNormOn (ball x r) ⊤ fxr ≤
          ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r)) 2 (fun y => euclideanNorm (H y)) +
            ENNReal.ofReal A *
              PDE.eLpMeanNormOn (ball x (2 * r)) 2 (fun y => euclideanNorm (g y)) ∧
        PDE.eLpMeanNormOn (ball x r) 2 ((fun y => euclideanNorm (g y)) - fxr) ≤
          ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r)) 2 (fun y => euclideanNorm (H y)) +
            ENNReal.ofReal (3 * K * δ) *
              PDE.eLpMeanNormOn (ball x (2 * r)) 2 (fun y => euclideanNorm (g y)) := by
    intro x r hr h2r hsub
    have hr2 : 0 < 2 * r := by linarith
    have hU0 : volume (ball x (2 * r)) ≠ 0 := volume_ball_ne_zero' x hr2
    have hsubr : ball x r ⊆ ball (0 : Vec d) 1 := (ball_subset_ball_two_mul x hr).trans hsub
    have hu' : H1 (ball x (2 * r)) u g := hu.mono hsub
    have hg2 : MemLp g 2 (volume.restrict (ball x (2 * r))) := hu'.2.1
    have hHm : MemLp H 2 (volume.restrict (ball x (2 * r))) :=
      memLp_pi_iff.2 fun i => (hH2 i).mono_measure (Measure.restrict_mono hsub le_rfl)
    have hF' : ∀ i, MemLp (fun y => (fun y => -(H y)) y i) 2
        (volume.restrict (ball x (2 * r))) := fun i =>
      ((hH2 i).mono_measure (Measure.restrict_mono hsub le_rfl)).neg
    obtain ⟨v, gv, -, hv, hdv, hdiff, hgv⟩ := exists_frozen_solution hΛ hd0 a (x := x)
      (R := 2 * r) hr2 a₀ hsym hδ.le hδhalf (fun y hy => hclose y (hsub hy)) hu'
      (F := fun y => -(H y)) hF' (hasWeakDivergence_mono_set hsub hdiv)
    have hSF : vectorRms volume (ball x (2 * r)) (fun y => -(H y)) =
        vectorRms volume (ball x (2 * r)) H := by
      simp only [vectorRms, euclideanSq_neg_prop73]
    rw [hSF] at hdiff hgv
    have hell : ∀ ξ : Vec d, 1 / 2 * euclideanSq ξ ≤ dot ξ (a₀.mulVec ξ) ∧
        dot ξ (a₀.mulVec ξ) ≤ (Λ + 1 / 2) * euclideanSq ξ := fun ξ =>
      const_elliptic_prop73 (a.elliptic x) hδhalf (hclose x (hsub (mem_ball_self x hr2))) ξ
    obtain ⟨hgvTop, hbound⟩ := h717 a₀ hsym hell x r hr v gv hv.1
      (fun i => hv.2.1.eval i) hv.2.2 hdv
    have hgv2 : MemLp gv 2 (volume.restrict (ball x (2 * r))) := hv.2.1
    have e_g := eLpMeanNormOn_two_euclideanNorm_eq_vectorRms hU0 hg2
    have e_H := eLpMeanNormOn_two_euclideanNorm_eq_vectorRms hU0 hHm
    have e_gv := eLpMeanNormOn_two_euclideanNorm_eq_vectorRms hU0 hgv2
    have e_d : PDE.eLpMeanNormOn (ball x (2 * r)) 2 (fun y => euclideanNorm (g y - gv y)) =
        ENNReal.ofReal (vectorRms volume (ball x (2 * r)) (fun y => g y - gv y)) :=
      eLpMeanNormOn_two_euclideanNorm_eq_vectorRms hU0 (hg2.sub hgv2)
    have hSg : 0 ≤ vectorRms volume (ball x (2 * r)) g := Real.sqrt_nonneg _
    have hSF0 : 0 ≤ vectorRms volume (ball x (2 * r)) H := Real.sqrt_nonneg _
    have hSv : 0 ≤ vectorRms volume (ball x (2 * r)) gv := Real.sqrt_nonneg _
    have hSd : 0 ≤ vectorRms volume (ball x (2 * r)) (fun y => g y - gv y) := Real.sqrt_nonneg _
    refine ⟨fun y => euclideanNorm (gv y), hgvTop, ?_, ?_⟩
    · rw [e_H, e_g]
      calc PDE.eLpMeanNormOn (ball x r) ⊤ (fun y => euclideanNorm (gv y))
          ≤ ENNReal.ofReal C₇ *
              PDE.eLpMeanNormOn (ball x (2 * r)) 2 (fun y => euclideanNorm (gv y)) := hbound
        _ = ENNReal.ofReal (C₇ * vectorRms volume (ball x (2 * r)) gv) := by
            rw [e_gv, ENNReal.ofReal_mul hC₇]
        _ ≤ ENNReal.ofReal (A * vectorRms volume (ball x (2 * r)) H +
              A * vectorRms volume (ball x (2 * r)) g) := by
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith [mul_le_mul_of_nonneg_left hgv hC₇,
              mul_nonneg (sub_nonneg.2 hA4) (add_nonneg hSg hSF0)]
        _ = _ := by
            rw [ENNReal.ofReal_add (mul_nonneg hA0 hSF0) (mul_nonneg hA0 hSg),
              ENNReal.ofReal_mul hA0, ENNReal.ofReal_mul hA0]
    · rw [e_H, e_g]
      have hmeas : AEStronglyMeasurable ((fun y => euclideanNorm (g y)) -
          fun y => euclideanNorm (gv y)) (volume.restrict (ball x r)) :=
        ((memLp_two_euclideanNorm (hg2.mono_measure
          (Measure.restrict_mono (ball_subset_ball_two_mul x hr) le_rfl))).sub
          (memLp_two_euclideanNorm (hgv2.mono_measure
          (Measure.restrict_mono (ball_subset_ball_two_mul x hr) le_rfl)))).aestronglyMeasurable
      calc PDE.eLpMeanNormOn (ball x r) 2
            ((fun y => euclideanNorm (g y)) - fun y => euclideanNorm (gv y))
          ≤ PDE.eLpMeanNormOn (ball x r) 2 (fun y => euclideanNorm (g y - gv y)) :=
            eLpMeanNormOn_mono_pointwise_prop73 hmeas fun y =>
              abs_euclideanNorm_sub_le_prop73 (g y) (gv y)
        _ ≤ ENNReal.ofReal (2 ^ d) *
              PDE.eLpMeanNormOn (ball x (2 * r)) 2 (fun y => euclideanNorm (g y - gv y)) :=
            eLpMeanNormOn_ball_le_two_pow_prop73 x hr _
        _ = ENNReal.ofReal (K * vectorRms volume (ball x (2 * r)) (fun y => g y - gv y)) := by
            rw [e_d, ← hKdef, ENNReal.ofReal_mul hK0.le]
        _ ≤ ENNReal.ofReal (A * vectorRms volume (ball x (2 * r)) H +
              3 * K * δ * vectorRms volume (ball x (2 * r)) g) := by
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith [mul_le_mul_of_nonneg_left hdiff hK0.le,
              mul_nonneg (sub_nonneg.2 hA3) hSF0]
        _ = _ := by
            rw [ENNReal.ofReal_add (mul_nonneg hA0 hSF0)
              (mul_nonneg (by positivity) hSg), ENNReal.ofReal_mul hA0,
              ENNReal.ofReal_mul (by positivity)]
  -- Lemma 7.2
  have hfmem : MemLp (fun x => euclideanNorm (g x)) 2 (volume.restrict (ball (0 : Vec d) 1)) :=
    memLp_two_euclideanNorm hgmem
  have hHL : MemLp (fun x => euclideanNorm (H x)) (ENNReal.ofReal p)
      (volume.restrict (ball (0 : Vec d) 1)) := memLp_euclideanNorm_of_coord hHmem
  obtain ⟨-, hmain⟩ := hlem (3 * K * δ) (by positivity) hδK 1 one_pos
    (fun x => euclideanNorm (g x)) (fun x => euclideanNorm (H x)) hfmem hHL hhyp
  have hm : ENNReal.ofReal C₁ ≤ ENNReal.ofReal (max 1 C₁) :=
    ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hm' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 C₁) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hm1
  calc PDE.eLpMeanNormOn (ball (0 : Vec d) (1 / 2)) (ENNReal.ofReal p)
        (fun x => euclideanNorm (g x))
      ≤ ENNReal.ofReal CL * (PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2
          (fun x => euclideanNorm (g x)) +
          PDE.eLpMeanNormOn (ball (0 : Vec d) 1) (ENNReal.ofReal p)
            (fun x => euclideanNorm (H x))) := hmain
    _ ≤ ENNReal.ofReal CL * (PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2
          (fun x => euclideanNorm (g x)) +
          ENNReal.ofReal C₁ * negativeSobolevOneNorm p (ball (0 : Vec d) 1) (fun _ => 0)
            (fun x => (a x).mulVec (g x))) := by gcongr
    _ ≤ ENNReal.ofReal CL * (ENNReal.ofReal (max 1 C₁) * PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2
          (fun x => euclideanNorm (g x)) +
          ENNReal.ofReal (max 1 C₁) * negativeSobolevOneNorm p (ball (0 : Vec d) 1) (fun _ => 0)
            (fun x => (a x).mulVec (g x))) := by
        gcongr
        exact le_mul_of_one_le_left bot_le hm'
    _ = ENNReal.ofReal (CL * max 1 C₁) * (PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2
          (fun x => euclideanNorm (g x)) +
          negativeSobolevOneNorm p (ball (0 : Vec d) 1) (fun _ => 0)
            (fun x => (a x).mulVec (g x))) := by
        rw [← mul_add, ← mul_assoc, ENNReal.ofReal_mul hCL]
    _ ≤ ENNReal.ofReal (CL * max 1 C₁ + 1) * (PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2
          (fun x => euclideanNorm (g x)) +
          negativeSobolevOneNorm p (ball (0 : Vec d) 1) (fun _ => 0)
            (fun x => (a x).mulVec (g x))) := by
        gcongr
        linarith

end QSH
