import QuantitativeStochasticHomogenization.Ch09.Sec02.DuhamelInputs
import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationInitial
import QuantitativeStochasticHomogenization.AppE.PropositionE3Balls
import QuantitativeStochasticHomogenization.AppB.SobolevQuotient
import QuantitativeStochasticHomogenization.AppE.GaussianDirac
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Approx
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxPotential

/-!
# The Duhamel identity b20: the near-terminal energy bound (piece D5, part 1, of card c80p)

Filled gap: the proof of the Duhamel identity for the two-scale class, named input b20
(`duhamelTwoScale_statement`), behind (9.74) (AKM.txt 23340–23353) and (9.84) (AKM.txt
23676–23693). The book says only "by an integration by parts" and (AKM.txt 23701–23704) that the
interval near `t′ = t + s` is "tricky".

Step R5 of the plan (tasks/c80.report.md, 'c80p plan'), the integrability of the time integrand
as `τ = t + s − t′ ↓ 0`. Filled gap: near-terminal integrability by the energy identity for
`ζ u_k²` (check c80p-nearterm (lc-chk2 SOUND with correction, RULING lc-coord2)), in place of
De Giorgi + Caccioppoli (coord-check-b20); no De Giorgi or Morrey decay is used, only the
boundedness of `u_k = x_k + φ_k` on the support of `ζ`, which the continuity of the potentials in
the statement gives. Here `ζ = χ_R` is the cutoff of b23 with `R > |x| + 1`, so `ζ = 1` on
`B_1(x)`.

This file:
* the ζ-split of the Gaussian weights (`exp_neg_div_le_split`) and the uniform bound
  `τ^{-p} e^{-c/τ} ≤ K` on `(0, s]` (`exists_rpow_mul_exp_le`);
* the split bounds `∫ |f| |∇_zP(τ)| ≤ C (τ^{-1/2} + 1)` (`integral_abs_mul_gradY_le`) and
  `∫ |f| P(τ) ≤ C` (`integral_abs_mul_green_le`) for `f` bounded on `B_1(x)` with
  Gaussian-weighted bounds away from `x`, uniformly for `τ ∈ (0, s]`;
* the corrector equation tested against `ζ f P(τ)` (`corrector_cutoff_test`);
* the energy bound: `E(τ) = ∫ ζ P(τ, x, ·) a∇u_k · ∇u_k` is integrable on `(0, s]`
  (`integrableOn_energy`), from the energy identity
  `2∫∫ ζ P a∇u·∇u = [∫ P ζ u²] − 2∫∫ u P a∇u·∇ζ + ∫∫ u² a∇ζ·∇P` (ruling (iv)).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace Duhamel

open CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-! ## Scalar facts -/

/-- `τ^{-n/2} e^{-c/τ}` is bounded on `(0, s]` (from `E8.rpow_mul_exp_neg_le`). -/
theorem exists_rpow_mul_exp_le (n : ℕ) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ : ℝ, 0 < τ → τ ≤ s →
      τ ^ (-((n : ℝ) / 2)) * Real.exp (-c / τ) ≤ K := by
  have hS : 0 < max s 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨(n + 1).factorial / c ^ (n + 1) * max s 1 ^ ((n : ℝ) / 2 + 1),
    mul_nonneg (by positivity) (Real.rpow_nonneg hS.le _), fun τ hτ hτs => ?_⟩
  have h := E8.rpow_mul_exp_neg_le (d := n) hc hτ
  rw [neg_div τ c, ← neg_div (2 : ℝ) (n : ℝ)]
  refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτ.le
    (hτs.trans (le_max_left _ _)) (by positivity)) (by positivity))

/-- **The ζ-split of a Gaussian weight**: for `τ ≤ s` and `r ≥ 1`,
`e^{-c r/τ} ≤ e^{-(c/2)/τ} e^{-(c/(2s)) r}`. -/
theorem exp_neg_div_le_split {c τ s r : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hτs : τ ≤ s) (hr : 1 ≤ r) :
    Real.exp (-c * r / τ) ≤ Real.exp (-(c / 2) / τ) * Real.exp (-(c / (2 * s)) * r) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have hs : 0 < s := hτ.trans_le hτs
  have h1 : c / (2 * τ) ≤ c * r / (2 * τ) :=
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have h2 : c * r / (2 * s) ≤ c * r / (2 * τ) :=
    div_le_div_of_nonneg_left (by nlinarith) (by positivity) (by linarith)
  have e1 : -c * r / τ = -(c * r / (2 * τ)) - c * r / (2 * τ) := by field_simp; ring
  have e2 : -(c / 2) / τ = -(c / (2 * τ)) := by field_simp
  have e3 : -(c / (2 * s)) * r = -(c * r / (2 * s)) := by ring
  rw [e1, e2, e3]
  linarith

/-- `∫ e^{-β|x - z|²/τ} dz = (π/β)^{d/2} τ^{d/2}`. -/
theorem integral_gauss_div {β τ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (x : Vec d) :
    Integrable (fun z => Real.exp (-β * euclideanSq (x - z) / τ)) ∧
      ∫ z, Real.exp (-β * euclideanSq (x - z) / τ) =
        (Real.pi / β) ^ ((d : ℝ) / 2) * τ ^ ((d : ℝ) / 2) := by
  obtain ⟨hi, he⟩ := integral_gauss_rpow (d := d) hβ hτ x
  have hp : τ ^ ((d : ℝ) / 2) * τ ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hτ, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have e : (fun z => Real.exp (-β * euclideanSq (x - z) / τ)) = fun z =>
      τ ^ ((d : ℝ) / 2) * (τ ^ (-(d : ℝ) / 2) * Real.exp (-β * euclideanSq (x - z) / τ)) := by
    funext z
    rw [← mul_assoc, hp, one_mul]
  refine ⟨e ▸ hi.const_mul _, ?_⟩
  rw [e, integral_const_mul, he, mul_comm]

/-- `1 ≤ |x - z|²` off the unit ball around `x`. -/
theorem one_le_euclideanSq_of_not_lt {x z : Vec d} (h : ¬ euclideanNorm (z - x) < 1) :
    1 ≤ euclideanSq (x - z) := by
  rw [euclideanSq_sub_comm, ← sq_euclideanNorm]
  nlinarith [not_lt.1 h]

/-! ## The split bounds, uniform for `τ ∈ (0, s]` -/

/-- **`∫ |f| |F|` through the weight `λ e^{-β|x - z|²/τ}`**, for `f` bounded by `K` on `B_1(x)`
and `∫ e^{β|z - x|²/τ}|F|² ≤ C τ^{-d/2-1}`. -/
theorem integral_abs_mul_norm_le_split {β τ s C K J lam : ℝ} (hβ : 0 < β) (hτ : 0 < τ)
    (hτs : τ ≤ s) (hlam : 0 < lam) (hC : 0 ≤ C) (hJ0 : 0 ≤ J) (x : Vec d)
    {f : Vec d → ℝ} {F : Vec d → Vec d} (hfm : AEStronglyMeasurable f volume)
    (hFm : AEStronglyMeasurable F volume) (hfK : ∀ z, euclideanNorm (z - x) < 1 → |f z| ≤ K)
    (hJ : Integrable (fun z => Real.exp (-(β / (2 * s)) * euclideanSq (x - z)) * f z ^ 2))
    (hJv : ∫ z, Real.exp (-(β / (2 * s)) * euclideanSq (x - z)) * f z ^ 2 ≤ J)
    (hF : ∫⁻ z, ENNReal.ofReal (Real.exp (β * euclideanSq (z - x) / τ) * euclideanSq (F z)) ≤
      ENNReal.ofReal (C * τ ^ (-(d : ℝ) / 2 - 1))) :
    Integrable (fun z => |f z| * euclideanNorm (F z)) ∧
      ∫ z, |f z| * euclideanNorm (F z) ≤
        (lam * (K ^ 2 * ((Real.pi / β) ^ ((d : ℝ) / 2) * τ ^ ((d : ℝ) / 2)) +
          Real.exp (-(β / 2) / τ) * J) + lam⁻¹ * (C * τ ^ (-(d : ℝ) / 2 - 1))) / 2 := by
  obtain ⟨hgi, hge⟩ := integral_gauss_div (d := d) hβ hτ x
  set g : Vec d → ℝ := fun z => Real.exp (-β * euclideanSq (x - z) / τ) with hg
  set h : Vec d → ℝ := fun z => Real.exp (-(β / (2 * s)) * euclideanSq (x - z)) * f z ^ 2
    with hh
  set e : ℝ := Real.exp (-(β / 2) / τ) with he
  have hgc : Continuous g := Real.continuous_exp.comp (((continuous_const.mul
    (continuous_euclideanSq.comp (continuous_const.sub continuous_id)))).div_const _)
  have hm : Integrable (fun z => lam * (K ^ 2 * g z + e * h z)) :=
    ((hgi.const_mul _).add (hJ.const_mul _)).const_mul _
  have hm0 : ∀ z, 0 ≤ lam * (K ^ 2 * g z + e * h z) := fun z =>
    mul_nonneg hlam.le (add_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))))
  have hpt : ∀ z, lam * g z * f z ^ 2 ≤ lam * (K ^ 2 * g z + e * h z) := by
    intro z
    have hg0 : 0 ≤ g z := (Real.exp_pos _).le
    have hh0 : 0 ≤ e * h z :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hlam.le
    by_cases hz : euclideanNorm (z - x) < 1
    · have hf2 : f z ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs (f z)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfK z hz) 2
      nlinarith
    · have hs := exp_neg_div_le_split hβ hτ hτs (one_le_euclideanSq_of_not_lt hz)
      have h1 : g z * f z ^ 2 ≤ e * h z := by
        calc g z * f z ^ 2 ≤ (e * Real.exp (-(β / (2 * s)) * euclideanSq (x - z))) * f z ^ 2 :=
              mul_le_mul_of_nonneg_right hs (sq_nonneg _)
          _ = e * h z := by simp only [hh]; ring
      nlinarith [mul_nonneg (sq_nonneg K) hg0]
  have hA0 : 0 ≤ lam * (K ^ 2 * ((Real.pi / β) ^ ((d : ℝ) / 2) * τ ^ ((d : ℝ) / 2)) + e * J) :=
    mul_nonneg hlam.le (add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg
      (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hτ.le _)))
      (mul_nonneg (Real.exp_pos _).le hJ0))
  have hB0 : 0 ≤ lam⁻¹ * (C * τ ^ (-(d : ℝ) / 2 - 1)) :=
    mul_nonneg (inv_nonneg.2 hlam.le) (mul_nonneg hC (Real.rpow_nonneg hτ.le _))
  refine integrable_abs_mul_norm_of_weight hfm hFm (w := fun z => lam * g z)
    (continuous_const.mul hgc) (fun z => mul_pos hlam (Real.exp_pos _)) hA0 hB0 ?_ ?_
  · calc ∫⁻ z, ENNReal.ofReal (lam * g z * f z ^ 2)
        ≤ ∫⁻ z, ENNReal.ofReal (lam * (K ^ 2 * g z + e * h z)) :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpt z)
      _ ≤ ENNReal.ofReal (∫ z, lam * (K ^ 2 * g z + e * h z)) := lintegral_le_of_integrable hm hm0
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul, integral_add (hgi.const_mul _) (hJ.const_mul _),
            integral_const_mul, integral_const_mul]
          have : ∫ z, g z = (Real.pi / β) ^ ((d : ℝ) / 2) * τ ^ ((d : ℝ) / 2) := hge
          rw [this]
          exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hJv (Real.exp_pos _).le)) hlam.le
  · calc ∫⁻ z, ENNReal.ofReal ((lam * g z)⁻¹ * euclideanSq (F z))
        = ∫⁻ z, ENNReal.ofReal lam⁻¹ *
            ENNReal.ofReal (Real.exp (β * euclideanSq (z - x) / τ) * euclideanSq (F z)) :=
          lintegral_congr fun z => by
            rw [← ENNReal.ofReal_mul (inv_nonneg.2 hlam.le), mul_inv, hg, ← Real.exp_neg,
              euclideanSq_sub_comm x z, mul_assoc]
            congr 3
            ring
      _ = ENNReal.ofReal lam⁻¹ *
            ∫⁻ z, ENNReal.ofReal (Real.exp (β * euclideanSq (z - x) / τ) * euclideanSq (F z)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (C * τ ^ (-(d : ℝ) / 2 - 1)) := by gcongr
      _ = _ := (ENNReal.ofReal_mul (inv_nonneg.2 hlam.le)).symm

/-- **The split bound for `∇_zP`**: with `λ = τ^{-d/2-1/2}`,
`∫ |f| |F| ≤ ((K²(π/β)^{d/2} + C) τ^{-1/2} + L J)/2` when `τ^{-(d/2+1/2)} e^{-(β/2)/τ} ≤ L`. -/
theorem integral_abs_mul_gradY_le {β τ s C K J L : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hτs : τ ≤ s)
    (hC : 0 ≤ C) (hJ0 : 0 ≤ J) (x : Vec d) {f : Vec d → ℝ} {F : Vec d → Vec d}
    (hfm : AEStronglyMeasurable f volume) (hFm : AEStronglyMeasurable F volume)
    (hfK : ∀ z, euclideanNorm (z - x) < 1 → |f z| ≤ K)
    (hJ : Integrable (fun z => Real.exp (-(β / (2 * s)) * euclideanSq (x - z)) * f z ^ 2))
    (hJv : ∫ z, Real.exp (-(β / (2 * s)) * euclideanSq (x - z)) * f z ^ 2 ≤ J)
    (hF : ∫⁻ z, ENNReal.ofReal (Real.exp (β * euclideanSq (z - x) / τ) * euclideanSq (F z)) ≤
      ENNReal.ofReal (C * τ ^ (-(d : ℝ) / 2 - 1)))
    (hL : τ ^ (-((d : ℝ) / 2 + 1 / 2)) * Real.exp (-(β / 2) / τ) ≤ L) :
    Integrable (fun z => |f z| * euclideanNorm (F z)) ∧
      ∫ z, |f z| * euclideanNorm (F z) ≤
        ((K ^ 2 * (Real.pi / β) ^ ((d : ℝ) / 2) + C) * τ ^ (-(1 / 2 : ℝ)) + L * J) / 2 := by
  have hlam : 0 < τ ^ (-((d : ℝ) / 2 + 1 / 2)) := Real.rpow_pos_of_pos hτ _
  obtain ⟨hi, hle⟩ := integral_abs_mul_norm_le_split hβ hτ hτs hlam hC hJ0 x hfm hFm hfK hJ hJv
    hF
  refine ⟨hi, hle.trans_eq' ?_ |>.trans ?_⟩
  · rfl
  have e1 : τ ^ (-((d : ℝ) / 2 + 1 / 2)) * τ ^ ((d : ℝ) / 2) = τ ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hτ]; congr 1; ring
  have e2 : (τ ^ (-((d : ℝ) / 2 + 1 / 2)))⁻¹ * τ ^ (-(d : ℝ) / 2 - 1) = τ ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg hτ.le, ← Real.rpow_add hτ]; congr 1; ring
  have h3 : τ ^ (-((d : ℝ) / 2 + 1 / 2)) * (Real.exp (-(β / 2) / τ) * J) ≤ L * J := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hL hJ0
  have e3 : τ ^ (-((d : ℝ) / 2 + 1 / 2)) * (K ^ 2 * ((Real.pi / β) ^ ((d : ℝ) / 2) *
      τ ^ ((d : ℝ) / 2)) + Real.exp (-(β / 2) / τ) * J) +
      (τ ^ (-((d : ℝ) / 2 + 1 / 2)))⁻¹ * (C * τ ^ (-(d : ℝ) / 2 - 1)) =
      K ^ 2 * (Real.pi / β) ^ ((d : ℝ) / 2) * (τ ^ (-((d : ℝ) / 2 + 1 / 2)) *
        τ ^ ((d : ℝ) / 2)) + τ ^ (-((d : ℝ) / 2 + 1 / 2)) * (Real.exp (-(β / 2) / τ) * J) +
      C * ((τ ^ (-((d : ℝ) / 2 + 1 / 2)))⁻¹ * τ ^ (-(d : ℝ) / 2 - 1)) := by ring
  rw [e3, e1, e2]
  linarith

/-- **The split bound for `P`**: `∫ |f| |P(τ, x, ·)| ≤ K C_G (4π/α)^{d/2} + C_G L J` when
`τ^{-d/2} e^{-(α/8)/τ} ≤ L`. -/
theorem integral_abs_mul_green_le {G : ℝ → Vec d → Vec d → ℝ} {CG α : ℝ}
    (hGa : SemigroupRegularity.HasGaussianBound G CG α) (hCG : 0 ≤ CG) (hα : 0 < α)
    {τ s K J L : ℝ} (hτ : 0 < τ) (hτs : τ ≤ s) (hK : 0 ≤ K) (x : Vec d)
    (hGc : Continuous (G τ x)) {f : Vec d → ℝ} (hfm : AEStronglyMeasurable f volume)
    (hfK : ∀ z, euclideanNorm (z - x) < 1 → |f z| ≤ K)
    (hJ : Integrable (fun z => Real.exp (-(α / (8 * s)) * euclideanSq (x - z)) * |f z|))
    (hJv : ∫ z, Real.exp (-(α / (8 * s)) * euclideanSq (x - z)) * |f z| ≤ J)
    (hL : τ ^ (-((d : ℝ) / 2)) * Real.exp (-(α / 8) / τ) ≤ L) :
    Integrable (fun z => |f z| * |G τ x z|) ∧
      ∫ z, |f z| * |G τ x z| ≤ K * CG * (Real.pi / (α / 4)) ^ ((d : ℝ) / 2) + CG * L * J := by
  have hα4 : 0 < α / 4 := by positivity
  obtain ⟨hgi, hge⟩ := integral_gauss_rpow (d := d) hα4 hτ x
  set m : Vec d → ℝ := fun z => K * CG * (τ ^ (-(d : ℝ) / 2) *
    Real.exp (-(α / 4) * euclideanSq (x - z) / τ)) +
    CG * L * (Real.exp (-(α / (8 * s)) * euclideanSq (x - z)) * |f z|) with hmdef
  have hmi : Integrable m := (hgi.const_mul _).add (hJ.const_mul _)
  have hGb : ∀ z, |G τ x z| ≤ CG * (τ ^ (-(d : ℝ) / 2) *
      Real.exp (-(α / 4) * euclideanSq (x - z) / τ)) := fun z => by
    have h := hGa τ hτ x z
    have e : -α * euclideanSq (x - z) / (4 * τ) = -(α / 4) * euclideanSq (x - z) / τ := by
      field_simp
    rw [e] at h
    linarith
  have hpt : ∀ z, |f z| * |G τ x z| ≤ m z := by
    intro z
    have hG0 := abs_nonneg (G τ x z)
    have hT1 : 0 ≤ K * CG * (τ ^ (-(d : ℝ) / 2) *
        Real.exp (-(α / 4) * euclideanSq (x - z) / τ)) :=
      mul_nonneg (mul_nonneg hK hCG) (mul_nonneg (Real.rpow_nonneg hτ.le _) (Real.exp_pos _).le)
    by_cases hz : euclideanNorm (z - x) < 1
    · have hT2 : 0 ≤ CG * L * (Real.exp (-(α / (8 * s)) * euclideanSq (x - z)) * |f z|) := by
        have hL0 : 0 ≤ L := le_trans (mul_nonneg (Real.rpow_nonneg hτ.le _)
          (Real.exp_pos _).le) hL
        exact mul_nonneg (mul_nonneg hCG hL0) (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      calc |f z| * |G τ x z| ≤ K * (CG * (τ ^ (-(d : ℝ) / 2) *
            Real.exp (-(α / 4) * euclideanSq (x - z) / τ))) :=
            mul_le_mul (hfK z hz) (hGb z) hG0 hK
        _ ≤ m z := by simp only [hmdef]; nlinarith
    · have hs := exp_neg_div_le_split hα4 hτ hτs (one_le_euclideanSq_of_not_lt hz)
      have e1 : α / 4 / 2 = α / 8 := by ring
      have e2 : α / 4 / (2 * s) = α / (8 * s) := by field_simp; ring
      rw [e1, e2] at hs
      have hb : |G τ x z| ≤ CG * L * Real.exp (-(α / (8 * s)) * euclideanSq (x - z)) := by
        calc |G τ x z| ≤ CG * (τ ^ (-(d : ℝ) / 2) * (Real.exp (-(α / 8) / τ) *
              Real.exp (-(α / (8 * s)) * euclideanSq (x - z)))) :=
              (hGb z).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
                (Real.rpow_nonneg hτ.le _)) hCG)
          _ = CG * (τ ^ (-((d : ℝ) / 2)) * Real.exp (-(α / 8) / τ)) *
              Real.exp (-(α / (8 * s)) * euclideanSq (x - z)) := by rw [neg_div]; ring
          _ ≤ CG * L * Real.exp (-(α / (8 * s)) * euclideanSq (x - z)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hCG) (Real.exp_pos _).le
      calc |f z| * |G τ x z| ≤ |f z| * (CG * L * Real.exp (-(α / (8 * s)) *
            euclideanSq (x - z))) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ ≤ m z := by simp only [hmdef]; nlinarith
  have hint : Integrable (fun z => |f z| * |G τ x z|) :=
    hmi.mono' ((continuous_abs.comp_aestronglyMeasurable hfm).mul
      (continuous_abs.comp_aestronglyMeasurable hGc.aestronglyMeasurable))
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact hpt z)
  refine ⟨hint, (integral_mono hint hmi hpt).trans ?_⟩
  rw [integral_add (hgi.const_mul _) (hJ.const_mul _), integral_const_mul (K * CG), hge,
    integral_const_mul]
  have hCL : 0 ≤ CG * L := mul_nonneg hCG (le_trans (mul_nonneg (Real.rpow_nonneg hτ.le _)
    (Real.exp_pos _).le) hL)
  linarith [mul_le_mul_of_nonneg_left hJv hCL]

/-! ## Functions on the support of the cutoff -/

/-- A continuous function is bounded on compact sets (the hypothesis of `mul_of_bounded`). -/
theorem ae_bound_of_continuous {f : Vec d → ℝ} (hf : Continuous f) :
    ∀ K ⊆ (univ : Set (Vec d)), IsCompact K → ∃ C, ∀ᵐ z ∂(volume.restrict K), |f z| ≤ C :=
  fun K _ hK => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨C, ae_restrict_of_forall_mem hK.measurableSet fun z hz => by
      simpa only [Real.norm_eq_abs] using hC z hz⟩

/-- A bounded function is in `L²` of a ball. -/
theorem memLp_ball_of_bound {E : Type*} [NormedAddCommGroup E] {F : Vec d → E} {r C : ℝ}
    (hF : AEStronglyMeasurable F volume) (hC : ∀ z ∈ ball (0 : Vec d) r, ‖F z‖ ≤ C) :
    MemLp F 2 (volume.restrict (ball (0 : Vec d) r)) := by
  have := QSH.isFiniteMeasure_restrict_ball (d := d) r
  exact MemLp.of_bound hF.restrict C (ae_restrict_of_forall_mem (measurableSet_ball 0 r) hC)

/-- A continuous function times an `L²` field is in `L²` of a ball. -/
theorem memLp_smul_ball_of_continuous {f : Vec d → ℝ} (hf : Continuous f) {g : Vec d → Vec d}
    {r : ℝ} (hg : MemLp g 2 (volume.restrict (ball (0 : Vec d) r))) :
    MemLp (fun z => f z • g z) 2 (volume.restrict (ball (0 : Vec d) r)) := by
  obtain ⟨C, -, hC⟩ := Lemma415Approx.exists_bound_ball_of_continuous hf 0 r
  have hft : MemLp f ⊤ (volume.restrict (ball (0 : Vec d) r)) :=
    memLp_top_of_bound hf.aestronglyMeasurable.restrict C
      (ae_restrict_of_forall_mem (measurableSet_ball 0 r) fun z hz => by
        rw [Real.norm_eq_abs]; exact hC z hz)
  have h := MemLp.smul (r := 2) hft hg
  exact h

/-- `∫_U a X · Y` for `X, Y ∈ L²(U)`. -/
theorem integrableOn_dot_coeff_of_memLp (a : CoefficientField d Λ) {U : Set (Vec d)}
    {X Y : Vec d → Vec d} (hX : MemLp X 2 (volume.restrict U))
    (hY : MemLp Y 2 (volume.restrict U)) :
    IntegrableOn (fun z => dot ((a z).mulVec (X z)) (Y z)) U := by
  have haX : MemLp (fun z => (a z).mulVec (X z)) 2 (volume.restrict U) :=
    memLp_pi_iff.2 fun i => memLp_coefficient_mulVec_apply a hX i
  exact integrable_dot_of_sq haX.aestronglyMeasurable hY.aestronglyMeasurable
    (integrable_euclideanSq_of_memLp_cr haX)
    (integrable_euclideanSq_of_memLp_cr hY)

/-- A function vanishing off a ball and integrable on it is integrable. -/
theorem integrable_of_ball {F : Vec d → ℝ} {r : ℝ} (hF : IntegrableOn F (ball (0 : Vec d) r))
    (h0 : ∀ z, z ∉ ball (0 : Vec d) r → F z = 0) : Integrable F :=
  (integrableOn_iff_integrable_of_support_subset fun z hz => by
    by_contra h; exact hz (h0 z h)).1 hF

/-- `∇χ_R = 0` on `B_R(0)`, where `χ_R = 1`. -/
theorem gradient_cutoff_eq_zero_of_lt {R : ℝ} (hR : 0 < R) {z : Vec d}
    (hz : euclideanNorm z < R) : gradient (Lemma914.cutoff R hR) z = 0 := by
  have ho : IsOpen {y : Vec d | euclideanNorm y < R} :=
    isOpen_lt euclideanNorm_continuous continuous_const
  have he : Lemma914.cutoff R hR =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (ho.mem_nhds hz) fun y hy => cutoff_eq_one R hR hy
  funext i
  show fderiv ℝ (Lemma914.cutoff R hR) z (unitVector i) = 0
  rw [he.fderiv_eq, fderiv_const_apply]
  rfl

/-- `χ_R = 1` and `∇χ_R = 0` on `B_1(x)` when `|x| + 1 < R`. -/
theorem cutoff_near {R : ℝ} (hR : 0 < R) {x : Vec d} (hRx : euclideanNorm x + 1 < R) {z : Vec d}
    (hz : euclideanNorm (z - x) < 1) :
    Lemma914.cutoff R hR z = 1 ∧ gradient (Lemma914.cutoff R hR) z = 0 := by
  have h := euclideanNorm_add_le_add (z - x) x
  rw [sub_add_cancel] at h
  have hz' : euclideanNorm z < R := by linarith
  exact ⟨cutoff_eq_one R hR hz', gradient_cutoff_eq_zero_of_lt hR hz'⟩

/-! ## The corrector equation tested against `ζ f P(τ)` -/

/-- **The corrector equation tested against `χ_R f p`** for continuous `f`, `p` with weak
gradients in `L²_loc`: `∫ a(e + g) · (χ (f ∇p + p ∇f) + f p ∇χ) = 0`. -/
theorem corrector_cutoff_test (a : CoefficientField d Λ) (e : Vec d) {g : Vec d → Vec d}
    (hdiv : HasWeakDivergence univ (fun z => (a z).mulVec (e + g z)) (fun _ => 0))
    (hgloc : ∀ r : ℝ, 0 < r → MemLp g 2 (volume.restrict (ball 0 r)))
    {f p : Vec d → ℝ} {Df Dp : Vec d → Vec d} (hf : Continuous f) (hp : Continuous p)
    (hfw : HasWeakGradient univ f Df) (hpw : HasWeakGradient univ p Dp)
    (hDf : ∀ r : ℝ, 0 < r → MemLp Df 2 (volume.restrict (ball 0 r)))
    (hDp : ∀ r : ℝ, 0 < r → MemLp Dp 2 (volume.restrict (ball 0 r))) (R : ℝ) (hR : 0 < R) :
    ∫ z, dot ((a z).mulVec (e + g z)) (Lemma914.cutoff R hR z • (f z • Dp z + p z • Df z) +
      (f z * p z) • gradient (Lemma914.cutoff R hR) z) = 0 := by
  have hR3 : 0 < 3 * R := by positivity
  have hw := HasWeakGradient.mul_of_bounded isOpen_univ hfw hpw (ae_bound_of_continuous hf)
    (ae_bound_of_continuous hp)
  have hfp : MemLp (fun z => f z * p z) 2 (volume.restrict (ball 0 (3 * R))) :=
    memLp_two_ball_of_continuous (hf.mul hp) _
  have hD : MemLp (fun z => f z • Dp z + p z • Df z) 2 (volume.restrict (ball 0 (3 * R))) :=
    (memLp_smul_ball_of_continuous hf (hDp _ hR3)).add
      (memLp_smul_ball_of_continuous hp (hDf _ hR3))
  have hψ := h01_cutoff_mul_cr (isOpen_ball 0 (3 * R)) hfp hD hw (cutoff_smooth R hR)
    (cutoff_hasCompactSupport R hR) (tsupport_cutoff_subset_ball R hR)
  have h0 := setIntegral_flux_dot_eq_zero_of_H01 a e hdiv
    (E3Balls.isBounded_ball_qsh (0 : Vec d) (3 * R)).measure_lt_top.ne (hgloc _ hR3) hψ
  rw [← h0]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  rw [cutoff_eq_zero_of_notMem hR hz, gradient_cutoff_eq_zero_of_notMem hR hz]
  simp [dot]

/-! ## The energy identity -/

/-- `∫ a X · Y` over `ℝ^d` for `X, Y ∈ L²(B_{3R})` with `Y = 0` off `B_{3R}`. -/
theorem integrable_dot_coeff_cutoff (a : CoefficientField d Λ) {r : ℝ} {X Y : Vec d → Vec d}
    (hX : MemLp X 2 (volume.restrict (ball (0 : Vec d) r)))
    (hY : MemLp Y 2 (volume.restrict (ball (0 : Vec d) r)))
    (hY0 : ∀ z, z ∉ ball (0 : Vec d) r → Y z = 0) :
    Integrable (fun z => dot ((a z).mulVec (X z)) (Y z)) :=
  integrable_of_ball (integrableOn_dot_coeff_of_memLp a hX hY) fun z hz => by
    rw [hY0 z hz]; simp [dot]

/-- **The pointwise algebra of the energy identity** (symmetry of `a`): with `v = ∇χ`,
`χ P a∇u·∇u = a∇u·(χ(u∇P + P∇u) + uP∇χ) − a∇P·(χ 2u∇u + u²∇χ)/2 − a∇u·(uP∇χ)
+ a∇P·(u²∇χ)/2`. -/
theorem energy_pointwise (a : CoefficientField d Λ) (z Du D v : Vec d) (c u G : ℝ) :
    c * G * dot ((a z).mulVec Du) Du =
      dot ((a z).mulVec Du) (c • (u • D + G • Du) + (u * G) • v) -
        dot ((a z).mulVec D) (c • (u • Du + u • Du) + (u * u) • v) / 2 -
        dot ((a z).mulVec Du) ((u * G) • v) + dot ((a z).mulVec D) ((u * u) • v) / 2 := by
  have hadd : ∀ p q r : Vec d, dot p (q + r) = dot p q + dot p r := fun p q r => by
    simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hsm : ∀ (k : ℝ) (p q : Vec d), dot p (k • q) = k * dot p q := fun k p q => by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hs : dot ((a z).mulVec D) Du = dot ((a z).mulVec Du) D := by
    rw [dot_comm' ((a z).mulVec D) Du, dot_mulVec_comm_of_coefficientField a z Du D, dot_comm' D]
  simp only [hadd, hsm, hs]
  ring

/-- **The energy bound** (ruling (iv)): for a corrector `u = e·x + φ` (`∇u = e + g`,
`∇·a(e + g) = 0`) continuous on `ℝ^d`, `E(τ) = ∫ χ_R P(τ, x, ·) a∇u·∇u` is integrable on
`(0, s]`, `|x| + 1 < R`. Proof: the cutoff identity (R1) for `ψ = u²` and the corrector equation
tested against `χ_R u P(τ)` give `E = −Q/2 + r` with `∫_{τ₁}^{s} −Q/2 = [∫ P χ u²]/2 ≤ U²/2` and
`|r(τ)| ≤ c₁ τ^{-1/2} + c₂` (the `∇χ` terms live off `B_1(x)`); then monotone convergence. -/
theorem integrableOn_energy (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ} {DxG D : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => D p.1 p.2.1 p.2.2))
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    (e : Vec d) {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : Continuous u)
    (huw : HasWeakGradient univ u (fun z => e + g z)) (hgm : AEStronglyMeasurable g volume)
    (hgloc : ∀ r : ℝ, 0 < r → MemLp g 2 (volume.restrict (ball 0 r)))
    (hdiv : HasWeakDivergence univ (fun z => (a z).mulVec (e + g z)) (fun _ => 0))
    (x : Vec d) {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (hRx : euclideanNorm x + 1 < R) :
    IntegrableOn (fun τ => ∫ z, Lemma914.cutoff R hR z * G τ x z *
      dot ((a z).mulVec (e + g z)) (e + g z)) (Ioc 0 s) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨β, hβ, C, hC, hD1⟩ := exists_lintegral_gaussWeight_gradY_le hE1 hΛ
  obtain ⟨CG, α, hCG, hα, hGa'⟩ := exists_hasGaussianBound_cr hE1 hΛ
  have hGa := hGa' a G DxG D hG
  obtain ⟨L₁, hL₁0, hL₁⟩ := exists_rpow_mul_exp_le d (c := α / 8) (by positivity) s
  obtain ⟨L₂, hL₂0, hL₂'⟩ := exists_rpow_mul_exp_le (d + 1) (c := β / 2) (by positivity) s
  have hL₂ : ∀ τ : ℝ, 0 < τ → τ ≤ s →
      τ ^ (-((d : ℝ) / 2 + 1 / 2)) * Real.exp (-(β / 2) / τ) ≤ L₂ := fun τ hτ hτs => by
    have h := hL₂' τ hτ hτs
    rwa [show ((d + 1 : ℕ) : ℝ) / 2 = (d : ℝ) / 2 + 1 / 2 by push_cast; ring] at h
  set χ := Lemma914.cutoff (d := d) R hR with hχdef
  set U := ball (0 : Vec d) (3 * R) with hU
  have hR3 : 0 < 3 * R := by positivity
  set Du : Vec d → Vec d := fun z => e + g z with hDudef
  have hDuloc : ∀ r : ℝ, 0 < r → MemLp Du 2 (volume.restrict (ball 0 r)) := fun r hr =>
    (memLp_const e).add (hgloc r hr)
  have hDum : AEStronglyMeasurable Du volume := aestronglyMeasurable_const.add hgm
  have hχc : Continuous χ := (cutoff_smooth R hR).continuous
  have hdχc : Continuous (gradient χ) := continuous_gradient_cutoff R hR
  have hχ0 : ∀ z, z ∉ U → χ z = 0 := fun z hz => cutoff_eq_zero_of_notMem hR hz
  have hdχ0 : ∀ z, z ∉ U → gradient χ z = 0 := fun z hz => gradient_cutoff_eq_zero_of_notMem hR hz
  have hdχb : ∀ z, euclideanNorm (gradient χ z) ≤ 32 / R := euclideanNorm_gradient_cutoff_le R hR
  obtain ⟨Ku, hKu0, hKu'⟩ := Lemma415Approx.exists_bound_ball_of_continuous hu 0 (3 * R)
  have hL2Du : MemLp Du 2 (volume.restrict U) := hDuloc _ hR3
  have hL2dχ : MemLp (gradient χ) 2 (volume.restrict U) :=
    memLp_ball_of_bound hdχc.aestronglyMeasurable fun z _ =>
      (norm_le_euclideanNorm_l910 _).trans (hdχb z)
  have hL2D : ∀ τ : ℝ, 0 < τ → MemLp (D τ x) 2 (volume.restrict U) := fun τ hτ =>
    (memLp_gradY hE1 hΛ hG hm hY x hτ).restrict U
  -- the pieces at a fixed `τ > 0`
  set Q : ℝ → ℝ := fun τ => ∫ z, dot ((a z).mulVec (D τ x z))
    (χ z • (u z • Du z + u z • Du z) + (u z * u z) • gradient χ z) with hQdef
  set r₁ : ℝ → ℝ := fun τ => ∫ z, dot ((a z).mulVec (Du z)) ((u z * G τ x z) • gradient χ z)
    with hr₁
  set r₂ : ℝ → ℝ := fun τ => ∫ z, dot ((a z).mulVec (D τ x z)) ((u z * u z) • gradient χ z)
    with hr₂
  set E : ℝ → ℝ := fun τ => ∫ z, χ z * G τ x z * dot ((a z).mulVec (e + g z)) (e + g z)
    with hEdef
  have hEQ : ∀ τ : ℝ, 0 < τ → E τ = -(Q τ / 2) - r₁ τ + r₂ τ / 2 := by
    intro τ hτ
    have hGc := continuous_green_slice_cr hG hτ x
    have hT := corrector_cutoff_test a e hdiv hgloc hu hGc huw (hY τ hτ x) hDuloc
      (fun r _ => (memLp_gradY hE1 hΛ hG hm hY x hτ).restrict _) R hR
    have hY1 : MemLp (fun z => χ z • (u z • D τ x z + G τ x z • Du z) +
        (u z * G τ x z) • gradient χ z) 2 (volume.restrict U) :=
      (memLp_smul_ball_of_continuous hχc ((memLp_smul_ball_of_continuous hu (hL2D τ hτ)).add
        (memLp_smul_ball_of_continuous hGc hL2Du))).add
        (memLp_smul_ball_of_continuous (hu.mul hGc) hL2dχ)
    have hY2 : MemLp (fun z => χ z • (u z • Du z + u z • Du z) + (u z * u z) • gradient χ z) 2
        (volume.restrict U) :=
      (memLp_smul_ball_of_continuous hχc ((memLp_smul_ball_of_continuous hu hL2Du).add
        (memLp_smul_ball_of_continuous hu hL2Du))).add
        (memLp_smul_ball_of_continuous (hu.mul hu) hL2dχ)
    have i1 := integrable_dot_coeff_cutoff a hL2Du hY1 fun z hz => by
      simp [hχ0 z hz, hdχ0 z hz]
    have i2 := integrable_dot_coeff_cutoff a (hL2D τ hτ) hY2 fun z hz => by
      simp [hχ0 z hz, hdχ0 z hz]
    have i3 := integrable_dot_coeff_cutoff a hL2Du
      (memLp_smul_ball_of_continuous (hu.mul hGc) hL2dχ) fun z hz => by simp [hdχ0 z hz]
    have i4 := integrable_dot_coeff_cutoff a (hL2D τ hτ)
      (memLp_smul_ball_of_continuous (hu.mul hu) hL2dχ) fun z hz => by simp [hdχ0 z hz]
    have hpt : (fun z => χ z * G τ x z * dot ((a z).mulVec (e + g z)) (e + g z)) = fun z =>
        dot ((a z).mulVec (Du z)) (χ z • (u z • D τ x z + G τ x z • Du z) +
          (u z * G τ x z) • gradient χ z) -
        dot ((a z).mulVec (D τ x z)) (χ z • (u z • Du z + u z • Du z) +
          (u z * u z) • gradient χ z) / 2 -
        dot ((a z).mulVec (Du z)) ((u z * G τ x z) • gradient χ z) +
        dot ((a z).mulVec (D τ x z)) ((u z * u z) • gradient χ z) / 2 := by
      funext z
      exact energy_pointwise a z (Du z) (D τ x z) (gradient χ z) (χ z) (u z) (G τ x z)
    show (∫ z, χ z * G τ x z * dot ((a z).mulVec (e + g z)) (e + g z)) = _
    set T₁ : Vec d → ℝ := fun z => dot ((a z).mulVec (Du z)) (χ z • (u z • D τ x z +
      G τ x z • Du z) + (u z * G τ x z) • gradient χ z) with hT₁
    set T₂ : Vec d → ℝ := fun z => dot ((a z).mulVec (D τ x z)) (χ z • (u z • Du z +
      u z • Du z) + (u z * u z) • gradient χ z) with hT₂
    set T₃ : Vec d → ℝ := fun z => dot ((a z).mulVec (Du z)) ((u z * G τ x z) • gradient χ z)
      with hT₃
    set T₄ : Vec d → ℝ := fun z => dot ((a z).mulVec (D τ x z)) ((u z * u z) • gradient χ z)
      with hT₄
    have j1 : Integrable (fun z => T₁ z - T₂ z / 2) := i1.sub (i2.div_const 2)
    have j2 : Integrable (fun z => T₁ z - T₂ z / 2 - T₃ z) := j1.sub i3
    have j4 : Integrable (fun z => T₄ z / 2) := i4.div_const 2
    have j5 : Integrable (fun z => T₂ z / 2) := i2.div_const 2
    have hT0 : ∫ z, T₁ z = 0 := hT
    have i3' : Integrable T₃ := i3
    rw [hpt, integral_add j2 j4, integral_sub j1 i3', integral_sub i1 j5, integral_div,
      integral_div, hT0]
    ring
  -- the `∇χ` terms are bounded by `c₁ τ^{-1/2} + c₂`
  set f₁ : Vec d → ℝ := fun z => Λ * (|u z| * euclideanNorm (Du z) *
    euclideanNorm (gradient χ z)) with hf₁
  set f₂ : Vec d → ℝ := fun z => Λ * (|u z * u z| * euclideanNorm (gradient χ z)) with hf₂
  have hf₁m : AEStronglyMeasurable f₁ volume :=
    aestronglyMeasurable_const.mul (((continuous_abs.comp hu).aestronglyMeasurable.mul
      (euclideanNorm_continuous.comp_aestronglyMeasurable hDum)).mul
      (euclideanNorm_continuous.comp hdχc).aestronglyMeasurable)
  have hf₂c : Continuous f₂ := continuous_const.mul
    ((continuous_abs.comp (hu.mul hu)).mul (euclideanNorm_continuous.comp hdχc))
  have hn0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
  have hf₁0 : ∀ z, z ∉ U → f₁ z = 0 := fun z hz => by simp [hf₁, hdχ0 z hz, hn0]
  have hf₂0 : ∀ z, z ∉ U → f₂ z = 0 := fun z hz => by simp [hf₂, hdχ0 z hz, hn0]
  have hf₁n : ∀ z, euclideanNorm (z - x) < 1 → |f₁ z| ≤ 0 := fun z hz => by
    have h0 : gradient χ z = 0 := (cutoff_near hR hRx hz).2
    simp [hf₁, h0, hn0]
  have hf₂n : ∀ z, euclideanNorm (z - x) < 1 → |f₂ z| ≤ 0 := fun z hz => by
    have h0 : gradient χ z = 0 := (cutoff_near hR hRx hz).2
    simp [hf₂, h0, hn0]
  have hf₁i : Integrable f₁ := by
    have := QSH.isFiniteMeasure_restrict_ball (d := d) (3 * R)
    have hsq : IntegrableOn (fun z => Λ * (Ku * (32 / R)) * ((1 + euclideanSq (Du z)) / 2)) U :=
      (((integrable_const 1).add (integrable_euclideanSq_of_memLp_cr hL2Du)).div_const 2).const_mul
        _
    refine integrable_of_ball (hsq.mono' hf₁m.restrict (ae_restrict_of_forall_mem
      (measurableSet_ball 0 _) fun z hz => ?_)) hf₁0
    have hn := zero_le_euclideanNorm (Du z)
    have hq : euclideanNorm (Du z) ≤ (1 + euclideanSq (Du z)) / 2 := by
      rw [← sq_euclideanNorm]; nlinarith [sq_nonneg (euclideanNorm (Du z) - 1)]
    rw [Real.norm_eq_abs, hf₁, abs_of_nonneg (mul_nonneg hΛ0 (mul_nonneg (mul_nonneg
      (abs_nonneg _) hn) (zero_le_euclideanNorm _))), mul_assoc Λ]
    refine mul_le_mul_of_nonneg_left ?_ hΛ0
    calc |u z| * euclideanNorm (Du z) * euclideanNorm (gradient χ z)
        ≤ Ku * ((1 + euclideanSq (Du z)) / 2) * (32 / R) :=
          mul_le_mul (mul_le_mul (hKu' z hz) hq hn hKu0) (hdχb z) (zero_le_euclideanNorm _)
            (mul_nonneg hKu0 (div_nonneg (by linarith [zero_le_euclideanSq (Du z)]) zero_le_two))
      _ = Ku * (32 / R) * ((1 + euclideanSq (Du z)) / 2) := by ring
  have hf₂b : ∀ z, |f₂ z| ≤ Λ * (Ku ^ 2 * (32 / R)) := fun z => by
    by_cases hz : z ∈ U
    · have h1 : |u z * u z| ≤ Ku ^ 2 := by
        rw [abs_mul, sq]; exact mul_le_mul (hKu' z hz) (hKu' z hz) (abs_nonneg _) hKu0
      rw [hf₂, abs_of_nonneg (mul_nonneg hΛ0 (mul_nonneg (abs_nonneg _)
        (zero_le_euclideanNorm _)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 (hdχb z) (zero_le_euclideanNorm _)
        (sq_nonneg _)) hΛ0
    · rw [hf₂0 z hz, abs_zero]; positivity
  set J₁ : ℝ := ∫ z, Real.exp (-(α / (8 * s)) * euclideanSq (x - z)) * |f₁ z| with hJ₁
  set J₂ : ℝ := ∫ z, Real.exp (-(β / (2 * s)) * euclideanSq (x - z)) * f₂ z ^ 2 with hJ₂
  have hJ₁i : Integrable (fun z => Real.exp (-(α / (8 * s)) * euclideanSq (x - z)) * |f₁ z|) :=
    hf₁i.abs.mono' ((Real.continuous_exp.comp (continuous_const.mul (continuous_euclideanSq.comp
      (continuous_const.sub continuous_id)))).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable hf₁m))
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_abs, Real.abs_exp]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 (by
          have := zero_le_euclideanSq (x - z); have : 0 < α / (8 * s) := by positivity
          nlinarith)))
  have hJ₂i : Integrable (fun z => Real.exp (-(β / (2 * s)) * euclideanSq (x - z)) * f₂ z ^ 2) :=
    ((integrable_exp_neg_mul_euclideanSq_sub (c := β / (2 * s)) (by positivity) x).mul_const
      ((Λ * (Ku ^ 2 * (32 / R))) ^ 2)).mono'
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_euclideanSq.comp
        (continuous_const.sub continuous_id)))).mul (hf₂c.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf₂b z) 2)
  have hJ₁0 : 0 ≤ J₁ := integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hJ₂0 : 0 ≤ J₂ := integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  set c₂ : ℝ := CG * L₁ * J₁ + L₂ * J₂ / 4 with hc₂
  have hrb : ∀ τ : ℝ, 0 < τ → τ ≤ s →
      |-(r₁ τ) + r₂ τ / 2| ≤ C / 4 * τ ^ (-(1 / 2 : ℝ)) + c₂ := by
    intro τ hτ hτs
    have hGc := continuous_green_slice_cr hG hτ x
    obtain ⟨hgi, hgb⟩ := integral_abs_mul_green_le hGa hCG hα hτ hτs le_rfl x hGc hf₁m hf₁n hJ₁i
      le_rfl (hL₁ τ hτ hτs)
    obtain ⟨hdi, hdb⟩ := integral_abs_mul_gradY_le hβ hτ hτs hC.le hJ₂0 x
      hf₂c.aestronglyMeasurable ((hm.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable) hf₂n hJ₂i le_rfl
      (hD1 a G DxG D hG hm hY τ hτ x) (hL₂ τ hτ hτs)
    have h1 : |r₁ τ| ≤ CG * L₁ * J₁ := by
      refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun z => abs_nonneg _) hgi (Eventually.of_forall fun z => ?_)).trans
        (hgb.trans_eq (by ring)))
      calc |dot ((a z).mulVec (Du z)) ((u z * G τ x z) • gradient χ z)|
          ≤ Λ * (euclideanNorm (Du z) * euclideanNorm ((u z * G τ x z) • gradient χ z)) :=
            abs_dot_coeff_le hΛ0 a z _ _
        _ = |f₁ z| * |G τ x z| := by
            rw [euclideanNorm_const_smul, abs_mul, hf₁, abs_of_nonneg (mul_nonneg hΛ0
              (mul_nonneg (mul_nonneg (abs_nonneg _) (zero_le_euclideanNorm _))
              (zero_le_euclideanNorm _)))]
            ring
    have h2 : |r₂ τ| ≤ (C * τ ^ (-(1 / 2 : ℝ)) + L₂ * J₂) / 2 := by
      refine (abs_integral_le_integral_abs).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun z => abs_nonneg _) hdi (Eventually.of_forall fun z => ?_)).trans
        (hdb.trans_eq (by ring)))
      calc |dot ((a z).mulVec (D τ x z)) ((u z * u z) • gradient χ z)|
          ≤ Λ * (euclideanNorm (D τ x z) * euclideanNorm ((u z * u z) • gradient χ z)) :=
            abs_dot_coeff_le hΛ0 a z _ _
        _ = |f₂ z| * euclideanNorm (D τ x z) := by
            rw [euclideanNorm_const_smul, hf₂, abs_of_nonneg (mul_nonneg hΛ0
              (mul_nonneg (abs_nonneg _) (zero_le_euclideanNorm _)))]
            ring
    calc |-(r₁ τ) + r₂ τ / 2| ≤ |r₁ τ| + |r₂ τ| / 2 := by
          rw [abs_le]; constructor <;> cases abs_le.1 (le_refl |r₁ τ|) <;>
            linarith [abs_le.1 (le_refl |r₂ τ|), le_abs_self (r₁ τ), neg_abs_le (r₁ τ),
              le_abs_self (r₂ τ), neg_abs_le (r₂ τ)]
      _ ≤ _ := by rw [hc₂]; linarith
  -- `E` is measurable and nonnegative
  have hEm : AEStronglyMeasurable E (volume.restrict (Ioc 0 s)) := by
    have hGc2 : ContinuousOn (fun p : ℝ × Vec d => G p.1 x p.2) (Ioc 0 s ×ˢ univ) :=
      hG.continuousOn.comp (by fun_prop : Continuous fun p : ℝ × Vec d =>
        (p.1, x, p.2)).continuousOn fun p hp => ⟨hp.1.1, mem_univ _⟩
    have h1 := aestronglyMeasurable_prod_of_continuousOn measurableSet_Ioc hGc2
    have h2 : AEStronglyMeasurable (fun p : ℝ × Vec d => χ p.2)
        ((volume.restrict (Ioc 0 s)).prod volume) := (hχc.comp continuous_snd).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun p : ℝ × Vec d =>
        dot ((a p.2).mulVec (e + g p.2)) (e + g p.2)) ((volume.restrict (Ioc 0 s)).prod volume) :=
      (aestronglyMeasurable_dot_coeff a hDum hDum).comp_snd
    exact ((h2.mul h1).mul h3).integral_prod_right'
  have hE0 : ∀ τ : ℝ, 0 < τ → 0 ≤ E τ := fun τ hτ => integral_nonneg fun z => by
    have h1 := (a.elliptic z (e + g z)).1
    rw [dot_comm'] at h1
    exact mul_nonneg (mul_nonneg (cutoff_nonneg_cr R hR z) (hG.nonneg τ hτ x z))
      ((zero_le_euclideanSq _).trans h1)
  -- `0 ≤ ∫ P(τ) χ u² ≤ U²`
  have hχu : ∀ z, 0 ≤ χ z * (u z * u z) ∧ χ z * (u z * u z) ≤ Ku ^ 2 := fun z => by
    have h0 := cutoff_nonneg_cr R hR z
    have h1 := cutoff_le_one_cr R hR z
    refine ⟨mul_nonneg h0 (mul_self_nonneg _), ?_⟩
    by_cases hz : z ∈ U
    · have h2 : u z * u z ≤ Ku ^ 2 := by
        rw [← abs_mul_abs_self, sq]
        exact mul_le_mul (hKu' z hz) (hKu' z hz) (abs_nonneg _) hKu0
      calc χ z * (u z * u z) ≤ 1 * Ku ^ 2 := mul_le_mul h1 h2 (mul_self_nonneg _) zero_le_one
        _ = Ku ^ 2 := one_mul _
    · rw [hχ0 z hz, zero_mul]; positivity
  have hPu : ∀ τ : ℝ, 0 < τ → 0 ≤ ∫ z, G τ x z * (χ z * (u z * u z)) ∧
      ∫ z, G τ x z * (χ z * (u z * u z)) ≤ Ku ^ 2 := fun τ hτ => by
    have hGc := continuous_green_slice_cr hG hτ x
    have hl := hG.mass_snd τ hτ x
    have hGi : Integrable (G τ x) := by
      refine ⟨hGc.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      simp_rw [← ofReal_norm, Real.norm_eq_abs]
      rw [hl]
      exact ENNReal.one_lt_top
    have h1 : ∫ z, G τ x z = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => hG.nonneg τ hτ x z)
        hGc.aestronglyMeasurable]
      have : (fun z => ENNReal.ofReal (G τ x z)) = fun z => ENNReal.ofReal |G τ x z| :=
        funext fun z => by rw [abs_of_nonneg (hG.nonneg τ hτ x z)]
      rw [this, hl, ENNReal.toReal_one]
    have hint : Integrable (fun z => G τ x z * (χ z * (u z * u z))) :=
      (hGi.mul_const (Ku ^ 2)).mono' (hGc.mul (hχc.mul (hu.mul hu))).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG.nonneg τ hτ x z) (hχu z).1)]
          exact mul_le_mul_of_nonneg_left (hχu z).2 (hG.nonneg τ hτ x z))
    refine ⟨integral_nonneg fun z => mul_nonneg (hG.nonneg τ hτ x z) (hχu z).1, ?_⟩
    calc ∫ z, G τ x z * (χ z * (u z * u z)) ≤ ∫ z, G τ x z * Ku ^ 2 :=
          integral_mono hint (hGi.mul_const _) fun z =>
            mul_le_mul_of_nonneg_left (hχu z).2 (hG.nonneg τ hτ x z)
      _ = Ku ^ 2 := by rw [integral_mul_const, h1, one_mul]
  -- the cutoff identity for `ψ = u²`
  have hw2 : HasWeakGradient univ (fun z => u z * u z) (fun z => u z • Du z + u z • Du z) :=
    HasWeakGradient.mul_of_bounded isOpen_univ huw huw (ae_bound_of_continuous hu)
      (ae_bound_of_continuous hu)
  have hloc2 : ∀ r : ℝ, 0 < r → MemLp (fun z => u z * u z) 2 (volume.restrict (ball 0 r)) ∧
      MemLp (fun z => u z • Du z + u z • Du z) 2 (volume.restrict (ball 0 r)) := fun r hr =>
    ⟨memLp_two_ball_of_continuous (hu.mul hu) r, (memLp_smul_ball_of_continuous hu
      (hDuloc r hr)).add (memLp_smul_ball_of_continuous hu (hDuloc r hr))⟩
  have hrp : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) (Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  set I₀ : ℝ := ∫ τ in Ioc 0 s, τ ^ (-(1 / 2 : ℝ)) with hI₀
  have hc₂0 : 0 ≤ c₂ := add_nonneg (mul_nonneg (mul_nonneg hCG hL₁0) hJ₁0)
    (div_nonneg (mul_nonneg hL₂0 hJ₂0) (by norm_num))
  have hstep : ∀ τ₁ : ℝ, 0 < τ₁ → τ₁ < s → IntegrableOn E (Ioc τ₁ s) ∧
      ∫ τ in Ioc τ₁ s, E τ ≤ Ku ^ 2 / 2 + C / 4 * I₀ + c₂ * s := by
    intro τ₁ hτ₁ hτ₁s
    obtain ⟨hQi, hQe⟩ := cutoff_identity_general a hG hw2 hloc2 x hτ₁ hτ₁s hR
    have hQi' : IntegrableOn Q (Ioc τ₁ s) := hQi
    have hQe' : (∫ z, G s x z * (χ z * (u z * u z))) - ∫ z, G τ₁ x z * (χ z * (u z * u z)) =
        -∫ τ in Ioc τ₁ s, Q τ := hQe
    have hsub : Ioc τ₁ s ⊆ Ioc 0 s := Ioc_subset_Ioc_left hτ₁.le
    have hrp' : IntegrableOn (fun τ : ℝ => τ ^ (-(1 / 2 : ℝ))) (Ioc τ₁ s) := hrp.mono_set hsub
    have hEpt : ∀ τ ∈ Ioc τ₁ s, E τ ≤ -(Q τ / 2) + (C / 4 * τ ^ (-(1 / 2 : ℝ)) + c₂) ∧
        |E τ| ≤ |Q τ| / 2 + (C / 4 * τ ^ (-(1 / 2 : ℝ)) + c₂) := fun τ hτ => by
      have hτ0 : 0 < τ := hτ₁.trans hτ.1
      have h1 := hEQ τ hτ0
      have h2 := abs_le.1 (hrb τ hτ0 hτ.2)
      refine ⟨by linarith [h2.2], abs_le.2 ⟨?_, ?_⟩⟩ <;>
        linarith [h2.1, h2.2, le_abs_self (Q τ), neg_abs_le (Q τ)]
    have hc : IntegrableOn (fun τ : ℝ => C / 4 * τ ^ (-(1 / 2 : ℝ)) + c₂) (Ioc τ₁ s) :=
      (hrp'.const_mul _).add (integrableOn_const (by simp))
    have hEi : IntegrableOn E (Ioc τ₁ s) :=
      ((hQi'.abs.div_const 2).add hc).mono' (hEm.mono_measure (Measure.restrict_mono hsub le_rfl))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => by
          rw [Real.norm_eq_abs]; exact (hEpt τ hτ).2)
    refine ⟨hEi, ?_⟩
    have hn : IntegrableOn (fun τ => -(Q τ / 2)) (Ioc τ₁ s) := (hQi'.div_const 2).neg
    have hAi := hn.add hc
    have hc' : ∫ τ in Ioc τ₁ s, (C / 4 * τ ^ (-(1 / 2 : ℝ)) + c₂) =
        C / 4 * (∫ τ in Ioc τ₁ s, τ ^ (-(1 / 2 : ℝ))) + (s - τ₁) * c₂ := by
      rw [integral_add (hrp'.const_mul _) (integrableOn_const (by simp)), integral_const_mul,
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hτ₁s.le]
    have hmono : ∫ τ in Ioc τ₁ s, τ ^ (-(1 / 2 : ℝ)) ≤ I₀ :=
      setIntegral_mono_set hrp (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ =>
        Real.rpow_nonneg hτ.1.le _) hsub.eventuallyLE
    obtain ⟨h0s, hKs⟩ := hPu s hs
    obtain ⟨h01, -⟩ := hPu τ₁ hτ₁
    calc ∫ τ in Ioc τ₁ s, E τ
        ≤ ∫ τ in Ioc τ₁ s, (-(Q τ / 2) + (C / 4 * τ ^ (-(1 / 2 : ℝ)) + c₂)) :=
          setIntegral_mono_on hEi hAi measurableSet_Ioc fun τ hτ => (hEpt τ hτ).1
      _ = -((∫ τ in Ioc τ₁ s, Q τ) / 2) +
            (C / 4 * (∫ τ in Ioc τ₁ s, τ ^ (-(1 / 2 : ℝ))) + (s - τ₁) * c₂) := by
          rw [integral_add hn hc, integral_neg, integral_div, hc']
      _ ≤ Ku ^ 2 / 2 + C / 4 * I₀ + c₂ * s := by
          have hC4 : 0 ≤ C / 4 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hmono hC4, mul_nonneg hc₂0 hτ₁.le]
  -- monotone convergence as `τ₁ ↓ 0`
  have hpos : ∀ n : ℕ, 0 < s / ((n + 2 : ℕ) : ℝ) := fun n => div_pos hs (by positivity)
  have hlt : ∀ n : ℕ, s / ((n + 2 : ℕ) : ℝ) < s := fun n =>
    div_lt_self hs (by norm_cast; omega)
  have ha : Tendsto (fun n : ℕ => s / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat s).comp (tendsto_add_atTop_nat 2)
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (l := atTop)
    (a := fun n : ℕ => s / ((n + 2 : ℕ) : ℝ)) (b := fun _ => s)
    (I := Ku ^ 2 / 2 + C / 4 * I₀ + c₂ * s) (fun n => (hstep _ (hpos n) (hlt n)).1) ha
    tendsto_const_nhds (Eventually.of_forall fun n => ?_)
  calc ∫ τ in Ioc (s / ((n + 2 : ℕ) : ℝ)) s, ‖E τ‖ = ∫ τ in Ioc (s / ((n + 2 : ℕ) : ℝ)) s, E τ :=
        setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hE0 τ ((hpos n).trans hτ.1))]
    _ ≤ _ := (hstep _ (hpos n) (hlt n)).2

end Duhamel

end QSH
