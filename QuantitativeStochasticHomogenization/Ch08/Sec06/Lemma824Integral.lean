import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma824Bound

/-!
# Section 8.6, Lemma 8.24: the bound (8.84)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 8.24, the bound (8.84) (AKM.txt 20925-20957):

`‖(|F(t, ·, y)| + t^{1/2}|f(t, ·, y)|) exp(α|· − y|²/(4t))‖²_{L²(ℝ^d)} ⩽ C t^{-d/2-1-θ}`

for `t ≥ X²`. The print obtains it from the pointwise bound of the integrand
(`greenExpansion_weighted_sq_le`) and "the last three displays": the `L²` bounds of `S̃`, `φ̃`
and `∂ₜ(φ_{e_k} ∗ Φ(t, ·))(y)` against the Gaussian weight (the file `CorrectorHeatAverage.lean`).
Here:

* `rpow_mul_exp_eq_euclideanHeatKernel`: the weight
  `t^{-d} exp(−β|z|²/(4t)) = (4π/β)^{d/2} t^{-d/2} Φ(t/β, z)` (Filled gap: the print integrates the
  weight directly);
* `greenExpansion_rhs_le`: the algebra collecting the terms of the pointwise bound, with
  `φ̃ = (φ − (φ)_{B_{√t}(y)}) + ((φ)_{B_{√t}(y)} − φ ∗ Φ(t, ·)(y))`;
* `aestronglyMeasurable_greenExpansion_weighted`: the integrand is measurable;
* `lemma_8_24_bound`: the bound (8.84), with the constant chosen before `a` and `ā`.
-/

open MeasureTheory Set Filter
open scoped Matrix ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The weight as a heat kernel -/

/-- `t^{-d} exp(−β|z|²/(4t)) = (4π/β)^{d/2} t^{-d/2} Φ(t/β, z)`. -/
theorem rpow_mul_exp_eq_euclideanHeatKernel {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) (z : Vec d) :
    t ^ (-(d : ℝ)) * Real.exp (-(β * euclideanSq z) / (4 * t)) =
      (4 * Real.pi / β) ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * euclideanHeatKernel (t / β) z := by
  unfold euclideanHeatKernel
  have h0 : (0 : ℝ) < 4 * Real.pi / β := by positivity
  have h1 : (4 * Real.pi * (t / β)) ^ (-(d : ℝ) / 2) =
      (4 * Real.pi / β) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) := by
    rw [show 4 * Real.pi * (t / β) = (4 * Real.pi / β) * t by ring, Real.mul_rpow h0.le ht.le]
  have h2 : (4 * Real.pi / β) ^ ((d : ℝ) / 2) * (4 * Real.pi / β) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add h0, show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  have h3 : t ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) = t ^ (-(d : ℝ)) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have h4 : -euclideanSq z / (4 * (t / β)) = -(β * euclideanSq z) / (4 * t) := by
    field_simp
  rw [h1, h4, ← h3]
  calc t ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * Real.exp (-(β * euclideanSq z) / (4 * t))
      = ((4 * Real.pi / β) ^ ((d : ℝ) / 2) * (4 * Real.pi / β) ^ (-(d : ℝ) / 2)) *
          (t ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) *
            Real.exp (-(β * euclideanSq z) / (4 * t)) := by
        rw [h2, one_mul]
    _ = _ := by ring

/-! ## Collecting the terms of the pointwise bound -/

/-- The algebra of the right side of `greenExpansion_weighted_sq_le`: with `p_k = u_k + e_k`,
`p_k² ≤ 2u_k² + 2e_k²` and the constant
`B = 4n²(1 + L²) + 8n⁴(1 + L²) + 8n⁵L² + 4n`. -/
theorem greenExpansion_rhs_le {n : ℕ} {W t L : ℝ} (ht : 0 < t) (hW : 0 ≤ W)
    (v : Fin n → Fin n → Fin n → ℝ) (p u e r : Fin n → ℝ) (hp : ∀ k, p k = u k + e k) :
    4 * (n : ℝ) ^ 2 * (1 + L ^ 2) * (W / t ^ 2) * ∑ i, ∑ j, ∑ k, (v i j k ^ 2 + p k ^ 2) +
        4 * n * ∑ k, (W * r k ^ 2 + (n : ℝ) ^ 4 * L ^ 2 * (W / t ^ 2) * p k ^ 2) ≤
      (4 * (n : ℝ) ^ 2 * (1 + L ^ 2) + 8 * (n : ℝ) ^ 4 * (1 + L ^ 2) + 8 * (n : ℝ) ^ 5 * L ^ 2 +
          4 * n) * (W / t ^ 2) *
        (∑ i, ∑ j, ∑ k, v i j k ^ 2 + ∑ k, u k ^ 2 + ∑ k, (e k ^ 2 + t ^ 2 * r k ^ 2)) := by
  have hw : 0 ≤ W / t ^ 2 := by positivity
  have hWw : W = W / t ^ 2 * t ^ 2 := by field_simp
  have h3 : ∑ i : Fin n, ∑ j : Fin n, ∑ k, (v i j k ^ 2 + p k ^ 2) =
      ∑ i, ∑ j, ∑ k, v i j k ^ 2 + (n : ℝ) ^ 2 * ∑ k, p k ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h1 : ∑ k, (W * r k ^ 2 + (n : ℝ) ^ 4 * L ^ 2 * (W / t ^ 2) * p k ^ 2) =
      W * ∑ k, r k ^ 2 + (n : ℝ) ^ 4 * L ^ 2 * (W / t ^ 2) * ∑ k, p k ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : ∑ k, (e k ^ 2 + t ^ 2 * r k ^ 2) = ∑ k, e k ^ 2 + t ^ 2 * ∑ k, r k ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hΦ : ∑ k, p k ^ 2 ≤ 2 * ∑ k, u k ^ 2 + 2 * ∑ k, e k ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => by rw [hp k]; nlinarith [sq_nonneg (u k - e k)]
  have hP : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, v i j k ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
      sq_nonneg _
  have hU : 0 ≤ ∑ k, u k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hE : 0 ≤ ∑ k, e k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hH : 0 ≤ t ^ 2 * ∑ k, r k ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  rw [h3, h1, h2]
  set w := W / t ^ 2
  set P := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, v i j k ^ 2
  set U := ∑ k, u k ^ 2
  set E := ∑ k, e k ^ 2
  set Φ2 := ∑ k, p k ^ 2
  set H := ∑ k, r k ^ 2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc2 : 0 ≤ 4 * (n : ℝ) ^ 4 * (1 + L ^ 2) + 4 * (n : ℝ) ^ 5 * L ^ 2 := by positivity
  have hX1 : 0 ≤ 8 * (n : ℝ) ^ 4 * (1 + L ^ 2) + 8 * (n : ℝ) ^ 5 * L ^ 2 + 4 * n := by positivity
  have hX2 : 0 ≤ 4 * (n : ℝ) ^ 2 * (1 + L ^ 2) + 4 * n := by positivity
  have hX3 : 0 ≤ 4 * (n : ℝ) ^ 2 * (1 + L ^ 2) + 8 * (n : ℝ) ^ 4 * (1 + L ^ 2) +
      8 * (n : ℝ) ^ 5 * L ^ 2 := by positivity
  have key : 4 * (n : ℝ) ^ 2 * (1 + L ^ 2) * P +
      (4 * (n : ℝ) ^ 4 * (1 + L ^ 2) + 4 * (n : ℝ) ^ 5 * L ^ 2) * Φ2 + 4 * n * (t ^ 2 * H) ≤
      (4 * (n : ℝ) ^ 2 * (1 + L ^ 2) + 8 * (n : ℝ) ^ 4 * (1 + L ^ 2) + 8 * (n : ℝ) ^ 5 * L ^ 2 +
          4 * n) * (P + U + (E + t ^ 2 * H)) := by
    have := mul_le_mul_of_nonneg_left hΦ hc2
    nlinarith [mul_nonneg hX1 hP, mul_nonneg hX2 hU, mul_nonneg hX2 hE, mul_nonneg hX3 hH]
  calc 4 * (n : ℝ) ^ 2 * (1 + L ^ 2) * w * (P + (n : ℝ) ^ 2 * Φ2) +
        4 * n * (W * H + (n : ℝ) ^ 4 * L ^ 2 * w * Φ2)
      = w * (4 * (n : ℝ) ^ 2 * (1 + L ^ 2) * P +
          (4 * (n : ℝ) ^ 4 * (1 + L ^ 2) + 4 * (n : ℝ) ^ 5 * L ^ 2) * Φ2 +
            4 * n * (t ^ 2 * H)) := by
        rw [hWw]
        ring
    _ ≤ w * ((4 * (n : ℝ) ^ 2 * (1 + L ^ 2) + 8 * (n : ℝ) ^ 4 * (1 + L ^ 2) +
          8 * (n : ℝ) ^ 5 * L ^ 2 + 4 * n) * (P + U + (E + t ^ 2 * H))) :=
        mul_le_mul_of_nonneg_left key hw
    _ = _ := by ring

/-! ## Measure-theoretic facts -/

/-- `‖f‖²_{L²} = ∫ f²` for `f ∈ L²`. -/
private theorem eLpNorm_two_sq_eq_ofReal_integral_g7 {f : Vec d → ℝ} (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2) := by
  rw [hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ≥0∞).toReal :=
    integral_nonneg fun x => by positivity
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg h0 _), ← Real.rpow_natCast,
    ← Real.rpow_mul h0, ENNReal.toReal_ofNat]
  norm_num

/-- `∫ ∑_{i,j,k} f_{ijk} = ∑_{i,j,k} ∫ f_{ijk}`. -/
private theorem integral_sum_sum_sum_g7 {f : Fin d → Fin d → Fin d → Vec d → ℝ}
    (hf : ∀ i j k, Integrable (f i j k)) :
    ∫ x, ∑ i, ∑ j, ∑ k, f i j k x = ∑ i, ∑ j, ∑ k, ∫ x, f i j k x := by
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hf i j k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hf i j k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hf i j k]

/-- **The integrand of (8.84) is measurable**, for measurable correctors and coefficients. -/
theorem aestronglyMeasurable_greenExpansion_weighted {Λ : ℝ} (a : CoefficientField d Λ)
    {aBar : Mat d} (hsymm : aBar.transpose = aBar) {φ : Vec d → Vec d → ℝ}
    {S : Vec d → Vec d → Mat d} {y : Vec d}
    (hφs : ∀ k : Fin d, ∀ s : ℝ, 0 < s → HasHeatAverage (φ (unitVector k)) s y)
    (hφ : ∀ k, AEStronglyMeasurable (φ (unitVector k)) volume)
    (hS : ∀ k i j, AEStronglyMeasurable (fun z => S (unitVector k) z i j) volume) (α : ℝ)
    {t : ℝ} (ht : 0 < t) :
    AEStronglyMeasurable (fun x => (euclideanNorm (greenExpansionFlux a aBar φ S t x y) +
        Real.sqrt t * |greenExpansionSource aBar φ t x y|) *
          Real.exp (α * euclideanSq (x - y) / (4 * t))) volume := by
  have hP : ContDiff ℝ (⊤ : ℕ∞) (homogenizedHeatKernel aBar t) :=
    (contDiff_homogenizedHeatKernel aBar t).of_le le_top
  have hsub : Continuous fun x : Vec d => x - y := continuous_id.sub continuous_const
  have hc1 : ∀ k, Continuous fun x =>
      coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y) :=
    fun k => (contDiff_coordinateDerivative_top hP k).continuous.comp hsub
  have hc2 : ∀ j k, Continuous fun x =>
      coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel aBar t)) (x - y) :=
    fun j k => (contDiff_coordinateDerivative_top (contDiff_coordinateDerivative_top hP k)
      j).continuous.comp hsub
  have hc3 : ∀ k, Continuous fun x => homogenizedSlopeTimeDeriv aBar t (x - y) k := fun k =>
    (continuousOn_homogenizedSlopeTimeDeriv_joint aBar y k).comp_continuous
      (continuous_id.prodMk continuous_const) fun _ => ht
  have hF : ∀ i, AEStronglyMeasurable (fun x => greenExpansionFlux a aBar φ S t x y i) volume := by
    intro i
    simp only [greenExpansionFlux]
    refine Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun k _ => ?_
    exact (hc2 j k).aestronglyMeasurable.mul (((hS k i j).sub aestronglyMeasurable_const).sub
      ((a.locally_integrable i j).aestronglyMeasurable.mul ((hφ k).sub aestronglyMeasurable_const)))
  have hN : AEStronglyMeasurable
      (fun x => euclideanNorm (greenExpansionFlux a aBar φ S t x y)) volume := by
    simp only [euclideanNorm, euclideanSq, dot]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hF i).mul (hF i))
  have hf : AEStronglyMeasurable (fun x => greenExpansionSource aBar φ t x y) volume := by
    have he : (fun x => greenExpansionSource aBar φ t x y) =
        fun x => greenSourceExplicit aBar φ t x y :=
      funext fun x => greenExpansionSource_eq hsymm hφs ht x
    rw [he]
    simp only [greenSourceExplicit]
    exact Finset.aestronglyMeasurable_fun_sum _ fun k _ =>
      (aestronglyMeasurable_const.mul (hc1 k).aestronglyMeasurable).add
        (((hφ k).sub aestronglyMeasurable_const).mul (hc3 k).aestronglyMeasurable)
  have hE : Continuous fun x : Vec d => Real.exp (α * euclideanSq (x - y) / (4 * t)) := by
    simp only [euclideanSq, dot]
    fun_prop
  exact (hN.add (aestronglyMeasurable_const.mul
    (continuous_abs.comp_aestronglyMeasurable hf))).mul hE.aestronglyMeasurable

/-! ## The bound (8.84) -/

/-- **Lemma 8.24, the bound (8.84)** (AKM.txt 20925-20957): for `d ≥ 2`, `θ ∈ (0, 1]`,
`α ∈ [0, Λ⁻¹)` and `K` there is `C` such that for every coefficient field `a`, symmetric `ā` with
`|ξ|² ≤ ξ·āξ ≤ Λ|ξ|²`, correctors `φ`, `S` satisfying (3.85) and (6.8) at `y` above the scale
`X ≥ 1`, and `t ≥ X²`: the heat averages `(φ_{e_k} ∗ Φ(t, ·))(y)` exist, the integrand is in
`L²(ℝ^d)` and
`‖(|F(t, ·, y)| + t^{1/2}|f(t, ·, y)|) exp(α|· − y|²/(4t))‖²_{L²} ⩽ C t^{-d/2-1-θ}`.

The print: "the last three displays yield (8.84)". Filled gap: the integration of the pointwise
bound `greenExpansion_weighted_sq_le` against the Gaussian weight, written as a heat kernel. -/
theorem lemma_8_24_bound {Λ θ α : ℝ} (hd : 2 ≤ d) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hα0 : 0 ≤ α)
    (hαΛ : α < Λ⁻¹) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
        dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (φ : Vec d → Vec d → ℝ) (S : Vec d → Vec d → Mat d) (y : Vec d) (X : ℝ), 1 ≤ X →
      CorrectorL2Above φ y X θ K → FluxCorrectorL2Above S y X θ K →
      ∀ t : ℝ, X ^ 2 ≤ t →
        (∀ k : Fin d, HasHeatAverage (φ (unitVector k)) t y) ∧
        MemLp (fun x => (euclideanNorm (greenExpansionFlux a aBar φ S t x y) +
            Real.sqrt t * |greenExpansionSource aBar φ t x y|) *
              Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ∧
        eLpNorm (fun x => (euclideanNorm (greenExpansionFlux a aBar φ S t x y) +
            Real.sqrt t * |greenExpansionSource aBar φ t x y|) *
              Real.exp (α * euclideanSq (x - y) / (4 * t))) 2 volume ^ 2 ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 - θ)) := by
  have hd1 : 1 ≤ d := by omega
  have hΛi : 0 < Λ⁻¹ := lt_of_le_of_lt hα0 hαΛ
  have hΛ : 0 < Λ := inv_pos.mp hΛi
  have hβ : 0 < Λ⁻¹ - α := by linarith
  obtain ⟨C₀, hC₀, hG⟩ := homogenizedKernelWeightedBound (d := d) (⟨hα0, hαΛ⟩ : α ∈ Ico 0 Λ⁻¹)
  obtain ⟨C₁, hC₁, hI⟩ := exists_integral_heatKernel_mul_sq_sub_ballAverage_le hd1 hβ
  obtain ⟨C₂, hC₂, hH⟩ := exists_heatAverage_sub_ballAverage_sq_le (d := d) hd1
  obtain ⟨C₃, hC₃, hD⟩ := exists_heatAverageTimeDeriv_sq_le (d := d) hd1
  have hcW : 0 ≤ (4 * Real.pi / (Λ⁻¹ - α)) ^ ((d : ℝ) / 2) :=
    Real.rpow_nonneg (div_pos (by positivity) hβ).le _
  set cW := (4 * Real.pi / (Λ⁻¹ - α)) ^ ((d : ℝ) / 2) with hcWdef
  set B : ℝ := 4 * (d : ℝ) ^ 2 * (1 + Λ ^ 2) + 8 * (d : ℝ) ^ 4 * (1 + Λ ^ 2) +
    8 * (d : ℝ) ^ 5 * Λ ^ 2 + 4 * d with hB
  set D : ℝ := (d : ℝ) ^ 3 * C₁ + d * C₁ + d * (C₂ + C₃) with hDdef
  have hB0 : 0 ≤ B := by positivity
  have hD0 : 0 ≤ D := by positivity
  refine ⟨B * C₀ * cW * D * K ^ 2 + 1, by positivity, ?_⟩
  intro a aBar hsymm hAb φ S y X hX hφ hS t hXt
  have hX0 : 0 < X := by linarith
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hXt
  have hXs : X ≤ Real.sqrt t := (le_abs_self X).trans (Real.abs_le_sqrt hXt)
  have hK : 0 ≤ K := (hφ.l2OscillationAbove ⟨0, by omega⟩).nonneg hX0
  have hφs : ∀ k : Fin d, ∀ s : ℝ, 0 < s → HasHeatAverage (φ (unitVector k)) s y :=
    fun k s hs => hasHeatAverage_of_l2OscillationAbove hd1 hθ0 hθ1 hK hX0
      (hφ.l2OscillationAbove k) hs
  refine ⟨fun k => hφs k t ht, ?_⟩
  have hsq0 : ∀ v : Vec d, 0 ≤ euclideanSq v := fun v => by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have haBar : ∀ i j, |aBar i j| ≤ Λ := abs_apply_le_of_dot_le hsymm hΛ.le
    (fun v => (hsq0 v).trans (hAb v).1) (fun v => (hAb v).2)
  have hdet : IsUnit aBar.det := by
    obtain ⟨Q, lam, -, hlam, hdet', -⟩ := exists_inverse_eigenframe hsymm hAb
    exact isUnit_iff_ne_zero.2 (lt_of_lt_of_le one_pos (one_le_det_of_frame hlam hdet')).ne'
  -- the measurability of the integrand
  have hGm := aestronglyMeasurable_greenExpansion_weighted a hsymm hφs
    (fun k => (hφ.l2OscillationAbove k).aestronglyMeasurable)
    (fun k i j => (hS.l2OscillationAbove k i j).aestronglyMeasurable) α ht (y := y) (S := S)
  -- the Gaussian bounds of the corrector terms
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hIS : ∀ k i j : Fin d,
      Integrable (fun w => euclideanHeatKernel (t / (Λ⁻¹ - α)) (w - y) *
        (S (unitVector k) w i j - ⨍ z in ball y (Real.sqrt t), S (unitVector k) z i j) ^ 2) ∧
      ∫ w, euclideanHeatKernel (t / (Λ⁻¹ - α)) (w - y) *
        (S (unitVector k) w i j - ⨍ z in ball y (Real.sqrt t), S (unitVector k) z i j) ^ 2 ≤
        C₁ * (K * Real.sqrt t ^ (1 - θ)) ^ 2 := by
    intro k i j
    have h := hI (fun z => S (unitVector k) z i j) y X θ K (Real.sqrt t) hθ0 hθ1 hK hX0 hXs
      (hS.l2OscillationAbove k i j)
    rw [hsq] at h
    exact h
  have hIφ : ∀ k : Fin d,
      Integrable (fun w => euclideanHeatKernel (t / (Λ⁻¹ - α)) (w - y) *
        (φ (unitVector k) w - ⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) ^ 2) ∧
      ∫ w, euclideanHeatKernel (t / (Λ⁻¹ - α)) (w - y) *
        (φ (unitVector k) w - ⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) ^ 2 ≤
        C₁ * (K * Real.sqrt t ^ (1 - θ)) ^ 2 := by
    intro k
    have h := hI (φ (unitVector k)) y X θ K (Real.sqrt t) hθ0 hθ1 hK hX0 hXs
      (hφ.l2OscillationAbove k)
    rw [hsq] at h
    exact h
  have hHk : ∀ k : Fin d, ((⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) -
      heatKernelConvolution t (φ (unitVector k)) y) ^ 2 ≤ C₂ * (K * Real.sqrt t ^ (1 - θ)) ^ 2 :=
    fun k => by
      calc _ = (heatKernelConvolution t (φ (unitVector k)) y -
            ⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) ^ 2 := by ring
        _ ≤ _ := hH _ y X θ K t hθ0 hθ1 hK hX0 hXt (hφ.l2OscillationAbove k)
  have hDk : ∀ k : Fin d, t ^ 2 * heatAverageTimeDeriv (φ (unitVector k)) t y ^ 2 ≤
      C₃ * (K * Real.sqrt t ^ (1 - θ)) ^ 2 :=
    fun k => hD _ y X θ K t hθ0 hθ1 hK hX0 hXt (hφ.l2OscillationAbove k)
  -- the dominating function
  set Φb : Vec d → ℝ := fun x => euclideanHeatKernel (t / (Λ⁻¹ - α)) (x - y) with hΦb
  have hΦb0 : ∀ x, 0 ≤ Φb x := fun x => (euclideanHeatKernel_pos' (by positivity) _).le
  have hΦbi : Integrable Φb := (integrable_euclideanHeatKernel (by positivity)).comp_sub_right y
  have hΦb1 : ∫ x, Φb x = 1 := integral_euclideanHeatKernel_sub_right (by positivity) y
  set Q : ℝ := ∑ k : Fin d, (((⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) -
      heatKernelConvolution t (φ (unitVector k)) y) ^ 2 +
        t ^ 2 * heatAverageTimeDeriv (φ (unitVector k)) t y ^ 2) with hQ
  set κ : ℝ := B * C₀ * cW * t ^ (-(d : ℝ) / 2) / t ^ 2 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set T : Vec d → ℝ := fun x => κ * (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, Φb x *
      (S (unitVector k) x i j - ⨍ z in ball y (Real.sqrt t), S (unitVector k) z i j) ^ 2 +
    ∑ k : Fin d, Φb x * (φ (unitVector k) x - ⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) ^ 2
      + Q * Φb x) with hT
  -- the pointwise bound
  have hpt : ∀ x, ((euclideanNorm (greenExpansionFlux a aBar φ S t x y) +
      Real.sqrt t * |greenExpansionSource aBar φ t x y|) *
        Real.exp (α * euclideanSq (x - y) / (4 * t))) ^ 2 ≤ T x := by
    intro x
    have h0 := greenExpansion_weighted_sq_le (a := a) (S := S) hsymm hdet haBar
      (fun x i j => abs_coefficient_entry_le a x i j) hφs ht x
      (fun i j k => hG aBar hsymm hAb t ht (x - y) i j k)
    have hW0 : 0 ≤ C₀ * t ^ (-(d : ℝ)) *
        Real.exp (-((Λ⁻¹ - α) * euclideanSq (x - y)) / (4 * t)) := by positivity
    refine h0.trans ((greenExpansion_rhs_le ht hW0
      (fun i j k => S (unitVector k) x i j - ⨍ z in ball y (Real.sqrt t), S (unitVector k) z i j)
      (fun k => φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y)
      (fun k => φ (unitVector k) x - ⨍ z in ball y (Real.sqrt t), φ (unitVector k) z)
      (fun k => (⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) -
        heatKernelConvolution t (φ (unitVector k)) y)
      (fun k => heatAverageTimeDeriv (φ (unitVector k)) t y) (fun k => by ring)).trans
        (le_of_eq ?_))
    have hw : C₀ * t ^ (-(d : ℝ)) * Real.exp (-((Λ⁻¹ - α) * euclideanSq (x - y)) / (4 * t)) =
        C₀ * cW * t ^ (-(d : ℝ) / 2) * Φb x := by
      rw [mul_assoc, rpow_mul_exp_eq_euclideanHeatKernel hβ ht]
      ring
    have e1 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, Φb x *
        (S (unitVector k) x i j - ⨍ z in ball y (Real.sqrt t), S (unitVector k) z i j) ^ 2 =
        Φb x * ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (S (unitVector k) x i j - ⨍ z in ball y (Real.sqrt t), S (unitVector k) z i j) ^ 2 := by
      simp only [Finset.mul_sum]
    have e2 : ∑ k : Fin d, Φb x *
        (φ (unitVector k) x - ⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) ^ 2 =
        Φb x * ∑ k : Fin d,
          (φ (unitVector k) x - ⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) ^ 2 := by
      rw [Finset.mul_sum]
    simp only [hT]
    rw [e1, e2, hw, hκ, hQ]
    ring
  -- the integral of the dominating function
  have i1 : Integrable fun x => ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, Φb x *
      (S (unitVector k) x i j - ⨍ z in ball y (Real.sqrt t), S (unitVector k) z i j) ^ 2 :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (hIS k i j).1
  have i2 : Integrable fun x => ∑ k : Fin d, Φb x *
      (φ (unitVector k) x - ⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) ^ 2 :=
    integrable_finsetSum _ fun k _ => (hIφ k).1
  have i3 : Integrable fun x => Q * Φb x := hΦbi.const_mul Q
  have i12 : Integrable fun x => (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, Φb x *
      (S (unitVector k) x i j - ⨍ z in ball y (Real.sqrt t), S (unitVector k) z i j) ^ 2) +
      ∑ k : Fin d, Φb x *
        (φ (unitVector k) x - ⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) ^ 2 :=
    i1.add i2
  have i123 : Integrable fun x => (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, Φb x *
      (S (unitVector k) x i j - ⨍ z in ball y (Real.sqrt t), S (unitVector k) z i j) ^ 2) +
      ∑ k : Fin d, Φb x *
        (φ (unitVector k) x - ⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) ^ 2 + Q * Φb x :=
    i12.add i3
  have hTi : Integrable T := i123.const_mul κ
  set Z : ℝ := (K * Real.sqrt t ^ (1 - θ)) ^ 2 with hZ
  have hZ0 : 0 ≤ Z := sq_nonneg _
  have hTint : ∫ x, T x ≤ κ * (D * Z) := by
    simp only [hT]
    rw [integral_const_mul, integral_add i12 i3, integral_add i1 i2,
      integral_sum_sum_sum_g7 fun i j k => (hIS k i j).1, integral_finsetSum _ fun k _ => (hIφ k).1,
      integral_const_mul, hΦb1, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ hκ0
    have s1 : ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∫ x, Φb x *
        (S (unitVector k) x i j - ⨍ z in ball y (Real.sqrt t), S (unitVector k) z i j) ^ 2 ≤
        (d : ℝ) ^ 3 * (C₁ * Z) := by
      calc _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ∑ _k : Fin d, C₁ * Z :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              Finset.sum_le_sum fun k _ => (hIS k i j).2
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have s2 : ∑ k : Fin d, ∫ x, Φb x *
        (φ (unitVector k) x - ⨍ z in ball y (Real.sqrt t), φ (unitVector k) z) ^ 2 ≤
        (d : ℝ) * (C₁ * Z) := by
      calc _ ≤ ∑ _k : Fin d, C₁ * Z := Finset.sum_le_sum fun k _ => (hIφ k).2
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have s3 : Q ≤ (d : ℝ) * ((C₂ + C₃) * Z) := by
      calc Q ≤ ∑ _k : Fin d, (C₂ + C₃) * Z :=
            Finset.sum_le_sum fun k _ => by linarith [hHk k, hDk k]
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ ≤ (d : ℝ) ^ 3 * (C₁ * Z) + (d : ℝ) * (C₁ * Z) + (d : ℝ) * ((C₂ + C₃) * Z) :=
          add_le_add (add_le_add s1 s2) s3
      _ = D * Z := by rw [hDdef]; ring
  -- the powers of `t`
  have hpow : κ * (D * Z) = B * C₀ * cW * D * K ^ 2 * t ^ (-(d : ℝ) / 2 - 1 - θ) := by
    have hs : (Real.sqrt t ^ (1 - θ)) ^ 2 = t ^ (1 - θ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    have ht2 : t ^ (-(d : ℝ) / 2 - 1 - θ) = t ^ (-(d : ℝ) / 2) * t ^ (1 - θ) / t ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_add ht, ← Real.rpow_sub ht]
      congr 1
      ring
    rw [hZ, mul_pow, hs, ht2, hκ]
    ring
  -- the conclusion
  have hG2 : Integrable fun x => ((euclideanNorm (greenExpansionFlux a aBar φ S t x y) +
      Real.sqrt t * |greenExpansionSource aBar φ t x y|) *
        Real.exp (α * euclideanSq (x - y) / (4 * t))) ^ 2 :=
    hTi.mono' (hGm.pow 2) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt x)
  have hmem := (memLp_two_iff_integrable_sq hGm).2 hG2
  refine ⟨hmem, ?_⟩
  rw [eLpNorm_two_sq_eq_ofReal_integral_g7 hmem]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ ∫ x, T x := integral_mono hG2 hTi hpt
    _ ≤ κ * (D * Z) := hTint
    _ = B * C₀ * cW * D * K ^ 2 * t ^ (-(d : ℝ) / 2 - 1 - θ) := hpow
    _ ≤ (B * C₀ * cW * D * K ^ 2 + 1) * t ^ (-(d : ℝ) / 2 - 1 - θ) := by
        have : 0 ≤ t ^ (-(d : ℝ) / 2 - 1 - θ) := Real.rpow_nonneg ht.le _
        nlinarith

end QSH
