import QuantitativeStochasticHomogenization.Ch05.Sec05.GaussianTailDecay

/-!
# Theorem 5.32: the Helmholtz projection of a field with Gaussian tails

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32, (5.139) and (5.144) (AKM 15134-15137). Filled gap: (AKM 15134-15137) the
arguments apply to `F_m` with Gaussian tails.

For `F` with Gaussian tails and `u = u^ā_F`:
* `∇u ∈ L²(ℝᵈ)` (`|∇u(x)| ≤ C|x|^{-d}`);
* `∇·(ā∇u - F) = 0` weakly (from `∇·ā∇u = ∇·F` classically, integrating by parts against tests);
* `∇u = P_ā F` (`isHelmholtzProjection_gradient_constantCoefficientPotential_of_hasGaussianTail`);
* (5.47) `∫ |∇u|² ≤ ∫ |F|²`: the boundary term `∫ u (ā∇u - F)·∇χ_ρ` is `O(ρ^{-d})`, since
  `|u| ≲ ρ^{1-d}`, `|∇u| ≲ ρ^{-d}` and `|F| ≲ ρ^{-d}` on `{ρ ≤ ‖x‖}`.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Nat

noncomputable section

namespace QSH

variable {d : ℕ} {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

/-- The components of `∇u_F` are in `L²(ℝᵈ)`. -/
theorem integrable_sq_coordinateDerivative_constantCoefficientPotential_of_hasGaussianTail
    {F : Vec d → Vec d} (hF : HasGaussianTail F) (k : Fin d) :
    Integrable fun x =>
      coordinateDerivative k (WhiteNoise.constantCoefficientPotential a F) x ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_constantCoefficientPotential_le_of_hasGaussianTail hd hsym ha hF
  have hu := contDiff_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hF
  refine WhiteNoise.integrable_of_abs_le_rpow hd
    ((continuous_coordinateDerivative (hu.of_le (by simp)) k).pow 2)
    (R := 3 * ((d : ℝ) + 1)) (by positivity) (A := C ^ 2) fun x hx => ?_
  have h1 := (hC x (by linarith)).2 k
  have hxpos : 0 < euclideanNorm x := by
    have : (0 : ℝ) < 3 * ((d : ℝ) + 1) := by positivity
    linarith
  rw [abs_pow]
  calc |coordinateDerivative k (WhiteNoise.constantCoefficientPotential a F) x| ^ 2
      ≤ (C * euclideanNorm x ^ (-(d : ℝ))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = C ^ 2 * euclideanNorm x ^ (-(2 * d : ℝ)) := by
        rw [show -(2 * d : ℝ) = -(d : ℝ) * 2 by ring, Real.rpow_mul hxpos.le]
        norm_cast
        ring

/-- `∇u_F ∈ L²(ℝᵈ)`. -/
theorem memLp_gradient_constantCoefficientPotential_of_hasGaussianTail {F : Vec d → Vec d}
    (hF : HasGaussianTail F) :
    MemLp (gradient (WhiteNoise.constantCoefficientPotential a F)) 2 volume := by
  have hu := contDiff_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hF
  refine memLp_pi_iff.2 fun k => ?_
  exact (memLp_two_iff_integrable_sq
    (continuous_coordinateDerivative (hu.of_le (by simp)) k).aestronglyMeasurable).2
    (integrable_sq_coordinateDerivative_constantCoefficientPotential_of_hasGaussianTail hd hsym ha
      hF k)

/-- The weak form of `∇·(ā∇u_F - F) = 0`. -/
theorem hasWeakDivergence_constantCoefficientPotential_of_hasGaussianTail {F : Vec d → Vec d}
    (hF : HasGaussianTail F) :
    HasWeakDivergence Set.univ
      (fun x => a.mulVec (gradient (WhiteNoise.constantCoefficientPotential a F) x) - F x)
      (fun _ => 0) := by
  set u := WhiteNoise.constantCoefficientPotential a F
  have hu := contDiff_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hF
  have hf : ContDiff ℝ ∞ F := hF.contDiff
  set J : Vec d → Vec d := fun x => a.mulVec (gradient u x) - F x
  have hJ : ∀ j, ContDiff ℝ ∞ fun x => J x j := fun j => by
    simp only [J, Pi.sub_apply, Matrix.mulVec, dotProduct, gradient]
    exact (ContDiff.sum fun k _ => contDiff_const.mul (contDiff_coordinateDerivative hu k)).sub
      (contDiff_pi.1 hf j)
  refine ⟨fun j => (hJ j).continuous.locallyIntegrable.locallyIntegrableOn _,
    locallyIntegrable_const 0 |>.locallyIntegrableOn _, fun ψ hψ => ?_⟩
  simp only [zero_mul, integral_zero, neg_zero, Measure.restrict_univ]
  have hdivJ : ∀ x, ∑ j, coordinateDerivative j (fun y => J y j) x = 0 := fun x => by
    have e : ∀ j, coordinateDerivative j (fun y => J y j) x =
        coordinateDerivative j (fun y => (a.mulVec (gradient u y)) j) x -
          coordinateDerivative j (fun y => F y j) x := fun j => by
      have h1 : DifferentiableAt ℝ (fun y => (a.mulVec (gradient u y)) j) x := by
        have := (hJ j).add (contDiff_pi.1 hf j)
        simp only [J, Pi.sub_apply, sub_add_cancel] at this
        exact (this.differentiable (by simp)) x
      have h2 : DifferentiableAt ℝ (fun y => F y j) x :=
        ((contDiff_pi.1 hf j).differentiable (by simp)) x
      unfold coordinateDerivative
      rw [show (fun y => J y j) = fun y => (a.mulVec (gradient u y)) j - F y j from rfl,
        fderiv_fun_sub h1 h2]
      rfl
    simp_rw [e]
    rw [Finset.sum_sub_distrib,
      div_mulVec_gradient_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hF x,
      sub_self]
  have hparts : ∀ j, ∫ x, J x j * coordinateDerivative j ψ x =
      -∫ x, coordinateDerivative j (fun y => J y j) x * ψ x := fun j => by
    have := setIntegral_mul_coordinateDerivative_of_contDiff (U := Set.univ) (hJ j)
      ⟨hψ.1, hψ.2.1, Set.subset_univ _⟩ j
    simpa only [Measure.restrict_univ] using this
  have hint1 : ∀ j, Integrable fun x => J x j * coordinateDerivative j ψ x := fun j =>
    ((hJ j).continuous.mul (continuous_coordinateDerivative (hψ.1.of_le (by simp)) j))
      |>.integrable_of_hasCompactSupport (hψ.2.1.fderiv_apply ℝ (unitVector j)).mul_left
  have hint2 : ∀ j, Integrable fun x => coordinateDerivative j (fun y => J y j) x * ψ x :=
    fun j => ((continuous_coordinateDerivative ((hJ j).of_le (by simp)) j).mul hψ.1.continuous)
      |>.integrable_of_hasCompactSupport hψ.2.1.mul_left
  calc ∫ x, dot (J x) (gradient ψ x) = ∑ j, ∫ x, J x j * coordinateDerivative j ψ x := by
        rw [← integral_finsetSum _ fun j _ => hint1 j]
        rfl
    _ = -∫ x, (∑ j, coordinateDerivative j (fun y => J y j) x) * ψ x := by
        simp_rw [hparts, Finset.sum_mul]
        rw [integral_finsetSum _ fun j _ => hint2 j, Finset.sum_neg_distrib]
    _ = 0 := by simp [hdivJ]

/-- **`∇u_F = P_ā F`** for `F` with Gaussian tails, (5.11). Filled gap: (AKM 15134-15137) the
arguments apply to `F_m` with Gaussian tails. -/
theorem isHelmholtzProjection_gradient_constantCoefficientPotential_of_hasGaussianTail
    {F : Vec d → Vec d} (hF : HasGaussianTail F) :
    WhiteNoise.IsHelmholtzProjection a F
      (gradient (WhiteNoise.constantCoefficientPotential a F)) := by
  have hu := contDiff_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hF
  refine ⟨WhiteNoise.constantCoefficientPotential a F, fun i =>
    ⟨hu.continuous.locallyIntegrable.locallyIntegrableOn _,
    (continuous_coordinateDerivative (hu.of_le (by simp)) i).locallyIntegrable
      |>.locallyIntegrableOn _,
    fun ψ hψ => setIntegral_mul_coordinateDerivative_of_contDiff hu hψ i⟩,
    memLp_gradient_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hF,
    hasWeakDivergence_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hF⟩

/-- Decay of `F`, `u_F` and `∇u_F` on `{‖x‖ ≥ ρ}` for large `ρ`, in the form used by
`WhiteNoise.integral_dot_flux_eq_zero_of_decay`. -/
theorem exists_decay_constantCoefficientPotential_of_hasGaussianTail {F : Vec d → Vec d}
    (hF : HasGaussianTail F) :
    ∃ R C₀ C₁ : ℝ, 0 < R ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ ρ, R ≤ ρ → ∀ x : Vec d, ρ ≤ ‖x‖ →
      (∀ k, |F x k| ≤ C₁ * (ρ ^ d)⁻¹) ∧
      |WhiteNoise.constantCoefficientPotential a F x| ≤ C₀ * (ρ * (ρ ^ d)⁻¹) ∧
      ∀ j, |gradient (WhiteNoise.constantCoefficientPotential a F) x j| ≤ C₁ * (ρ ^ d)⁻¹ := by
  obtain ⟨C, hC, h⟩ := exists_abs_constantCoefficientPotential_le_of_hasGaussianTail hd hsym ha hF
  have hFk := fun k => (hF k).exists_abs_le
  choose D hD hDb using hFk
  set c : Fin d → ℝ := fun k => D k * ((d + 1)! * (8 * D k) ^ (d + 1)) with hcdef
  have hc0 : ∀ k, 0 ≤ c k := fun k =>
    mul_nonneg (hD k).le (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [hD k]) _))
  have hS : 0 ≤ ∑ k, c k := Finset.sum_nonneg fun k _ => hc0 k
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨6 * ((d : ℝ) + 1), C, C + ∑ k, c k, by positivity, hC, add_nonneg hC hS,
    fun ρ hρR x hx => ?_⟩
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hρR
  have hxE : ρ ≤ euclideanNorm x := hx.trans (norm_le_euclideanNorm x)
  have hx6 : 6 * ((d : ℝ) + 1) ≤ euclideanNorm x := hρR.trans hxE
  have hx1 : 1 ≤ euclideanNorm x := by linarith
  obtain ⟨hu, hg⟩ := h x hx6
  have hρd : 0 ≤ ρ ^ (-(d : ℝ)) := Real.rpow_nonneg hρ.le _
  have e3 : euclideanNorm x ^ (-(d : ℝ)) ≤ ρ ^ (-(d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hρ hxE (by linarith)
  refine ⟨fun k => ?_, ?_, fun j => ?_⟩
  · have e1 : Real.exp (-euclideanSq x / D k) ≤
        Real.exp (-(euclideanNorm x ^ 2 / (8 * D k))) := by
      rw [Real.exp_le_exp, euclideanNorm_sq_eq_gt, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (euclideanSq_nonneg_gt x) (hD k) (by linarith [hD k])
    have e2 := exp_neg_sq_div_le_rpow (d := d) (hD k) hx1 (β := -(d : ℝ)) (by linarith)
    rw [← WhiteNoise.rpow_neg_natCast_eq hρ]
    calc |F x k| ≤ D k * Real.exp (-euclideanSq x / D k) := hDb k x
      _ ≤ D k * ((d + 1)! * (8 * D k) ^ (d + 1) * euclideanNorm x ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left (e1.trans e2) (hD k).le
      _ = c k * euclideanNorm x ^ (-(d : ℝ)) := by rw [hcdef]; ring
      _ ≤ c k * ρ ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_left e3 (hc0 k)
      _ ≤ (C + ∑ k, c k) * ρ ^ (-(d : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hρd
          linarith [Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hc0 j)
            (Finset.mem_univ k)]
  · rw [← WhiteNoise.rpow_one_sub_natCast_eq hρ]
    exact hu.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hρ hxE (by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith)) hC)
  · rw [← WhiteNoise.rpow_neg_natCast_eq hρ]
    exact (hg j).trans ((mul_le_mul_of_nonneg_left e3 hC).trans
      (mul_le_mul_of_nonneg_right (by linarith) hρd))

/-- **(5.47)** for `F` with Gaussian tails: `∫ |∇u_F|² ≤ ∫ |F|²`. Filled gap: (AKM 15134-15137) the
arguments apply to `F_m` with Gaussian tails. -/
theorem integral_euclideanSq_gradient_constantCoefficientPotential_le_of_hasGaussianTail
    {F : Vec d → Vec d} (hF : HasGaussianTail F) :
    ∫ x, euclideanSq (gradient (WhiteNoise.constantCoefficientPotential a F) x) ≤
      ∫ x, euclideanSq (F x) := by
  set u : Vec d → ℝ := WhiteNoise.constantCoefficientPotential a F
  set G : Vec d → Vec d := gradient u
  have hu : ContDiff ℝ ∞ u := contDiff_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hF
  have hGk : ∀ k, Continuous fun x => G x k :=
    fun k => continuous_coordinateDerivative (hu.of_le (by simp)) k
  have hG2 : ∀ k, Integrable fun x => G x k ^ 2 :=
    integrable_sq_coordinateDerivative_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hF
  have hfk : ∀ k, Continuous fun x => F x k := fun k => (hF k).continuous
  have hf2 : ∀ k, Integrable fun x => F x k ^ 2 := fun k => by
    obtain ⟨D, hD, hDb⟩ := (hF k).exists_abs_le
    have hb : ∀ᵐ x ∂(volume : Measure (Vec d)), ‖F x k‖ ≤ D := Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      refine (hDb x).trans (mul_le_of_le_one_right hD.le ?_)
      rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
      exact div_nonneg (euclideanSq_nonneg_gt x) hD.le
    simpa only [sq] using (hF k).integrable.bdd_mul (hfk k).aestronglyMeasurable hb
  obtain ⟨R, C₀, C₁, hR, hC₀, hC₁, hdec⟩ :=
    exists_decay_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hF
  have hFi : Integrable fun x => dot (a.mulVec (G x) - F x) (G x) :=
    WhiteNoise.integrable_dot_flux hGk hfk hG2 hf2
  have hJ : HasWeakDivergence Set.univ (fun x => a.mulVec (G x) - F x) (fun _ => 0) :=
    hasWeakDivergence_constantCoefficientPotential_of_hasGaussianTail hd hsym ha hF
  have hF0 : ∫ x, dot (a.mulVec (G x) - F x) (G x) = 0 :=
    WhiteNoise.integral_dot_flux_eq_zero_of_decay (u := u) hd hu hfk hFi hJ hR hC₀ hC₁ hdec
  exact WhiteNoise.integral_euclideanSq_le_of_integral_dot_flux_eq_zero ha hGk hfk hG2 hf2 hF0

end QSH
