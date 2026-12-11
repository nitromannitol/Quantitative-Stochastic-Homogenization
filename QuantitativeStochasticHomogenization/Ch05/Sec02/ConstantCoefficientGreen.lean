import QuantitativeStochasticHomogenization.Ch05.Sec02.ConstantCoefficientGreenSteps

/-!
# The constant-coefficient Helmholtz projection on smooth tests

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Sections 5.1 ((5.11)) and 5.2 ((5.45)–(5.47)); used in Proposition 5.21 ((5.50)–(5.57)) and
Theorem 5.32 ((5.138)–(5.140)).

Let `ā` be symmetric with (5.46) `|ξ|² ≤ ξ·āξ`, `0 < d`, `f ∈ C_c^∞(ℝᵈ;ℝᵈ)`, and
`u = constantCoefficientPotential ā f`.

* Existence: `u` is smooth, `∇u ∈ L²`, `∇·(ā∇u - f) = 0`, so
  `IsHelmholtzProjection ā f (∇u)` (`isHelmholtzProjection_gradient_constantCoefficientPotential`).
* Uniqueness (Liouville): two fields with `IsHelmholtzProjection ā f` agree a.e.
  (`ae_eq_of_isHelmholtzProjection`), so `P_ā f = ∇u`.
* (5.47): `∫ |∇u|² ≤ ∫ |f|²`
  (`integral_euclideanSq_gradient_constantCoefficientPotential_le`).
* Decay, for `f = 0` outside `|y| ≤ R` and `|x| ≥ 2R`, with `C = C(d, ā)`:
  `|u(x)| ≤ C|x|^{1-d}‖f‖₁`, `|∂ₖu(x)| ≤ C|x|^{-d}‖f‖₁`, `|∂ⱼ∂ₖu(x)| ≤ C|x|^{-d-1}‖f‖₁`;
  if moreover `∫ f = 0`, `|u(x)| ≤ C R|x|^{-d}‖f‖₁` and `|∂ₖu(x)| ≤ C R|x|^{-d-1}‖f‖₁`.
  Here `|·|` is the Euclidean norm and `‖f‖₁ = ∫ |f|`.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

section Decay

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

/-- **Decay of `u`**: `|u(x)| ≤ C |x|^{1-d} ‖f‖₁` for `|x| ≥ 2R` when `f` is supported in the
closed ball of radius `R`; `C = C(d, ā)`. -/
theorem exists_abs_constantCoefficientPotential_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → Vec d, Continuous f → HasCompactSupport f →
      ∀ R : ℝ, 0 < R → (∀ y, f y ≠ 0 → euclideanNorm y ≤ R) → ∀ x : Vec d,
        2 * R ≤ euclideanNorm x → |constantCoefficientPotential a f x| ≤
          C * euclideanNorm x ^ ((1 : ℝ) - d) * ∫ y, euclideanNorm (f y) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_kernelPotential_le
    (isHomogeneousKernel_greenGradientKernel hd hsym ha) (by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)
  refine ⟨C, hC0, fun f hf hfc R hR hfR x hx => ?_⟩
  rw [constantCoefficientPotential_eq_kernelPotential hd hsym ha hf hfc hfR (by linarith)]
  exact hC f hf hfc R hR hfR x hx

/-- **Decay of `∇u`**, used in (5.57): `|∂ₖu(x)| ≤ C |x|^{-d} ‖f‖₁` for `|x| ≥ 2R`. -/
theorem exists_abs_coordinateDerivative_constantCoefficientPotential_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → Vec d, Continuous f → HasCompactSupport f →
      ∀ R : ℝ, 0 < R → (∀ y, f y ≠ 0 → euclideanNorm y ≤ R) → ∀ x : Vec d,
        2 * R ≤ euclideanNorm x → ∀ k : Fin d,
          |coordinateDerivative k (constantCoefficientPotential a f) x| ≤
            C * euclideanNorm x ^ (-(d : ℝ)) * ∫ y, euclideanNorm (f y) := by
  have h := fun k : Fin d => exists_abs_kernelPotential_le
    (fun i => (isHomogeneousKernel_greenGradientKernel hd hsym ha i).coordinateDerivative k)
    (by linarith)
  choose C hC0 hC using h
  refine ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC0 k, fun f hf hfc R hR hfR x hx k => ?_⟩
  rw [coordinateDerivative_constantCoefficientPotential_eq hd hsym ha hf hfc hfR (by linarith)]
  refine (hC k f hf hfc R hR hfR x hx).trans ?_
  rw [show (1 : ℝ) - d - 1 = -(d : ℝ) by ring]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ k))
    (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg _) _)) (integral_nonneg fun _ =>
      PDE.vecEuclideanNorm_nonneg _)

/-- **Decay of `∇²u`**, used in (5.57): `|∂ⱼ∂ₖu(x)| ≤ C |x|^{-d-1} ‖f‖₁` for `|x| ≥ 2R`. -/
theorem exists_abs_coordinateDerivative_coordinateDerivative_constantCoefficientPotential_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → Vec d, Continuous f → HasCompactSupport f →
      ∀ R : ℝ, 0 < R → (∀ y, f y ≠ 0 → euclideanNorm y ≤ R) → ∀ x : Vec d,
        2 * R ≤ euclideanNorm x → ∀ j k : Fin d,
          |coordinateDerivative j (coordinateDerivative k (constantCoefficientPotential a f)) x| ≤
            C * euclideanNorm x ^ (-(d : ℝ) - 1) * ∫ y, euclideanNorm (f y) := by
  have h := fun p : Fin d × Fin d => exists_abs_kernelPotential_le
    (fun i => ((isHomogeneousKernel_greenGradientKernel hd hsym ha i).coordinateDerivative
      p.2).coordinateDerivative p.1) (by linarith)
  choose C hC0 hC using h
  refine ⟨∑ p, C p, Finset.sum_nonneg fun p _ => hC0 p,
    fun f hf hfc R hR hfR x hx j k => ?_⟩
  rw [coordinateDerivative_coordinateDerivative_constantCoefficientPotential_eq hd hsym ha hf hfc
    hfR (by linarith)]
  refine (hC (j, k) f hf hfc R hR hfR x hx).trans ?_
  rw [show (1 : ℝ) - d - 1 - 1 = -(d : ℝ) - 1 by ring]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun p _ => hC0 p) (Finset.mem_univ (j, k)))
    (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg _) _)) (integral_nonneg fun _ =>
      PDE.vecEuclideanNorm_nonneg _)

/-- **Dipole decay**, (5.140): for `f` of mean zero, `|u(x)| ≤ C R |x|^{-d} ‖f‖₁` for
`|x| ≥ 2R`. -/
theorem exists_abs_constantCoefficientPotential_le_of_integral_eq_zero :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → Vec d, Continuous f → HasCompactSupport f →
      ∀ R : ℝ, 0 < R → (∀ y, f y ≠ 0 → euclideanNorm y ≤ R) → (∀ i, ∫ y, f y i = 0) →
        ∀ x : Vec d, 2 * R ≤ euclideanNorm x → |constantCoefficientPotential a f x| ≤
          C * R * euclideanNorm x ^ (-(d : ℝ)) * ∫ y, euclideanNorm (f y) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_kernelPotential_le_of_integral_eq_zero
    (isHomogeneousKernel_greenGradientKernel hd hsym ha) (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
  refine ⟨C, hC0, fun f hf hfc R hR hfR hmean x hx => ?_⟩
  rw [constantCoefficientPotential_eq_kernelPotential hd hsym ha hf hfc hfR (by linarith)]
  have := hC f hf hfc R hR hfR hmean x hx
  rwa [show (1 : ℝ) - d - 1 = -(d : ℝ) by ring] at this

/-- **Dipole decay of the gradient**, (5.140): for `f` of mean zero,
`|∂ₖu(x)| ≤ C R |x|^{-d-1} ‖f‖₁` for `|x| ≥ 2R`. -/
theorem exists_abs_coordinateDerivative_constantCoefficientPotential_le_of_integral_eq_zero :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → Vec d, Continuous f → HasCompactSupport f →
      ∀ R : ℝ, 0 < R → (∀ y, f y ≠ 0 → euclideanNorm y ≤ R) → (∀ i, ∫ y, f y i = 0) →
        ∀ x : Vec d, 2 * R ≤ euclideanNorm x → ∀ k : Fin d,
          |coordinateDerivative k (constantCoefficientPotential a f) x| ≤
            C * R * euclideanNorm x ^ (-(d : ℝ) - 1) * ∫ y, euclideanNorm (f y) := by
  have h := fun k : Fin d => exists_abs_kernelPotential_le_of_integral_eq_zero
    (fun i => (isHomogeneousKernel_greenGradientKernel hd hsym ha i).coordinateDerivative k)
    (by linarith)
  choose C hC0 hC using h
  refine ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC0 k,
    fun f hf hfc R hR hfR hmean x hx k => ?_⟩
  rw [coordinateDerivative_constantCoefficientPotential_eq hd hsym ha hf hfc hfR (by linarith)]
  refine (hC k f hf hfc R hR hfR hmean x hx).trans ?_
  rw [show (1 : ℝ) - d - 1 - 1 = -(d : ℝ) - 1 by ring]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ k)) hR.le)
    (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg _) _)) (integral_nonneg fun _ =>
      PDE.vecEuclideanNorm_nonneg _)

end Decay

section Energy

private theorem exists_support_euclideanNorm_le {f : Vec d → Vec d} (hfc : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ y, f y ≠ 0 → euclideanNorm y ≤ R := by
  obtain ⟨r, hr⟩ := hfc.isCompact.isBounded.subset_closedBall 0
  refine ⟨(d + 1) * (|r| + 1), by positivity, fun y hy => ?_⟩
  have hy' := hr (subset_tsupport f hy)
  rw [Metric.mem_closedBall, dist_zero_right] at hy'
  refine (euclideanNorm_le_succ_mul_norm y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [le_abs_self r]

/-- A continuous function with `|g(x)| ≤ A |x|^{-2d}` for `|x| ≥ 2R` is integrable. -/
theorem integrable_of_abs_le_rpow (hd : 0 < d) {g : Vec d → ℝ} (hg : Continuous g) {R A : ℝ}
    (hR : 0 < R) (hdec : ∀ x, 2 * R ≤ euclideanNorm x →
      |g x| ≤ A * euclideanNorm x ^ (-(2 * d : ℝ))) : Integrable g := by
  set K : Set (Vec d) := {x | euclideanNorm x ≤ 2 * R}
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_euclideanNorm_on_vec continuous_const)
    ((Metric.isBounded_closedBall (x := (0 : Vec d)) (r := 2 * R)).subset fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_euclideanNorm' x).trans hx)
  have hK : IntegrableOn g K := hg.continuousOn.integrableOn_compact hKc
  set r0 : ℝ := 2 * R / (d + 1)
  have hr0 : 0 < r0 := by positivity
  set B : ℝ := |A| * ((1 + r0) / r0) ^ (2 * d : ℝ)
  have hint : Integrable (fun x : Vec d => B * (1 + ‖x‖) ^ (-(2 * d : ℝ))) :=
    (integrable_one_add_norm (by
      rw [Module.finrank_fin_fun]
      have : (0 : ℝ) < d := by exact_mod_cast hd
      linarith)).const_mul B
  have hKcpl : IntegrableOn g Kᶜ := by
    refine Integrable.mono' hint.integrableOn hg.aestronglyMeasurable.restrict ?_
    refine (ae_restrict_iff' hKc.isClosed.measurableSet.compl).2 (Eventually.of_forall
      fun x hx => ?_)
    have hx' : 2 * R < euclideanNorm x := lt_of_not_ge hx
    have hxn : r0 ≤ ‖x‖ := by
      have := euclideanNorm_le_succ_mul_norm x
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hxpos : 0 < ‖x‖ := hr0.trans_le hxn
    rw [Real.norm_eq_abs]
    refine (hdec x hx'.le).trans ?_
    have h1 : euclideanNorm x ^ (-(2 * d : ℝ)) ≤ ‖x‖ ^ (-(2 * d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hxpos (norm_le_euclideanNorm' x) (by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith)
    have h2 : ‖x‖ ^ (-(2 * d : ℝ)) ≤ ((1 + r0) / r0) ^ (2 * d : ℝ) *
        (1 + ‖x‖) ^ (-(2 * d : ℝ)) := by
      have hle : r0 / (1 + r0) * (1 + ‖x‖) ≤ ‖x‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      have h3 := Real.rpow_le_rpow_of_nonpos (by positivity) hle (by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith : -(2 * d : ℝ) ≤ 0)
      rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hr0.le (by positivity),
        Real.rpow_neg hr0.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + r0)] at h3
      rw [Real.div_rpow (by positivity) hr0.le]
      calc ‖x‖ ^ (-(2 * d : ℝ)) ≤ (r0 ^ (2 * d : ℝ))⁻¹ / ((1 + r0) ^ (2 * d : ℝ))⁻¹ *
            (1 + ‖x‖) ^ (-(2 * d : ℝ)) := h3
        _ = (1 + r0) ^ (2 * d : ℝ) / r0 ^ (2 * d : ℝ) * (1 + ‖x‖) ^ (-(2 * d : ℝ)) := by
            rw [div_inv_eq_mul, inv_mul_eq_div]
    calc A * euclideanNorm x ^ (-(2 * d : ℝ)) ≤ |A| * ‖x‖ ^ (-(2 * d : ℝ)) :=
          mul_le_mul (le_abs_self A) h1 (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg _) _)
            (abs_nonneg A)
      _ ≤ |A| * (((1 + r0) / r0) ^ (2 * d : ℝ) * (1 + ‖x‖) ^ (-(2 * d : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg A)
      _ = B * (1 + ‖x‖) ^ (-(2 * d : ℝ)) := by ring
  have := hK.union hKcpl
  rwa [Set.union_compl_self, integrableOn_univ] at this

theorem rpow_one_sub_natCast_eq {ρ : ℝ} (hρ : 0 < ρ) :
    ρ ^ ((1 : ℝ) - d) = ρ * (ρ ^ d)⁻¹ := by
  rw [sub_eq_add_neg, Real.rpow_add hρ, Real.rpow_one, Real.rpow_neg hρ.le, Real.rpow_natCast]

theorem rpow_neg_natCast_eq {ρ : ℝ} (hρ : 0 < ρ) : ρ ^ (-(d : ℝ)) = (ρ ^ d)⁻¹ := by
  rw [Real.rpow_neg hρ.le, Real.rpow_natCast]

/-- The flux pairing `(āG - f)·G` is integrable when `G, f ∈ L²` are continuous. -/
theorem integrable_dot_flux {a : Mat d} {G f : Vec d → Vec d}
    (hGk : ∀ k, Continuous fun x => G x k) (hfk : ∀ k, Continuous fun x => f x k)
    (hG2 : ∀ k, Integrable fun x => G x k ^ 2) (hf2 : ∀ k, Integrable fun x => f x k ^ 2) :
    Integrable fun x => dot (a.mulVec (G x) - f x) (G x) := by
  have e : (fun x => dot (a.mulVec (G x) - f x) (G x)) =
      fun x => ∑ k, ((∑ j, a k j * (G x j * G x k)) - f x k * G x k) := by
    funext x
    simp only [dot, Pi.sub_apply, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hmul : ∀ {g h : Vec d → ℝ}, Continuous g → Continuous h → Integrable (fun x => g x ^ 2) →
      Integrable (fun x => h x ^ 2) → Integrable fun x => g x * h x := fun hg hh hg2 hh2 =>
    ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 hg2).integrable_mul
      ((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).2 hh2)
  rw [e]
  refine integrable_finsetSum _ fun k _ => Integrable.sub ?_ ?_
  · exact integrable_finsetSum _ fun j _ => (hmul (hGk j) (hGk k) (hG2 j) (hG2 k)).const_mul _
  · exact hmul (hfk k) (hGk k) (hf2 k) (hG2 k)

/-- Testing `∇·(ā∇u - f) = 0` with `χ_ρ u`:
`∫ χ_ρ (ā∇u - f)·∇u = -∫ u (ā∇u - f)·∇χ_ρ`. -/
private theorem integral_scaledCutoff_mul_dot_flux {a : Mat d} {u : Vec d → ℝ} {f : Vec d → Vec d}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hfk : ∀ k, Continuous fun x => f x k)
    (hJ : HasWeakDivergence Set.univ (fun x => a.mulVec (gradient u x) - f x) (fun _ => 0))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x, scaledCutoff ρ x * dot (a.mulVec (gradient u x) - f x) (gradient u x) =
      -∫ x, u x * dot (a.mulVec (gradient u x) - f x) (gradient (scaledCutoff ρ) x) := by
  have hGk : ∀ k, Continuous fun x => gradient u x k := fun k =>
    continuous_coordinateDerivative (hu.of_le (by simp)) k
  have hJk : ∀ k, Continuous fun x => (a.mulVec (gradient u x) - f x) k := fun k => by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct]
    exact (continuous_finsetSum _ fun j _ => continuous_const.mul (hGk j)).sub (hfk k)
  have hχ := contDiff_scaledCutoff (d := d) ρ
  have hχc := hasCompactSupport_scaledCutoff (d := d) hρ
  have hφ : IsSpatialTest Set.univ (fun x => scaledCutoff ρ x * u x) :=
    ⟨hχ.mul hu, hχc.mul_right, Set.subset_univ _⟩
  have h0 := hJ.2.2 _ hφ
  simp only [zero_mul, integral_zero, neg_zero, Measure.restrict_univ] at h0
  have hgrad : ∀ x, dot (a.mulVec (gradient u x) - f x)
      (gradient (fun y => scaledCutoff ρ y * u y) x) =
      scaledCutoff ρ x * dot (a.mulVec (gradient u x) - f x) (gradient u x) +
        u x * dot (a.mulVec (gradient u x) - f x) (gradient (scaledCutoff ρ) x) := fun x => by
    have hp : ∀ k, coordinateDerivative k (fun y => scaledCutoff ρ y * u y) x =
        coordinateDerivative k (scaledCutoff ρ) x * u x +
          scaledCutoff ρ x * coordinateDerivative k u x := fun k => by
      unfold coordinateDerivative
      rw [fderiv_fun_mul ((hχ.differentiable (by simp)) x) ((hu.differentiable (by simp)) x)]
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    simp only [dot, gradient, hp, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hgc : ∀ k, Continuous fun x => coordinateDerivative k (scaledCutoff ρ) x := fun k =>
    continuous_coordinateDerivative (hχ.of_le (by simp)) k
  have hHc : HasCompactSupport fun x =>
      u x * dot (a.mulVec (gradient u x) - f x) (gradient (scaledCutoff ρ) x) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (2 * ρ)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    simp [dot, gradient, coordinateDerivative_scaledCutoff_eq_zero_of_two_mul_lt hρ hx]
  have hFc : Continuous fun x => dot (a.mulVec (gradient u x) - f x) (gradient u x) :=
    continuous_finsetSum _ fun k _ => (hJk k).mul (hGk k)
  have hI1 : Integrable fun x =>
      scaledCutoff ρ x * dot (a.mulVec (gradient u x) - f x) (gradient u x) :=
    (hχ.continuous.mul hFc).integrable_of_hasCompactSupport hχc.mul_right
  have hI2 : Integrable fun x =>
      u x * dot (a.mulVec (gradient u x) - f x) (gradient (scaledCutoff ρ) x) :=
    (hu.continuous.mul (continuous_finsetSum _ fun k _ => (hJk k).mul (hgc k)))
      |>.integrable_of_hasCompactSupport hHc
  simp_rw [hgrad] at h0
  rw [integral_add hI1 hI2] at h0
  linarith

/-- If `∇·(ā∇u - f) = 0` weakly, `|f| ≤ C₁ ρ^{-d}`, `|u| ≤ C₀ ρ^{1-d}` and `|∇u| ≤ C₁ ρ^{-d}` on
`{‖x‖ ≥ ρ}` for large `ρ`, and the flux pairing is integrable, then `∫ (ā∇u - f)·∇u = 0`: the
boundary term `∫ u (ā∇u - f)·∇χ_ρ` is `O(ρ^{-d})`. -/
theorem integral_dot_flux_eq_zero_of_decay {a : Mat d} {u : Vec d → ℝ} {f : Vec d → Vec d}
    (hd : 0 < d) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hfk : ∀ k, Continuous fun x => f x k)
    (hF : Integrable fun x => dot (a.mulVec (gradient u x) - f x) (gradient u x))
    (hJ : HasWeakDivergence Set.univ (fun x => a.mulVec (gradient u x) - f x) (fun _ => 0))
    {R C₀ C₁ : ℝ} (hR : 0 < R) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hdec : ∀ ρ, R ≤ ρ → ∀ x : Vec d, ρ ≤ ‖x‖ → (∀ k, |f x k| ≤ C₁ * (ρ ^ d)⁻¹) ∧
      |u x| ≤ C₀ * (ρ * (ρ ^ d)⁻¹) ∧ ∀ j, |gradient u x j| ≤ C₁ * (ρ ^ d)⁻¹) :
    ∫ x, dot (a.mulVec (gradient u x) - f x) (gradient u x) = 0 := by
  obtain ⟨M, hM, hMb⟩ := exists_scaledCutoff_deriv_bounds (d := d)
  set A : ℝ := ∑ k, (∑ j, |a k j| + 1)
  have hA : 0 ≤ A := by positivity
  set K : ℝ := C₀ * (A * C₁ * M)
  have hK : 0 ≤ K := by positivity
  have hbound : ∀ ρ : ℝ, R ≤ ρ → |∫ x, scaledCutoff ρ x *
      dot (a.mulVec (gradient u x) - f x) (gradient u x)| ≤ K * 4 ^ d * (ρ ^ d)⁻¹ :=
    fun ρ hρR => by
    have hρ : 0 < ρ := by linarith
    rw [integral_scaledCutoff_mul_dot_flux hu hfk hJ hρ, abs_neg, ← Real.norm_eq_abs]
    set K' := K * ((ρ ^ d)⁻¹ * (ρ ^ d)⁻¹)
    have hK' : 0 ≤ K' := by positivity
    have hpt : ∀ x, ‖u x * dot (a.mulVec (gradient u x) - f x) (gradient (scaledCutoff ρ) x)‖ ≤
        (Metric.closedBall (0 : Vec d) (2 * ρ)).indicator (fun _ => K') x := fun x => by
      by_cases hx2 : 2 * ρ < ‖x‖
      · simp only [dot, gradient, coordinateDerivative_scaledCutoff_eq_zero_of_two_mul_lt hρ hx2,
          mul_zero, Finset.sum_const_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hK') x
      by_cases hx1 : ‖x‖ < ρ
      · simp only [dot, gradient, coordinateDerivative_scaledCutoff_eq_zero hρ hx1, mul_zero,
          Finset.sum_const_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hK') x
      push Not at hx1 hx2
      have hxin : x ∈ Metric.closedBall (0 : Vec d) (2 * ρ) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx2
      rw [Set.indicator_of_mem hxin]
      obtain ⟨hfx, hu1, hG1⟩ := hdec ρ hρR x hx1
      have hJ1 : ∀ k, |(a.mulVec (gradient u x) - f x) k| ≤
          (∑ j, |a k j| + 1) * (C₁ * (ρ ^ d)⁻¹) := fun k => by
        rw [Pi.sub_apply, add_mul, one_mul]
        refine (abs_sub _ _).trans (add_le_add ?_ (hfx k))
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG1 j) (abs_nonneg _)
      have hdot : |dot (a.mulVec (gradient u x) - f x) (gradient (scaledCutoff ρ) x)| ≤
          A * (C₁ * (ρ ^ d)⁻¹) * (M * ρ⁻¹) := by
        unfold dot
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [A, Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hJ1 k) ((hMb ρ hρ x).1 k) (abs_nonneg _) (by positivity)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |u x| * |dot (a.mulVec (gradient u x) - f x) (gradient (scaledCutoff ρ) x)|
          ≤ (C₀ * (ρ * (ρ ^ d)⁻¹)) * (A * (C₁ * (ρ ^ d)⁻¹) * (M * ρ⁻¹)) :=
            mul_le_mul hu1 hdot (abs_nonneg _) (by positivity)
        _ = K' := by
            simp only [K', K]
            field_simp
    have hint : Integrable ((Metric.closedBall (0 : Vec d) (2 * ρ)).indicator fun _ => K') :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (integrableOn_const (measure_closedBall_lt_top).ne)
    refine (norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)).trans (le_of_eq ?_)
    rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, smul_eq_mul,
      measureReal_def, Real.volume_pi_closedBall _ (by positivity), ENNReal.toReal_ofReal
        (by positivity), Fintype.card_fin]
    simp only [K']
    field_simp
    ring
  have hlim1 : Tendsto (fun ρ : ℝ => ∫ x, scaledCutoff ρ x *
      dot (a.mulVec (gradient u x) - f x) (gradient u x)) atTop
      (𝓝 (∫ x, dot (a.mulVec (gradient u x) - f x) (gradient u x))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => |dot (a.mulVec (gradient u x) - f x) (gradient u x)|)
      (Eventually.of_forall fun ρ => ((contDiff_scaledCutoff ρ).continuous.aestronglyMeasurable.mul
        hF.aestronglyMeasurable)) (Eventually.of_forall fun ρ => Eventually.of_forall
          fun x => ?_) hF.abs (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledCutoff_nonneg ρ x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (scaledCutoff_le_one ρ x)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (‖x‖ + 1)] with ρ hρ
      rw [scaledCutoff_eq_one (by linarith [norm_nonneg x]) (by linarith), one_mul]
  have hlim2 : Tendsto (fun ρ : ℝ => ∫ x, scaledCutoff ρ x *
      dot (a.mulVec (gradient u x) - f x) (gradient u x)) atTop (𝓝 0) := by
    have hg : Tendsto (fun ρ : ℝ => K * 4 ^ d * (ρ ^ d)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hd.ne')).const_mul (K * 4 ^ d)
      simpa using this
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [eventually_ge_atTop R] with ρ hρR
    rw [Real.norm_eq_abs]
    exact hbound ρ hρR
  exact tendsto_nhds_unique hlim1 hlim2

/-- The energy inequality behind (5.47): if `∫ (āG - f)·G = 0` and `ā` satisfies (5.46), then
`∫ |G|² ≤ ∫ |f|²`, since `|G|² ≤ G·āG = (āG - f)·G + f·G` and `f·G ≤ (|f|² + |G|²)/2`. -/
theorem integral_euclideanSq_le_of_integral_dot_flux_eq_zero {a : Mat d}
    (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ)) {G f : Vec d → Vec d}
    (hGk : ∀ k, Continuous fun x => G x k) (hfk : ∀ k, Continuous fun x => f x k)
    (hG2 : ∀ k, Integrable fun x => G x k ^ 2) (hf2 : ∀ k, Integrable fun x => f x k ^ 2)
    (hF0 : ∫ x, dot (a.mulVec (G x) - f x) (G x) = 0) :
    ∫ x, euclideanSq (G x) ≤ ∫ x, euclideanSq (f x) := by
  have hF := integrable_dot_flux (a := a) hGk hfk hG2 hf2
  have hsqG : ∀ x, euclideanSq (G x) = ∑ k, G x k ^ 2 := fun x => by
    simp [euclideanSq, dot, sq]
  have hsqf : ∀ x, euclideanSq (f x) = ∑ k, f x k ^ 2 := fun x => by
    simp [euclideanSq, dot, sq]
  have hIG : Integrable fun x => euclideanSq (G x) := by
    simp_rw [hsqG]; exact integrable_finsetSum _ fun k _ => hG2 k
  have hIf : Integrable fun x => euclideanSq (f x) := by
    simp_rw [hsqf]; exact integrable_finsetSum _ fun k _ => hf2 k
  have hpt : ∀ x, euclideanSq (G x) ≤ dot (a.mulVec (G x) - f x) (G x) +
      (euclideanSq (f x) + euclideanSq (G x)) / 2 := fun x => by
    have h1 := ha (G x)
    have h2 : dot (G x) (a.mulVec (G x)) =
        dot (a.mulVec (G x) - f x) (G x) + dot (f x) (G x) := by
      simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      rw [sub_add_cancel]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h3 : dot (f x) (G x) ≤ (euclideanSq (f x) + euclideanSq (G x)) / 2 := by
      simp only [dot, euclideanSq]
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (f x k - G x k)]
    linarith
  have hI2 : Integrable fun x => (euclideanSq (f x) + euclideanSq (G x)) / 2 :=
    (hIf.add hIG).div_const 2
  have hmono : ∫ x, euclideanSq (G x) ≤ ∫ x, (dot (a.mulVec (G x) - f x) (G x) +
      (euclideanSq (f x) + euclideanSq (G x)) / 2) := integral_mono hIG (hF.add hI2) hpt
  rw [integral_add hF hI2, hF0, integral_div, integral_add hIf hIG] at hmono
  linarith

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

/-- The components of `∇u` are in `L²(ℝᵈ)`. -/
theorem integrable_sq_coordinateDerivative_constantCoefficientPotential {f : Vec d → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (k : Fin d) :
    Integrable fun x => coordinateDerivative k (constantCoefficientPotential a f) x ^ 2 := by
  obtain ⟨R, hR, hfR⟩ := exists_support_euclideanNorm_le hfc
  obtain ⟨C, hC0, hC⟩ := exists_abs_coordinateDerivative_constantCoefficientPotential_le hd hsym ha
  set F1 := ∫ y, euclideanNorm (f y)
  have hu := contDiff_constantCoefficientPotential hd hsym ha hf hfc
  refine integrable_of_abs_le_rpow hd
    ((continuous_coordinateDerivative (hu.of_le (by simp)) k).pow 2) hR
    (A := (C * F1) ^ 2) fun x hx => ?_
  have h1 := hC f hf.continuous hfc R hR hfR x hx k
  have hxpos : 0 < euclideanNorm x := by linarith
  rw [abs_pow]
  calc |coordinateDerivative k (constantCoefficientPotential a f) x| ^ 2
      ≤ (C * euclideanNorm x ^ (-(d : ℝ)) * F1) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ = (C * F1) ^ 2 * euclideanNorm x ^ (-(2 * d : ℝ)) := by
        rw [show -(2 * d : ℝ) = -(d : ℝ) * 2 by ring, Real.rpow_mul hxpos.le]
        norm_cast
        ring

/-- `∇u ∈ L²(ℝᵈ)`. -/
theorem memLp_gradient_constantCoefficientPotential {f : Vec d → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    MemLp (gradient (constantCoefficientPotential a f)) 2 volume := by
  have hu := contDiff_constantCoefficientPotential hd hsym ha hf hfc
  refine memLp_pi_iff.2 fun k => ?_
  exact (memLp_two_iff_integrable_sq
    (continuous_coordinateDerivative (hu.of_le (by simp)) k).aestronglyMeasurable).2
    (integrable_sq_coordinateDerivative_constantCoefficientPotential hd hsym ha hf hfc k)

/-- The weak form of `∇·(ā∇u - f) = 0`. -/
theorem hasWeakDivergence_constantCoefficientPotential {f : Vec d → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    HasWeakDivergence Set.univ
      (fun x => a.mulVec (gradient (constantCoefficientPotential a f) x) - f x) (fun _ => 0) := by
  set u := constantCoefficientPotential a f
  have hu := contDiff_constantCoefficientPotential hd hsym ha hf hfc
  set J : Vec d → Vec d := fun x => a.mulVec (gradient u x) - f x
  have hJ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) fun x => J x j := fun j => by
    simp only [J, Pi.sub_apply, Matrix.mulVec, dotProduct, gradient]
    exact (ContDiff.sum fun k _ => contDiff_const.mul (contDiff_coordinateDerivative hu k)).sub
      (contDiff_pi.1 hf j)
  refine ⟨fun j => (hJ j).continuous.locallyIntegrable.locallyIntegrableOn _,
    locallyIntegrable_const 0 |>.locallyIntegrableOn _, fun φ hφ => ?_⟩
  simp only [zero_mul, integral_zero, neg_zero, Measure.restrict_univ]
  have hdivJ : ∀ x, ∑ j, coordinateDerivative j (fun y => J y j) x = 0 := fun x => by
    have e : ∀ j, coordinateDerivative j (fun y => J y j) x =
        coordinateDerivative j (fun y => (a.mulVec (gradient u y)) j) x -
          coordinateDerivative j (fun y => f y j) x := fun j => by
      have h1 : DifferentiableAt ℝ (fun y => (a.mulVec (gradient u y)) j) x := by
        have := (hJ j).add (contDiff_pi.1 hf j)
        simp only [J, Pi.sub_apply, sub_add_cancel] at this
        exact (this.differentiable (by simp)) x
      have h2 : DifferentiableAt ℝ (fun y => f y j) x :=
        ((contDiff_pi.1 hf j).differentiable (by simp)) x
      unfold coordinateDerivative
      rw [show (fun y => J y j) = fun y => (a.mulVec (gradient u y)) j - f y j from rfl,
        fderiv_fun_sub h1 h2]
      rfl
    simp_rw [e]
    rw [Finset.sum_sub_distrib, div_mulVec_gradient_constantCoefficientPotential hd hsym ha hf hfc,
      sub_self]
  have hparts : ∀ j, ∫ x, J x j * coordinateDerivative j φ x =
      -∫ x, coordinateDerivative j (fun y => J y j) x * φ x := fun j => by
    have := setIntegral_mul_coordinateDerivative_of_contDiff (U := Set.univ) (hJ j)
      ⟨hφ.1, hφ.2.1, Set.subset_univ _⟩ j
    simpa only [Measure.restrict_univ] using this
  have hint1 : ∀ j, Integrable fun x => J x j * coordinateDerivative j φ x := fun j =>
    ((hJ j).continuous.mul (continuous_coordinateDerivative (hφ.1.of_le (by simp)) j))
      |>.integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ (unitVector j)).mul_left
  have hint2 : ∀ j, Integrable fun x => coordinateDerivative j (fun y => J y j) x * φ x :=
    fun j => ((continuous_coordinateDerivative ((hJ j).of_le (by simp)) j).mul hφ.1.continuous)
      |>.integrable_of_hasCompactSupport hφ.2.1.mul_left
  calc ∫ x, dot (J x) (gradient φ x) = ∑ j, ∫ x, J x j * coordinateDerivative j φ x := by
        rw [← integral_finsetSum _ fun j _ => hint1 j]
        rfl
    _ = -∫ x, (∑ j, coordinateDerivative j (fun y => J y j) x) * φ x := by
        simp_rw [hparts, Finset.sum_mul]
        rw [integral_finsetSum _ fun j _ => hint2 j, Finset.sum_neg_distrib]
    _ = 0 := by simp [hdivJ]

/-- **Existence of `P_ā f`** for `f ∈ C_c^∞(ℝᵈ; ℝᵈ)`, (5.11): the gradient of the smooth potential
`u` is in `L²` and `∇·(ā∇u - f) = 0`. -/
theorem isHelmholtzProjection_gradient_constantCoefficientPotential {f : Vec d → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    IsHelmholtzProjection a f (gradient (constantCoefficientPotential a f)) := by
  have hu := contDiff_constantCoefficientPotential hd hsym ha hf hfc
  refine ⟨constantCoefficientPotential a f, fun i =>
    ⟨hu.continuous.locallyIntegrable.locallyIntegrableOn _,
    (continuous_coordinateDerivative (hu.of_le (by simp)) i).locallyIntegrable
      |>.locallyIntegrableOn _,
    fun φ hφ => setIntegral_mul_coordinateDerivative_of_contDiff hu hφ i⟩,
    memLp_gradient_constantCoefficientPotential hd hsym ha hf hfc,
    hasWeakDivergence_constantCoefficientPotential hd hsym ha hf hfc⟩

/-- Decay of `u = u^ā_f` and `∇u` on `{‖x‖ ≥ ρ}` for large `ρ`, in the form used by
`integral_dot_flux_eq_zero_of_decay`. -/
theorem exists_decay_constantCoefficientPotential {f : Vec d → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    ∃ R C₀ C₁ : ℝ, 0 < R ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ ρ, R ≤ ρ → ∀ x : Vec d, ρ ≤ ‖x‖ →
      f x = 0 ∧ |constantCoefficientPotential a f x| ≤ C₀ * (ρ * (ρ ^ d)⁻¹) ∧
      ∀ j, |gradient (constantCoefficientPotential a f) x j| ≤ C₁ * (ρ ^ d)⁻¹ := by
  obtain ⟨R, hR, hfR⟩ := exists_support_euclideanNorm_le hfc
  obtain ⟨C₀, hC₀, hC0⟩ := exists_abs_constantCoefficientPotential_le hd hsym ha
  obtain ⟨C₁, hC₁, hC1⟩ := exists_abs_coordinateDerivative_constantCoefficientPotential_le hd hsym
    ha
  have hF1 : 0 ≤ ∫ y, euclideanNorm (f y) :=
    integral_nonneg fun _ => PDE.vecEuclideanNorm_nonneg _
  refine ⟨2 * R, C₀ * ∫ y, euclideanNorm (f y), C₁ * ∫ y, euclideanNorm (f y), by linarith,
    mul_nonneg hC₀ hF1, mul_nonneg hC₁ hF1, fun ρ hρR x hx => ?_⟩
  have hρ : 0 < ρ := by linarith
  have hxE : ρ ≤ euclideanNorm x := hx.trans (norm_le_euclideanNorm' x)
  have hx2R : 2 * R ≤ euclideanNorm x := hρR.trans hxE
  refine ⟨?_, ?_, fun j => ?_⟩
  · by_contra h
    have := hfR x h
    linarith
  · refine (hC0 f hf.continuous hfc R hR hfR x hx2R).trans ?_
    rw [mul_right_comm, ← rpow_one_sub_natCast_eq hρ]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ hxE (by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)) (mul_nonneg hC₀ hF1)
  · refine (hC1 f hf.continuous hfc R hR hfR x hx2R j).trans ?_
    rw [mul_right_comm, ← rpow_neg_natCast_eq hρ]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ hxE (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)) (mul_nonneg hC₁ hF1)

/-- **(5.47)**: `‖P_ā f‖₂ ≤ ‖f‖₂` for `f ∈ C_c^∞`, in squared form: `∫ |∇u|² ≤ ∫ |f|²`.
Testing the equation with `χ_ρ u` and letting `ρ → ∞` (using the decay of `u` and `∇u`) gives
`∫ (ā∇u - f)·∇u = 0`; then (5.46) gives the bound. -/
theorem integral_euclideanSq_gradient_constantCoefficientPotential_le {f : Vec d → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    ∫ x, euclideanSq (gradient (constantCoefficientPotential a f) x) ≤
      ∫ x, euclideanSq (f x) := by
  set u : Vec d → ℝ := constantCoefficientPotential a f
  set G : Vec d → Vec d := gradient u
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := contDiff_constantCoefficientPotential hd hsym ha hf hfc
  have hGk : ∀ k, Continuous fun x => G x k :=
    fun k => continuous_coordinateDerivative (hu.of_le (by simp)) k
  have hG2 : ∀ k, Integrable fun x => G x k ^ 2 :=
    integrable_sq_coordinateDerivative_constantCoefficientPotential hd hsym ha hf hfc
  have hfk : ∀ k, Continuous fun x => f x k := fun k => (contDiff_pi.1 hf k).continuous
  have hf2 : ∀ k, Integrable fun x => f x k ^ 2 := fun k => by
    have hc : HasCompactSupport fun x => f x k * f x k :=
      (hasCompactSupport_apply_of hfc k).mul_left
    have hI : Integrable fun x => f x k * f x k :=
      ((hfk k).mul (hfk k)).integrable_of_hasCompactSupport hc
    simpa only [sq] using hI
  obtain ⟨R, C₀, C₁, hR, hC₀, hC₁, hdec⟩ :=
    exists_decay_constantCoefficientPotential hd hsym ha hf hfc
  have hF : Integrable fun x => dot (a.mulVec (G x) - f x) (G x) :=
    integrable_dot_flux hGk hfk hG2 hf2
  have hJ : HasWeakDivergence Set.univ (fun x => a.mulVec (G x) - f x) (fun _ => 0) :=
    hasWeakDivergence_constantCoefficientPotential hd hsym ha hf hfc
  have hdec' : ∀ ρ, R ≤ ρ → ∀ x : Vec d, ρ ≤ ‖x‖ → (∀ k, |f x k| ≤ C₁ * (ρ ^ d)⁻¹) ∧
      |u x| ≤ C₀ * (ρ * (ρ ^ d)⁻¹) ∧ ∀ j, |gradient u x j| ≤ C₁ * (ρ ^ d)⁻¹ :=
    fun ρ hρ x hx => by
      obtain ⟨h0, h1, h2⟩ := hdec ρ hρ x hx
      refine ⟨fun k => ?_, h1, h2⟩
      rw [h0, Pi.zero_apply, abs_zero]
      exact mul_nonneg hC₁ (inv_nonneg.2 (pow_nonneg (by linarith) _))
  have hF0 : ∫ x, dot (a.mulVec (G x) - f x) (G x) = 0 :=
    integral_dot_flux_eq_zero_of_decay (u := u) hd hu hfk hF hJ hR hC₀ hC₁ hdec'
  exact integral_euclideanSq_le_of_integral_dot_flux_eq_zero ha hGk hfk hG2 hf2 hF0

end Energy

section Uniqueness

/-- The operator `Lψ = ∑ⱼₖ āⱼₖ ∂ⱼ∂ₖψ = ∇·ā∇ψ` on smooth functions. -/
def constCoeffOperator (a : Mat d) (ψ : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ j, ∑ k, a j k * coordinateDerivative j (coordinateDerivative k ψ) x

theorem contDiff_constCoeffOperator (a : Mat d) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (constCoeffOperator a ψ) :=
  ContDiff.sum fun j _ => ContDiff.sum fun k _ => contDiff_const.mul
    (contDiff_coordinateDerivative (contDiff_coordinateDerivative hψ k) j)

theorem isSpatialTest_constCoeffOperator (a : Mat d) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest Set.univ ψ) : IsSpatialTest Set.univ (constCoeffOperator a ψ) :=
  ⟨contDiff_constCoeffOperator a hψ.1, HasCompactSupport.intro hψ.2.1.isCompact fun x hx => by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    have hx' : x ∉ tsupport (coordinateDerivative k ψ) := fun h =>
      hx (PDE.tsupport_euclideanCoordDeriv_subset_tsupport k ψ h)
    rw [coordinateDerivative_eq_zero_of_notMem_tsupport hx' j, mul_zero], Set.subset_univ _⟩

/-- **Very weak `ā`-harmonicity of the components of `G`**: if `G` is the weak gradient of `w`
and `∫ āG·∇ψ = 0` for all tests, then `∫ Gᵢ Lψ = 0` for all tests. -/
private theorem integral_mul_constCoeffOperator_eq_zero {a : Mat d} (hsym : a.IsSymm)
    {w : Vec d → ℝ} {G : Vec d → Vec d} (hw : HasWeakGradient Set.univ w G)
    (hG : ∀ ψ, IsSpatialTest Set.univ ψ → ∫ x, dot (a.mulVec (G x)) (gradient ψ x) = 0)
    (i : Fin d) {ψ : Vec d → ℝ} (hψ : IsSpatialTest Set.univ ψ) :
    ∫ x, G x i * constCoeffOperator a ψ x = 0 := by
  have hT : ∀ k, IsSpatialTest Set.univ (coordinateDerivative k (coordinateDerivative i ψ)) :=
    fun k => isSpatialTest_coordinateDerivative (isSpatialTest_coordinateDerivative hψ i) k
  have hwk : ∀ (j : Fin d) (φ : Vec d → ℝ), IsSpatialTest Set.univ φ →
      ∫ x, w x * coordinateDerivative j φ x = -∫ x, G x j * φ x := fun j φ hφ => by
    simpa only [Measure.restrict_univ] using (hw j).2.2 φ hφ
  have hiL : coordinateDerivative i (constCoeffOperator a ψ) = fun x => ∑ j, ∑ k, a j k *
      coordinateDerivative j (coordinateDerivative k (coordinateDerivative i ψ)) x := by
    funext x
    have hdiff : ∀ {h : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) h → Differentiable ℝ h :=
      fun hh => hh.differentiable (by simp)
    have e1 := coordinateDerivative_sum_const_mul Finset.univ (fun _ => (1 : ℝ))
      (G := fun j x => ∑ k, a j k * coordinateDerivative j (coordinateDerivative k ψ) x)
      (fun j => hdiff (ContDiff.sum fun k _ => contDiff_const.mul
        (contDiff_coordinateDerivative (contDiff_coordinateDerivative hψ.1 k) j))) i x
    simp only [one_mul] at e1
    unfold constCoeffOperator
    rw [e1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coordinateDerivative_sum_const_mul Finset.univ (a j)
      (G := fun k x => coordinateDerivative j (coordinateDerivative k ψ) x)
      (fun k => hdiff (contDiff_coordinateDerivative (contDiff_coordinateDerivative hψ.1 k) j))
      i x]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coordinateDerivative_comm (contDiff_coordinateDerivative hψ.1 k) i j,
      coordinateDerivative_comm hψ.1 i k]
  have hint : ∀ j k, Integrable fun x =>
      w x * coordinateDerivative j (coordinateDerivative k (coordinateDerivative i ψ)) x :=
    fun j k => by
      have := integrableOn_mul_spatialTest (hw j).1 (isSpatialTest_coordinateDerivative (hT k) j)
      simpa only [integrableOn_univ] using this
  have hintG : ∀ j k, Integrable fun x =>
      G x j * coordinateDerivative k (coordinateDerivative i ψ) x := fun j k => by
    have := integrableOn_mul_spatialTest (hw j).2.1 (hT k)
    simpa only [integrableOn_univ] using this
  have h1 := hwk i _ (isSpatialTest_constCoeffOperator a hψ)
  rw [hiL] at h1
  beta_reduce at h1
  have hsy : ∀ j k, a k j = a j k := fun j k => by
    have := congrFun (congrFun hsym j) k
    simpa [Matrix.transpose_apply] using this
  have hint' : ∀ j k, Integrable fun x => w x * (a j k *
      coordinateDerivative j (coordinateDerivative k (coordinateDerivative i ψ)) x) :=
    fun j k => ((hint j k).const_mul (a j k)).congr (Eventually.of_forall fun x => by
      beta_reduce; ring)
  have hterm : ∀ j k, ∫ x, w x * (a j k *
      coordinateDerivative j (coordinateDerivative k (coordinateDerivative i ψ)) x) =
      -(a j k * ∫ x, G x j * coordinateDerivative k (coordinateDerivative i ψ) x) :=
    fun j k => by
      rw [show (fun x => w x * (a j k * coordinateDerivative j
          (coordinateDerivative k (coordinateDerivative i ψ)) x)) = fun x => a j k * (w x *
          coordinateDerivative j (coordinateDerivative k (coordinateDerivative i ψ)) x) from
          funext fun x => by ring, integral_const_mul, hwk j _ (hT k)]
      ring
  have h2 : ∫ x, w x * (∑ j, ∑ k, a j k *
      coordinateDerivative j (coordinateDerivative k (coordinateDerivative i ψ)) x) =
      -∫ x, dot (a.mulVec (G x)) (gradient (coordinateDerivative i ψ) x) := by
    have e0 : (fun x => w x * (∑ j, ∑ k, a j k *
        coordinateDerivative j (coordinateDerivative k (coordinateDerivative i ψ)) x)) =
        fun x => ∑ j, ∑ k, w x * (a j k *
          coordinateDerivative j (coordinateDerivative k (coordinateDerivative i ψ)) x) :=
      funext fun x => by simp only [Finset.mul_sum]
    have e1 : ∀ j, ∫ x, ∑ k, w x * (a j k *
        coordinateDerivative j (coordinateDerivative k (coordinateDerivative i ψ)) x) =
        ∑ k, -(a j k * ∫ x, G x j * coordinateDerivative k (coordinateDerivative i ψ) x) :=
      fun j => by
        rw [integral_finsetSum _ fun k _ => hint' j k]
        exact Finset.sum_congr rfl fun k _ => hterm j k
    have e2 : (fun x => dot (a.mulVec (G x)) (gradient (coordinateDerivative i ψ) x)) =
        fun x => ∑ j, ∑ k, a j k * (G x j * coordinateDerivative k (coordinateDerivative i ψ) x) :=
      funext fun x => by
        simp only [dot, Matrix.mulVec, dotProduct, gradient, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
          rw [hsy j k]; ring
    have e3 : ∀ j, ∫ x, ∑ k, a j k * (G x j * coordinateDerivative k
        (coordinateDerivative i ψ) x) =
        ∑ k, a j k * ∫ x, G x j * coordinateDerivative k (coordinateDerivative i ψ) x :=
      fun j => by
        rw [integral_finsetSum _ fun k _ => (hintG j k).const_mul (a j k)]
        exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    rw [e0, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint' j k, e2,
      integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
        (hintG j k).const_mul (a j k)]
    simp only [e1, e3, Finset.sum_neg_distrib]
  have h3 := hG _ (isSpatialTest_coordinateDerivative hψ i)
  rw [h2, h3, neg_zero] at h1
  linarith

private theorem coordinateDerivative_fun_mul_of_contDiff {φ ψ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (k : Fin d) :
    coordinateDerivative k (fun x => φ x * ψ x) =
      fun x => coordinateDerivative k φ x * ψ x + φ x * coordinateDerivative k ψ x := by
  funext x
  unfold coordinateDerivative
  rw [fderiv_fun_mul ((hφ.differentiable (by simp)) x) ((hψ.differentiable (by simp)) x)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `L(φψ) = φ Lψ + ψ Lφ + ∑ⱼₖ āⱼₖ (∂ₖφ ∂ⱼψ + ∂ⱼφ ∂ₖψ)`. -/
private theorem constCoeffOperator_mul (a : Mat d) {φ ψ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (x : Vec d) :
    constCoeffOperator a (fun x => φ x * ψ x) x =
      φ x * constCoeffOperator a ψ x + (ψ x * constCoeffOperator a φ x +
        ∑ j, ∑ k, a j k * (coordinateDerivative k φ x * coordinateDerivative j ψ x +
          coordinateDerivative j φ x * coordinateDerivative k ψ x)) := by
  have hD : ∀ {h : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) h → ∀ k,
      ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative k h) := fun hh k =>
    contDiff_coordinateDerivative hh k
  have e : ∀ j k, coordinateDerivative j (coordinateDerivative k (fun x => φ x * ψ x)) x =
      coordinateDerivative j (coordinateDerivative k φ) x * ψ x +
        coordinateDerivative k φ x * coordinateDerivative j ψ x +
        (coordinateDerivative j φ x * coordinateDerivative k ψ x +
          φ x * coordinateDerivative j (coordinateDerivative k ψ) x) := fun j k => by
    rw [coordinateDerivative_fun_mul_of_contDiff hφ hψ k]
    have h1 := coordinateDerivative_fun_mul_of_contDiff (hD hφ k) hψ j
    have h2 := coordinateDerivative_fun_mul_of_contDiff hφ (hD hψ k) j
    have hs : DifferentiableAt ℝ (fun x => coordinateDerivative k φ x * ψ x) x :=
      (((hD hφ k).mul hψ).differentiable (by simp)) x
    have ht : DifferentiableAt ℝ (fun x => φ x * coordinateDerivative k ψ x) x :=
      ((hφ.mul (hD hψ k)).differentiable (by simp)) x
    have := congrFun h1 x
    have := congrFun h2 x
    unfold coordinateDerivative at *
    rw [fderiv_fun_add hs ht, add_apply]
    simp_all
  unfold constCoeffOperator
  simp_rw [e, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem not_isFiniteMeasure_volume (hd : 0 < d) :
    ¬ IsFiniteMeasure (volume : Measure (Vec d)) := by
  intro h
  have hlt := measure_lt_top (volume : Measure (Vec d)) Set.univ
  set T := (volume (Set.univ : Set (Vec d))).toReal
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hle := measure_mono (μ := (volume : Measure (Vec d)))
    (Set.subset_univ (Metric.closedBall (0 : Vec d) (T + 1)))
  rw [Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin] at hle
  have h1 := (ENNReal.ofReal_le_iff_le_toReal hlt.ne).1 hle
  have h2 : 2 * (T + 1) ≤ (2 * (T + 1)) ^ d := le_self_pow₀ (by linarith) hd.ne'
  linarith

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

/-- **Liouville step**: a function `g ∈ L²(ℝᵈ)` with `∫ g Lψ = 0` for all tests has zero weak
gradient. For a test `χ`, the potential `v` of `χ eₘ` solves `Lv = ∂ₘχ`, so
`∫ g ∂ₘχ = ∫ g L(χ_ρ v) - ∫ g E_ρ = -∫ g E_ρ` with `E_ρ = L(χ_ρ v) - χ_ρ Lv` supported in
`ρ ≤ ‖x‖ ≤ 2ρ` and `O(ρ^{-d-1})` there; hence `|∫ g ∂ₘχ| ≤ ½ ∫_{‖x‖ ≥ ρ} g² + ½ ∫ E_ρ² → 0`. -/
theorem integral_mul_coordinateDerivative_eq_zero_of_veryWeak {g : Vec d → ℝ}
    (hg : MemLp g 2 volume)
    (hharm : ∀ ψ, IsSpatialTest Set.univ ψ → ∫ x, g x * constCoeffOperator a ψ x = 0)
    (m : Fin d) {χ : Vec d → ℝ} (hχ : IsSpatialTest Set.univ χ) :
    ∫ x, g x * coordinateDerivative m χ x = 0 := by
  have hgl : LocallyIntegrable g volume := hg.locallyIntegrable (by norm_num)
  have hg2 : Integrable fun x => g x ^ 2 := hg.integrable_sq
  set F : Vec d → Vec d := fun y => χ y • unitVector m
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := hχ.1.smul contDiff_const
  have hFc : HasCompactSupport F := hχ.2.1.smul_right
  set v := constantCoefficientPotential a F
  have hv := contDiff_constantCoefficientPotential hd hsym ha hF hFc
  have hLv : ∀ x, constCoeffOperator a v x = coordinateDerivative m χ x := fun x => by
    have h := div_mulVec_gradient_constantCoefficientPotential hd hsym ha hF hFc x
    simp only [coordinateDerivative_mulVec_gradient hv] at h
    unfold constCoeffOperator
    rw [h]
    have e : ∀ j, coordinateDerivative j (fun y => F y j) x =
        (unitVector m : Vec d) j * coordinateDerivative j χ x := fun j => by
      unfold coordinateDerivative
      simp only [F, Pi.smul_apply, smul_eq_mul]
      rw [fderiv_mul_const ((hχ.1.differentiable (by simp)) x)]
      simp
    simp_rw [e]
    simp [unitVector, Pi.single_apply]
  obtain ⟨R, hR, hFR⟩ := exists_support_euclideanNorm_le hFc
  have hχR : ∀ y, χ y ≠ 0 → euclideanNorm y ≤ R := fun y hy => hFR y fun h => hy (by
    have := congrFun h m
    simpa [F, unitVector] using this)
  obtain ⟨C₀, hC₀, hC0⟩ := exists_abs_constantCoefficientPotential_le hd hsym ha
  obtain ⟨C₁, hC₁, hC1⟩ := exists_abs_coordinateDerivative_constantCoefficientPotential_le hd hsym
    ha
  obtain ⟨M, hM, hMb⟩ := exists_scaledCutoff_deriv_bounds (d := d)
  set F1 := ∫ y, euclideanNorm (F y)
  have hF1 : 0 ≤ F1 := integral_nonneg fun _ => PDE.vecEuclideanNorm_nonneg _
  set A : ℝ := ∑ j, ∑ k, |a j k|
  have hA : 0 ≤ A := by positivity
  set K : ℝ := C₀ * F1 * (A * M) + A * (2 * (M * (C₁ * F1)))
  have hK : 0 ≤ K := by positivity
  set E : ℝ → Vec d → ℝ := fun ρ x => v x * constCoeffOperator a (scaledCutoff ρ) x +
    ∑ j, ∑ k, a j k * (coordinateDerivative k (scaledCutoff ρ) x * coordinateDerivative j v x +
      coordinateDerivative j (scaledCutoff ρ) x * coordinateDerivative k v x)
  have hI1 : Integrable fun x => g x * coordinateDerivative m χ x := by
    have := integrableOn_mul_spatialTest (hgl.locallyIntegrableOn Set.univ)
      (isSpatialTest_coordinateDerivative hχ m)
    rwa [integrableOn_univ] at this
  have hEq : ∀ ρ : ℝ, 2 * R ≤ ρ →
      ∫ x, g x * coordinateDerivative m χ x = -∫ x, g x * E ρ x := fun ρ hρR => by
    have hρ : 0 < ρ := by linarith
    have hψ : IsSpatialTest Set.univ (fun x => scaledCutoff ρ x * v x) :=
      ⟨(contDiff_scaledCutoff ρ).mul hv, (hasCompactSupport_scaledCutoff hρ).mul_right,
        Set.subset_univ _⟩
    have hL : ∀ x, constCoeffOperator a (fun x => scaledCutoff ρ x * v x) x =
        coordinateDerivative m χ x + E ρ x := fun x => by
      rw [constCoeffOperator_mul a (contDiff_scaledCutoff ρ) hv x, hLv x]
      have h1 : scaledCutoff ρ x * coordinateDerivative m χ x = coordinateDerivative m χ x := by
        by_cases hx : coordinateDerivative m χ x = 0
        · simp [hx]
        · have hxs : x ∈ tsupport χ := by
            by_contra h
            exact hx (coordinateDerivative_eq_zero_of_notMem_tsupport h m)
          have hxR := tsupport_subset_of_forall hχR hxs
          simp only [Set.mem_ofPred_eq] at hxR
          rw [scaledCutoff_eq_one hρ ((norm_le_euclideanNorm' x).trans (by linarith)), one_mul]
      rw [h1]
    have hIL : Integrable fun x =>
        g x * constCoeffOperator a (fun x => scaledCutoff ρ x * v x) x := by
      have := integrableOn_mul_spatialTest (hgl.locallyIntegrableOn Set.univ)
        (isSpatialTest_constCoeffOperator a hψ)
      rwa [integrableOn_univ] at this
    have hI2 : Integrable fun x => g x * E ρ x :=
      (hIL.sub hI1).congr (Eventually.of_forall fun x => by simp only [hL, Pi.sub_apply]; ring)
    have h0 := hharm _ hψ
    simp_rw [hL, mul_add] at h0
    rw [integral_add hI1 hI2] at h0
    linarith
  -- the error term vanishes for `‖x‖ < ρ` and `‖x‖ > 2ρ`, and is `O(ρ^{-d-1})` in between
  have hE0 : ∀ ρ : ℝ, 0 < ρ → ∀ x : Vec d, (‖x‖ < ρ ∨ 2 * ρ < ‖x‖) → E ρ x = 0 :=
    fun ρ hρ x hx => by
      have hD : ∀ k, coordinateDerivative k (scaledCutoff ρ) x = 0 := fun k =>
        hx.elim (fun h => coordinateDerivative_scaledCutoff_eq_zero hρ h k)
          (fun h => coordinateDerivative_scaledCutoff_eq_zero_of_two_mul_lt hρ h k)
      have hDD : ∀ j k, coordinateDerivative j (coordinateDerivative k (scaledCutoff ρ)) x = 0 :=
        fun j k => by
          have hev : coordinateDerivative k (scaledCutoff (d := d) ρ) =ᶠ[𝓝 x] fun _ => 0 := by
            rcases hx with h | h
            · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
              exact coordinateDerivative_scaledCutoff_eq_zero hρ hy k
            · filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
              exact coordinateDerivative_scaledCutoff_eq_zero_of_two_mul_lt hρ hy k
          show fderiv ℝ (coordinateDerivative k (scaledCutoff ρ)) x (unitVector j) = 0
          rw [hev.fderiv_eq]
          simp
      simp [E, constCoeffOperator, hD, hDD]
  have hEb : ∀ ρ : ℝ, 2 * R ≤ ρ → ∀ x : Vec d, |E ρ x| ≤ K * ((ρ ^ d)⁻¹ * ρ⁻¹) :=
    fun ρ hρR x => by
      have hρ : 0 < ρ := by linarith
      by_cases hx1 : ‖x‖ < ρ
      · rw [hE0 ρ hρ x (Or.inl hx1), abs_zero]; positivity
      push Not at hx1
      have hxE : ρ ≤ euclideanNorm x := hx1.trans (norm_le_euclideanNorm' x)
      have hx2R : 2 * R ≤ euclideanNorm x := hρR.trans hxE
      have hv1 : |v x| ≤ C₀ * F1 * (ρ * (ρ ^ d)⁻¹) := by
        refine (hC0 F hF.continuous hFc R hR hFR x hx2R).trans ?_
        rw [mul_right_comm, ← rpow_one_sub_natCast_eq hρ]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ hxE (by
          have : (1 : ℝ) ≤ d := by exact_mod_cast hd
          linarith)) (by positivity)
      have hv2 : ∀ j, |coordinateDerivative j v x| ≤ C₁ * F1 * (ρ ^ d)⁻¹ := fun j => by
        refine (hC1 F hF.continuous hFc R hR hFR x hx2R j).trans ?_
        rw [mul_right_comm, ← rpow_neg_natCast_eq hρ]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ hxE (by
          have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
          linarith)) (by positivity)
      have hLχ : |constCoeffOperator a (scaledCutoff ρ) x| ≤ A * (M * ρ⁻¹ ^ 2) := by
        unfold constCoeffOperator
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [A, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hMb ρ hρ x).2 j k) (abs_nonneg _)
      have hcross : |∑ j, ∑ k, a j k * (coordinateDerivative k (scaledCutoff ρ) x *
          coordinateDerivative j v x + coordinateDerivative j (scaledCutoff ρ) x *
            coordinateDerivative k v x)| ≤ A * (2 * (M * ρ⁻¹ * (C₁ * F1 * (ρ ^ d)⁻¹))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        simp only [A, Finset.sum_mul]
        refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
        rw [abs_mul, abs_mul, two_mul]
        exact add_le_add (mul_le_mul ((hMb ρ hρ x).1 k) (hv2 j) (abs_nonneg _) (by positivity))
          (mul_le_mul ((hMb ρ hρ x).1 j) (hv2 k) (abs_nonneg _) (by positivity))
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      calc |v x| * |constCoeffOperator a (scaledCutoff ρ) x| + |∑ j, ∑ k, a j k *
            (coordinateDerivative k (scaledCutoff ρ) x * coordinateDerivative j v x +
              coordinateDerivative j (scaledCutoff ρ) x * coordinateDerivative k v x)|
          ≤ C₀ * F1 * (ρ * (ρ ^ d)⁻¹) * (A * (M * ρ⁻¹ ^ 2)) +
              A * (2 * (M * ρ⁻¹ * (C₁ * F1 * (ρ ^ d)⁻¹))) :=
            add_le_add (mul_le_mul hv1 hLχ (abs_nonneg _) (by positivity)) hcross
        _ = K * ((ρ ^ d)⁻¹ * ρ⁻¹) := by
            simp only [K]
            field_simp
  -- the two tails
  set T1 : ℝ → ℝ := fun ρ => ∫ x, {x : Vec d | ρ ≤ ‖x‖}.indicator (fun x => g x ^ 2) x
  have hT1 : Tendsto T1 atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := volume)
      (F := fun ρ x => {x : Vec d | ρ ≤ ‖x‖}.indicator (fun x => g x ^ 2) x)
      (f := fun _ => (0 : ℝ)) (fun x => g x ^ 2)
      (Eventually.of_forall fun ρ => (hg2.indicator (measurableSet_le measurable_const
        measurable_norm)).aestronglyMeasurable)
      (Eventually.of_forall fun ρ => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        by_cases hx : x ∈ {x : Vec d | ρ ≤ ‖x‖}
        · rw [Set.indicator_of_mem hx, abs_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem hx, abs_zero]; exact sq_nonneg _) hg2
      (Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop ‖x‖] with ρ hρ
        rw [Set.indicator_of_notMem (by simpa using hρ)])
    simpa using this
  set T2 : ℝ → ℝ := fun ρ => K ^ 2 * 4 ^ d * ((ρ ^ d)⁻¹ * ρ⁻¹ ^ 2)
  have hT2 : Tendsto T2 atTop (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ => (ρ ^ d)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hd.ne')
    have h2 : Tendsto (fun ρ : ℝ => ρ⁻¹ ^ 2) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero : Tendsto (fun ρ : ℝ => ρ⁻¹) atTop (𝓝 0)).pow 2
      simpa using this
    have := (h1.mul h2).const_mul (K ^ 2 * 4 ^ d)
    simpa [T2] using this
  have hfinal : ∀ ρ : ℝ, 2 * R ≤ ρ →
      |∫ x, g x * coordinateDerivative m χ x| ≤ (T1 ρ + T2 ρ) / 2 := fun ρ hρR => by
    have hρ : 0 < ρ := by linarith
    have hEc : Continuous (E ρ) := by
      have hχc := contDiff_scaledCutoff (d := d) ρ
      refine (hv.continuous.mul (contDiff_constCoeffOperator a hχc).continuous).add ?_
      refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        continuous_const.mul ?_
      have hc : ∀ {h : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) h → ∀ k,
          Continuous (coordinateDerivative k h) := fun hh k =>
        continuous_coordinateDerivative (hh.of_le (by simp)) k
      exact ((hc hχc k).mul (hc hv j)).add ((hc hχc j).mul (hc hv k))
    set B : ℝ := K * ((ρ ^ d)⁻¹ * ρ⁻¹)
    have hindB : Integrable ((Metric.closedBall (0 : Vec d) (2 * ρ)).indicator fun _ => B ^ 2) :=
      (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (integrableOn_const (measure_closedBall_lt_top).ne)
    have hE2le : ∀ x, E ρ x ^ 2 ≤
        (Metric.closedBall (0 : Vec d) (2 * ρ)).indicator (fun _ => B ^ 2) x := fun x => by
      by_cases hx : 2 * ρ < ‖x‖
      · rw [hE0 ρ hρ x (Or.inr hx)]
        simp [Set.indicator_of_notMem (show x ∉ Metric.closedBall (0 : Vec d) (2 * ρ) by
          rw [Metric.mem_closedBall, dist_zero_right]; exact not_le.2 hx)]
      · rw [Set.indicator_of_mem (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact not_lt.1 hx)]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hEb ρ hρR x) 2
    have hE2 : Integrable fun x => E ρ x ^ 2 :=
      hindB.mono' (hEc.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hE2le x)
    have hE2int : ∫ x, E ρ x ^ 2 ≤ T2 ρ := by
      refine (integral_mono hE2 hindB hE2le).trans (le_of_eq ?_)
      rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet, smul_eq_mul,
        measureReal_def, Real.volume_pi_closedBall _ (by positivity), ENNReal.toReal_ofReal
          (by positivity), Fintype.card_fin]
      simp only [T2, B]
      field_simp
      ring
    have hT1i : Integrable fun x => {x : Vec d | ρ ≤ ‖x‖}.indicator (fun x => g x ^ 2) x :=
      hg2.indicator (measurableSet_le measurable_const measurable_norm)
    have hI : Integrable fun x =>
        ({x : Vec d | ρ ≤ ‖x‖}.indicator (fun x => g x ^ 2) x + E ρ x ^ 2) / 2 :=
      (hT1i.add hE2).div_const 2
    have hbd : ‖∫ x, g x * E ρ x‖ ≤
        ∫ x, ({x : Vec d | ρ ≤ ‖x‖}.indicator (fun x => g x ^ 2) x + E ρ x ^ 2) / 2 := by
      refine norm_integral_le_of_norm_le hI (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : ‖x‖ < ρ
      · rw [hE0 ρ hρ x (Or.inl hx), abs_zero, mul_zero]
        exact div_nonneg (add_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) x)
          (sq_nonneg _)) (by norm_num)
      · rw [Set.indicator_of_mem (show x ∈ {x : Vec d | ρ ≤ ‖x‖} from not_lt.1 hx)]
        nlinarith [sq_nonneg (|g x| - |E ρ x|), sq_abs (g x), sq_abs (E ρ x)]
    rw [integral_div, integral_add hT1i hE2] at hbd
    rw [hEq ρ hρR, abs_neg, ← Real.norm_eq_abs]
    linarith
  have hlim : Tendsto (fun ρ => (T1 ρ + T2 ρ) / 2) atTop (𝓝 0) := by
    simpa using (hT1.add hT2).div_const 2
  have := ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (2 * R)] with ρ hρ using hfinal ρ hρ)
  exact abs_nonpos_iff.1 this

/-- **Uniqueness of `P_ā f`** (Liouville): two fields `G₁, G₂` with `IsHelmholtzProjection ā f Gᵢ`
agree almost everywhere. The difference `G` is the weak gradient of `w₁ - w₂`, `G ∈ L²` and
`∫ āG·∇ψ = 0`; its components are very weakly `ā`-harmonic, hence have zero weak gradient, hence
are constants in `L²(ℝᵈ)`, hence vanish. -/
theorem ae_eq_of_isHelmholtzProjection {f G₁ G₂ : Vec d → Vec d}
    (h₁ : IsHelmholtzProjection a f G₁) (h₂ : IsHelmholtzProjection a f G₂) :
    G₁ =ᵐ[volume] G₂ := by
  obtain ⟨w₁, hw₁, hL₁, hD₁⟩ := h₁
  obtain ⟨w₂, hw₂, hL₂, hD₂⟩ := h₂
  set G : Vec d → Vec d := G₁ - G₂
  have hw : HasWeakGradient Set.univ (w₁ - w₂) G := fun i => by
    refine ⟨(hw₁ i).1.sub (hw₂ i).1, (hw₁ i).2.1.sub (hw₂ i).2.1, fun φ hφ => ?_⟩
    have i1 := integrableOn_mul_spatialTest (hw₁ i).1 (isSpatialTest_coordinateDerivative hφ i)
    have i2 := integrableOn_mul_spatialTest (hw₂ i).1 (isSpatialTest_coordinateDerivative hφ i)
    have j1 := integrableOn_mul_spatialTest (hw₁ i).2.1 hφ
    have j2 := integrableOn_mul_spatialTest (hw₂ i).2.1 hφ
    have e1 : (fun x => (w₁ - w₂) x * coordinateDerivative i φ x) =
        fun x => w₁ x * coordinateDerivative i φ x - w₂ x * coordinateDerivative i φ x :=
      funext fun x => by simp [sub_mul]
    have e2 : (fun x => G x i * φ x) = fun x => G₁ x i * φ x - G₂ x i * φ x :=
      funext fun x => by simp [G, sub_mul]
    rw [e1, e2, integral_sub i1 i2, integral_sub j1 j2, (hw₁ i).2.2 φ hφ, (hw₂ i).2.2 φ hφ]
    ring
  have hdiv : ∀ ψ, IsSpatialTest Set.univ ψ →
      ∫ x, dot (a.mulVec (G x)) (gradient ψ x) = 0 := fun ψ hψ => by
    have k1 := hD₁.2.2 ψ hψ
    have k2 := hD₂.2.2 ψ hψ
    simp only [zero_mul, integral_zero, neg_zero, Measure.restrict_univ] at k1 k2
    have hint : ∀ {H : Vec d → Vec d}, (∀ k, LocallyIntegrableOn (fun x => H x k) Set.univ volume) →
        Integrable fun x => dot (H x) (gradient ψ x) := fun hH => by
      unfold dot
      refine integrable_finsetSum _ fun k _ => ?_
      have := integrableOn_mul_spatialTest (hH k) (isSpatialTest_coordinateDerivative hψ k)
      rwa [integrableOn_univ] at this
    have e : (fun x => dot (a.mulVec (G x)) (gradient ψ x)) = fun x =>
        dot (a.mulVec (G₁ x) - f x) (gradient ψ x) - dot (a.mulVec (G₂ x) - f x) (gradient ψ x) :=
      funext fun x => by
        simp only [G, dot, Pi.sub_apply, Matrix.mulVec_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, integral_sub (hint hD₁.1) (hint hD₂.1), k1, k2, sub_self]
  have hGL : MemLp G 2 volume := hL₁.sub hL₂
  have hcomp : ∀ i, (fun x => G x i) =ᵐ[volume] fun _ => (0 : ℝ) := fun i => by
    have hgi : MemLp (fun x => G x i) 2 volume := memLp_pi_iff.1 hGL i
    obtain ⟨c, hc⟩ := ae_eq_const_of_zero_weak_gradient (hgi.locallyIntegrable (by norm_num))
      fun m χ hχ => integral_mul_coordinateDerivative_eq_zero_of_veryWeak hd hsym ha hgi
        (fun ψ hψ => integral_mul_constCoeffOperator_eq_zero hsym hw hdiv i hψ) m hχ
    have hc0 : c = 0 := by
      have hint : Integrable (fun _ : Vec d => c ^ 2) :=
        (hgi.integrable_sq).congr (hc.mono fun x hx => by simp only [hx])
      rcases integrable_const_iff.1 hint with h | h
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
      · exact absurd h (not_isFiniteMeasure_volume hd)
    rw [hc0] at hc
    exact hc
  have hall := ae_all_iff.2 hcomp
  filter_upwards [hall] with x hx
  funext i
  have := hx i
  simp only [G, Pi.sub_apply] at this
  linarith

end Uniqueness

end QSH.WhiteNoise
