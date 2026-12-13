import QuantitativeStochasticHomogenization.Ch04.Sec01.UniformGaussianRate
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Sup
import QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24
import QuantitativeStochasticHomogenization.Ch02.Sec03.HomogenizedInverse
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianOfHeatConv
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianBounds
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatTransferIdentity
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevLinearEstimates
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer

/-!
# Proposition 6.2, (6.13): the heat Hessian of the flux at the rate of Proposition 3.21

Armstrong, Kuusi and Mourrat, *Quantitative Stochastic Homogenization and Large-Scale
Regularity*, Proposition 6.2, (6.13) (AKM 15618-15620): "The bound (6.13) is proved by the same
argument as Lemma 6.1, except that instead of appealing to Theorem 4.24 we instead use the
corrector bounds in Proposition 3.21." In Lemma 6.1, Theorem 4.24 enters through (6.11), the bound
of `∫ g_e(y) ∂_j∂_iΦ(t, x − y) dy`. This file proves the analogue of (6.11) from Proposition 3.21:

`|∫ (a(e + ∇φ_e))_k(y) ∂_j∂_iΦ(t, x − y) dy| ≤ C t^{−1−μ/2}` for `√t ≥ X'`, `|x| ≤ √t`,

almost surely, for every unit slope, every `i, j, k` and all such `t, x` at once, with
`X' = O_s(C)`.

Filled gap: (approved lc-coord2 9 Dec 19:56Z, checked lc-chk2 19:49Z). The print does not say how
Proposition 3.21, which tests the flux against Gaussians `Φ_{z,r}` one centre at a time, gives the
Hessian pairing at every `x ∈ B_{√t}`. The argument used here:

* the semigroup identity of Lemma 6.1, Step 3: `∂_j∂_iΦ(t) ∗ g = ∂_j∂_iΦ(t/2) ∗ (Φ(t/2) ∗ g)`
  (`heatHessianConv_add`), and `∫ ∂_j∂_iΦ = 0`, so only `Φ(t/2) ∗ g − āe` enters;
* (3.102) of Proposition 3.21 at the lattice centres `m ∈ ℤ^d` at the scales `r = √(t/2)` and `2r`,
  and the comparison of `Φ_{z,r}` with `Φ_{m,r}` and `Φ_{m,2r}` for `|z − m| ≤ √d`
  (`abs_euclideanHeatKernel_add_sub_le_of_one_le`); at a centre above its own scale, (3.103) at
  that scale gives a polynomial bound (`abs_heatAverage_sub_le_of_lattice`);
* a union bound over the centres: `sup_m X(m)/(1 + |m|)^γ ≤ O_τ(C)`
  (`latticeWeightedSup_bounds`), so that every centre `m` with `(1 + |m|)^γ ≤ r^{1−1/q}` is below
  its scale when `r ≥ X'`, and the Gaussian weight controls the other ones.

The rate is `μ = min(μ(τ), 1)` with `μ(τ)` the rate of `uniformGaussianCorrectorRate` at
`τ = (s + d)/2`; the form `β(d − s)` of (6.13) is a later step.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Gaussian comparisons -/

theorem euclideanSq_add_le_two_mul (w δ : Vec d) :
    euclideanSq (w + δ) ≤ 2 * euclideanSq w + 2 * euclideanSq δ := by
  simp only [euclideanSq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (w i - δ i)]

private theorem enn (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

private theorem euclideanNorm_neg_rate (v : Vec d) : euclideanNorm (-v) = euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

/-- **Shift of the centre of a Gaussian**: `Φ(s, w) ≤ 2^{d/2} e^{|δ|²/(4s)} Φ(2s, w + δ)`. -/
theorem euclideanHeatKernel_le_shift {s : ℝ} (hs : 0 < s) (w δ : Vec d) :
    euclideanHeatKernel s w ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (euclideanSq δ / (4 * s)) *
        euclideanHeatKernel (2 * s) (w + δ) := by
  have hp : (4 * Real.pi * (2 * s)) ^ (-(d : ℝ) / 2) =
      (2 : ℝ) ^ (-(d : ℝ) / 2) * (4 * Real.pi * s) ^ (-(d : ℝ) / 2) := by
    rw [show 4 * Real.pi * (2 * s) = 2 * (4 * Real.pi * s) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
  have htwo : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num), show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  have hexp : Real.exp (-euclideanSq w / (4 * s)) ≤
      Real.exp (euclideanSq δ / (4 * s)) *
        Real.exp (-euclideanSq (w + δ) / (4 * (2 * s))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := euclideanSq_add_le_two_mul w δ
    have key : euclideanSq δ / (4 * s) + -euclideanSq (w + δ) / (4 * (2 * s)) -
        -euclideanSq w / (4 * s) =
        (2 * euclideanSq w + 2 * euclideanSq δ - euclideanSq (w + δ)) / (8 * s) := by
      field_simp
      ring
    have : 0 ≤ (2 * euclideanSq w + 2 * euclideanSq δ - euclideanSq (w + δ)) / (8 * s) :=
      div_nonneg (by linarith) (by positivity)
    linarith
  unfold euclideanHeatKernel
  rw [hp]
  have h0 : 0 ≤ (4 * Real.pi * s) ^ (-(d : ℝ) / 2) := by positivity
  calc (4 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq w / (4 * s))
      ≤ (4 * Real.pi * s) ^ (-(d : ℝ) / 2) * (Real.exp (euclideanSq δ / (4 * s)) *
          Real.exp (-euclideanSq (w + δ) / (4 * (2 * s)))) :=
        mul_le_mul_of_nonneg_left hexp h0
    _ = ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (-(d : ℝ) / 2)) *
          ((4 * Real.pi * s) ^ (-(d : ℝ) / 2) * (Real.exp (euclideanSq δ / (4 * s)) *
            Real.exp (-euclideanSq (w + δ) / (4 * (2 * s))))) := by rw [htwo, one_mul]
    _ = _ := by ring

theorem le_two_mul_exp_sq_div_eight (y : ℝ) : y ≤ 2 * Real.exp (y ^ 2 / 8) := by
  nlinarith [Real.add_one_le_exp (y ^ 2 / 8), sq_nonneg (y / 2 - 1)]

theorem one_add_rpow_le_exp_mul_exp {y p : ℝ} (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (1 + y) ^ p ≤ Real.exp (2 * p ^ 2) * Real.exp (y ^ 2 / 8) := by
  rw [← Real.exp_add]
  calc (1 + y) ^ p ≤ (Real.exp y) ^ p :=
        Real.rpow_le_rpow (by linarith) (by linarith [Real.add_one_le_exp y]) hp
    _ = Real.exp (y * p) := by rw [← Real.exp_mul]
    _ ≤ Real.exp (2 * p ^ 2 + y ^ 2 / 8) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y / 4 - p)])

/-- **Polynomial moments of the heat kernel**:
`Φ(t, w) (1 + |w|/√t)^p ≤ e^{2p²} 2^{d/2} Φ(2t, w)`. -/
theorem euclideanHeatKernel_mul_one_add_rpow_le {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p)
    (w : Vec d) :
    euclideanHeatKernel t w * (1 + euclideanNorm w / Real.sqrt t) ^ p ≤
      Real.exp (2 * p ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * t) w := by
  have hy : 0 ≤ euclideanNorm w / Real.sqrt t :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have h1 := one_add_rpow_le_exp_mul_exp hy hp
  have hsq : (euclideanNorm w / Real.sqrt t) ^ 2 / 8 = euclideanSq w / (8 * t) := by
    rw [div_pow, Real.sq_sqrt ht.le, euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg w)]
    field_simp
  rw [hsq] at h1
  rw [euclideanHeatKernel_eq_two_mul ht w]
  have hK := euclideanHeatKernel_nonneg (by positivity : (0 : ℝ) ≤ 2 * t) w
  have hE : Real.exp (-euclideanSq w / (8 * t)) * Real.exp (euclideanSq w / (8 * t)) = 1 := by
    rw [← Real.exp_add, show -euclideanSq w / (8 * t) + euclideanSq w / (8 * t) = 0 by ring,
      Real.exp_zero]
  calc (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-euclideanSq w / (8 * t)) *
        euclideanHeatKernel (2 * t) w * (1 + euclideanNorm w / Real.sqrt t) ^ p
      ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-euclideanSq w / (8 * t)) *
          euclideanHeatKernel (2 * t) w *
          (Real.exp (2 * p ^ 2) * Real.exp (euclideanSq w / (8 * t))) :=
        mul_le_mul_of_nonneg_left h1
          (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hK)
    _ = Real.exp (2 * p ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * t) w *
          (Real.exp (-euclideanSq w / (8 * t)) * Real.exp (euclideanSq w / (8 * t))) := by
        ring
    _ = _ := by rw [hE, mul_one]

/-- The constant of the transport of a Gaussian by at most `√d`. -/
def gaussianTransportConst (d : ℕ) : ℝ :=
  Real.sqrt d * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 * Real.exp (d / 8)

theorem gaussianTransportConst_nonneg (d : ℕ) : 0 ≤ gaussianTransportConst d := by
  unfold gaussianTransportConst
  positivity

/-- **Transport of a Gaussian by at most `√d`**: for `r ≥ 1` and `|δ|² ≤ d`,
`|Φ(r², v + δ) − Φ(r², v)| ≤ C r⁻¹ Φ(4r², v)`, by the mean value theorem along the segment. -/
theorem abs_euclideanHeatKernel_add_sub_le_of_one_le {r : ℝ} (hr : 1 ≤ r) (v δ : Vec d)
    (hδ : euclideanSq δ ≤ d) :
    |euclideanHeatKernel (r ^ 2) (v + δ) - euclideanHeatKernel (r ^ 2) v| ≤
      gaussianTransportConst d / r * euclideanHeatKernel (4 * r ^ 2) v := by
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hdiff : Differentiable ℝ (euclideanHeatKernel (d := d) (r ^ 2)) :=
    (contDiff_euclideanHeatKernel (r ^ 2)).differentiable (by simp)
  set g : ℝ → ℝ := fun θ => euclideanHeatKernel (r ^ 2) (v + θ • δ) with hg
  set g' : ℝ → ℝ := fun θ => fderiv ℝ (euclideanHeatKernel (d := d) (r ^ 2)) (v + θ • δ) δ
    with hg'
  have hderiv : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := by
    intro θ
    have h1 : HasDerivAt (fun θ : ℝ => v + θ • δ) δ θ := by
      simpa using ((hasDerivAt_id θ).smul_const δ).const_add v
    exact (hdiff (v + θ • δ)).hasFDerivAt.comp_hasDerivAt θ h1
  have hδn : euclideanNorm δ ≤ Real.sqrt d := Real.sqrt_le_sqrt hδ
  have hbound : ∀ θ ∈ Ico (0 : ℝ) 1, ‖g' θ‖ ≤
      gaussianTransportConst d / r * euclideanHeatKernel (4 * r ^ 2) v := by
    intro θ hθ
    set u := v + θ • δ with hu
    have hΦu := euclideanHeatKernel_nonneg hr2.le (d := d) u
    have hfd : g' θ = euclideanHeatKernel (r ^ 2) u * (-(1 / (2 * r ^ 2)) * dot u δ) := by
      simp only [hg']
      rw [fderiv_euclideanHeatKernel]
      rfl
    have hdot : |dot u δ| ≤ euclideanNorm u * Real.sqrt d :=
      (BaseExponent.abs_dot_le u δ).trans
        (mul_le_mul_of_nonneg_left hδn (Real.sqrt_nonneg _))
    have hnorm : ‖g' θ‖ ≤
        euclideanHeatKernel (r ^ 2) u * euclideanNorm u * Real.sqrt d / (2 * r ^ 2) := by
      rw [hfd, Real.norm_eq_abs, abs_mul, abs_of_nonneg hΦu, abs_mul, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * r ^ 2))]
      calc euclideanHeatKernel (r ^ 2) u * (1 / (2 * r ^ 2) * |dot u δ|)
          ≤ euclideanHeatKernel (r ^ 2) u *
              (1 / (2 * r ^ 2) * (euclideanNorm u * Real.sqrt d)) := by gcongr
        _ = _ := by ring
    have hU : euclideanHeatKernel (r ^ 2) u * euclideanNorm u ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * r) * euclideanHeatKernel (2 * r ^ 2) u := by
      have h1 := le_two_mul_exp_sq_div_eight (euclideanNorm u / r)
      have hsq : (euclideanNorm u / r) ^ 2 / 8 = euclideanSq u / (8 * r ^ 2) := by
        rw [div_pow, euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg u)]
        field_simp
      rw [hsq] at h1
      have h2 : euclideanNorm u ≤ 2 * r * Real.exp (euclideanSq u / (8 * r ^ 2)) := by
        have := mul_le_mul_of_nonneg_left h1 hr0.le
        calc euclideanNorm u = r * (euclideanNorm u / r) := by field_simp
          _ ≤ r * (2 * Real.exp (euclideanSq u / (8 * r ^ 2))) := this
          _ = _ := by ring
      have hK := euclideanHeatKernel_nonneg (by positivity : (0 : ℝ) ≤ 2 * r ^ 2) u
      have hE : Real.exp (-euclideanSq u / (8 * r ^ 2)) *
          Real.exp (euclideanSq u / (8 * r ^ 2)) = 1 := by
        rw [← Real.exp_add, show -euclideanSq u / (8 * r ^ 2) + euclideanSq u / (8 * r ^ 2) = 0
          by ring, Real.exp_zero]
      rw [euclideanHeatKernel_eq_two_mul hr2 u]
      calc (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-euclideanSq u / (8 * r ^ 2)) *
            euclideanHeatKernel (2 * r ^ 2) u * euclideanNorm u
          ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-euclideanSq u / (8 * r ^ 2)) *
            euclideanHeatKernel (2 * r ^ 2) u *
              (2 * r * Real.exp (euclideanSq u / (8 * r ^ 2))) :=
            mul_le_mul_of_nonneg_left h2
              (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hK)
        _ = (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * r) * euclideanHeatKernel (2 * r ^ 2) u *
            (Real.exp (-euclideanSq u / (8 * r ^ 2)) *
              Real.exp (euclideanSq u / (8 * r ^ 2))) := by ring
        _ = _ := by rw [hE, mul_one]
    have hshift : euclideanHeatKernel (2 * r ^ 2) u ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / 8) * euclideanHeatKernel (4 * r ^ 2) v := by
      have h := euclideanHeatKernel_le_shift (by positivity : (0 : ℝ) < 2 * r ^ 2) u (-(θ • δ))
      have hu' : u + -(θ • δ) = v := by rw [hu]; abel
      rw [hu', show 2 * (2 * r ^ 2) = 4 * r ^ 2 by ring] at h
      refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) (by positivity))
        (euclideanHeatKernel_nonneg (by positivity) _))
      have hθ2 : θ ^ 2 ≤ 1 := by
        rw [sq]
        nlinarith [hθ.1, hθ.2]
      have hsθ : euclideanSq (-(θ • δ)) = θ ^ 2 * euclideanSq δ := by
        simp only [euclideanSq, dot, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsθ]
      have hδ0 := euclideanSq_nonneg δ
      have hnum : θ ^ 2 * euclideanSq δ ≤ d := by nlinarith
      calc θ ^ 2 * euclideanSq δ / (4 * (2 * r ^ 2)) ≤ (d : ℝ) / (4 * (2 * r ^ 2)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (d : ℝ) / 8 := by
            apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
            nlinarith
    have hsd := Real.sqrt_nonneg (d : ℝ)
    calc ‖g' θ‖ ≤ euclideanHeatKernel (r ^ 2) u * euclideanNorm u * Real.sqrt d / (2 * r ^ 2) :=
          hnorm
      _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * r) * euclideanHeatKernel (2 * r ^ 2) u *
            Real.sqrt d / (2 * r ^ 2) := by gcongr
      _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (2 * r) * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / 8) *
            euclideanHeatKernel (4 * r ^ 2) v) * Real.sqrt d / (2 * r ^ 2) := by gcongr
      _ = _ := by
          unfold gaussianTransportConst
          field_simp
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := g)
    (fun θ _ => (hderiv θ).hasDerivWithinAt) hbound
  simpa [hg, Real.norm_eq_abs] using this

/-! ## Summability over the lattice and the union bound over centres -/

/-- The weight `(1 + |m|)^γ` of the lattice point `m`. -/
def latticeGrowthWeight (γ : ℝ) (m : LatticeIndex d) : ℝ :=
  (1 + euclideanNorm (latticeShift m)) ^ γ

theorem latticeGrowthWeight_pos (γ : ℝ) (m : LatticeIndex d) : 0 < latticeGrowthWeight γ m :=
  Real.rpow_pos_of_pos (by linarith [enn (latticeShift m)]) _

theorem one_le_latticeGrowthWeight {γ : ℝ} (hγ : 0 ≤ γ) (m : LatticeIndex d) :
    1 ≤ latticeGrowthWeight γ m :=
  Real.one_le_rpow (by linarith [enn (latticeShift m)]) hγ

theorem exp_neg_one_add_rpow_div_le {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-((1 + u) ^ κ / c)) ≤
      ((Nat.ceil (2 / κ)).factorial * c ^ (Nat.ceil (2 / κ)) : ℝ) * ((1 + u) ^ 2)⁻¹ := by
  set N := Nat.ceil (2 / κ) with hN
  have h1u : 1 ≤ 1 + u := by linarith
  have hy : 0 < (1 + u) ^ κ / c := div_pos (Real.rpow_pos_of_pos (by linarith) _) hc
  have hfac := Real.pow_div_factorial_le_exp _ hy.le N
  have hpow : (1 + u) ^ 2 ≤ ((1 + u) ^ κ) ^ N := by
    rw [← Real.rpow_natCast ((1 + u) ^ κ), ← Real.rpow_mul (by linarith)]
    have hκN : (2 : ℝ) ≤ κ * N := by
      have h := Nat.le_ceil (2 / κ)
      rw [← hN, div_le_iff₀ hκ] at h
      linarith
    calc (1 + u) ^ 2 = (1 + u) ^ (2 : ℝ) := by norm_cast
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1u hκN
  have hfpos : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  calc Real.exp (-((1 + u) ^ κ / c)) = (Real.exp ((1 + u) ^ κ / c))⁻¹ := Real.exp_neg _
    _ ≤ (((1 + u) ^ κ / c) ^ N / N.factorial)⁻¹ := inv_anti₀ (by positivity) hfac
    _ = N.factorial * c ^ N * (((1 + u) ^ κ) ^ N)⁻¹ := by
        rw [div_pow]
        field_simp
    _ ≤ N.factorial * c ^ N * ((1 + u) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hpow) (by positivity)

theorem summable_exp_neg_one_add_abs_rpow {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    Summable fun n : ℤ => Real.exp (-((1 + |(n : ℝ)|) ^ κ / c)) := by
  set K : ℝ := (Nat.ceil (2 / κ)).factorial * c ^ (Nat.ceil (2 / κ)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hS : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
    have h := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2))
    refine h.congr fun n => ?_
    rw [Nat.cast_add, Nat.cast_one]
  have hb : ∀ u : ℝ, 0 ≤ u → ∀ n : ℕ, (n : ℝ) ≤ u →
      Real.exp (-((1 + u) ^ κ / c)) ≤ K * (((n : ℝ) + 1) ^ 2)⁻¹ := by
    intro u hu n hn
    refine (exp_neg_one_add_rpow_div_le hκ hc hu).trans ?_
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2)) hK0
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) (hS.mul_left K)
    have e : |(((n : ℤ)) : ℝ)| = (n : ℝ) := by
      push_cast
      exact abs_of_nonneg (Nat.cast_nonneg n)
    show Real.exp (-((1 + |(((n : ℤ)) : ℝ)|) ^ κ / c)) ≤ K * (((n : ℝ) + 1) ^ 2)⁻¹
    rw [e]
    exact hb n (Nat.cast_nonneg n) n le_rfl
  · refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) (hS.mul_left K)
    have e : |(((-((n : ℤ) + 1) : ℤ)) : ℝ)| = (n : ℝ) + 1 := by
      push_cast
      rw [abs_neg]
      exact abs_of_nonneg (by positivity)
    show Real.exp (-((1 + |(((-((n : ℤ) + 1) : ℤ)) : ℝ)|) ^ κ / c)) ≤
      K * (((n : ℝ) + 1) ^ 2)⁻¹
    rw [e]
    exact hb ((n : ℝ) + 1) (by positivity) n (by linarith)

/-- `∑_{m ∈ ℤ^d} exp(−(1 + |m|)^κ) < ∞`. -/
theorem summable_exp_neg_latticeGrowth {κ : ℝ} (hκ : 0 < κ) (hd : 0 < d) :
    Summable fun m : LatticeIndex d =>
      Real.exp (-((1 + euclideanNorm (latticeShift m)) ^ κ)) := by
  have hc : (0 : ℝ) < d := by exact_mod_cast hd
  set h : ℤ → ℝ := fun n => Real.exp (-((1 + |(n : ℝ)|) ^ κ / d)) with hh
  have hsum : Summable h := summable_exp_neg_one_add_abs_rpow hκ hc
  have hprod : Summable fun m : LatticeIndex d => ∏ i, h (m i) := by
    refine summable_of_sum_le (c := (∑' n, h n) ^ d)
      (fun m => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) ?_
    intro u
    set T : Finset ℤ := u.biUnion fun m => Finset.univ.image m with hT
    have hsub : u ⊆ Fintype.piFinset fun _ : Fin d => T := by
      intro m hm
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image_of_mem m (Finset.mem_univ i)⟩
    calc ∑ m ∈ u, ∏ i, h (m i)
        ≤ ∑ m ∈ Fintype.piFinset (fun _ : Fin d => T), ∏ i, h (m i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
            Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
      _ = (∑ n ∈ T, h n) ^ d := by
          rw [Finset.sum_prod_piFinset T (fun _ n => h n), Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ (∑' n, h n) ^ d :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
            (hsum.sum_le_tsum _ fun _ _ => (Real.exp_pos _).le) d
  refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) (fun m => ?_) hprod
  simp only [hh]
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  set A := (1 + euclideanNorm (latticeShift m)) ^ κ with hA
  have hle : ∀ i, (1 + |((m i : ℤ) : ℝ)|) ^ κ / d ≤ A / d := by
    intro i
    have hi := abs_apply_le_euclideanNorm (latticeShift m) i
    simp only [latticeShift] at hi
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) (by linarith) hκ.le)
      hc.le
  calc -A = ∑ _i : Fin d, -(A / d) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
    _ ≤ ∑ i, -((1 + |((m i : ℤ) : ℝ)|) ^ κ / d) :=
        Finset.sum_le_sum fun i _ => neg_le_neg (hle i)

/-- The lattice sum `∑_m exp(−(1 + |m|)^κ)`. -/
def latticeTailSum (d : ℕ) (κ : ℝ) : ℝ :=
  ∑' m : LatticeIndex d, Real.exp (-((1 + euclideanNorm (latticeShift m)) ^ κ))

theorem latticeTailSum_nonneg (d : ℕ) (κ : ℝ) : 0 ≤ latticeTailSum d κ :=
  tsum_nonneg fun _ => (Real.exp_pos _).le

section UnionBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The union bound over the lattice centres**: if every `Y_m ≤ O_τ(θ)`, then
`P[∃ m, L (1 + |m|)^γ ≤ Y_m] ≤ 2 S exp(−(L/θ)^τ / 2)` once `(L/θ)^τ ≥ 2`. -/
theorem measure_exists_lattice_le_le [IsProbabilityMeasure P] {Y : LatticeIndex d → Ω → ℝ}
    {τ θ γ : ℝ} (hd : 0 < d) (hγ : 0 < γ) (hY : ∀ m, OsBound P (Y m) τ θ) {L : ℝ}
    (hL : 0 ≤ L) (hL2 : 2 ≤ (L / θ) ^ τ) :
    P {ω | ∃ m, L * latticeGrowthWeight γ m ≤ Y m ω} ≤
      ENNReal.ofReal (2 * latticeTailSum d (γ * τ) * Real.exp (-((L / θ) ^ τ / 2))) := by
  have hτ := (hY 0).exponent_pos
  have hθ := (hY 0).scale_pos
  have hsum := summable_exp_neg_latticeGrowth (mul_pos hγ hτ) hd
  have hterm : ∀ m, P {ω | L * latticeGrowthWeight γ m ≤ Y m ω} ≤
      ENNReal.ofReal (2 * Real.exp (-((L / θ) ^ τ / 2)) *
        Real.exp (-((1 + euclideanNorm (latticeShift m)) ^ (γ * τ)))) := by
    intro m
    have hw1 := one_le_latticeGrowthWeight hγ.le m
    set x := L * latticeGrowthWeight γ m / θ with hx
    have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hL (zero_le_one.trans hw1)) hθ.le
    have h := (hY m).measureReal_ge_le hx0
    have hset : {ω | θ * x ≤ Y m ω} = {ω | L * latticeGrowthWeight γ m ≤ Y m ω} := by
      have : θ * x = L * latticeGrowthWeight γ m := by rw [hx]; field_simp
      rw [this]
    rw [hset] at h
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal (h.trans ?_)
    have hn0 : 0 ≤ 1 + euclideanNorm (latticeShift m) := by
      linarith [enn (latticeShift m)]
    set B := (1 + euclideanNorm (latticeShift m)) ^ (γ * τ) with hB
    have hxτ : x ^ τ = (L / θ) ^ τ * B := by
      rw [show x = L / θ * latticeGrowthWeight γ m by rw [hx]; ring,
        Real.mul_rpow (div_nonneg hL hθ.le) (zero_le_one.trans hw1), latticeGrowthWeight,
        ← Real.rpow_mul hn0]
    have hB1 : 1 ≤ B := Real.one_le_rpow (by linarith [enn (latticeShift m)]) (by positivity)
    rw [hxτ]
    have hkey : -((L / θ) ^ τ * B) ≤ -((L / θ) ^ τ / 2) + -B := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (L / θ) ^ τ - 1)
        (by linarith : (0 : ℝ) ≤ B - 1)]
    calc 2 * Real.exp (-((L / θ) ^ τ * B)) ≤ 2 * Real.exp (-((L / θ) ^ τ / 2) + -B) := by
          gcongr
      _ = _ := by rw [Real.exp_add]; ring
  calc P {ω | ∃ m, L * latticeGrowthWeight γ m ≤ Y m ω}
      = P (⋃ m, {ω | L * latticeGrowthWeight γ m ≤ Y m ω}) := by
        congr 1
        ext ω
        simp
    _ ≤ ∑' m, P {ω | L * latticeGrowthWeight γ m ≤ Y m ω} := measure_iUnion_le _
    _ ≤ ∑' m, ENNReal.ofReal (2 * Real.exp (-((L / θ) ^ τ / 2)) *
          Real.exp (-((1 + euclideanNorm (latticeShift m)) ^ (γ * τ)))) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' m, 2 * Real.exp (-((L / θ) ^ τ / 2)) *
          Real.exp (-((1 + euclideanNorm (latticeShift m)) ^ (γ * τ)))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (hsum.mul_left _)).symm
    _ = _ := by
        rw [tsum_mul_left, latticeTailSum]
        ring_nf

/-- The weighted supremum `sup_m Y_m/(1 + |m|)^γ`, in `[0, ∞]`. -/
def latticeWeightedSup (Y : LatticeIndex d → Ω → ℝ) (γ : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ m, ENNReal.ofReal (Y m ω / latticeGrowthWeight γ m)

theorem measurable_latticeWeightedSup {Y : LatticeIndex d → Ω → ℝ} (hY : ∀ m, Measurable (Y m))
    (γ : ℝ) : Measurable (latticeWeightedSup Y γ) :=
  Measurable.iSup fun m => ENNReal.measurable_ofReal.comp ((hY m).div_const _)

omit [MeasurableSpace Ω] in
theorem le_toReal_latticeWeightedSup_mul {Y : LatticeIndex d → Ω → ℝ} (γ : ℝ) {ω : Ω}
    (hfin : latticeWeightedSup Y γ ω ≠ ⊤) (m : LatticeIndex d) :
    Y m ω ≤ (latticeWeightedSup Y γ ω).toReal * latticeGrowthWeight γ m := by
  have h1 : ENNReal.ofReal (Y m ω / latticeGrowthWeight γ m) ≤ latticeWeightedSup Y γ ω :=
    le_iSup (fun m => ENNReal.ofReal (Y m ω / latticeGrowthWeight γ m)) m
  have h2 := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_ofReal'] at h2
  rw [← div_le_iff₀ (latticeGrowthWeight_pos γ m)]
  exact (le_max_left _ _).trans h2

omit [MeasurableSpace Ω] in
theorem setOf_le_toReal_latticeWeightedSup_subset {Y : LatticeIndex d → Ω → ℝ} (γ : ℝ) {L : ℝ}
    (hL : 0 < L) :
    {ω | L ≤ (latticeWeightedSup Y γ ω).toReal} ⊆
      {ω | ∃ m, L / 2 * latticeGrowthWeight γ m ≤ Y m ω} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h1 : ENNReal.ofReal L ≤ latticeWeightedSup Y γ ω := ENNReal.ofReal_le_of_le_toReal hω
  have h2 : ENNReal.ofReal (L / 2) < latticeWeightedSup Y γ ω :=
    lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith, hL⟩) h1
  obtain ⟨m, hm⟩ := lt_iSup_iff.mp h2
  have hm' := (ENNReal.ofReal_lt_ofReal_iff'.mp hm).1
  exact ⟨m, ((lt_div_iff₀ (latticeGrowthWeight_pos γ m)).mp hm').le⟩

omit [MeasurableSpace Ω] in
theorem setOf_latticeWeightedSup_eq_top_subset {Y : LatticeIndex d → Ω → ℝ} (γ L : ℝ) :
    {ω | latticeWeightedSup Y γ ω = ⊤} ⊆ {ω | ∃ m, L * latticeGrowthWeight γ m ≤ Y m ω} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h2 : ENNReal.ofReal L < latticeWeightedSup Y γ ω := by
    rw [hω]
    exact ENNReal.ofReal_lt_top
  obtain ⟨m, hm⟩ := lt_iSup_iff.mp h2
  have hm' := (ENNReal.ofReal_lt_ofReal_iff'.mp hm).1
  exact ⟨m, ((lt_div_iff₀ (latticeGrowthWeight_pos γ m)).mp hm').le⟩

/-- The scale of the weighted supremum. -/
def latticeWeightedSupScale (d : ℕ) (τ θ γ : ℝ) : ℝ :=
  (8 : ℝ) ^ τ⁻¹ * (2 * θ * (2 * (2 + 2 * latticeTailSum d (γ * τ))) ^ τ⁻¹)

theorem latticeSupScale_pos (d : ℕ) {τ θ γ : ℝ} (hθ : 0 < θ) :
    0 < latticeWeightedSupScale d τ θ γ := by
  have := latticeTailSum_nonneg d (γ * τ)
  unfold latticeWeightedSupScale
  positivity

/-- **The weighted supremum over the lattice centres** is almost surely finite and
`O_τ(C)`, if every `Y_m ≤ O_τ(θ)`. -/
theorem latticeWeightedSup_bounds [IsProbabilityMeasure P] {Y : LatticeIndex d → Ω → ℝ}
    {τ θ γ : ℝ} (hd : 0 < d) (hγ : 0 < γ) (hY : ∀ m, OsBound P (Y m) τ θ) :
    (∀ᵐ ω ∂P, latticeWeightedSup Y γ ω ≠ ⊤) ∧
      OsBound P (fun ω => (latticeWeightedSup Y γ ω).toReal) τ
        (latticeWeightedSupScale d τ θ γ) := by
  have hτ := (hY 0).exponent_pos
  have hθ := (hY 0).scale_pos
  have hmeas : Measurable (latticeWeightedSup Y γ) :=
    measurable_latticeWeightedSup (fun m => (hY m).1) γ
  set S := latticeTailSum d (γ * τ) with hS
  have hS0 : 0 ≤ S := latticeTailSum_nonneg d _
  constructor
  · rw [ae_iff]
    simp only [ne_eq, not_not]
    have hg : Tendsto (fun L : ℝ => (L / θ) ^ τ) atTop atTop :=
      (tendsto_rpow_atTop hτ).comp (tendsto_id.atTop_div_const hθ)
    have hlim : Tendsto (fun L : ℝ => ENNReal.ofReal (2 * S * Real.exp (-((L / θ) ^ τ / 2))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℝ => Real.exp (-((L / θ) ^ τ / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (hg.atTop_div_const two_pos)
      have h2 := (h1.const_mul (2 * S))
      rw [mul_zero] at h2
      simpa using ENNReal.tendsto_ofReal h2
    refine le_antisymm (ge_of_tendsto hlim ?_) (by simp)
    filter_upwards [hg.eventually_ge_atTop 2, eventually_ge_atTop 0] with L hL2 hL0
    exact (measure_mono (setOf_latticeWeightedSup_eq_top_subset γ L)).trans
      (measure_exists_lattice_le_le hd hγ hY hL0 hL2)
  · set κ := 2 + 2 * S with hκ
    have hκ1 : 1 ≤ κ := by linarith
    set A := 2 * θ * (2 * κ) ^ τ⁻¹ with hA
    have hA0 : 0 < A := by positivity
    have hos := osBound_of_tail (μ := P) (X := fun ω => (latticeWeightedSup Y γ ω).toReal)
      hmeas.ennreal_toReal hτ le_rfl hA0 ?_
    · simpa [latticeWeightedSupScale, hS, hA, hκ] using hos
    intro t ht
    have ht0 : 0 < t := by linarith
    have hL : 0 < t * A := mul_pos ht0 hA0
    refine (measure_mono (setOf_le_toReal_latticeWeightedSup_subset γ hL)).trans ?_
    have hrat : t * A / 2 / θ = t * (2 * κ) ^ τ⁻¹ := by
      rw [hA]
      field_simp
    have hpow : (t * A / 2 / θ) ^ τ = t ^ τ * (2 * κ) := by
      rw [hrat, Real.mul_rpow ht0.le (by positivity), Real.rpow_inv_rpow (by positivity) hτ.ne']
    have htτ : 1 ≤ t ^ τ := Real.one_le_rpow ht hτ.le
    refine (measure_exists_lattice_le_le hd hγ hY (by positivity) ?_).trans ?_
    · rw [hpow]
      nlinarith
    · rw [hpow]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 2 * S ≤ Real.exp ((κ - 1) * t ^ τ) := by
        have := Real.add_one_le_exp (1 + 2 * S)
        have h2 : 1 + 2 * S ≤ (κ - 1) * t ^ τ := by
          rw [hκ]
          nlinarith
        linarith [Real.exp_le_exp.mpr h2]
      calc 2 * S * Real.exp (-(t ^ τ * (2 * κ) / 2))
          ≤ Real.exp ((κ - 1) * t ^ τ) * Real.exp (-(t ^ τ * (2 * κ) / 2)) := by gcongr
        _ = Real.exp (-t ^ τ) := by
            rw [← Real.exp_add]
            congr 1
            ring

end UnionBound

/-! ## The deterministic estimates -/

/-- Integrability of the heat kernel against a polynomial weight, and its bound:
`∫ Φ(t, x − z) (1 + √d + |z|)^p dz ≤ (1 + √d + √t)^p e^{2p²} 2^{d/2}` for `|x| ≤ √t`. -/
theorem integrable_and_integral_heatKernel_mul_rpow_le {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p)
    {x : Vec d} (hx : euclideanNorm x ≤ Real.sqrt t) :
    Integrable (fun z => euclideanHeatKernel t (x - z) *
        (1 + Real.sqrt d + euclideanNorm z) ^ p) ∧
      ∫ z, euclideanHeatKernel t (x - z) * (1 + Real.sqrt d + euclideanNorm z) ^ p ≤
        (1 + Real.sqrt d + Real.sqrt t) ^ p * (Real.exp (2 * p ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2)) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  set K := (1 + Real.sqrt d + Real.sqrt t) ^ p * (Real.exp (2 * p ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2))
    with hK
  have hpt : ∀ z, euclideanHeatKernel t (x - z) * (1 + Real.sqrt d + euclideanNorm z) ^ p ≤
      K * euclideanHeatKernel (2 * t) (x - z) := by
    intro z
    have hz : euclideanNorm z ≤ euclideanNorm x + euclideanNorm (x - z) := by
      have h := euclideanNorm_add_le x (-(x - z))
      have hneg : euclideanNorm (-(x - z)) = euclideanNorm (x - z) := euclideanNorm_neg_rate _
      rw [hneg, show x + -(x - z) = z by abel] at h
      exact h
    have hb : 1 + Real.sqrt d + euclideanNorm z ≤
        (1 + Real.sqrt d + Real.sqrt t) * (1 + euclideanNorm (x - z) / Real.sqrt t) := by
      have hsd := Real.sqrt_nonneg (d : ℝ)
      have hn := enn (x - z)
      have h1 : euclideanNorm (x - z) ≤
          (1 + Real.sqrt d + Real.sqrt t) * (euclideanNorm (x - z) / Real.sqrt t) := by
        rw [mul_div_assoc', le_div_iff₀ hst]
        nlinarith
      nlinarith
    have hK0 := euclideanHeatKernel_nonneg ht.le (x - z)
    have hm := euclideanHeatKernel_mul_one_add_rpow_le ht hp (x - z)
    calc euclideanHeatKernel t (x - z) * (1 + Real.sqrt d + euclideanNorm z) ^ p
        ≤ euclideanHeatKernel t (x - z) *
            ((1 + Real.sqrt d + Real.sqrt t) ^ p *
              (1 + euclideanNorm (x - z) / Real.sqrt t) ^ p) := by
          have hy1 : 0 ≤ 1 + euclideanNorm (x - z) / Real.sqrt t :=
            add_nonneg zero_le_one (div_nonneg (enn _) hst.le)
          have hbase : 0 ≤ 1 + Real.sqrt d + euclideanNorm z := by
            linarith [enn z, Real.sqrt_nonneg (d : ℝ)]
          rw [← Real.mul_rpow (by positivity) hy1]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbase hb hp) hK0
      _ = (1 + Real.sqrt d + Real.sqrt t) ^ p *
            (euclideanHeatKernel t (x - z) * (1 + euclideanNorm (x - z) / Real.sqrt t) ^ p) := by
          ring
      _ ≤ (1 + Real.sqrt d + Real.sqrt t) ^ p *
            (Real.exp (2 * p ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2) *
              euclideanHeatKernel (2 * t) (x - z)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by rw [hK]; ring
  have hint2 : Integrable (fun z => euclideanHeatKernel (2 * t) (x - z)) :=
    (integrable_euclideanHeatKernel (by positivity)).comp_sub_left x
  have hcont : Continuous (fun z => euclideanHeatKernel t (x - z) *
      (1 + Real.sqrt d + euclideanNorm z) ^ p) := by
    refine ((continuous_euclideanHeatKernel t).comp (continuous_const.sub continuous_id)).mul ?_
    refine Continuous.rpow_const ?_ fun z => Or.inr hp
    exact continuous_const.add (Real.continuous_sqrt.comp (by
      unfold euclideanSq dot
      fun_prop))
  have hint : Integrable (fun z => euclideanHeatKernel t (x - z) *
      (1 + Real.sqrt d + euclideanNorm z) ^ p) := by
    refine (hint2.const_mul K).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (euclideanHeatKernel_nonneg ht.le _)
      (Real.rpow_nonneg (by linarith [enn z, Real.sqrt_nonneg (d : ℝ)]) _))]
    exact hpt z
  refine ⟨hint, ?_⟩
  calc ∫ z, euclideanHeatKernel t (x - z) * (1 + Real.sqrt d + euclideanNorm z) ^ p
      ≤ ∫ z, K * euclideanHeatKernel (2 * t) (x - z) :=
        integral_mono hint (hint2.const_mul K) hpt
    _ = K := by
        rw [integral_const_mul, integral_sub_left_eq_self
          (fun z => euclideanHeatKernel (d := d) (2 * t) z) volume x,
          integral_euclideanHeatKernel (by positivity), mul_one]

/-- Integrability of the heat kernel against a polynomial weight, and its bound at every centre:
`∫ Φ(t, x − z) (1 + √d + |z|)^p dz ≤ (1 + √d + |x| + √t)^p e^{2p²} 2^{d/2}`. -/
theorem integrable_and_integral_heatKernel_mul_rpow_le_add_norm {t p : ℝ} (ht : 0 < t)
    (hp : 0 ≤ p) (x : Vec d) :
    Integrable (fun z => euclideanHeatKernel t (x - z) *
        (1 + Real.sqrt d + euclideanNorm z) ^ p) ∧
      ∫ z, euclideanHeatKernel t (x - z) * (1 + Real.sqrt d + euclideanNorm z) ^ p ≤
        (1 + Real.sqrt d + euclideanNorm x + Real.sqrt t) ^ p *
          (Real.exp (2 * p ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2)) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hnx0 := enn x
  set K := (1 + Real.sqrt d + euclideanNorm x + Real.sqrt t) ^ p *
    (Real.exp (2 * p ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2)) with hK
  have hpt : ∀ z, euclideanHeatKernel t (x - z) * (1 + Real.sqrt d + euclideanNorm z) ^ p ≤
      K * euclideanHeatKernel (2 * t) (x - z) := by
    intro z
    have hz : euclideanNorm z ≤ euclideanNorm x + euclideanNorm (x - z) := by
      have h := euclideanNorm_add_le x (-(x - z))
      have hneg : euclideanNorm (-(x - z)) = euclideanNorm (x - z) := euclideanNorm_neg_rate _
      rw [hneg, show x + -(x - z) = z by abel] at h
      exact h
    have hb : 1 + Real.sqrt d + euclideanNorm z ≤
        (1 + Real.sqrt d + euclideanNorm x + Real.sqrt t) *
          (1 + euclideanNorm (x - z) / Real.sqrt t) := by
      have hsd := Real.sqrt_nonneg (d : ℝ)
      have hn := enn (x - z)
      have hnx := enn x
      have h1 : euclideanNorm (x - z) ≤
          (1 + Real.sqrt d + euclideanNorm x + Real.sqrt t) *
            (euclideanNorm (x - z) / Real.sqrt t) := by
        rw [mul_div_assoc', le_div_iff₀ hst]
        nlinarith
      nlinarith
    have hK0 := euclideanHeatKernel_nonneg ht.le (x - z)
    have hm := euclideanHeatKernel_mul_one_add_rpow_le ht hp (x - z)
    calc euclideanHeatKernel t (x - z) * (1 + Real.sqrt d + euclideanNorm z) ^ p
        ≤ euclideanHeatKernel t (x - z) *
            ((1 + Real.sqrt d + euclideanNorm x + Real.sqrt t) ^ p *
              (1 + euclideanNorm (x - z) / Real.sqrt t) ^ p) := by
          have hy1 : 0 ≤ 1 + euclideanNorm (x - z) / Real.sqrt t :=
            add_nonneg zero_le_one (div_nonneg (enn _) hst.le)
          have hbase : 0 ≤ 1 + Real.sqrt d + euclideanNorm z := by
            linarith [enn z, Real.sqrt_nonneg (d : ℝ)]
          rw [← Real.mul_rpow (by positivity) hy1]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hbase hb hp) hK0
      _ = (1 + Real.sqrt d + euclideanNorm x + Real.sqrt t) ^ p *
            (euclideanHeatKernel t (x - z) * (1 + euclideanNorm (x - z) / Real.sqrt t) ^ p) := by
          ring
      _ ≤ (1 + Real.sqrt d + euclideanNorm x + Real.sqrt t) ^ p *
            (Real.exp (2 * p ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2) *
              euclideanHeatKernel (2 * t) (x - z)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by rw [hK]; ring
  have hint2 : Integrable (fun z => euclideanHeatKernel (2 * t) (x - z)) :=
    (integrable_euclideanHeatKernel (by positivity)).comp_sub_left x
  have hcont : Continuous (fun z => euclideanHeatKernel t (x - z) *
      (1 + Real.sqrt d + euclideanNorm z) ^ p) := by
    refine ((continuous_euclideanHeatKernel t).comp (continuous_const.sub continuous_id)).mul ?_
    refine Continuous.rpow_const ?_ fun z => Or.inr hp
    exact continuous_const.add (Real.continuous_sqrt.comp (by
      unfold euclideanSq dot
      fun_prop))
  have hint : Integrable (fun z => euclideanHeatKernel t (x - z) *
      (1 + Real.sqrt d + euclideanNorm z) ^ p) := by
    refine (hint2.const_mul K).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (euclideanHeatKernel_nonneg ht.le _)
      (Real.rpow_nonneg (by linarith [enn z, Real.sqrt_nonneg (d : ℝ)]) _))]
    exact hpt z
  refine ⟨hint, ?_⟩
  calc ∫ z, euclideanHeatKernel t (x - z) * (1 + Real.sqrt d + euclideanNorm z) ^ p
      ≤ ∫ z, K * euclideanHeatKernel (2 * t) (x - z) :=
        integral_mono hint (hint2.const_mul K) hpt
    _ = K := by
        rw [integral_const_mul, integral_sub_left_eq_self
          (fun z => euclideanHeatKernel (d := d) (2 * t) z) volume x,
          integral_euclideanHeatKernel (by positivity), mul_one]

/-- **The semigroup step of Lemma 6.1, Step 3**: if `|Φ(t/2) ∗ f − c| ≤ b`, then
`|∂_j∂_iΦ(t) ∗ f (x)| ≤ 2^{d/2} (4/t) ∫ Φ(t, x − z) b(z) dz`. -/
theorem abs_heatHessianConv_le_of_heatConv_bound {f : Vec d → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hf : HasGaussianMoments f) {t : ℝ} (ht : 0 < t)
    (i j : Fin d) (x : Vec d) (c : ℝ) {b : Vec d → ℝ}
    (hb : ∀ z, |heatConv (t / 2) f z - c| ≤ b z)
    (hbi : Integrable (fun z => euclideanHeatKernel t (x - z) * b z)) :
    |heatHessianConv t i j f x| ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * (4 / t) * ∫ z, euclideanHeatKernel t (x - z) * b z := by
  have ht2 : 0 < t / 2 := half_pos ht
  have hsplit : heatHessianConv t i j f x = heatHessianConv (t / 2) i j (heatConv (t / 2) f) x := by
    have h := heatHessianConv_add ht2 ht2 i j hfm hf x
    rwa [add_halves] at h
  rw [hsplit]
  set H : Vec d → ℝ := fun z =>
    coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel (t / 2))) (x - z) with hH
  set F := heatConv (t / 2) f with hF
  have hHb : ∀ z, |H z| ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (4 / t) * euclideanHeatKernel t (x - z) := by
    intro z
    have h := abs_heatHessian_le ht2 i j (x - z)
    rwa [show 2 / (t / 2) = 4 / t by field_simp; ring, show 2 * (t / 2) = t by ring] at h
  have hHi : Integrable H := (integrable_heatHessian ht2 i j).comp_sub_left x
  have hH0 : ∫ z, H z = 0 := by
    rw [hH, integral_sub_left_eq_self (fun z => coordinateDerivative j (coordinateDerivative i
      (euclideanHeatKernel (d := d) (t / 2))) z) volume x]
    exact integral_heatHessian_eq_zero ht2 i j
  have hb0 : ∀ z, 0 ≤ b z := fun z => (abs_nonneg _).trans (hb z)
  have hmain : ∫ z, |H z * (F z - c)| ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * (4 / t) * ∫ z, euclideanHeatKernel t (x - z) * b z := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
      (hbi.const_mul _) (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [abs_mul]
    calc |H z| * |F z - c| ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * (4 / t) * euclideanHeatKernel t (x - z)) *
          b z := mul_le_mul (hHb z) (hb z) (abs_nonneg _)
            (mul_nonneg (by positivity) (euclideanHeatKernel_nonneg ht.le _))
      _ = _ := by ring
  by_cases hI : Integrable (fun z => H z * F z)
  · have heq : heatHessianConv (t / 2) i j F x = ∫ z, H z * (F z - c) := by
      have h1 : ∫ z, H z * (F z - c) = (∫ z, H z * F z) - ∫ z, H z * c := by
        have e : ∀ z, H z * (F z - c) = H z * F z - H z * c := fun z => by ring
        simp_rw [e]
        exact integral_sub hI (hHi.mul_const c)
      rw [h1, integral_mul_const, hH0, zero_mul, sub_zero]
      rfl
    rw [heq]
    exact abs_integral_le_integral_abs.trans hmain
  · have h0 : heatHessianConv (t / 2) i j F x = 0 := integral_undef hI
    rw [h0, abs_zero]
    exact mul_nonneg (by positivity)
      (integral_nonneg fun z => mul_nonneg (euclideanHeatKernel_nonneg ht.le _) (hb0 z))

/-- Gaussian moments from the bounds at the lattice centre `0` above its scale. -/
theorem hasGaussianMoments_of_origin_bound {f : Vec d → ℝ} {B X₀ : ℝ}
    (hfm : AEStronglyMeasurable f volume)
    (H : ∀ ρ : ℝ, 1 ≤ ρ → X₀ ≤ ρ →
      Integrable (fun y => heatKernel 0 ρ y * |f y|) ∧ ∫ y, heatKernel 0 ρ y * |f y| ≤ B) :
    HasGaussianMoments f := by
  intro s hs ρx
  set T := max s (max X₀ 1 ^ 2) with hT
  have hsT : s ≤ T := le_max_left _ _
  have hT0 : 0 < T := hs.trans_le hsT
  have hT1 : 1 ≤ T := by
    have : 1 ≤ max X₀ 1 ^ 2 := one_le_pow₀ (le_max_right _ _)
    exact this.trans (le_max_right _ _)
  set ρ := Real.sqrt (2 * T) with hρ
  have hρ2 : ρ ^ 2 = 2 * T := Real.sq_sqrt (by positivity)
  have hρ1 : 1 ≤ ρ := Real.one_le_sqrt.mpr (by linarith)
  have hXρ : X₀ ≤ ρ := by
    refine (le_max_left X₀ 1).trans ?_
    rw [hρ]
    refine Real.le_sqrt_of_sq_le ?_
    have : max X₀ 1 ^ 2 ≤ T := le_max_right _ _
    linarith
  obtain ⟨hint, hB⟩ := H ρ hρ1 hXρ
  set K := (T / s) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (ρx ^ 2 / (4 * T)))
    with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * B, fun x hx => ?_⟩
  have hpt : ∀ y, euclideanHeatKernel s (x - y) * |f y| ≤ K * (heatKernel 0 ρ y * |f y|) := by
    intro y
    have h1 := euclideanHeatKernel_le_mul hs hsT (x - y)
    have h2 := euclideanHeatKernel_le_shift hT0 (y - x) x
    rw [show y - x + x = y by abel] at h2
    have hneg : euclideanHeatKernel T (x - y) = euclideanHeatKernel T (y - x) := by
      rw [← euclideanHeatKernel_neg, neg_sub]
    have hx2 : euclideanSq x ≤ ρx ^ 2 := by
      have hn := enn x
      have := pow_le_pow_left₀ hn hx 2
      rwa [show euclideanNorm x ^ 2 = euclideanSq x from Real.sq_sqrt (euclideanSq_nonneg x)]
        at this
    have h3 : Real.exp (euclideanSq x / (4 * T)) ≤ Real.exp (ρx ^ 2 / (4 * T)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx2 (by positivity))
    have hhk : heatKernel 0 ρ y = euclideanHeatKernel (2 * T) y := by
      rw [heatKernel, hρ2, sub_zero]
    rw [hhk]
    have hfy := abs_nonneg (f y)
    calc euclideanHeatKernel s (x - y) * |f y|
        ≤ ((T / s) ^ ((d : ℝ) / 2) * euclideanHeatKernel T (x - y)) * |f y| :=
          mul_le_mul_of_nonneg_right h1 hfy
      _ ≤ ((T / s) ^ ((d : ℝ) / 2) * ((2 : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (ρx ^ 2 / (4 * T)) * euclideanHeatKernel (2 * T) y)) * |f y| := by
          rw [hneg]
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3
            (by positivity)) (euclideanHeatKernel_nonneg (by positivity) _))
      _ = K * (euclideanHeatKernel (2 * T) y * |f y|) := by rw [hK]; ring
  have hm : AEStronglyMeasurable (fun y => euclideanHeatKernel s (x - y) * |f y|) volume :=
    ((continuous_euclideanHeatKernel s).comp (continuous_const.sub continuous_id)
      ).aestronglyMeasurable.mul (hfm.norm.congr (Eventually.of_forall fun y =>
        Real.norm_eq_abs (f y)))
  have hint' : Integrable (fun y => euclideanHeatKernel s (x - y) * |f y|) :=
    (hint.const_mul K).mono' hm (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (euclideanHeatKernel_nonneg hs.le _)
        (abs_nonneg _))]
      exact hpt y)
  refine ⟨hint', ?_⟩
  calc ∫ y, euclideanHeatKernel s (x - y) * |f y| ≤ ∫ y, K * (heatKernel 0 ρ y * |f y|) :=
        integral_mono hint' (hint.const_mul K) hpt
    _ = K * ∫ y, heatKernel 0 ρ y * |f y| := integral_const_mul _ _
    _ ≤ K * B := mul_le_mul_of_nonneg_left hB hK0

/-- **The Gaussian averages of the flux at every centre**, from the bounds at the lattice
centres: at a centre `m` below its scale, (3.102) at `r` and the transport of `Φ_{m,r}` to
`Φ_{z,r}` controlled by the average at `2r`; at a centre above its scale `R`, the comparison of
`Φ_{z,r}` with `Φ_{m,2R}` and the bound at `2R`. -/
theorem abs_heatAverage_sub_le_of_lattice {f : Vec d → ℝ} {Xm : LatticeIndex d → ℝ}
    {c B C₀ μ₀ μ M Λc : ℝ} (hfm : AEStronglyMeasurable f volume) (hB : 0 ≤ B) (hC₀ : 0 ≤ C₀)
    (hμ : μ ≤ μ₀) (hμ1 : μ ≤ 1) (hM : (d : ℝ) ≤ M) (hc : |c| ≤ Λc)
    (H1 : ∀ m ρ, 1 ≤ ρ → Xm m ≤ ρ →
      Integrable (fun y => heatKernel (latticeShift m) ρ y * |f y|) ∧
        ∫ y, heatKernel (latticeShift m) ρ y * |f y| ≤ B)
    (H2 : ∀ m ρ, 1 ≤ ρ → Xm m ≤ ρ →
      |(∫ y, heatKernel (latticeShift m) ρ y * f y) - c| ≤ C₀ * ρ ^ (-μ₀))
    {r : ℝ} (hr : 1 ≤ r) (z : Vec d) :
    |(∫ y, heatKernel z r y * f y) - c| ≤
      (C₀ + gaussianTransportConst d * B) * r ^ (-μ) +
        (Λc + (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / 4) * B) * (2 : ℝ) ^ M *
          (max (Xm (latticeRound z)) 1 / r) ^ M := by
  have hr0 : 0 < r := by linarith
  set m := latticeRound z with hm
  set w := latticeShift m with hw
  set R := max (Xm m) 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hΛc : 0 ≤ Λc := (abs_nonneg _).trans hc
  have hzw : euclideanSq (z - w) ≤ d := by
    have h := euclideanNorm_sub_latticeRound_le z
    have hn := enn (z - w)
    have := pow_le_pow_left₀ hn h 2
    rwa [show euclideanNorm (z - w) ^ 2 = euclideanSq (z - w) from
      Real.sq_sqrt (euclideanSq_nonneg _), Real.sq_sqrt (Nat.cast_nonneg d)] at this
  have hwz : euclideanSq (w - z) ≤ d := by rwa [euclideanSq_sub_comm]
  have hT0 := gaussianTransportConst_nonneg d
  have hsecond : 0 ≤ (Λc + (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / 4) * B) * (2 : ℝ) ^ M *
      (R / r) ^ M := by positivity
  have hfirst : 0 ≤ (C₀ + gaussianTransportConst d * B) * r ^ (-μ) := by positivity
  by_cases hgood : R ≤ r
  · -- the centre is below its scale
    have hXr : Xm m ≤ r := (le_max_left _ _).trans hgood
    have h2 := H2 m r hr hXr
    obtain ⟨hI1, hB1⟩ := H1 m r hr hXr
    obtain ⟨hI2, hB2⟩ := H1 m (2 * r) (by linarith) (by linarith)
    rw [← hw] at h2 hI1 hI2 hB1 hB2
    have hpt : ∀ y, |heatKernel z r y - heatKernel w r y| ≤
        gaussianTransportConst d / r * heatKernel w (2 * r) y := by
      intro y
      have h := abs_euclideanHeatKernel_add_sub_le_of_one_le hr (y - w) (w - z) hwz
      rw [show y - w + (w - z) = y - z by abel, show 4 * r ^ 2 = (2 * r) ^ 2 by ring] at h
      exact h
    have hint_w : Integrable (fun y => heatKernel w r y * f y) :=
      hI1.mono' ((continuous_euclideanHeatKernel _).comp (continuous_id.sub continuous_const)
        |>.aestronglyMeasurable.mul hfm) (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _)])
    have hdom : Integrable (fun y => (heatKernel w r y +
        gaussianTransportConst d / r * heatKernel w (2 * r) y) * |f y|) := by
      refine (hI1.add (hI2.const_mul (gaussianTransportConst d / r))).congr
        (Eventually.of_forall fun y => ?_)
      simp only [Pi.add_apply]
      ring
    have hint_z : Integrable (fun y => heatKernel z r y * f y) := by
      refine hdom.mono' ((continuous_euclideanHeatKernel _).comp
        (continuous_id.sub continuous_const) |>.aestronglyMeasurable.mul hfm)
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := hpt y
      have := le_abs_self (heatKernel z r y - heatKernel w r y)
      linarith
    have hdiff : |(∫ y, heatKernel z r y * f y) - ∫ y, heatKernel w r y * f y| ≤
        gaussianTransportConst d / r * B := by
      rw [← integral_sub hint_z hint_w]
      refine abs_integral_le_integral_abs.trans ?_
      calc ∫ y, |heatKernel z r y * f y - heatKernel w r y * f y|
          ≤ ∫ y, gaussianTransportConst d / r * (heatKernel w (2 * r) y * |f y|) := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
              (hI2.const_mul _) (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [← sub_mul, abs_mul, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right (hpt y) (abs_nonneg _)
        _ = gaussianTransportConst d / r * ∫ y, heatKernel w (2 * r) y * |f y| :=
            integral_const_mul _ _
        _ ≤ gaussianTransportConst d / r * B :=
            mul_le_mul_of_nonneg_left hB2 (div_nonneg hT0 hr0.le)
    have hpow1 : r ^ (-μ₀) ≤ r ^ (-μ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
    have hpow2 : 1 / r ≤ r ^ (-μ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
    have htot : |(∫ y, heatKernel z r y * f y) - c| ≤
        (C₀ + gaussianTransportConst d * B) * r ^ (-μ) := by
      calc |(∫ y, heatKernel z r y * f y) - c|
          ≤ |(∫ y, heatKernel z r y * f y) - ∫ y, heatKernel w r y * f y| +
              |(∫ y, heatKernel w r y * f y) - c| := abs_sub_le _ _ _
        _ ≤ gaussianTransportConst d / r * B + C₀ * r ^ (-μ₀) := add_le_add hdiff h2
        _ ≤ gaussianTransportConst d * B * r ^ (-μ) + C₀ * r ^ (-μ) := by
            refine add_le_add ?_ (mul_le_mul_of_nonneg_left hpow1 hC₀)
            calc gaussianTransportConst d / r * B = gaussianTransportConst d * B * (1 / r) := by
                  ring
              _ ≤ gaussianTransportConst d * B * r ^ (-μ) :=
                  mul_le_mul_of_nonneg_left hpow2 (mul_nonneg hT0 hB)
        _ = _ := by ring
    linarith
  · -- the centre is above its scale
    push Not at hgood
    obtain ⟨hI, hBR⟩ := H1 m (2 * R) (by linarith) (by
      have := le_max_left (Xm m) 1
      linarith)
    have hRr : 1 ≤ 2 * R / r := by
      rw [le_div_iff₀ hr0]
      linarith
    set K := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / 4) with hK
    have hK0 : 0 ≤ K := by positivity
    have hpt : ∀ y, heatKernel z r y ≤ K * (2 * R / r) ^ (d : ℝ) * heatKernel w (2 * R) y := by
      intro y
      have h1 := euclideanHeatKernel_le_shift (by positivity : (0 : ℝ) < r ^ 2) (y - z) (z - w)
      rw [show y - z + (z - w) = y - w by abel] at h1
      have h1' : Real.exp (euclideanSq (z - w) / (4 * r ^ 2)) ≤ Real.exp (d / 4) := by
        refine Real.exp_le_exp.mpr ?_
        calc euclideanSq (z - w) / (4 * r ^ 2) ≤ (d : ℝ) / (4 * r ^ 2) :=
              div_le_div_of_nonneg_right hzw (by positivity)
          _ ≤ (d : ℝ) / 4 := by
              apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
              nlinarith
      have h2 := euclideanHeatKernel_le_mul (by positivity : (0 : ℝ) < 2 * r ^ 2)
        (by nlinarith : 2 * r ^ 2 ≤ (2 * R) ^ 2) (y - w)
      have h3 : ((2 * R) ^ 2 / (2 * r ^ 2)) ^ ((d : ℝ) / 2) ≤ (2 * R / r) ^ (d : ℝ) := by
        have hle : (2 * R) ^ 2 / (2 * r ^ 2) ≤ (2 * R / r) ^ 2 := by
          rw [div_pow]
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          nlinarith
        calc ((2 * R) ^ 2 / (2 * r ^ 2)) ^ ((d : ℝ) / 2) ≤ ((2 * R / r) ^ 2) ^ ((d : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hle (by positivity)
          _ = (2 * R / r) ^ (d : ℝ) := by
              rw [← Real.rpow_natCast (2 * R / r) 2, ← Real.rpow_mul (by positivity)]
              congr 1
              push_cast
              ring
      have hk2 := euclideanHeatKernel_nonneg (by positivity : (0 : ℝ) ≤ 2 * r ^ 2) (y - w)
      have hkR := euclideanHeatKernel_nonneg (by positivity : (0 : ℝ) ≤ (2 * R) ^ 2) (y - w)
      calc heatKernel z r y = euclideanHeatKernel (r ^ 2) (y - z) := rfl
        _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (euclideanSq (z - w) / (4 * r ^ 2)) *
              euclideanHeatKernel (2 * r ^ 2) (y - w) := h1
        _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / 4) *
              (((2 * R) ^ 2 / (2 * r ^ 2)) ^ ((d : ℝ) / 2) *
                euclideanHeatKernel ((2 * R) ^ 2) (y - w)) := by
            gcongr
        _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / 4) *
              ((2 * R / r) ^ (d : ℝ) * euclideanHeatKernel ((2 * R) ^ 2) (y - w)) := by
            gcongr
        _ = K * (2 * R / r) ^ (d : ℝ) * heatKernel w (2 * R) y := by
            rw [hK, heatKernel]
            ring
    have hbad : |(∫ y, heatKernel z r y * f y) - c| ≤
        Λc + K * (2 * R / r) ^ (d : ℝ) * B := by
      have hint : ∫ y, |heatKernel z r y * f y| ≤ K * (2 * R / r) ^ (d : ℝ) * B := by
        calc ∫ y, |heatKernel z r y * f y|
            ≤ ∫ y, K * (2 * R / r) ^ (d : ℝ) * (heatKernel w (2 * R) y * |f y|) := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
                (hI.const_mul _) (Eventually.of_forall fun y => ?_)
              dsimp only
              rw [abs_mul, abs_of_nonneg (heatKernel_nonneg _ _ _), ← mul_assoc]
              exact mul_le_mul_of_nonneg_right (hpt y) (abs_nonneg _)
          _ = K * (2 * R / r) ^ (d : ℝ) * ∫ y, heatKernel w (2 * R) y * |f y| :=
              integral_const_mul _ _
          _ ≤ K * (2 * R / r) ^ (d : ℝ) * B :=
              mul_le_mul_of_nonneg_left hBR (by positivity)
      calc |(∫ y, heatKernel z r y * f y) - c| ≤ |∫ y, heatKernel z r y * f y| + |c| :=
            abs_sub _ _
        _ ≤ K * (2 * R / r) ^ (d : ℝ) * B + Λc :=
            add_le_add (abs_integral_le_integral_abs.trans hint) hc
        _ = _ := by ring
    have hM0 : 0 ≤ M := (Nat.cast_nonneg d).trans hM
    have hp1 : 1 ≤ (2 * R / r) ^ M := Real.one_le_rpow hRr hM0
    have hp2 : (2 * R / r) ^ (d : ℝ) ≤ (2 * R / r) ^ M :=
      Real.rpow_le_rpow_of_exponent_le hRr hM
    have hsplit2 : (2 * R / r) ^ M = (2 : ℝ) ^ M * (R / r) ^ M := by
      rw [show 2 * R / r = 2 * (R / r) by ring, Real.mul_rpow (by norm_num) (by positivity)]
    calc |(∫ y, heatKernel z r y * f y) - c| ≤ Λc + K * (2 * R / r) ^ (d : ℝ) * B := hbad
      _ ≤ Λc * (2 * R / r) ^ M + K * (2 * R / r) ^ M * B := by
          gcongr
          · nlinarith
      _ = (Λc + K * B) * (2 : ℝ) ^ M * (R / r) ^ M := by rw [hsplit2]; ring
      _ ≤ _ := le_add_of_nonneg_left hfirst

/-! ## The flux tested against Gaussians -/

/-- The bounds (3.102)–(3.103) at one centre and one scale give, for each component `f` of the
flux `a(e + ∇φ_e)` with `|e| ≤ 1`: measurability, the Gaussian `L¹` bound and the bound of the
Gaussian average of `f − (āe)_k`. -/
theorem gaussianAverageBounds_flux_component {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {S : HomogenizationData P} {a : CoefficientField d Λ} {z : Vec d} {ρ ε : ℝ} (hρ : 0 < ρ)
    (hε : 0 ≤ ε) (hΛ0 : 0 ≤ Λ)
    (h : GaussianAverageBounds a S.homogenized (correctedField S a) z ρ ε) {e : Vec d}
    (he : euclideanNorm e ≤ 1) (k : Fin d) :
    AEStronglyMeasurable (fun y => ((a y).mulVec (correctedField S a e y)) k) volume ∧
      Integrable (fun y => heatKernel z ρ y * |((a y).mulVec (correctedField S a e y)) k|) ∧
      ∫ y, heatKernel z ρ y * |((a y).mulVec (correctedField S a e y)) k| ≤
        (1 + Λ ^ 2 * (dot e (S.homogenized.mulVec e) + 2 * ε)) / 2 ∧
      |(∫ y, heatKernel z ρ y * ((a y).mulVec (correctedField S a e y)) k) -
        (S.homogenized.mulVec e) k| ≤ ε := by
  obtain ⟨-, hi2, hi3, -, h5, h6⟩ := h e
  set G := correctedField S a e with hG
  set f : Vec d → ℝ := fun y => ((a y).mulVec (G y)) k with hf
  have hcomp : Integrable (fun y => heatKernel z ρ y * f y) := by
    have := (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ).integrable_comp hi2
    simpa [hf, hG] using this
  have hpos : ∀ y, 0 < heatKernel z ρ y := fun y =>
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)
  have hcont : Continuous (heatKernel z ρ) :=
    (continuous_euclideanHeatKernel _).comp (continuous_id.sub continuous_const)
  have hfm : AEStronglyMeasurable f volume :=
    ((hcont.inv₀ fun y => (hpos y).ne').aestronglyMeasurable.mul hcomp.aestronglyMeasurable).congr
      (Eventually.of_forall fun y => inv_mul_cancel_left₀ (hpos y).ne' (f y))
  have hpt : ∀ y, |f y| ≤ (1 + Λ ^ 2 * dot (G y) ((a y).mulVec (G y))) / 2 := by
    intro y
    have h1 : |f y| ≤ euclideanNorm ((a y).mulVec (G y)) :=
      abs_apply_le_euclideanNorm ((a y).mulVec (G y)) k
    have h2 : euclideanNorm ((a y).mulVec (G y)) ≤ Λ * euclideanNorm (G y) :=
      euclideanNorm_mulVec_le_mul_of_bounds hΛ0 (a.symmetric y) (fun ξ => a.elliptic y ξ) (G y)
    have h3 : euclideanNorm (G y) ^ 2 ≤ dot (G y) ((a y).mulVec (G y)) := by
      rw [show euclideanNorm (G y) ^ 2 = euclideanSq (G y) from
        Real.sq_sqrt (euclideanSq_nonneg _)]
      exact (a.elliptic y (G y)).1
    have hfa : |f y| ≤ Λ * euclideanNorm (G y) := h1.trans h2
    have h4 : |f y| ^ 2 ≤ Λ ^ 2 * dot (G y) ((a y).mulVec (G y)) := by
      calc |f y| ^ 2 ≤ (Λ * euclideanNorm (G y)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfa 2
        _ = Λ ^ 2 * euclideanNorm (G y) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg Λ)
    nlinarith [sq_nonneg (|f y| - 1)]
  have hint : Integrable (fun y => heatKernel z ρ y * |f y|) :=
    hcomp.abs.congr (Eventually.of_forall fun y => by
      simp only
      rw [abs_mul, abs_of_pos (hpos y)])
  have he2 : euclideanNorm e ^ 2 ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _) he
  have hQ : ∫ y, heatKernel z ρ y * dot (G y) ((a y).mulVec (G y)) ≤
      dot e (S.homogenized.mulVec e) + 2 * ε := by
    have := (abs_le.mp h6).2
    nlinarith
  refine ⟨hfm, hint, ?_, ?_⟩
  · have hrhs : Integrable (fun y => (heatKernel z ρ y +
        Λ ^ 2 * (heatKernel z ρ y * dot (G y) ((a y).mulVec (G y)))) / 2) :=
      ((integrable_heatKernel z hρ).add (hi3.const_mul _)).div_const 2
    calc ∫ y, heatKernel z ρ y * |f y|
        ≤ ∫ y, (heatKernel z ρ y +
            Λ ^ 2 * (heatKernel z ρ y * dot (G y) ((a y).mulVec (G y)))) / 2 := by
          refine integral_mono hint hrhs fun y => ?_
          have := mul_le_mul_of_nonneg_left (hpt y) (hpos y).le
          simp only
          linarith
      _ = (1 + Λ ^ 2 * ∫ y, heatKernel z ρ y * dot (G y) ((a y).mulVec (G y))) / 2 := by
          rw [integral_div, integral_add (integrable_heatKernel z hρ) (hi3.const_mul _),
            integral_const_mul, integral_heatKernel z hρ]
      _ ≤ _ := by gcongr
  · have hcc := (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ).integral_comp_comm hi2
    simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at hcc
    have hrw : (∫ y, heatKernel z ρ y * f y) - (S.homogenized.mulVec e) k =
        ((∫ x, heatKernel z ρ x • (a x).mulVec (G x)) - S.homogenized.mulVec e) k := by
      rw [Pi.sub_apply, ← hcc]
    rw [hrw]
    refine (abs_apply_le_euclideanNorm _ k).trans (h5.trans ?_)
    calc ε * euclideanNorm e ≤ ε * 1 := mul_le_mul_of_nonneg_left he hε
      _ = ε := mul_one ε

/-! ## The heat Hessian of the flux at the rate of Proposition 3.21 -/

/-- **The analogue of (6.11) from Proposition 3.21 at the points `1 + |x| ≤ 2(√t)^{2A}`**, for one
exponent `s < τ` and one `A ≥ 1/2`, from the bounds of Proposition 3.21 at the exponent `τ`
(constant `C₀`, rate `μ₀`). Filled gap (fill (2), rw09d (2)): the same lattice union bound at the
points `1 + |x| ≤ (√t)^{2A}`; the present theorem is its corollary
(`heatHessian_correctedFlux_rate_of_gaussianRate`, `A = 1/2`). The scale is
`X' = √2 max(Z, 1)^{τ/s}` with `Z = sup_m X(m)/(1 + |m|)^γ`, `γ = (1 − s/τ)/(1 + 2A)`; the rate is
`μ = min(μ₀, 1)`. The centres in the Gaussian bulk around `x` have `1 + |m| ≤ C r^{2A}`, and
`(s/τ − 1) M + 2AγM = −γM ≤ −1`. -/
theorem heatHessian_correctedFlux_rate_of_gaussianRate_of_growth (hd : 2 ≤ d) {Λ : ℝ}
    (hΛ : 1 < Λ) {C₀ μ₀ τ s A : ℝ} (hC₀ : 0 < C₀) (hμ₀ : 0 < μ₀) (hs : 0 < s) (hsτ : s < τ)
    (hA : 1 / 2 ≤ A) :
    ∃ C μ Cs : ℝ, 0 < C ∧ 0 < μ ∧ μ = min μ₀ 1 ∧ 0 < Cs ∧
      ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P → ∀ S : HomogenizationData P,
        GaussianCorrectorRate P S τ C₀ μ₀ →
        ∃ X : CoefficientField d Λ → ℝ, OsBound P X s Cs ∧ ∀ᵐ a ∂P, 1 ≤ X a ∧
          ∀ e : Vec d, euclideanNorm e ≤ 1 → ∀ (i j k : Fin d) (t : ℝ) (x : Vec d),
            X a ≤ Real.sqrt t → 1 + euclideanNorm x ≤ 2 * Real.sqrt t ^ (2 * A) →
              |heatHessianConv t i j (fun y => ((a y).mulVec (correctedField S a e y)) k) x| ≤
                C * t ^ (-(1 + μ / 2)) := by
  have hτ : 0 < τ := hs.trans hsτ
  have hd0 : 0 < d := by omega
  have hΛ0 : 0 ≤ Λ := by linarith
  set q := τ / s with hqdef
  have hq0 : 0 < q := div_pos hτ hs
  have hqinv : q⁻¹ = s / τ := by rw [hqdef, inv_div]
  have hsτ' : s / τ < 1 := (div_lt_one hτ).mpr hsτ
  have hA0 : 0 < 1 + 2 * A := by linarith
  set γ := (1 - s / τ) / (1 + 2 * A) with hγdef
  have hγ : 0 < γ := div_pos (by linarith) hA0
  set M := max (d : ℝ) (1 / γ) with hMdef
  have hM : (d : ℝ) ≤ M := le_max_left _ _
  have hM0 : 0 ≤ M := (Nat.cast_nonneg d).trans hM
  have hγM : 1 ≤ γ * M := by
    have h : 1 / γ ≤ M := le_max_right _ _
    rw [div_le_iff₀ hγ] at h
    linarith
  set μ := min μ₀ 1 with hμdef
  have hμ0 : 0 < μ := lt_min hμ₀ one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  set p := γ * M with hpdef
  have hp0 : 0 ≤ p := by linarith
  set B := (1 + Λ ^ 2 * (Λ + 2 * C₀)) / 2 with hBdef
  have hB0 : 0 ≤ B := by positivity
  set Ag := C₀ + gaussianTransportConst d * B with hAgdef
  have hAg : 0 ≤ Ag := by have := gaussianTransportConst_nonneg d; positivity
  set Ab := (Λ + (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / 4) * B) * (2 : ℝ) ^ M with hAbdef
  have hAb : 0 ≤ Ab := by positivity
  set E := Real.exp (2 * p ^ 2) * (2 : ℝ) ^ ((d : ℝ) / 2) with hEdef
  have hE : 0 ≤ E := by positivity
  set W := ((3 + Real.sqrt d) * Real.sqrt 2 ^ (2 * A)) ^ p with hWdef
  have hW0 : 0 ≤ W := by positivity
  set θm := (2 : ℝ) ^ τ⁻¹ * max (latticeWeightedSupScale d τ C₀ γ) (1 / Real.log 2 ^ τ⁻¹) with hθm
  have hθm : 0 < θm := mul_pos (by positivity)
    (lt_max_of_lt_left (latticeSupScale_pos d hC₀))
  refine ⟨(2 : ℝ) ^ ((d : ℝ) / 2) * 4 * 2 * (Ag + Ab * W * E), μ, Real.sqrt 2 * θm ^ q,
    by positivity, hμ0, rfl, by positivity, ?_⟩
  intro P hP S hrate
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X, -, hX⟩ := hrate
  set Y : LatticeIndex d → CoefficientField d Λ → ℝ := fun m a => X a (latticeShift m) with hYdef
  have hY : ∀ m, OsBound P (Y m) τ C₀ := fun m => (hX _).1
  obtain ⟨hfin, hZos⟩ := latticeWeightedSup_bounds hd0 hγ hY
  set Zm : CoefficientField d Λ → ℝ := fun a => max (latticeWeightedSup Y γ a).toReal 1
    with hZmdef
  have hZm : OsBound P Zm τ θm :=
    osBound_max hZos (osBound_of_le_const measurable_const hτ one_pos
      (ae_of_all _ fun _ => le_rfl))
  have hZq := hZm.rpow (fun a => zero_le_one.trans (le_max_right _ _)) hq0
  rw [show τ / q = s by rw [hqdef]; field_simp] at hZq
  have hXos := hZq.const_mul (Real.sqrt_pos.mpr two_pos)
  refine ⟨fun a => Real.sqrt 2 * Zm a ^ q, hXos, ?_⟩
  have hĀ : HomogenizedMatrixBounds S.homogenized Λ := by
    rw [S.homogenized_eq_homogenizedMatrix hP hΛ0]
    exact fun ξ => ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ,
      (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  have hl0 : latticeShift (0 : LatticeIndex d) = 0 := by
    funext i
    simp [latticeShift]
  filter_upwards [hfin, ae_all_iff.mpr fun m : LatticeIndex d => (hX (latticeShift m)).2]
    with a hafin hgab
  have hZm1 : 1 ≤ Zm a := le_max_right _ _
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs21 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hXa1 : 1 ≤ Real.sqrt 2 * Zm a ^ q :=
    one_le_mul_of_one_le_of_one_le hs21 (Real.one_le_rpow hZm1 hq0.le)
  refine ⟨hXa1, ?_⟩
  intro e he i j k t x hXt hxt
  set f : Vec d → ℝ := fun y => ((a y).mulVec (correctedField S a e y)) k with hfdef
  set c := (S.homogenized.mulVec e) k with hcdef
  have he2 : euclideanSq e ≤ 1 := by
    have := pow_le_one₀ (n := 2) (enn e) he
    rwa [show euclideanNorm e ^ 2 = euclideanSq e from Real.sq_sqrt (euclideanSq_nonneg e)]
      at this
  have heĀ : dot e (S.homogenized.mulVec e) ≤ Λ :=
    (hĀ e).2.trans (mul_le_of_le_one_right hΛ0 he2)
  have hc : |c| ≤ Λ :=
    (abs_apply_le_euclideanNorm _ k).trans
      ((euclideanNorm_mulVec_le_mul_of_bounds hΛ0 S.symmetric hĀ e).trans
        (mul_le_of_le_one_right hΛ0 he))
  have hfacts : ∀ m ρ, 1 ≤ ρ → Y m a ≤ ρ →
      (AEStronglyMeasurable f volume ∧
        (Integrable (fun y => heatKernel (latticeShift m) ρ y * |f y|) ∧
          ∫ y, heatKernel (latticeShift m) ρ y * |f y| ≤ B)) ∧
      |(∫ y, heatKernel (latticeShift m) ρ y * f y) - c| ≤ C₀ * ρ ^ (-μ₀) := by
    intro m ρ hρ hYρ
    have hε0 : 0 ≤ C₀ * ρ ^ (-μ₀) := by positivity
    have hε : C₀ * ρ ^ (-μ₀) ≤ C₀ :=
      mul_le_of_le_one_right hC₀.le (Real.rpow_le_one_of_one_le_of_nonpos hρ (by linarith))
    obtain ⟨h1, h2, h3, h4⟩ := gaussianAverageBounds_flux_component (by linarith) hε0 hΛ0
      (hgab m ρ hρ hYρ) he k
    refine ⟨⟨h1, h2, h3.trans ?_⟩, h4⟩
    have hle : dot e (S.homogenized.mulVec e) + 2 * (C₀ * ρ ^ (-μ₀)) ≤ Λ + 2 * C₀ := by linarith
    have := mul_le_mul_of_nonneg_left hle (sq_nonneg Λ)
    rw [hBdef]
    linarith
  have hfm : AEStronglyMeasurable f volume :=
    (hfacts 0 (max (Y 0 a) 1) (le_max_right _ _) (le_max_left _ _)).1.1
  have hmom : HasGaussianMoments f := by
    refine hasGaussianMoments_of_origin_bound (B := B) (X₀ := Y 0 a) hfm fun ρ hρ hXρ => ?_
    have h := (hfacts 0 ρ hρ hXρ).1.2
    rwa [hl0] at h
  -- the scales
  have hsqt : 1 ≤ Real.sqrt t := hXa1.trans hXt
  have ht1 : 1 ≤ t := Real.one_le_sqrt.mp hsqt
  have ht0 : 0 < t := by linarith
  set r := Real.sqrt (t / 2) with hrdef
  have hr2 : r ^ 2 = t / 2 := Real.sq_sqrt (by positivity)
  have hsqrt_t : Real.sqrt t = Real.sqrt 2 * r := by
    rw [hrdef, ← Real.sqrt_mul (by norm_num), show 2 * (t / 2) = t by ring]
  have hZr : Zm a ^ q ≤ r := by
    have h := hXt
    rw [hsqrt_t] at h
    exact le_of_mul_le_mul_left h hs2
  have hr1 : 1 ≤ r := (Real.one_le_rpow hZm1 hq0.le).trans hZr
  have hr0 : 0 < r := by linarith
  have hZmr : Zm a ≤ r ^ q⁻¹ := by
    have h := Real.rpow_le_rpow (by positivity) hZr (inv_nonneg.mpr hq0.le)
    rwa [Real.rpow_rpow_inv (zero_le_one.trans hZm1) hq0.ne'] at h
  have hRm : ∀ m, max (Y m a) 1 ≤ Zm a * latticeGrowthWeight γ m := by
    intro m
    have hw1 := one_le_latticeGrowthWeight hγ.le m
    have h1 := le_toReal_latticeWeightedSup_mul γ hafin m
    refine max_le (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))) ?_
    exact one_le_mul_of_one_le_of_one_le hZm1 hw1
  -- the pointwise bound of the heat average of the flux
  set b : Vec d → ℝ := fun z => Ag * r ^ (-μ) +
    Ab * (Zm a / r) ^ M * (1 + Real.sqrt d + euclideanNorm z) ^ p with hbdef
  have hb : ∀ z, |heatConv (t / 2) f z - c| ≤ b z := by
    intro z
    have hconv : heatConv (t / 2) f z = ∫ y, heatKernel z r y * f y := by
      unfold heatConv heatKernel
      rw [hr2]
      congr 1
      funext y
      rw [← euclideanHeatKernel_neg (t / 2) (z - y), neg_sub]
    rw [hconv]
    have hD := abs_heatAverage_sub_le_of_lattice (Xm := fun m => Y m a) (B := B) (Λc := Λ)
      hfm hB0 hC₀.le (min_le_left _ _) hμ1 hM hc
      (fun m ρ hρ hYρ => (hfacts m ρ hρ hYρ).1.2) (fun m ρ hρ hYρ => (hfacts m ρ hρ hYρ).2)
      hr1 z
    refine hD.trans (add_le_add le_rfl ?_)
    set m := latticeRound z with hm
    have hnw : euclideanNorm (latticeShift m) ≤ euclideanNorm z + Real.sqrt d := by
      have h := euclideanNorm_add_le z (-(z - latticeShift m))
      have hneg : euclideanNorm (-(z - latticeShift m)) = euclideanNorm (z - latticeShift m) :=
        euclideanNorm_neg_rate _
      rw [hneg, show z + -(z - latticeShift m) = latticeShift m by abel] at h
      linarith [euclideanNorm_sub_latticeRound_le z]
    have hw : latticeGrowthWeight γ m ≤ (1 + Real.sqrt d + euclideanNorm z) ^ γ :=
      Real.rpow_le_rpow (by linarith [enn (latticeShift m)])
        (by linarith) hγ.le
    have hw0 := (latticeGrowthWeight_pos γ m).le
    have hRw : max (Y m a) 1 / r ≤ Zm a / r * latticeGrowthWeight γ m := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hRm m) hr0.le
    have hbase : 0 ≤ 1 + Real.sqrt d + euclideanNorm z := by
      have := Real.sqrt_nonneg (d : ℝ)
      have := enn z
      linarith
    have h1 : (max (Y m a) 1 / r) ^ M ≤
        (Zm a / r) ^ M * (1 + Real.sqrt d + euclideanNorm z) ^ p := by
      calc (max (Y m a) 1 / r) ^ M ≤ (Zm a / r * latticeGrowthWeight γ m) ^ M :=
            Real.rpow_le_rpow (by positivity) hRw hM0
        _ = (Zm a / r) ^ M * latticeGrowthWeight γ m ^ M :=
            Real.mul_rpow (by positivity) hw0
        _ ≤ (Zm a / r) ^ M * ((1 + Real.sqrt d + euclideanNorm z) ^ γ) ^ M :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw0 hw hM0) (by positivity)
        _ = _ := by rw [← Real.rpow_mul hbase]
    show (Λ + (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / 4) * B) * (2 : ℝ) ^ M *
        (max (Y m a) 1 / r) ^ M ≤
      Ab * (Zm a / r) ^ M * (1 + Real.sqrt d + euclideanNorm z) ^ p
    calc (Λ + (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (d / 4) * B) * (2 : ℝ) ^ M *
          (max (Y m a) 1 / r) ^ M = Ab * (max (Y m a) 1 / r) ^ M := by rw [hAbdef]
      _ ≤ Ab * ((Zm a / r) ^ M * (1 + Real.sqrt d + euclideanNorm z) ^ p) :=
          mul_le_mul_of_nonneg_left h1 hAb
      _ = _ := by ring
  -- the semigroup step
  obtain ⟨hmi, hmb⟩ := integrable_and_integral_heatKernel_mul_rpow_le_add_norm ht0 hp0 x (p := p)
  have hΦi : Integrable (fun z => euclideanHeatKernel t (x - z)) :=
    (integrable_euclideanHeatKernel ht0).comp_sub_left x
  have hbi : Integrable (fun z => euclideanHeatKernel t (x - z) * b z) := by
    refine ((hΦi.const_mul (Ag * r ^ (-μ))).add (hmi.const_mul (Ab * (Zm a / r) ^ M))).congr
      (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply, hbdef]
    ring
  have hmain := abs_heatHessianConv_le_of_heatConv_bound hfm hmom ht0 i j x c hb hbi
  have hI : ∫ z, euclideanHeatKernel t (x - z) * b z = Ag * r ^ (-μ) +
      Ab * (Zm a / r) ^ M * ∫ z, euclideanHeatKernel t (x - z) *
        (1 + Real.sqrt d + euclideanNorm z) ^ p := by
    have hfun : (fun z => euclideanHeatKernel t (x - z) * b z) = fun z =>
        Ag * r ^ (-μ) * euclideanHeatKernel t (x - z) + Ab * (Zm a / r) ^ M *
          (euclideanHeatKernel t (x - z) * (1 + Real.sqrt d + euclideanNorm z) ^ p) := by
      funext z
      simp only [hbdef]
      ring
    rw [hfun, integral_add (hΦi.const_mul _) (hmi.const_mul _), integral_const_mul,
      integral_const_mul, integral_sub_left_eq_self (fun z => euclideanHeatKernel (d := d) t z)
        volume x, integral_euclideanHeatKernel ht0, mul_one]
  -- the powers of `r`
  have hnx0 := enn x
  have hWr : (1 + Real.sqrt d + euclideanNorm x + Real.sqrt t) ^ p ≤ W * r ^ (2 * A * p) := by
    have hsd := Real.sqrt_nonneg (d : ℝ)
    have h2A : 1 ≤ 2 * A := by linarith
    have hT1 : 1 ≤ Real.sqrt t ^ (2 * A) := Real.one_le_rpow hsqt (by linarith)
    have hTt : Real.sqrt t ≤ Real.sqrt t ^ (2 * A) := by
      calc Real.sqrt t = Real.sqrt t ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ Real.sqrt t ^ (2 * A) := Real.rpow_le_rpow_of_exponent_le hsqt h2A
    have hT : Real.sqrt t ^ (2 * A) = Real.sqrt 2 ^ (2 * A) * r ^ (2 * A) := by
      rw [hsqrt_t, Real.mul_rpow hs2.le hr0.le]
    have h1 : 1 + Real.sqrt d + euclideanNorm x + Real.sqrt t ≤
        (3 + Real.sqrt d) * Real.sqrt 2 ^ (2 * A) * r ^ (2 * A) := by
      have e : (3 + Real.sqrt d) * Real.sqrt 2 ^ (2 * A) * r ^ (2 * A) =
          3 * Real.sqrt t ^ (2 * A) + Real.sqrt d * Real.sqrt t ^ (2 * A) := by
        rw [hT]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hT1 hsd
      linarith
    have hn := enn x
    calc (1 + Real.sqrt d + euclideanNorm x + Real.sqrt t) ^ p ≤
          ((3 + Real.sqrt d) * Real.sqrt 2 ^ (2 * A) * r ^ (2 * A)) ^ p :=
          Real.rpow_le_rpow (by positivity) h1 hp0
      _ = W * r ^ (2 * A * p) := by
          rw [hWdef, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hr0.le]
  have hZpow : (Zm a / r) ^ M * r ^ (2 * A * p) ≤ r ^ (-μ) := by
    have h1 : Zm a / r ≤ r ^ (q⁻¹ - 1) := by
      rw [Real.rpow_sub hr0, Real.rpow_one]
      exact div_le_div_of_nonneg_right hZmr hr0.le
    have h2 : (Zm a / r) ^ M ≤ r ^ ((q⁻¹ - 1) * M) := by
      rw [Real.rpow_mul hr0.le]
      exact Real.rpow_le_rpow (by positivity) h1 hM0
    have hexp : (q⁻¹ - 1) * M + 2 * A * p = -(γ * M) := by
      rw [hpdef, hqinv, hγdef]
      field_simp
      ring
    calc (Zm a / r) ^ M * r ^ (2 * A * p) ≤ r ^ ((q⁻¹ - 1) * M) * r ^ (2 * A * p) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = r ^ (-(γ * M)) := by rw [← Real.rpow_add hr0, hexp]
      _ ≤ r ^ (-μ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hrμ : r ^ (-μ) ≤ 2 * t ^ (-(μ / 2)) := by
    have h1 : r ^ (-μ) = (t / 2) ^ (-(μ / 2)) := by
      rw [hrdef, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [h1, Real.div_rpow ht0.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
      neg_neg, mul_comm]
    have h2 : (2 : ℝ) ^ (μ / 2) ≤ 2 := by
      calc (2 : ℝ) ^ (μ / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have htpow : 4 / t * t ^ (-(μ / 2)) = 4 * t ^ (-(1 + μ / 2)) := by
    rw [neg_add, Real.rpow_add ht0, Real.rpow_neg_one]
    ring
  have hint2 : Ab * (Zm a / r) ^ M * ∫ z, euclideanHeatKernel t (x - z) *
      (1 + Real.sqrt d + euclideanNorm z) ^ p ≤ Ab * W * E * r ^ (-μ) := by
    calc Ab * (Zm a / r) ^ M * ∫ z, euclideanHeatKernel t (x - z) *
          (1 + Real.sqrt d + euclideanNorm z) ^ p
        ≤ Ab * (Zm a / r) ^ M * ((1 + Real.sqrt d + euclideanNorm x + Real.sqrt t) ^ p * E) :=
          mul_le_mul_of_nonneg_left hmb (by positivity)
      _ ≤ Ab * (Zm a / r) ^ M * (W * r ^ (2 * A * p) * E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hWr hE) (by positivity)
      _ = Ab * W * E * ((Zm a / r) ^ M * r ^ (2 * A * p)) := by ring
      _ ≤ Ab * W * E * r ^ (-μ) := mul_le_mul_of_nonneg_left hZpow (by positivity)
  have h2d : (0 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (4 / t) := by positivity
  calc |heatHessianConv t i j f x|
      ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (4 / t) * ∫ z, euclideanHeatKernel t (x - z) * b z := hmain
    _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (4 / t) * ((Ag + Ab * W * E) * r ^ (-μ)) := by
        rw [hI]
        refine mul_le_mul_of_nonneg_left ?_ h2d
        linarith
    _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (4 / t) * ((Ag + Ab * W * E) * (2 * t ^ (-(μ / 2)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrμ (by positivity)) h2d
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) * 2 * (Ag + Ab * W * E) * (4 / t * t ^ (-(μ / 2))) := by ring
    _ = _ := by rw [htpow]; ring

/-- **The analogue of (6.11) from Proposition 3.21**, for one exponent `s < τ`, from the bounds of
Proposition 3.21 at the exponent `τ` (constant `C₀`, rate `μ₀`). Filled gap (see the module
docstring): the semigroup identity of Lemma 6.1, Step 3, Proposition 3.21 at the lattice centres
and a union bound over them. The scale is `X' = √2 max(Z, 1)^{τ/s}` with
`Z = sup_m X(m)/(1 + |m|)^γ`, `γ = (1 − s/τ)/2`; the rate is `μ = min(μ₀, 1)`. It is the case
`A = 1/2` of `heatHessian_correctedFlux_rate_of_gaussianRate_of_growth`. -/
theorem heatHessian_correctedFlux_rate_of_gaussianRate (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ)
    {C₀ μ₀ τ s : ℝ} (hC₀ : 0 < C₀) (hμ₀ : 0 < μ₀) (hs : 0 < s) (hsτ : s < τ) :
    ∃ C μ Cs : ℝ, 0 < C ∧ 0 < μ ∧ μ = min μ₀ 1 ∧ 0 < Cs ∧
      ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P → ∀ S : HomogenizationData P,
        GaussianCorrectorRate P S τ C₀ μ₀ →
        ∃ X : CoefficientField d Λ → ℝ, OsBound P X s Cs ∧ ∀ᵐ a ∂P, 1 ≤ X a ∧
          ∀ e : Vec d, euclideanNorm e ≤ 1 → ∀ (i j k : Fin d) (t : ℝ) (x : Vec d),
            X a ≤ Real.sqrt t → euclideanNorm x ≤ Real.sqrt t →
              |heatHessianConv t i j (fun y => ((a y).mulVec (correctedField S a e y)) k) x| ≤
                C * t ^ (-(1 + μ / 2)) := by
  obtain ⟨C, μ, Cs, hC, hμ, hμeq, hCs, h⟩ :=
    heatHessian_correctedFlux_rate_of_gaussianRate_of_growth (A := 1 / 2) hd hΛ hC₀ hμ₀ hs hsτ
      le_rfl
  refine ⟨C, μ, Cs, hC, hμ, hμeq, hCs, fun P hP S hrate => ?_⟩
  obtain ⟨X, hXos, hX⟩ := h P hP S hrate
  refine ⟨X, hXos, hX.mono fun a ha => ⟨ha.1, fun e he i j k t x hXt hxt => ?_⟩⟩
  refine ha.2 e he i j k t x hXt ?_
  have h1 : 1 ≤ Real.sqrt t := ha.1.trans hXt
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
  linarith

/-- **The analogue of (6.11) from Proposition 3.21, with constants chosen before the law.**
For every `s ∈ (0, d)` there are `C, μ > 0` and, for every law, a scale `X' ≤ O_s(C')` such that,
almost surely, for every slope `|e| ≤ 1`, all `i, j, k`, every `t` with `√t ≥ X'` and every
`|x| ≤ √t`, `|∫ (a(e + ∇φ_e))_k(y) ∂_j∂_iΦ(t, x − y) dy| ≤ C t^{−1−μ/2}`. Filled gap: (approved
lc-coord2 9 Dec 19:56Z, checked lc-chk2 19:49Z); see the module docstring. -/
theorem exists_heatHessian_correctedFlux_rate (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ C μ Cs : ℝ → ℝ, (∀ s : ℝ, 0 < s → s < d → 0 < C s ∧ 0 < μ s ∧ 0 < Cs s) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
        ∀ s : ℝ, 0 < s → s < d → ∃ X : CoefficientField d Λ → ℝ, OsBound P X s (Cs s) ∧
          ∀ᵐ a ∂P, 1 ≤ X a ∧ ∀ e : Vec d, euclideanNorm e ≤ 1 →
            ∀ (i j k : Fin d) (t : ℝ) (x : Vec d),
              X a ≤ Real.sqrt t → euclideanNorm x ≤ Real.sqrt t →
                |heatHessianConv t i j (fun y => ((a y).mulVec (correctedField S a e y)) k) x| ≤
                  C s * t ^ (-(1 + μ s / 2)) := by
  obtain ⟨Cr, μr, hCμ, hrate⟩ := uniformGaussianCorrectorRate d hd Λ hΛ
  have hfix : ∀ s : ℝ, 0 < s → s < d → ∃ C μ Cs : ℝ, 0 < C ∧ 0 < μ ∧ 0 < Cs ∧
      ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P → ∀ S : HomogenizationData P,
        GaussianCorrectorRate P S ((s + d) / 2) (Cr ((s + d) / 2)) (μr ((s + d) / 2)) →
        ∃ X : CoefficientField d Λ → ℝ, OsBound P X s Cs ∧ ∀ᵐ a ∂P, 1 ≤ X a ∧
          ∀ e : Vec d, euclideanNorm e ≤ 1 → ∀ (i j k : Fin d) (t : ℝ) (x : Vec d),
            X a ≤ Real.sqrt t → euclideanNorm x ≤ Real.sqrt t →
              |heatHessianConv t i j (fun y => ((a y).mulVec (correctedField S a e y)) k) x| ≤
                C * t ^ (-(1 + μ / 2)) := by
    intro s hs hsd
    obtain ⟨hC, hμ⟩ := hCμ ((s + d) / 2) (by linarith) (by linarith)
    obtain ⟨C, μ, Cs, h1, h2, -, h3, h4⟩ :=
      heatHessian_correctedFlux_rate_of_gaussianRate (Λ := Λ) (τ := (s + d) / 2) hd
        (by linarith) hC hμ hs (by linarith)
    exact ⟨C, μ, Cs, h1, h2, h3, h4⟩
  choose! C μ Cs hC hμ hCs hmain using hfix
  refine ⟨C, μ, Cs, fun s hs hsd => ⟨hC s hs hsd, hμ s hs hsd, hCs s hs hsd⟩, fun P hP => ?_⟩
  obtain ⟨S, hS⟩ := hrate P hP
  exact ⟨S, fun s hs hsd => hmain s hs hsd P hP S (hS _ (by linarith) (by linarith))⟩

end QSH
