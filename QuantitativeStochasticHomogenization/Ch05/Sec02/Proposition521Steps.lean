import QuantitativeStochasticHomogenization.Ch05.Sec02.GaussianComparison
import QuantitativeStochasticHomogenization.Ch05.Sec02.VectorWhiteNoiseMajorant

/-!
# Proposition 5.21, Step 1: the finite-dimensional laws

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.21, Step 1. Under the law of a vector white noise of covariance `Q` on
smooth tests (Exercise 5.20), the pairings `(W(g_k))_k` with finitely many vector tests form a
centred Gaussian vector of covariance `∫ g_k · Q g_l` (`map_vecPairing_eq_multivariateGaussian`).
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- The covariance `∫ g · Q h` of two vector tests. -/
def vecTestCov (Q : Mat d) (g h : Fin d → NoiseTest d) : ℝ :=
  ∫ y : Vec d, ∑ i, ∑ j, g i y * Q i j * h j y

theorem vecTestCov_self (Q : Mat d) (g : Fin d → NoiseTest d) :
    vecTestCov Q g g = vecTestVariance Q g := rfl

/-- Evaluation of a finite combination of tests. -/
theorem testFunction_sum_smul_apply {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → NoiseTest d) (y : Vec d) :
    (∑ k ∈ s, c k • g k) y = ∑ k ∈ s, c k * g k y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih => simp [Finset.sum_insert hks, ih]

/-- Pathwise linearity of the pairing of a vector sample. -/
theorem vecPairing_sum_smul {ι : Type*} (s : Finset ι) (w : VecNoiseSample d) (c : ι → ℝ)
    (g : ι → Fin d → NoiseTest d) :
    vecPairing w (∑ k ∈ s, c k • g k) = ∑ k ∈ s, c k * vecPairing w (g k) := by
  simp only [vecPairing, Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem integrable_test_mul_test (g h : NoiseTest d) (q : ℝ) :
    Integrable fun y : Vec d => g y * q * h y :=
  ((g.continuous.mul continuous_const).mul h.continuous).integrable_of_hasCompactSupport
    ((g.hasCompactSupport.mul_right).mul_right)

/-- The variance of a finite combination is the quadratic form of the covariance matrix. -/
theorem vecTestVariance_sum_smul {ι : Type*} [Fintype ι] (Q : Mat d) (c : ι → ℝ)
    (g : ι → Fin d → NoiseTest d) :
    vecTestVariance Q (∑ k, c k • g k) =
      ∑ k, ∑ l, c k * c l * vecTestCov Q (g k) (g l) := by
  unfold vecTestVariance vecTestCov
  have e : ∀ y : Vec d, (∑ i, ∑ j, (∑ k, c k • g k) i y * Q i j * (∑ k, c k • g k) j y) =
      ∑ k, ∑ l, c k * c l * ∑ i, ∑ j, g k i y * Q i j * g l j y := by
    intro y
    calc (∑ i, ∑ j, (∑ k, c k • g k) i y * Q i j * (∑ k, c k • g k) j y)
        = ∑ i, ∑ j, ∑ k, ∑ l, c k * c l * (g k i y * Q i j * g l j y) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.sum_apply, Pi.smul_apply, testFunction_sum_smul_apply,
            Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_comm.trans
            (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring)
      _ = ∑ i, ∑ k, ∑ j, ∑ l, c k * c l * (g k i y * Q i j * g l j y) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, c k * c l * (g k i y * Q i j * g l j y) := Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, c k * c l * (g k i y * Q i j * g l j y) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j, c k * c l * (g k i y * Q i j * g l j y) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k, ∑ l, c k * c l * ∑ i, ∑ j, g k i y * Q i j * g l j y := by
          simp only [Finset.mul_sum]
  simp_rw [e]
  have hi : ∀ k l, Integrable fun y : Vec d => ∑ i, ∑ j, g k i y * Q i j * g l j y :=
    fun k l => integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_test_mul_test _ _ _
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hi k l).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => (hi k l).const_mul _]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

/-- The covariance matrix `(∫ g_k · Q g_l)_{k,l}` of finitely many vector tests. -/
def vecTestCovMatrix {n : ℕ} (Q : Mat d) (g : Fin n → Fin d → NoiseTest d) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l => vecTestCov Q (g k) (g l)

theorem dotProduct_mulVec_vecTestCovMatrix {n : ℕ} (Q : Mat d) (g : Fin n → Fin d → NoiseTest d)
    (c : Fin n → ℝ) :
    c ⬝ᵥ vecTestCovMatrix Q g *ᵥ c = vecTestVariance Q (∑ k, c k • g k) := by
  rw [vecTestVariance_sum_smul]
  simp only [dotProduct, Matrix.mulVec, vecTestCovMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- `∫ f·Qf ≥ 0` for nonnegative `Q`. -/
theorem vecTestVariance_nonneg {Q : Mat d} (hQ : Q.PosSemidef) (f : Fin d → NoiseTest d) :
    0 ≤ vecTestVariance Q f := by
  refine integral_nonneg fun y => ?_
  have h := hQ.dotProduct_mulVec_nonneg (fun i => f i y)
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at h
  exact h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

theorem vecTestCov_comm {Q : Mat d} (hQ : Q.PosSemidef) (g h : Fin d → NoiseTest d) :
    vecTestCov Q g h = vecTestCov Q h g := by
  unfold vecTestCov
  congr 1
  funext y
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : Q j i = Q i j := by
    have := congrFun (congrFun hQ.1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [this]
  ring

theorem posSemidef_vecTestCovMatrix {n : ℕ} {Q : Mat d} (hQ : Q.PosSemidef)
    (g : Fin n → Fin d → NoiseTest d) : (vecTestCovMatrix Q g).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun c => ?_
  · ext k l
    simp [vecTestCovMatrix, Matrix.conjTranspose_apply, vecTestCov_comm hQ]
  · simp only [star_trivial]
    rw [dotProduct_mulVec_vecTestCovMatrix]
    exact vecTestVariance_nonneg hQ _

/-- **The finite-dimensional laws of a vector white noise** (Exercise 5.20): under a vector white
noise law of covariance `Q`, the pairings `(W(g_k))_k` with finitely many vector tests form a
centred Gaussian vector of covariance `(∫ g_k · Q g_l)_{k,l}`. -/
theorem map_vecPairing_eq_multivariateGaussian {n : ℕ} {Q : Mat d} (hQ : Q.PosSemidef)
    {P : Measure (VecNoiseSample d)} (h : IsVectorWhiteNoiseLaw Q P)
    (g : Fin n → Fin d → NoiseTest d) :
    P.map (fun w => WithLp.toLp 2 fun k => vecPairing w (g k)) =
      multivariateGaussian 0 (vecTestCovMatrix Q g) := by
  have := h.1
  refine map_eq_multivariateGaussian ?_ (posSemidef_vecTestCovMatrix hQ g) fun t => ?_
  · exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k => measurable_vecPairing _)
  · have e : (fun w : VecNoiseSample d => ⟪WithLp.toLp 2 fun k => vecPairing w (g k), t⟫) =
        fun w => vecPairing w (∑ k, t k • g k) := by
      funext w
      rw [vecPairing_sum_smul, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mul_comm]
    rw [e, h.map_vecPairing hQ, ← dotProduct_mulVec_vecTestCovMatrix]

end QSH.WhiteNoise
