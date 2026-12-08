import QuantitativeStochasticHomogenization.Front.Notation
import QuantitativeStochasticHomogenization.Ch05.Sec02.VectorWhiteNoise
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The quadratic-form white noise (5.75)-(5.76)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.4, (5.75)-(5.76), the limit objects of Theorem 5.26 and Theorem 5.32.

The definitions `pairVec`, `quadFormValue`, `IsGaussianQuadraticForm`, `quadIndex`,
`quadFormCovariance`, `quadCoeff` and `quadNoiseTest` are the approved statements of
Proposition 5.25 and Theorem 5.26. For a Gaussian quadratic form `Q` of law `μ` ((5.75)) and a
vector white noise `W` with the covariance `K` of the entries `(Q_{ij})`, `W (quadNoiseTest f p q)`
is `∫ f(x) W(x, p, q) dx` of (5.76). We prove:

* the coefficients `c(p, q) = (½ v_i v_j)_{ij}`, `v = (p, q)`, are quadratic in `(p, q)`
  (`quadCoeff_smul_smul`, `quadCoeff_add_add_sub_sub`, polarization `quadCoeff_polarization`),
  and `⟪c(p, q), (M_{ij})⟫ = Q(p, q)` (`inner_quadCoeff`);
* `⟪c, K c'⟫ = E[⟪c, Q⟫⟪c', Q⟫]` and `K` is positive semidefinite (`quadFormCovariance_posSemidef`);
* for any vector white noise: a.s. linearity on finite sums, the law of a finite linear
  combination, and the joint law of finitely many evaluations is the centred
  `multivariateGaussian` with covariance `(∫ ⟪g_k, K g_l⟫)_{kl}`, also in characteristic
  function form;
* for the quadratic-form white noise: `W (quadNoiseTest f p q)` is a.s. linear in `f` and
  quadratic in `(p, q)`, it has the law of `‖f‖_{L²} Q(p, q)` (the sentence after (5.76)), and the
  joint law of finitely many `W (quadNoiseTest f_k p_k q_k)` is the centred Gaussian vector with
  covariance `(∫ f_k f_l) E[Q(p_k, q_k) Q(p_l, q_l)]`.
-/

open MeasureTheory ProbabilityTheory Filter Complex
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The approved definitions (5.75)-(5.76) -/

/-- The vector `(p, q) ∈ ℝ^{2d}`. -/
def pairVec (p q : Vec d) : Fin (d + d) → ℝ := Fin.append p q

/-- The quadratic form `Q(p, q) = ½ (p, q)·Q(p, q)` of a `2d × 2d` matrix (5.75). -/
def quadFormValue (M : Fin (d + d) → Fin (d + d) → ℝ) (p q : Vec d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, pairVec p q i * M i j * pairVec p q j

/-- **A Gaussian quadratic form on `ℝ^d × ℝ^d`**, given by the law `μ` of its random symmetric
`2d × 2d` matrix: the entries form a centred Gaussian vector and the matrix is almost surely
symmetric (Section 5.4, before Proposition 5.25). -/
def IsGaussianQuadraticForm (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)) : Prop :=
  IsGaussian (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) ∧
    (∀ i j, ∫ M, M i j ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) = 0) ∧
    ∀ᵐ M ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)), ∀ i j, M i j = M j i

/-- The `(2d)²` entries of a `2d × 2d` matrix, as `Fin ((d + d) * (d + d))`. -/
def quadIndex (k : Fin ((d + d) * (d + d))) : Fin (d + d) × Fin (d + d) :=
  finProdFinEquiv.symm k

/-- The covariance matrix of the entries `(Q_{ij})` of a Gaussian quadratic form (centred). -/
def quadFormCovariance (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)) :
    Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ := fun k l =>
  ∫ M, M (quadIndex k).1 (quadIndex k).2 * M (quadIndex l).1 (quadIndex l).2
    ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ))

/-- The coefficients `(½ v_i v_j)_{ij}`, `v = (p, q)`, so that
`W(·, p, q) = Σ_{ij} ½ v_i v_j W_{ij}` (5.75). -/
def quadCoeff (p q : Vec d) : EuclideanSpace ℝ (Fin ((d + d) * (d + d))) :=
  WithLp.toLp 2 fun k => (1 / 2 : ℝ) * pairVec p q (quadIndex k).1 * pairVec p q (quadIndex k).2

/-- The vector test `f ⊗ (½ v_i v_j)_{ij}`: for a vector white noise `W`,
`W (quadNoiseTest f p q)` is `∫ f(x) W(x, p, q) dx` of (5.76). -/
def quadNoiseTest (f : Lp ℝ 2 (volume : Measure (Vec d))) (p q : Vec d) :
    Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (quadCoeff p q)).compLp f


/-! ## The coefficients `c(p, q)` are quadratic in `(p, q)` -/

theorem pairVec_add (p q p' q' : Vec d) :
    pairVec (p + p') (q + q') = pairVec p q + pairVec p' q' := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [pairVec, Fin.append_left, Fin.append_right, Pi.add_apply]

theorem pairVec_sub (p q p' q' : Vec d) :
    pairVec (p - p') (q - q') = pairVec p q - pairVec p' q' := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [pairVec, Fin.append_left, Fin.append_right, Pi.sub_apply]

theorem pairVec_smul (t : ℝ) (p q : Vec d) : pairVec (t • p) (t • q) = t • pairVec p q := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [pairVec, Fin.append_left, Fin.append_right, Pi.smul_apply]

/-- `c(tp, tq) = t² c(p, q)` (5.75). -/
theorem quadCoeff_smul_smul (t : ℝ) (p q : Vec d) :
    quadCoeff (t • p) (t • q) = t ^ 2 • quadCoeff p q := by
  ext k
  simp only [quadCoeff, pairVec_smul, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The parallelogram identity for `c(p, q)` (5.75). -/
theorem quadCoeff_add_add_sub_sub (p q p' q' : Vec d) :
    quadCoeff (p + p') (q + q') + quadCoeff (p - p') (q - q') =
      (2 : ℝ) • quadCoeff p q + (2 : ℝ) • quadCoeff p' q' := by
  ext k
  simp only [quadCoeff, pairVec_add, pairVec_sub, PiLp.add_apply, PiLp.smul_apply, Pi.add_apply,
    Pi.sub_apply, smul_eq_mul]
  ring

/-- Polarization of `c(p, q)`: `c(v + w) - c(v - w) = (v_i w_j + w_i v_j)_{ij}` (5.75). -/
theorem quadCoeff_polarization (p q p' q' : Vec d) (k : Fin ((d + d) * (d + d))) :
    (quadCoeff (p + p') (q + q') - quadCoeff (p - p') (q - q')) k =
      pairVec p q (quadIndex k).1 * pairVec p' q' (quadIndex k).2 +
        pairVec p' q' (quadIndex k).1 * pairVec p q (quadIndex k).2 := by
  simp only [quadCoeff, pairVec_add, pairVec_sub, PiLp.sub_apply, Pi.add_apply, Pi.sub_apply]
  ring

/-- `⟪c(p, q), (M_{ij})_{ij}⟫ = Q(p, q)` (5.75). -/
theorem inner_quadCoeff (M : Fin (d + d) → Fin (d + d) → ℝ) (p q : Vec d) :
    ⟪quadCoeff p q, WithLp.toLp 2 fun k => M (quadIndex k).1 (quadIndex k).2⟫ =
      quadFormValue M p q := by
  rw [quadCoeff, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial, quadIndex]
  rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun x => M x.1 x.2 * (1 / 2 * pairVec p q x.1 * pairVec p q x.2)),
    Fintype.sum_prod_type, quadFormValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## The covariance `K` of the entries -/

/-- `⟪x, K y⟫ = Σ_{kl} x_k y_l K_{kl}`. -/
theorem inner_toEuclideanLin_eq_sum {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Matrix.toEuclideanLin K y⟫ = ∑ k, ∑ l, x.ofLp k * y.ofLp l * K k l := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, dotProduct, Matrix.mulVec, star_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

section Covariance

variable {μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)}

theorem integrable_entry_mul_entry (hμ : IsGaussianQuadraticForm μ) (i j i' j' : Fin (d + d)) :
    Integrable (fun M : Fin (d + d) → Fin (d + d) → ℝ => M i j * M i' j')
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
  have := hμ.1
  have h (a b : Fin (d + d)) : MemLp (fun M : Fin (d + d) → Fin (d + d) → ℝ => M a b) 2
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
    let L : StrongDual ℝ (Fin (d + d) → Fin (d + d) → ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => ℝ) b).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => Fin (d + d) → ℝ) a)
    have hL := IsGaussian.memLp_dual (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) L 2
      (by simp)
    exact hL
  exact (h i j).integrable_mul (h i' j')

/-- `⟪x, K y⟫ = E[⟪x, (Q_{ij})⟫ ⟪y, (Q_{ij})⟫]` for the covariance `K` of the entries. -/
theorem inner_toEuclideanLin_quadFormCovariance (hμ : IsGaussianQuadraticForm μ)
    (x y : EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) :
    ⟪x, Matrix.toEuclideanLin (quadFormCovariance μ) y⟫ =
      ∫ M, ⟪x, WithLp.toLp 2 fun k => M (quadIndex k).1 (quadIndex k).2⟫ *
        ⟪y, WithLp.toLp 2 fun k => M (quadIndex k).1 (quadIndex k).2⟫
        ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
  have hint (k l : Fin ((d + d) * (d + d))) := integrable_entry_mul_entry hμ
    (quadIndex k).1 (quadIndex k).2 (quadIndex l).1 (quadIndex l).2
  have h : ∀ M : Fin (d + d) → Fin (d + d) → ℝ,
      ⟪x, WithLp.toLp 2 fun k => M (quadIndex k).1 (quadIndex k).2⟫ *
        ⟪y, WithLp.toLp 2 fun k => M (quadIndex k).1 (quadIndex k).2⟫ =
      ∑ k, ∑ l, x.ofLp k * y.ofLp l * (M (quadIndex k).1 (quadIndex k).2 *
        M (quadIndex l).1 (quadIndex l).2) := by
    intro M
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  simp_rw [h]
  rw [inner_toEuclideanLin_eq_sum,
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hint k l).const_mul _]
  simp_rw [integral_finsetSum _ fun l _ => (hint _ l).const_mul _, integral_const_mul]
  rfl

/-- The covariance of `⟪c(p, q), (Q_{ij})⟫ = Q(p, q)`: `⟪c, K c'⟫ = E[Q(p, q) Q(p', q')]`. -/
theorem inner_quadCoeff_quadFormCovariance (hμ : IsGaussianQuadraticForm μ) (p q p' q' : Vec d) :
    ⟪quadCoeff p q, Matrix.toEuclideanLin (quadFormCovariance μ) (quadCoeff p' q')⟫ =
      ∫ M, quadFormValue M p q * quadFormValue M p' q'
        ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
  simp_rw [inner_toEuclideanLin_quadFormCovariance hμ, inner_quadCoeff]

/-- The covariance `K` of the entries of a Gaussian quadratic form is positive semidefinite. -/
theorem quadFormCovariance_posSemidef (hμ : IsGaussianQuadraticForm μ) :
    (quadFormCovariance μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext k l
    simp [quadFormCovariance, mul_comm]
  · have e : star x ⬝ᵥ (quadFormCovariance μ) *ᵥ x = ⟪WithLp.toLp 2 x,
        Matrix.toEuclideanLin (quadFormCovariance μ) (WithLp.toLp 2 x)⟫ := by
      rw [inner_toEuclideanLin_eq_sum]
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [e, inner_toEuclideanLin_quadFormCovariance hμ]
    exact integral_nonneg fun M => mul_self_nonneg _

end Covariance

/-! ## Finitely many evaluations of a vector white noise -/

namespace WhiteNoise

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {K : Matrix (Fin n) (Fin n) ℝ}
  {W : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ)) → Ω → ℝ}

theorem inner_toEuclideanLin_self_nonneg {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ ⟪y, Matrix.toEuclideanLin K y⟫ := by
  have := hK.dotProduct_mulVec_nonneg y.ofLp
  rw [inner_toEuclideanLin_eq_sum]
  convert this using 1
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- A vector white noise is almost surely linear on finite sums (Definition 5.5). -/
theorem IsVectorWhiteNoise.ae_eq_sum (hW : IsVectorWhiteNoise d n P K W) {ι : Type*}
    (s : Finset ι) (t : ι → ℝ)
    (g : ι → Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ))) :
    W (∑ k ∈ s, t k • g k) =ᵐ[P] fun o => ∑ k ∈ s, t k * W (g k) o := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [hW.2.1 1 0 0] with o ho
    simp only [one_smul, add_zero, Pi.add_apply] at ho
    simp only [Finset.sum_empty]
    linarith
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [hW.2.1 (t a) (g a) (∑ k ∈ s, t k • g k), ih] with o h1 h2
    rw [h1, Finset.sum_insert ha, Pi.add_apply, Pi.smul_apply, h2, smul_eq_mul]

theorem IsVectorWhiteNoise.ae_eq_add (hW : IsVectorWhiteNoise d n P K W)
    (f g : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ))) :
    W (f + g) =ᵐ[P] W f + W g := by
  simpa using hW.2.1 1 f g

theorem IsVectorWhiteNoise.ae_eq_smul (hW : IsVectorWhiteNoise d n P K W) (a : ℝ)
    (f : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ))) :
    W (a • f) =ᵐ[P] a • W f := by
  filter_upwards [hW.ae_eq_sum {0} (fun _ => a) (fun _ => f)] with o h
  simpa using h

/-- `∫ ⟪f, K g⟫` as the `L²` pairing of `f` with `K g`. -/
theorem integral_inner_toEuclideanLin (K : Matrix (Fin n) (Fin n) ℝ)
    (f g : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ))) :
    ∫ x, ⟪f x, Matrix.toEuclideanLin K (g x)⟫ =
      ⟪f, (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin K)).compLp g⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin K)).coeFn_compLp g]
    with x hx
  rw [hx]
  rfl

/-- Expansion of the variance of a finite linear combination. -/
theorem integral_inner_toEuclideanLin_sum (K : Matrix (Fin n) (Fin n) ℝ) {ι : Type*}
    [Fintype ι] (t : ι → ℝ)
    (g : ι → Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ))) :
    ∫ x, ⟪(∑ k, t k • g k) x, Matrix.toEuclideanLin K ((∑ k, t k • g k) x)⟫ =
      ∑ k, ∑ l, t k * t l * ∫ x, ⟪g k x, Matrix.toEuclideanLin K (g l x)⟫ := by
  simp_rw [integral_inner_toEuclideanLin]
  set T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin K)
  change ⟪∑ k, t k • g k, T.compLpₗ 2 volume (∑ l, t l • g l)⟫ = _
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.compLpₗ_apply]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- The law of a finite linear combination `Σ t_k W(g_k)`: centred Gaussian with variance
`Σ_{kl} t_k t_l ∫ ⟪g_k, K g_l⟫` (Definition 5.5). -/
theorem IsVectorWhiteNoise.map_sum (hW : IsVectorWhiteNoise d n P K W) {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (g : ι → Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ))) :
    P.map (fun o => ∑ k, t k * W (g k) o) =
      gaussianReal 0
        (∑ k, ∑ l, t k * t l * ∫ x, ⟪g k x, Matrix.toEuclideanLin K (g l x)⟫).toNNReal := by
  rw [← Measure.map_congr (hW.ae_eq_sum Finset.univ t g), hW.2.2,
    integral_inner_toEuclideanLin_sum]

/-- For `K ≥ 0`, the covariance matrix `(∫ ⟪g_k, K g_l⟫)_{kl}` is positive semidefinite. -/
theorem posSemidef_integral_inner_toEuclideanLin (hK : K.PosSemidef) {ι : Type*} [Fintype ι]
    (g : ι → Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ))) :
    Matrix.PosSemidef
      ((fun k l => ∫ x, ⟪g k x, Matrix.toEuclideanLin K (g l x)⟫) : Matrix ι ι ℝ) := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.2 hK.1
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t => ?_
  · refine Matrix.IsHermitian.ext fun k l => ?_
    rw [star_trivial]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← hsymm, real_inner_comm]
  · have h := integral_inner_toEuclideanLin_sum (d := d) K t g
    have hq : ∑ k, ∑ l, t k * t l * ∫ x, ⟪g k x, Matrix.toEuclideanLin K (g l x)⟫ =
        star t ⬝ᵥ
          (fun k l => ∫ x, ⟪g k x, Matrix.toEuclideanLin K (g l x)⟫ : Matrix ι ι ℝ) *ᵥ t := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [← hq, ← h]
    exact integral_nonneg fun x => inner_toEuclideanLin_self_nonneg hK _

/-- The joint characteristic function of finitely many evaluations `(W(g_k))_k`. -/
theorem IsVectorWhiteNoise.integral_cexp_sum (hW : IsVectorWhiteNoise d n P K W)
    (hK : K.PosSemidef) {ι : Type*} [Fintype ι] (t : ι → ℝ)
    (g : ι → Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ))) :
    ∫ o, cexp ((∑ k, t k * W (g k) o : ℝ) * I) ∂P =
      cexp (-((∑ k, ∑ l, t k * t l * ∫ x, ⟪g k x, Matrix.toEuclideanLin K (g l x)⟫ : ℝ) : ℂ)
        / 2) := by
  have hmeas : AEMeasurable (fun o => ∑ k, t k * W (g k) o) P :=
    (Finset.measurable_sum _ fun k _ => (hW.1 (g k)).const_mul (t k)).aemeasurable
  have hnn : 0 ≤ ∑ k, ∑ l, t k * t l * ∫ x, ⟪g k x, Matrix.toEuclideanLin K (g l x)⟫ := by
    rw [← integral_inner_toEuclideanLin_sum]
    exact integral_nonneg fun x => inner_toEuclideanLin_self_nonneg hK _
  have h := charFun_gaussianReal (μ := 0)
    (v := (∑ k, ∑ l, t k * t l * ∫ x, ⟪g k x, Matrix.toEuclideanLin K (g l x)⟫).toNNReal) 1
  rw [← hW.map_sum t g, charFun_apply_real, integral_map hmeas (by fun_prop)] at h
  simp only [Complex.ofReal_one, one_mul, one_pow, mul_one, Complex.ofReal_zero, mul_zero,
    zero_mul, zero_sub] at h
  rw [h, Real.coe_toNNReal _ hnn]
  ring_nf

/-- **The joint law of finitely many evaluations** of a vector white noise with covariance
`K ≥ 0`: `(W(g_k))_k` is the centred Gaussian vector with covariance `(∫ ⟪g_k, K g_l⟫)_{kl}`
(Definition 5.5). -/
theorem IsVectorWhiteNoise.map_eq_multivariateGaussian (hW : IsVectorWhiteNoise d n P K W)
    (hK : K.PosSemidef) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → Lp (EuclideanSpace ℝ (Fin n)) 2 (volume : Measure (Fin d → ℝ))) :
    P.map (fun o => WithLp.toLp 2 fun k => W (g k) o) =
      multivariateGaussian 0 fun k l => ∫ x, ⟪g k x, Matrix.toEuclideanLin K (g l x)⟫ := by
  have hmeas : Measurable (fun o => WithLp.toLp 2 fun k => W (g k) o) :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun k => hW.1 (g k))
  have hS := posSemidef_integral_inner_toEuclideanLin (d := d) hK g
  set S : Matrix ι ι ℝ := fun k l => ∫ x, ⟪g k x, Matrix.toEuclideanLin K (g l x)⟫ with hSdef
  have : IsProbabilityMeasure (multivariateGaussian (0 : EuclideanSpace ℝ ι) S) := inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hS,
    charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have e : ∀ o, ⟪WithLp.toLp 2 (fun k => W (g k) o), t⟫ = ∑ k, t.ofLp k * W (g k) o := by
    intro o
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  simp_rw [e]
  rw [hW.integral_cexp_sum hK t.ofLp g, inner_zero_right]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.ofReal_zero, zero_mul, zero_sub,
    Complex.ofReal_sum, Complex.ofReal_mul, neg_div]
  congr 2
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end WhiteNoise

/-! ## The quadratic-form white noise (5.76) -/

section QuadNoise

open ContinuousLinearMap in
private theorem smulRight_compLp_add (f : Lp ℝ 2 (volume : Measure (Vec d)))
    (c c' : EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) :
    (smulRight (ContinuousLinearMap.id ℝ ℝ) (c + c')).compLp f =
      (smulRight (ContinuousLinearMap.id ℝ ℝ) c).compLp f +
        (smulRight (ContinuousLinearMap.id ℝ ℝ) c').compLp f := by
  rw [← add_compLp]
  congr 1
  ext
  simp

open ContinuousLinearMap in
private theorem smulRight_compLp_smul (f : Lp ℝ 2 (volume : Measure (Vec d))) (a : ℝ)
    (c : EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) :
    (smulRight (ContinuousLinearMap.id ℝ ℝ) (a • c)).compLp f =
      a • (smulRight (ContinuousLinearMap.id ℝ ℝ) c).compLp f := by
  rw [← smul_compLp]
  congr 1
  ext
  simp

/-- `f ↦ f ⊗ c(p, q)` is linear (5.76). -/
theorem quadNoiseTest_add (a : ℝ) (f g : Lp ℝ 2 (volume : Measure (Vec d))) (p q : Vec d) :
    quadNoiseTest (a • f + g) p q = a • quadNoiseTest f p q + quadNoiseTest g p q := by
  simp only [quadNoiseTest, ← ContinuousLinearMap.compLpₗ_apply, map_add, map_smul]

/-- `quadNoiseTest f (tp) (tq) = t² quadNoiseTest f p q` (5.75)-(5.76). -/
theorem quadNoiseTest_smul_smul (t : ℝ) (f : Lp ℝ 2 (volume : Measure (Vec d))) (p q : Vec d) :
    quadNoiseTest f (t • p) (t • q) = t ^ 2 • quadNoiseTest f p q := by
  rw [quadNoiseTest, quadCoeff_smul_smul, smulRight_compLp_smul, quadNoiseTest]

/-- The parallelogram identity for `quadNoiseTest f` in `(p, q)` (5.75)-(5.76). -/
theorem quadNoiseTest_add_add_sub_sub (f : Lp ℝ 2 (volume : Measure (Vec d))) (p q p' q' : Vec d) :
    quadNoiseTest f (p + p') (q + q') + quadNoiseTest f (p - p') (q - q') =
      (2 : ℝ) • quadNoiseTest f p q + (2 : ℝ) • quadNoiseTest f p' q' := by
  simp only [quadNoiseTest]
  rw [← smulRight_compLp_add, quadCoeff_add_add_sub_sub, smulRight_compLp_add,
    smulRight_compLp_smul, smulRight_compLp_smul]

/-- `∫ ⟪f ⊗ c(p, q), K (g ⊗ c(p', q'))⟫ = (∫ f g) ⟪c(p, q), K c(p', q')⟫`. -/
theorem integral_inner_quadNoiseTest
    (K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ)
    (f g : Lp ℝ 2 (volume : Measure (Vec d))) (p q p' q' : Vec d) :
    ∫ x, ⟪quadNoiseTest f p q x, Matrix.toEuclideanLin K (quadNoiseTest g p' q' x)⟫ =
      (∫ x, f x * g x) * ⟪quadCoeff p q, Matrix.toEuclideanLin K (quadCoeff p' q')⟫ := by
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (quadCoeff p q)) f,
    ContinuousLinearMap.coeFn_compLp
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (quadCoeff p' q')) g]
    with x hf hg
  simp only [quadNoiseTest]
  rw [hf, hg]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_smul,
    real_inner_smul_left, real_inner_smul_right]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {K : Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ}
  {W : Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) → Ω → ℝ}

/-- `∫ f W(·, p, q)` is almost surely linear in `f` (5.76). -/
theorem WhiteNoise.IsVectorWhiteNoise.quadNoiseTest_add_ae
    (hW : WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) P K W) (a : ℝ)
    (f g : Lp ℝ 2 (volume : Measure (Vec d))) (p q : Vec d) :
    W (quadNoiseTest (a • f + g) p q) =ᵐ[P]
      a • W (quadNoiseTest f p q) + W (quadNoiseTest g p q) := by
  rw [quadNoiseTest_add]
  exact hW.2.1 _ _ _

/-- `∫ f W(·, tp, tq) = t² ∫ f W(·, p, q)` almost surely (5.75)-(5.76). -/
theorem WhiteNoise.IsVectorWhiteNoise.quadNoiseTest_smul_smul_ae
    (hW : WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) P K W) (t : ℝ)
    (f : Lp ℝ 2 (volume : Measure (Vec d))) (p q : Vec d) :
    W (quadNoiseTest f (t • p) (t • q)) =ᵐ[P] t ^ 2 • W (quadNoiseTest f p q) := by
  rw [quadNoiseTest_smul_smul]
  exact hW.ae_eq_smul _ _

/-- Polarization: the parallelogram identity for `(p, q) ↦ ∫ f W(·, p, q)`, almost surely. -/
theorem WhiteNoise.IsVectorWhiteNoise.quadNoiseTest_add_add_sub_sub_ae
    (hW : WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) P K W)
    (f : Lp ℝ 2 (volume : Measure (Vec d))) (p q p' q' : Vec d) :
    W (quadNoiseTest f (p + p') (q + q')) + W (quadNoiseTest f (p - p') (q - q')) =ᵐ[P]
      (2 : ℝ) • W (quadNoiseTest f p q) + (2 : ℝ) • W (quadNoiseTest f p' q') := by
  filter_upwards [hW.ae_eq_add (quadNoiseTest f (p + p') (q + q'))
      (quadNoiseTest f (p - p') (q - q')),
    hW.2.1 2 (quadNoiseTest f p q) ((2 : ℝ) • quadNoiseTest f p' q'),
    hW.ae_eq_smul 2 (quadNoiseTest f p' q')] with o h1 h2 h3
  simp only [Pi.add_apply, Pi.smul_apply] at h1 h2 h3 ⊢
  rw [← h1, quadNoiseTest_add_add_sub_sub, h2, h3]

/-- `∫ f W(·, p, q)` is a centred Gaussian of variance `∫ f² · ⟪c(p, q), K c(p, q)⟫` (5.76). -/
theorem WhiteNoise.IsVectorWhiteNoise.map_quadNoiseTest
    (hW : WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) P K W)
    (f : Lp ℝ 2 (volume : Measure (Vec d))) (p q : Vec d) :
    P.map (W (quadNoiseTest f p q)) = gaussianReal 0
      ((∫ x, f x ^ 2) * ⟪quadCoeff p q, Matrix.toEuclideanLin K (quadCoeff p q)⟫).toNNReal := by
  rw [hW.2.2, integral_inner_quadNoiseTest]
  simp only [sq]

theorem integrable_entry {μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)}
    (hμ : IsGaussianQuadraticForm μ) (i j : Fin (d + d)) :
    Integrable (fun M : Fin (d + d) → Fin (d + d) → ℝ => M i j)
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
  have := hμ.1
  let L : StrongDual ℝ (Fin (d + d) → Fin (d + d) → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => Fin (d + d) → ℝ) i)
  have hL := IsGaussian.integrable_dual (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) L
  exact hL

/-- **The law of (5.76)**: for the quadratic-form white noise, `∫ f W(·, p, q)` has the same law
as `‖f‖_{L²} Q(p, q)` (the sentence after (5.76)). -/
theorem WhiteNoise.IsVectorWhiteNoise.map_quadNoiseTest_eq_map_quadFormValue
    {μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)} (hμ : IsGaussianQuadraticForm μ)
    (hW : WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) P (quadFormCovariance μ) W)
    (f : Lp ℝ 2 (volume : Measure (Vec d))) (p q : Vec d) :
    P.map (W (quadNoiseTest f p q)) =
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)).map fun M => ‖f‖ * quadFormValue M p q := by
  have := hμ.1
  let L : StrongDual ℝ (Fin (d + d) → Fin (d + d) → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun M => ‖f‖ * quadFormValue M p q
      map_add' := fun M N => by
        simp only [quadFormValue, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a M => by
        simp only [quadFormValue, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring }
  have hL : (fun M => ‖f‖ * quadFormValue M p q) = ⇑L := rfl
  have hmean : ∫ M, L M ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) = 0 := by
    rw [← hL]
    simp only [quadFormValue]
    rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => ((integrable_entry hμ i j).const_mul _).mul_const _]
    simp_rw [integral_finsetSum _ fun j _ => ((integrable_entry hμ _ j).const_mul _).mul_const _,
      integral_mul_const, integral_const_mul, hμ.2.1]
    simp
  have hf : ‖f‖ ^ 2 = ∫ x, f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [sq]
  rw [hL, IsGaussian.map_eq_gaussianReal L, hmean, hW.map_quadNoiseTest,
    variance_of_integral_eq_zero L.continuous.measurable.aemeasurable hmean,
    inner_quadCoeff_quadFormCovariance hμ, ← hf, ← integral_const_mul]
  congr 2
  refine integral_congr_ae (ae_of_all _ fun M => ?_)
  rw [← hL]
  ring

/-- **The joint law of finitely many (5.76)**: `(∫ f_k W(·, p_k, q_k))_k` is the centred Gaussian
vector with covariance `(∫ f_k f_l) E[Q(p_k, q_k) Q(p_l, q_l)]`. -/
theorem WhiteNoise.IsVectorWhiteNoise.map_quadNoiseTest_eq_multivariateGaussian
    {μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)} (hμ : IsGaussianQuadraticForm μ)
    (hW : WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) P (quadFormCovariance μ) W)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Lp ℝ 2 (volume : Measure (Vec d)))
    (p q : ι → Vec d) :
    P.map (fun o => WithLp.toLp 2 fun k => W (quadNoiseTest (f k) (p k) (q k)) o) =
      multivariateGaussian 0 fun k l => (∫ x, f k x * f l x) *
        ∫ M, quadFormValue M (p k) (q k) * quadFormValue M (p l) (q l)
          ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ)) := by
  rw [hW.map_eq_multivariateGaussian (quadFormCovariance_posSemidef hμ)]
  simp_rw [integral_inner_quadNoiseTest, inner_quadCoeff_quadFormCovariance hμ]

/-- The joint characteristic function of finitely many (5.76), as used for limits in law. -/
theorem WhiteNoise.IsVectorWhiteNoise.integral_cexp_quadNoiseTest
    {μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)} (hμ : IsGaussianQuadraticForm μ)
    (hW : WhiteNoise.IsVectorWhiteNoise d ((d + d) * (d + d)) P (quadFormCovariance μ) W)
    {ι : Type*} [Fintype ι] (t : ι → ℝ) (f : ι → Lp ℝ 2 (volume : Measure (Vec d)))
    (p q : ι → Vec d) :
    ∫ o, cexp ((∑ k, t k * W (quadNoiseTest (f k) (p k) (q k)) o : ℝ) * I) ∂P =
      cexp (-((∑ k, ∑ l, t k * t l * ((∫ x, f k x * f l x) *
        ∫ M, quadFormValue M (p k) (q k) * quadFormValue M (p l) (q l)
          ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ))) : ℝ) : ℂ) / 2) := by
  rw [hW.integral_cexp_sum (quadFormCovariance_posSemidef hμ)]
  simp_rw [integral_inner_quadNoiseTest, inner_quadCoeff_quadFormCovariance hμ]

end QuadNoise

end QSH
