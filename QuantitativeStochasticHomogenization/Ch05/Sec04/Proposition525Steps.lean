import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525InductionLimit
import QuantitativeStochasticHomogenization.Ch05.Sec04.GaussianLimitFromLaplace
import QuantitativeStochasticHomogenization.Ch05.Sec04.NearGaussianAlgebra
import QuantitativeStochasticHomogenization.Ch05.Sec04.JointHeatVersion
import QuantitativeStochasticHomogenization.Ch04.Sec01.Lemma44
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Distributions.Gaussian.Basic
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville

/-!
# Proposition 5.25: the statement and the steps of the assembly

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Proposition 5.25 and its proof. The definitions of the statement (`pairVec`, `quadFormValue`,
`IsGaussianQuadraticForm`, `j1CubeFluctuation`, `IsJ1QuadraticLimit`) are those of the
statement. The steps:

* polarization: `(p, q) ↦ J₁(Φ_{x,t}, p, q)` is almost surely a quadratic form, so it is
  `Q_M(p, q) = ½ (p, q)·M(p, q)` with `M = polarMatrix V` computed from the values `V` at the
  points `fᵢ ± fⱼ`, i.e. `(v, v') ∈ B₁ × B₁` with `B₁` of (5.103), by the bilinear form
  `¼ [J₁(p + p', q + q') - J₁(p - p', q - q')]` at `p, q, p', q' ∈ B₀`
  (`ae_J1Heat_eq_quadFormValue`); the same holds for the left side
  of (5.72) (`versionFluctuation_eq_quadFormValue`);
* the reduction from `J₁` to `J₁^{(δ)}` by (5.85) (`negligible_versionFluctuation_sub`) and from
  the heat scale `r^η` to `r^{η₁}` by Lemma 5.29 (iii) (`negligible_centeredBlock_change`);
* a sequence `X_r → 0` in probability (`Negligible`) and its rules.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Proposition 5.25 -/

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

variable {Λ : ℝ}

/-- The left side of (5.72): `r^{d/2} ⨍_{□_r(z)} (J₁(Φ_{x,r^η}, p, q) - E[J₁(Φ_{x,r^η}, p, q)]) dx`
(the average bar is lost in the extraction; (5.111) confirms it). -/
def j1CubeFluctuation (P : Measure (CoefficientField d Λ)) (η r : ℝ) (z p q : Vec d)
    (a : CoefficientField d Λ) : ℝ :=
  r ^ ((d : ℝ) / 2) * ⨍ x in cube z r,
    (J1Heat a x (r ^ η) p q - ∫ a', J1Heat a' x (r ^ η) p q ∂P) ∂volume

/-- (5.72) jointly over finitely many `(p, q)`: for every `η ∈ [η₁, 1)`, `z ∈ ℝ^d` and
`(p_k, q_k)_{k < n}`, the vector of the left sides of (5.72) converges in law, as `r → ∞`, to
`(Q(p_k, q_k))_k` with `Q` of law `μ`. -/
def IsJ1QuadraticLimit (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P] (η₁ : ℝ)
    (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)) : Prop :=
  ∀ η : ℝ, η₁ ≤ η → η < 1 → ∀ (z : Vec d) (n : ℕ) (p q : Fin n → Vec d),
    TendstoInDistribution
      (fun (r : ℝ) (a : CoefficientField d Λ) (k : Fin n) =>
        j1CubeFluctuation P η r z (p k) (q k) a)
      atTop (fun M k => quadFormValue M (p k) (q k)) (fun _ => P)
      (μ : Measure (Fin (d + d) → Fin (d + d) → ℝ))

/-! ## Polarization -/

/-- The block `p` of a vector `(p, q) ∈ ℝ^{2d}`. -/
def pairFst (v : Fin (d + d) → ℝ) : Vec d := fun i => v (Fin.castAdd d i)

/-- The block `q` of a vector `(p, q) ∈ ℝ^{2d}`. -/
def pairSnd (v : Fin (d + d) → ℝ) : Vec d := fun i => v (Fin.natAdd d i)

private theorem pairFst_pairVec (p q : Vec d) : pairFst (pairVec p q) = p := by
  funext i
  simp [pairFst, pairVec]

private theorem pairSnd_pairVec (p q : Vec d) : pairSnd (pairVec p q) = q := by
  funext i
  exact Fin.append_right p q i

/-- The sign `+1` (`b = 0`) or `-1` (`b = 1`) of the polarization points. -/
def polarSign (b : Fin 2) : ℝ := if b = 0 then 1 else -1

/-- The index `(b, i, j)` of the point `fᵢ + (±1) fⱼ`. -/
def polarIndex (b : Fin 2) (i j : Fin (d + d)) : Fin (2 * ((d + d) * (d + d))) :=
  finProdFinEquiv (b, finProdFinEquiv (i, j))

/-- The points `fᵢ ± fⱼ ∈ ℝ^{2d} = ℝ^d × ℝ^d` of the polarization (`f` the standard basis of
`ℝ^{2d}`): their blocks are `(p ± p', q ± q')` with `p, q, p', q' ∈ B₀ = {eᵢ} ∪ {0}`, that is,
points `(v, v') ∈ B₁ × B₁` of (5.103). -/
def polarPoint (k : Fin (2 * ((d + d) * (d + d)))) : Fin (d + d) → ℝ := fun l =>
  (if (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1 = l then 1 else 0) +
    polarSign (finProdFinEquiv.symm k).1 *
      (if (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2 = l then 1 else 0)

/-- The symmetric matrix of a quadratic form `Q` on `ℝ^{2d}` from its values `V` at the points
`fᵢ ± fⱼ`, by the bilinear form `B(fᵢ, fⱼ) = ¼ [Q(fᵢ + fⱼ) - Q(fᵢ - fⱼ)]` of the proof of
Proposition 5.25: `M_{ij} = B(fᵢ, fⱼ) + B(fⱼ, fᵢ)`, so that `Q(v) = ½ v·Mv`
(`quadFormValue_polarMatrix`). -/
def polarMatrix (V : Fin (2 * ((d + d) * (d + d))) → ℝ) : Fin (d + d) → Fin (d + d) → ℝ :=
  fun i j => (1 / 4 : ℝ) * (V (polarIndex 0 i j) - V (polarIndex 1 i j)) +
    (1 / 4 : ℝ) * (V (polarIndex 0 j i) - V (polarIndex 1 j i))

private theorem polarSign_mul_self (b : Fin 2) : polarSign b * polarSign b = 1 := by
  unfold polarSign
  split_ifs <;> norm_num

private theorem sum_sum_polarPoint (B : Fin (d + d) → Fin (d + d) → ℝ) (b : Fin 2)
    (i j : Fin (d + d)) :
    ∑ a, ∑ c, polarPoint (polarIndex b i j) a * polarPoint (polarIndex b i j) c * B a c =
      B i i + polarSign b * B i j + polarSign b * B j i + B j j := by
  have hs := polarSign_mul_self b
  simp only [polarPoint, polarIndex, Equiv.symm_apply_apply]
  simp only [mul_add, add_mul, ite_mul, mul_ite, mul_one, mul_zero, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hs]
  ring

/-- **Polarization**: a quadratic form `F(v) = ∑ᵢⱼ vᵢ vⱼ Bᵢⱼ` on `ℝ^{2d}` is
`Q_M(p, q) = ½ (p, q)·M(p, q)` with `M = polarMatrix` of its values at the points `fᵢ ± fⱼ`. -/
theorem quadFormValue_polarMatrix {F : (Fin (d + d) → ℝ) → ℝ}
    {B : Fin (d + d) → Fin (d + d) → ℝ} (hF : ∀ v, F v = ∑ i, ∑ j, v i * v j * B i j)
    (p q : Vec d) :
    F (pairVec p q) = quadFormValue (polarMatrix fun k => F (polarPoint k)) p q := by
  have hM : (polarMatrix fun k => F (polarPoint k)) = fun i j => B i j + B j i := by
    funext i j
    simp only [polarMatrix, hF, sum_sum_polarPoint]
    simp only [polarSign, Fin.isValue, ite_true, one_ne_zero, ite_false]
    ring
  rw [hM, hF]
  unfold quadFormValue
  set v := pairVec p q
  have h2 : ∑ i, ∑ j, v i * B j i * v j = ∑ i, ∑ j, v i * v j * B i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∑ i, ∑ j, v i * (B i j + B j i) * v j =
      ∑ i, ∑ j, v i * v j * B i j + ∑ i, ∑ j, v i * B j i * v j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  ring

/-- A form `½ L(v)·G L(v)` with `L` linear is `∑ᵢⱼ vᵢ vⱼ Bᵢⱼ`. -/
private theorem half_dot_mulVec_eq_sum {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] Vec d) (G : Mat d)
    (v : Fin m → ℝ) :
    (1 / 2 : ℝ) * dot (L v) (G.mulVec (L v)) = ∑ i, ∑ j, v i * v j *
      ((1 / 2 : ℝ) * dot (L fun l => if j = l then 1 else 0)
        (G.mulVec (L fun l => if i = l then 1 else 0))) := by
  rw [LinearMap.pi_apply_eq_sum_univ L v]
  change (1 / 2 : ℝ) * dotProduct _ _ = _
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    change _ = _ * (_ * dotProduct _ _)
    ring

/-- `V ↦ Q_{polarMatrix V}(p, q)` is linear. -/
def polarFormLinear (p q : Vec d) : (Fin (2 * ((d + d) * (d + d))) → ℝ) →ₗ[ℝ] ℝ where
  toFun V := quadFormValue (polarMatrix V) p q
  map_add' V W := by
    simp only [quadFormValue, polarMatrix, Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  map_smul' c V := by
    simp only [quadFormValue, polarMatrix, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `V ↦ Q_{polarMatrix V}(p, q)` as a continuous linear form. -/
def polarFormCLM (p q : Vec d) : (Fin (2 * ((d + d) * (d + d))) → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (polarFormLinear p q)

theorem polarFormCLM_apply (p q : Vec d) (V : Fin (2 * ((d + d) * (d + d))) → ℝ) :
    polarFormCLM p q V = quadFormValue (polarMatrix V) p q := rfl

/-- `polarMatrix` is continuous. -/
theorem continuous_polarMatrix :
    Continuous (polarMatrix :
      (Fin (2 * ((d + d) * (d + d))) → ℝ) → Fin (d + d) → Fin (d + d) → ℝ) :=
  continuous_pi fun i => continuous_pi fun j => by
    unfold polarMatrix
    fun_prop

private theorem polarMatrix_symm (V : Fin (2 * ((d + d) * (d + d))) → ℝ) (i j : Fin (d + d)) :
    polarMatrix V i j = polarMatrix V j i := by
  unfold polarMatrix
  ring

private theorem sum_mul_self_polarPoint_le (k : Fin (2 * ((d + d) * (d + d)))) :
    ∑ l, polarPoint k l * polarPoint k l ≤ 4 := by
  set b := (finProdFinEquiv.symm k).1
  set i := (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1
  set j := (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2
  have hs := polarSign_mul_self b
  have h : ∀ l, polarPoint k l * polarPoint k l ≤
      (2 : ℝ) * ((if i = l then 1 else 0) + (if j = l then 1 else 0)) := fun l => by
    unfold polarPoint
    change ((if i = l then (1 : ℝ) else 0) + polarSign b * (if j = l then 1 else 0)) *
      ((if i = l then 1 else 0) + polarSign b * (if j = l then 1 else 0)) ≤ _
    split_ifs <;> nlinarith [sq_nonneg (polarSign b - 1), sq_nonneg (polarSign b + 1)]
  refine (Finset.sum_le_sum fun l _ => h l).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  norm_num

private theorem euclideanNorm_lt_one_of_le {v : Vec d} (h : euclideanSq v ≤ 4 / 9) :
    euclideanNorm v < 1 := by
  unfold euclideanNorm
  rw [Real.sqrt_lt' one_pos]
  linarith

private theorem euclideanSq_pairFst_le (v : Fin (d + d) → ℝ) :
    euclideanSq (pairFst v) ≤ ∑ l, v l * v l := by
  rw [Fin.sum_univ_add]
  have : 0 ≤ ∑ i : Fin d, v (Fin.natAdd d i) * v (Fin.natAdd d i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  change ∑ i : Fin d, v (Fin.castAdd d i) * v (Fin.castAdd d i) ≤ _
  linarith

private theorem euclideanSq_pairSnd_le (v : Fin (d + d) → ℝ) :
    euclideanSq (pairSnd v) ≤ ∑ l, v l * v l := by
  rw [Fin.sum_univ_add]
  have : 0 ≤ ∑ i : Fin d, v (Fin.castAdd d i) * v (Fin.castAdd d i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  change ∑ i : Fin d, v (Fin.natAdd d i) * v (Fin.natAdd d i) ≤ _
  linarith

private theorem sum_mul_self_third_polarPoint_le (k : Fin (2 * ((d + d) * (d + d)))) :
    ∑ l, ((3 : ℝ)⁻¹ • polarPoint k) l * ((3 : ℝ)⁻¹ • polarPoint k) l ≤ 4 / 9 := by
  have h := sum_mul_self_polarPoint_le k
  simp only [Pi.smul_apply, smul_eq_mul]
  have e : ∑ l, 3⁻¹ * polarPoint k l * (3⁻¹ * polarPoint k l) =
      (1 / 9 : ℝ) * ∑ l, polarPoint k l * polarPoint k l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  linarith

theorem pairFst_smul (c : ℝ) (v : Fin (d + d) → ℝ) : pairFst (c • v) = c • pairFst v := rfl

theorem pairSnd_smul (c : ℝ) (v : Fin (d + d) → ℝ) : pairSnd (c • v) = c • pairSnd v := rfl

/-- The points `(v/3, v'/3)` for `(v, v') ∈ B₁ × B₁` lie in the open unit ball. -/
theorem norm_pairFst_polarPoint_lt (k : Fin (2 * ((d + d) * (d + d)))) :
    euclideanNorm ((3 : ℝ)⁻¹ • pairFst (polarPoint k)) < 1 := by
  rw [← pairFst_smul]
  exact euclideanNorm_lt_one_of_le
    ((euclideanSq_pairFst_le _).trans (sum_mul_self_third_polarPoint_le k))

theorem norm_pairSnd_polarPoint_lt (k : Fin (2 * ((d + d) * (d + d)))) :
    euclideanNorm ((3 : ℝ)⁻¹ • pairSnd (polarPoint k)) < 1 := by
  rw [← pairSnd_smul]
  exact euclideanNorm_lt_one_of_le
    ((euclideanSq_pairSnd_le _).trans (sum_mul_self_third_polarPoint_le k))

/-- `|p|², |q|² ≤ 4` at the points `(p, q) = fᵢ ± fⱼ`. -/
theorem euclideanSq_pairFst_polarPoint_le (k : Fin (2 * ((d + d) * (d + d)))) :
    euclideanSq (pairFst (polarPoint k)) ≤ 4 :=
  (euclideanSq_pairFst_le _).trans (sum_mul_self_polarPoint_le k)

theorem euclideanSq_pairSnd_polarPoint_le (k : Fin (2 * ((d + d) * (d + d)))) :
    euclideanSq (pairSnd (polarPoint k)) ≤ 4 :=
  (euclideanSq_pairSnd_le _).trans (sum_mul_self_polarPoint_le k)

/-- `Q_M(t p, t q) = t² Q_M(p, q)`. -/
theorem quadFormValue_smul (M : Fin (d + d) → Fin (d + d) → ℝ) (t : ℝ) (p q : Vec d) :
    quadFormValue M (t • p) (t • q) = t ^ 2 * quadFormValue M p q := by
  have h : pairVec (t • p) (t • q) = t • pairVec p q := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp only [pairVec, Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul]
  unfold quadFormValue
  rw [h, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `Q_M(p, q) = 9 Q_M(p/3, q/3)`. -/
theorem quadFormValue_eq_nine_mul (M : Fin (d + d) → Fin (d + d) → ℝ) (p q : Vec d) :
    quadFormValue M p q = 9 * quadFormValue M ((3 : ℝ)⁻¹ • p) ((3 : ℝ)⁻¹ • q) := by
  have h := quadFormValue_smul M 3 ((3 : ℝ)⁻¹ • p) ((3 : ℝ)⁻¹ • q)
  rw [smul_smul, smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_smul,
    one_smul] at h
  rw [h]
  norm_num

/-! ## The quadratic scaling of `J₁^{(δ)}` (a filled gap of the proof of Proposition 5.25) -/

section Scaling

open BaseExponent

variable {δ γ α σ θ C₀ : ℝ}

private theorem localizedGradient_smul {a : CoefficientField d Λ} {z : Vec d} {T S σ θ C : ℝ}
    (W : LocalizedBasis a z T S σ θ C) (c : ℝ) (b x : Vec d) :
    localizedGradient W (c • b) x = c • localizedGradient W b x := by
  simp only [localizedGradient, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

/-- **`J₁^{(δ)}` is homogeneous of degree 2**: `J₁^{(δ)}(z, r, cp, cq) = c² J₁^{(δ)}(z, r, p, q)`
for `c ≠ 0` (the substitution `c ↦ c c` in the supremum of (4.103)). -/
theorem localizedJ1_smul {a : CoefficientField d Λ} {z : Vec d} {T S σ θ C : ℝ}
    (W : LocalizedBasis a z T S σ θ C) (r : ℝ) {c : ℝ} (hc : c ≠ 0) (p q : Vec d) :
    localizedJ1 W r (c • p) (c • q) = c ^ 2 * localizedJ1 W r p q := by
  have key : ∀ b : Vec d, (∫ x in ball z T, heatKernel z r x *
      (-(1 / 2 : ℝ) * dot (localizedGradient W (c • b) x)
        ((a x).mulVec (localizedGradient W (c • b) x)) -
        dot (c • p) ((a x).mulVec (localizedGradient W (c • b) x)) +
        dot (c • q) (localizedGradient W (c • b) x))) =
      c ^ 2 * ∫ x in ball z T, heatKernel z r x *
        (-(1 / 2 : ℝ) * dot (localizedGradient W b x) ((a x).mulVec (localizedGradient W b x)) -
          dot p ((a x).mulVec (localizedGradient W b x)) + dot q (localizedGradient W b x)) := by
    intro b
    rw [← integral_const_mul]
    congr 1
    funext x
    rw [localizedGradient_smul, Matrix.mulVec_smul]
    simp only [dot_eq_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  unfold localizedJ1
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg (sq_nonneg c)]
  congr 1
  ext e
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨_, ⟨c⁻¹ • b, rfl⟩, ?_⟩
    simp only [smul_eq_mul]
    rw [← key, smul_smul, mul_inv_cancel₀ hc, one_smul]
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨c • b, by simp only [smul_eq_mul]; rw [key]⟩

private theorem familyJ1_eq_nine_mul (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (a : CoefficientField d Λ) (x : Vec d) (t : ℝ) (p q : Vec d) :
    familyJ1 W a x t p q = 9 * familyJ1 W a x t ((3 : ℝ)⁻¹ • p) ((3 : ℝ)⁻¹ • q) := by
  unfold familyJ1
  split_ifs with ht
  · have h := localizedJ1_smul (W a x t ht) t (by norm_num : (3 : ℝ) ≠ 0) ((3 : ℝ)⁻¹ • p)
      ((3 : ℝ)⁻¹ • q)
    rw [smul_smul, smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℝ) ≠ 0), one_smul,
      one_smul] at h
    rw [h]
    norm_num
  · simp

/-- **The identity `J₁^{(δ)}(·, v, v') = 9 J₁^{(δ)}(·, v/3, v'/3)`** for the centered energy. -/
theorem centeredJ1_eq_nine_mul (P : Measure (CoefficientField d Λ))
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (t : ℝ) (p q : Vec d) (a : CoefficientField d Λ)
    (x : Vec d) :
    centeredJ1 P W t p q a x = 9 * centeredJ1 P W t ((3 : ℝ)⁻¹ • p) ((3 : ℝ)⁻¹ • q) a x := by
  unfold centeredJ1
  simp_rw [familyJ1_eq_nine_mul W _ x t p q, integral_const_mul]
  ring

end Scaling

/-! ## Convergence to zero in probability -/

section Negligible

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `X_r → 0` in probability as `r → ∞`. -/
def Negligible (P : Measure Ω) (X : ℝ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun r => P {ω | ε ≤ |X r ω|}) atTop (𝓝 0)

theorem Negligible.add {X Y : ℝ → Ω → ℝ} (hX : Negligible P X) (hY : Negligible P Y) :
    Negligible P fun r ω => X r ω + Y r ω := by
  intro ε hε
  have h := (hX (ε / 2) (by linarith)).add (hY (ε / 2) (by linarith))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun r => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hc
  simp only [not_or, not_le] at hc
  linarith [abs_add_le (X r ω) (Y r ω), hc.1, hc.2]

theorem Negligible.of_le {X Y : ℝ → Ω → ℝ} (hY : Negligible P Y)
    (h : ∀ᶠ r in atTop, ∀ᵐ ω ∂P, |X r ω| ≤ |Y r ω|) : Negligible P X := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with r hr
  refine measure_mono_ae ?_
  filter_upwards [hr] with ω hω
  exact fun h1 => le_trans h1 hω

theorem Negligible.const_mul {X : ℝ → Ω → ℝ} (hX : Negligible P X) (c : ℝ) :
    Negligible P fun r ω => c * X r ω := by
  intro ε hε
  have hc : 0 < |c| + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX (ε / (|c| + 1)) (div_pos hε hc)) (fun _ => zero_le)
    fun r => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, abs_mul] at hω ⊢
  rw [div_le_iff₀ hc]
  nlinarith [abs_nonneg c, abs_nonneg (X r ω)]

theorem negligible_finset_sum {ι : Type*} (s : Finset ι) {X : ι → ℝ → Ω → ℝ}
    (h : ∀ i ∈ s, Negligible P (X i)) : Negligible P fun r ω => ∑ i ∈ s, X i r ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro ε hε
    simp only [Finset.sum_empty, abs_zero, not_le.mpr hε, Set.ofPred_false, measure_empty]
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem negligible_of_abs_le {X : ℝ → Ω → ℝ} {c : ℝ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (h : ∀ᶠ r in atTop, ∀ᵐ ω ∂P, |X r ω| ≤ c r) : Negligible P X := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h, hc.eventually (gt_mem_nhds hε)] with r hr hcr
  exact (measure_eq_zero_iff_ae_notMem.mpr
    (hr.mono fun ω hω h1 => absurd ((show ε ≤ |X r ω| from h1).trans hω)
      (not_le.mpr hcr))).symm

/-- **From `O_s` bounds**: if `|X_r| ≤ O_s(θ_r)` with `θ_r → 0`, then `X_r → 0` in
probability (Lemma A.1). -/
theorem negligible_of_aeOsBound [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {s : ℝ} (hs : 0 < s)
    {θ : ℝ → ℝ} (hθ : Tendsto θ atTop (𝓝 0))
    (h : ∀ᶠ r in atTop, AEOsBound P (fun ω => |X r ω|) s (θ r)) : Negligible P X := by
  intro ε hε
  have hθ' : Tendsto θ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hθ, h.mono fun r hr => hr.2.2.1⟩
  have h1 : Tendsto (fun r => ε * (θ r)⁻¹) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hθ').const_mul_atTop hε
  have h2 : Tendsto (fun r => 2 * Real.exp (-((ε * (θ r)⁻¹) ^ s))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hs).comp h1))).const_mul 2
    simpa using this
  have h3 : Tendsto (fun r => ENNReal.ofReal (2 * Real.exp (-((ε * (θ r)⁻¹) ^ s)))) atTop
      (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with r hr
  obtain ⟨Y, hXY, hY⟩ := hr.exists_osBound
  have hθ0 : 0 < θ r := hY.scale_pos
  have hb := hY.measureReal_ge_le (x := ε * (θ r)⁻¹) (by positivity)
  rw [← mul_assoc, mul_comm (θ r) ε, mul_assoc, mul_inv_cancel₀ hθ0.ne', mul_one] at hb
  calc P {ω | ε ≤ |X r ω|} = P {ω | ε ≤ Y ω} :=
        measure_congr (hXY.mono fun ω hω => congrArg (fun t => ε ≤ t) hω)
    _ = ENNReal.ofReal (P.real {ω | ε ≤ Y ω}) := (ofReal_measureReal).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hb

/-- Componentwise convergence to zero in probability gives `TendstoInMeasure`. -/
theorem tendstoInMeasure_of_negligible {n : ℕ} {X : ℝ → Ω → Fin n → ℝ}
    (h : ∀ k, Negligible P fun r ω => X r ω k) : TendstoInMeasure P X atTop 0 := by
  have hs : Negligible P fun r ω => ∑ k, |X r ω k| :=
    negligible_finset_sum _ fun k _ => (h k).of_le
      (Eventually.of_forall fun r => Eventually.of_forall fun ω => by rw [abs_abs])
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hs ε hε)
    (fun _ => zero_le) fun r => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hω ⊢
  refine hω.trans ?_
  have h0 : 0 ≤ ∑ k, |X r ω k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  rw [abs_of_nonneg h0]
  refine (pi_norm_le_iff_of_nonneg h0).2 fun k => ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (X r ω j)) (Finset.mem_univ k)

end Negligible


/-! ## A jointly measurable version of `J₁` -/

section Version

variable {P : Measure (CoefficientField d Λ)}
  {V : CoefficientField d Λ → HeatObservationIndex d → ℝ}

/-- The left side of (5.72) with a function `V` of the field and of `(x, t, p, q)` in place of
`J₁(Φ_{x,t}, p, q)`. -/
def versionFluctuation (P : Measure (CoefficientField d Λ))
    (V : CoefficientField d Λ → HeatObservationIndex d → ℝ) (η r : ℝ) (z p q : Vec d)
    (a : CoefficientField d Λ) : ℝ :=
  r ^ ((d : ℝ) / 2) * ⨍ x in cube z r,
    (V a (x, r ^ η, p, q) - ∫ a', V a' (x, r ^ η, p, q) ∂P) ∂volume

/-- For a version `V` of `J₁`, the left sides of (5.72) agree almost surely. -/
theorem ae_j1CubeFluctuation_eq_versionFluctuation
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2) :
    ∀ᵐ a ∂P, ∀ (η r : ℝ) (z p q : Vec d),
      j1CubeFluctuation P η r z p q a = versionFluctuation P V η r z p q a := by
  have hV' : ∀ᵐ a ∂P, ∀ x t p q, V a (x, t, p, q) = J1Heat a x t p q :=
    hV.mono fun a h x t p q => h (x, t, p, q)
  filter_upwards [hV'] with a ha
  intro η r z p q
  have h : ∀ x, J1Heat a x (r ^ η) p q - ∫ a', J1Heat a' x (r ^ η) p q ∂P =
      V a (x, r ^ η, p, q) - ∫ a', V a' (x, r ^ η, p, q) ∂P := fun x => by
    rw [ha, integral_congr_ae (hV'.mono fun a' h' => h' x (r ^ η) p q)]
  unfold j1CubeFluctuation versionFluctuation
  simp_rw [h]

theorem measurable_heatVersion (hVm : Measurable (Function.uncurry V)) (t : ℝ) (p q : Vec d) :
    Measurable fun w : CoefficientField d Λ × Vec d => V w.1 (w.2, t, p, q) :=
  hVm.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

theorem measurable_integral_heatVersion [SFinite P] (hVm : Measurable (Function.uncurry V))
    (t : ℝ) (p q : Vec d) : Measurable fun x : Vec d => ∫ a, V a (x, t, p, q) ∂P :=
  (measurable_heatVersion hVm t p q).stronglyMeasurable.integral_prod_left'.measurable

theorem measurable_versionFluctuation [SFinite P] (hVm : Measurable (Function.uncurry V))
    (η r : ℝ) (z p q : Vec d) : Measurable (versionFluctuation P V η r z p q) := by
  have h : Measurable fun w : CoefficientField d Λ × Vec d =>
      V w.1 (w.2, r ^ η, p, q) - ∫ a', V a' (w.2, r ^ η, p, q) ∂P :=
    (measurable_heatVersion hVm _ p q).sub
      ((measurable_integral_heatVersion hVm _ p q).comp measurable_snd)
  have h2 := (h.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)).restrict (cube z r))).measurable
  unfold versionFluctuation
  simp only [setAverage_eq, smul_eq_mul]
  exact (h2.const_mul _).const_mul _

theorem isFiniteMeasure_volume_restrict_cube (z : Vec d) (r : ℝ) :
    IsFiniteMeasure ((volume : Measure (Vec d)).restrict (cube z r)) :=
  isFiniteMeasure_restrict.mpr (volume_cube_lt_top z r).ne

/-- A component of the integral of a vector-valued function. -/
private theorem integral_apply_pi {α : Type*} [MeasurableSpace α] {μ : Measure α} {N : ℕ}
    {u : α → Fin N → ℝ} (hu : Integrable u μ) (k : Fin N) :
    (∫ x, u x ∂μ) k = ∫ x, u x k ∂μ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) k).integral_comp_comm hu).symm

/-- **Polarization of the left side of (5.72)**: if `V` is, at every sample and every
`(x, t)`, `t > 0`, the quadratic form of `polarMatrix` of its values at the points `fᵢ ± fⱼ`,
and is bounded at these points, then so is `versionFluctuation`. -/
theorem versionFluctuation_eq_quadFormValue [IsProbabilityMeasure P]
    (hVm : Measurable (Function.uncurry V)) {K : ℝ} (hK : 0 ≤ K)
    (hVb : ∀ a x t, 0 < t → ∀ k,
      |V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))| ≤ K)
    (hVq : ∀ a x t, 0 < t → ∀ p q, V a (x, t, p, q) = quadFormValue (polarMatrix fun k =>
      V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))) p q)
    (η : ℝ) {r : ℝ} (hr : 0 < r) (z p q : Vec d) (a : CoefficientField d Λ) :
    versionFluctuation P V η r z p q a = quadFormValue (polarMatrix fun k =>
      versionFluctuation P V η r z (pairFst (polarPoint k)) (pairSnd (polarPoint k)) a) p q := by
  have := isFiniteMeasure_volume_restrict_cube z r
  have ht : 0 < r ^ η := Real.rpow_pos_of_pos hr η
  let U : CoefficientField d Λ → Vec d → Fin (2 * ((d + d) * (d + d))) → ℝ :=
    fun a x k => V a (x, r ^ η, pairFst (polarPoint k), pairSnd (polarPoint k))
  have hUm : Measurable fun w : CoefficientField d Λ × Vec d => U w.1 w.2 :=
    Measurable.of_eval fun k => measurable_heatVersion hVm _ _ _
  have hUb : ∀ a x, ‖U a x‖ ≤ K := fun a x => (pi_norm_le_iff_of_nonneg hK).2 fun k => by
    rw [Real.norm_eq_abs]
    exact hVb a x _ ht k
  have hUi : ∀ x, Integrable (fun a => U a x) P := fun x =>
    Integrable.of_bound (hUm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable K
      (Eventually.of_forall fun a => hUb a x)
  let E : Vec d → Fin (2 * ((d + d) * (d + d))) → ℝ := fun x => ∫ a, U a x ∂P
  have hEm : Measurable E := hUm.stronglyMeasurable.integral_prod_left'.measurable
  have hEb : ∀ x, ‖E x‖ ≤ K := fun x => by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (Eventually.of_forall fun a => hUb a x)
  let Φ := polarFormCLM (d := d) p q
  have h1 : ∀ a x, V a (x, r ^ η, p, q) = Φ (U a x) := fun a x => hVq a x _ ht p q
  have h2 : ∀ x, ∫ a', V a' (x, r ^ η, p, q) ∂P = Φ (E x) := fun x => by
    simp_rw [h1]
    exact Φ.integral_comp_comm (hUi x)
  let u : Vec d → Fin (2 * ((d + d) * (d + d))) → ℝ := fun x => U a x - E x
  have hu : Integrable u ((volume : Measure (Vec d)).restrict (cube z r)) :=
    Integrable.of_bound
      ((hUm.comp (measurable_const.prodMk measurable_id)).sub hEm).aestronglyMeasurable (K + K)
      (Eventually.of_forall fun x => (norm_sub_le _ _).trans (add_le_add (hUb a x) (hEb x)))
  have hcomp : (fun k => versionFluctuation P V η r z (pairFst (polarPoint k))
      (pairSnd (polarPoint k)) a) = r ^ ((d : ℝ) / 2) • ⨍ x in cube z r, u x := by
    funext k
    unfold versionFluctuation
    rw [Pi.smul_apply, smul_eq_mul, setAverage_eq, setAverage_eq, Pi.smul_apply,
      integral_apply_pi hu k]
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [u, E, Pi.sub_apply, integral_apply_pi (hUi x) k]
    rfl
  rw [hcomp]
  unfold versionFluctuation
  simp_rw [h2, h1, ← map_sub]
  rw [setAverage_eq, setAverage_eq, Φ.integral_comp_comm hu, ← polarFormCLM_apply, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul]

/-- The identity for the version: if `V(·, p, q) = 9 V(·, p/3, q/3)`, then so is the left side
of (5.72). -/
theorem versionFluctuation_eq_nine_mul {η r : ℝ} {z p q : Vec d}
    (hV9 : ∀ a x, V a (x, r ^ η, p, q) = 9 * V a (x, r ^ η, (3 : ℝ)⁻¹ • p, (3 : ℝ)⁻¹ • q))
    (a : CoefficientField d Λ) :
    versionFluctuation P V η r z p q a =
      9 * versionFluctuation P V η r z ((3 : ℝ)⁻¹ • p) ((3 : ℝ)⁻¹ • q) a := by
  unfold versionFluctuation
  simp_rw [hV9, integral_const_mul, ← mul_sub, setAverage_eq, smul_eq_mul, integral_const_mul]
  ring

end Version

/-! ## `J₁` is almost surely a quadratic form -/

section Quadratic

variable {P : Measure (CoefficientField d Λ)}

/-- **`J₁` is a quadratic form** ((4.12), Lemma 4.4): almost surely, for every `x` and `t > 0`,
`J₁(Φ_{x,t}, p, q) = ½ b·M⁻¹b` with a load `b` linear in `(p, q)`, so `J₁(Φ_{x,t}, ·, ·)` is the
form `Q_M` of `M = polarMatrix` of its values at the points `fᵢ ± fⱼ`. -/
theorem ae_J1Heat_eq_quadFormValue (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) :
    ∀ᵐ a ∂P, ∀ (x : Vec d) (t : ℝ), 0 < t → ∀ p q : Vec d,
      J1Heat a x t p q = quadFormValue (polarMatrix fun k =>
        J1Heat a x t (pairFst (polarPoint k)) (pairSnd (polarPoint k))) p q := by
  filter_upwards [ae_J1Heat_eq_half_dot_inv firstOrderLiouville_printed hd hΛ hP S,
    ae_j1Mask_heatKernel hd hΛ hP S] with a hJ hM
  intro x t ht p q
  let L : (Fin (d + d) → ℝ) →ₗ[ℝ] Vec d :=
    { toFun := fun v => J1Load S a (heatKernel x t) (pairFst v) (pairSnd v)
      map_add' := fun v w =>
        (hM x t ht).J1Load_add (pairFst v) (pairSnd v) (pairFst w) (pairSnd w)
      map_smul' := fun c v => (hM x t ht).J1Load_smul c (pairFst v) (pairSnd v) }
  have hF : ∀ v : Fin (d + d) → ℝ, J1Heat a x t (pairFst v) (pairSnd v) =
      ∑ i, ∑ j, v i * v j * ((1 / 2 : ℝ) * dot (L fun l => if j = l then 1 else 0)
        ((J1Gram S a (heatKernel x t))⁻¹.mulVec (L fun l => if i = l then 1 else 0))) :=
    fun v => ((hJ x t ht _ _).2).trans (half_dot_mulVec_eq_sum L _ v)
  have h := quadFormValue_polarMatrix
    (F := fun v => J1Heat a x t (pairFst v) (pairSnd v)) hF p q
  simp only [pairFst_pairVec, pairSnd_pairVec] at h
  exact h

/-- **A version of `J₁`**: a jointly measurable function equal to `J₁` at every parameter
almost surely, which at every sample is in `[0, Λ|p|² + |q|²]` and is the quadratic form of
`polarMatrix` of its values, for every `x` and `t > 0`. -/
theorem exists_quadratic_heatVersion (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) :
    ∃ V : CoefficientField d Λ → HeatObservationIndex d → ℝ,
      Measurable (Function.uncurry V) ∧
      (∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2) ∧
      (∀ a x t, 0 < t → ∀ p q, 0 ≤ V a (x, t, p, q) ∧
        V a (x, t, p, q) ≤ Λ * euclideanSq p + euclideanSq q) ∧
      ∀ a x t, 0 < t → ∀ p q, V a (x, t, p, q) = quadFormValue (polarMatrix fun k =>
        V a (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))) p q := by
  obtain ⟨V, hVm, hV, hQ⟩ :=
    (hasJointHeatVersion_of_lawHypotheses hd hΛ hP S).with_pathwise_property
      (fun _ f => (∀ x t, 0 < t → ∀ p q, 0 ≤ f (x, t, p, q) ∧
          f (x, t, p, q) ≤ Λ * euclideanSq p + euclideanSq q) ∧
        ∀ x t, 0 < t → ∀ p q, f (x, t, p, q) = quadFormValue (polarMatrix fun k =>
          f (x, t, pairFst (polarPoint k), pairSnd (polarPoint k))) p q)
      (fun _ => ⟨fun x t _ p q => by
          have := euclideanSq_nonneg p
          have := euclideanSq_nonneg q
          simp only [Pi.zero_apply, le_refl, true_and]
          nlinarith,
        fun x t _ p q => by simp [quadFormValue, polarMatrix]⟩)
      (by
        filter_upwards [ae_J1Heat_eq_quadFormValue hd hΛ hP S] with a ha
        exact ⟨fun x t ht p q => J1Heat_nonneg_le a x ht p q, fun x t ht p q => ha x t ht p q⟩)
  exact ⟨V, hVm, hV, fun a => (hQ a).1, fun a => (hQ a).2⟩

end Quadratic

/-! ## The reductions of the proof: (5.85) and Lemma 5.29 (iii) -/

section Reductions

variable {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
  {V : CoefficientField d Λ → HeatObservationIndex d → ℝ} {s δ γ α σ θ C₀ C' : ℝ}

private theorem rpow_half_mul_inv_pow {r : ℝ} (hr : 0 < r) :
    r ^ ((d : ℝ) / 2) * (r ^ d)⁻¹ = r ^ (-(d : ℝ) / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  congr 1
  ring

private theorem rpow_neg_half_mul_pow_mul {r : ℝ} (hr : 0 < r) (c : ℝ) :
    r ^ (-(d : ℝ) / 2) * (r ^ d * c) = r ^ ((d : ℝ) / 2) * c := by
  rw [← rpow_half_mul_inv_pow hr, mul_assoc, inv_mul_cancel_left₀ (pow_pos hr d).ne']

private theorem measurable_abs_heatVersion_sub_familyJ1 (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ)
    (hC₀ : 0 < C₀) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (hVm : Measurable (Function.uncurry V)) (t : ℝ) (p q : Vec d) :
    Measurable fun w : CoefficientField d Λ × Vec d =>
      |V w.1 (w.2, t, p, q) - familyJ1 W w.1 w.2 t p q| :=
  continuous_abs.measurable.comp ((measurable_heatVersion hVm t p q).sub
    (measurable_familyJ1_prod hΛ hσ hθ hC₀ W t p q))

omit [IsProbabilityMeasure P] in
/-- **(5.85) at one point**: `|J₁ - J₁^{(δ)}|` at a version of `J₁` is `O_s(C' t^{-γ})`. -/
theorem osBound_abs_heatVersion_sub_familyJ1 (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ)
    (hC₀ : 0 < C₀) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (hW : IsLocalization P s δ γ α σ θ C₀ C' W) (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    {t : ℝ} (ht : 2 ≤ t) {p q : Vec d} (hp : euclideanNorm p < 1) (hq : euclideanNorm q < 1)
    (x : Vec d) :
    OsBound P (fun a => |V a (x, t, p, q) - familyJ1 W a x t p q|) s (C' * t ^ (-γ)) := by
  obtain ⟨-, h⟩ := hW x t ht p q hp hq
  have hm : Measurable fun a => |V a (x, t, p, q) - familyJ1 W a x t p q| :=
    (measurable_abs_heatVersion_sub_familyJ1 hΛ hσ hθ hC₀ W hVm t p q).comp
      (measurable_id.prodMk measurable_const)
  have he : (fun a => |V a (x, t, p, q) - familyJ1 W a x t p q|) =ᵐ[P]
      fun a => |J1Heat a x t p q - localizedJ1 (W a x t ht) t p q| := by
    filter_upwards [hV] with a ha
    rw [ha (x, t, p, q)]
    simp only [familyJ1, ht, ↓reduceDIte]
  obtain ⟨Y, hXY, hY⟩ := h.exists_osBound
  have hX := hY.aeOsBound_of_ae_eq (he.trans hXY)
  exact ⟨hm, hX.2.1, hX.2.2.1, hX.2.2.2⟩

/-- **The pathwise part of (5.85)** for the left side of (5.72) at a heat scale `t`. -/
private theorem abs_cubeAverage_sub_centeredJ1_le (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ)
    (hC₀ : 0 < C₀) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (hVm : Measurable (Function.uncurry V)) {t : ℝ} {p q : Vec d} {K B : ℝ}
    (hK : ∀ a x, |V a (x, t, p, q)| ≤ K)
    (hED : ∀ x, |∫ a, (V a (x, t, p, q) - familyJ1 W a x t p q) ∂P| ≤ B)
    {r : ℝ} (hr : 0 < r) (z : Vec d) (a : CoefficientField d Λ) :
    |r ^ ((d : ℝ) / 2) * (⨍ x in cube z r, (V a (x, t, p, q) - ∫ a', V a' (x, t, p, q) ∂P)) -
        r ^ (-(d : ℝ) / 2) * ∫ x in cube z r, centeredJ1 P W t p q a x| ≤
      r ^ (-(d : ℝ) / 2) * ((∫ x in cube z r, |V a (x, t, p, q) - familyJ1 W a x t p q|) +
        r ^ d * B) := by
  have := isFiniteMeasure_volume_restrict_cube z r
  have hL : ∀ a x, |familyJ1 W a x t p q| ≤ linearCoefficient d Λ p q ^ 2 / 2 :=
    fun a x => abs_familyJ1_le hΛ W a x t p q
  have hVi : ∀ x, Integrable (fun a => V a (x, t, p, q)) P := fun x =>
    Integrable.of_bound ((measurable_heatVersion hVm t p q).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable K
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hK a x)
  have hFi : ∀ x, Integrable (fun a => familyJ1 W a x t p q) P := fun x =>
    Integrable.of_bound ((measurable_familyJ1_prod hΛ hσ hθ hC₀ W t p q).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable _
      (Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hL a x)
  have hDm := measurable_abs_heatVersion_sub_familyJ1 hΛ hσ hθ hC₀ W hVm t p q
  have hvol : (volume : Measure (Vec d)).real (cube z r) = r ^ d := toReal_volume_cube z hr.le
  have hf1 : IntegrableOn (fun x => V a (x, t, p, q) - ∫ a', V a' (x, t, p, q) ∂P)
      (cube z r) :=
    Integrable.of_bound (((measurable_heatVersion hVm t p q).comp
      (measurable_const.prodMk measurable_id)).sub
        (measurable_integral_heatVersion hVm t p q)).aestronglyMeasurable (K + K)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans (add_le_add (hK a x) ?_)
        simpa using norm_integral_le_of_norm_le_const (μ := P)
          (Eventually.of_forall fun a' => (Real.norm_eq_abs _).trans_le (hK a' x)))
  have hf2 := integrableOn_centeredJ1 hΛ hσ hθ hC₀ W P t p q a (volume_cube_lt_top z r)
  have hDa : IntegrableOn (fun x => |V a (x, t, p, q) - familyJ1 W a x t p q|) (cube z r) :=
    Integrable.of_bound (hDm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (K + linearCoefficient d Λ p q ^ 2 / 2) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (hK a x) (hL a x)))
  have hpt : ∀ x, (V a (x, t, p, q) - ∫ a', V a' (x, t, p, q) ∂P) - centeredJ1 P W t p q a x =
      (V a (x, t, p, q) - familyJ1 W a x t p q) -
        ∫ a', (V a' (x, t, p, q) - familyJ1 W a' x t p q) ∂P := fun x => by
    rw [integral_sub (hVi x) (hFi x), centeredJ1]
    ring
  have hint : |∫ x in cube z r, ((V a (x, t, p, q) - ∫ a', V a' (x, t, p, q) ∂P) -
      centeredJ1 P W t p q a x)| ≤
      (∫ x in cube z r, |V a (x, t, p, q) - familyJ1 W a x t p q|) + r ^ d * B := by
    simp_rw [hpt]
    refine abs_integral_le_integral_abs.trans ?_
    have h2 : ∫ x in cube z r, B = r ^ d * B := by
      rw [integral_const, measureReal_restrict_apply_univ, hvol, smul_eq_mul]
    rw [← h2, ← integral_add hDa (integrable_const _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
      (hDa.add (integrable_const _)) (Eventually.of_forall fun x => ?_)
    exact (abs_sub _ _).trans (add_le_add le_rfl (hED x))
  rw [setAverage_eq, hvol, smul_eq_mul, ← mul_assoc, rpow_half_mul_inv_pow hr, ← mul_sub,
    ← integral_sub hf1 hf2, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  exact mul_le_mul_of_nonneg_left hint (Real.rpow_pos_of_pos hr _).le

omit [IsProbabilityMeasure P] in
/-- **The probabilistic part of (5.85)**: `r^{-d/2} ∫_{□_r(z)} |J₁ - J₁^{(δ)}|` is
`O_s(C' r^{d/2} t^{-γ})`. -/
private theorem osBound_cubeIntegral_abs_sub (hs : 1 ≤ s) (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ)
    (hC₀ : 0 < C₀) (hC' : 0 < C') (W : LocalizedFamily d Λ δ γ α σ θ C₀) [SFinite P]
    (hVm : Measurable (Function.uncurry V)) {t : ℝ} (ht : 0 < t) {p q : Vec d}
    (hDos : ∀ x, OsBound P (fun a => |V a (x, t, p, q) - familyJ1 W a x t p q|) s
      (C' * t ^ (-γ))) {r : ℝ} (hr : 0 < r) (z : Vec d) :
    OsBound P (fun a => r ^ (-(d : ℝ) / 2) *
        ∫ x in cube z r, |V a (x, t, p, q) - familyJ1 W a x t p q|) s
      (C' * (r ^ ((d : ℝ) / 2) * t ^ (-γ))) := by
  have := isFiniteMeasure_volume_restrict_cube z r
  have hvol : (volume : Measure (Vec d)).real (cube z r) = r ^ d := toReal_volume_cube z hr.le
  have hc : ∫ _ in cube z r, C' * t ^ (-γ) = r ^ d * (C' * t ^ (-γ)) := by
    rw [integral_const, measureReal_restrict_apply_univ, hvol, smul_eq_mul]
  have hI := (osBound_integral (P := P) (μ := (volume : Measure (Vec d)).restrict (cube z r))
    (X := fun x a => |V a (x, t, p, q) - familyJ1 W a x t p q|)
    (θ := fun _ => C' * t ^ (-γ)) hs
    ((measurable_abs_heatVersion_sub_familyJ1 hΛ hσ hθ hC₀ W hVm t p q).comp measurable_swap)
    (fun _ _ => abs_nonneg _) measurable_const (integrable_const _) (by
      rw [hc]
      exact mul_pos (pow_pos hr d) (mul_pos hC' (Real.rpow_pos_of_pos ht _))) hDos).2
  rw [hc] at hI
  refine (hI.const_mul (Real.rpow_pos_of_pos hr (-(d : ℝ) / 2))).mono_scale (le_of_eq ?_)
  rw [rpow_neg_half_mul_pow_mul hr]
  ring

/-- **(5.85) for the left side of (5.72)**: replacing `J₁` by `J₁^{(δ)}` at the heat scale
`t = r^η ≥ 2` costs at most `r^{-d/2} ∫_{□_r(z)} |J₁ - J₁^{(δ)}| + 2 C' r^{d/2} t^{-γ}`, and
the first term is `O_s(C' r^{d/2} t^{-γ})`. -/
theorem versionFluctuation_sub_le (hs : 1 ≤ s) (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ)
    (hC₀ : 0 < C₀) (hC' : 0 < C') (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (hW : IsLocalization P s δ γ α σ θ C₀ C' W) (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    {p q : Vec d} (hp : euclideanNorm p < 1) (hq : euclideanNorm q < 1) {K : ℝ}
    (hVb : ∀ a x t, 0 < t → |V a (x, t, p, q)| ≤ K)
    (η : ℝ) {r : ℝ} (hr : 0 < r) (ht : 2 ≤ r ^ η) (z : Vec d) :
    (∀ a, |versionFluctuation P V η r z p q a -
        r ^ (-(d : ℝ) / 2) * ∫ x in cube z r, centeredJ1 P W (r ^ η) p q a x| ≤
      r ^ (-(d : ℝ) / 2) *
          (∫ x in cube z r, |V a (x, r ^ η, p, q) - familyJ1 W a x (r ^ η) p q|) +
        2 * (C' * (r ^ ((d : ℝ) / 2) * (r ^ η) ^ (-γ)))) ∧
    OsBound P (fun a => r ^ (-(d : ℝ) / 2) *
        ∫ x in cube z r, |V a (x, r ^ η, p, q) - familyJ1 W a x (r ^ η) p q|) s
      (C' * (r ^ ((d : ℝ) / 2) * (r ^ η) ^ (-γ))) := by
  have ht0 : 0 < r ^ η := by linarith
  have hDos := osBound_abs_heatVersion_sub_familyJ1 hΛ hσ hθ hC₀ W hW hVm hV ht hp hq
  refine ⟨fun a => ?_, osBound_cubeIntegral_abs_sub hs hΛ hσ hθ hC₀ hC' W hVm ht0 hDos hr z⟩
  have hED : ∀ x, |∫ a, (V a (x, r ^ η, p, q) - familyJ1 W a x (r ^ η) p q) ∂P| ≤
      2 * (C' * (r ^ η) ^ (-γ)) := fun x =>
    abs_integral_le_integral_abs.trans
      ((hDos x).integrable_and_integral_le hs fun _ => abs_nonneg _).2
  unfold versionFluctuation
  refine (abs_cubeAverage_sub_centeredJ1_le hΛ hσ hθ hC₀ W hVm (fun a x => hVb a x _ ht0) hED
    hr z a).trans_eq ?_
  rw [mul_add, rpow_neg_half_mul_pow_mul hr]
  ring

end Reductions

/-! ## The two reductions as convergence to zero in probability -/

section Negligibility

variable {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
  {V : CoefficientField d Λ → HeatObservationIndex d → ℝ} {s δ γ α σ θ C₀ C' : ℝ}

/-- **(5.85) and `η γ > d/2`**: the left side of (5.72) minus its localized version tends to
zero in probability. -/
theorem negligible_versionFluctuation_sub (hs : 1 ≤ s) (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ)
    (hC₀ : 0 < C₀) (hC' : 0 < C') (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (hW : IsLocalization P s δ γ α σ θ C₀ C' W) (hVm : Measurable (Function.uncurry V))
    (hV : ∀ᵐ a ∂P, ∀ i, V a i = J1Heat a i.1 i.2.1 i.2.2.1 i.2.2.2)
    {p q : Vec d} (hp : euclideanNorm p < 1) (hq : euclideanNorm q < 1) {K : ℝ}
    (hVb : ∀ a x t, 0 < t → |V a (x, t, p, q)| ≤ K)
    {η : ℝ} (hη : 0 < η) (hηγ : (d : ℝ) / 2 < η * γ) (z : Vec d) :
    Negligible P fun r a => versionFluctuation P V η r z p q a -
      r ^ (-(d : ℝ) / 2) * ∫ x in cube z r, centeredJ1 P W (r ^ η) p q a x := by
  let θr : ℝ → ℝ := fun r => C' * (r ^ ((d : ℝ) / 2) * (r ^ η) ^ (-γ))
  have hlim : Tendsto θr atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hηγ)).const_mul C'
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    simp only [θr]
    rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 2
    ring
  have hev : ∀ᶠ r : ℝ in atTop, 0 < r ∧ 2 ≤ r ^ η :=
    (eventually_gt_atTop 0).and ((tendsto_rpow_atTop hη).eventually_ge_atTop 2)
  have h1 : Negligible P fun r a => r ^ (-(d : ℝ) / 2) *
      ∫ x in cube z r, |V a (x, r ^ η, p, q) - familyJ1 W a x (r ^ η) p q| := by
    refine negligible_of_aeOsBound (s := s) (by linarith) hlim ?_
    filter_upwards [hev] with r hr
    have h := (versionFluctuation_sub_le hs hΛ hσ hθ hC₀ hC' W hW hVm hV hp hq hVb η hr.1
      hr.2 z).2
    refine h.aeOsBound_of_ae_eq (Eventually.of_forall fun a => abs_of_nonneg ?_)
    exact mul_nonneg (Real.rpow_pos_of_pos hr.1 _).le (integral_nonneg fun x => abs_nonneg _)
  have h2 : Negligible P fun r (_ : CoefficientField d Λ) => 2 * θr r := by
    refine negligible_of_abs_le (c := fun r => |2 * θr r|) ?_
      (Eventually.of_forall fun r => Eventually.of_forall fun a => le_rfl)
    simpa using (hlim.const_mul 2).abs
  refine (h1.add h2).of_le ?_
  filter_upwards [hev] with r hr
  exact Eventually.of_forall fun a =>
    ((versionFluctuation_sub_le hs hΛ hσ hθ hC₀ hC' W hW hVm hV hp hq hVb η hr.1 hr.2 z).1
      a).trans (le_abs_self _)

omit [IsProbabilityMeasure P] in
/-- `r^{-d/2} ∫_{□_r(z)} J̄₁^{(δ)}(·, t) = r^{d/2}` times the block of (5.86). -/
private theorem rpow_mul_setIntegral_centeredJ1 (W : LocalizedFamily d Λ δ γ α σ θ C₀) {r : ℝ}
    (hr : 0 < r) (t : ℝ) (z p q : Vec d) (a : CoefficientField d Λ) :
    r ^ (-(d : ℝ) / 2) * ∫ x in cube z r, centeredJ1 P W t p q a x =
      r ^ ((d : ℝ) / 2) * centeredBlock P (familyJ1 W) a z r t (fun _ => 1) p q := by
  unfold centeredBlock centeredJ1
  simp only [one_mul]
  rw [← mul_assoc, ← Real.rpow_add hr]
  congr 2
  ring

/-- **Lemma 5.29 (iii)**: for `η ∈ [η₁, 1)`, the normalized integrals of `J̄₁^{(δ)}` at the heat
scales `r^η` and `r^{η₁}` differ by a quantity tending to zero in probability. -/
theorem negligible_centeredJ1_change (hd : 2 ≤ d) (hΛ : 1 < Λ) {η₁ η : ℝ}
    (hw : BlockWindow d s δ γ η₁) (hη₁ : η₁ ≤ η) (hη : η < 1)
    (hc : LocalizationConstants d δ γ α σ θ C₀ C') (hP : LawHypotheses P)
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (hW : IsLocalization P s δ γ α σ θ C₀ C' W)
    (z : Vec d) {p q : Vec d} (hp : euclideanNorm p < 1) (hq : euclideanNorm q < 1) :
    Negligible P fun r a =>
      r ^ (-(d : ℝ) / 2) * (∫ x in cube z r, centeredJ1 P W (r ^ η) p q a x) -
        r ^ (-(d : ℝ) / 2) * ∫ x in cube z r, centeredJ1 P W (r ^ η₁) p q a x := by
  obtain ⟨ε, hε, h⟩ := blockChange_holds d hd s δ γ η₁ hw η hη₁ hη
  obtain ⟨C, hC, h'⟩ := h Λ hΛ α σ θ C₀ C' hc
  have hη₁0 : 0 < η₁ := by linarith [hw.2.2.2.2.2.1]
  refine negligible_of_aeOsBound (s := s) (by linarith [hw.1]) (θ := fun r => C * r ^ (-ε))
    (by simpa using (tendsto_rpow_neg_atTop hε).const_mul C) ?_
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop hη₁0).eventually_ge_atTop 2]
    with r hr1 hr2
  have hr0 : 0 < r := by linarith
  have hb := (h' P hP W hW r (r ^ η) hr1 hr2 (Real.rpow_le_rpow_of_exponent_le hr1 hη₁) le_rfl
    z p q hp hq).const_mul (Real.rpow_pos_of_pos hr0 ((d : ℝ) / 2))
  refine (hb.mono_scale (le_of_eq ?_)).aeOsBound_of_ae_eq (Eventually.of_forall fun a => ?_)
  · rw [mul_left_comm, ← Real.rpow_add hr0]
    congr 2
    ring
  · dsimp only
    rw [rpow_mul_setIntegral_centeredJ1 W hr0, rpow_mul_setIntegral_centeredJ1 W hr0, ← mul_sub,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _)]

end Negligibility

/-! ## The joint limit of the polarization blocks -/

section Limit

variable {P : Measure (CoefficientField d Λ)} {δ γ α σ θ C₀ : ℝ}

/-- The vector of the blocks `r^{-d/2} ∫_{□_r(z)} J̄₁^{(δ)}(·, r^η, v, v')` at the points
`(v, v') = fᵢ ± fⱼ ∈ B₁ × B₁` of (5.103)-(5.105). -/
def polarBlocks (P : Measure (CoefficientField d Λ)) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (η r : ℝ) (z : Vec d) (a : CoefficientField d Λ) : Fin (2 * ((d + d) * (d + d))) → ℝ := fun k =>
  r ^ (-(d : ℝ) / 2) *
    ∫ x in cube z r, centeredJ1 P W (r ^ η) (pairFst (polarPoint k)) (pairSnd (polarPoint k)) a x

/-- The identity `J₁^{(δ)}(·, v, v') = 9 J₁^{(δ)}(·, v/3, v'/3)` for the blocks. -/
theorem polarBlocks_eq_nine_mul (W : LocalizedFamily d Λ δ γ α σ θ C₀) (η r : ℝ) (z : Vec d)
    (a : CoefficientField d Λ) (k : Fin (2 * ((d + d) * (d + d)))) :
    polarBlocks P W η r z a k = 9 * (r ^ (-(d : ℝ) / 2) * ∫ x in cube z r,
      centeredJ1 P W (r ^ η) ((3 : ℝ)⁻¹ • pairFst (polarPoint k))
        ((3 : ℝ)⁻¹ • pairSnd (polarPoint k)) a x) := by
  unfold polarBlocks
  simp_rw [centeredJ1_eq_nine_mul P W (r ^ η) (pairFst (polarPoint k)), integral_const_mul]
  ring

private theorem dot_polarBlocks (W : LocalizedFamily d Λ δ γ α σ θ C₀) (η r : ℝ) (z : Vec d)
    (a : CoefficientField d Λ) (c : Fin (2 * ((d + d) * (d + d))) → ℝ) {K : ℝ} (hK : K ≠ 0) :
    dot c (polarBlocks P W η r z a) = K * comboBlock P W η (fun k => 9 * c k / K)
      (fun k => (3 : ℝ)⁻¹ • pairFst (polarPoint k)) (fun k => (3 : ℝ)⁻¹ • pairSnd (polarPoint k))
      r z a := by
  unfold dot comboBlock comboIntegral
  simp_rw [polarBlocks_eq_nine_mul W η r z a]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp

private theorem measurable_polarBlocks (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ) (hC₀ : 0 < C₀)
    [SFinite P] (W : LocalizedFamily d Λ δ γ α σ θ C₀) (η r : ℝ) (z : Vec d) :
    Measurable (polarBlocks P W η r z) :=
  Measurable.of_eval fun _ =>
    ((measurable_setIntegral_centeredJ1_localSigma hΛ hσ hθ hC₀ W P _ _ _
      (measurableSet_cube z r)).mono (localSigma_le_measurableSpace _) le_rfl).const_mul _

/-- **The joint limit of the blocks (Lemma 5.2, Remark 5.3 and (5.106))**: the vector of the
polarization blocks converges in law, for every center `z`, to one law `ρ` whose projections
are centered Gaussians. By (5.106), uniform in `z`, the convergence holds along
`atTop ×ˢ ⊤` on `(r, z)`, so the limit does not depend on `z`. -/
theorem exists_tendstoInDistribution_polarBlocks (hd : 2 ≤ d) (hΛ : 1 < Λ) {s η : ℝ}
    (hw : BlockWindow d s δ γ η) {C' : ℝ} (hc : LocalizationConstants d δ γ α σ θ C₀ C')
    [IsProbabilityMeasure P] (hP : LawHypotheses P) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (hW : IsLocalization P s δ γ α σ θ C₀ C' W) :
    ∃ ρ : ProbabilityMeasure (Fin (2 * ((d + d) * (d + d))) → ℝ),
      (∀ z, TendstoInDistribution (fun r a => polarBlocks P W η r z a) atTop id (fun _ => P)
        (ρ : Measure (Fin (2 * ((d + d) * (d + d))) → ℝ))) ∧
      ∀ c : Fin (2 * ((d + d) * (d + d))) → ℝ, ∃ σ' : ℝ,
        (ρ : Measure (Fin (2 * ((d + d) * (d + d))) → ℝ)).map (fun v => dot c v) =
          gaussianReal 0 (σ' ^ 2).toNNReal := by
  obtain ⟨-, -, -, hσ, -, hθ, -, hC₀, -⟩ := id hc
  have hXm : ∀ i : ℝ × Vec d, AEMeasurable (polarBlocks P W η i.1 i.2) P := fun i =>
    (measurable_polarBlocks (by linarith) hσ hθ hC₀ W η i.1 i.2).aemeasurable
  have h : ∀ c : Fin (2 * ((d + d) * (d + d))) → ℝ, ∀ L c' : ℝ, 0 < c' → ∃ σ' : ℝ,
      ∀ᶠ i in atTop ×ˢ (⊤ : Filter (Vec d)),
        IsNearGaussian P (fun a => dot c (polarBlocks P W η i.1 i.2 a)) (σ' ^ 2) L c' := by
    intro c L c' hc'
    set K : ℝ := 1 + 9 * ∑ k, |c k| with hKdef
    have hK : 0 < K := by positivity
    have hck : ∀ k, |9 * c k / K| ≤ 1 := fun k => by
      rw [abs_div, abs_mul, abs_of_pos hK, div_le_one hK]
      have := Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ k)
      norm_num
      linarith
    -- Lemma 5.29 and (5.106) at the points `(v/3, v'/3)` of the open unit ball
    obtain ⟨σ', hσ'⟩ := eventually_isNearGaussian_comboBlock hd hΛ hw hc P hP W hW
      (fun k => 9 * c k / K) (fun k => (3 : ℝ)⁻¹ • pairFst (polarPoint k))
      (fun k => (3 : ℝ)⁻¹ • pairSnd (polarPoint k)) hck
      norm_pairFst_polarPoint_lt norm_pairSnd_polarPoint_lt (L * K) (c' / K ^ 2) (by positivity)
    refine ⟨K * σ', (hσ'.prod_inl ⊤).mono fun i hi => ?_⟩
    convert (hi i.2).const_mul K using 1
    · funext a
      exact dot_polarBlocks W η i.1 i.2 a c hK.ne'
    · ring
    · rw [abs_of_pos hK]
      field_simp
    · field_simp
  obtain ⟨ρ, hρ, hproj⟩ := tendstoInDistribution_of_forall_isNearGaussian_dot
    (l := atTop ×ˢ (⊤ : Filter (Vec d))) (P := fun _ => P)
    (X := fun i a => polarBlocks P W η i.1 i.2 a) hXm h
  refine ⟨ρ, fun z => ?_, fun c => ?_⟩
  · have ht : Tendsto (fun r : ℝ => (r, z)) atTop (atTop ×ˢ (⊤ : Filter (Vec d))) :=
      tendsto_id.prodMk tendsto_top
    exact ⟨fun r => hXm (r, z), hρ.aemeasurable_limit, hρ.tendsto.comp ht⟩
  · obtain ⟨σ', h1, -⟩ := hproj c
    exact ⟨σ', h1⟩

end Limit

/-! ## The limit is a Gaussian quadratic form -/

/-- `polarMatrix` as a linear map. -/
def polarMatrixLinear :
    (Fin (2 * ((d + d) * (d + d))) → ℝ) →ₗ[ℝ] (Fin (d + d) → Fin (d + d) → ℝ) where
  toFun := polarMatrix
  map_add' V W := by
    funext i j
    simp only [polarMatrix, Pi.add_apply]
    ring
  map_smul' c V := by
    funext i j
    simp only [polarMatrix, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **The limit of the polarized blocks is a Gaussian quadratic form**: if every projection
`c·v` of `ρ` is a centered Gaussian, the image of `ρ` by `polarMatrix` is the law of a random
symmetric matrix with centered jointly Gaussian entries. -/
theorem isGaussianQuadraticForm_map_polarMatrix
    (ρ : ProbabilityMeasure (Fin (2 * ((d + d) * (d + d))) → ℝ))
    (hρ : ∀ c : Fin (2 * ((d + d) * (d + d))) → ℝ, ∃ σ' : ℝ,
      (ρ : Measure (Fin (2 * ((d + d) * (d + d))) → ℝ)).map (fun v => dot c v) =
        gaussianReal 0 (σ' ^ 2).toNNReal) :
    IsGaussianQuadraticForm (ρ.map polarMatrix) := by
  have hmap : ∀ L : (Fin (d + d) → Fin (d + d) → ℝ) →L[ℝ] ℝ, ∃ σ' : ℝ,
      ((ρ.map polarMatrix : ProbabilityMeasure _) : Measure _).map L =
        gaussianReal 0 (σ' ^ 2).toNNReal := by
    intro L
    obtain ⟨σ', h⟩ := hρ fun k => L (polarMatrix fun l => if k = l then 1 else 0)
    refine ⟨σ', ?_⟩
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map L.continuous.measurable continuous_polarMatrix.measurable, ← h]
    congr 1
    funext v
    have := LinearMap.pi_apply_eq_sum_univ ((L : _ →ₗ[ℝ] ℝ).comp polarMatrixLinear) v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, smul_eq_mul] at this
    simp only [Function.comp_apply, dot]
    exact this.trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  refine ⟨isGaussian_of_map_eq_gaussianReal fun L => ?_, fun i j => ?_, ?_⟩
  · obtain ⟨σ', h⟩ := hmap L
    exact ⟨0, _, h⟩
  · let L : (Fin (d + d) → Fin (d + d) → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + d) => Fin (d + d) → ℝ) i)
    obtain ⟨σ', h⟩ := hmap L
    have hL : ∫ M, M i j ∂((ρ.map polarMatrix : ProbabilityMeasure _) :
        Measure (Fin (d + d) → Fin (d + d) → ℝ)) =
        ∫ x, x ∂(((ρ.map polarMatrix : ProbabilityMeasure _) : Measure _).map L) :=
      (integral_map L.continuous.aemeasurable aestronglyMeasurable_id).symm
    rw [hL, h, integral_id_gaussianReal]
  · rw [ProbabilityMeasure.toMeasure_map]
    have hS : MeasurableSet {M : Fin (d + d) → Fin (d + d) → ℝ | ∀ i j, M i j = M j i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun ((measurable_pi_apply j).comp (measurable_pi_apply i))
          ((measurable_pi_apply i).comp (measurable_pi_apply j))
    exact (ae_map_iff continuous_polarMatrix.aemeasurable hS).mpr
      (Eventually.of_forall fun v i j => polarMatrix_symm v i j)

end QSH
