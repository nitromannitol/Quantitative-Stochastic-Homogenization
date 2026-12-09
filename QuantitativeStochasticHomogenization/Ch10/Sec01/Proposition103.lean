import QuantitativeStochasticHomogenization.Ch10.Sec01.GeneralCoefficients
import QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import Homogenization.Sobolev.L2Ambient

/-!
# Proposition 10.3: the variational formulation of a nonsymmetric equation

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.1. For `a` in the set `Ω` of (10.2), `u ∈ H¹(U)` with gradient `G` and a
right-hand side `u*`, the function `u` solves `-∇·(a∇u) = u*` if and only if
`0 = inf {∫_U (A(∇u, g, ·) - g·∇u) : g ∈ L²(U; ℝ^d), -∇·g = u*}` (10.12), and then the infimum
is attained at `g = a∇u`. Here `A` is the quadratic form (10.7) (`linearRepresentative`).

The right-hand side `u*` is given by its values `u*(φ)` on `H¹₀(U)` (pairs `(φ, ∇φ)`), and
`-∇·g = u*` means `∫_U ∇φ·g = u*(φ)` for every `φ ∈ H¹₀(U)`. No linearity or continuity of `u*`
is used, so `u*` may be any map; the set in (10.12) is then nonempty exactly when `u*` is of the
form `-∇·g` with `g ∈ L²`, which holds for every `u* ∈ H⁻¹(U)` on a bounded domain.
`proposition_10_3` states the equivalence with this nonemptiness as part of the right-hand side;
`proposition_10_3_of_nonempty` is the printed form, for `u*` in the range of `-∇·` on `L²(U)`.

The proof is the printed one (24487-24488). By the direct method there is a `g` realizing the
infimum in (10.12) (`exists_representativeDefect_eq_sInf`): the integrand is the quadratic form
`½ (a∇u - g)·s⁻¹(a∇u - g)`, uniformly convex in `g`, so a minimizing sequence is Cauchy in `L²(U)`;
its limit is admissible (the constraint `-∇·g = u*` is closed) and realizes the infimum (the
functional is continuous). The equivalence is then immediate from (10.10) and (10.11): if the
infimum is `0`, the integrand vanishes a.e. at the minimizer by (10.10), so `g = a∇u` a.e. by (10.11).
-/

open MeasureTheory Matrix Filter
open scoped Topology

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `-∇·g = u*` in `U`, for `u*` given by its values on `H¹₀(U)`: `∫_U ∇φ·g = u*(φ, ∇φ)` for every
`φ ∈ H¹₀(U)` with gradient `∇φ`. -/
def IsNegDivergenceOn (U : Set (Vec d)) (g : Vec d → Vec d)
    (ustar : (Vec d → ℝ) → (Vec d → Vec d) → ℝ) : Prop :=
  ∀ φ Φ, H01 U φ Φ → ∫ x in U, dot (Φ x) (g x) = ustar φ Φ

theorem aestronglyMeasurable_mulVec_of_entries {μ : Measure (Vec d)} {M : Vec d → Mat d}
    {v : Vec d → Vec d} (hM : ∀ i j, AEStronglyMeasurable (fun x => M x i j) μ)
    (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun x => (M x).mulVec (v x)) μ := by
  have hco : ∀ j, AEStronglyMeasurable (fun x => v x j) μ := fun j =>
    (aemeasurable_pi_iff.1 hv.aemeasurable j).aestronglyMeasurable
  refine (aemeasurable_pi_iff.2 fun i => ?_).aestronglyMeasurable
  have e : (fun x => (M x).mulVec (v x) i) = fun x => ∑ j, M x i j * v x j := by
    funext x
    simp [Matrix.mulVec, dotProduct]
  rw [e]
  exact (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
    (hM i j).mul (hco j)).aemeasurable

theorem aestronglyMeasurable_dot_of {μ : Measure (Vec d)} {v w : Vec d → Vec d}
    (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun x => dot (v x) (w x)) μ := by
  have hvc : ∀ j, AEStronglyMeasurable (fun x => v x j) μ := fun j =>
    (aemeasurable_pi_iff.1 hv.aemeasurable j).aestronglyMeasurable
  have hwc : ∀ j, AEStronglyMeasurable (fun x => w x j) μ := fun j =>
    (aemeasurable_pi_iff.1 hw.aemeasurable j).aestronglyMeasurable
  have e : (fun x => dot (v x) (w x)) = fun x => ∑ j, v x j * w x j := by
    funext x
    rfl
  rw [e]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => (hvc j).mul (hwc j)

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-- The symmetric part of `a(x)` is positive definite. -/
theorem pos_dot_mulVec (x ξ : Vec d) (hξ : ξ ≠ 0) : 0 < dot ξ ((a x).mulVec ξ) :=
  lt_of_lt_of_le (euclideanSq_pos_of_ne_zero hξ) (a.elliptic x ξ).1

/-- The integrand of (10.12): `A(p, q, x) - q·p = ½ (a(x)p - q)·s(x)⁻¹(a(x)p - q)`. -/
theorem linearRepresentative_sub_dot_eq (x p q : Vec d) :
    linearRepresentative (a x) p q - dot q p =
      (1 / 2) * dot ((a x).mulVec p - q) ((symmetricPart (a x))⁻¹.mulVec ((a x).mulVec p - q)) := by
  rw [show dot q p = dot p q from dotProduct_comm _ _]
  exact linearRepresentative_sub_dot (a.pos_dot_mulVec x) p q

theorem linearRepresentative_sub_dot_nonneg (x p q : Vec d) :
    0 ≤ linearRepresentative (a x) p q - dot q p := by
  rw [a.linearRepresentative_sub_dot_eq]
  have h := (a.dot_inv_symmetricPart_bounds x ((a x).mulVec p - q)).1
  have h0 : 0 ≤ (max Λ 1)⁻¹ * euclideanSq ((a x).mulVec p - q) :=
    mul_nonneg (inv_nonneg.2 (le_trans zero_le_one (le_max_right _ _))) (euclideanSq_nonneg _)
  linarith

/-- The coercivity of the integrand: `(2 max(Λ,1))⁻¹ |a p - q|² ≤ A(p, q, x) - q·p`. -/
theorem euclideanSq_le_linearRepresentative_sub_dot (x p q : Vec d) :
    (2 * max Λ 1)⁻¹ * euclideanSq ((a x).mulVec p - q) ≤ linearRepresentative (a x) p q - dot q p := by
  rw [a.linearRepresentative_sub_dot_eq]
  have h := (a.dot_inv_symmetricPart_bounds x ((a x).mulVec p - q)).1
  have hm : 0 < max Λ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have : (2 * max Λ 1)⁻¹ = (1 / 2) * (max Λ 1)⁻¹ := by
    rw [mul_inv]; ring
  rw [this, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem linearRepresentative_sub_dot_le (x p q : Vec d) :
    linearRepresentative (a x) p q - dot q p ≤ (1 / 2) * euclideanSq ((a x).mulVec p - q) := by
  rw [a.linearRepresentative_sub_dot_eq]
  have h := (a.dot_inv_symmetricPart_bounds x ((a x).mulVec p - q)).2
  linarith

/-- (10.11): the integrand vanishes at `q = a(x) p`. -/
theorem linearRepresentative_mulVec_sub_dot (x p : Vec d) :
    linearRepresentative (a x) p ((a x).mulVec p) - dot ((a x).mulVec p) p = 0 := by
  rw [a.linearRepresentative_sub_dot_eq, sub_self]
  simp [dot]

/-- The flux `a∇u` of a field `G ∈ L²(U)` is in `L²(U)`. -/
theorem memLp_mulVec {U : Set (Vec d)} {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U)) :
    MemLp (fun x => (a x).mulVec (G x)) 2 (volume.restrict U) := by
  have hac : volume.restrict U ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  refine memLp_pi_iff.2 fun i => ?_
  have hmeas : AEStronglyMeasurable (fun x => (a x).mulVec (G x) i) (volume.restrict U) :=
    (aemeasurable_pi_iff.1 (aestronglyMeasurable_mulVec_of_entries
      (fun i j => a.aestronglyMeasurable_apply hac i j) hG.aestronglyMeasurable).aemeasurable
        i).aestronglyMeasurable
  have hg : MemLp (fun x => |Λ| * ∑ j, ‖G x j‖) 2 (volume.restrict U) :=
    (memLp_finsetSum Finset.univ fun j _ => (hG.eval j).norm).const_mul |Λ|
  refine hg.of_le hmeas (Eventually.of_forall fun x => ?_)
  have hn : 0 ≤ |Λ| * ∑ j, ‖G x j‖ :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => norm_nonneg _)
  rw [Real.norm_of_nonneg hn, Real.norm_eq_abs]
  have e1 := abs_coord_le_euclideanNorm ((a x).mulVec (G x)) i
  have e2 : euclideanNorm ((a x).mulVec (G x)) ≤ |Λ| * euclideanNorm (G x) :=
    (a.elliptic x (G x)).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self Λ) (euclideanNorm_nonneg _))
  have e3 := euclideanNorm_le_sum_abs_apply (G x)
  simp only [Real.norm_eq_abs]
  calc |(a x).mulVec (G x) i| ≤ euclideanNorm ((a x).mulVec (G x)) := e1
    _ ≤ |Λ| * euclideanNorm (G x) := e2
    _ ≤ |Λ| * ∑ j, |G x j| := mul_le_mul_of_nonneg_left e3 (abs_nonneg _)

/-- The integrand of (10.12) is integrable for `∇u, g ∈ L²(U)`. -/
theorem integrable_linearRepresentative_sub_dot {U : Set (Vec d)} {G g : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U)) :
    Integrable (fun x => linearRepresentative (a x) (G x) (g x) - dot (g x) (G x))
      (volume.restrict U) := by
  have hac : volume.restrict U ≪ volume := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hh : MemLp (fun x => (a x).mulVec (G x) - g x) 2 (volume.restrict U) :=
    (a.memLp_mulVec hG).sub hg
  have hmeas : AEStronglyMeasurable (fun x => (1 / 2 : ℝ) * dot ((a x).mulVec (G x) - g x)
      ((symmetricPart (a x))⁻¹.mulVec ((a x).mulVec (G x) - g x))) (volume.restrict U) :=
    (aestronglyMeasurable_dot_of hh.aestronglyMeasurable
      (aestronglyMeasurable_mulVec_of_entries
        (fun i j => a.aestronglyMeasurable_inv_symmetricPart_apply hac i j)
        hh.aestronglyMeasurable)).const_mul _
  have hmeas' : AEStronglyMeasurable
      (fun x => linearRepresentative (a x) (G x) (g x) - dot (g x) (G x)) (volume.restrict U) :=
    hmeas.congr (Eventually.of_forall fun x => (a.linearRepresentative_sub_dot_eq x (G x) (g x)).symm)
  refine ((integrable_euclideanSq_of_memLp hh).const_mul (1 / 2 : ℝ)).mono' hmeas'
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (a.linearRepresentative_sub_dot_nonneg x (G x) (g x))]
  exact a.linearRepresentative_sub_dot_le x (G x) (g x)

/-- The functional of (10.12): `∫_U (A(∇u, g, ·) - g·∇u)`. -/
noncomputable def representativeDefect (U : Set (Vec d)) (G g : Vec d → Vec d) : ℝ :=
  ∫ x in U, (linearRepresentative (a x) (G x) (g x) - dot (g x) (G x))

/-- The set whose infimum is taken in (10.12): the values of `representativeDefect` over
`g ∈ L²(U; ℝ^d)` with `-∇·g = u*`. -/
def representativeDefectSet (U : Set (Vec d)) (G : Vec d → Vec d)
    (ustar : (Vec d → ℝ) → (Vec d → Vec d) → ℝ) : Set ℝ :=
  {E | ∃ g : Vec d → Vec d, MemLp g 2 (volume.restrict U) ∧ IsNegDivergenceOn U g ustar ∧
    E = a.representativeDefect U G g}

theorem representativeDefect_nonneg (U : Set (Vec d)) (G g : Vec d → Vec d) :
    0 ≤ a.representativeDefect U G g :=
  setIntegral_nonneg_of_ae_restrict
    (Eventually.of_forall fun x => a.linearRepresentative_sub_dot_nonneg x (G x) (g x))

theorem representativeDefect_flux (U : Set (Vec d)) (G : Vec d → Vec d) :
    a.representativeDefect U G (fun x => (a x).mulVec (G x)) = 0 := by
  unfold representativeDefect
  simp only [a.linearRepresentative_mulVec_sub_dot, integral_zero]

/-- (10.11), the converse half: the integrand vanishes only at `q = a(x) p`. -/
theorem eq_mulVec_of_linearRepresentative_sub_dot_eq_zero (x p q : Vec d)
    (h : linearRepresentative (a x) p q - dot q p = 0) : q = (a x).mulVec p := by
  have h1 := a.euclideanSq_le_linearRepresentative_sub_dot x p q
  rw [h, ← mul_zero (2 * max Λ 1)⁻¹] at h1
  have hm : 0 < (2 * max Λ 1)⁻¹ :=
    inv_pos.2 (mul_pos two_pos (lt_of_lt_of_le one_pos (le_max_right _ _)))
  have h0 := le_of_mul_le_mul_left h1 hm
  have hv : (a x).mulVec p - q = 0 := by
    by_contra hne
    exact absurd h0 (not_le.2 (euclideanSq_pos_of_ne_zero hne))
  exact (sub_eq_zero.1 hv).symm

private theorem dot_mulVec_smul_add_smul (M : Mat d) (v w : Vec d) (α β : ℝ) :
    dot (α • v + β • w) (M.mulVec (α • v + β • w)) =
      α ^ 2 * dot v (M.mulVec v) + α * β * (dot v (M.mulVec w) + dot w (M.mulVec v)) +
        β ^ 2 * dot w (M.mulVec w) := by
  simp only [dot, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The uniform convexity of the integrand of (10.12) in `q` (the parallelogram identity for the
quadratic form `v ↦ ½ v·s⁻¹v` with its lower bound):
`(8 max(Λ,1))⁻¹ |q₁ - q₂|² + I(p, (q₁+q₂)/2) ≤ ½ I(p, q₁) + ½ I(p, q₂)`. -/
theorem linearRepresentative_sub_dot_midpoint (x p q₁ q₂ : Vec d) :
    (8 * max Λ 1)⁻¹ * euclideanSq (q₁ - q₂) +
        (linearRepresentative (a x) p ((1 / 2 : ℝ) • (q₁ + q₂)) -
          dot ((1 / 2 : ℝ) • (q₁ + q₂)) p) ≤
      (1 / 2) * (linearRepresentative (a x) p q₁ - dot q₁ p) +
        (1 / 2) * (linearRepresentative (a x) p q₂ - dot q₂ p) := by
  simp only [a.linearRepresentative_sub_dot_eq]
  set S := (symmetricPart (a x))⁻¹
  set v₁ := (a x).mulVec p - q₁
  set v₂ := (a x).mulVec p - q₂
  set w : Vec d := (1 / 2 : ℝ) • v₁ + (-(1 / 2) : ℝ) • v₂
  have hm : (a x).mulVec p - (1 / 2 : ℝ) • (q₁ + q₂) = (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂ := by
    funext i
    simp only [v₁, v₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hE : euclideanSq (q₁ - q₂) = 4 * euclideanSq w := by
    simp only [euclideanSq, dot, w, v₁, v₂, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hw := (a.dot_inv_symmetricPart_bounds x w).1
  have e1 := dot_mulVec_smul_add_smul S v₁ v₂ (1 / 2) (1 / 2)
  have e2 := dot_mulVec_smul_add_smul S v₁ v₂ (1 / 2) (-(1 / 2))
  rw [hm, e1]
  rw [show w = (1 / 2 : ℝ) • v₁ + (-(1 / 2) : ℝ) • v₂ from rfl, e2] at hw
  have hk : (8 * max Λ 1)⁻¹ * euclideanSq (q₁ - q₂) = (1 / 2) * ((max Λ 1)⁻¹ * euclideanSq w) := by
    rw [hE, mul_inv]
    ring
  rw [hk]
  nlinarith [hw]

/-- The continuity of the integrand of (10.12) in `q`, in the form used for the limit of a
minimizing sequence: `I(p, q) ≤ (1 + t) I(p, q') + (1 + t⁻¹) ½ |q' - q|²` for `t > 0`. -/
theorem linearRepresentative_sub_dot_le_add (x p q q' : Vec d) {t : ℝ} (ht : 0 < t) :
    linearRepresentative (a x) p q - dot q p ≤
      (1 + t) * (linearRepresentative (a x) p q' - dot q' p) +
        (1 + t⁻¹) * ((1 / 2) * euclideanSq (q' - q)) := by
  simp only [a.linearRepresentative_sub_dot_eq]
  set S := (symmetricPart (a x))⁻¹
  set v := (a x).mulVec p - q'
  set y := q' - q
  have hv : (a x).mulVec p - q = (1 : ℝ) • v + (1 : ℝ) • y := by
    funext i
    simp only [v, y, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e1 := dot_mulVec_smul_add_smul S v y 1 1
  have e2 := dot_mulVec_smul_add_smul S v y t (-1)
  have hnn : 0 ≤ dot (t • v + (-1 : ℝ) • y) (S.mulVec (t • v + (-1 : ℝ) • y)) :=
    le_trans (mul_nonneg (inv_nonneg.2 (le_trans zero_le_one (le_max_right _ _)))
      (euclideanSq_nonneg _)) (a.dot_inv_symmetricPart_bounds x _).1
  have hy := (a.dot_inv_symmetricPart_bounds x y).2
  rw [e2] at hnn
  rw [hv, e1]
  have htt : t * (1 + t⁻¹) = t + 1 := by field_simp
  have key : t * (1 * dot v (S.mulVec v) + (dot v (S.mulVec y) + dot y (S.mulVec v)) +
      dot y (S.mulVec y)) ≤ t * ((1 + t) * dot v (S.mulVec v) + (1 + t⁻¹) * dot y (S.mulVec y)) := by
    have : t * ((1 + t) * dot v (S.mulVec v) + (1 + t⁻¹) * dot y (S.mulVec y)) -
        t * (1 * dot v (S.mulVec v) + (dot v (S.mulVec y) + dot y (S.mulVec v)) +
          dot y (S.mulVec y)) =
        t ^ 2 * dot v (S.mulVec v) + t * (-1) * (dot v (S.mulVec y) + dot y (S.mulVec v)) +
          (-1) ^ 2 * dot y (S.mulVec y) := by
      rw [mul_add t, ← mul_assoc t (1 + t⁻¹), htt]
      ring
    linarith
  have key' := le_of_mul_le_mul_left key ht
  have hti : 0 ≤ 1 + t⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left hy hti
  simp only [one_pow, one_mul, mul_one] at key' ⊢
  nlinarith [key', this]

/-- The midpoint estimate of the integrand, integrated: for `g₁, g₂ ∈ L²(U)`,
`(8 max(Λ,1))⁻¹ ‖g₁ - g₂‖² + F((g₁+g₂)/2) ≤ ½ F(g₁) + ½ F(g₂)`. -/
theorem representativeDefect_midpoint {U : Set (Vec d)} {G g₁ g₂ : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U)) (hg₁ : MemLp g₁ 2 (volume.restrict U))
    (hg₂ : MemLp g₂ 2 (volume.restrict U)) :
    (8 * max Λ 1)⁻¹ * (∫ x in U, euclideanSq (g₁ x - g₂ x)) +
        a.representativeDefect U G (fun x => (1 / 2 : ℝ) • (g₁ x + g₂ x)) ≤
      (1 / 2) * a.representativeDefect U G g₁ + (1 / 2) * a.representativeDefect U G g₂ := by
  have hm : MemLp (fun x => (1 / 2 : ℝ) • (g₁ x + g₂ x)) 2 (volume.restrict U) := by
    have h := (hg₁.add hg₂).const_smul (1 / 2 : ℝ)
    exact h
  have i1 : Integrable (fun x => (8 * max Λ 1)⁻¹ * euclideanSq (g₁ x - g₂ x)) (volume.restrict U) :=
    (integrable_euclideanSq_of_memLp (hg₁.sub hg₂)).const_mul _
  have i2 := a.integrable_linearRepresentative_sub_dot hG hm
  have i3 := (a.integrable_linearRepresentative_sub_dot hG hg₁).const_mul (1 / 2 : ℝ)
  have i4 := (a.integrable_linearRepresentative_sub_dot hG hg₂).const_mul (1 / 2 : ℝ)
  unfold representativeDefect
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2,
    ← integral_add i3 i4]
  exact integral_mono (i1.add i2) (i3.add i4) fun x =>
    a.linearRepresentative_sub_dot_midpoint x (G x) (g₁ x) (g₂ x)

/-- The continuity estimate of the integrand, integrated: for `g, g' ∈ L²(U)` and `t > 0`,
`F(g) ≤ (1 + t) F(g') + (1 + t⁻¹) ½ ‖g' - g‖²`. -/
theorem representativeDefect_le_add {U : Set (Vec d)} {G g g' : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hg' : MemLp g' 2 (volume.restrict U)) {t : ℝ} (ht : 0 < t) :
    a.representativeDefect U G g ≤
      (1 + t) * a.representativeDefect U G g' +
        (1 + t⁻¹) * ((1 / 2) * ∫ x in U, euclideanSq (g' x - g x)) := by
  have i1 := a.integrable_linearRepresentative_sub_dot hG hg
  have i2 := (a.integrable_linearRepresentative_sub_dot hG hg').const_mul (1 + t)
  have i3 : Integrable (fun x => (1 + t⁻¹) * ((1 / 2) * euclideanSq (g' x - g x)))
      (volume.restrict U) :=
    ((integrable_euclideanSq_of_memLp (hg'.sub hg)).const_mul _).const_mul _
  unfold representativeDefect
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add i2 i3]
  exact integral_mono i1 (i2.add i3) fun x =>
    a.linearRepresentative_sub_dot_le_add x (G x) (g x) (g' x) ht

/-- `-∇·g = u*` is preserved by the midpoint of two admissible fields. -/
theorem isNegDivergenceOn_midpoint {U : Set (Vec d)} {g₁ g₂ : Vec d → Vec d}
    {ustar : (Vec d → ℝ) → (Vec d → Vec d) → ℝ}
    (hg₁ : MemLp g₁ 2 (volume.restrict U)) (hg₂ : MemLp g₂ 2 (volume.restrict U))
    (hd₁ : IsNegDivergenceOn U g₁ ustar) (hd₂ : IsNegDivergenceOn U g₂ ustar) :
    IsNegDivergenceOn U (fun x => (1 / 2 : ℝ) • (g₁ x + g₂ x)) ustar := by
  intro φ Φ hφ
  have hΦ : MemLp Φ 2 (volume.restrict U) := hφ.2.1
  have hint : ∀ g : Vec d → Vec d, MemLp g 2 (volume.restrict U) →
      Integrable (fun x => dot (Φ x) (g x)) (volume.restrict U) := fun g hg =>
    integrable_finsetSum _ fun i _ => (hΦ.eval i).integrable_mul (hg.eval i)
  have e : (fun x => dot (Φ x) ((1 / 2 : ℝ) • (g₁ x + g₂ x))) =
      fun x => (1 / 2 : ℝ) * dot (Φ x) (g₁ x) + (1 / 2 : ℝ) * dot (Φ x) (g₂ x) := by
    funext x
    simp only [dot, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  show ∫ x in U, dot (Φ x) ((1 / 2 : ℝ) • (g₁ x + g₂ x)) = ustar φ Φ
  rw [e, integral_add ((hint g₁ hg₁).const_mul _) ((hint g₂ hg₂).const_mul _), integral_const_mul,
    integral_const_mul, hd₁ φ Φ hφ, hd₂ φ Φ hφ]
  ring

/-- **The direct method** (24487): "there exists a `g` realizing the infimum in (10.12)". If the
set of (10.12) is nonempty, a minimizing sequence is Cauchy in `L²(U)` by the uniform convexity of
the functional (`representativeDefect_midpoint`); its limit `g` in the complete space `L²(U)` is
admissible, since `g ↦ ∫_U ∇φ·g` is continuous, and realizes the infimum, since the functional is
continuous on `L²(U)` (`representativeDefect_le_add`). -/
theorem exists_representativeDefect_eq_sInf {U : Set (Vec d)} {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict U)) (ustar : (Vec d → ℝ) → (Vec d → Vec d) → ℝ)
    (hne : (a.representativeDefectSet U G ustar).Nonempty) :
    ∃ g : Vec d → Vec d, MemLp g 2 (volume.restrict U) ∧ IsNegDivergenceOn U g ustar ∧
      a.representativeDefect U G g = sInf (a.representativeDefectSet U G ustar) := by
  set m := sInf (a.representativeDefectSet U G ustar) with hm
  have hbdd : BddBelow (a.representativeDefectSet U G ustar) := by
    refine ⟨0, ?_⟩
    rintro E ⟨g, -, -, rfl⟩
    exact a.representativeDefect_nonneg U G g
  have hm0 : 0 ≤ m := le_csInf hne (by
    rintro E ⟨g, -, -, rfl⟩
    exact a.representativeDefect_nonneg U G g)
  have hle : ∀ g : Vec d → Vec d, MemLp g 2 (volume.restrict U) → IsNegDivergenceOn U g ustar →
      m ≤ a.representativeDefect U G g := fun g hg hd => csInf_le hbdd ⟨g, hg, hd, rfl⟩
  have hM : 0 < max Λ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- a minimizing sequence
  have hseq : ∀ n : ℕ, ∃ g : Vec d → Vec d, MemLp g 2 (volume.restrict U) ∧
      IsNegDivergenceOn U g ustar ∧ a.representativeDefect U G g < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨E, ⟨g, hg, hd, rfl⟩, hE⟩ := exists_lt_of_csInf_lt hne (by linarith : m < m + 1 / ((n : ℝ) + 1))
    exact ⟨g, hg, hd, hE⟩
  choose g hg hd hgm using hseq
  -- the sequence in the Hilbert space `L²(U; ℝ^d)`
  let X : ℕ → _root_.Homogenization.HilbertVectorL2 U := fun n => _root_.Homogenization.toHilbertVectorL2OfVecField (hg n)
  have hXn : ∀ n, X n = _root_.Homogenization.toHilbertVectorL2OfVecField (hg n) := fun n => rfl
  have hnorm : ∀ {f : Vec d → Vec d} (hf : MemLp f 2 (volume.restrict U)),
      ‖_root_.Homogenization.toHilbertVectorL2OfVecField hf‖ ^ 2 = ∫ x in U, euclideanSq (f x) := by
    intro f hf
    rw [← real_inner_self_eq_norm_sq, _root_.Homogenization.inner_toHilbertVectorL2OfVecField_eq_integral]
    rfl
  -- it is Cauchy, by the uniform convexity
  have hcau : CauchySeq X := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => Real.sqrt (8 * max Λ 1 * (1 / ((N : ℝ) + 1))))
      (fun n k N hn hk => ?_) ?_
    · have h1 := a.representativeDefect_midpoint hG (hg n) (hg k)
      have h2 := hle (fun x => (1 / 2 : ℝ) • (g n x + g k x))
        (by have h := ((hg n).add (hg k)).const_smul (1 / 2 : ℝ); exact h)
        (isNegDivergenceOn_midpoint (hg n) (hg k) (hd n) (hd k))
      have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le hN (by have := (Nat.cast_le (α := ℝ)).2 hn; linarith)
      have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le hN (by have := (Nat.cast_le (α := ℝ)).2 hk; linarith)
      have h3 : (8 * max Λ 1)⁻¹ * (∫ x in U, euclideanSq (g n x - g k x)) ≤ 1 / ((N : ℝ) + 1) := by
        linarith [hgm n, hgm k]
      rw [inv_mul_le_iff₀ (by positivity)] at h3
      have h4 : ‖X n - X k‖ ^ 2 = ∫ x in U, euclideanSq (g n x - g k x) := by
        rw [hXn, hXn, ← _root_.Homogenization.toHilbertVectorL2OfVecField_sub (hg n) (hg k), hnorm]
        rfl
      rw [dist_eq_norm]
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by rw [h4]; exact h3))
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (8 * max Λ 1)).sqrt
      simpa using this
  -- its limit `L` and a representative `f` of `L`
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  set f : Vec d → Vec d := ⇑(_root_.Homogenization.hilbertVectorL2ToVectorL2 L) with hfdef
  have hf : MemLp f 2 (volume.restrict U) := Lp.memLp _
  have hfL : _root_.Homogenization.toHilbertVectorL2OfVecField hf = L := by
    rw [← _root_.Homogenization.vectorL2ToHilbertVectorL2_toVectorL2 hf]
    have : _root_.Homogenization.toVectorL2 hf = _root_.Homogenization.hilbertVectorL2ToVectorL2 L := Lp.toLp_coeFn _ hf
    rw [this, _root_.Homogenization.vectorL2ToHilbertVectorL2_hilbertVectorL2ToVectorL2]
  have hconv : Tendsto (fun n => ‖X n - L‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hL
  have hsqn : ∀ n, ∫ x in U, euclideanSq (g n x - f x) = ‖X n - L‖ ^ 2 := by
    intro n
    rw [← hfL, hXn, ← _root_.Homogenization.toHilbertVectorL2OfVecField_sub (hg n) hf, hnorm]
    rfl
  -- the limit is admissible: `g ↦ ∫_U ∇φ·g` is continuous on `L²(U)`
  have hdf : IsNegDivergenceOn U f ustar := by
    intro φ Φ hφ
    have hΦ : MemLp Φ 2 (volume.restrict U) := hφ.2.1
    have h1 : ∀ n, inner ℝ (_root_.Homogenization.toHilbertVectorL2OfVecField hΦ) (X n) = ustar φ Φ := by
      intro n
      rw [hXn, _root_.Homogenization.inner_toHilbertVectorL2OfVecField_eq_integral]
      exact hd n φ Φ hφ
    have h2 : Tendsto (fun n => inner ℝ (_root_.Homogenization.toHilbertVectorL2OfVecField hΦ) (X n)) atTop
        (𝓝 (inner ℝ (_root_.Homogenization.toHilbertVectorL2OfVecField hΦ) L)) := tendsto_const_nhds.inner hL
    simp only [h1] at h2
    have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
    rw [← hfL, _root_.Homogenization.inner_toHilbertVectorL2OfVecField_eq_integral] at h3
    exact h3
  -- the limit realizes the infimum: the functional is continuous on `L²(U)`
  have hup : ∀ t : ℝ, 0 < t → a.representativeDefect U G f ≤ (1 + t) * m := by
    intro t ht
    have hT : Tendsto (fun n : ℕ => (1 + t) * (m + 1 / ((n : ℝ) + 1)) +
        (1 + t⁻¹) * ((1 / 2) * ‖X n - L‖ ^ 2)) atTop
        (𝓝 ((1 + t) * (m + 0) + (1 + t⁻¹) * ((1 / 2) * 0 ^ 2))) :=
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).const_mul _).add
        (((hconv.pow 2).const_mul _).const_mul _)
    rw [show (1 + t) * (m + 0) + (1 + t⁻¹) * ((1 / 2) * (0 : ℝ) ^ 2) = (1 + t) * m by ring] at hT
    refine ge_of_tendsto' hT fun n => ?_
    have h := a.representativeDefect_le_add hG hf (hg n) ht
    rw [hsqn n] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (hgm n).le (by linarith : (0 : ℝ) ≤ 1 + t)) le_rfl)
  refine ⟨f, hf, hdf, le_antisymm ?_ (hle f hf hdf)⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have ht : 0 < ε / (m + 1) := by positivity
  have htm : ε / (m + 1) * m ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc a.representativeDefect U G f ≤ (1 + ε / (m + 1)) * m := hup _ ht
    _ = m + ε / (m + 1) * m := by ring
    _ ≤ m + ε := by linarith

/-- **Proposition 10.3, attainment**: if `u` solves `-∇·(a∇u) = u*`, then `g = a∇u` is admissible
in (10.12), the functional vanishes there, and this value is the infimum. -/
theorem proposition_10_3_attained (U : Set (Vec d)) {u : Vec d → ℝ} {G : Vec d → Vec d}
    (hu : H1 U u G) (ustar : (Vec d → ℝ) → (Vec d → Vec d) → ℝ)
    (hsol : IsNegDivergenceOn U (fun x => (a x).mulVec (G x)) ustar) :
    (0 : ℝ) ∈ a.representativeDefectSet U G ustar ∧
      a.representativeDefect U G (fun x => (a x).mulVec (G x)) = 0 ∧
      sInf (a.representativeDefectSet U G ustar) = 0 := by
  have hmem : (0 : ℝ) ∈ a.representativeDefectSet U G ustar :=
    ⟨fun x => (a x).mulVec (G x), a.memLp_mulVec hu.2.1, hsol,
      (a.representativeDefect_flux U G).symm⟩
  refine ⟨hmem, a.representativeDefect_flux U G, ?_⟩
  refine le_antisymm (csInf_le ⟨0, ?_⟩ hmem) (le_csInf ⟨0, hmem⟩ ?_)
  · rintro E ⟨g, -, -, rfl⟩
    exact a.representativeDefect_nonneg U G g
  · rintro E ⟨g, -, -, rfl⟩
    exact a.representativeDefect_nonneg U G g

/-- **Proposition 10.3**: `u ∈ H¹(U)` solves `-∇·(a∇u) = u*` in `U` if and only if the set of
(10.12) is nonempty and its infimum is `0`. In this case the infimum is attained at `g = a∇u`
(`proposition_10_3_attained`). -/
theorem proposition_10_3 (U : Set (Vec d)) {u : Vec d → ℝ} {G : Vec d → Vec d}
    (hu : H1 U u G) (ustar : (Vec d → ℝ) → (Vec d → Vec d) → ℝ) :
    IsNegDivergenceOn U (fun x => (a x).mulVec (G x)) ustar ↔
      ((a.representativeDefectSet U G ustar).Nonempty ∧
        sInf (a.representativeDefectSet U G ustar) = 0) := by
  constructor
  · intro hsol
    obtain ⟨hmem, -, hinf⟩ := a.proposition_10_3_attained U hu ustar hsol
    exact ⟨⟨0, hmem⟩, hinf⟩
  · rintro ⟨hne, hinf⟩ φ Φ hφ
    -- the direct method: a `g` realizing the infimum in (10.12) (24487)
    obtain ⟨g, hg, hdiv, hgmin⟩ := a.exists_representativeDefect_eq_sInf hu.2.1 ustar hne
    rw [hinf] at hgmin
    -- (10.10): the integrand is nonnegative and its integral is `0`, so it vanishes a.e.
    have hae : (fun x => linearRepresentative (a x) (G x) (g x) - dot (g x) (G x))
        =ᵐ[volume.restrict U] 0 :=
      (integral_eq_zero_iff_of_nonneg
        (fun x => a.linearRepresentative_sub_dot_nonneg x (G x) (g x))
        (a.integrable_linearRepresentative_sub_dot hu.2.1 hg)).1 hgmin
    -- (10.11): so `g = a∇u` a.e. in `U`, and `-∇·(a∇u) = -∇·g = u*`
    have hgeq : ∀ᵐ x ∂(volume.restrict U), g x = (a x).mulVec (G x) :=
      hae.mono fun x hx => a.eq_mulVec_of_linearRepresentative_sub_dot_eq_zero x (G x) (g x) hx
    show ∫ x in U, dot (Φ x) ((a x).mulVec (G x)) = ustar φ Φ
    rw [← hdiv φ Φ hφ]
    exact integral_congr_ae (hgeq.mono fun x hx => congrArg (dot (Φ x)) hx.symm)

/-- **Proposition 10.3, as printed**: when the set of (10.12) is nonempty (that is, `u* = -∇·g₀`
for some `g₀ ∈ L²(U)`, as for every `u* ∈ H⁻¹(U)` on a bounded domain), `u ∈ H¹(U)` solves
`-∇·(a∇u) = u*` if and only if the infimum in (10.12) is `0`. -/
theorem proposition_10_3_of_nonempty (U : Set (Vec d)) {u : Vec d → ℝ} {G : Vec d → Vec d}
    (hu : H1 U u G) (ustar : (Vec d → ℝ) → (Vec d → Vec d) → ℝ)
    (hne : (a.representativeDefectSet U G ustar).Nonempty) :
    IsNegDivergenceOn U (fun x => (a x).mulVec (G x)) ustar ↔
      0 = sInf (a.representativeDefectSet U G ustar) := by
  rw [a.proposition_10_3 U hu ustar]
  exact ⟨fun h => h.2.symm, fun h => ⟨hne, h.symm⟩⟩

end GeneralCoefficientField

end QSH
