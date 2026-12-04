import QuantitativeStochasticHomogenization.Ch11.Sec03.EffectiveLagrangianConvexity
import QuantitativeStochasticHomogenization.Ch11.Sec03.Lemma115
import QuantitativeStochasticHomogenization.Ch11.Sec03.Stationarity
import QuantitativeStochasticHomogenization.Ch11.Sec02.MuDerivative
import QuantitativeStochasticHomogenization.Ch11.Sec02.MuStarDerivative
import QuantitativeStochasticHomogenization.Ch11.Sec01.MidpointConvexity

/-!
# Lipschitz bounds in the slope variable

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3: the functions `p ↦ μ(U, p)`, `q ↦ μ*(U, q)`, `p ↦ L̄(p)` and
`q ↦ L̄*(q)` are locally Lipschitz, with a Lipschitz constant that grows linearly in the slope.

All four bounds come from one observation. If `f` is convex in the sense that
`f(a) + ∇f(a) · (b - a) ≤ f(b)` for all `a, b`, then
`∇f(a) · (b - a) ≤ f(b) - f(a) ≤ ∇f(b) · (b - a)`, so that
`|f(b) - f(a)| ≤ M |b - a|` whenever `|∇f(a)|, |∇f(b)| ≤ M`.

* `Lagrangian.abs_mu_sub_mu_le`: `|μ(U, p') - μ(U, p)| ≤ (2Λ + 3)(K + |p| + |p'|) |p' - p|`,
  from the gradient bound `|∇μ(U, p)| ≤ (2Λ + 3)(K + |p|)`;
* `Lagrangian.abs_muStar_sub_muStar_le`:
  `|μ*(U, q') - μ*(U, q)| ≤ 2 (K + |q| + |q'|) |q' - q|`, from `|∇μ*(U, q)| ≤ 2 (K + |q|)`;
* `abs_effLagrangian_sub_le`: `|L̄(p') - L̄(p)| ≤ 2Λ² (K + |p| + |p'|) |p' - p|`;
* `abs_effLagrangianDual_sub_le`:
  `|L̄*(q') - L̄*(q)| ≤ (2 + 4Λ²)(K + |q| + |q'|) |q' - q|`, using that `L̄*(q) = p · q - L̄(p)`
  for a point `p` with `D L̄(p) = q` and `|p| ≤ 2 (|q| + 2Λ²K)`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

private lemma dot_comm_lip (x y : Vec d) : dot x y = dot y x := by
  simp [dot, mul_comm]

private lemma dot_neg_right_lip (x y : Vec d) : dot x (-y) = -dot x y := by
  simp [dot, Finset.sum_neg_distrib]

private lemma dot_smul_left_lip (c : ℝ) (x y : Vec d) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

private lemma dot_sub_right_lip (x y z : Vec d) : dot x (y - z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

private lemma euclideanSq_nonneg_lip (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma euclideanNorm_nonneg_lip (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

private lemma euclideanNorm_sq_lip (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg_lip x)

private lemma euclideanSq_smul_lip (c : ℝ) (x : Vec d) :
    euclideanSq (c • x) = c ^ 2 * euclideanSq x := by
  simp only [euclideanSq, dot_smul_left_lip, dot_comm_lip x (c • x), dot_smul_left_lip]
  ring

private lemma euclideanNorm_eq_lip (x : Vec d) :
    euclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [euclideanNorm, euclideanSq, dot, sq]

private lemma dot_eq_inner_lip (x y : Vec d) :
    dot x y = inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y) := by
  simp [dot, PiLp.inner_apply, mul_comm]

private lemma euclideanNorm_add_le_lip (x y : Vec d) :
    euclideanNorm (x + y) ≤ euclideanNorm x + euclideanNorm y := by
  simp only [euclideanNorm_eq_lip]
  exact norm_add_le _ _

private lemma abs_dot_le_lip (x y : Vec d) : |dot x y| ≤ euclideanNorm x * euclideanNorm y := by
  rw [dot_eq_inner_lip, euclideanNorm_eq_lip, euclideanNorm_eq_lip]
  exact abs_real_inner_le_norm _ _

/-- A function with the first-order lower bound `f(a) + g(a) · (b - a) ≤ f(b)` is Lipschitz with
constant `M` between two points at which `|g| ≤ M`. -/
private lemma abs_sub_le_of_first_order {f : Vec d → ℝ} {g : Vec d → Vec d} {M : ℝ}
    (hf : ∀ a b : Vec d, f a + dot (g a) (b - a) ≤ f b) (a b : Vec d)
    (ha : euclideanNorm (g a) ≤ M) (hb : euclideanNorm (g b) ≤ M) :
    |f b - f a| ≤ M * euclideanNorm (b - a) := by
  have h1 := hf a b
  have h2 := hf b a
  have e : dot (g b) (a - b) = -dot (g b) (b - a) := by
    rw [← neg_sub b a, dot_neg_right_lip]
  have c1 := abs_dot_le_lip (g a) (b - a)
  have c2 := abs_dot_le_lip (g b) (b - a)
  have n0 := euclideanNorm_nonneg_lip (b - a)
  have m1 : euclideanNorm (g a) * euclideanNorm (b - a) ≤ M * euclideanNorm (b - a) :=
    mul_le_mul_of_nonneg_right ha n0
  have m2 : euclideanNorm (g b) * euclideanNorm (b - a) ≤ M * euclideanNorm (b - a) :=
    mul_le_mul_of_nonneg_right hb n0
  rw [abs_le]
  have := neg_abs_le (dot (g a) (b - a))
  have := le_abs_self (dot (g b) (b - a))
  constructor <;> linarith

namespace Lagrangian

/-- The first-order lower bound `μ(U, a) + ∇μ(U, a) · (b - a) ≤ μ(U, b)`. -/
private lemma mu_add_dot_gradient_le [NeZero d] (L : Lagrangian d Λ K) (hK : 0 ≤ K)
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (a b : Vec d) :
    L.mu U a + dot (gradient (L.mu U) a) (b - a) ≤ L.mu U b := by
  have hΛ : 0 ≤ Λ := zero_le_one.trans (L.one_le_of_pos (NeZero.pos d))
  have hbdd : ∀ R : ℝ, ∃ M : ℝ, ∀ p : Vec d, euclideanNorm p ≤ R → L.mu U p ≤ M :=
    fun R => ⟨Λ / 2 * R ^ 2 + K * R, fun p hp => by
      have h := L.mu_le_growth hUb hU0 p
      have h0 := euclideanNorm_nonneg_lip p
      have h1 : euclideanSq p ≤ R ^ 2 := by
        rw [← euclideanNorm_sq_lip]
        exact pow_le_pow_left₀ h0 hp 2
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ Λ / 2),
        mul_le_mul_of_nonneg_left hp hK]⟩
  have h := add_dot_gradient_add_le_of_midpoint_bounds (Λ := Λ ^ 3) (f := L.mu U)
    (fun p₁ p₂ => (L.mu_midpoint_bounds hUb hU0 p₁ p₂).1)
    (fun p₁ p₂ => (L.mu_midpoint_bounds hUb hU0 p₁ p₂).2) hbdd a b
  have h0 := euclideanSq_nonneg_lip (b - a)
  linarith

/-- The gradient of `μ(U, ·)` at `p` has norm at most `(2Λ + 3)(K + |p|)`. -/
private lemma euclideanNorm_gradient_mu_le [NeZero d] (L : Lagrangian d Λ K) (hK : 0 ≤ K)
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (p : Vec d) :
    euclideanNorm (gradient (L.mu U) p) ≤ (2 * Λ + 3) * (K + euclideanNorm p) := by
  have hΛ : 1 ≤ Λ := L.one_le_of_pos (NeZero.pos d)
  set g := gradient (L.mu U) p with hg
  set N := euclideanNorm g with hN
  have hN0 : 0 ≤ N := euclideanNorm_nonneg_lip g
  have hp0 := euclideanNorm_nonneg_lip p
  have key : ∀ s : ℝ, 0 < s → s * N ≤ Λ / 2 * (euclideanNorm p + s) ^ 2 +
      K * (euclideanNorm p + s) + K ^ 2 / 2 := fun s hs => by
    rcases hN0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      have : 0 ≤ K ^ 2 / 2 := by positivity
      have : 0 ≤ Λ / 2 * (euclideanNorm p + s) ^ 2 := by positivity
      have : 0 ≤ K * (euclideanNorm p + s) := by positivity
      linarith
    · set h : Vec d := (s / N) • g with hh
      have hsq : euclideanSq g = N ^ 2 := (euclideanNorm_sq_lip g).symm
      have hdot : dot g h = s * N := by
        rw [hh, dot_comm_lip, dot_smul_left_lip, ← euclideanSq, hsq]
        field_simp
      have hhn : euclideanNorm h = s := by
        have : euclideanSq h = s ^ 2 := by
          rw [hh, euclideanSq_smul_lip, hsq]
          field_simp
        rw [euclideanNorm, this, Real.sqrt_sq hs.le]
      have hph : euclideanNorm (p + h) ≤ euclideanNorm p + s :=
        hhn ▸ euclideanNorm_add_le_lip p h
      have h1 := mu_add_dot_gradient_le L hK hUb hU0 p (p + h)
      rw [add_sub_cancel_left, hdot] at h1
      have h2 := L.mu_le_growth hUb hU0 (p + h)
      have h3 := L.neg_sq_div_two_le_mu hUb.measure_lt_top.ne p
      have h4 : euclideanSq (p + h) ≤ (euclideanNorm p + s) ^ 2 := by
        rw [← euclideanNorm_sq_lip]
        exact pow_le_pow_left₀ (euclideanNorm_nonneg_lip _) hph 2
      nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ Λ / 2),
        mul_le_mul_of_nonneg_left hph hK]
  rcases (add_nonneg hK hp0).eq_or_lt with ht | ht
  · have hK0 : K = 0 := by linarith
    have hp00 : euclideanNorm p = 0 := by linarith
    rw [← ht, mul_zero]
    by_contra hpos
    have hpos : 0 < N := lt_of_not_ge fun h => hpos (by linarith [h.antisymm hN0])
    have := key (N / Λ) (by positivity)
    rw [hK0, hp00] at this
    have e : N / Λ * N ≤ Λ / 2 * (N / Λ) ^ 2 := by simpa using this
    rw [div_pow, mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
      (by positivity)] at e
    nlinarith [mul_pos hpos hpos, mul_pos (mul_pos hpos hpos) (by linarith : (0 : ℝ) < Λ)]
  · have := key _ ht
    have hKt : K ≤ K + euclideanNorm p := by linarith
    have hpt : euclideanNorm p ≤ K + euclideanNorm p := by linarith
    have e1 : (euclideanNorm p + (K + euclideanNorm p)) ^ 2 ≤ 4 * (K + euclideanNorm p) ^ 2 := by
      nlinarith
    have e2 : K * (euclideanNorm p + (K + euclideanNorm p)) ≤ 2 * (K + euclideanNorm p) ^ 2 := by
      nlinarith
    have e3 : K ^ 2 ≤ (K + euclideanNorm p) ^ 2 := by nlinarith
    refine le_of_mul_le_mul_left ?_ ht
    nlinarith [mul_le_mul_of_nonneg_left e1 (by linarith : 0 ≤ Λ / 2)]

/-- **Lipschitz bound for `μ(U, ·)`**:
`|μ(U, p') - μ(U, p)| ≤ (2Λ + 3)(K + |p| + |p'|) |p' - p|`. -/
theorem abs_mu_sub_mu_le [NeZero d] (L : Lagrangian d Λ K) (hK : 0 ≤ K)
    {U : Set (Vec d)} (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (p p' : Vec d) :
    |L.mu U p' - L.mu U p| ≤
      (2 * Λ + 3) * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) := by
  have hΛ : 1 ≤ Λ := L.one_le_of_pos (NeZero.pos d)
  have ha := L.euclideanNorm_gradient_mu_le hK hUb hU0 p
  have hb := L.euclideanNorm_gradient_mu_le hK hUb hU0 p'
  have n1 := euclideanNorm_nonneg_lip p
  have n2 := euclideanNorm_nonneg_lip p'
  have c : 0 ≤ 2 * Λ + 3 := by linarith
  refine abs_sub_le_of_first_order (L.mu_add_dot_gradient_le hK hUb hU0) p p'
    (M := (2 * Λ + 3) * (K + euclideanNorm p + euclideanNorm p')) ?_ ?_
  · refine ha.trans (mul_le_mul_of_nonneg_left (by linarith) c)
  · refine hb.trans (mul_le_mul_of_nonneg_left (by linarith) c)

/-- The gradient of `μ*(U, ·)` at `q` has norm at most `2 (K + |q|)`. -/
private lemma euclideanNorm_gradient_muStar_le (L : Lagrangian d Λ K) (hK : 0 < K)
    {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U)
    (hne : U.Nonempty) (q : Vec d) :
    euclideanNorm (gradient (L.muStar U) q) ≤ 2 * (K + euclideanNorm q) := by
  have h := L.euclideanSq_gradient_muStar_le hK hUo hUb hUc hne q
  have hq := euclideanNorm_nonneg_lip q
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  nlinarith

/-- **Lipschitz bound for `μ*(U, ·)`**:
`|μ*(U, q') - μ*(U, q)| ≤ 2 (K + |q| + |q'|) |q' - q|`. -/
theorem abs_muStar_sub_muStar_le (L : Lagrangian d Λ K) (hK : 0 < K)
    {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U)
    (hne : U.Nonempty) (q q' : Vec d) :
    |L.muStar U q' - L.muStar U q| ≤
      2 * (K + euclideanNorm q + euclideanNorm q') * euclideanNorm (q' - q) := by
  have hf : ∀ a b : Vec d, L.muStar U a + dot (gradient (L.muStar U) a) (b - a) ≤
      L.muStar U b := fun a b => by
    obtain ⟨u, g, hu⟩ := L.exists_isMaximizer hUo hUb hUc hne a
    have h := (hu.muStar_sub_sub_dot_bounds hUo hUb hUc hne b).1
    rw [hu.gradient_muStar hUo hUb hUc hne]
    have : 0 ≤ 1 / (2 * Λ ^ 2) * euclideanSq (b - a) :=
      mul_nonneg (by positivity) (euclideanSq_nonneg_lip _)
    rw [dot_comm_lip (fun i => ⨍ x in U, g x i ∂volume)]
    linarith
  have ha := euclideanNorm_gradient_muStar_le L hK hUo hUb hUc hne q
  have hb := euclideanNorm_gradient_muStar_le L hK hUo hUb hUc hne q'
  have n1 := euclideanNorm_nonneg_lip q
  have n2 := euclideanNorm_nonneg_lip q'
  exact abs_sub_le_of_first_order hf q q' (M := 2 * (K + euclideanNorm q + euclideanNorm q'))
    (by linarith) (by linarith)

end Lagrangian

section Effective

variable {P : Measure (Lagrangian d Λ K)}

/-- **Lipschitz bound for `L̄`**: `|L̄(p') - L̄(p)| ≤ 2Λ² (K + |p| + |p'|) |p' - p|`. -/
theorem abs_effLagrangian_sub_le [NeZero d] (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P)
    (p p' : Vec d) :
    |effLagrangian P p' - effLagrangian P p| ≤
      2 * Λ ^ 2 * (K + euclideanNorm p + euclideanNorm p') * euclideanNorm (p' - p) := by
  have hf : ∀ a b : Vec d, effLagrangian P a + dot (gradient (effLagrangian P) a) (b - a) ≤
      effLagrangian P b := fun a b => by
    have h := (effLagrangian_quadratic_bounds hK hP a b).1
    have h0 := euclideanSq_nonneg_lip (b - a)
    rw [dot_comm_lip (gradient (effLagrangian P) a)]
    linarith
  have ha := euclideanNorm_gradient_effLagrangian_le hK hP p
  have hb := euclideanNorm_gradient_effLagrangian_le hK hP p'
  have n1 := euclideanNorm_nonneg_lip p
  have n2 := euclideanNorm_nonneg_lip p'
  have hΛ : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  refine abs_sub_le_of_first_order hf p p' (M := 2 * Λ ^ 2 * (K + euclideanNorm p +
    euclideanNorm p')) ?_ ?_
  · refine ha.trans ?_
    nlinarith [mul_nonneg hΛ n2, mul_nonneg hΛ (sub_nonneg.2 hK)]
  · refine hb.trans ?_
    nlinarith [mul_nonneg hΛ n1, mul_nonneg hΛ (sub_nonneg.2 hK)]

/-- **Lipschitz bound for `L̄*`**:
`|L̄*(q') - L̄*(q)| ≤ (2 + 4Λ²)(K + |q| + |q'|) |q' - q|`. -/
theorem abs_effLagrangianDual_sub_le [NeZero d] (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P)
    (q q' : Vec d) :
    |effLagrangianDual P q' - effLagrangianDual P q| ≤
      (2 + 4 * Λ ^ 2) * (K + euclideanNorm q + euclideanNorm q') * euclideanNorm (q' - q) := by
  choose g hg hgn using exists_gradient_effLagrangian_eq hK hP (P := P)
  have hf : ∀ a b : Vec d, effLagrangianDual P a + dot (g a) (b - a) ≤ effLagrangianDual P b :=
    fun a b => by
    have h1 := effLagrangianDual_gradient_effLagrangian hK hP (g a)
    have h2 := dot_sub_effLagrangian_le_effLagrangianDual hK hP (g a) b
    rw [hg a] at h1
    rw [dot_sub_right_lip]
    linarith
  have n1 := euclideanNorm_nonneg_lip q
  have n2 := euclideanNorm_nonneg_lip q'
  have hΛ : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  refine abs_sub_le_of_first_order hf q q' (M := (2 + 4 * Λ ^ 2) * (K + euclideanNorm q +
    euclideanNorm q')) ?_ ?_
  · refine (hgn q).trans ?_
    nlinarith [mul_nonneg hΛ n2, mul_nonneg hΛ (sub_nonneg.2 hK), mul_nonneg hΛ n1]
  · refine (hgn q').trans ?_
    nlinarith [mul_nonneg hΛ n1, mul_nonneg hΛ (sub_nonneg.2 hK), mul_nonneg hΛ n2]

end Effective

end QSH
