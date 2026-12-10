import QuantitativeStochasticHomogenization.Ch07.Sec02.MollifiedDefining

/-!
# The push-in of the boundary in an annulus

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 7.15, the choice of the `C^{1,γ}` domain `Ũ` (AKM.txt 18117–18124). Filled gap
(AKM.txt 18117–18124), step 2.3 of the construction of `Ũ`. In the annulus
`25/32 ≤ |x| ≤ 13/16` the boundary is moved from `∂U = {ρ = 0}` to the smooth level set
`{ρ_ε = -s}`:

`G = ρ + χ (ρ_ε - ρ + s)`,

where `χ` is a smooth radial cutoff, `0` on `|x| ≤ 25/32` and `1` on `|x| ≥ 13/16` (`cutoff`, built
from `Real.smoothTransition` and the polynomial `|x|²`).

Results, for `P : PushInData U γ` (`exists_pushInData`):
* `G` is `C¹`, and `C^{1,γ}` near every point (`PushInData.contDiff_G`,
  `PushInData.exists_isCkAlphaOn_G`);
* (e) `G < 0` where `ρ ≤ -δ₁` (`G_neg_of_rho_le`), so `{G = 0} ∩ U ∩ B̄_1` lies in the collar;
* (f) `G < 0` implies `x ∈ U`, everywhere (`mem_of_G_neg`). `ρ < 0` already implies `x ∈ U`
  (`DefiningData.mem_of_rho_neg`);
* (g) on `{G = 0} ∩ Ū ∩ B̄_1` the point lies in the collar `V` and `|∇G| > 1/4`
  (`mem_V_of_G_eq_zero`, `quarter_lt_gradient_G`). Only `Ū ∩ B̄_1` is used later;
* (h) `G = ρ` on `|x| ≤ 25/32` and `G = ρ_ε + s` on `|x| ≥ 13/16` (`G_eq_rho`, `G_eq_add`). The set
  `S = {ρ_ε = -s} ∩ {13/16 ≤ |x| ≤ 7/8} ∩ Ū` is compact and null, lies in `U ∩ V`, and
  `|∇ρ_ε| > 1/2 - τ` on it (`isCompact_S`, `volume_S`, `S_subset_U`, `S_subset_V`,
  `lt_gradient_ρε_of_mem_S`).

Constants. The route takes a cutoff with `0 ≤ ζ' ≤ 64` and `δ₁ ≤ 1/136`. Here a bound `A` on
`|∇χ|` over `B̄_1` comes from compactness. `τ` is then chosen with `τ ≤ δ₁/8` and
`τ (8 (1 + 4A)) ≤ 1`, and `s ∈ (2τ, 3τ)`. These give the three inequalities used:
`s - τ > 0`, `s + τ < δ₁` and `τ + A (s + τ) < 1/4`.

Balls are Euclidean (`euclideanNorm`). `Metric.ball` on `Vec d` (a sup-norm cube) appears only as an
auxiliary convex neighborhood in `exists_isCkAlphaOn_pushIn`.
-/

open Set Filter MeasureTheory
open scoped NNReal Topology

noncomputable section

namespace QSH

namespace PushIn

variable {d : ℕ}

/-! ## Euclidean facts -/

theorem euclidean_sq_nonneg (a : Vec d) : 0 ≤ euclideanSq a := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg (a k)

theorem euclidean_norm_nonneg (a : Vec d) : 0 ≤ euclideanNorm a := Real.sqrt_nonneg _

theorem euclideanSq_eq_sq (x : Vec d) : euclideanSq x = euclideanNorm x ^ 2 :=
  (Real.sq_sqrt (euclidean_sq_nonneg x)).symm

/-- The triangle inequality for the Euclidean norm. -/
theorem euclidean_triangle (a b : Vec d) :
    euclideanNorm (a + b) ≤ euclideanNorm a + euclideanNorm b := by
  have hsq : euclideanSq (a + b) = euclideanSq a + 2 * dot a b + euclideanSq b := by
    show ∑ k, (a + b) k * (a + b) k = ∑ k, a k * a k + 2 * ∑ k, a k * b k + ∑ k, b k * b k
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [Pi.add_apply]; ring
  have hd : dot a b ≤ euclideanNorm a * euclideanNorm b :=
    (le_abs_self _).trans (DefiningFunction.abs_dot_le a b)
  have hA : euclideanNorm a ^ 2 = euclideanSq a := (euclideanSq_eq_sq a).symm
  have hB : euclideanNorm b ^ 2 = euclideanSq b := (euclideanSq_eq_sq b).symm
  have hle : euclideanSq (a + b) ≤ (euclideanNorm a + euclideanNorm b) ^ 2 := by
    nlinarith
  calc euclideanNorm (a + b) = Real.sqrt (euclideanSq (a + b)) := rfl
    _ ≤ Real.sqrt ((euclideanNorm a + euclideanNorm b) ^ 2) := Real.sqrt_le_sqrt hle
    _ = euclideanNorm a + euclideanNorm b :=
        Real.sqrt_sq (add_nonneg (euclidean_norm_nonneg a) (euclidean_norm_nonneg b))

theorem euclidean_norm_neg (a : Vec d) : euclideanNorm (-a) = euclideanNorm a := by
  have h := DefiningFunction.euclideanNorm_smul (-1) a
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h

/-- `|b| ≤ |a| + |a - b|`. -/
theorem euclidean_reverse_triangle (a b : Vec d) :
    euclideanNorm b ≤ euclideanNorm a + euclideanNorm (a - b) := by
  have h := euclidean_triangle a (b - a)
  have hb : a + (b - a) = b := by abel
  rw [hb] at h
  have hn : euclideanNorm (b - a) = euclideanNorm (a - b) := by
    rw [← neg_sub, euclidean_norm_neg]
  linarith

/-- The closed Euclidean ball `B̄_R` centered at the origin. -/
def closedOriginBall (d : ℕ) (R : ℝ) : Set (Vec d) := {x | euclideanNorm x ≤ R}

theorem isCompact_closedOriginBall (R : ℝ) : IsCompact (closedOriginBall d R) :=
  (isCompact_closedBall (0 : Vec d) R).of_isClosed_subset
    (isClosed_le C1GammaBall.continuous_euclideanNorm continuous_const) fun x hx => by
      have hx' : euclideanNorm x ≤ R := hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (C1GammaBall.norm_le_euclideanNorm x).trans hx'

theorem contDiff_one_of_smooth {f : Vec d → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ 1 f := by
  simpa using contDiff_infty.1 h 1

theorem contDiff_two_of_smooth {f : Vec d → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) f) : ContDiff ℝ 2 f := by
  simpa using contDiff_infty.1 h 2

theorem continuous_gradient {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous fun y => gradient f y :=
  continuous_pi fun k => (show Continuous fun y => fderiv ℝ f y (unitVector k) from
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const)

/-! ## The cutoff `χ` -/

theorem contDiff_euclideanSq : ContDiff ℝ (⊤ : ℕ∞) fun x : Vec d => euclideanSq x := by
  have hk : ∀ k : Fin d, ContDiff ℝ (⊤ : ℕ∞) fun x : Vec d => x k := fun k =>
    contDiff_pi.1 contDiff_id k
  show ContDiff ℝ (⊤ : ℕ∞) fun x : Vec d => ∑ k, x k * x k
  exact ContDiff.sum fun k _ => (hk k).mul (hk k)

/-- The radial cutoff `χ`: `0` on `|x| ≤ 25/32`, `1` on `|x| ≥ 13/16`, smooth. -/
def cutoff (x : Vec d) : ℝ :=
  Real.smoothTransition ((euclideanSq x - 625 / 1024) * (1024 / 51))

theorem contDiff_cutoff : ContDiff ℝ (⊤ : ℕ∞) (cutoff (d := d)) := by
  unfold cutoff
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_euclideanSq.sub contDiff_const).mul contDiff_const)

theorem cutoff_nonneg (x : Vec d) : 0 ≤ cutoff x := Real.smoothTransition.nonneg _

theorem cutoff_le_one (x : Vec d) : cutoff x ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_eq_zero {x : Vec d} (hx : euclideanNorm x ≤ 25 / 32) : cutoff x = 0 := by
  unfold cutoff
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [euclideanSq_eq_sq]
  nlinarith [euclidean_norm_nonneg x]

theorem cutoff_eq_one {x : Vec d} (hx : 13 / 16 ≤ euclideanNorm x) : cutoff x = 1 := by
  unfold cutoff
  refine Real.smoothTransition.one_of_one_le ?_
  rw [euclideanSq_eq_sq]
  nlinarith [euclidean_norm_nonneg x]

theorem contDiff_two_one_sub_cutoff : ContDiff ℝ 2 fun x : Vec d => 1 - cutoff x :=
  contDiff_const.sub (contDiff_two_of_smooth contDiff_cutoff)

theorem hasCompactSupport_one_sub_cutoff : HasCompactSupport fun x : Vec d => 1 - cutoff x :=
  HasCompactSupport.intro (isCompact_closedOriginBall (13 / 16)) fun x hx => by
    have hx' : ¬ euclideanNorm x ≤ 13 / 16 := hx
    rw [cutoff_eq_one (not_le.1 hx').le, sub_self]

/-- A bound `A` for `|∇χ|` on `B̄_1`, by compactness. -/
theorem exists_gradient_cutoff_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : Vec d, euclideanNorm x ≤ 1 →
    euclideanNorm (gradient cutoff x) ≤ A := by
  obtain ⟨C, hC⟩ := (isCompact_closedOriginBall (d := d) 1).exists_bound_of_continuousOn
    (C1GammaBall.continuous_euclideanNorm.comp
      (continuous_gradient (contDiff_one_of_smooth contDiff_cutoff))).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  have h := hC x hx
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self (euclideanNorm (gradient cutoff x))).trans (h.trans (le_max_left _ _))

/-! ## Smooth functions are locally `C^{1,γ}` -/

/-- A `C²` function is `C^{1,γ}` near every point (`γ ≤ 1`): it agrees on `B_1(y)` with its
product with a bump function, which has compact support. -/
theorem exists_isCkAlphaOn_of_contDiff_two {γ : ℝ≥0} (hγ : γ ≤ 1) {f : Vec d → ℝ}
    (hf : ContDiff ℝ 2 f) (y : Vec d) :
    ∃ V : Set (Vec d), IsOpen V ∧ y ∈ V ∧ IsCkAlphaOn 1 γ f V := by
  let φ : ContDiffBump y := ⟨1, 2, one_pos, one_lt_two⟩
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := φ.contDiff
  have hφ : ContDiff ℝ 2 fun x => φ x * f x := (contDiff_two_of_smooth hφs).mul hf
  have hφc : HasCompactSupport (⇑φ * f) := φ.hasCompactSupport.mul_right
  have hV := HolderCalculus.isCkAlphaOn_one_of_contDiff_two (s := ball y 1)
    (Metric.isBounded_ball.subset (C1GammaBall.ball_subset_metricBall y 1)) hγ hφ hφc
  refine ⟨ball y 1, C1GammaBall.isOpen_ball y 1, C1GammaBall.mem_ball_self y one_pos,
    DefiningFunction.isCkAlphaOn_one_congr (C1GammaBall.isOpen_ball y 1) (fun x hx => ?_) hV⟩
  have h1 : φ x = 1 := φ.one_of_mem_closedBall (by
    show x ∈ Metric.closedBall y 1
    exact Metric.ball_subset_closedBall (C1GammaBall.ball_subset_metricBall y 1 hx))
  show f x = φ x * f x
  rw [h1, one_mul]

/-! ## The push-in function -/

/-- `G = ρ + χ (ρ_ε - ρ + s)`. -/
def pushIn (ρ ρε : Vec d → ℝ) (s : ℝ) (x : Vec d) : ℝ :=
  ρ x + cutoff x * (ρε x - ρ x + s)

/-- `∇G = ∇ρ + χ (∇ρ_ε - ∇ρ) + (ρ_ε - ρ + s) ∇χ`. -/
theorem gradient_pushIn {ρ ρε : Vec d → ℝ} {s : ℝ} (hρ : Differentiable ℝ ρ)
    (hρε : Differentiable ℝ ρε) (x : Vec d) :
    gradient (pushIn ρ ρε s) x = gradient ρ x + cutoff x • (gradient ρε x - gradient ρ x) +
      (ρε x - ρ x + s) • gradient cutoff x := by
  have hχ : Differentiable ℝ (cutoff (d := d)) :=
    (contDiff_one_of_smooth contDiff_cutoff).differentiable one_ne_zero
  have hd : HasFDerivAt (pushIn ρ ρε s) (fderiv ℝ ρ x +
      (cutoff x • (fderiv ℝ ρε x - fderiv ℝ ρ x) + (ρε x - ρ x + s) • fderiv ℝ cutoff x)) x :=
    (hρ x).hasFDerivAt.add ((hχ x).hasFDerivAt.mul
      (((hρε x).hasFDerivAt.sub (hρ x).hasFDerivAt).add_const s))
  ext k
  show fderiv ℝ (pushIn ρ ρε s) x (unitVector k) = fderiv ℝ ρ x (unitVector k) +
    cutoff x * (fderiv ℝ ρε x (unitVector k) - fderiv ℝ ρ x (unitVector k)) +
    (ρε x - ρ x + s) * fderiv ℝ cutoff x (unitVector k)
  rw [hd.fderiv]
  show fderiv ℝ ρ x (unitVector k) +
    (cutoff x * (fderiv ℝ ρε x (unitVector k) - fderiv ℝ ρ x (unitVector k)) +
      (ρε x - ρ x + s) * fderiv ℝ cutoff x (unitVector k)) = _
  ring

/-- `G` is `C^{1,γ}` near every point when `ρ` is and `ρ_ε` is `C²`. Write
`G = (ρ_ε + s) - (1 - χ)(ρ_ε - ρ + s)`, where `1 - χ` is smooth with compact support. -/
theorem exists_isCkAlphaOn_pushIn {γ : ℝ≥0} (hγ : γ ≤ 1) {ρ ρε : Vec d → ℝ} {s : ℝ}
    (hρ : ∀ y, ∃ V : Set (Vec d), IsOpen V ∧ y ∈ V ∧ IsCkAlphaOn 1 γ ρ V)
    (hρε : ContDiff ℝ 2 ρε) (y : Vec d) :
    ∃ V : Set (Vec d), IsOpen V ∧ y ∈ V ∧ IsCkAlphaOn 1 γ (pushIn ρ ρε s) V := by
  obtain ⟨V₁, hV₁o, hyV₁, hV₁⟩ := hρ y
  obtain ⟨V₂, hV₂o, hyV₂, hV₂⟩ := exists_isCkAlphaOn_of_contDiff_two hγ hρε y
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hV₁o.inter hV₂o) y ⟨hyV₁, hyV₂⟩
  have hWo : IsOpen (Metric.ball y ε) := Metric.isOpen_ball
  have h1 : IsCkAlphaOn 1 γ ρ (Metric.ball y ε) :=
    HolderCalculus.isCkAlphaOn_mono hV₁ (hεV.trans inter_subset_left)
  have h2 : IsCkAlphaOn 1 γ ρε (Metric.ball y ε) :=
    HolderCalculus.isCkAlphaOn_mono hV₂ (hεV.trans inter_subset_right)
  have hh : IsCkAlphaOn 1 γ (fun x => ρε x - ρ x + s) (Metric.ball y ε) :=
    HolderCalculus.isCkAlphaOn_one_add hWo (HolderCalculus.isCkAlphaOn_one_sub hWo h2 h1)
      (HolderCalculus.isCkAlphaOn_one_const s)
  have hhα := HolderCalculus.exists_holderOnWith_of_isCkAlphaOn_one hWo (convex_ball y ε)
    Metric.isBounded_ball hγ hh
  have hω := HolderCalculus.isCkAlphaOn_one_mul_of_contDiff_two hWo Metric.isBounded_ball hγ
    contDiff_two_one_sub_cutoff hasCompactSupport_one_sub_cutoff hh hhα
  have hρεs : IsCkAlphaOn 1 γ (fun x => ρε x + s) (Metric.ball y ε) :=
    HolderCalculus.isCkAlphaOn_one_add hWo h2 (HolderCalculus.isCkAlphaOn_one_const s)
  refine ⟨Metric.ball y ε, hWo, Metric.mem_ball_self hε, ?_⟩
  refine DefiningFunction.isCkAlphaOn_one_congr hWo
    (f' := fun x => (ρε x + s) - (1 - cutoff x) * (ρε x - ρ x + s)) (fun x _ => ?_)
    (HolderCalculus.isCkAlphaOn_one_sub hWo hρεs hω)
  show ρ x + cutoff x * (ρε x - ρ x + s) = (ρε x + s) - (1 - cutoff x) * (ρε x - ρ x + s)
  ring

end PushIn

namespace DefiningFunction.DefiningData

open PushIn

variable {d : ℕ} {U : Set (Vec d)} {γ : ℝ≥0} {D : DefiningData U γ}

/-- **`ρ < 0` implies `x ∈ U`, everywhere** (not only on `O`): a negative term is either `-ζ₀`
(supported in `U`) or `ζ_j ρ_j` with `ρ_j < 0` in the chart ball `j`. -/
theorem mem_of_rho_neg {y : Vec d} (h : D.rho y < 0) : y ∈ U := by
  by_cases h0 : D.ζ₀ y = 0
  · have hs : ∑ j, D.ζ j y * chartDefining (D.Q j) (D.i j) (D.g j) y <
        ∑ _j : Fin D.J, (0 : ℝ) := by
      rw [Finset.sum_const_zero]
      unfold DefiningData.rho at h
      rw [h0, sub_zero] at h
      exact h
    obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt hs
    have hne : D.ζ j y ≠ 0 := fun hz => by
      rw [hz, zero_mul] at hj
      exact lt_irrefl _ hj
    have hneg : chartDefining (D.Q j) (D.i j) (D.g j) y < 0 := by
      by_contra hc
      push Not at hc
      nlinarith [D.nonneg j y]
    exact (chartDefining_neg_iff (D.chart j) (mem_ball_of_ne_zero hne)).1 hneg
  · exact D.support₀ (subset_tsupport _ h0)

end DefiningFunction.DefiningData

namespace PushIn

open DefiningFunction

variable {d : ℕ}

/-- **The data of the push-in** (step 2.3): the defining function `D`, its collar `V` and `δ₁`
(for `B = B̄_1`), a bound `A` for `|∇χ|` on `B̄_1`, the mollified `ρ_ε` at distance `τ` in `C¹`,
and the level `s` with `|{ρ_ε = -s}| = 0`. -/
structure PushInData (U : Set (Vec d)) (γ : ℝ≥0) where
  D : DefiningData U γ
  V : Set (Vec d)
  δ₁ : ℝ
  τ : ℝ
  s : ℝ
  A : ℝ
  ρε : Vec d → ℝ
  isOpen_U : IsOpen U
  le_one : γ ≤ 1
  subset_O : closedOriginBall d 1 ∩ closure U ⊆ D.O
  isOpen_V : IsOpen V
  frontier_subset_V : closedOriginBall d 1 ∩ frontier U ⊆ V
  isCompact_closure_V : IsCompact (closure V)
  closure_V_subset : closure V ⊆ D.O
  gradient_rho_V : ∀ y ∈ closure V, 1 / 2 < euclideanNorm (gradient D.rho y)
  rho_le : ∀ y ∈ closedOriginBall d 1 ∩ U, y ∉ V → D.rho y ≤ -δ₁
  δ₁_pos : 0 < δ₁
  τ_pos : 0 < τ
  two_τ_lt_s : 2 * τ < s
  s_add_τ_lt : s + τ < δ₁
  A_nonneg : 0 ≤ A
  gradient_cutoff_le : ∀ x : Vec d, euclideanNorm x ≤ 1 → euclideanNorm (gradient cutoff x) ≤ A
  small : τ + A * (s + τ) < 1 / 4
  smooth : ContDiff ℝ (⊤ : ℕ∞) ρε
  abs_sub_le : ∀ x, |ρε x - D.rho x| ≤ τ
  gradient_sub_le : ∀ x, euclideanNorm (gradient ρε x - gradient D.rho x) ≤ τ
  null : volume {x | ρε x = -s} = 0

/-- **Existence of the push-in data** for a `C^{1,γ}` domain, `γ ≤ 1`. -/
theorem exists_pushInData {U : Set (Vec d)} {γ : ℝ≥0} (hU : IsCkAlphaDomain 1 γ U)
    (hγ : γ ≤ 1) : Nonempty (PushInData U γ) := by
  have hUo : IsOpen U := hU.1
  have hB := isCompact_closedOriginBall (d := d) 1
  obtain ⟨D, hBO, -⟩ := exists_definingData hU hB
  obtain ⟨V, hVo, hKV, hVc, hVO, hVg, δ₁, hδ₁, hδ⟩ := D.exists_collar hUo hγ hB hBO
  obtain ⟨A, hA0, hA⟩ := exists_gradient_cutoff_le (d := d)
  obtain ⟨τ, hτ, hτ1, hτ2⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ δ₁ / 8 ∧ τ * (8 * (1 + 4 * A)) ≤ 1 :=
    ⟨min (δ₁ / 8) (1 / (8 * (1 + 4 * A))), lt_min (by linarith) (div_pos one_pos (by linarith)),
      min_le_left _ _, by
        have h := min_le_right (δ₁ / 8) (1 / (8 * (1 + 4 * A)))
        rwa [le_div_iff₀ (by linarith)] at h⟩
  obtain ⟨ρε, hsm, h1, h2, hlev⟩ := MollifiedDefining.exists_mollified_rho D hγ hτ
  obtain ⟨s, ⟨hs1, hs2⟩, hnull⟩ := hlev (2 * τ) (3 * τ) (by linarith)
  have hAs : A * (s + τ) ≤ A * (4 * τ) := mul_le_mul_of_nonneg_left (by linarith) hA0
  have hsτ : s + τ < δ₁ := by linarith
  have hsmall : τ + A * (s + τ) < 1 / 4 := by nlinarith
  exact ⟨⟨D, V, δ₁, τ, s, A, ρε, hUo, hγ, hBO, hVo, hKV, hVc, hVO, hVg, hδ, hδ₁, hτ, hs1, hsτ,
    hA0, hA, hsmall, hsm, h1, h2, hnull⟩⟩

namespace PushInData

variable {U : Set (Vec d)} {γ : ℝ≥0} (P : PushInData U γ)

/-- The push-in function `G = ρ + χ (ρ_ε - ρ + s)`. -/
def G : Vec d → ℝ := pushIn P.D.rho P.ρε P.s

/-- The compact piece `S = {ρ_ε = -s} ∩ {13/16 ≤ |x| ≤ 7/8} ∩ Ū` of the smooth level set. -/
def S : Set (Vec d) :=
  {x | P.ρε x = -P.s} ∩ {x | 13 / 16 ≤ euclideanNorm x} ∩ {x | euclideanNorm x ≤ 7 / 8} ∩
    closure U

theorem G_apply (x : Vec d) : P.G x = P.D.rho x + cutoff x * (P.ρε x - P.D.rho x + P.s) := rfl

theorem contDiff_rho : ContDiff ℝ 1 P.D.rho := P.D.contDiff_rho P.le_one

/-- `G` is `C¹`. -/
theorem contDiff_G : ContDiff ℝ 1 P.G := by
  show ContDiff ℝ 1 fun x => P.D.rho x + cutoff x * (P.ρε x - P.D.rho x + P.s)
  exact P.contDiff_rho.add ((contDiff_one_of_smooth contDiff_cutoff).mul
    (((contDiff_one_of_smooth P.smooth).sub P.contDiff_rho).add contDiff_const))

/-- `G` is `C^{1,γ}` near every point. -/
theorem exists_isCkAlphaOn_G (y : Vec d) :
    ∃ W : Set (Vec d), IsOpen W ∧ y ∈ W ∧ IsCkAlphaOn 1 γ P.G W :=
  exists_isCkAlphaOn_pushIn P.le_one (P.D.exists_isCkAlphaOn P.le_one)
    (contDiff_two_of_smooth P.smooth) y

/-- The term `h = ρ_ε - ρ + s` lies in `[s - τ, s + τ]`, and `s - τ > 0`. -/
theorem h_bounds (x : Vec d) :
    0 ≤ P.ρε x - P.D.rho x + P.s ∧ P.ρε x - P.D.rho x + P.s ≤ P.s + P.τ := by
  obtain ⟨h1, h2⟩ := abs_le.1 (P.abs_sub_le x)
  have := P.two_τ_lt_s
  have := P.τ_pos
  constructor <;> linarith

/-- **(e)** `G < 0` where `ρ ≤ -δ₁`. -/
theorem G_neg_of_rho_le {x : Vec d} (hx : P.D.rho x ≤ -P.δ₁) : P.G x < 0 := by
  obtain ⟨hh0, hh1⟩ := P.h_bounds x
  have hm := mul_le_mul_of_nonneg_right (cutoff_le_one x) hh0
  rw [G_apply]
  linarith [P.s_add_τ_lt]

/-- **(f)** `G < 0` implies `ρ < 0`. -/
theorem rho_neg_of_G_neg {x : Vec d} (hx : P.G x < 0) : P.D.rho x < 0 := by
  by_contra hρ
  push Not at hρ
  obtain ⟨h1, h2⟩ := abs_le.1 (P.abs_sub_le x)
  have := P.two_τ_lt_s
  have := P.τ_pos
  have hm1 := mul_nonneg (sub_nonneg.2 (cutoff_le_one x)) hρ
  have hm2 := mul_nonneg (cutoff_nonneg x) (show 0 ≤ P.ρε x + P.s by linarith)
  rw [G_apply] at hx
  nlinarith

/-- **(f)** `{G < 0} ⊆ U`. -/
theorem mem_of_G_neg {x : Vec d} (hx : P.G x < 0) : x ∈ U :=
  DefiningData.mem_of_rho_neg (P.rho_neg_of_G_neg hx)

/-- On `{G = 0}` we have `-(s + τ) ≤ ρ ≤ 0`. -/
theorem rho_bounds_of_G_eq_zero {x : Vec d} (hG : P.G x = 0) :
    -(P.s + P.τ) ≤ P.D.rho x ∧ P.D.rho x ≤ 0 := by
  obtain ⟨hh0, hh1⟩ := P.h_bounds x
  have hm1 := mul_le_mul_of_nonneg_right (cutoff_le_one x) hh0
  have hm2 := mul_nonneg (cutoff_nonneg x) hh0
  rw [G_apply] at hG
  constructor <;> nlinarith

/-- **(g), first half.** A zero of `G` in `Ū ∩ B̄_1` lies in the collar `V`. -/
theorem mem_V_of_G_eq_zero {x : Vec d} (hxU : x ∈ closure U) (hx1 : euclideanNorm x ≤ 1)
    (hG : P.G x = 0) : x ∈ P.V := by
  obtain ⟨hlow, -⟩ := P.rho_bounds_of_G_eq_zero hG
  by_cases hU : x ∈ U
  · by_contra hV
    have := P.rho_le x ⟨hx1, hU⟩ hV
    linarith [P.s_add_τ_lt]
  · exact P.frontier_subset_V ⟨hx1, by rw [P.isOpen_U.frontier_eq]; exact ⟨hxU, hU⟩⟩

/-- `|∇G - ∇ρ| ≤ τ + A (s + τ)` on `B̄_1`. -/
theorem euclideanNorm_gradient_G_sub_le {x : Vec d} (hx1 : euclideanNorm x ≤ 1) :
    euclideanNorm (gradient P.G x - gradient P.D.rho x) ≤ P.τ + P.A * (P.s + P.τ) := by
  have hρd : Differentiable ℝ P.D.rho := P.contDiff_rho.differentiable one_ne_zero
  have hεd : Differentiable ℝ P.ρε :=
    (contDiff_one_of_smooth P.smooth).differentiable one_ne_zero
  have heq : gradient P.G x - gradient P.D.rho x =
      cutoff x • (gradient P.ρε x - gradient P.D.rho x) +
        (P.ρε x - P.D.rho x + P.s) • gradient cutoff x := by
    rw [show P.G = pushIn P.D.rho P.ρε P.s from rfl, gradient_pushIn hρd hεd x]
    abel
  obtain ⟨hh0, hh1⟩ := P.h_bounds x
  rw [heq]
  refine (euclidean_triangle _ _).trans ?_
  rw [DefiningFunction.euclideanNorm_smul, DefiningFunction.euclideanNorm_smul,
    abs_of_nonneg (cutoff_nonneg x), abs_of_nonneg hh0]
  have h1 := mul_le_mul (cutoff_le_one x) (P.gradient_sub_le x) (euclidean_norm_nonneg _)
    zero_le_one
  have h2 := mul_le_mul hh1 (P.gradient_cutoff_le x hx1) (euclidean_norm_nonneg _)
    (by linarith [P.τ_pos, P.two_τ_lt_s])
  linarith

/-- **(g)** `|∇G| > 1/4` on `{G = 0} ∩ Ū ∩ B̄_1`. -/
theorem quarter_lt_gradient_G {x : Vec d} (hxU : x ∈ closure U) (hx1 : euclideanNorm x ≤ 1)
    (hG : P.G x = 0) : 1 / 4 < euclideanNorm (gradient P.G x) := by
  have hρ := P.gradient_rho_V x (subset_closure (P.mem_V_of_G_eq_zero hxU hx1 hG))
  have hdiff := P.euclideanNorm_gradient_G_sub_le hx1
  have := euclidean_reverse_triangle (gradient P.G x) (gradient P.D.rho x)
  linarith [P.small]

/-- **(h)** `G = ρ` on `|x| ≤ 25/32`. -/
theorem G_eq_rho {x : Vec d} (hx : euclideanNorm x ≤ 25 / 32) : P.G x = P.D.rho x := by
  rw [G_apply, cutoff_eq_zero hx, zero_mul, add_zero]

/-- **(h)** `G = ρ_ε + s` on `|x| ≥ 13/16`. -/
theorem G_eq_add {x : Vec d} (hx : 13 / 16 ≤ euclideanNorm x) : P.G x = P.ρε x + P.s := by
  rw [G_apply, cutoff_eq_one hx]
  ring

/-- **(h)** `S` is compact. -/
theorem isCompact_S : IsCompact P.S :=
  (isCompact_closedOriginBall (7 / 8)).of_isClosed_subset
    ((((isClosed_eq P.smooth.continuous continuous_const).inter
      (isClosed_le continuous_const C1GammaBall.continuous_euclideanNorm)).inter
        (isClosed_le C1GammaBall.continuous_euclideanNorm continuous_const)).inter
          isClosed_closure)
    fun _ hx => hx.1.2

/-- **(h)** `S` is Lebesgue-null. -/
theorem volume_S : volume P.S = 0 :=
  measure_mono_null (fun _ hx => hx.1.1.1) P.null

/-- **(h)** `S ⊆ U`: there `ρ ≤ ρ_ε + τ = τ - s < 0`. -/
theorem S_subset_U : P.S ⊆ U := fun x hx => by
  have hx0 : P.ρε x = -P.s := hx.1.1.1
  obtain ⟨h1, h2⟩ := abs_le.1 (P.abs_sub_le x)
  have := P.two_τ_lt_s
  have := P.τ_pos
  exact DefiningData.mem_of_rho_neg (by linarith)

/-- **(h)** `S ⊆ V`: there `ρ ≥ ρ_ε - τ = -s - τ > -δ₁`. -/
theorem S_subset_V : P.S ⊆ P.V := fun x hx => by
  have hx0 : P.ρε x = -P.s := hx.1.1.1
  have hx1 : euclideanNorm x ≤ 7 / 8 := hx.1.2
  obtain ⟨h1, h2⟩ := abs_le.1 (P.abs_sub_le x)
  by_contra hV
  have := P.rho_le x ⟨show euclideanNorm x ≤ 1 by linarith, P.S_subset_U hx⟩ hV
  linarith [P.s_add_τ_lt]

/-- **(h)** `|∇ρ_ε| > 1/2 - τ` on `S`. -/
theorem lt_gradient_ρε_of_mem_S {x : Vec d} (hx : x ∈ P.S) :
    1 / 2 - P.τ < euclideanNorm (gradient P.ρε x) := by
  have hρ := P.gradient_rho_V x (subset_closure (P.S_subset_V hx))
  have := euclidean_reverse_triangle (gradient P.ρε x) (gradient P.D.rho x)
  linarith [P.gradient_sub_le x]

end PushInData

end PushIn

end QSH
