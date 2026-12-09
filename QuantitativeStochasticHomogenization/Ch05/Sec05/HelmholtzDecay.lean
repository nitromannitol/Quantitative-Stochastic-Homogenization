import QuantitativeStochasticHomogenization.Ch05.Sec02.ConstantCoefficientGreen
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536Joint

/-!
# The Helmholtz–Hodge decomposition (5.139) and its decay (5.140)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.5, proof of Theorem 5.32, (5.139)–(5.143).

For `ā` symmetric with (5.46), `0 < d` and `F ∈ C_c^∞(ℝᵈ; ℝᵈ)`, let `h = u^ā_F` be the
constant-coefficient potential of `F` (`WhiteNoise.constantCoefficientPotential`: the solution of
`∇·ā∇h = ∇·F` given by the Green representation formula) and `g = F - ā∇h`
(`helmholtzSolenoidalPart`). Then

* (5.139): `F = ā∇h + g` (`helmholtz_decomposition`), `∇·g = 0` weakly on `ℝᵈ`
  (`hasWeakDivergence_helmholtzSolenoidalPart`) and `g ∈ L²` (`memLp_helmholtzSolenoidalPart`),
  so `g ∈ L²_sol(ℝᵈ)`;
* (5.140): if `∫ F = 0`, then `(1 + |x|)^d |h(x)| + (1 + |x|)^{d+1} |∇h(x)|` is bounded
  (`exists_helmholtzPotential_decay`), hence `sup |x|^d |h| + |x|^{d+1} |∇h| < ∞`
  (`exists_sup_helmholtzPotential_le`, the book's form) and `DecaysAtInfinity h K`, the decay
  hypothesis of Lemma 5.36 used in (5.141)–(5.143) (`decaysAtInfinity_helmholtzPotential`);
  moreover `∇h ∈ L¹` (`integrable_euclideanNorm_gradient_helmholtzPotential`);
* the integration by parts of (5.141)–(5.143): `∫ ∂ₖh = 0`, so `∫ ∇h·āe = 0`
  (`integral_coordinateDerivative_helmholtzPotential_eq_zero`,
  `integral_dot_gradient_helmholtzPotential_eq_zero`).

The book attributes (5.140) to Lemma 5.27; the decay comes instead from the Green-function
expansion with `∫ F = 0` (the dipole bounds
`WhiteNoise.exists_abs_constantCoefficientPotential_le_of_integral_eq_zero` and
`WhiteNoise.exists_abs_coordinateDerivative_constantCoefficientPotential_le_of_integral_eq_zero`),
and from continuity on bounded sets. Here `|·|` is the Euclidean norm.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

open WhiteNoise

/-- The solenoidal part `g = F - ā∇h` of the Helmholtz–Hodge decomposition (5.139), where
`h = u^ā_F` is the constant-coefficient potential of `F`. -/
def helmholtzSolenoidalPart (a : Mat d) (F : Vec d → Vec d) (x : Vec d) : Vec d :=
  F x - a.mulVec (gradient (constantCoefficientPotential a F) x)

/-- **(5.139)**: `F = ā∇h + g`. -/
theorem helmholtz_decomposition (a : Mat d) (F : Vec d → Vec d) (x : Vec d) :
    F x = a.mulVec (gradient (constantCoefficientPotential a F) x) +
      helmholtzSolenoidalPart a F x :=
  (add_sub_cancel _ _).symm

private theorem exists_support_euclideanNorm_le' {F : Vec d → Vec d} (hFc : HasCompactSupport F) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ y, F y ≠ 0 → euclideanNorm y ≤ R := by
  obtain ⟨r, hr⟩ := hFc.isCompact.isBounded.subset_closedBall 0
  refine ⟨(d + 1) * (|r| + 1), ?_, fun y hy => ?_⟩
  · have h1 : (1 : ℝ) ≤ d + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    have h2 : (1 : ℝ) ≤ |r| + 1 := by linarith [abs_nonneg r]
    nlinarith
  have hy' := hr (subset_tsupport F hy)
  rw [Metric.mem_closedBall, dist_zero_right] at hy'
  refine (euclideanNorm_le_succ_mul_norm y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [le_abs_self r]

section Decomposition

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
  {F : Vec d → Vec d} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
include hd hsym ha hF hFc

/-- **(5.139)**: `g = F - ā∇h` is solenoidal, `∇·g = 0` weakly on `ℝᵈ`. -/
theorem hasWeakDivergence_helmholtzSolenoidalPart :
    HasWeakDivergence Set.univ (helmholtzSolenoidalPart a F) (fun _ => 0) := by
  obtain ⟨h1, h2, h3⟩ := hasWeakDivergence_constantCoefficientPotential hd hsym ha hF hFc
  refine ⟨fun i => ?_, h2, fun φ hφ => ?_⟩
  · have e : (fun x => helmholtzSolenoidalPart a F x i) =
        fun x => -(a.mulVec (gradient (constantCoefficientPotential a F) x) - F x) i := by
      funext x
      simp only [helmholtzSolenoidalPart, Pi.sub_apply, neg_sub]
    rw [e]
    exact (h1 i).neg
  · have e : ∀ x, dot (helmholtzSolenoidalPart a F x) (gradient φ x) =
        -dot (a.mulVec (gradient (constantCoefficientPotential a F) x) - F x) (gradient φ x) := by
      intro x
      simp only [dot, helmholtzSolenoidalPart, Pi.sub_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp_rw [e]
    rw [integral_neg, h3 φ hφ]
    simp

/-- **(5.139)**: `g = F - ā∇h ∈ L²(ℝᵈ)`; with `hasWeakDivergence_helmholtzSolenoidalPart`,
`g ∈ L²_sol(ℝᵈ)`. -/
theorem memLp_helmholtzSolenoidalPart : MemLp (helmholtzSolenoidalPart a F) 2 volume := by
  have hG := memLp_gradient_constantCoefficientPotential hd hsym ha hF hFc
  have hA : MemLp (fun x => a.mulVec (gradient (constantCoefficientPotential a F) x)) 2 volume :=
    by
    refine memLp_pi_iff.2 fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact memLp_finsetSum _ fun j _ => (memLp_pi_iff.1 hG j).const_mul (a i j)
  exact (hF.continuous.memLp_of_hasCompactSupport hFc).sub hA

/-- ROUTE DEVIATION (erratum T32a-5.140): AKM.txt 15066–15069, proof of Theorem 5.32, (5.140)
"Using also the fact that F is of zero mean and Lemma 5.27": Lemma 5.27 is the near-Gaussian
criterion `X = N(E X², λ₁, Cλ₁)` for random variables and says nothing about the deterministic `h`;
it is replaced by the dipole decay of the Green representation with `∫ F = 0`
(`WhiteNoise.exists_abs_constantCoefficientPotential_le_of_integral_eq_zero`,
`WhiteNoise.exists_abs_coordinateDerivative_constantCoefficientPotential_le_of_integral_eq_zero`).

**(5.140)**, weighted form: for `F` of mean zero,
`(1 + |x|)^d |h(x)| + (1 + |x|)^{d+1} |∇h(x)| ≤ K` on `ℝᵈ`. Far away this is the dipole decay of
the Green representation (`∫ F = 0`); on bounded sets it is the continuity of `h` and `∇h`. -/
theorem exists_helmholtzPotential_decay (hmean : ∀ i, ∫ y, F y i = 0) :
    ∃ K : ℝ, ∀ x : Vec d,
      (1 + euclideanNorm x) ^ d * |constantCoefficientPotential a F x| +
        (1 + euclideanNorm x) ^ (d + 1) *
          euclideanNorm (gradient (constantCoefficientPotential a F) x) ≤ K := by
  set h := constantCoefficientPotential a F
  have hh := contDiff_constantCoefficientPotential hd hsym ha hF hFc
  obtain ⟨R, hR1, hFR⟩ := exists_support_euclideanNorm_le' hFc
  have hR : 0 < R := by linarith
  obtain ⟨Cu, hCu, hu⟩ := exists_abs_constantCoefficientPotential_le_of_integral_eq_zero hd hsym ha
  obtain ⟨Cg, hCg, hg⟩ :=
    exists_abs_coordinateDerivative_constantCoefficientPotential_le_of_integral_eq_zero hd hsym ha
  set F1 := ∫ y, euclideanNorm (F y)
  have hF1 : 0 ≤ F1 := integral_nonneg fun _ => PDE.vecEuclideanNorm_nonneg _
  -- the bounded part
  set φ : Vec d → ℝ := fun x => (1 + euclideanNorm x) ^ d * |h x| +
    (1 + euclideanNorm x) ^ (d + 1) * euclideanNorm (gradient h x)
  have hφc : Continuous φ := by
    have h1 : Continuous fun x : Vec d => 1 + euclideanNorm x :=
      continuous_const.add continuous_euclideanNorm_on_vec
    exact ((h1.pow d).mul (continuous_abs.comp hh.continuous)).add ((h1.pow (d + 1)).mul
      (continuous_euclideanNorm_on_vec.comp
        (continuous_gradient_of_contDiff (hh.of_le (by simp)))))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) (2 * R)).exists_bound_of_continuousOn
    hφc.continuousOn
  refine ⟨max M (2 ^ d * (Cu * R * F1) + 2 ^ (d + 1) * ((d + 1) * (Cg * R * F1))),
    fun x => ?_⟩
  by_cases hx : euclideanNorm x < 2 * R
  · have hxB : x ∈ Metric.closedBall (0 : Vec d) (2 * R) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_euclideanNorm' x).trans hx.le
    exact (le_abs_self _).trans ((Real.norm_eq_abs (φ x)) ▸ hM x hxB) |>.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  rw [not_lt] at hx
  set ρ := euclideanNorm x
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ : 0 < ρ := by linarith
  have h1ρ : 1 + ρ ≤ 2 * ρ := by linarith
  -- the potential
  have hU : (1 + ρ) ^ d * |h x| ≤ 2 ^ d * (Cu * R * F1) := by
    have hb := hu F hF.continuous hFc R hR hFR hmean x hx
    rw [Real.rpow_neg hρ.le, Real.rpow_natCast] at hb
    calc (1 + ρ) ^ d * |h x| ≤ (2 * ρ) ^ d * (Cu * R * (ρ ^ d)⁻¹ * F1) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1ρ d) hb (abs_nonneg _) (by positivity)
      _ = 2 ^ d * (Cu * R * F1) := by
          rw [mul_pow]
          field_simp
  -- the gradient
  have hgrad : euclideanNorm (gradient h x) ≤ (d + 1) * (Cg * R * (ρ ^ (d + 1))⁻¹ * F1) := by
    refine (euclideanNorm_le_succ_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    rw [Real.norm_eq_abs]
    have hb := hg F hF.continuous hFc R hR hFR hmean x hx k
    rwa [show -(d : ℝ) - 1 = -((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg hρ.le,
      Real.rpow_natCast] at hb
  have hG : (1 + ρ) ^ (d + 1) * euclideanNorm (gradient h x) ≤
      2 ^ (d + 1) * ((d + 1) * (Cg * R * F1)) := by
    calc (1 + ρ) ^ (d + 1) * euclideanNorm (gradient h x)
        ≤ (2 * ρ) ^ (d + 1) * ((d + 1) * (Cg * R * (ρ ^ (d + 1))⁻¹ * F1)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1ρ _) hgrad
            (PDE.vecEuclideanNorm_nonneg _) (by positivity)
      _ = 2 ^ (d + 1) * ((d + 1) * (Cg * R * F1)) := by
          rw [mul_pow]
          field_simp
  exact add_le_add hU hG

/-- ROUTE DEVIATION (erratum T32a-5.140): as `exists_helmholtzPotential_decay` (AKM.txt
15066–15069: Lemma 5.27 replaced by the Green dipole decay with `∫ F = 0`,
`WhiteNoise.exists_abs_constantCoefficientPotential_le_of_integral_eq_zero` and
`WhiteNoise.exists_abs_coordinateDerivative_constantCoefficientPotential_le_of_integral_eq_zero`).

**(5.140)** in the book's form: for `F` of mean zero,
`sup_x |x|^d |h(x)| + |x|^{d+1} |∇h(x)| < ∞`. -/
theorem exists_sup_helmholtzPotential_le (hmean : ∀ i, ∫ y, F y i = 0) :
    ∃ K : ℝ, ∀ x : Vec d,
      euclideanNorm x ^ d * |constantCoefficientPotential a F x| +
        euclideanNorm x ^ (d + 1) *
          euclideanNorm (gradient (constantCoefficientPotential a F) x) ≤ K := by
  obtain ⟨K, hK⟩ := exists_helmholtzPotential_decay hd hsym ha hF hFc hmean
  refine ⟨K, fun x => le_trans ?_ (hK x)⟩
  have h0 := PDE.vecEuclideanNorm_nonneg x
  have h1 : euclideanNorm x ≤ 1 + euclideanNorm x := by linarith
  exact add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 d) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 _) (PDE.vecEuclideanNorm_nonneg _))

/-- **(5.140)** as the decay hypothesis of Lemma 5.36, used for `h` in (5.141)–(5.143). -/
theorem decaysAtInfinity_helmholtzPotential (hmean : ∀ i, ∫ y, F y i = 0) :
    ∃ K : ℝ, DecaysAtInfinity (constantCoefficientPotential a F) K := by
  obtain ⟨K, hK⟩ := exists_sup_helmholtzPotential_le hd hsym ha hF hFc hmean
  exact ⟨K, fun x _ => hK x⟩

/-- For `F` of mean zero, `∇h ∈ L¹(ℝᵈ)` (from (5.140), since `d + 1 > d`): the weight `∫ |∇h|`
of Lemma 5.36 in (5.142)–(5.143) is finite. -/
theorem integrable_euclideanNorm_gradient_helmholtzPotential (hmean : ∀ i, ∫ y, F y i = 0) :
    Integrable fun x => euclideanNorm (gradient (constantCoefficientPotential a F) x) := by
  obtain ⟨K, hK⟩ := exists_helmholtzPotential_decay hd hsym ha hF hFc hmean
  have hh := contDiff_constantCoefficientPotential hd hsym ha hF hFc
  have hc : Continuous fun x => euclideanNorm (gradient (constantCoefficientPotential a F) x) :=
    continuous_euclideanNorm_on_vec.comp (continuous_gradient_of_contDiff (hh.of_le (by simp)))
  have hint : Integrable fun x : Vec d => K * (1 + ‖x‖) ^ (-((d + 1 : ℕ) : ℝ)) :=
    (integrable_one_add_norm (by rw [Module.finrank_fin_fun]; push_cast; linarith)).const_mul K
  refine hint.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  set e := euclideanNorm x
  have he : 0 ≤ e := PDE.vecEuclideanNorm_nonneg x
  have hpos : 0 < (1 + e) ^ (d + 1) := by positivity
  have hb : (1 + e) ^ (d + 1) *
      euclideanNorm (gradient (constantCoefficientPotential a F) x) ≤ K :=
    le_trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (abs_nonneg _))) (hK x)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ euclideanNorm
    (gradient (constantCoefficientPotential a F) x) from PDE.vecEuclideanNorm_nonneg _)]
  have hK0 : 0 ≤ K := le_trans (mul_nonneg hpos.le (PDE.vecEuclideanNorm_nonneg _)) hb
  calc euclideanNorm (gradient (constantCoefficientPotential a F) x)
      ≤ K * ((1 + e) ^ (d + 1))⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
        exact hb
    _ ≤ K * (1 + ‖x‖) ^ (-((d + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
        refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) ?_) hK0
        exact pow_le_pow_left₀ (by positivity) (by linarith [norm_le_euclideanNorm' x]) _

/-- For `F` of mean zero, each `∂ₖh` is integrable. -/
theorem integrable_coordinateDerivative_helmholtzPotential (hmean : ∀ i, ∫ y, F y i = 0)
    (k : Fin d) : Integrable fun x => coordinateDerivative k (constantCoefficientPotential a F) x :=
  (integrable_euclideanNorm_gradient_helmholtzPotential hd hsym ha hF hFc hmean).mono'
    ((continuous_coordinateDerivative
      ((contDiff_constantCoefficientPotential hd hsym ha hF hFc).of_le (by simp))
        k).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_apply_le_euclideanNorm (gradient (constantCoefficientPotential a F) x) k)

/-- The integration by parts in the proof of Theorem 5.32 ((5.141)–(5.143)): for `F` of mean
zero, `∫ ∂ₖh = 0`. Test with the cut-off `χ_ρ`: `∫ χ_ρ ∂ₖh = -∫ h ∂ₖχ_ρ`, and by (5.140)
`|h| ≤ K (1 + ρ)^{-d}` on the support `ρ ≤ |x|_∞ ≤ 2ρ` of `∂ₖχ_ρ`, where `|∂ₖχ_ρ| ≤ M/ρ`; so the
right side is `O(ρ^{-1})`, while the left side tends to `∫ ∂ₖh` (dominated convergence). -/
theorem integral_coordinateDerivative_helmholtzPotential_eq_zero
    (hmean : ∀ i, ∫ y, F y i = 0) (k : Fin d) :
    ∫ x, coordinateDerivative k (constantCoefficientPotential a F) x = 0 := by
  set h := constantCoefficientPotential a F
  have hh := contDiff_constantCoefficientPotential hd hsym ha hF hFc
  obtain ⟨K, hK⟩ := exists_helmholtzPotential_decay hd hsym ha hF hFc hmean
  obtain ⟨M, hM0, hM⟩ := exists_scaledCutoff_deriv_bounds (d := d)
  have hgi := integrable_coordinateDerivative_helmholtzPotential hd hsym ha hF hFc hmean k
  have hK0 : 0 ≤ K := by
    refine le_trans (add_nonneg (mul_nonneg ?_ (abs_nonneg _)) (mul_nonneg ?_
      (PDE.vecEuclideanNorm_nonneg _))) (hK 0) <;>
    · have := PDE.vecEuclideanNorm_nonneg (0 : Vec d)
      positivity
  have hhb : ∀ x, |h x| ≤ K * ((1 + euclideanNorm x) ^ d)⁻¹ := fun x => by
    have he := PDE.vecEuclideanNorm_nonneg x
    have hpos : 0 < (1 + euclideanNorm x) ^ d := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (PDE.vecEuclideanNorm_nonneg _))) (hK x)
  -- the cut-off identity
  have hparts : ∀ ρ : ℝ, 0 < ρ → ∫ x, coordinateDerivative k h x * scaledCutoff ρ x =
      -∫ x, h x * coordinateDerivative k (scaledCutoff ρ) x := fun ρ hρ => by
    have := setIntegral_mul_coordinateDerivative_of_contDiff (U := Set.univ) hh
      ⟨contDiff_scaledCutoff ρ, hasCompactSupport_scaledCutoff hρ, Set.subset_univ _⟩ k
    simp only [Measure.restrict_univ] at this
    rw [this, neg_neg]
  -- the boundary term is `O(ρ^{-1})`
  have hbd : ∀ ρ : ℝ, 1 ≤ ρ → |∫ x, h x * coordinateDerivative k (scaledCutoff ρ) x| ≤
      K * M * 4 ^ d * ρ⁻¹ := fun ρ hρ1 => by
    have hρ : 0 < ρ := by linarith
    set B := Metric.closedBall (0 : Vec d) (2 * ρ)
    set c := K * ((1 + ρ) ^ d)⁻¹ * (M * ρ⁻¹)
    have hc : 0 ≤ c := by positivity
    have hpt : ∀ x, ‖h x * coordinateDerivative k (scaledCutoff ρ) x‖ ≤
        B.indicator (fun _ => c) x := by
      intro x
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx2 : x ∈ B
      · rw [Set.indicator_of_mem hx2]
        by_cases hx1 : ‖x‖ < ρ
        · rw [coordinateDerivative_scaledCutoff_eq_zero hρ hx1, abs_zero, mul_zero]
          exact hc
        · rw [not_lt] at hx1
          have he : ρ ≤ euclideanNorm x := hx1.trans (norm_le_euclideanNorm' x)
          refine mul_le_mul ?_ ((hM ρ hρ x).1 k) (abs_nonneg _) (by positivity)
          refine (hhb x).trans (mul_le_mul_of_nonneg_left ?_ hK0)
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) d)
      · rw [Set.indicator_of_notMem hx2]
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx2
        rw [coordinateDerivative_scaledCutoff_eq_zero_of_two_mul_lt hρ hx2, abs_zero, mul_zero]
    have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hle := norm_integral_le_of_norm_le
      ((integrable_indicator_iff hBm).2
        (integrableOn_const (μ := (volume : Measure (Vec d))) measure_closedBall_lt_top.ne))
      (Eventually.of_forall hpt)
    rw [integral_indicator_const (μ := (volume : Measure (Vec d))) c hBm,
      Real.norm_eq_abs, measureReal_def,
      Real.volume_pi_closedBall _ (by linarith), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hle
    refine hle.trans ?_
    calc (2 * (2 * ρ)) ^ d * c = K * M * 4 ^ d * ρ⁻¹ * (ρ ^ d * ((1 + ρ) ^ d)⁻¹) := by
          rw [show 2 * (2 * ρ) = 4 * ρ by ring, mul_pow]
          ring
      _ ≤ K * M * 4 ^ d * ρ⁻¹ * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← div_eq_mul_inv]
          exact div_le_one_of_le₀ (pow_le_pow_left₀ hρ.le (by linarith) d) (by positivity)
      _ = K * M * 4 ^ d * ρ⁻¹ := mul_one _
  -- dominated convergence
  have hlim : Tendsto (fun ρ : ℝ => ∫ x, coordinateDerivative k h x * scaledCutoff ρ x) atTop
      (𝓝 (∫ x, coordinateDerivative k h x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => |coordinateDerivative k h x|) ?_ ?_ hgi.abs ?_
    · exact Eventually.of_forall fun ρ =>
        ((continuous_coordinateDerivative (hh.of_le (by simp)) k).mul
          (contDiff_scaledCutoff ρ).continuous).aestronglyMeasurable
    · refine Eventually.of_forall fun ρ => Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledCutoff_nonneg ρ x)]
      exact mul_le_of_le_one_right (abs_nonneg _) (scaledCutoff_le_one ρ x)
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max ‖x‖ 1)] with ρ hρ
      rw [scaledCutoff_eq_one (by linarith [le_max_right ‖x‖ 1]) ((le_max_left _ _).trans hρ),
        mul_one]
  have h0 : Tendsto (fun ρ : ℝ => ∫ x, coordinateDerivative k h x * scaledCutoff ρ x) atTop
      (𝓝 0) := by
    have hc : Tendsto (fun ρ : ℝ => K * M * 4 ^ d * ρ⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (K * M * 4 ^ d)
    refine squeeze_zero_norm' ?_ hc
    filter_upwards [eventually_ge_atTop 1] with ρ hρ
    rw [hparts ρ (by linarith), norm_neg, Real.norm_eq_abs]
    exact hbd ρ hρ
  exact tendsto_nhds_unique hlim h0

/-- **`∫ ∇h·āe = 0`** in the proof of Theorem 5.32 (before (5.142)), for `F` of mean zero; stated
for any constant vector `v` (the book's `v = āe`). -/
theorem integral_dot_gradient_helmholtzPotential_eq_zero (hmean : ∀ i, ∫ y, F y i = 0)
    (v : Vec d) : ∫ x, dot (gradient (constantCoefficientPotential a F) x) v = 0 := by
  simp only [dot, gradient]
  rw [integral_finsetSum _ fun i _ =>
    (integrable_coordinateDerivative_helmholtzPotential hd hsym ha hF hFc hmean i).mul_const _]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_mul_const,
    integral_coordinateDerivative_helmholtzPotential_eq_zero hd hsym ha hF hFc hmean i, zero_mul]

end Decomposition

end QSH
