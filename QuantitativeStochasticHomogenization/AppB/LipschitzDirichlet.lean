import QuantitativeStochasticHomogenization.AppB.H2Energy
import QuantitativeStochasticHomogenization.Ch08.Sec02.DirichletZero
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Product
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds
import QuantitativeStochasticHomogenization.AppB.LipschitzChartCover
import QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QuantitativeStochasticHomogenization.Ch03.Sec03.EllipticRepresentative
import PDEFoundation.Sobolev.Ch4.Truncation
import QuantitativeStochasticHomogenization.Ch07.Sec02.Statements

/-!
# Dirichlet uniqueness and the weak maximum principle on bounded Lipschitz domains

Standard facts used by Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and
Large-Scale Regularity*, (3.114) at large scales (the proof of Theorem 3.26 for scales comparable
to or larger than the domain). They have no printed proof.

* `H01_of_isLipschitzDomain`, `H01_of_isCkAlphaDomain` (L-H01): on a bounded Lipschitz (in
  particular `C^{1,γ}`) domain `U`, a function `u ∈ H¹(U)` whose zero extension `1_U u` has the weak
  gradient `1_U ∇u` in `ℝ^d` lies in `H¹₀(U)`. The hypothesis is
  `HasWeakGradient univ (U.indicator u) (U.indicator g)`, which is by definition
  `VanishesOnFrontierWithin univ U u g` (Ch07/Sec02/Statements.lean).
  Proof: a partition of unity subordinate to the Lipschitz chart balls
  (`exists_lipschitzChartBalls`), translation of each chart piece into the domain along the
  chart direction (`H01_of_vanishing_off_chart`), and the continuity of translations in `L²`
  (`tendsto_integral_sq_comp_sub_sub`).
* `ae_eq_zero_of_H01_of_hasWeakDivergence`, `ae_eq_zero_of_vanishesOnFrontier_of_hasWeakDivergence`:
  uniqueness for the Dirichlet problem `-∇·(b∇w) = 0`, `w = 0 on ∂U`, for a symmetric
  `[1, Λ]`-elliptic field `b` (for instance `ā`, by `IsSymmetricEllipticField.of_const`).
* `ae_le_of_H01_posPart`: the weak maximum principle: if `-∇·(b∇w) = 0` in `U` and
  `(w - M)₊ ∈ H¹₀(U)`, then `w ≤ M` almost everywhere in `U`.
* Localized forms, for the boundary condition `VanishesOnFrontierWithin V U` on an open `V ⊇ Ū`
  (as in Theorem 3.26 with `V = B_R` and `R` large): `hasWeakGradient_univ_of_vanishing_off`
  (a weak gradient in `V` of a function vanishing off `U` is a weak gradient in `ℝ^d`),
  `H01_of_vanishesOnFrontierWithin`, `H01_of_isCkAlphaDomain_of_vanishesOnFrontierWithin`,
  `ae_eq_zero_of_vanishesOnFrontierWithin`, `ae_le_of_vanishesOnFrontierWithin_posPart`.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal Matrix

noncomputable section

namespace QSH

namespace LipschitzDirichlet

variable {d : ℕ}

/-- **Continuity of translations in `L²(ℝ^d)`**: for `f ∈ L²(ℝ^d)` and `y_n → 0` with
`‖y_n‖ ≤ 1`, `∫ (f(x - y_n) - f(x))² dx → 0`. -/
theorem tendsto_integral_sq_comp_sub_sub {f : Vec d → ℝ} (hf : MemLp f 2 volume)
    {y : ℕ → Vec d} (hy : Tendsto y atTop (𝓝 0)) (hy1 : ∀ n, ‖y n‖ ≤ 1) :
    Tendsto (fun n => ∫ x, (f (x - y n) - f x) ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf' : MemLp f (ENNReal.ofReal 2) volume := by
    rw [show ENNReal.ofReal 2 = 2 by simp]
    exact hf
  obtain ⟨g, hgc, hfg, hgcont, hgL⟩ :=
    hf'.exists_hasCompactSupport_integral_rpow_sub_le (p := 2) two_pos (ε := ε / 9) (by positivity)
  have hfg' : ∫ x, (f x - g x) ^ 2 ≤ ε / 9 := by
    refine le_trans (le_of_eq ?_) hfg
    congr 1
    funext x
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hgL2 : MemLp g 2 volume := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact hgL
  have hfgI : Integrable (fun x => (f x - g x) ^ 2) volume := (hf.sub hgL2).integrable_sq
  obtain ⟨M, hM⟩ := hgcont.bounded_above_of_compact_support hgc
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : Vec d)
  have hg0 : ∀ z : Vec d, R < ‖z‖ → g z = 0 := fun z hz => by
    by_contra hne
    have := hR (subset_tsupport g hne)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  have hgn : ∀ n x, (g (x - y n) - g x) ^ 2 ≤
      (Metric.closedBall (0 : Vec d) (R + 1)).indicator (fun _ => (2 * M) ^ 2) x := by
    intro n x
    by_cases hx : x ∈ Metric.closedBall (0 : Vec d) (R + 1)
    · rw [indicator_of_mem hx]
      have h1 := hM (x - y n)
      have h2 := hM x
      rw [Real.norm_eq_abs] at h1 h2
      have : |g (x - y n) - g x| ≤ 2 * M := by
        calc |g (x - y n) - g x| ≤ |g (x - y n)| + |g x| := abs_sub _ _
          _ ≤ 2 * M := by linarith
      calc (g (x - y n) - g x) ^ 2 = |g (x - y n) - g x| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    · rw [indicator_of_notMem hx]
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hxy : R < ‖x - y n‖ := by
        have := norm_sub_norm_le x (y n)
        linarith [hy1 n]
      rw [hg0 _ hxy, hg0 x (by linarith)]
      norm_num
  have hbound : Integrable ((Metric.closedBall (0 : Vec d) (R + 1)).indicator
      fun _ => (2 * M) ^ 2) volume :=
    (integrableOn_const (measure_closedBall_lt_top (x := (0 : Vec d))
      (r := R + 1)).ne).integrable_indicator measurableSet_closedBall
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => (g (x - y n) - g x) ^ 2) volume := fun n =>
    ((hgcont.comp (continuous_id.sub continuous_const)).sub hgcont).pow 2
      |>.aestronglyMeasurable
  have hI : Tendsto (fun n => ∫ x, (g (x - y n) - g x) ^ 2) atTop (𝓝 0) := by
    have hlim : ∀ x, Tendsto (fun n => (g (x - y n) - g x) ^ 2) atTop (𝓝 0) := fun x => by
      have h1 : Tendsto (fun n => x - y n) atTop (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).sub hy
      have h2 := ((hgcont.tendsto x).comp h1).sub_const (g x)
      simpa using h2.pow 2
    have := tendsto_integral_of_dominated_convergence _ hmeas hbound
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hgn n x)
      (Eventually.of_forall hlim)
    simpa using this
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hI (ε / 9) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hIn := hN n hn
  rw [Real.dist_eq, sub_zero] at hIn ⊢
  have hA : ∫ x, (f (x - y n) - g (x - y n)) ^ 2 = ∫ x, (f x - g x) ^ 2 :=
    integral_sub_right_eq_self (fun x => (f x - g x) ^ 2) (y n)
  have hAI : Integrable (fun x => (f (x - y n) - g (x - y n)) ^ 2) volume :=
    hfgI.comp_sub_right (y n)
  have hBI : Integrable (fun x => (g (x - y n) - g x) ^ 2) volume :=
    hbound.mono' (hmeas n) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hgn n x)
  have hAB : Integrable (fun x => (f (x - y n) - g (x - y n)) ^ 2 + (g (x - y n) - g x) ^ 2)
      volume := hAI.add hBI
  have hsum : Integrable (fun x => 3 * ((f (x - y n) - g (x - y n)) ^ 2 +
      (g (x - y n) - g x) ^ 2 + (f x - g x) ^ 2)) volume :=
    (hAB.add hfgI).const_mul 3
  have hle : ∫ x, (f (x - y n) - f x) ^ 2 ≤ ∫ x, 3 * ((f (x - y n) - g (x - y n)) ^ 2 +
      (g (x - y n) - g x) ^ 2 + (f x - g x) ^ 2) :=
    integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) hsum
      (Eventually.of_forall fun x => by
        simp only
        nlinarith [sq_nonneg ((f (x - y n) - g (x - y n)) - (g (x - y n) - g x)),
          sq_nonneg ((f (x - y n) - g (x - y n)) + (f x - g x)),
          sq_nonneg ((g (x - y n) - g x) + (f x - g x))])
  rw [integral_const_mul, integral_add hAB hfgI, integral_add hAI hBI, hA] at hle
  have hBn : ∫ x, (g (x - y n) - g x) ^ 2 < ε / 9 := by
    have h0 : 0 ≤ ∫ x, (g (x - y n) - g x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    rw [abs_of_nonneg h0] at hIn
    exact hIn
  have h0 : 0 ≤ ∫ x, (f (x - y n) - f x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  rw [abs_of_nonneg h0]
  linarith


/-- An orthogonal matrix: `Q (Qᵀ w) = w`. -/
theorem mulVec_transpose_mulVec {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (w : Vec d) : Q *ᵥ (Qᵀ *ᵥ w) = w := by
  have h : Q * Qᵀ = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hQ
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- **A chart piece is in `H¹₀`.** Let `U` be bounded and open, and let `B_ρ(x₀)` be a chart ball:
`U ∩ B_ρ(x₀) = {y ∈ B_ρ(x₀) : γ(y') < (Qy)_i}` with `Q` orthogonal and `γ` continuous. A function
`v ∈ H¹(ℝ^d)` which vanishes with its gradient outside `U ∩ B̄_{ρ/4}(x₀)` is in `H¹₀(U)`: its
translates `v(· - t Qᵀeᵢ)`, `t > 0` small, vanish outside a compact subset of `U` (the graph is
pushed into the domain), and they converge to `v` in `H¹` as `t → 0` (continuity of translations
in `L²`). -/
theorem H01_of_vanishing_off_chart {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {x₀ : Vec d} {ρ : ℝ} (hρ : 0 < ρ)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : Continuous γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {v : Vec d → ℝ} {Dv : Vec d → Vec d} (hv : MemLp v 2 volume)
    (hDv : ∀ k, MemLp (fun x => Dv x k) 2 volume) (hw : HasWeakGradient univ v Dv)
    (h0 : ∀ y, y ∉ U ∩ Metric.closedBall x₀ (ρ / 4) → v y = 0 ∧ Dv y = 0) :
    H01 U v Dv := by
  set e : Vec d := Qᵀ *ᵥ Pi.single i 1 with he
  have hQe : Q *ᵥ e = Pi.single i 1 := mulVec_transpose_mulVec hQ _
  have hm0 : 0 < min 1 (ρ / 4) := lt_min one_pos (by linarith)
  set c : ℝ := min 1 (ρ / 4) / (‖e‖ + 1) with hc
  have hc0 : 0 < c := by positivity
  have hce : c * ‖e‖ ≤ min 1 (ρ / 4) := by
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg e]
  set t : ℕ → ℝ := fun n => c * (1 / ((n : ℝ) + 1)) with ht
  have ht0 : ∀ n, 0 < t n := fun n => by positivity
  have ht1 : ∀ n, t n ≤ c := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    simpa [ht] using mul_le_of_le_one_right hc0.le this
  have hte : ∀ n, ‖t n • e‖ ≤ min 1 (ρ / 4) := fun n => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht0 n)]
    exact (mul_le_mul_of_nonneg_right (ht1 n) (norm_nonneg e)).trans hce
  have htlim : Tendsto (fun n => t n • e) atTop (𝓝 0) := by
    have h1 : Tendsto t atTop (𝓝 0) := by
      simpa [ht] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
    simpa using h1.smul_const e
  -- the compact sets
  set K : Set (Vec d) := closure U ∩ Metric.closedBall x₀ (ρ / 4) with hK
  have hKc : IsCompact K := (isCompact_closedBall x₀ _).inter_left isClosed_closure
  set Kn : ℕ → Set (Vec d) := fun n => (fun z => z + t n • e) '' K with hKn
  have hKnc : ∀ n, IsCompact (Kn n) := fun n =>
    hKc.image (continuous_id.add continuous_const)
  have hcont : Continuous fun y : Vec d => coordsExcept i (Q *ᵥ y) := by
    have hQc : Continuous fun y : Vec d => Q *ᵥ y := continuous_const.matrix_mulVec continuous_id
    exact continuous_pi fun j => (continuous_apply (j : Fin d)).comp hQc
  have hclosed : IsClosed {y : Vec d | γ (coordsExcept i (Q *ᵥ y)) ≤ (Q *ᵥ y) i} :=
    isClosed_le (hγ.comp hcont)
      ((continuous_apply i).comp (continuous_const.matrix_mulVec continuous_id))
  have hKU : ∀ n, Kn n ⊆ U := by
    rintro n _ ⟨z, ⟨hzc, hzb⟩, rfl⟩
    have hzB : z ∈ Metric.ball x₀ ρ :=
      Metric.closedBall_subset_ball (by linarith) hzb
    have hz1 : z ∈ closure (U ∩ Metric.ball x₀ ρ) := by
      have := Metric.isOpen_ball.inter_closure ⟨hzB, hzc⟩
      rwa [inter_comm] at this
    rw [hch] at hz1
    have hz2 : γ (coordsExcept i (Q *ᵥ z)) ≤ (Q *ᵥ z) i :=
      closure_minimal (fun y hy => hy.2.le) hclosed hz1
    have hy : z + t n • e ∈ Metric.ball x₀ ρ := by
      rw [Metric.mem_ball]
      have h1 : dist (z + t n • e) x₀ ≤ dist z x₀ + ‖t n • e‖ := by
        rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]
        exact norm_add_le _ _
      have h2 : dist z x₀ ≤ ρ / 4 := hzb
      have h3 := (hte n).trans (min_le_right _ _)
      linarith
    have hQy : Q *ᵥ (z + t n • e) = Q *ᵥ z + t n • Pi.single i 1 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hQe]
    have hmem : z + t n • e ∈ U ∩ Metric.ball x₀ ρ := by
      rw [hch]
      refine ⟨hy, ?_⟩
      show γ (coordsExcept i (Q *ᵥ (z + t n • e))) < (Q *ᵥ (z + t n • e)) i
      rw [hQy, coordsExcept_add_smul_single]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      linarith [ht0 n]
    exact hmem.1
  -- the translates
  have hmp : ∀ n, MeasurePreserving (fun x : Vec d => x - t n • e) volume volume := fun n =>
    measurePreserving_sub_right volume (t n • e)
  have hvn : ∀ n, MemLp (fun x => v (x - t n • e)) 2 volume := fun n =>
    hv.comp_measurePreserving (hmp n)
  have hDvn : ∀ n k, MemLp (fun x => Dv (x - t n • e) k) 2 volume := fun n k =>
    (hDv k).comp_measurePreserving (hmp n)
  have hH : ∀ n, H01 U (fun x => v (x - t n • e)) (fun x => Dv (x - t n • e)) := by
    intro n
    refine H01_of_ae_eq_zero_off_compact hUo (hKnc n) (hKU n) ((hvn n).restrict U)
      (fun k => (hDvn n k).restrict U) ((hw.comp_sub (t n • e)).mono (subset_univ U)) ?_
    refine ae_restrict_of_forall_mem (hUo.measurableSet.diff (hKnc n).isClosed.measurableSet)
      fun x hx => h0 _ fun hmem => hx.2 ⟨x - t n • e, ⟨subset_closure hmem.1, hmem.2⟩, ?_⟩
    simp
  have hy1 : ∀ n, ‖t n • e‖ ≤ 1 := fun n => (hte n).trans (min_le_left _ _)
  have hu : Tendsto (fun n => ∫ x in U, (v (x - t n • e) - v x) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => setIntegral_nonneg hUo.measurableSet fun x _ => sq_nonneg _)
      (fun n => setIntegral_le_integral ((hvn n).sub hv).integrable_sq
        (Eventually.of_forall fun x => sq_nonneg _))
      (tendsto_integral_sq_comp_sub_sub hv htlim hy1)
  have hg : Tendsto (fun n => ∫ x in U, euclideanSq (Dv (x - t n • e) - Dv x)) atTop (𝓝 0) := by
    have hsq : ∀ n x, euclideanSq (Dv (x - t n • e) - Dv x) =
        ∑ k, (Dv (x - t n • e) k - Dv x k) ^ 2 := fun n x => by
      simp [euclideanSq, dot, sq]
    have hI : ∀ n k, Integrable (fun x => (Dv (x - t n • e) k - Dv x k) ^ 2) volume :=
      fun n k => ((hDvn n k).sub (hDv k)).integrable_sq
    have hsum : Tendsto (fun n => ∑ k, ∫ x, (Dv (x - t n • e) k - Dv x k) ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun k _ =>
        tendsto_integral_sq_comp_sub_sub (hDv k) htlim hy1
    refine squeeze_zero (fun n => setIntegral_nonneg hUo.measurableSet fun x _ =>
      euclideanSq_nonneg _) (fun n => ?_) hsum
    simp_rw [hsq n]
    rw [← integral_finsetSum _ fun k _ => hI n k]
    exact setIntegral_le_integral (integrable_finsetSum _ fun k _ => hI n k)
      (Eventually.of_forall fun x => Finset.sum_nonneg fun k _ => sq_nonneg _)
  exact H01_of_tendsto_L2 hUb.measure_lt_top.ne hH (hv.restrict U)
    (memLp_pi_iff.mpr fun k => (hDv k).restrict U) hu hg

/-- The gradient of a smooth compactly supported function is bounded. -/
theorem exists_abs_gradient_le {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x m, |gradient φ x m| ≤ B := by
  obtain ⟨B, hB⟩ := (hφ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hφc.fderiv (𝕜 := ℝ))
  refine ⟨max B 0 * ∑ m : Fin d, ‖unitVector (d := d) m‖, by positivity, fun x m => ?_⟩
  have h1 : |gradient φ x m| ≤ ‖fderiv ℝ φ x‖ * ‖unitVector (d := d) m‖ := by
    rw [← Real.norm_eq_abs]
    exact (fderiv ℝ φ x).le_opNorm _
  have h2 : ‖unitVector (d := d) m‖ ≤ ∑ m : Fin d, ‖unitVector (d := d) m‖ :=
    Finset.single_le_sum (f := fun m => ‖unitVector (d := d) m‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ m)
  calc |gradient φ x m| ≤ ‖fderiv ℝ φ x‖ * ‖unitVector (d := d) m‖ := h1
    _ ≤ max B 0 * ∑ m : Fin d, ‖unitVector (d := d) m‖ :=
      mul_le_mul ((hB x).trans (le_max_left _ _)) h2 (norm_nonneg _) (le_max_right _ _)

private theorem continuous_gradient_apply {φ : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (m : Fin d) :
    Continuous fun x => gradient φ x m :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- **`H¹₀` from the zero extension, on a bounded Lipschitz domain.** If `U` is a bounded
Lipschitz domain, `u ∈ H¹(U)` with weak gradient `g`, and the zero extension `1_U u` has the weak
gradient `1_U g` in `ℝ^d` (`VanishesOnFrontierWithin univ U u g`), then `u ∈ H¹₀(U)`.

The proof takes finitely many chart balls `B_{ρ_j}(x_j)` whose balls `B_{ρ_j/8}(x_j)` cover `∂U`
(`exists_lipschitzChartBalls`) and cut-offs `φ_j = 1` near `B̄_{ρ_j/8}(x_j)` supported in
`B_{ρ_j/4}(x_j)`. It peels off the chart pieces `φ_j w_j` one at a time
(`w_{j+1} = w_j - φ_j w_j`); each is in `H¹₀(U)` by `H01_of_vanishing_off_chart`, and the
remainder vanishes off the compact set `Ū \ ⋃ B_{ρ_j/8}(x_j) ⊆ U`.

Filled gap (L-H01, ruling 2026-12-10T03:10Z, route accepted 04:55Z). -/
theorem H01_of_isLipschitzDomain {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H1 U u g)
    (hv : HasWeakGradient univ (U.indicator u) (U.indicator g)) : H01 U u g := by
  have hUo : IsOpen U := hU.1
  set uE : Vec d → ℝ := U.indicator u with huE
  set gE : Vec d → Vec d := U.indicator g with hgE
  have huE2 : MemLp uE 2 volume := (memLp_indicator_iff_restrict hUo.measurableSet).2 hu.1
  have hgE2 : ∀ m, MemLp (fun x => gE x m) 2 volume := fun m => by
    have e : (fun x => gE x m) = U.indicator (fun x => g x m) := by
      funext x
      by_cases hx : x ∈ U <;> simp [hgE, hx]
    rw [e]
    exact (memLp_indicator_iff_restrict hUo.measurableSet).2 (memLp_pi_iff.1 hu.2.1 m)
  obtain ⟨J, L, x, ρ, Q, i, γ, hρ, hQ, hγ, hch, hcov⟩ := exists_lipschitzChartBalls hU hUb
  have hsub : ∀ j, Metric.closedBall (x j) (ρ j / 8) ⊆ Metric.ball (x j) (ρ j / 4) := fun j =>
    Metric.closedBall_subset_ball (by linarith [hρ j])
  choose φ hφs hφc hφt hφ01 hφ1 using fun j =>
    exists_cutoff_of_isCompact Metric.isOpen_ball (isCompact_closedBall (x j) (ρ j / 8)) (hsub j)
  have hφone : ∀ j, ∀ y ∈ Metric.ball (x j) (ρ j / 8), φ j y = 1 ∧ gradient (φ j) y = 0 :=
    fun j y hy => by
      have hev := hφ1 j y (Metric.ball_subset_closedBall hy)
      refine ⟨hev.self_of_nhds, ?_⟩
      funext m
      simp only [gradient, coordinateDerivative]
      rw [hev.fderiv_eq]
      simp
  have hφzero : ∀ j, ∀ y, y ∉ Metric.closedBall (x j) (ρ j / 4) →
      φ j y = 0 ∧ gradient (φ j) y = 0 := fun j y hy => by
    have hyt : y ∉ tsupport (φ j) := fun h => hy (Metric.ball_subset_closedBall (hφt j h))
    refine ⟨image_eq_zero_of_notMem_tsupport hyt, ?_⟩
    funext m
    simp [gradient, coordinateDerivative, fderiv_of_notMem_tsupport ℝ hyt]
  -- the peeling induction
  have key : ∀ k, k ≤ J → ∃ (w : Vec d → ℝ) (Dw : Vec d → Vec d),
      MemLp w 2 volume ∧ (∀ m, MemLp (fun x => Dw x m) 2 volume) ∧
      HasWeakGradient univ w Dw ∧ (∀ y, y ∉ U → w y = 0 ∧ Dw y = 0) ∧
      (∀ j : Fin J, (j : ℕ) < k → ∀ y ∈ Metric.ball (x j) (ρ j / 8), w y = 0 ∧ Dw y = 0) ∧
      H01 U (fun y => uE y - w y) (fun y => gE y - Dw y) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨uE, gE, huE2, hgE2, hv, fun y hy => ?_, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
      · simp [huE, hgE, hy]
      · exact (H01_zero U).congr (fun y => by simp) (fun y => by simp)
    | succ k ih =>
      intro hk
      obtain ⟨w, Dw, hw2, hDw2, hwg, hwU, hwB, hH⟩ := ih (Nat.le_of_succ_le hk)
      set j : Fin J := ⟨k, hk⟩ with hj
      obtain ⟨B, hB0, hB⟩ := exists_abs_gradient_le (hφs j) (hφc j)
      set p : Vec d → ℝ := fun y => w y * φ j y with hp
      set Dp : Vec d → Vec d := fun y => φ j y • Dw y + w y • gradient (φ j) y with hDp
      have hpg : HasWeakGradient univ p Dp := hwg.mul_smooth (hφs j)
      have hp2 : MemLp p 2 volume := hw2.of_le
        (hw2.aestronglyMeasurable.mul (hφs j).continuous.aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          simp only [hp, norm_mul, Real.norm_eq_abs]
          have := hφ01 j y
          calc |w y| * |φ j y| ≤ |w y| * 1 :=
                mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg this.1]; exact this.2)
                  (abs_nonneg _)
            _ = |w y| := mul_one _)
      have hDp2 : ∀ m, MemLp (fun y => Dp y m) 2 volume := fun m => by
        have h1 : MemLp (fun y => φ j y * Dw y m) 2 volume := (hDw2 m).of_le
          ((hφs j).continuous.aestronglyMeasurable.mul (hDw2 m).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            simp only [norm_mul, Real.norm_eq_abs]
            have := hφ01 j y
            calc |φ j y| * |Dw y m| ≤ 1 * |Dw y m| :=
                  mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg this.1]; exact this.2)
                    (abs_nonneg _)
              _ = |Dw y m| := one_mul _)
        have h2 : MemLp (fun y => w y * gradient (φ j) y m) 2 volume := (hw2.const_mul B).of_le
          (hw2.aestronglyMeasurable.mul
            (continuous_gradient_apply (hφs j) m).aestronglyMeasurable)
          (Eventually.of_forall fun y => by
            simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hB0]
            rw [mul_comm B]
            exact mul_le_mul_of_nonneg_left (hB y m) (abs_nonneg _))
        have e : (fun y => Dp y m) = fun y => φ j y * Dw y m + w y * gradient (φ j) y m := by
          funext y
          simp [hDp]
        rw [e]
        exact h1.add h2
      have hpH : H01 U p Dp := by
        refine H01_of_vanishing_off_chart hUo hUb (hρ j) (hQ j) (hγ j).continuous (hch j) hp2
          hDp2 hpg fun y hy => ?_
        by_cases hyU : y ∈ U
        · have hyB : y ∉ Metric.closedBall (x j) (ρ j / 4) := fun h => hy ⟨hyU, h⟩
          obtain ⟨h1, h2⟩ := hφzero j y hyB
          simp [hp, hDp, h1, h2]
        · obtain ⟨h1, h2⟩ := hwU y hyU
          simp [hp, hDp, h1, h2]
      refine ⟨fun y => w y - p y, fun y => Dw y - Dp y, hw2.sub hp2,
        fun m => (hDw2 m).sub (hDp2 m), hasWeakGradient_sub hwg hpg, fun y hy => ?_,
        fun j' hj' y hy => ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := hwU y hy
        simp [hp, hDp, h1, h2]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | heq
        · obtain ⟨h1, h2⟩ := hwB j' hlt y hy
          simp [hp, hDp, h1, h2]
        · have hjj : j' = j := Fin.ext heq
          subst hjj
          obtain ⟨h1, h2⟩ := hφone _ y hy
          simp [hp, hDp, h1, h2]
      · exact (hH.add_smul hpH 1).congr (fun y => by ring) (fun y => by
          funext m; simp only [one_smul, Pi.add_apply, Pi.sub_apply]; ring)
  obtain ⟨w, Dw, hw2, hDw2, hwg, hwU, hwB, hH⟩ := key J le_rfl
  set K : Set (Vec d) := closure U \ ⋃ j, Metric.ball (x j) (ρ j / 8) with hK
  have hKc : IsCompact K :=
    hUb.isCompact_closure.diff (isOpen_iUnion fun j => Metric.isOpen_ball)
  have hKU : K ⊆ U := by
    rintro y ⟨hyc, hyB⟩
    by_contra hyU
    exact hyB (hcov ⟨hyc, fun h => hyU (hUo.interior_eq ▸ h)⟩)
  have hwH : H01 U w Dw := by
    refine H01_of_ae_eq_zero_off_compact hUo hKc hKU (hw2.restrict U)
      (fun m => (hDw2 m).restrict U) (hwg.mono (subset_univ U))
      (ae_restrict_of_forall_mem (hUo.measurableSet.diff hKc.isClosed.measurableSet)
        fun y hy => ?_)
    have hyB : y ∈ ⋃ j, Metric.ball (x j) (ρ j / 8) := by
      by_contra h
      exact hy.2 ⟨subset_closure hy.1, h⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyB
    exact hwB j j.2 y hj
  have huEH : H01 U uE gE :=
    (hH.add_smul hwH 1).congr (fun y => by ring) (fun y => by rw [one_smul]; abel)
  exact H01.congr_ae hUo huEH
    (ae_restrict_of_forall_mem hUo.measurableSet fun y hy => by simp [huE, hy])
    (ae_restrict_of_forall_mem hUo.measurableSet fun y hy => by simp [hgE, hy])

/-- **L-H01: `H¹₀` from the zero extension, on a bounded `C¹` domain.**

Filled gap (L-H01, ruling 2026-12-10T03:10Z). Standard fact used by AKM (3.114) at large scales:
if `U` is a bounded `C^{1,γ}` domain, `u ∈ H¹(U)` with weak gradient `g`, and the zero extension
`1_U u` has the weak gradient `1_U g` in `ℝ^d` (`VanishesOnFrontierWithin univ U u g`), then
`u ∈ H¹₀(U)`. A `C^{1,γ}` domain is a Lipschitz domain (`isLipschitzDomain_of_isCkAlphaDomain_one`),
and the Lipschitz case is `H01_of_isLipschitzDomain`. -/
theorem H01_of_isCkAlphaDomain {U : Set (Vec d)} {γ : NNReal} (hU : IsCkAlphaDomain 1 γ U)
    (hUb : Bornology.IsBounded U) {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H1 U u g)
    (hv : HasWeakGradient univ (U.indicator u) (U.indicator g)) : H01 U u g :=
  H01_of_isLipschitzDomain (isLipschitzDomain_of_isCkAlphaDomain_one hU) hUb hu hv

/-- **Uniqueness for the Dirichlet problem** (`H¹₀` form). Standard fact used by AKM (3.114) at
large scales: on a bounded `U`, a solution `w ∈ H¹₀(U)` of `-∇·(b∇w) = 0` with `b` symmetric and
`[1, Λ]`-elliptic vanishes almost everywhere in `U`, with its gradient. For `b = ā` use
`IsSymmetricEllipticField.of_const`. -/
theorem ae_eq_zero_of_H01_of_hasWeakDivergence [NeZero d] {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) {Λ : ℝ} {b : Vec d → Mat d} (hb : IsSymmetricEllipticField Λ b)
    {w : Vec d → ℝ} {G : Vec d → Vec d} (hw : H01 U w G)
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (G x)) (fun _ => 0)) :
    w =ᵐ[volume.restrict U] 0 ∧ G =ᵐ[volume.restrict U] 0 := by
  have hd₁ : HasWeakDivergence U (fun x => (b x).mulVec (G x))
      (fun x => -(fun _ => (0 : ℝ)) x) := by
    simpa using hdiv
  have hd₂ : HasWeakDivergence U (fun x => (b x).mulVec ((fun _ => (0 : Vec d)) x))
      (fun x => -(fun _ => (0 : ℝ)) x) := by
    simpa using hasWeakDivergence_zero U
  exact ae_eq_of_H01_of_hasWeakDivergence_mulVec hUb hb hw (H01_zero U) hd₁ hd₂

/-- **Uniqueness for the Dirichlet problem on a bounded Lipschitz domain**, with the boundary
condition in the form `VanishesOnFrontierWithin univ U` (the zero extension is in `H¹(ℝ^d)`).
Standard fact used by AKM (3.114) at large scales. -/
theorem ae_eq_zero_of_vanishesOnFrontier_of_hasWeakDivergence [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {Λ : ℝ} {b : Vec d → Mat d}
    (hb : IsSymmetricEllipticField Λ b) {w : Vec d → ℝ} {G : Vec d → Vec d} (hw : H1 U w G)
    (hv : HasWeakGradient univ (U.indicator w) (U.indicator G))
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (G x)) (fun _ => 0)) :
    w =ᵐ[volume.restrict U] 0 ∧ G =ᵐ[volume.restrict U] 0 :=
  ae_eq_zero_of_H01_of_hasWeakDivergence hUb hb (H01_of_isLipschitzDomain hU hUb hw hv) hdiv

private theorem dot_comm_aux (x y : Vec d) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem eq_zero_of_euclideanSq_eq_zero_aux {v : Vec d} (h : euclideanSq v = 0) :
    v = 0 := by
  funext i
  have hs : ∑ j, v j * v j = 0 := h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j))).1 hs i
    (Finset.mem_univ i)
  simpa using mul_self_eq_zero.1 this

/-- **Weak maximum principle.** Standard fact used by AKM (3.114) at large scales: on a bounded open
`U`, let `w ∈ H¹(U)` solve `-∇·(b∇w) = 0` with `b` symmetric and `[1, Λ]`-elliptic, and let
`M ∈ ℝ` be such that `(w - M)₊ ∈ H¹₀(U)` (with some weak gradient `V`). Then `w ≤ M` almost
everywhere in `U`.

The gradient `V` is `1_{w > M} ∇w` (the truncation rule, `PDE.Ch4Infra.positivePartOpen`, and
the uniqueness of weak derivatives); testing the equation with `(w - M)₊` gives
`∫_U |V|² ≤ ∫_U V · b∇w = 0`, and the Poincaré inequality in `H¹₀(U)` gives `(w - M)₊ = 0`. -/
theorem ae_le_of_H01_posPart [NeZero d] {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {Λ : ℝ} {b : Vec d → Mat d} (hb : IsSymmetricEllipticField Λ b)
    {w : Vec d → ℝ} {G : Vec d → Vec d} (hw : H1 U w G)
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (G x)) (fun _ => 0)) (M : ℝ)
    {V : Vec d → Vec d} (hpos : H01 U (fun x => max (w x - M) 0) V) :
    ∀ᵐ x ∂(volume.restrict U), w x ≤ M := by
  have hfin : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  -- `V = 1_{w > M} G`
  set W := toH1FunctionOn hw.1 (fun i => memLp_pi_iff.1 hw.2.1 i) hw.2.2 with hW
  set P₂ := PDE.Ch4Infra.positivePartOpen hUo W M
    (PDE.Ch4Infra.memL2On_positivePart_of_finite W hfin M) with hP₂
  set P₁ := toH1FunctionOn hpos.1 (fun i => memLp_pi_iff.1 hpos.2.1 i) hpos.2.2.1 with hP₁
  have hVi : ∀ i, (fun x => V x i) =ᵐ[volume.restrict U]
      (fun x => ({y | M < w y}.indicator G) x i) := fun i =>
    PDE.HasWeakPartialDerivOn.ae_eq hUo
      (PDE.Ch4Infra.locallyIntegrableOn_of_memL2On (P₁.gradMemL2 i))
      (PDE.Ch4Infra.locallyIntegrableOn_of_memL2On (P₂.gradMemL2 i))
      (P₁.hasWeakPartialDerivOn i) (P₂.hasWeakPartialDerivOn i)
  have hV : ∀ᵐ x ∂(volume.restrict U), V x = {y | M < w y}.indicator G x := by
    filter_upwards [ae_all_iff.2 hVi] with x hx
    funext i
    exact hx i
  -- testing the equation with `(w - M)₊`
  have h0 : ∫ x in U, dot ((b x).mulVec (G x)) (V x) = 0 :=
    HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 (hb.memLp_mulVec hw.2.1) hdiv hpos
  have hI : Integrable (fun x => dot (V x) ((b x).mulVec (G x))) (volume.restrict U) :=
    hb.integrable_dot_mulVec hpos.2.1 hw.2.1
  have h0' : ∫ x in U, dot (V x) ((b x).mulVec (G x)) = 0 := by
    rw [← h0]
    exact integral_congr_ae (Eventually.of_forall fun x => dot_comm_aux _ _)
  have hle : ∀ᵐ x ∂(volume.restrict U), euclideanSq (V x) ≤ dot (V x) ((b x).mulVec (G x)) := by
    filter_upwards [hV] with x hx
    rw [hx]
    by_cases hxM : M < w x
    · have : x ∈ {y | M < w y} := hxM
      rw [indicator_of_mem this]
      exact (hb.elliptic x (G x)).1
    · have : x ∉ {y | M < w y} := hxM
      rw [indicator_of_notMem this]
      simp [euclideanSq, dot]
  have hVI : Integrable (fun x => euclideanSq (V x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp hpos.2.1
  have hint : ∫ x in U, euclideanSq (V x) ≤ 0 := by
    rw [← h0']
    exact integral_mono_ae hVI hI hle
  have hz : (fun x => euclideanSq (V x)) =ᵐ[volume.restrict U] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => euclideanSq_nonneg _) hVI).1
      (le_antisymm hint (integral_nonneg fun x => euclideanSq_nonneg _))
  have hV0 : ∀ᵐ x ∂(volume.restrict U), V x = 0 :=
    hz.mono fun x hx => eq_zero_of_euclideanSq_eq_zero_aux hx
  -- Poincaré in `H¹₀(U)`
  obtain ⟨K, -, hK⟩ := exists_poincare_eLpNorm_le_of_H01 hUb
  have hP := hK _ _ hpos
  have hn : eLpNorm (fun x => euclideanNorm (V x)) 2 (volume.restrict U) = 0 := by
    rw [eLpNorm_congr_ae (g := fun _ => (0 : ℝ)) (hV0.mono fun x hx => by
      show euclideanNorm (V x) = (0 : ℝ)
      rw [hx]
      simp [euclideanNorm, euclideanSq, dot])]
    simp
  rw [hn, mul_zero] at hP
  have hz' := (eLpNorm_eq_zero_iff two_ne_zero).1
    (le_antisymm hP zero_le)
  filter_upwards [hz'] with x hx
  have : max (w x - M) 0 = 0 := hx
  linarith [le_max_left (w x - M) 0]

/-- **Localization of a weak gradient to `ℝ^d`.** If `f` and `F` vanish outside a bounded set `U`,
are locally integrable on `ℝ^d`, and `∇f = F` weakly in an open set `V ⊇ Ū`, then `∇f = F` weakly in
`ℝ^d`: a test function `φ` agrees near `Ū` with `χφ`, `χ` a cut-off equal to `1` near `Ū` with
support in `V`. -/
theorem hasWeakGradient_univ_of_vanishing_off {U V : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (hVo : IsOpen V) (hUV : closure U ⊆ V) {f : Vec d → ℝ} {F : Vec d → Vec d}
    (hf : LocallyIntegrable f volume) (hF : ∀ k, LocallyIntegrable (fun x => F x k) volume)
    (h0 : ∀ x, x ∉ U → f x = 0 ∧ F x = 0) (h : HasWeakGradient V f F) :
    HasWeakGradient univ f F := by
  obtain ⟨χ, hχs, hχc, hχV, -, hχ1⟩ :=
    exists_cutoff_of_isCompact hVo hUb.isCompact_closure hUV
  intro k
  refine ⟨hf.locallyIntegrableOn univ, (hF k).locallyIntegrableOn univ, fun φ hφ => ?_⟩
  have hψ : IsSpatialTest V (fun x => χ x * φ x) :=
    ⟨hχs.mul hφ.1, hχc.mul_right, tsupport_mul_subset_left.trans hχV⟩
  have H := (h k).2.2 _ hψ
  have hd : ∀ x, f x * coordinateDerivative k (fun x => χ x * φ x) x =
      f x * coordinateDerivative k φ x := fun x => by
    by_cases hx : x ∈ U
    · have hev : (fun x => χ x * φ x) =ᶠ[𝓝 x] φ := by
        filter_upwards [hχ1 x (subset_closure hx)] with y hy
        rw [hy, one_mul]
      simp only [coordinateDerivative]
      rw [hev.fderiv_eq]
    · rw [(h0 x hx).1, zero_mul, zero_mul]
  have hv : ∀ x, F x k * (χ x * φ x) = F x k * φ x := fun x => by
    by_cases hx : x ∈ U
    · rw [(hχ1 x (subset_closure hx)).self_of_nhds, one_mul]
    · rw [(h0 x hx).2]
      simp
  have hUV' : U ⊆ V := subset_closure.trans hUV
  have e1 : ∫ x in V, f x * coordinateDerivative k (fun x => χ x * φ x) x =
      ∫ x in univ, f x * coordinateDerivative k φ x := by
    rw [Measure.restrict_univ, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hd x, (h0 x fun h => hx (hUV' h)).1, zero_mul]]
    exact integral_congr_ae (Eventually.of_forall hd)
  have e2 : ∫ x in V, F x k * (χ x * φ x) = ∫ x in univ, F x k * φ x := by
    rw [Measure.restrict_univ, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hv x, (h0 x fun h => hx (hUV' h)).2]
      simp]
    exact integral_congr_ae (Eventually.of_forall hv)
  rw [← e1, ← e2]
  exact H

/-- The zero extension of an `L²(U)` function is locally integrable on `ℝ^d`. -/
theorem locallyIntegrable_indicator {U : Set (Vec d)} (hU : MeasurableSet U) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) : LocallyIntegrable (U.indicator u) volume :=
  ((memLp_indicator_iff_restrict hU).2 hu).locallyIntegrable (by norm_num)

/-- **L-H01, localized.** Let `U` be a bounded Lipschitz domain and `V` an open set with `Ū ⊆ V`
(for instance `V = B_R` with `R` larger than the radius of `U` about `0`). If `u ∈ H¹(V ∩ U)` with
weak gradient `g` and `u = 0` on `V ∩ ∂U` (`VanishesOnFrontierWithin V U u g`), then
`u ∈ H¹₀(U)`. -/
theorem H01_of_vanishesOnFrontierWithin {U V : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (hVo : IsOpen V) (hUV : closure U ⊆ V) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : H1 (V ∩ U) u g) (hv : VanishesOnFrontierWithin V U u g) :
    H01 U u g := by
  have hVU : V ∩ U = U := inter_eq_right.2 (subset_closure.trans hUV)
  rw [hVU] at hu
  have hUm : MeasurableSet U := hU.1.measurableSet
  refine H01_of_isLipschitzDomain hU hUb hu ?_
  refine hasWeakGradient_univ_of_vanishing_off hUb hVo hUV (locallyIntegrable_indicator hUm hu.1)
    (fun k => ?_) (fun x hx => ⟨indicator_of_notMem hx _, indicator_of_notMem hx _⟩) hv
  have e : (fun x => U.indicator g x k) = U.indicator (fun x => g x k) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [e]
  exact locallyIntegrable_indicator hUm (memLp_pi_iff.1 hu.2.1 k)

/-- **L-H01, localized, for a bounded `C^{1,γ}` domain** (the form of Theorem 3.26).

Filled gap (L-H01, ruling 2026-12-10T03:10Z). -/
theorem H01_of_isCkAlphaDomain_of_vanishesOnFrontierWithin {U V : Set (Vec d)} {γ : NNReal}
    (hU : IsCkAlphaDomain 1 γ U) (hUb : Bornology.IsBounded U) (hVo : IsOpen V)
    (hUV : closure U ⊆ V) {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H1 (V ∩ U) u g)
    (hv : VanishesOnFrontierWithin V U u g) : H01 U u g :=
  H01_of_vanishesOnFrontierWithin (isLipschitzDomain_of_isCkAlphaDomain_one hU) hUb hVo hUV hu hv

/-- **Uniqueness for the Dirichlet problem, localized.** On a bounded Lipschitz domain `U` with
`Ū ⊆ V`, `V` open: a solution `w ∈ H¹(V ∩ U)` of `-∇·(b∇w) = 0` in `V ∩ U` with `w = 0` on
`V ∩ ∂U` vanishes almost everywhere in `U`, with its gradient. Standard fact used by AKM (3.114) at
large scales. -/
theorem ae_eq_zero_of_vanishesOnFrontierWithin [NeZero d] {U V : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) (hVo : IsOpen V)
    (hUV : closure U ⊆ V) {Λ : ℝ} {b : Vec d → Mat d} (hb : IsSymmetricEllipticField Λ b)
    {w : Vec d → ℝ} {G : Vec d → Vec d} (hw : H1 (V ∩ U) w G)
    (hv : VanishesOnFrontierWithin V U w G)
    (hdiv : HasWeakDivergence (V ∩ U) (fun x => (b x).mulVec (G x)) (fun _ => 0)) :
    w =ᵐ[volume.restrict U] 0 ∧ G =ᵐ[volume.restrict U] 0 := by
  have hVU : V ∩ U = U := inter_eq_right.2 (subset_closure.trans hUV)
  rw [hVU] at hdiv
  exact ae_eq_zero_of_H01_of_hasWeakDivergence hUb hb
    (H01_of_vanishesOnFrontierWithin hU hUb hVo hUV hw hv) hdiv

/-- **Weak maximum principle, localized.** On a bounded Lipschitz domain `U` with `Ū ⊆ V`, `V`
open: let `w ∈ H¹(V ∩ U)` solve `-∇·(b∇w) = 0` in `V ∩ U`, and let `M ∈ ℝ` be such that
`(w - M)₊ = 0` on `V ∩ ∂U`, with the gradient `1_{w > M} ∇w` of the truncation
(`VanishesOnFrontierWithin V U (w - M)₊ (1_{w > M} ∇w)`). Then `w ≤ M` almost everywhere in `U`.
Standard fact used by AKM (3.114) at large scales. -/
theorem ae_le_of_vanishesOnFrontierWithin_posPart [NeZero d] {U V : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) (hVo : IsOpen V)
    (hUV : closure U ⊆ V) {Λ : ℝ} {b : Vec d → Mat d} (hb : IsSymmetricEllipticField Λ b)
    {w : Vec d → ℝ} {G : Vec d → Vec d} (hw : H1 (V ∩ U) w G)
    (hdiv : HasWeakDivergence (V ∩ U) (fun x => (b x).mulVec (G x)) (fun _ => 0)) (M : ℝ)
    (hv : VanishesOnFrontierWithin V U (fun x => max (w x - M) 0)
      (fun x => {y | M < w y}.indicator G x)) :
    ∀ᵐ x ∂(volume.restrict U), w x ≤ M := by
  have hVU : V ∩ U = U := inter_eq_right.2 (subset_closure.trans hUV)
  rw [hVU] at hw hdiv
  have hfin : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  set W := toH1FunctionOn hw.1 (fun i => memLp_pi_iff.1 hw.2.1 i) hw.2.2 with hW
  set P := PDE.Ch4Infra.positivePartOpen hU.1 W M
    (PDE.Ch4Infra.memL2On_positivePart_of_finite W hfin M) with hPdef
  have hP : H1 U (fun x => max (w x - M) 0) (fun x => {y | M < w y}.indicator G x) := by
    refine ⟨P.memL2, memLp_pi_iff.2 fun i => P.gradMemL2 i, fun i =>
      ⟨PDE.Ch4Infra.locallyIntegrableOn_of_memL2On P.memL2,
        PDE.Ch4Infra.locallyIntegrableOn_of_memL2On (P.gradMemL2 i), fun φ hφ => ?_⟩⟩
    have := P.hasWeakGradient i φ hφ.1 hφ.2.1 hφ.2.2
    simp only [coordinateDerivative, unitVector, PDE.basisVec] at this ⊢
    exact this
  have hH := H01_of_vanishesOnFrontierWithin hU hUb hVo hUV (by rwa [hVU]) hv
  exact ae_le_of_H01_posPart hU.1 hUb hb hw hdiv M hH

end LipschitzDirichlet


end QSH
