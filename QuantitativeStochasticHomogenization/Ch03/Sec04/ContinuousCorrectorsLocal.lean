import QuantitativeStochasticHomogenization.Ch11.Sec04.BallHolder
import QuantitativeStochasticHomogenization.Ch06.Sec02.MollifierConv
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare
import QuantitativeStochasticHomogenization.Ch01.Sec05.HarmonicInterior
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization

/-!
# Continuous corrector potentials: local facts

Library FILL for homogenization data with continuous and jointly measurable corrector potentials
(used by Lemma 9.18, (9.73) and Theorem 8.20, which ask for continuous potentials and for joint
measurability of `(a, x) ↦ φ_e(a, x)`). This file has the facts at one realization `a`, and the
measurable formula.

* `tendsto_mollifierConv_of_continuousOn`: if `u = v` a.e. on an open set where `v` is
  continuous, then `ζ_ε ∗ u (x) → v(x)` along `ε = 1/(n+1)` at every point of the set.
* `lineMollified ε g x = ∫₀¹ (ζ_ε ∗ g)(t x) · x dt`. If `∇u = g` weakly on `ℝ^d`, it equals
  `ζ_ε ∗ u (x) - ζ_ε ∗ u (0)` (`lineMollified_eq`); it is jointly measurable in `(a, x)` when `g`
  is (`measurable_lineMollified`). It uses the gradient only, so it is measurable in `a` even
  though the potential carries no measurability in `a`.
* `exists_continuous_tendsto_mollifierConv`: if `x ↦ e·x + u(x)` is `a`-harmonic on `ℝ^d` and
  `u, ∇u ∈ L²_loc`, then `u` has a continuous representative `w` and `ζ_ε ∗ u (x) → w(x)` at every
  `x`. Local continuity is the interior Hölder estimate `exists_ball_holder` (De Giorgi–Nash–Moser,
  `d ≥ 2`) on the balls `B_{2(n+1)}`.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Euclidean balls -/

private theorem euclideanNorm_nonneg_cc (v : Vec d) : 0 ≤ euclideanNorm v := Real.sqrt_nonneg _

private theorem abs_apply_le_euclideanNorm_cc (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  show v i ^ 2 ≤ ∑ j, v j * v j
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)

private theorem norm_le_euclideanNorm_cc (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg_cc v)).mpr fun i => by
    rw [Real.norm_eq_abs]; exact abs_apply_le_euclideanNorm_cc v i

private theorem euclideanNorm_sub_comm_cc (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  simp only [euclideanNorm, euclideanSq, dot, Pi.sub_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem euclideanNorm_zero_cc : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private theorem continuous_euclideanNorm_cc : Continuous (euclideanNorm : Vec d → ℝ) := by
  show Continuous fun x : Vec d => Real.sqrt (∑ i, x i * x i)
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))

private theorem continuous_dot_cc (e : Vec d) : Continuous fun x : Vec d => dot e x := by
  unfold dot; fun_prop

private theorem isOpen_ball_cc (z : Vec d) (r : ℝ) : IsOpen (ball z r) :=
  isOpen_lt (continuous_euclideanNorm_cc.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem ball_subset_metricBall_cc (z : Vec d) (r : ℝ) : ball z r ⊆ Metric.ball z r :=
  fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_euclideanNorm_cc _).trans_lt hy

private theorem isCompact_closedEuclideanBall_cc (x : Vec d) (r : ℝ) :
    IsCompact {y : Vec d | euclideanNorm (y - x) ≤ r} :=
  (isCompact_closedBall x r).of_isClosed_subset
    (isClosed_le (continuous_euclideanNorm_cc.comp (continuous_id.sub continuous_const))
      continuous_const)
    fun y hy => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_le_euclideanNorm_cc _).trans hy

/-! ## Convergence of mollifications at points of continuity -/

/-- **Mollifications converge at points of continuity.** If `u = v` almost everywhere on an open
set `U` and `v` is continuous on `U`, then `ζ_ε ∗ u (x) → v(x)` along `ε = 1/(n+1)` for every
`x ∈ U`. -/
theorem tendsto_mollifierConv_of_continuousOn {u v : Vec d → ℝ} {U : Set (Vec d)}
    (hU : IsOpen U) (hv : ContinuousOn v U) (huv : ∀ᵐ y ∂volume, y ∈ U → u y = v y)
    {x : Vec d} (hx : x ∈ U) :
    Tendsto (fun n : ℕ => mollifierConv (1 / ((n : ℝ) + 1)) u x) atTop (𝓝 (v x)) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU x hx
  have hcont : ContinuousAt v x := hv.continuousAt (hU.mem_nhds hx)
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨ρ, hρ, hρv⟩ := Metric.continuousAt_iff.1 hcont (η / 2) (half_pos hη)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hρ hδ)
  refine ⟨N, fun n hn => ?_⟩
  have hε : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
  have hεN : 1 / ((n : ℝ) + 1) < min ρ δ := by
    refine lt_of_le_of_lt ?_ hN
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  set ε := 1 / ((n : ℝ) + 1) with hεdef
  have hερ : ε < ρ := hεN.trans_le (min_le_left _ _)
  have hεδ : ε < δ := hεN.trans_le (min_le_right _ _)
  have hsub : ∀ y, euclideanNorm (y - x) < δ → y ∈ U := fun y hy =>
    hδU (ball_subset_metricBall_cc x δ hy)
  have hsupp : ∀ y, ¬ euclideanNorm (y - x) < ε → scaledMollifier ε (x - y) = 0 := fun y hy =>
    scaledMollifier_eq_zero_of_le hε (by rw [euclideanNorm_sub_comm_cc]; exact not_lt.1 hy)
  have heq : mollifierConv ε u x = mollifierConv ε v x := by
    unfold mollifierConv
    refine integral_congr_ae ?_
    filter_upwards [huv] with y hy
    by_cases hyU : y ∈ U
    · rw [hy hyU]
    · have hyε : ¬ euclideanNorm (y - x) < ε := fun h => hyU (hsub y (h.trans hεδ))
      rw [hsupp y hyε, zero_mul, zero_mul]
  have hKU : {y : Vec d | euclideanNorm (y - x) ≤ ε} ⊆ U := fun y hy =>
    hsub y (lt_of_le_of_lt hy hεδ)
  have hvint : IntegrableOn v (ball x ε) :=
    ((hv.mono hKU).integrableOn_compact (isCompact_closedEuclideanBall_cc x ε)).mono_set
      fun y (hy : euclideanNorm (y - x) < ε) => show euclideanNorm (y - x) ≤ ε from hy.le
  rw [Real.dist_eq, heq, mollifierConv_sub_const hε hvint (v x)]
  calc |∫ y, scaledMollifier ε (x - y) * (v y - v x)|
      ≤ ∫ y, scaledMollifier ε (x - y) * (η / 2) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((integrable_scaledMollifier_sub hε x).mul_const _) ?_
        refine Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (scaledMollifier_nonneg hε _)]
        by_cases hy : euclideanNorm (y - x) < ε
        · refine mul_le_mul_of_nonneg_left ?_ (scaledMollifier_nonneg hε _)
          have hdist : dist y x < ρ := by
            rw [dist_eq_norm]
            exact (norm_le_euclideanNorm_cc _).trans_lt (hy.trans hερ)
          have h := hρv hdist
          rw [Real.dist_eq] at h
          exact h.le
        · rw [hsupp y hy, zero_mul, zero_mul]
    _ = η / 2 := by rw [integral_mul_const, integral_scaledMollifier_sub hε, one_mul]
    _ < η := half_lt_self hη

/-! ## The line integral of the mollified gradient -/

/-- The line integral of the mollified field `g` along the segment from `0` to `x`:
`∫₀¹ (ζ_ε ∗ g)(t x) · x dt`. -/
def lineMollified (ε : ℝ) (g : Vec d → Vec d) (x : Vec d) : ℝ :=
  ∫ t in (0 : ℝ)..1, ∑ k, x k * mollifierConv ε (fun y => g y k) (t • x)

/-- **The line integral recovers the mollified potential.** If `∇u = g` weakly on `ℝ^d` and `u`
is locally integrable, then `∫₀¹ (ζ_ε ∗ g)(t x) · x dt = ζ_ε ∗ u (x) - ζ_ε ∗ u (0)`. -/
theorem lineMollified_eq {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hloc : LocallyIntegrable u volume) (hu : HasWeakGradient Set.univ u g) (x : Vec d) :
    lineMollified ε g x = mollifierConv ε u x - mollifierConv ε u 0 := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (mollifierConv ε u) := contDiff_mollifierConv hε hloc
  have hdiff : Differentiable ℝ (mollifierConv ε u) := hf.differentiable (by simp)
  have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ => mollifierConv ε u (s • x))
      (fderiv ℝ (mollifierConv ε u) (t • x) x) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    exact (hdiff (t • x)).hasFDerivAt.comp_hasDerivAt t h1
  have hx : x = ∑ k, x k • unitVector k := by
    funext i
    simp [unitVector, Finset.sum_apply, Pi.single_apply]
  have hcoord : ∀ z : Vec d, fderiv ℝ (mollifierConv ε u) z x =
      ∑ k, x k * mollifierConv ε (fun y => g y k) z := by
    intro z
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul,
      ← congrFun (coordinateDerivative_mollifierConv_of_hasWeakGradient hε hu k) z]
    rfl
  have hcontd : Continuous fun t : ℝ => fderiv ℝ (mollifierConv ε u) (t • x) x :=
    ((hf.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const
  unfold lineMollified
  rw [show (fun t : ℝ => ∑ k, x k * mollifierConv ε (fun y => g y k) (t • x)) =
      fun t => fderiv ℝ (mollifierConv ε u) (t • x) x from funext fun t => (hcoord _).symm,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
      (hcontd.intervalIntegrable 0 1), one_smul, zero_smul]

/-- **Joint measurability of the line integral.** If `(a, x) ↦ g a x` is measurable, so is
`(a, x) ↦ ∫₀¹ (ζ_ε ∗ g a)(t x) · x dt`. -/
theorem measurable_lineMollified {A : Type*} [MeasurableSpace A] (ε : ℝ)
    {g : A → Vec d → Vec d} (hg : Measurable fun p : A × Vec d => g p.1 p.2) :
    Measurable fun p : A × Vec d => lineMollified ε (g p.1) p.2 := by
  have hζ : Continuous (scaledMollifier ε : Vec d → ℝ) := contDiff_scaledMollifier.continuous
  have hin : ∀ k : Fin d, Measurable fun q : (A × Vec d) × ℝ =>
      mollifierConv ε (fun y => g q.1.1 y k) (q.2 • q.1.2) := by
    intro k
    have hgk : Measurable fun r : ((A × Vec d) × ℝ) × Vec d => g r.1.1.1 r.2 k :=
      (measurable_pi_apply k).comp
        (hg.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd))
    have hF : Measurable fun r : ((A × Vec d) × ℝ) × Vec d =>
        scaledMollifier ε (r.1.2 • r.1.1.2 - r.2) * g r.1.1.1 r.2 k :=
      (hζ.measurable.comp (by fun_prop)).mul hgk
    exact hF.stronglyMeasurable.integral_prod_right'.measurable
  have hsum : Measurable fun q : (A × Vec d) × ℝ =>
      ∑ k, q.1.2 k * mollifierConv ε (fun y => g q.1.1 y k) (q.2 • q.1.2) :=
    Finset.measurable_sum _ fun k _ =>
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)).mul (hin k)
  have hI := (hsum.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
  have heq : (fun p : A × Vec d => lineMollified ε (g p.1) p.2) = fun p =>
      ∫ t in Ioc (0 : ℝ) 1, ∑ k, p.2 k * mollifierConv ε (fun y => g p.1 y k) (t • p.2) := by
    funext p
    exact intervalIntegral.integral_of_le zero_le_one
  rw [heq]
  exact hI

/-! ## Continuous representatives of corrected potentials -/

/-- **A continuous representative on balls.** If `x ↦ e·x + u(x)` is `a`-harmonic on `ℝ^d`
with `∇u = g` and `u, g ∈ L²_loc`, then on every ball `B_r` the function `u` agrees a.e. with a
function continuous on `B_r`: the interior Hölder estimate `exists_ball_holder` on `B_{2r}`. -/
theorem exists_continuousOn_ball (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (e : Vec d) {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : HasWeakGradient Set.univ u g)
    (hL2 : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball 0 R)) ∧
      MemLp g 2 (volume.restrict (ball 0 R)))
    (hdiv : HasWeakDivergence Set.univ (fun x => (a x).mulVec (e + g x)) (fun _ => 0))
    {r : ℝ} (hr : 0 < r) :
    ∃ v : Vec d → ℝ, ContinuousOn v (ball 0 r) ∧ ∀ᵐ x ∂volume, x ∈ ball 0 r → u x = v x := by
  obtain ⟨β, C, hβ, -, -, hhol⟩ := exists_ball_holder hd hΛ
  have h2r : 0 < 2 * r := by positivity
  have hbdd : Bornology.IsBounded (ball (0 : Vec d) (2 * r)) :=
    Metric.isBounded_ball.subset (ball_subset_metricBall_cc 0 (2 * r))
  have hu' : H1 (ball 0 (2 * r)) u g :=
    ⟨(hL2 _ h2r).1, (hL2 _ h2r).2, hasWeakGradient_mono (subset_univ _) hu⟩
  have hU : H1 (ball 0 (2 * r)) (fun x => dot e x + u x) (fun x => e + g x) :=
    (H1.linear hbdd e).add hu'
  obtain ⟨V, hVae, -, hVhol⟩ := hhol a 0 (2 * r) h2r _ _ hU
    (TwoScale.hasWeakDivergence_mono (subset_univ _) hdiv)
  have hrr : 2 * r / 2 = r := by ring
  rw [hrr] at hVae hVhol
  set M := scalarRms volume (ball (0 : Vec d) (2 * r)) (fun x => dot e x + u x)
  have hVc : ContinuousOn V (ball 0 r) := by
    intro b hb
    have hh : Tendsto (fun y => C * (euclideanNorm (y - b) / (2 * r)) ^ β * M) (𝓝 b)
        (𝓝 (C * (euclideanNorm (b - b) / (2 * r)) ^ β * M)) := by
      refine ((Tendsto.rpow_const ?_ (Or.inr hβ.le)).const_mul C).mul_const M
      exact ((continuous_euclideanNorm_cc.comp (continuous_id.sub continuous_const)).div_const
        _).tendsto b
    rw [sub_self, euclideanNorm_zero_cc, zero_div, Real.zero_rpow hβ.ne', mul_zero,
      zero_mul] at hh
    have h0 : Tendsto (fun y => V y - V b) (𝓝[ball 0 r] b) (𝓝 0) :=
      squeeze_zero_norm' (eventually_nhdsWithin_of_forall fun y hy => by
        rw [Real.norm_eq_abs]; exact hVhol y hy b hb) (hh.mono_left nhdsWithin_le_nhds)
    exact tendsto_sub_nhds_zero_iff.1 h0
  refine ⟨fun x => V x - dot e x, hVc.sub (continuous_dot_cc e).continuousOn, ?_⟩
  filter_upwards [hVae] with x hx hxb
  rw [hx hxb]
  ring

/-- **A continuous representative and pointwise convergence of mollifications.** If
`x ↦ e·x + u(x)` is `a`-harmonic on `ℝ^d` with `∇u = g` and `u, g ∈ L²_loc`, then `u` has a
continuous representative `w`, and `ζ_ε ∗ u (x) → w(x)` along `ε = 1/(n+1)` at every `x`. -/
theorem exists_continuous_tendsto_mollifierConv (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) (e : Vec d) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : HasWeakGradient Set.univ u g)
    (hL2 : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball 0 R)) ∧
      MemLp g 2 (volume.restrict (ball 0 R)))
    (hdiv : HasWeakDivergence Set.univ (fun x => (a x).mulVec (e + g x)) (fun _ => 0)) :
    ∃ w : Vec d → ℝ, Continuous w ∧ u =ᵐ[volume] w ∧
      ∀ x, Tendsto (fun n : ℕ => mollifierConv (1 / ((n : ℝ) + 1)) u x) atTop (𝓝 (w x)) := by
  choose v hvc hvae using fun n : ℕ =>
    exists_continuousOn_ball hd hΛ a e hu hL2 hdiv (r := (n : ℝ) + 1) (by positivity)
  have hlim : ∀ (n : ℕ) x, x ∈ ball (0 : Vec d) ((n : ℝ) + 1) →
      Tendsto (fun m : ℕ => mollifierConv (1 / ((m : ℝ) + 1)) u x) atTop (𝓝 (v n x)) :=
    fun n x hx => tendsto_mollifierConv_of_continuousOn (isOpen_ball_cc _ _) (hvc n) (hvae n) hx
  let N : Vec d → ℕ := fun x => ⌈euclideanNorm x⌉₊
  have hN : ∀ x, x ∈ ball (0 : Vec d) ((N x : ℝ) + 1) := fun x => by
    show euclideanNorm (x - 0) < _
    rw [sub_zero]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  let w : Vec d → ℝ := fun x => v (N x) x
  have hw : ∀ (n : ℕ) x, x ∈ ball (0 : Vec d) ((n : ℝ) + 1) → w x = v n x := fun n x hx =>
    tendsto_nhds_unique (hlim (N x) x (hN x)) (hlim n x hx)
  refine ⟨w, ?_, ?_, fun x => hlim (N x) x (hN x)⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    have hcon : ContinuousOn w (ball 0 ((N x : ℝ) + 1)) :=
      (hvc (N x)).congr fun y hy => hw (N x) y hy
    exact hcon.continuousAt ((isOpen_ball_cc _ _).mem_nhds (hN x))
  · filter_upwards [ae_all_iff.2 hvae] with x hx
    rw [hx (N x) (hN x), hw (N x) x (hN x)]

end QSH
