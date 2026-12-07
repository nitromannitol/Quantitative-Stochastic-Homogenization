import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma613
import QuantitativeStochasticHomogenization.Ch06.Sec03.SkewFluxRepresentation
import QuantitativeStochasticHomogenization.Ch06.Sec02.Theorem64
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleConstants

/-!
# Section 6.3: the boundary layer bound of Theorem 6.15

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, the proof of Theorem 6.15 (Exercise 6.16): the bound of
`‖|η rowDiv M + M ∇η|‖_{L²(U)}`, `M = ε ∑_k (ζ_ε ∗ ∂_k u) S^ε_{e_k}` (`skewFluxField`),
`η = boundaryLayerCutoff U R(ε)`, by the layer norms of the correctors.

`exists_eLpNorm_cutoff_skewFlux_le`: for `α < 1`, `d ≥ 2`, a bounded Lipschitz domain `U` and the
data of `theorem_6_15_statement` the `L²(U)` norm of that field is at most
`C · boundaryLayerBound d ε p α γ (boundaryLayerFluxX U ε p S) (1 + boundaryLayerCorrectorGradX U ε p Dφ)`
times the norm of `u` in `W^{1+α,p}(ℝ^d)`.

The route is that of Lemma 6.13 (`Lemma613.lean`) with `φ → S` and `|∇φ| → 1 + |∇φ|`. On the
open layer `L = {x ∈ U : dist(x, ∂U) < 3R(ε)}` (outside it the field vanishes), by (6.6),
`|rowDiv M| ≤ 2Λ ∑_k |g_k| (1 + |∇φ_{e_k}(·/ε)|) + ε ∑_{k,i,j} |S^ε_{e_k, ij}| |∇g_k|`,
`g_k = ζ_ε ∗ ∂_k u`, `|M ∇η| ≤ C (ε/R) ∑_{k,i,j} |S^ε_{e_k, ij}| |g_k|` (`euclideanNorm_cutoff_skewFlux_le`).
Each term is bounded in `L²(L)` by the two estimates of Lemma 6.9 combined with (6.49)
(`exists_eLpNorm_boundaryLayer_mul_le`). The constant `1` has layer lattice norm at most `C`:
`exists_latticeLqNorm_one_boundaryLayer_le` is the lattice count of the layer
(`latticeLqNorm_one_cubeThickening_boundaryLayer_le`) for small `R` and the volume of a ball for
`R` bounded below.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The constant `1` on the layer -/

/-- The normalized `L²` mean norm of the constant `1` on a cube is `1`. -/
theorem cubeMeanL2_fun_one {ε : ℝ} (hε : 0 < ε) (z : Vec d) :
    cubeMeanL2 ε (fun _ => (1 : ℝ)) z = 1 := by
  have hpos : 0 < volume (cube z (2 * ε)) := by
    rw [volume_cube_eq_ofReal_pow]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by linarith)) _
  have hlt : volume (cube z (2 * ε)) < ⊤ := by
    rw [volume_cube_eq_ofReal_pow]
    exact (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn (cube z (2 * ε))) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top hpos hlt
  rw [cubeMeanL2, PDE.eLpMeanNormOn,
    eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero _), measure_univ]
  simp

/-- The lattice count of the layer is at most the volume of a ball containing `U`, `ε ≤ 1`: the
cubes of the lattice points of `(boundaryLayer U r) + ε □₀` are disjoint and lie in the ball. -/
private theorem latticeCount_cubeThickening_boundaryLayer_le_ball {U : Set (Vec d)} {R₀ r ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hUR : U ⊆ Metric.ball (0 : Vec d) R₀) :
    ENNReal.ofReal (ε ^ d) *
        ∑' _ : {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening (boundaryLayer U r) ε},
          (1 : ℝ≥0∞) ≤ volume (Metric.ball (0 : Vec d) (R₀ + 1)) := by
  set ι := {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening (boundaryLayer U r) ε}
    with hι
  have hdisj : Pairwise (Function.onFun Disjoint fun a : ι => cube (ε • latticeShift a.1) ε) := by
    intro a b hab
    refine Set.disjoint_left.2 fun x hxa hxb => ?_
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hab'
    have h1 : (1 : ℝ) ≤ |((a.1 i : ℤ) : ℝ) - ((b.1 i : ℤ) : ℝ)| := by
      have := Int.one_le_abs (sub_ne_zero.2 hi)
      exact_mod_cast this
    have h2 : |x i - ε * ((a.1 i : ℤ) : ℝ)| < ε / 2 := hxa i
    have h3 : |x i - ε * ((b.1 i : ℤ) : ℝ)| < ε / 2 := hxb i
    obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
    obtain ⟨h3a, h3b⟩ := abs_lt.1 h3
    rcases le_abs'.1 h1 with h | h
    · have := mul_le_mul_of_nonneg_left h hε.le
      linarith
    · have := mul_le_mul_of_nonneg_left h hε.le
      linarith
  have hunion : (⋃ a : ι, cube (ε • latticeShift a.1) ε) ⊆ Metric.ball (0 : Vec d) (R₀ + 1) := by
    intro x hx
    obtain ⟨a, hxa⟩ := Set.mem_iUnion.1 hx
    obtain ⟨y, hy, hzy⟩ := a.2
    have h1 := dist_lt_half_of_mem_cube hε hxa
    have h2 := dist_lt_half_of_mem_cube hε hzy
    have h3 := Metric.mem_ball.1 (hUR hy.1)
    rw [Metric.mem_ball]
    have h4 := dist_triangle x (ε • latticeShift a.1) y
    have h5 := dist_triangle x y 0
    linarith
  have hvol : volume (⋃ a : ι, cube (ε • latticeShift a.1) ε) =
      ENNReal.ofReal (ε ^ d) * ∑' _ : ι, (1 : ℝ≥0∞) := by
    rw [measure_iUnion hdisj fun a => measurableSet_cube_eq _ _]
    simp_rw [volume_cube_eq_ofReal_pow]
    rw [← ENNReal.tsum_mul_left, ENNReal.ofReal_pow hε.le]
    simp
  rw [← hvol]
  exact measure_mono hunion

/-- **The lattice norm of `1` on the layer**, for every `ε ∈ (0, 1/2]`: with `c` independent of `ε`,
`latticeLqNorm ε ((boundaryLayer U 3R) + ε □₀) q 1 ≤ (c (3R + ε))^{1/q}`. For `3R + ε` small this is
the lattice count of the layer; otherwise the count is at most the volume of a ball. -/
theorem exists_latticeLqNorm_one_boundaryLayer_le [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ q : ℝ, 0 ≤ q →
      latticeLqNorm ε (cubeThickening (boundaryLayer U (3 * boundaryLayerWidth d ε)) ε) q
          (fun _ => 1) ≤
        ENNReal.ofReal (c * (3 * boundaryLayerWidth d ε + ε)) ^ (1 / q) := by
  obtain ⟨r₀, C, hr₀, hC, h⟩ := latticeLqNorm_one_cubeThickening_boundaryLayer_le hU hb
  obtain ⟨R₀, hR₀⟩ := hb.subset_ball (0 : Vec d)
  have hVfin : volume (Metric.ball (0 : Vec d) (R₀ + 1)) ≠ ⊤ := measure_ball_lt_top.ne
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = (volume (Metric.ball (0 : Vec d) (R₀ + 1))).toReal := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by rw [hV]; exact ENNReal.toReal_nonneg
  refine ⟨C + V / r₀, by positivity, fun ε hε hε2 q hq => ?_⟩
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  by_cases hs : 3 * boundaryLayerWidth d ε + ε ≤ r₀
  · refine (h (3 * boundaryLayerWidth d ε) ε q (by positivity) hε hq hs).trans ?_
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by positivity)
    have : 0 ≤ V / r₀ * (3 * boundaryLayerWidth d ε + ε) := by positivity
    nlinarith
  · unfold latticeLqNorm
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hcnt := latticeCount_cubeThickening_boundaryLayer_le_ball (U := U)
      (r := 3 * boundaryLayerWidth d ε) hε (by linarith) hR₀
    have hVle : volume (Metric.ball (0 : Vec d) (R₀ + 1)) ≤
        ENNReal.ofReal ((C + V / r₀) * (3 * boundaryLayerWidth d ε + ε)) := by
      rw [← ENNReal.ofReal_toReal hVfin, ← hV]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : V ≤ V / r₀ * (3 * boundaryLayerWidth d ε + ε) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]
        exact mul_le_mul_of_nonneg_left (not_le.1 hs).le hV0
      have : 0 ≤ C * (3 * boundaryLayerWidth d ε + ε) := by positivity
      nlinarith
    simpa using hcnt.trans hVle

/-- **The layer norm of `1` is bounded**: `X¹` of the constant `1` (`boundaryLayerLatticeNorm`) is at
most `C(p, U, d)`, for every `ε ∈ (0, 1/2]`; here `ε ≤ 2 R(ε)` is used to turn `3R + ε ≤ 5R`
into the normalization by `R^{-(1/2 - 1/p)}`. -/
theorem exists_boundaryLayerLatticeNorm_one_le [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      boundaryLayerLatticeNorm U ε p (fun _ => 1) ≤ ENNReal.ofReal C := by
  obtain ⟨c, hc, h⟩ := exists_latticeLqNorm_one_boundaryLayer_le hU hb
  have hq := dualExponent_pos hp
  refine ⟨(5 * c) ^ (1 / dualExponent p), by positivity, fun ε hε hε2 => ?_⟩
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hRe := le_two_mul_boundaryLayerWidth (d := d) hε hε2
  have h1 := h ε hε hε2 (dualExponent p) hq.le
  unfold boundaryLayerLatticeNorm
  calc ENNReal.ofReal (boundaryLayerWidth d ε ^ (-(1 / dualExponent p))) *
        latticeLqNorm ε (cubeThickening (boundaryLayer U (3 * boundaryLayerWidth d ε)) ε)
          (dualExponent p) (fun _ => 1)
      ≤ ENNReal.ofReal (boundaryLayerWidth d ε ^ (-(1 / dualExponent p))) *
          ENNReal.ofReal (c * (3 * boundaryLayerWidth d ε + ε)) ^ (1 / dualExponent p) :=
        mul_le_mul' le_rfl h1
    _ ≤ ENNReal.ofReal (boundaryLayerWidth d ε ^ (-(1 / dualExponent p))) *
          ENNReal.ofReal (5 * c * boundaryLayerWidth d ε) ^ (1 / dualExponent p) := by
        refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ?_) (by positivity))
        nlinarith
    _ = ENNReal.ofReal ((5 * c) ^ (1 / dualExponent p)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
        congr 1
        have hRθ : 0 < boundaryLayerWidth d ε ^ (1 / dualExponent p) :=
          Real.rpow_pos_of_pos hR _
        rw [Real.mul_rpow (by positivity) hR.le, Real.rpow_neg hR.le]
        field_simp

/-! ## Entries of a matrix field -/

/-- The layer norm of one entry is at most that of the sum over the entries. -/
private theorem boundaryLayerLatticeNorm_entry_le {U : Set (Vec d)} {ε : ℝ} {p : ℝ≥0∞}
    (hp : 2 < p) (M : Vec d → Mat d) (i j : Fin d) :
    boundaryLayerLatticeNorm U ε p (cubeMeanL2 ε fun x => M x i j) ≤
      boundaryLayerLatticeNorm U ε p (cubeMeanL2Matrix ε M) := by
  unfold boundaryLayerLatticeNorm
  refine mul_le_mul' le_rfl (latticeLqNorm_mono (dualExponent_pos hp).le fun z => ?_)
  unfold cubeMeanL2Matrix
  exact (Finset.single_le_sum (f := fun j => cubeMeanL2 ε (fun x => M x i j) z)
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, cubeMeanL2 ε (fun x => M x i j) z)
    (fun _ _ => zero_le) (Finset.mem_univ i))

/-- `|A v| ≤ (∑_{ij} |A_{ij}|) |v|`. -/
theorem euclideanNorm_mulVec_le_sum_abs (A : Mat d) (v : Vec d) :
    euclideanNorm (A.mulVec v) ≤ (∑ i, ∑ j, |A i j|) * euclideanNorm v := by
  refine (euclideanNorm_le_sum_abs_coord _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  calc |A.mulVec v i| = |∑ j, A i j * v j| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * euclideanNorm v := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_apply_le_euclideanNorm v j) (abs_nonneg _)

/-! ## The pointwise bound -/

private theorem euclideanNorm_nonneg_lay (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

private theorem euclideanSq_nonneg_lay (x : Vec d) : 0 ≤ euclideanSq x :=
  by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem euclideanNorm_sub_le_lay (x y : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  have h := euclideanNorm_add_le x ((-1 : ℝ) • y)
  rw [euclideanNorm_smul_abs, neg_one_smul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul] at h
  exact h

private theorem euclideanNorm_finsetSum_le_lay {ι : Type*} (S : Finset ι) (v : ι → Vec d) :
    euclideanNorm (∑ n ∈ S, v n) ≤ ∑ n ∈ S, euclideanNorm (v n) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [euclideanNorm, euclideanSq, dot]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (euclideanNorm_add_le _ _).trans (add_le_add_right ih _)

private theorem euclideanNorm_mulVec_le_of_elliptic {Λ : ℝ} {B : Mat d} (hΛ : 0 ≤ Λ)
    (hB : B.transpose = B)
    (hell : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (B.mulVec ξ) ∧
      dot ξ (B.mulVec ξ) ≤ Λ * euclideanSq ξ) (v : Vec d) :
    euclideanNorm (B.mulVec v) ≤ Λ * euclideanNorm v :=
  TwoScale.euclideanNorm_mulVec_le_of_dot_le hB (fun ξ => (euclideanSq_nonneg_lay ξ).trans (hell ξ).1) hΛ
    (fun ξ => (hell ξ).2) v

/-- `S^ε_{e_k, ij} · |∇(ζ_ε ∗ ∂_k u)|`, the term of `ε S^ε_{e_k} ∇(ζ_ε ∗ ∂_k u)` in `rowDiv M`. -/
def skewFluxHessTerm (ε : ℝ) (S : Vec d → Vec d → Mat d) (Du : Vec d → Vec d) (k i j : Fin d)
    (x : Vec d) : ℝ :=
  rescaledFluxCorrector ε (S (unitVector k)) x i j *
    euclideanNorm (gradient (mollifierConv ε fun y => Du y k) x)

/-- `S^ε_{e_k, ij} · (ζ_ε ∗ ∂_k u)`, the entries of `M` (up to the factor `ε`). -/
def skewFluxPotTerm (ε : ℝ) (S : Vec d → Vec d → Mat d) (Du : Vec d → Vec d) (k i j : Fin d)
    (x : Vec d) : ℝ :=
  rescaledFluxCorrector ε (S (unitVector k)) x i j * mollifierConv ε (fun y => Du y k) x

/-- **The pointwise bound of `η rowDiv M + M ∇η`**: with `|a|, |ā| ≤ Λ`, (6.6) and `|∇η| ≤ C_g`,
`|η rowDiv M + M ∇η| ≤ ∑_k (2Λ |g_k| + 2Λ |∇φ_{e_k}(·/ε)| |g_k| +
  ∑_{ij} (ε |S^ε_{e_k, ij}| |∇g_k| + C_g ε |S^ε_{e_k, ij}| |g_k|))`, `g_k = ζ_ε ∗ ∂_k u`. -/
theorem euclideanNorm_cutoff_skewFlux_le {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}
    (hΛ : 0 ≤ Λ) (hsymm : aBar.transpose = aBar)
    (hell : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {η : Vec d → ℝ} (hη0 : ∀ y, 0 ≤ η y)
    (hη1 : ∀ y, η y ≤ 1) {Cg : ℝ} (hCg : ∀ y, euclideanNorm (gradient η y) ≤ Cg)
    (Du : Vec d → Vec d) (x : Vec d) :
    euclideanNorm (η x • skewFluxRowDiv ε Du D x +
        (skewFluxField ε Du D x).mulVec (gradient η x)) ≤
      ∑ k : Fin d, (2 * Λ * ‖mollifiedPartial ε Du k x‖ +
        2 * Λ * ‖boundaryLayerGradTerm ε D.Dφ Du k x‖ +
        ∑ i : Fin d, ∑ j : Fin d, (ε * ‖skewFluxHessTerm ε D.S Du k i j x‖ +
          Cg * ε * ‖skewFluxPotTerm ε D.S Du k i j x‖)) := by
  -- the vectors `(∇·S_{e_k})(·/ε)`
  have hv : ∀ k : Fin d, euclideanNorm ((a (ε⁻¹ • x)).mulVec
      (unitVector k + D.Dφ (unitVector k) (ε⁻¹ • x)) - aBar.mulVec (unitVector k)) ≤
      2 * Λ + 2 * Λ * euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x)) := by
    intro k
    have h1 := euclideanNorm_mulVec_le_of_elliptic hΛ (a.symmetric (ε⁻¹ • x))
      (a.elliptic (ε⁻¹ • x)) (unitVector k + D.Dφ (unitVector k) (ε⁻¹ • x))
    have h2 := euclideanNorm_mulVec_le_of_elliptic hΛ hsymm hell (unitVector k)
    have h3 := euclideanNorm_add_le (unitVector k) (D.Dφ (unitVector k) (ε⁻¹ • x))
    rw [euclideanNorm_unitVector] at h2 h3
    have h4 := euclideanNorm_sub_le_lay ((a (ε⁻¹ • x)).mulVec
      (unitVector k + D.Dφ (unitVector k) (ε⁻¹ • x))) (aBar.mulVec (unitVector k))
    have h5 : 0 ≤ Λ * euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x)) :=
      mul_nonneg hΛ (euclideanNorm_nonneg_lay _)
    have h6 := mul_le_mul_of_nonneg_left h3 hΛ
    linarith
  have hV1 : euclideanNorm (∑ k : Fin d, mollifiedPartial ε Du k x •
      ((a (ε⁻¹ • x)).mulVec (unitVector k + D.Dφ (unitVector k) (ε⁻¹ • x)) -
        aBar.mulVec (unitVector k))) ≤
      ∑ k : Fin d, (2 * Λ * ‖mollifiedPartial ε Du k x‖ +
        2 * Λ * ‖boundaryLayerGradTerm ε D.Dφ Du k x‖) := by
    refine (euclideanNorm_finsetSum_le_lay _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [euclideanNorm_smul_abs, ← Real.norm_eq_abs]
    have hgt : ‖boundaryLayerGradTerm ε D.Dφ Du k x‖ =
        euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x)) * ‖mollifiedPartial ε Du k x‖ := by
      rw [boundaryLayerGradTerm, norm_mul, Real.norm_of_nonneg (euclideanNorm_nonneg_lay _)]
    rw [hgt]
    have := mul_le_mul_of_nonneg_left (hv k) (norm_nonneg (mollifiedPartial ε Du k x))
    linarith
  have hV2 : euclideanNorm (∑ k : Fin d, (ε • rescaledFluxCorrector ε (D.S (unitVector k)) x).mulVec
      (gradient (mollifiedPartial ε Du k) x)) ≤
      ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, ε * ‖skewFluxHessTerm ε D.S Du k i j x‖ := by
    refine (euclideanNorm_finsetSum_le_lay _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (euclideanNorm_mulVec_le_sum_abs _ _).trans (le_of_eq ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, skewFluxHessTerm, norm_mul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hε, abs_of_nonneg (euclideanNorm_nonneg_lay _)]
    ring
  have hrd : euclideanNorm (skewFluxRowDiv ε Du D x) ≤
      ∑ k : Fin d, (2 * Λ * ‖mollifiedPartial ε Du k x‖ +
        2 * Λ * ‖boundaryLayerGradTerm ε D.Dφ Du k x‖) +
      ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, ε * ‖skewFluxHessTerm ε D.S Du k i j x‖ := by
    rw [skewFluxRowDiv_eq]
    exact (euclideanNorm_add_le _ _).trans (add_le_add hV1 hV2)
  have hη' : euclideanNorm (η x • skewFluxRowDiv ε Du D x) ≤
      euclideanNorm (skewFluxRowDiv ε Du D x) := by
    rw [euclideanNorm_smul_abs, abs_of_nonneg (hη0 x)]
    exact mul_le_of_le_one_left (euclideanNorm_nonneg_lay _) (hη1 x)
  -- the entries of `M`
  have hMij : ∀ i j : Fin d, |skewFluxField ε Du D x i j| ≤
      ∑ k : Fin d, ε * ‖skewFluxPotTerm ε D.S Du k i j x‖ := by
    intro i j
    rw [skewFluxField_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
    simp only [skewFluxPotTerm, norm_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    ring
  have hM : euclideanNorm ((skewFluxField ε Du D x).mulVec (gradient η x)) ≤
      ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, Cg * ε * ‖skewFluxPotTerm ε D.S Du k i j x‖ := by
    refine (euclideanNorm_mulVec_le_sum_abs _ _).trans ?_
    calc (∑ i, ∑ j, |skewFluxField ε Du D x i j|) * euclideanNorm (gradient η x)
        ≤ (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ε * ‖skewFluxPotTerm ε D.S Du k i j x‖) * Cg :=
          mul_le_mul (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hMij i j) (hCg x)
            (euclideanNorm_nonneg_lay _)
            (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
              Finset.sum_nonneg fun k _ => mul_nonneg hε.le (norm_nonneg _))
      _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, Cg * ε * ‖skewFluxPotTerm ε D.S Du k i j x‖ := by
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, Cg * ε * ‖skewFluxPotTerm ε D.S Du k i j x‖ :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  calc _ ≤ euclideanNorm (η x • skewFluxRowDiv ε Du D x) +
        euclideanNorm ((skewFluxField ε Du D x).mulVec (gradient η x)) := euclideanNorm_add_le _ _
    _ ≤ (∑ k : Fin d, (2 * Λ * ‖mollifiedPartial ε Du k x‖ +
          2 * Λ * ‖boundaryLayerGradTerm ε D.Dφ Du k x‖) +
        ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, ε * ‖skewFluxHessTerm ε D.S Du k i j x‖) +
        ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, Cg * ε * ‖skewFluxPotTerm ε D.S Du k i j x‖ :=
        add_le_add (hη'.trans hrd) hM
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        ring

/-! ## From pointwise bounds to `L²` bounds -/

private theorem aestronglyMeasurable_euclideanNorm_comp_lay {μ : Measure (Vec d)}
    {G : Vec d → Vec d} (h : ∀ i, AEStronglyMeasurable (fun x => G x i) μ) :
    AEStronglyMeasurable (fun x => euclideanNorm (G x)) μ := by
  have hsq : AEStronglyMeasurable (fun x => euclideanSq (G x)) μ := by
    unfold euclideanSq dot
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (h i).mul (h i)
  exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq

private theorem eLpNorm_norm_le_self_lay (f : Vec d → ℝ) (μ : Measure (Vec d)) :
    eLpNorm (fun x => ‖f x‖) 2 μ ≤ eLpNorm f 2 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact (eLpNorm_norm f hf).le
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

private theorem eLpNorm_const_mul_norm_le_lay {c : ℝ} (hc : 0 ≤ c) (f : Vec d → ℝ)
    (μ : Measure (Vec d)) :
    eLpNorm (fun x => c * ‖f x‖) 2 μ ≤ ENNReal.ofReal c * eLpNorm f 2 μ := by
  have h : (fun x => c * ‖f x‖) = c • fun x => ‖f x‖ := rfl
  rw [h, eLpNorm_const_smul, Real.enorm_eq_ofReal hc]
  exact mul_le_mul' le_rfl (eLpNorm_norm_le_self_lay f μ)

private theorem eLpNorm_sum_fun_le_lay {ι : Type*} (s : Finset ι) (g : ι → Vec d → ℝ)
    (μ : Measure (Vec d)) :
    eLpNorm (fun x => ∑ i ∈ s, g i x) 2 μ ≤ ∑ i ∈ s, eLpNorm (g i) 2 μ := by
  have h : (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, g i := by
    funext x
    simp [Finset.sum_apply]
  rw [h]
  exact eLpNorm_sum_le (by norm_num)

private theorem eLpNorm_add_fun_le_lay (f g : Vec d → ℝ) (μ : Measure (Vec d)) :
    eLpNorm (fun x => f x + g x) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ :=
  eLpNorm_add_le (f := f) (g := g) (by norm_num)

private theorem eLpNorm_add_add_le_lay (f g h : Vec d → ℝ) (μ : Measure (Vec d)) :
    eLpNorm (fun x => f x + g x + h x) 2 μ ≤
      eLpNorm f 2 μ + eLpNorm g 2 μ + eLpNorm h 2 μ := by
  have h1 : eLpNorm (fun x => f x + g x + h x) 2 μ ≤
      eLpNorm (fun x => f x + g x) 2 μ + eLpNorm h 2 μ :=
    eLpNorm_add_le (f := fun x => f x + g x) (g := h) (by norm_num)
  exact h1.trans (by gcongr; exact eLpNorm_add_fun_le_lay f g μ)

/-! ## The algebra of the last step -/

private theorem sum_mul_le_lay {ι : Type*} [Fintype ι] (c : ℝ≥0∞) (X : ι → ℝ≥0∞) (s : ℝ≥0∞)
    (f : ι → ℝ≥0∞) (h : ∀ k, f k ≤ c * X k * s) : ∑ k, f k ≤ c * (∑ k, X k) * s :=
  (Finset.sum_le_sum fun k _ => h k).trans
    (le_of_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum]))

private theorem sum_sum_le_lay (f : Fin d → Fin d → ℝ≥0∞) (c : ℝ≥0∞) (h : ∀ i j, f i j ≤ c) :
    ∑ i, ∑ j, f i j ≤ (d : ℝ≥0∞) * ((d : ℝ≥0∞) * c) :=
  calc _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, c :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = _ := by simp

private theorem ofReal_identity_three_lay {R ε C1 E : ℝ} {n : ℕ} (hR : 0 < R) (hε : 0 < ε)
    {Cη : ℝ} (hC1 : 0 ≤ C1) (hCη : 0 ≤ Cη) :
    ENNReal.ofReal ((n : ℝ) * (Cη / R) * ε) * (ENNReal.ofReal C1 * ENNReal.ofReal E) =
      ENNReal.ofReal ((n : ℝ) * Cη * C1) * ENNReal.ofReal (ε / R) * ENNReal.ofReal E := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hX : 0 ≤ (n : ℝ) * (Cη / R) * ε := by positivity
  have hK : 0 ≤ (n : ℝ) * Cη * C1 := by positivity
  have hq : 0 ≤ ε / R := by positivity
  have h1 : ENNReal.ofReal ((n : ℝ) * (Cη / R) * ε * (C1 * E)) =
      ENNReal.ofReal ((n : ℝ) * (Cη / R) * ε) * (ENNReal.ofReal C1 * ENNReal.ofReal E) := by
    rw [ENNReal.ofReal_mul hX, ENNReal.ofReal_mul hC1]
  have h2 : ENNReal.ofReal ((n : ℝ) * Cη * C1 * (ε / R) * E) =
      ENNReal.ofReal ((n : ℝ) * Cη * C1) * ENNReal.ofReal (ε / R) * ENNReal.ofReal E := by
    rw [ENNReal.ofReal_mul (mul_nonneg hK hq), ENNReal.ofReal_mul hK]
  rw [← h1, ← h2]
  congr 1
  ring

private theorem final_combination_lay {K : ℝ≥0∞} (k1 k2 k3 k4 : ℝ≥0∞) (hk1 : k1 ≤ K)
    (hk2 : k2 ≤ K) (hk3 : k3 ≤ K) (hk4 : k4 ≤ K) (a e q A Bs s : ℝ≥0∞) :
    k1 * e * s + k2 * e * Bs * s + k3 * a * A * s + k4 * q * e * A * s ≤
      K * ((a * A + e * (q * A + (1 + Bs))) * s) := by
  calc _ ≤ K * e * s + K * e * Bs * s + K * a * A * s + K * q * e * A * s := by gcongr
    _ = _ := by ring

/-! ## The bound -/

/-- **The boundary layer bound of Theorem 6.15.** For `d ≥ 2`, `α ∈ (0, 1)`, `p ∈ (2, ∞]`,
`γ ∈ [0, 1/p]` with `γ < α` and a bounded Lipschitz domain `U` there is `C(α, p, γ, U, d, Λ)` such
that for `a`, `ā` (symmetric, ellipticity `[1, Λ]`), correctors `D`, `ε ∈ (0, 1/2]` and
`u ∈ W^{1,p}(ℝ^d)`, with `R = R(ε)`, `η = boundaryLayerCutoff U R`, `M = skewFluxField ε Du D`:
`‖|η rowDiv M + M ∇η|‖_{L²(U)} ≤ C · boundaryLayerBound (X^S_ε) (1 + X²_ε) · ‖u‖_{W^{1+α,p}}`
(the norm with `D2u = 0`, as `α < 1`). -/
theorem exists_eLpNorm_cutoff_skewFlux_le (h14 : lemma_6_14_statement) (hd : 2 ≤ d)
    (Λ α γ : ℝ) {p : ℝ≥0∞} (hp : 2 < p) (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 ≤ γ)
    (hγp : γ ≤ 1 / p.toReal) (hγα : γ < α) {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
      (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
        dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
      ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), IsW1p Set.univ p u Du →
        eLpNorm (fun x => euclideanNorm
            (boundaryLayerCutoff U (boundaryLayerWidth d ε) x • skewFluxRowDiv ε Du D x +
              (skewFluxField ε Du D x).mulVec
                (gradient (boundaryLayerCutoff U (boundaryLayerWidth d ε)) x))) 2
            (volume.restrict U) ≤
          ENNReal.ofReal C * boundaryLayerBound d ε p α γ (boundaryLayerFluxX U ε p D.S)
            (1 + boundaryLayerCorrectorGradX U ε p D.Dφ) *
            sobolevOnePlusNorm α p u Du fun _ _ => 0 := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C1, hC1, hK⟩ := exists_eLpNorm_boundaryLayer_mul_le h14 hU hb hp hα0 hα1.le hγ0 hγp hγα
  obtain ⟨Cη, hCη, hCηb⟩ := exists_abs_coordinateDerivative_boundaryLayerCutoff_le (d := d)
  obtain ⟨C₁, hC₁, hX1⟩ := exists_boundaryLayerLatticeNorm_one_le hU hb hp
  have hdpos : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨2 * |Λ| * C1 * C₁ * d + 2 * |Λ| * C1 + d * d * C1 + d * d * (d * Cη * C1) + 1,
    by positivity, ?_⟩
  intro a aBar hsymm hell D ε hε hε2 u Du hu
  have hΛ : 0 ≤ Λ := by
    have hsq : euclideanSq (unitVector (⟨0, by omega⟩ : Fin d)) = 1 := by
      rw [euclideanSq_eq_euclideanNorm_sq, euclideanNorm_unitVector]
      norm_num
    obtain ⟨h1, h2⟩ := hell (unitVector (⟨0, by omega⟩ : Fin d))
    rw [hsq] at h1 h2
    linarith
  rw [abs_of_nonneg hΛ]
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hUo : IsOpen U := hU.1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hH : IsH1Loc u Du := hu.isH1Loc hp.le
  have hηs : ContDiff ℝ (⊤ : ℕ∞) (boundaryLayerCutoff U (boundaryLayerWidth d ε)) :=
    contDiff_boundaryLayerCutoff hUm hR
  have hη0 : ∀ y, 0 ≤ boundaryLayerCutoff U (boundaryLayerWidth d ε) y :=
    boundaryLayerCutoff_nonneg hR
  have hη1 : ∀ y, boundaryLayerCutoff U (boundaryLayerWidth d ε) y ≤ 1 :=
    boundaryLayerCutoff_le_one hUm hR
  have hCg : ∀ y, euclideanNorm (gradient (boundaryLayerCutoff U (boundaryLayerWidth d ε)) y) ≤
      d * (Cη / boundaryLayerWidth d ε) := fun y => by
    refine (euclideanNorm_le_sum_abs_coord _).trans ?_
    calc ∑ j, |gradient (boundaryLayerCutoff U (boundaryLayerWidth d ε)) y j|
        ≤ ∑ _j : Fin d, Cη / boundaryLayerWidth d ε :=
          Finset.sum_le_sum fun j _ => hCηb U hUm _ hR j y
      _ = d * (Cη / boundaryLayerWidth d ε) := by simp
  have hCg0 : 0 ≤ (d : ℝ) * (Cη / boundaryLayerWidth d ε) := by positivity
  have hLm : MeasurableSet (boundaryLayer U (3 * boundaryLayerWidth d ε)) :=
    (isOpen_boundaryLayer hUo _).measurableSet
  have hLU : boundaryLayer U (3 * boundaryLayerWidth d ε) ⊆ U := fun x hx => hx.1
  -- measurability
  have hWm : AEStronglyMeasurable (fun x => euclideanNorm
      (boundaryLayerCutoff U (boundaryLayerWidth d ε) x • skewFluxRowDiv ε Du D x +
        (skewFluxField ε Du D x).mulVec
          (gradient (boundaryLayerCutoff U (boundaryLayerWidth d ε)) x)))
      (volume.restrict U) :=
    aestronglyMeasurable_euclideanNorm_comp_lay fun i => (locallyIntegrableOn_univ.1
      ((hasWeakDivergence_zero_cutoff_skewFluxField D hε hH hηs).1 i)).aestronglyMeasurable.restrict
  have hmain := eLpNorm_restrict_le_of_forall hUm hLm hLU hWm
    (F := fun x => ∑ k : Fin d, (2 * Λ * ‖mollifiedPartial ε Du k x‖ +
      2 * Λ * ‖boundaryLayerGradTerm ε D.Dφ Du k x‖ +
      ∑ i : Fin d, ∑ j : Fin d, (ε * ‖skewFluxHessTerm ε D.S Du k i j x‖ +
        ((d : ℝ) * (Cη / boundaryLayerWidth d ε)) * ε * ‖skewFluxPotTerm ε D.S Du k i j x‖)))
    (fun x _ => by
      rw [Real.norm_of_nonneg (euclideanNorm_nonneg_lay _)]
      exact euclideanNorm_cutoff_skewFlux_le hΛ hsymm hell D hε hη0 hη1 hCg Du x)
    (fun x hxU hxL => by
      have hx : 3 * boundaryLayerWidth d ε ≤ Metric.infDist x Uᶜ := by
        by_contra h
        exact hxL ⟨hxU, not_le.1 h⟩
      have h0 := boundaryLayerCutoff_eq_zero_of_le_infDist (U := U) hR hx
      have h1 := gradient_boundaryLayerCutoff_eq_zero hR h0
      simp [h0, h1, euclideanNorm, euclideanSq, dot])
  refine hmain.trans ?_
  -- the data
  obtain ⟨μL, hμL⟩ : ∃ μL : Measure (Vec d),
      μL = volume.restrict (boundaryLayer U (3 * boundaryLayerWidth d ε)) := ⟨_, rfl⟩
  rw [← hμL]
  have hDuMem : MemLp Du p volume := by
    have h := hu.2.1
    rwa [Measure.restrict_univ] at h
  have hDuk : ∀ k, MemLp (fun x => Du x k) p volume := fun k =>
    hDuMem.of_le ((continuous_apply k).comp_aestronglyMeasurable hDuMem.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => norm_le_pi_norm (Du x) k)
  have hDwk : ∀ k : Fin d, α = 1 → HasWeakGradient Set.univ (fun x => Du x k)
      ((fun _ _ => (0 : Vec d) : Fin d → Vec d → Vec d) k) := fun k h => absurd h hα1.ne
  obtain ⟨s, hs⟩ : ∃ s, s = sobolevOnePlusNorm α p u Du fun _ _ => 0 := ⟨_, rfl⟩
  have hsemk : ∀ k, sobolevSeminorm α p Set.univ (fun x => Du x k)
      ((fun _ _ => (0 : Vec d) : Fin d → Vec d → Vec d) k) ≤ s := fun k => by
    rw [hs, sobolevOnePlusNorm]
    exact (Finset.single_le_sum
      (f := fun k => sobolevSeminorm α p Set.univ (fun x => Du x k)
        ((fun _ _ => (0 : Vec d) : Fin d → Vec d → Vec d) k))
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans le_add_self
  have hNk : ∀ k, eLpNorm (fun x => Du x k) p volume +
      sobolevSeminorm α p Set.univ (fun x => Du x k)
        ((fun _ _ => (0 : Vec d) : Fin d → Vec d → Vec d) k) ≤ s := fun k => by
    rw [hs, sobolevOnePlusNorm]
    have h1 := Finset.single_le_sum (f := fun k => eLpNorm (fun x => Du x k) p volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum
      (f := fun k => sobolevSeminorm α p Set.univ (fun x => Du x k)
        ((fun _ _ => (0 : Vec d) : Fin d → Vec d → Vec d) k))
      (fun _ _ => zero_le) (Finset.mem_univ k)
    refine (add_le_add h1 h2).trans ?_
    gcongr
    exact le_add_self
  obtain ⟨E, hE⟩ : ∃ E : ℝ≥0∞, E = ENNReal.ofReal (boundaryLayerWidth d ε ^
      ((1 : ℝ) / 2 + γ - 1 / p.toReal)) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Fin d → ℝ≥0∞, ∀ k, A k = boundaryLayerLatticeNorm U ε p
      (cubeMeanL2Matrix ε (rescaledFluxCorrector ε (D.S (unitVector k)))) := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin d → ℝ≥0∞, ∀ k, B k = boundaryLayerLatticeNorm U ε p
      (cubeMeanL2 ε fun x => euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x))) := ⟨_, fun _ => rfl⟩
  have hX1' : boundaryLayerFluxX U ε p D.S = ∑ k, A k := by
    simp only [boundaryLayerFluxX, hA]
  have hX2' : boundaryLayerCorrectorGradX U ε p D.Dφ = ∑ k, B k := by
    simp only [boundaryLayerCorrectorGradX, hB]
  have hc1 : cubeMeanL2 ε (fun _ : Vec d => (1 : ℝ)) = fun _ => (1 : ℝ≥0∞) :=
    funext fun z => cubeMeanL2_fun_one hε z
  -- the four kinds of terms
  have tg : ∀ k, eLpNorm (mollifiedPartial ε Du k) 2 μL ≤
      ENNReal.ofReal C1 * E * ENNReal.ofReal C₁ * s := fun k => by
    have h := (hK ε hε hε2 (fun _ => 1) (fun y => Du y k) _ (hDuk k) (hDwk k)).1
    rw [hc1, ← hμL, ENNReal.ofReal_mul hC1.le, ← hE] at h
    simp only [one_mul] at h
    exact h.trans (mul_le_mul' (mul_le_mul' le_rfl (hX1 ε hε hε2)) (hNk k))
  have tG : ∀ k, eLpNorm (boundaryLayerGradTerm ε D.Dφ Du k) 2 μL ≤
      ENNReal.ofReal C1 * E * B k * s := fun k => by
    have h := (hK ε hε hε2 (fun x => euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x)))
      (fun y => Du y k) _ (hDuk k) (hDwk k)).1
    rw [← hB k, ← hμL, ENNReal.ofReal_mul hC1.le, ← hE] at h
    exact h.trans (mul_le_mul' le_rfl (hNk k))
  have tP : ∀ k i j, eLpNorm (skewFluxPotTerm ε D.S Du k i j) 2 μL ≤
      ENNReal.ofReal C1 * E * A k * s := fun k i j => by
    have h := (hK ε hε hε2 (fun x => rescaledFluxCorrector ε (D.S (unitVector k)) x i j)
      (fun y => Du y k) _ (hDuk k) (hDwk k)).1
    rw [← hμL, ENNReal.ofReal_mul hC1.le, ← hE] at h
    exact h.trans (mul_le_mul' (mul_le_mul' le_rfl
      ((boundaryLayerLatticeNorm_entry_le (U := U) (ε := ε) hp
        (rescaledFluxCorrector ε (D.S (unitVector k))) i j).trans (hA k).ge)) (hNk k))
  have tH : ∀ k i j, eLpNorm (skewFluxHessTerm ε D.S Du k i j) 2 μL ≤
      ENNReal.ofReal (C1 * ε ^ (α - 1) *
        boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal)) * A k * s := fun k i j => by
    have h := (hK ε hε hε2 (fun x => rescaledFluxCorrector ε (D.S (unitVector k)) x i j)
      (fun y => Du y k) _ (hDuk k) (hDwk k)).2
    rw [← hμL] at h
    exact h.trans (mul_le_mul' (mul_le_mul' le_rfl
      ((boundaryLayerLatticeNorm_entry_le (U := U) (ε := ε) hp
        (rescaledFluxCorrector ε (D.S (unitVector k))) i j).trans (hA k).ge)) (hsemk k))
  -- the real identities
  have eq2 : ENNReal.ofReal ε * ENNReal.ofReal (C1 * ε ^ (α - 1) *
        boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal)) =
      ENNReal.ofReal C1 * ENNReal.ofReal (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) * ε ^ α *
        boundaryLayerWidth d ε ^ (-(1 / p.toReal))) := by
    rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul hC1.le]
    congr 1
    have h1 : ε * ε ^ (α - 1) = ε ^ α := by
      rw [Real.rpow_sub_one hε.ne']
      field_simp
    have h2 : boundaryLayerWidth d ε ^ (1 / 2 : ℝ) * boundaryLayerWidth d ε ^ (-(1 / p.toReal)) =
        boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal) := by
      rw [← Real.rpow_add hR, sub_eq_add_neg]
    calc ε * (C1 * ε ^ (α - 1) * boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal))
        = C1 * (ε * ε ^ (α - 1)) * boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal) := by
          ring
      _ = C1 * ε ^ α * (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) *
            boundaryLayerWidth d ε ^ (-(1 / p.toReal))) := by rw [h1, h2]
      _ = _ := by ring
  have eq3 := ofReal_identity_three_lay (n := d)
    (E := boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 + γ - 1 / p.toReal)) hR hε hC1.le hCη.le
  -- the sums over `k`
  have hFL : eLpNorm (fun x => ∑ k : Fin d, (2 * Λ * ‖mollifiedPartial ε Du k x‖ +
      2 * Λ * ‖boundaryLayerGradTerm ε D.Dφ Du k x‖ +
      ∑ i : Fin d, ∑ j : Fin d, (ε * ‖skewFluxHessTerm ε D.S Du k i j x‖ +
        ((d : ℝ) * (Cη / boundaryLayerWidth d ε)) * ε * ‖skewFluxPotTerm ε D.S Du k i j x‖))) 2 μL ≤
      ∑ k : Fin d, (ENNReal.ofReal (2 * Λ) * eLpNorm (mollifiedPartial ε Du k) 2 μL +
        ENNReal.ofReal (2 * Λ) * eLpNorm (boundaryLayerGradTerm ε D.Dφ Du k) 2 μL +
        ∑ i : Fin d, ∑ j : Fin d, (ENNReal.ofReal ε * eLpNorm (skewFluxHessTerm ε D.S Du k i j) 2 μL +
          ENNReal.ofReal ((d : ℝ) * (Cη / boundaryLayerWidth d ε) * ε) *
            eLpNorm (skewFluxPotTerm ε D.S Du k i j) 2 μL)) := by
    refine (eLpNorm_sum_fun_le_lay _ _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    refine (eLpNorm_add_add_le_lay _ _ _ _).trans ?_
    have h2Λ : 0 ≤ 2 * Λ := by positivity
    refine add_le_add (add_le_add (eLpNorm_const_mul_norm_le_lay h2Λ _ _)
      (eLpNorm_const_mul_norm_le_lay h2Λ _ _)) ?_
    refine (eLpNorm_sum_fun_le_lay _ _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (eLpNorm_sum_fun_le_lay _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (eLpNorm_add_fun_le_lay _ _ _).trans (add_le_add
      (eLpNorm_const_mul_norm_le_lay hε.le _ _)
      (eLpNorm_const_mul_norm_le_lay (mul_nonneg hCg0 hε.le) _ _))
  refine hFL.trans ?_
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ≥0∞, a₀ = ENNReal.ofReal (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) *
      ε ^ α * boundaryLayerWidth d ε ^ (-(1 / p.toReal))) := ⟨_, rfl⟩
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ≥0∞, q₀ = ENNReal.ofReal (ε / boundaryLayerWidth d ε) := ⟨_, rfl⟩
  rw [← hs, boundaryLayerBound, hX1', hX2', ← hE, ← ha₀, ← hq₀]
  rw [← hE] at eq3
  rw [← hq₀] at eq3
  have s1 : ∑ k : Fin d, ENNReal.ofReal (2 * Λ) * eLpNorm (mollifiedPartial ε Du k) 2 μL ≤
      ENNReal.ofReal (2 * Λ) * ENNReal.ofReal C1 * ((d : ℝ≥0∞) * ENNReal.ofReal C₁) * E * s := by
    calc _ ≤ ∑ _k : Fin d, ENNReal.ofReal (2 * Λ) *
          (ENNReal.ofReal C1 * E * ENNReal.ofReal C₁ * s) :=
          Finset.sum_le_sum fun k _ => mul_le_mul' le_rfl (tg k)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have s2 : ∑ k : Fin d, ENNReal.ofReal (2 * Λ) * eLpNorm (boundaryLayerGradTerm ε D.Dφ Du k) 2 μL ≤
      ENNReal.ofReal (2 * Λ) * ENNReal.ofReal C1 * E * (∑ k, B k) * s := by
    refine (sum_mul_le_lay (ENNReal.ofReal (2 * Λ) * ENNReal.ofReal C1 * E) B s _ fun k => ?_).trans
      (le_of_eq (by ring))
    calc _ ≤ ENNReal.ofReal (2 * Λ) * (ENNReal.ofReal C1 * E * B k * s) :=
          mul_le_mul' le_rfl (tG k)
      _ = _ := by ring
  have s3 : ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
      ENNReal.ofReal ε * eLpNorm (skewFluxHessTerm ε D.S Du k i j) 2 μL ≤
      (d : ℝ≥0∞) * ((d : ℝ≥0∞) * (ENNReal.ofReal C1 * a₀)) * (∑ k, A k) * s := by
    refine sum_mul_le_lay _ A s _ fun k => ?_
    refine (sum_sum_le_lay _ (ENNReal.ofReal C1 * a₀ * A k * s) fun i j => ?_).trans
      (le_of_eq (by ring))
    calc _ ≤ ENNReal.ofReal ε * (ENNReal.ofReal (C1 * ε ^ (α - 1) *
          boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal)) * A k * s) :=
          mul_le_mul' le_rfl (tH k i j)
      _ = (ENNReal.ofReal ε * ENNReal.ofReal (C1 * ε ^ (α - 1) *
          boundaryLayerWidth d ε ^ ((1 : ℝ) / 2 - 1 / p.toReal))) * A k * s := by ring
      _ = _ := by rw [eq2, ha₀]
  have s4 : ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
      ENNReal.ofReal ((d : ℝ) * (Cη / boundaryLayerWidth d ε) * ε) *
        eLpNorm (skewFluxPotTerm ε D.S Du k i j) 2 μL ≤
      (d : ℝ≥0∞) * ((d : ℝ≥0∞) * (ENNReal.ofReal ((d : ℝ) * Cη * C1) * q₀ * E)) *
        (∑ k, A k) * s := by
    refine sum_mul_le_lay _ A s _ fun k => ?_
    refine (sum_sum_le_lay _ (ENNReal.ofReal ((d : ℝ) * Cη * C1) * q₀ * E * A k * s)
      fun i j => ?_).trans (le_of_eq (by ring))
    calc _ ≤ ENNReal.ofReal ((d : ℝ) * (Cη / boundaryLayerWidth d ε) * ε) *
          (ENNReal.ofReal C1 * E * A k * s) := mul_le_mul' le_rfl (tP k i j)
      _ = (ENNReal.ofReal ((d : ℝ) * (Cη / boundaryLayerWidth d ε) * ε) *
          (ENNReal.ofReal C1 * E)) * A k * s := by ring
      _ = _ := by rw [eq3]
  -- the constants
  have hc1 : 0 ≤ 2 * Λ * C1 := by positivity
  have hc3 : 0 ≤ (d : ℝ) * d * C1 := by positivity
  have hc4 : 0 ≤ (d : ℝ) * d * (d * Cη * C1) := by positivity
  have hc5 : 0 ≤ 2 * Λ * C1 * C₁ * d := by positivity
  have hk1 : ENNReal.ofReal (2 * Λ) * ENNReal.ofReal C1 * ((d : ℝ≥0∞) * ENNReal.ofReal C₁) ≤
      ENNReal.ofReal (2 * Λ * C1 * C₁ * d + 2 * Λ * C1 + d * d * C1 + d * d * (d * Cη * C1) + 1) := by
    calc _ = ENNReal.ofReal (2 * Λ * C1 * (d * C₁)) := by
          rw [ENNReal.ofReal_mul hc1, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Λ),
            ENNReal.ofReal_mul hdpos, ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
  have hk2 : ENNReal.ofReal (2 * Λ) * ENNReal.ofReal C1 ≤
      ENNReal.ofReal (2 * Λ * C1 * C₁ * d + 2 * Λ * C1 + d * d * C1 + d * d * (d * Cη * C1) + 1) := by
    calc _ = ENNReal.ofReal (2 * Λ * C1) := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Λ)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
  have hk3 : (d : ℝ≥0∞) * (d : ℝ≥0∞) * ENNReal.ofReal C1 ≤
      ENNReal.ofReal (2 * Λ * C1 * C₁ * d + 2 * Λ * C1 + d * d * C1 + d * d * (d * Cη * C1) + 1) := by
    calc _ = ENNReal.ofReal ((d : ℝ) * d * C1) := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) * d),
            ENNReal.ofReal_mul hdpos, ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
  have hk4 : (d : ℝ≥0∞) * (d : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) * Cη * C1) ≤
      ENNReal.ofReal (2 * Λ * C1 * C₁ * d + 2 * Λ * C1 + d * d * C1 + d * d * (d * Cη * C1) + 1) := by
    calc _ = ENNReal.ofReal ((d : ℝ) * d * (d * Cη * C1)) := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) * d),
            ENNReal.ofReal_mul hdpos, ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)
  calc _ = (∑ k : Fin d, ENNReal.ofReal (2 * Λ) * eLpNorm (mollifiedPartial ε Du k) 2 μL) +
        (∑ k : Fin d, ENNReal.ofReal (2 * Λ) *
          eLpNorm (boundaryLayerGradTerm ε D.Dφ Du k) 2 μL) +
        ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          ENNReal.ofReal ε * eLpNorm (skewFluxHessTerm ε D.S Du k i j) 2 μL) +
        ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          ENNReal.ofReal ((d : ℝ) * (Cη / boundaryLayerWidth d ε) * ε) *
            eLpNorm (skewFluxPotTerm ε D.S Du k i j) 2 μL) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add (add_le_add s1 s2) (add_le_add s3 s4)
    _ = ENNReal.ofReal (2 * Λ) * ENNReal.ofReal C1 * ((d : ℝ≥0∞) * ENNReal.ofReal C₁) * E * s +
        ENNReal.ofReal (2 * Λ) * ENNReal.ofReal C1 * E * (∑ k, B k) * s +
        (d : ℝ≥0∞) * (d : ℝ≥0∞) * ENNReal.ofReal C1 * a₀ * (∑ k, A k) * s +
        (d : ℝ≥0∞) * (d : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) * Cη * C1) * q₀ * E * (∑ k, A k) * s := by
        ring
    _ ≤ _ := final_combination_lay _ _ _ _ hk1 hk2 hk3 hk4 a₀ E q₀ (∑ k, A k) (∑ k, B k) s
    _ = _ := (mul_assoc _ _ _).symm

end QSH
