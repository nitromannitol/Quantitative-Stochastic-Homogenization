import QuantitativeStochasticHomogenization.Ch05.Sec02.HolderTestNorm

/-!
# Lemma 5.16: white noise is not in `W^{-α,1}_loc` for `α < d/2`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.2, Lemma 5.16 with Remark 5.17: for `α < d/2` and a law of scalar white noise, the set of
samples bounded on the unit ball in the dual of `W^{α,∞}` is contained in a measurable null set.

Proof (the book's, with the print errors of ruling R3, item 6, corrected). Fix a nonzero test `φ`
supported in `B_{1/2}`. For `K ≥ 1` let `ε = ρ/K` with `ρ = 1/(2d)`, and `z_j = εj`,
`j ∈ {0, …, K-1}^d`; the rescaled bumps `φ_{ε,z_j}` are supported in `B_1` with disjoint supports.
* By (5.23) (`exists_smoothSobolevInftyNorm_sum_scaledNoiseTest_le`), with the signs
  `s_j = sign W(φ_{ε,z_j})`, a sample bounded by `C` satisfies
  `Y_K = ∑_j |W(φ_{ε,z_j})| = W(∑_j s_j φ_{ε,z_j}) ≤ C C₀ ε^{d/2-α} → 0`.
* `W(φ_{ε,z_j})` is a centered Gaussian of variance `ε^{2d}‖φ‖₂²` (the printed `ε^{-d}` is a
  print error), and these variables are pairwise independent (disjoint supports, through the
  characteristic functional). So `E[Y_K] = ρ^d ‖φ‖₂ E|N(0,1)| = μ > 0` for every `K` and
  `Var[Y_K] ≤ ρ^{2d}‖φ‖₂² K^{-d}`; by Chebyshev's inequality `P[Y_K < μ/2] → 0` (the threshold
  `‖φ‖₂/2` of the book, up to the constant `ρ^d E|N(0,1)|`).
* The bounded samples lie in `N = {Y_K < μ/2 for all large K}`, which is measurable (countably many
  evaluations), and `P(N) ≤ liminf_K P[Y_K < μ/2] = 0`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped ENNReal NNReal Distributions InnerProductSpace RealInnerProductSpace

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ### The law of the evaluations -/

/-- Under a white-noise law, `W(g)` is a centered Gaussian of variance `‖g‖₂²`. -/
theorem map_eval_eq_gaussianReal {P : Measure (NoiseSample d)} (hP : IsWhiteNoiseLaw P)
    (g : NoiseTest d) :
    P.map (fun W : NoiseSample d => W g) = gaussianReal 0 (∫ y, g y ^ 2).toNNReal := by
  have := hP.1
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map (measurable_noiseSample_eval g).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), charFun_gaussianReal,
    Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]
  calc ∫ W, cexp (↑t * ↑(W g) * I) ∂P = ∫ W, cexp (I * ↑t * ↑(W g)) ∂P := by
        congr 1
        funext W
        ring_nf
    _ = _ := by
        rw [hP.2 g t]
        congr 1
        push_cast
        ring

/-- **Independence of the evaluations on tests with disjoint supports**: if `g h = 0`, then
`W(g)` and `W(h)` are independent (their joint characteristic function factorizes). -/
theorem indepFun_eval_of_mul_eq_zero {P : Measure (NoiseSample d)} (hP : IsWhiteNoiseLaw P)
    {g h : NoiseTest d} (hgh : ∀ x, g x * h x = 0) :
    IndepFun (fun W : NoiseSample d => W g) (fun W => W h) P := by
  have := hP.1
  have hg := measurable_noiseSample_eval g
  have hh := measurable_noiseSample_eval h
  rw [indepFun_iff_charFun_prod hg.aemeasurable hh.aemeasurable]
  intro t
  rw [map_eval_eq_gaussianReal hP g, map_eval_eq_gaussianReal hP h, charFun_gaussianReal,
    charFun_gaussianReal, Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _),
    Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _), charFun_apply,
    integral_map (show Measurable fun W : NoiseSample d => WithLp.toLp 2 (W g, W h) from
      (WithLp.measurable_toLp 2 _).comp (hg.prodMk hh)).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  set a := t.ofLp.1
  set b := t.ofLp.2
  have hin : ∀ W : NoiseSample d,
      ⟪(WithLp.toLp 2 (W g, W h) : WithLp 2 (ℝ × ℝ)), t⟫ = W (a • g + b • h) := by
    intro W
    rw [WithLp.prod_inner_apply, map_add, map_smul, map_smul]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, a, b]
  have hsq : ∫ y, (a • g + b • h) y ^ 2 = a ^ 2 * (∫ y, g y ^ 2) + b ^ 2 * ∫ y, h y ^ 2 := by
    have e : ∀ y, (a • g + b • h) y ^ 2 = a ^ 2 * g y ^ 2 + b ^ 2 * h y ^ 2 := by
      intro y
      change (a * g y + b * h y) ^ 2 = _
      linear_combination (2 * a * b) * hgh y
    simp_rw [e]
    rw [integral_add ((integrable_sq_testFunction g).const_mul _)
      ((integrable_sq_testFunction h).const_mul _), integral_const_mul, integral_const_mul]
  calc ∫ W, cexp (↑⟪(WithLp.toLp 2 (W g, W h) : WithLp 2 (ℝ × ℝ)), t⟫ * I) ∂P
      = ∫ W, cexp (I * ((1 : ℝ) : ℂ) * ↑(W (a • g + b • h))) ∂P := by
        congr 1
        funext W
        rw [hin W]
        congr 1
        push_cast
        ring
    _ = _ := by
        rw [hP.2 (a • g + b • h) 1, hsq, ← Complex.exp_add]
        congr 1
        push_cast
        ring

/-! ### Moments of a centered Gaussian -/

/-- The first absolute moment `E|N(0,1)|`. -/
def gaussianAbsMoment : ℝ := ∫ x, |x| ∂gaussianReal 0 1

theorem gaussianAbsMoment_pos : 0 < gaussianAbsMoment := by
  refine lt_of_le_of_ne (integral_nonneg fun x => abs_nonneg x) fun h0 => ?_
  have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg x) hi).1 h0.symm
  have hid : (id : ℝ → ℝ) =ᵐ[gaussianReal 0 1] 0 := hae.mono fun x hx => abs_eq_zero.1 hx
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_congr hid, variance_zero] at hv
  norm_num at hv

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem memLp_two_of_map_eq_gaussianReal {X : Ω → ℝ} (hX : Measurable X) {v : ℝ≥0}
    (hlaw : P.map X = gaussianReal 0 v) : MemLp X 2 P := by
  have h : MemLp id 2 (P.map X) := by
    rw [hlaw]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).1 h

/-- `E|X| = √v E|N(0,1)|` for `X` of law `N(0, v)`. -/
theorem integral_abs_of_map_eq_gaussianReal {X : Ω → ℝ} (hX : Measurable X) {v : ℝ≥0}
    (hlaw : P.map X = gaussianReal 0 v) :
    ∫ ω, |X ω| ∂P = Real.sqrt v * gaussianAbsMoment := by
  have hv : gaussianReal 0 v = (gaussianReal 0 1).map (Real.sqrt v * ·) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp
  rw [← integral_map hX.aemeasurable continuous_abs.aestronglyMeasurable, hlaw, hv,
    integral_map (by fun_prop) continuous_abs.aestronglyMeasurable, gaussianAbsMoment,
    ← integral_const_mul]
  congr 1
  funext x
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- `Var|X| ≤ v` for `X` of law `N(0, v)`. -/
theorem variance_abs_le_of_map_eq_gaussianReal [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) {v : ℝ≥0} (hlaw : P.map X = gaussianReal 0 v) :
    variance (fun ω => |X ω|) P ≤ v := by
  refine (variance_le_expectation_sq hX.abs.aestronglyMeasurable).trans_eq ?_
  have hm : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have h1 := variance_eq_sub hm
  have h2 : ∫ x, id x ∂gaussianReal 0 v = 0 := integral_id_gaussianReal
  rw [variance_id_gaussianReal, h2] at h1
  have e2 : ∫ x, (id ^ 2 : ℝ → ℝ) x ∂(P.map X) = ∫ ω, ((fun ω => |X ω|) ^ 2) ω ∂P := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
    congr 1
    funext ω
    simp
  rw [← e2, hlaw]
  linarith

/-! ### The sum of the absolute evaluations -/

/-- **The law of large numbers step**, with the corrected variance: if `W(g_i)`, `i ∈ ι`, are
evaluations on tests with pairwise disjoint supports and `‖g_i‖₂² = v > 0`, then
`Y = ∑_i |W(g_i)|` has mean `μ = |ι| √v E|N(0,1)|` and
`P[Y < μ/2] ≤ |ι| v / (μ/2)²` (Chebyshev's inequality). -/
theorem measure_sum_abs_eval_lt_le {P : Measure (NoiseSample d)} (hP : IsWhiteNoiseLaw P)
    {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → NoiseTest d)
    (hdisj : ∀ i j, i ≠ j → ∀ x, g i x * g j x = 0) {v : ℝ} (hv0 : 0 < v)
    (hv : ∀ i, ∫ y, g i y ^ 2 = v) :
    P {W | ∑ i, |W (g i)| < Fintype.card ι * Real.sqrt v * gaussianAbsMoment / 2} ≤
      ENNReal.ofReal (Fintype.card ι * v /
        (Fintype.card ι * Real.sqrt v * gaussianAbsMoment / 2) ^ 2) := by
  have := hP.1
  set μ := (Fintype.card ι : ℝ) * Real.sqrt v * gaussianAbsMoment
  have hμ : 0 < μ := mul_pos (mul_pos (by exact_mod_cast Fintype.card_pos)
    (Real.sqrt_pos.2 hv0)) gaussianAbsMoment_pos
  set X : ι → NoiseSample d → ℝ := fun i W => |W (g i)|
  have hlaw : ∀ i, P.map (fun W : NoiseSample d => W (g i)) = gaussianReal 0 v.toNNReal := by
    intro i
    rw [map_eval_eq_gaussianReal hP, hv i]
  have hv' : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal _ hv0.le
  have hmem : ∀ i, MemLp (X i) 2 P := fun i =>
    (memLp_two_of_map_eq_gaussianReal (measurable_noiseSample_eval _) (hlaw i)).abs
  have hind : Set.Pairwise (↑(Finset.univ : Finset ι)) fun i j => IndepFun (X i) (X j) P := by
    intro i _ j _ hij
    exact (indepFun_eval_of_mul_eq_zero hP (hdisj i j hij)).comp measurable_abs measurable_abs
  have hvar : variance (∑ i, X i) P ≤ Fintype.card ι * v := by
    rw [IndepFun.variance_sum (fun i _ => hmem i) hind]
    calc ∑ i, variance (X i) P ≤ ∑ _i : ι, v := Finset.sum_le_sum fun i _ => by
          have h := variance_abs_le_of_map_eq_gaussianReal (measurable_noiseSample_eval (g i))
            (hlaw i)
          rwa [hv'] at h
      _ = Fintype.card ι * v := by simp
  have hmean : ∫ W, (∑ i, X i) W ∂P = μ := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (hmem i).integrable one_le_two]
    calc ∑ i, ∫ W, X i W ∂P = ∑ _i : ι, Real.sqrt v * gaussianAbsMoment :=
          Finset.sum_congr rfl fun i _ => by
            have h := integral_abs_of_map_eq_gaussianReal (measurable_noiseSample_eval (g i))
              (hlaw i)
            rwa [hv'] at h
      _ = μ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, μ]
          ring
  have hcheb := meas_ge_le_variance_div_sq (memLp_finsetSum' Finset.univ fun i _ => hmem i)
    (half_pos hμ)
  rw [hmean] at hcheb
  calc P {W | ∑ i, |W (g i)| < μ / 2}
      ≤ P {W | μ / 2 ≤ |(∑ i, X i) W - μ|} := by
        refine measure_mono fun W hW => ?_
        simp only [Set.mem_ofPred_eq, Finset.sum_apply] at hW ⊢
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        simp only [X]
        linarith
    _ ≤ ENNReal.ofReal (variance (∑ i, X i) P / (μ / 2) ^ 2) := hcheb
    _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hvar (sq_nonneg _))

/-! ### The grid of rescaled bumps -/

private theorem euclideanNorm_le_mul_of_abs_le_noise {v : Vec d} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, |v i| ≤ B) : euclideanNorm v ≤ d * B := by
  unfold euclideanNorm euclideanSq dot
  have hs : ∑ i, v i * v i ≤ (d * B) ^ 2 := by
    calc ∑ i, v i * v i ≤ ∑ _i : Fin d, B ^ 2 := Finset.sum_le_sum fun i _ => by
          have h1 := h i
          have h2 := abs_nonneg (v i)
          nlinarith [sq_abs (v i)]
      _ = d * B ^ 2 := by simp
      _ ≤ (d * B) ^ 2 := by
          have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
            rcases Nat.eq_zero_or_pos d with h0 | h0
            · simp [h0]
            · have : (1 : ℝ) ≤ d := by exact_mod_cast h0
              nlinarith
          nlinarith [sq_nonneg B]
  calc Real.sqrt (∑ i, v i * v i) ≤ Real.sqrt ((d * B) ^ 2) := Real.sqrt_le_sqrt hs
    _ = d * B := Real.sqrt_sq (by positivity)

/-- A nonzero test supported in `B_{1/2}` (a bump function). -/
theorem exists_noiseTest_sq_integral_pos (hd : 1 ≤ d) :
    ∃ φ : NoiseTest d, tsupport (φ : Vec d → ℝ) ⊆ ball 0 (1 / 2) ∧ 0 < ∫ y, φ y ^ 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let b : ContDiffBump (0 : Vec d) := ⟨1 / (8 * d), 1 / (4 * d), by positivity, by
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]
    linarith⟩
  let φ : NoiseTest d := ⟨b, b.contDiff, b.hasCompactSupport, by simp⟩
  refine ⟨φ, ?_, ?_⟩
  · change tsupport b ⊆ _
    rw [b.tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    change euclideanNorm (x - 0) < 1 / 2
    rw [sub_zero]
    have h := euclideanNorm_le_mul_of_abs_le_noise (v := x)
      (by positivity : (0 : ℝ) ≤ 1 / (4 * d))
      fun i => (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans hx
    calc euclideanNorm x ≤ d * (1 / (4 * d)) := h
      _ < 1 / 2 := by
          rw [mul_one_div, div_lt_iff₀ (by positivity)]
          linarith
  · have hc : Continuous fun y => φ y ^ 2 := φ.contDiff.continuous.pow 2
    refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (φ.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
      (fun y => sq_nonneg _) (x := 0) ?_
    change b 0 ^ 2 ≠ 0
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]
    norm_num

/-- `‖φ_{ε,z}‖₂² = ε^{2d} ‖φ‖₂²` (the variance of `W(φ_{ε,z})`; the printed `ε^{-d}` is a print
error, ruling R3, item 6). -/
theorem integral_sq_scaledNoiseTest (φ : NoiseTest d) {ε : ℝ} (hε : 0 < ε) (z : Vec d) :
    ∫ y, scaledNoiseTest φ hε.ne' z y ^ 2 = (ε ^ d) ^ 2 * ∫ y, φ y ^ 2 := by
  simp_rw [scaledNoiseTest_apply, mul_pow]
  rw [integral_const_mul]
  have h1 : (ε ^ ((d : ℝ) / 2)) ^ 2 = ε ^ d := by
    rw [← Real.rpow_natCast (ε ^ _) 2, ← Real.rpow_mul hε.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h2 : ∫ y, φ (ε⁻¹ • (y - z)) ^ 2 = ε ^ d * ∫ y, φ y ^ 2 := by
    rw [show (fun y => φ (ε⁻¹ • (y - z)) ^ 2) = fun y => (fun u => φ (ε⁻¹ • u) ^ 2) (y - z)
      from rfl, integral_sub_right_eq_self (fun u => φ (ε⁻¹ • u) ^ 2) z,
      Measure.integral_comp_inv_smul_of_nonneg (μ := volume) (fun y => φ y ^ 2) hε.le,
      Module.finrank_fin_fun ℝ, smul_eq_mul]
  rw [h1, h2]
  ring

/-- The grid spacing `ε_K = ρ/K`, `ρ = 1/(2d)`. -/
def gridScale (d K : ℕ) : ℝ := 1 / (2 * d) / K

/-- The grid point `z_j = ε_K j`, `j ∈ {0, …, K-1}^d`. -/
def gridPoint (d K : ℕ) (j : Fin d → Fin K) : Vec d := gridScale d K • fun i => ((j i : ℕ) : ℝ)

theorem gridScale_pos (hd : 1 ≤ d) {K : ℕ} (hK : 1 ≤ K) : 0 < gridScale d K := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  have : (0 : ℝ) < K := by exact_mod_cast hK
  unfold gridScale
  positivity

theorem natCast_mul_gridScale (hd : 1 ≤ d) {K : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) * gridScale d K = 1 / (2 * d) := by
  have : (0 : ℝ) < K := by exact_mod_cast hK
  unfold gridScale
  field_simp

theorem gridScale_le_half (hd : 1 ≤ d) {K : ℕ} (hK : 1 ≤ K) : gridScale d K ≤ 1 / 2 := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h := natCast_mul_gridScale hd hK
  have hp := gridScale_pos hd hK
  have h3 : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff_of_pos_left one_pos (by positivity) two_pos]
    linarith
  nlinarith

/-- Distinct grid points are at distance at least `ε_K`. -/
theorem gridScale_le_euclideanNorm_sub (hd : 1 ≤ d) {K : ℕ} (hK : 1 ≤ K)
    {j j' : Fin d → Fin K} (hjj : j ≠ j') :
    gridScale d K ≤ euclideanNorm (gridPoint d K j - gridPoint d K j') := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hjj
  have hne : ((j i : ℕ) : ℤ) ≠ ((j' i : ℕ) : ℤ) := by
    intro h
    exact hi (Fin.ext (by exact_mod_cast h))
  have h1 : (1 : ℝ) ≤ |((j i : ℕ) : ℝ) - ((j' i : ℕ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
  refine le_trans ?_ (abs_apply_le_euclideanNorm _ i)
  have e : (gridPoint d K j - gridPoint d K j') i =
      gridScale d K * (((j i : ℕ) : ℝ) - ((j' i : ℕ) : ℝ)) := by
    simp only [gridPoint, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, abs_mul, abs_of_pos (gridScale_pos hd hK)]
  nlinarith [gridScale_pos hd hK]

theorem euclideanNorm_gridPoint_le (hd : 1 ≤ d) {K : ℕ} (hK : 1 ≤ K) (j : Fin d → Fin K) :
    euclideanNorm (gridPoint d K j) ≤ 1 / 2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hρ : (0 : ℝ) ≤ 1 / (2 * d) := by positivity
  refine (euclideanNorm_le_mul_of_abs_le_noise hρ fun i => ?_).trans_eq ?_
  · simp only [gridPoint, Pi.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_of_pos (gridScale_pos hd hK), Nat.abs_cast, ← natCast_mul_gridScale hd hK,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (j i).isLt.le) (gridScale_pos hd hK).le
  · field_simp

/-- A point where `φ_{ε,z} ≠ 0` lies within `ε/2` of `z`. -/
theorem euclideanNorm_sub_lt_of_scaledNoiseTest_ne_zero {φ : NoiseTest d}
    (hφ : tsupport (φ : Vec d → ℝ) ⊆ ball 0 (1 / 2)) {ε : ℝ} (hε : 0 < ε) {z x : Vec d}
    (h : scaledNoiseTest φ hε.ne' z x ≠ 0) : euclideanNorm (x - z) < ε / 2 := by
  rw [scaledNoiseTest_apply] at h
  exact euclideanNorm_sub_lt_of_foldrLineDeriv_ne_zero hφ [] hε (right_ne_zero_of_mul h)

/-- Rescaled bumps at distinct grid points have disjoint supports. -/
theorem scaledNoiseTest_gridPoint_mul_eq_zero {φ : NoiseTest d}
    (hφ : tsupport (φ : Vec d → ℝ) ⊆ ball 0 (1 / 2)) (hd : 1 ≤ d) {K : ℕ} (hK : 1 ≤ K)
    {j j' : Fin d → Fin K} (hjj : j ≠ j') (x : Vec d) :
    scaledNoiseTest φ (gridScale_pos hd hK).ne' (gridPoint d K j) x *
      scaledNoiseTest φ (gridScale_pos hd hK).ne' (gridPoint d K j') x = 0 := by
  by_contra h
  have h1 := euclideanNorm_sub_lt_of_scaledNoiseTest_ne_zero hφ (gridScale_pos hd hK)
    (left_ne_zero_of_mul h)
  have h2 := euclideanNorm_sub_lt_of_scaledNoiseTest_ne_zero hφ (gridScale_pos hd hK)
    (right_ne_zero_of_mul h)
  have h3 := euclideanNorm_sub_le_add (gridPoint d K j) x (gridPoint d K j')
  have h4 : euclideanNorm (gridPoint d K j - x) = euclideanNorm (x - gridPoint d K j) := by
    rw [← neg_sub, euclideanNorm_eq_norm_toLp, euclideanNorm_eq_norm_toLp, WithLp.toLp_neg,
      norm_neg]
  have := gridScale_le_euclideanNorm_sub hd hK hjj
  linarith

/-- Signed sums of the rescaled bumps on the grid are supported in `B_1`. -/
theorem tsupport_sum_scaledNoiseTest_gridPoint_subset {φ : NoiseTest d}
    (hφ : tsupport (φ : Vec d → ℝ) ⊆ ball 0 (1 / 2)) (hd : 1 ≤ d) {K : ℕ} (hK : 1 ≤ K)
    (s : (Fin d → Fin K) → ℝ) :
    tsupport ((∑ j, s j • scaledNoiseTest φ (gridScale_pos hd hK).ne' (gridPoint d K j) :
      NoiseTest d) : Vec d → ℝ) ⊆ ball 0 1 := by
  have hcont : Continuous fun x : Vec d => euclideanNorm x := by
    simp_rw [euclideanNorm_eq_norm_toLp]
    exact continuous_norm.comp (PiLp.continuous_toLp 2 _)
  refine (closure_minimal (t := {x : Vec d | euclideanNorm x ≤ 3 / 4}) ?_
    (isClosed_le hcont continuous_const)).trans ?_
  · intro x hx
    rw [Function.mem_support, testFunction_sum_apply] at hx
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hj' : scaledNoiseTest φ (gridScale_pos hd hK).ne' (gridPoint d K j) x ≠ 0 :=
      right_ne_zero_of_mul hj
    have h1 := euclideanNorm_sub_lt_of_scaledNoiseTest_ne_zero hφ (gridScale_pos hd hK) hj'
    have h2 := euclideanNorm_gridPoint_le hd hK j
    have h3 := euclideanNorm_add_le (x - gridPoint d K j) (gridPoint d K j)
    rw [sub_add_cancel] at h3
    have h4 := gridScale_le_half hd hK
    show euclideanNorm x ≤ 3 / 4
    linarith
  · intro x hx
    change euclideanNorm (x - 0) < 1
    rw [sub_zero]
    exact lt_of_le_of_lt hx (by norm_num)

/-! ### Lemma 5.16 -/

/-- **Lemma 5.16 with Remark 5.17**: let `α < d/2` and let `P` be a law of scalar white noise
(`W(f)` is a centred Gaussian of variance `‖f‖²_{L²}` for every `f ∈ C_c^∞`). Then the set of
samples `W` for which some `C` gives `|W(f)| ≤ C ‖f‖_{W^{α,∞}}` for every test `f` supported in the
unit ball is contained in a measurable set of `P`-measure zero. Being in `W^{-α,1}_loc` (the dual of
`W^{α,∞}` tests with compact support, on every bounded set) implies this bound on `B₁`, so this is
the book's conclusion.

Proof (the book's, with the print errors of ruling R3, item 6 corrected): `f_{ε,z} = ε^{d/2}
f(ε⁻¹(· - z))` for `z` in a lattice `P_ε` of mesh `ε` in a cube inside `B₁`, with
`‖Σ_z s_z f_{ε,z}‖_{W^{α,∞}} ≤ C ε^{d/2-α}` (5.23) by disjoint supports; the `W(f_{ε,z})` are
independent with variance `ε^{2d}‖f‖₂²`, so `Σ_z |W(f_{ε,z})| → √(2/π)‖f‖₂` in probability and
`P[Σ_z |W(f_{ε,z})| ≥ ‖f‖₂/2] → 1`. -/
theorem lemma_5_16 {α : ℝ≥0} (hα : (α : ℝ) < (d : ℝ) / 2) (P : Measure (NoiseSample d))
    (hP : IsWhiteNoiseLaw P) :
    ∃ N : Set (NoiseSample d), MeasurableSet N ∧ P N = 0 ∧
      {W : NoiseSample d | ∃ C : ℝ≥0, ∀ f : NoiseTest d,
          tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
          ENNReal.ofReal |W f| ≤ (C : ℝ≥0∞) * smoothSobolevInftyNorm α f} ⊆ N := by
  have hd : 1 ≤ d := by
    by_contra h
    have h0 : d = 0 := by omega
    simp [h0] at hα
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨φ, hφ, hφ2⟩ := exists_noiseTest_sq_integral_pos hd
  obtain ⟨C₀, hC₀, h523⟩ := exists_smoothSobolevInftyNorm_sum_scaledNoiseTest_le α φ hφ
  set I := ∫ y, φ y ^ 2
  set ρ : ℝ := 1 / (2 * d) with hρdef
  have hρ : 0 < ρ := by positivity
  set μ := ρ ^ d * Real.sqrt I * gaussianAbsMoment
  have hμ : 0 < μ := mul_pos (mul_pos (pow_pos hρ _) (Real.sqrt_pos.2 hφ2)) gaussianAbsMoment_pos
  set γ := (d : ℝ) / 2 - α
  have hγ : 0 < γ := by simp only [γ]; linarith
  have hK : ∀ k : ℕ, 1 ≤ k + 1 := fun k => Nat.le_add_left 1 k
  set ε : ℕ → ℝ := fun k => gridScale d (k + 1)
  have hε : ∀ k, 0 < ε k := fun k => gridScale_pos hd (hK k)
  set g : (k : ℕ) → (Fin d → Fin (k + 1)) → NoiseTest d :=
    fun k j => scaledNoiseTest φ (gridScale_pos hd (hK k)).ne' (gridPoint d (k + 1) j)
  set Y : ℕ → NoiseSample d → ℝ := fun k W => ∑ j, |W (g k j)|
  set A : ℕ → Set (NoiseSample d) := fun k => {W | Y k W < μ / 2}
  have hA : ∀ k, MeasurableSet (A k) := fun k =>
    measurableSet_lt (Finset.measurable_sum _ fun j _ =>
      (measurable_noiseSample_eval _).abs) measurable_const
  -- the probability of `A k`
  set c : ℝ := ρ ^ d * ρ ^ d * I / (μ / 2) ^ 2
  have hc : 0 ≤ c := by positivity
  have hPA : ∀ k, P (A k) ≤ ENNReal.ofReal (c / ((k + 1 : ℕ) : ℝ)) := by
    intro k
    have hK0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hKε : ((k + 1 : ℕ) : ℝ) * ε k = ρ := natCast_mul_gridScale hd (hK k)
    have hv : ∀ j, ∫ y, g k j y ^ 2 = (ε k ^ d) ^ 2 * I := fun j =>
      integral_sq_scaledNoiseTest φ (hε k) _
    have hv0 : 0 < (ε k ^ d) ^ 2 * I := by have := hε k; positivity
    have hcard : (Fintype.card (Fin d → Fin (k + 1)) : ℝ) = ((k + 1 : ℕ) : ℝ) ^ d := by
      simp
    have hsq : Real.sqrt ((ε k ^ d) ^ 2 * I) = ε k ^ d * Real.sqrt I := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg (hε k).le _)]
    have hμk : (Fintype.card (Fin d → Fin (k + 1)) : ℝ) * Real.sqrt ((ε k ^ d) ^ 2 * I) *
        gaussianAbsMoment = μ := by
      rw [hcard, hsq]
      simp only [μ]
      rw [← hKε]
      ring
    have h := measure_sum_abs_eval_lt_le hP (g k)
      (fun j j' hjj x => scaledNoiseTest_gridPoint_mul_eq_zero hφ hd (hK k) hjj x) hv0 hv
    rw [hμk] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hcard]
    have hKd : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ d := by
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hK k
      exact le_self_pow₀ this (by omega)
    have e : ((k + 1 : ℕ) : ℝ) ^ d * ((ε k ^ d) ^ 2 * I) =
        ρ ^ d * ρ ^ d * I / ((k + 1 : ℕ) : ℝ) ^ d := by
      rw [← hKε]
      field_simp
      ring
    rw [e, div_div, div_div]
    have hμ2 : 0 < (μ / 2) ^ 2 := pow_pos (half_pos hμ) 2
    exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) hφ2.le) (mul_pos hμ2 hK0)
      ((mul_le_mul_of_nonneg_left hKd hμ2.le).trans_eq (mul_comm _ _))
  have hPA0 : Tendsto (fun k => P (A k)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => c / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (c / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun k => zero_le) hPA
  -- the null set
  refine ⟨⋃ n : ℕ, ⋂ k : ℕ, ⋂ (_ : n ≤ k), A k,
    MeasurableSet.iUnion fun n => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hA k,
    measure_iUnion_null fun n => ?_, ?_⟩
  · refine le_antisymm (ge_of_tendsto hPA0 (eventually_atTop.2 ⟨n, fun k hk =>
      measure_mono (Set.iInter₂_subset k hk)⟩)) zero_le
  -- the bounded samples
  rintro W ⟨C, hC⟩
  have hY : ∀ k, Y k W ≤ C * (C₀ * ε k ^ γ) := by
    intro k
    set s : (Fin d → Fin (k + 1)) → ℝ := fun j => if 0 ≤ W (g k j) then 1 else -1
    have hs1 : ∀ j, |s j| ≤ 1 := fun j => by
      simp only [s]
      split_ifs <;> simp
    have hsW : ∀ j, |W (g k j)| = s j * W (g k j) := fun j => by
      simp only [s]
      split_ifs with h
      · rw [abs_of_nonneg h, one_mul]
      · rw [abs_of_neg (not_le.1 h)]
        ring
    set F : NoiseTest d := ∑ j, s j • g k j
    have hYF : Y k W = W F := by
      simp only [Y, F]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, hsW]
    have hb := hC F (tsupport_sum_scaledNoiseTest_gridPoint_subset hφ hd (hK k) s)
    have hn := h523 (gridPoint d (k + 1)) s (hε k) ((gridScale_le_half hd (hK k)).trans
      (by norm_num)) hs1 fun j j' hjj => gridScale_le_euclideanNorm_sub hd (hK k) hjj
    have hb' : ENNReal.ofReal |W F| ≤ ENNReal.ofReal (C * (C₀ * ε k ^ γ)) := by
      refine hb.trans ?_
      rw [ENNReal.ofReal_mul (NNReal.coe_nonneg C), ENNReal.ofReal_coe_nnreal]
      gcongr
    have h := (ENNReal.ofReal_le_ofReal_iff (by have := hε k; positivity)).1 hb'
    rw [hYF]
    exact (le_abs_self _).trans h
  have hlim : Tendsto (fun k => (C : ℝ) * (C₀ * ε k ^ γ)) atTop (𝓝 0) := by
    have h0 : Tendsto ε atTop (𝓝 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat ρ).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp only [Function.comp_apply, ε, gridScale, ρ]
    have h1 := h0.rpow_const (p := γ) (Or.inr hγ.le)
    rw [Real.zero_rpow hγ.ne'] at h1
    simpa using (h1.const_mul C₀).const_mul (C : ℝ)
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (half_pos hμ)))
  exact Set.mem_iUnion.2 ⟨n, Set.mem_iInter₂.2 fun k hk => (hY k).trans_lt (hn k hk)⟩

end QSH.WhiteNoise
