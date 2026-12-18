import QuantitativeStochasticHomogenization.Ch06.Sec04.PlanarCorrectorFields
import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomTwoScaleX
import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomLatticeSums

/-!
# Remark 6.5 at `d = 2`: (6.25) with `|log ε|^{1/2}`

Armstrong–Kuusi–Mourrat, Remark 6.5, (6.25) in `d = 2` ("By Theorem 4.1, Proposition 6.2 and
Lemma A.4", p. 252), on the route of `RandomTwoScaleX` (`d ≥ 3`) with a new per-cube
bound for the fields of `PlanarCorrectorFields`:
* `cubeMeanL2_sub_le_ball`: `εn + 2ε□₀` rescales to `n + 2□₀ ⊆ B_2(n)`, `|B_2| / |2□₀| = π`;
* `PlanarCorrectorFields.cubeMeanL2_corr_le`, `cubeMeanL2Matrix_flux_le`: the cube norms of
  `φ^ε_{e_k}` and `S^ε_{e_k}` (coordinate slopes, also used for the layer norms of (6.47));
  `cubeTerm_le_twoScaleCubeBound`: every slope `|e| = 1`, by linearity in `e`;
* `PlanarCorrectorFields.corrCubeBound`, `fluxEntryBound`: (4.6) and (4.7) for `φ`, (6.15) and
  (6.16) twice for `S`; `exists_osBound_planarCubeBounds` bounds them by `O_s(K |log ε|^{1/2})`
  (the filled gap of (6.25) at `d = 2` is marked there);
* `exists_osBound_planarTwoScaleBound`: Lemma A.4 on the lattice box
  (`osBound_weighted_lq_finset_sum`);
* `twoScaleXOn_stochastic_bound_two`: (6.25) at `d = 2`, `s ∈ (0, 2)`, `Λ ≥ 1`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-! ## Planar geometry -/

/-- `|B_r(z)| = π r²` in the plane. -/
theorem volume_ball_vecTwo (z : Vec 2) (r : ℝ) :
    volume (ball z r) = ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi := by
  have h : ball z r =
      (WithLp.toLp 2 : Vec 2 → EuclideanSpace ℝ (Fin 2)) ⁻¹' Metric.ball (WithLp.toLp 2 z) r := by
    ext x
    simp only [ball, Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_eq_norm,
      ← WithLp.toLp_sub, euclideanNorm_eq_norm_toLp]
  rw [h, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet, EuclideanSpace.volume_ball_fin_two]

/-- `z + 2□₀ ⊆ B_2(z)` in the plane (`|x - z| < √2`). -/
theorem cube_two_subset_ball_vecTwo (z : Vec 2) : cube z 2 ⊆ ball z 2 := by
  intro x hx
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩ := And.intro (abs_lt.1 (hx 0)) (abs_lt.1 (hx 1))
  show Real.sqrt (∑ i, (x - z) i * (x - z) i) < 2
  rw [Real.sqrt_lt' two_pos]
  simp only [Fin.sum_univ_two, Pi.sub_apply]
  norm_num at a0 b0 a1 b1
  nlinarith

/-- `|v| ≤ 2N` in the plane when `|v_i| ≤ N`. -/
theorem euclideanNorm_vecTwo_le {v : Vec 2} {N : ℝ} (hv : ∀ i, |v i| ≤ N) :
    euclideanNorm v ≤ 2 * N := by
  have e : euclideanNorm v = Real.sqrt (v 0 * v 0 + v 1 * v 1) := by
    simp only [euclideanNorm, euclideanSq, dot, Fin.sum_univ_two]
  rw [e, Real.sqrt_le_left (by linarith [abs_nonneg (v 0), hv 0])]
  have := hv 0
  have := hv 1
  nlinarith [abs_mul_abs_self (v 0), abs_mul_abs_self (v 1), abs_nonneg (v 0), abs_nonneg (v 1)]

/-- An entry of `B - D` from the Frobenius norms of `A - B` and `A - D`. -/
theorem abs_entry_sub_le_frobeniusNorm_add {d : ℕ} (A B D : Mat d) (i j : Fin d) :
    |B i j - D i j| ≤ frobeniusNorm (A - B) + frobeniusNorm (A - D) := by
  have e1 : |(A - B) i j| ≤ frobeniusNorm (A - B) :=
    Real.abs_le_sqrt (sq_entry_le_frobeniusSq (A - B) i j)
  have e2 : |(A - D) i j| ≤ frobeniusNorm (A - D) :=
    Real.abs_le_sqrt (sq_entry_le_frobeniusSq (A - D) i j)
  simp only [Matrix.sub_apply] at e1 e2
  exact abs_le.2 ⟨by linarith [abs_le.1 e1, abs_le.1 e2], by linarith [abs_le.1 e1, abs_le.1 e2]⟩

/-- **The cube term by the oscillation on `B_2(n)`** (deterministic, `d = 2`): for `(f - c)² ≤ Q`
with `Q` integrable on `B_2(n)` and `|c - c'| ≤ B`,
`‖f(·/ε) - c'‖_{L̲²(εn + 2ε□₀)} ≤ √π (⨍_{B_2(n)} Q)^{1/2} + B`: rescaling to `n + 2□₀`,
`n + 2□₀ ⊆ B_2(n)` and `|B_2| / |2□₀| = π`. -/
theorem cubeMeanL2_sub_le_ball {ε : ℝ} (hε : 0 < ε) {f : Vec 2 → ℝ} (hf : Measurable f)
    (n : LatticeIndex 2) {c c' B : ℝ} {Q : Vec 2 → ℝ} (hfQ : ∀ x, (f x - c) ^ 2 ≤ Q x)
    (hQ : IntegrableOn Q (ball (latticeShift n) 2)) (hB : |c - c'| ≤ B) :
    cubeMeanL2 ε (fun x => f (ε⁻¹ • x) - c') (ε • latticeShift n) ≤
      ENNReal.ofReal (Real.sqrt Real.pi *
        Real.sqrt (⨍ x in ball (latticeShift n) 2, Q x ∂volume) + B) := by
  set ν := PDE.normalizedVolumeOn (cube (ε • latticeShift n) (2 * ε)) with hν
  have : IsProbabilityMeasure ν :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top
      (pos_iff_ne_zero.mpr (volume_cube_ne_zero _ (by positivity))) (volume_cube_lt_top _ _)
  have hI0 : 0 ≤ ∫ x in ball (latticeShift n) 2, Q x :=
    integral_nonneg fun x => (sq_nonneg _).trans (hfQ x)
  have havg : ⨍ x in ball (latticeShift n) 2, Q x ∂volume =
      (4 * Real.pi)⁻¹ * ∫ x in ball (latticeShift n) 2, Q x := by
    rw [setAverage_eq, smul_eq_mul, measureReal_def, volume_ball_vecTwo,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    norm_num
  have hG : Measurable fun y => ‖f y - c‖ₑ ^ (2 : ℝ) := (hf.sub measurable_const).enorm.pow_const _
  have hm : Measurable fun x => f (ε⁻¹ • x) - c := (hf.comp (measurable_const_smul _)).sub
    measurable_const
  have hcoef : (volume (cube (ε • latticeShift n) (2 * ε)))⁻¹ * ENNReal.ofReal (ε ^ 2) ≤
      ENNReal.ofReal (1 / 4) := by
    rw [volume_cube_eq_ofReal_pow, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))
  have hfirst : eLpNorm (fun x => f (ε⁻¹ • x) - c) 2 ν ≤ ENNReal.ofReal (Real.sqrt Real.pi *
      Real.sqrt (⨍ x in ball (latticeShift n) 2, Q x ∂volume)) := by
    refine eLpNorm_two_le_of_lintegral_le hm.aestronglyMeasurable ?_
    calc ∫⁻ x, ‖f (ε⁻¹ • x) - c‖ₑ ^ (2 : ℝ) ∂ν
        = (volume (cube (ε • latticeShift n) (2 * ε)))⁻¹ * ENNReal.ofReal (ε ^ 2) *
            ∫⁻ y in cube (latticeShift n) 2, ‖f y - c‖ₑ ^ (2 : ℝ) := by
          rw [hν, PDE.normalizedVolumeOn, lintegral_smul_measure, smul_eq_mul, mul_assoc,
            ← setLIntegral_cube_comp_inv_smul hε _ 2 hG]
      _ ≤ ENNReal.ofReal (1 / 4) * ∫⁻ y in ball (latticeShift n) 2, ‖f y - c‖ₑ ^ (2 : ℝ) :=
          mul_le_mul' hcoef (lintegral_mono_set (cube_two_subset_ball_vecTwo _))
      _ ≤ ENNReal.ofReal (1 / 4) *
            ENNReal.ofReal (Real.sqrt (∫ x in ball (latticeShift n) 2, Q x)) ^ (2 : ℝ) :=
          by gcongr; exact setLIntegral_enorm_rpow_two_le (f := fun y => f y - c) hfQ hQ
      _ = _ := by
          rw [ENNReal.rpow_two, ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num), havg,
            mul_pow, Real.sq_sqrt hI0, Real.sq_sqrt Real.pi_pos.le,
            Real.sq_sqrt (by positivity)]
          congr 1
          field_simp
  have hsplit : (fun x => f (ε⁻¹ • x) - c') = (fun x => f (ε⁻¹ • x) - c) + fun _ => c - c' := by
    funext x; simp only [Pi.add_apply]; ring
  unfold cubeMeanL2 PDE.eLpMeanNormOn
  rw [← hν, hsplit]
  refine (eLpNorm_add_le (by norm_num)).trans ?_
  rw [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero ν), measure_univ,
    ENNReal.one_rpow, mul_one, ENNReal.ofReal_add (by positivity) ((abs_nonneg _).trans hB)]
  exact add_le_add hfirst (by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hB)

/-- `(g - c)²` is integrable on `B_2(n)` when `g` is square integrable on `B_{|n| + 2}(0)`. -/
theorem integrableOn_sub_sq_ball_latticeShift {g : Vec 2 → ℝ} {n : LatticeIndex 2}
    (hg : MemLp g 2 (volume.restrict (ball 0 (euclideanNorm (latticeShift n - 0) + 2))))
    (c : ℝ) : IntegrableOn (fun x => (g x - c) ^ 2) (ball (latticeShift n) 2) := by
  have : IsFiniteMeasure (volume.restrict (ball (latticeShift n) 2)) :=
    isFiniteMeasure_restrict.mpr (by
      rw [volume_ball_vecTwo]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
  exact ((hg.mono_measure (Measure.restrict_mono (ball_subset_ball_of_norm le_rfl) le_rfl)).sub
    (memLp_const c)).integrable_sq

/-- **Linearity of the cube term** (deterministic): for `f_e = ∑_k e_k f_k` with `|e_k| ≤ 1` and
integrable heat averages, `‖f_e(·/ε) - (f_e ∗ Φ_{1/ε})(0)‖_{L̲²}` is at most the sum over `k` of
the same norms of `f_k`. -/
theorem cubeMeanL2_sum_sub_heat_le {ε : ℝ} {f : Fin 2 → Vec 2 → ℝ} (hf : ∀ k, Measurable (f k))
    (hi : ∀ k, Integrable fun y => heatKernel 0 ε⁻¹ y * f k y) {e : Vec 2}
    (he : ∀ k, |e k| ≤ 1) (z : Vec 2) :
    cubeMeanL2 ε (fun x => (∑ k, e k * f k (ε⁻¹ • x)) -
        ∫ y, heatKernel 0 ε⁻¹ y * ∑ k, e k * f k y) z ≤
      ∑ k, cubeMeanL2 ε (fun x => f k (ε⁻¹ • x) - ∫ y, heatKernel 0 ε⁻¹ y * f k y) z := by
  have hint : (∫ y, heatKernel 0 ε⁻¹ y * ∑ k, e k * f k y) =
      ∑ k, e k * ∫ y, heatKernel 0 ε⁻¹ y * f k y := by
    have h : (fun y => heatKernel 0 ε⁻¹ y * ∑ k, e k * f k y) =
        fun y => ∑ k, e k * (heatKernel 0 ε⁻¹ y * f k y) := by
      funext y
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h, integral_finsetSum _ fun k _ => (hi k).const_mul (e k)]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  have hfun : (fun x => (∑ k, e k * f k (ε⁻¹ • x)) -
      ∫ y, heatKernel 0 ε⁻¹ y * ∑ k, e k * f k y) =
      ∑ k, fun x => e k * (f k (ε⁻¹ • x) - ∫ y, heatKernel 0 ε⁻¹ y * f k y) := by
    funext x
    rw [hint, Finset.sum_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  unfold cubeMeanL2 PDE.eLpMeanNormOn
  rw [hfun]
  refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun k _ => ?_)
  refine eLpNorm_mono (measurable_const.mul (((hf k).comp (measurable_const_smul _)).sub
    measurable_const)).aestronglyMeasurable fun x => ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (he k)

/-- `2 + (R + m)/r ≤ (4 + 2R₀)/ε` for `R ≤ 1/ε`, `r ≥ 1`, `m ≤ 2(⌈R₀/ε⌉ + 1)` and `ε ≤ 1/2`:
the argument of the logarithm of (4.7) and (6.16) at the lattice points of the box. -/
theorem two_add_div_le_div {ε R₀ R r m : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hR₀ : 0 ≤ R₀)
    (hR : 0 ≤ R) (hRε : R ≤ ε⁻¹) (hr : 1 ≤ r) (hm0 : 0 ≤ m)
    (hm : m ≤ 2 * ((⌈R₀ / ε⌉₊ : ℝ) + 1)) :
    2 + (R + m) / r ≤ (4 + 2 * R₀) / ε := by
  have h2 : 2 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith
  have hc : (⌈R₀ / ε⌉₊ : ℝ) < R₀ * ε⁻¹ + 1 := by
    rw [← div_eq_mul_inv]; exact Nat.ceil_lt_add_one (div_nonneg hR₀ hε.le)
  have hdiv : (R + m) / r ≤ R + m := div_le_self (by positivity) hr
  rw [div_eq_mul_inv (4 + 2 * R₀)]
  nlinarith

/-- `1 ≤ 2 |log ε|^{1/2}` for `ε ∈ (0, 1/2]`. -/
theorem one_le_two_mul_sqrt_abs_log {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    1 ≤ 2 * Real.sqrt |Real.log ε| := by
  have h2 : 2 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith
  have hl : (1 / 2) ^ 2 ≤ |Real.log ε| := by
    rw [abs_of_neg (Real.log_neg hε (by linarith)), ← Real.log_inv]
    linarith [Real.log_two_gt_d9, Real.log_le_log two_pos h2]
  linarith [Real.sqrt_le_sqrt hl, Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 2 by norm_num)]

variable {Λ : ℝ}

/-! ## (6.25) at `d = 2` -/

namespace PlanarCorrectorFields

variable {P : Measure (CoefficientField 2 Λ)} {δ s C : ℝ}

/-- The per-cube bound of `‖φ^ε_{e_k}‖_{L̲²(εn + 2ε □₀)}` at `d = 2`: `√π` times (4.6) at the
centre `n` (`n + 2□₀ ⊆ B_2(n)`, `|B_2| / |2□₀| = π`), plus (4.7) between `(n, 2)` and `(0, 1/ε)`. -/
def corrCubeBound (F : PlanarCorrectorFields P δ s C) (ε : ℝ) (k : Fin 2) (n : LatticeIndex 2)
    (a : CoefficientField 2 Λ) : ℝ :=
  Real.sqrt Real.pi * Real.sqrt (⨍ x in ball (latticeShift n) 2,
      (F.φ k a x - ∫ y, heatKernel (latticeShift n) 2 y * F.φ k a y) ^ 2 ∂volume) +
    |(∫ y, heatKernel (latticeShift n) 2 y * F.φ k a y) - ∫ y, heatKernel 0 ε⁻¹ y * F.φ k a y|

/-- The per-entry bound of `‖(S^ε_{e_k})_{ij}‖_{L̲²(εn + 2ε □₀)}` at `d = 2`: `√π` times (6.15) at
the centre `n`, plus (6.16) between `(n, 1)` and `(n, 2)` and between `(n, 1)` and `(0, 1/ε)`
(Frobenius norm, `|M_ij| ≤ |M|_F`). -/
def fluxEntryBound (F : PlanarCorrectorFields P δ s C) (ε : ℝ) (k : Fin 2) (n : LatticeIndex 2)
    (a : CoefficientField 2 Λ) : ℝ :=
  Real.sqrt Real.pi * Real.sqrt (⨍ x in ball (latticeShift n) 2, frobeniusNorm (F.S k a x -
      Matrix.of fun i j => ∫ y, heatKernel (latticeShift n) 2 y * F.S k a y i j) ^ 2 ∂volume) +
    frobeniusNorm (Matrix.of fun i j =>
      (∫ y, heatKernel (latticeShift n) 1 y * F.S k a y i j) -
        ∫ y, heatKernel (latticeShift n) 2 y * F.S k a y i j) +
    frobeniusNorm (Matrix.of fun i j =>
      (∫ y, heatKernel (latticeShift n) 1 y * F.S k a y i j) -
        ∫ y, heatKernel 0 ε⁻¹ y * F.S k a y i j)

/-- The per-cube bound of `∑_{i,j} ‖(S^ε_{e_k})_{ij}‖_{L̲²(εn + 2ε □₀)}` (`cubeMeanL2Matrix`). -/
def fluxCubeBound (F : PlanarCorrectorFields P δ s C) (ε : ℝ) (k : Fin 2) (n : LatticeIndex 2)
    (a : CoefficientField 2 Λ) : ℝ :=
  ∑ _i : Fin 2, ∑ _j : Fin 2, F.fluxEntryBound ε k n a

/-- **The majorant of the cube term of (6.23)** at `z = εn`, `d = 2`, for every unit slope. -/
def twoScaleCubeBound (F : PlanarCorrectorFields P δ s C) (ε : ℝ) (n : LatticeIndex 2)
    (a : CoefficientField 2 Λ) : ℝ :=
  ∑ k, F.fluxCubeBound ε k n a + ∑ k, F.corrCubeBound ε k n a

/-- **The majorant of `X_{ε,p}`** (6.23) on a set contained in `{|x_i| ≤ R₀}`, `d = 2`:
`(ε² ∑_{|n_i| ≤ ⌈R₀/ε⌉ + 1} twoScaleCubeBound(ε, n)^q)^{1/q}`, `q = 2p/(p - 2)`. -/
def twoScaleBound (F : PlanarCorrectorFields P δ s C) (R₀ : ℝ) (p : ℝ≥0∞) (ε : ℝ)
    (a : CoefficientField 2 Λ) : ℝ :=
  (∑ n ∈ latticeBox 2 (⌈R₀ / ε⌉₊ + 1), ε ^ 2 * F.twoScaleCubeBound ε n a ^ dualExponent p) ^
    (1 / dualExponent p)

theorem corrCubeBound_nonneg (F : PlanarCorrectorFields P δ s C) (ε : ℝ) (k : Fin 2)
    (n : LatticeIndex 2) (a : CoefficientField 2 Λ) : 0 ≤ F.corrCubeBound ε k n a :=
  add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (abs_nonneg _)

theorem fluxEntryBound_nonneg (F : PlanarCorrectorFields P δ s C) (ε : ℝ) (k : Fin 2)
    (n : LatticeIndex 2) (a : CoefficientField 2 Λ) : 0 ≤ F.fluxEntryBound ε k n a :=
  add_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

theorem fluxCubeBound_nonneg (F : PlanarCorrectorFields P δ s C) (ε : ℝ) (k : Fin 2)
    (n : LatticeIndex 2) (a : CoefficientField 2 Λ) : 0 ≤ F.fluxCubeBound ε k n a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => F.fluxEntryBound_nonneg ε k n a

/-- **The cube norm of `φ^ε_{e_k}` at `d = 2`** is at most `corrCubeBound` (deterministic, on the
event of `ae_memLp_ball`): `cubeMeanL2_sub_le_ball` with `c = (φ_k ∗ Φ_{n,2})`,
`c' = (φ_k ∗ Φ_{0,1/ε})`, `Q = (φ_k - c)²`. -/
theorem cubeMeanL2_corr_le (F : PlanarCorrectorFields P δ s C) {a : CoefficientField 2 Λ}
    {k : Fin 2} (hL2 : ∀ R : ℝ, 0 < R → MemLp (F.φ k a) 2 (volume.restrict (ball 0 R)))
    {ε : ℝ} (hε : 0 < ε) (n : LatticeIndex 2) :
    cubeMeanL2 ε (rescaledCorrector ε (F.φ k a)) (ε • latticeShift n) ≤
      ENNReal.ofReal (F.corrCubeBound ε k n a) :=
  cubeMeanL2_sub_le_ball hε ((F.measurable_φ k).comp measurable_prodMk_left) n
    (fun _ => le_rfl) (integrableOn_sub_sq_ball_latticeShift
      (hL2 _ (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) two_pos)) _) le_rfl

/-- **The cube norm of `S^ε_{e_k}` at `d = 2`** is at most `fluxCubeBound` (deterministic, on the
event of `ae_memLp_ball`): entrywise `cubeMeanL2_sub_le_ball` with `Q = |S_k - (S_k ∗ Φ_{n,2})|²`
and `|M_ij| ≤ |M|_F` for the two heat differences. -/
theorem cubeMeanL2Matrix_flux_le (F : PlanarCorrectorFields P δ s C)
    {a : CoefficientField 2 Λ} {k : Fin 2}
    (hL2 : ∀ R : ℝ, 0 < R → ∀ i j,
      MemLp (fun x => F.S k a x i j) 2 (volume.restrict (ball 0 R)))
    {ε : ℝ} (hε : 0 < ε) (n : LatticeIndex 2) :
    cubeMeanL2Matrix ε (rescaledFluxCorrector ε (F.S k a)) (ε • latticeShift n) ≤
      ENNReal.ofReal (F.fluxCubeBound ε k n a) := by
  have hR : 0 < euclideanNorm (latticeShift n - 0) + 2 :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) two_pos
  set M₂ : Mat 2 := Matrix.of fun i j => ∫ y, heatKernel (latticeShift n) 2 y * F.S k a y i j
  have hE : ∀ i j, cubeMeanL2 ε (fun x => rescaledFluxCorrector ε (F.S k a) x i j)
      (ε • latticeShift n) ≤ ENNReal.ofReal (F.fluxEntryBound ε k n a) := by
    intro i j
    have heq : (fun x => rescaledFluxCorrector ε (F.S k a) x i j) =
        fun x => F.S k a (ε⁻¹ • x) i j - ∫ y, heatKernel 0 ε⁻¹ y * F.S k a y i j := by
      funext x
      simp only [rescaledFluxCorrector, Matrix.of_apply]
    have hQ : (fun x => frobeniusNorm (F.S k a x - M₂) ^ 2) =
        fun x => ∑ i', ∑ j', (F.S k a x i' j' - M₂ i' j') ^ 2 := by
      funext x
      rw [frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg _)]
      simp only [frobeniusSq, sq]
      rfl
    rw [heq]
    refine (cubeMeanL2_sub_le_ball hε ((measurable_entry_of_measurable
      (F.measurable_S k) i j).comp measurable_prodMk_left) n (c := M₂ i j)
      (Q := fun x => frobeniusNorm (F.S k a x - M₂) ^ 2) (fun x => ?_) ?_
      (abs_entry_sub_le_frobeniusNorm_add
        (Matrix.of fun i j => ∫ y, heatKernel (latticeShift n) 1 y * F.S k a y i j) M₂
        (Matrix.of fun i j => ∫ y, heatKernel 0 ε⁻¹ y * F.S k a y i j) i j)).trans_eq
      (congrArg ENNReal.ofReal (add_assoc _ _ _).symm)
    · rw [frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg _)]
      exact sq_entry_le_frobeniusSq (F.S k a x - M₂) i j
    · rw [hQ]
      exact integrable_finsetSum _ fun i' _ => integrable_finsetSum _ fun j' _ =>
        integrableOn_sub_sq_ball_latticeShift (hL2 _ hR i' j') _
  rw [cubeMeanL2Matrix, fluxCubeBound, ENNReal.ofReal_sum_of_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => F.fluxEntryBound_nonneg ε k n a]
  exact Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => hE i j).trans_eq
    (ENNReal.ofReal_sum_of_nonneg fun _ _ => F.fluxEntryBound_nonneg ε k n a).symm

theorem twoScaleCubeBound_nonneg (F : PlanarCorrectorFields P δ s C) (ε : ℝ)
    (n : LatticeIndex 2) (a : CoefficientField 2 Λ) : 0 ≤ F.twoScaleCubeBound ε n a :=
  add_nonneg (Finset.sum_nonneg fun k _ => F.fluxCubeBound_nonneg ε k n a)
    (Finset.sum_nonneg fun k _ => F.corrCubeBound_nonneg ε k n a)

/-- **The cube term of (6.23) at `z = εn`, `d = 2`** is at most `twoScaleCubeBound`, for every
unit slope, on the event of `ae_memLp_ball` and `ae_integrable_heat` (deterministic). -/
theorem cubeTerm_le_twoScaleCubeBound (F : PlanarCorrectorFields P δ s C)
    {a : CoefficientField 2 Λ}
    (hL2 : ∀ (k : Fin 2) (R : ℝ), 0 < R → MemLp (F.φ k a) 2 (volume.restrict (ball 0 R)) ∧
      ∀ i j, MemLp (fun x => F.S k a x i j) 2 (volume.restrict (ball 0 R)))
    (hH : ∀ (k : Fin 2) (n : LatticeIndex 2) (r : ℝ), 1 ≤ r →
      Integrable (fun y => heatKernel (latticeShift n) r y * F.φ k a y) ∧
        ∀ i j, Integrable (fun y => heatKernel (latticeShift n) r y * F.S k a y i j))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {φ' : Vec 2 → Vec 2 → ℝ} {S' : Vec 2 → Vec 2 → Mat 2}
    (hφ' : ∀ e x, φ' e x = ∑ k, e k * F.φ k a x) (hS' : ∀ e x, S' e x = ∑ k, e k • F.S k a x)
    {e : Vec 2} (he : euclideanNorm e = 1) (n : LatticeIndex 2) :
    cubeMeanL2Matrix ε (rescaledFluxCorrector ε (S' e)) (ε • latticeShift n) +
        cubeMeanL2 ε (rescaledCorrector ε (φ' e)) (ε • latticeShift n) ≤
      ENNReal.ofReal (F.twoScaleCubeBound ε n a) := by
  have hek : ∀ k, |e k| ≤ 1 := fun k => (abs_apply_le_euclideanNorm e k).trans he.le
  have hr : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have h0 : latticeShift (0 : LatticeIndex 2) = 0 := by funext i; simp [latticeShift]
  have hφm : ∀ k, Measurable (F.φ k a) := fun k => (F.measurable_φ k).comp measurable_prodMk_left
  have hSm : ∀ k i j, Measurable fun x => F.S k a x i j := fun k i j =>
    (measurable_entry_of_measurable (F.measurable_S k) i j).comp measurable_prodMk_left
  have hφ : cubeMeanL2 ε (rescaledCorrector ε (φ' e)) (ε • latticeShift n) ≤
      ∑ k, cubeMeanL2 ε (rescaledCorrector ε (F.φ k a)) (ε • latticeShift n) := by
    have heq : rescaledCorrector ε (φ' e) = fun x => (∑ k, e k * F.φ k a (ε⁻¹ • x)) -
        ∫ y, heatKernel 0 ε⁻¹ y * ∑ k, e k * F.φ k a y := by
      funext x; simp only [rescaledCorrector, hφ']
    rw [heq]
    exact cubeMeanL2_sum_sub_heat_le hφm (fun k => by simpa only [h0] using (hH k 0 ε⁻¹ hr).1)
      hek _
  have hS1 : ∀ i j, cubeMeanL2 ε (fun x => rescaledFluxCorrector ε (S' e) x i j)
      (ε • latticeShift n) ≤ ∑ k, cubeMeanL2 ε (fun x => rescaledFluxCorrector ε (F.S k a) x i j)
        (ε • latticeShift n) := by
    intro i j
    have heq : (fun x => rescaledFluxCorrector ε (S' e) x i j) = fun x =>
        (∑ k, e k * F.S k a (ε⁻¹ • x) i j) -
          ∫ y, heatKernel 0 ε⁻¹ y * ∑ k, e k * F.S k a y i j := by
      funext x
      simp only [rescaledFluxCorrector, Matrix.of_apply, hS', Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
    rw [heq]
    exact cubeMeanL2_sum_sub_heat_le (f := fun k y => F.S k a y i j) (fun k => hSm k i j)
      (fun k => by simpa only [h0] using (hH k 0 ε⁻¹ hr).2 i j) hek _
  have hS : cubeMeanL2Matrix ε (rescaledFluxCorrector ε (S' e)) (ε • latticeShift n) ≤
      ∑ k, cubeMeanL2Matrix ε (rescaledFluxCorrector ε (F.S k a)) (ε • latticeShift n) :=
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hS1 i j).trans_eq
      ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm)
  rw [twoScaleCubeBound, ENNReal.ofReal_add
      (Finset.sum_nonneg fun k _ => F.fluxCubeBound_nonneg ε k n a)
      (Finset.sum_nonneg fun k _ => F.corrCubeBound_nonneg ε k n a),
    ENNReal.ofReal_sum_of_nonneg fun k _ => F.fluxCubeBound_nonneg ε k n a,
    ENNReal.ofReal_sum_of_nonneg fun k _ => F.corrCubeBound_nonneg ε k n a]
  exact add_le_add (hS.trans (Finset.sum_le_sum fun k _ =>
      F.cubeMeanL2Matrix_flux_le (fun R hR => (hL2 k R hR).2) hε0 n))
    (hφ.trans (Finset.sum_le_sum fun k _ =>
      F.cubeMeanL2_corr_le (fun R hR => (hL2 k R hR).1) hε0 n))

/-- **(6.25) at `d = 2`, the deterministic half**: almost surely, for all correctors
`φ_e = ∑_k e_k φ_{e_k}`, `S_e = ∑_k e_k S_{e_k}`, every `p > 2` and every `ε ∈ (0, 1/2]`,
`X_{ε,p}(U) ≤ twoScaleBound(R₀, p, ε)`, for `U ⊆ {|x_i| ≤ R₀}`. -/
theorem ae_twoScaleXOn_le (F : PlanarCorrectorFields P δ s C) {U : Set (Vec 2)} {R₀ : ℝ}
    (hU : ∀ x ∈ U, ∀ i, |x i| ≤ R₀) :
    ∀ᵐ a ∂P, ∀ (φ' : Vec 2 → Vec 2 → ℝ) (S' : Vec 2 → Vec 2 → Mat 2),
      (∀ e x, φ' e x = ∑ k, e k * F.φ k a x) → (∀ e x, S' e x = ∑ k, e k • F.S k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        twoScaleXOn U ε p φ' S' ≤ ENNReal.ofReal (F.twoScaleBound R₀ p ε a) := by
  filter_upwards [F.ae_memLp_ball, F.ae_integrable_heat] with a hL2 hH
  intro φ' S' hφ' hS' p hp ε hε0 hε1
  unfold twoScaleXOn
  exact iSup_le fun e => latticeLqNorm_le_ofReal hε0 (dualExponent_pos hp)
    (fun n hn => mem_latticeBox_of_mem_cubeThickening hε0 hU hn)
    (fun n => F.twoScaleCubeBound_nonneg ε n a)
    (fun n _ => F.cubeTerm_le_twoScaleCubeBound hL2 hH hε0 (by linarith) hφ' hS' e.2 n)

end PlanarCorrectorFields

/-- **The per-cube bounds at `d = 2`**: `O_s(K |log ε|^{1/2})` at every lattice point
of the box `|n_i| ≤ ⌈R₀/ε⌉ + 1`, `K` chosen before the law. Filled gap:
the per-cube bound behind (6.25) at `d = 2` (p. 252, "By Theorem 4.1, Proposition 6.2
and Lemma A.4", not spelled out); (4.6) and (6.15) at the lattice centre `n`, (4.7)
once at `(n, 2) ↔ (0, 1/ε)`, (6.16) twice at `r = 1`, `(n, 1) ↔ (n, 2)` and `(n, 1) ↔ (0, 1/ε)`;
every use inside the printed ranges; the factor `log^{1/2}` by `sqrt_log_le_mul_sqrt_abs_log`. -/
theorem exists_osBound_planarCubeBounds {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {δ s C : ℝ} (hs : 1 ≤ s)
    (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ F : PlanarCorrectorFields P δ s C, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∀ n ∈ latticeBox 2 (⌈R₀ / ε⌉₊ + 1), ∀ k : Fin 2,
        OsBound P (F.corrCubeBound ε k n) s (K * Real.sqrt |Real.log ε|) ∧
          OsBound P (F.fluxCubeBound ε k n) s (K * Real.sqrt |Real.log ε|) := by
  refine ⟨8 * C * (Real.sqrt Real.pi + Real.sqrt (1 + Real.log (4 + 2 * R₀) / Real.log 2)),
    by positivity,
    fun P hP F ε hε hε2 n hn k => ?_⟩
  set L := Real.sqrt |Real.log ε| with hLdef
  set A := Real.sqrt (1 + Real.log (4 + 2 * R₀) / Real.log 2) with hA
  have hL1 : 1 ≤ 2 * L := one_le_two_mul_sqrt_abs_log hε hε2
  have h2 : 2 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith
  have hs2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  have hN : ∀ v : Vec 2, (∀ i, |v i| ≤ (⌈R₀ / ε⌉₊ : ℝ) + 1) →
      euclideanNorm v ≤ 2 * ((⌈R₀ / ε⌉₊ : ℝ) + 1) := fun v hv => euclideanNorm_vecTwo_le hv
  have hn' : ∀ i, |(latticeShift n - 0) i| ≤ (⌈R₀ / ε⌉₊ : ℝ) + 1 := fun i => by
    have := mem_latticeBox.1 hn i
    simp only [sub_zero, latticeShift]
    exact_mod_cast this
  have hlog : ∀ R r m : ℝ, 0 ≤ R → R ≤ ε⁻¹ → 1 ≤ r → 0 ≤ m → m ≤ 2 * ((⌈R₀ / ε⌉₊ : ℝ) + 1) →
      C * Real.sqrt (Real.log (2 + (R + m) / r)) ≤ C * A * L := fun R r m hR hRε hr hm0 hm => by
    have hB : 0 < 2 + (R + m) / r := by
      have := div_nonneg (add_nonneg hR hm0) (zero_le_one.trans hr); linarith
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sqrt_log_le_mul_sqrt_abs_log (by linarith) hε hε2 hB
      (two_add_div_le_div hε hε2 hR₀ hR hRε hr hm0 hm)) hC.le
  have e1 : Real.sqrt Real.pi * C ≤ Real.sqrt Real.pi * C * (2 * L) :=
    le_mul_of_one_le_right (by positivity) hL1
  have p1 : 0 ≤ Real.sqrt Real.pi * C * L := by positivity
  have p2 : 0 ≤ C * A * L := by positivity
  have hm1 := hN _ hn'
  have hm2 := hN (latticeShift n - latticeShift n)
    (fun i => by simp only [sub_self, Pi.zero_apply, abs_zero]; positivity)
  have hm0 : ∀ v : Vec 2, 0 ≤ euclideanNorm v := fun v => Real.sqrt_nonneg _
  constructor
  · have h := osBound_add ((F.osBound_φ_ball k n).const_mul (Real.sqrt_pos.2 Real.pi_pos))
      (F.osBound_φ_heat k 2 ε⁻¹ le_rfl h2 (latticeShift n) 0) hs
    refine h.mono_scale ?_
    have := hlog ε⁻¹ 2 _ (by positivity) le_rfl one_le_two (hm0 _) hm1
    linarith
  · have h := osBound_add (osBound_add ((F.osBound_S_ball k n).const_mul
        (Real.sqrt_pos.2 Real.pi_pos))
      (F.osBound_S_heat k 1 2 le_rfl (by rw [lt_div_iff₀ (by positivity)]; linarith)
        (latticeShift n) (latticeShift n)) hs)
      (F.osBound_S_heat k 1 ε⁻¹ le_rfl (by rw [lt_div_iff₀ (by positivity)]; linarith)
        (latticeShift n) 0) hs
    have hfl : F.fluxCubeBound ε k n = fun a => 4 * F.fluxEntryBound ε k n a := by
      funext a; simp only [PlanarCorrectorFields.fluxCubeBound, Finset.sum_const]; norm_num; ring
    rw [hfl]
    refine (h.const_mul four_pos).mono_scale ?_
    have := hlog 2 1 _ two_pos.le h2 le_rfl (hm0 _) hm2
    have := hlog ε⁻¹ 1 _ (by positivity) le_rfl le_rfl (hm0 _) hm1
    linarith

/-- **(6.25) at `d = 2`, the bound**: `twoScaleBound(R₀, p, ε) ≤ O_s(K |log ε|^{1/2})`
for `ε ∈ (0, 1/2]`, `K` chosen before the law (Lemma A.4 on the lattice box, uniform scale). -/
theorem exists_osBound_planarTwoScaleBound {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {δ s C : ℝ} (hs : 1 ≤ s)
    (hC : 0 < C) {p : ℝ≥0∞} (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ F : PlanarCorrectorFields P δ s C, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        OsBound P (F.twoScaleBound R₀ p ε) s (K * Real.sqrt |Real.log ε|) := by
  obtain ⟨K, hK0, hK⟩ := exists_osBound_planarCubeBounds (Λ := Λ) hR₀ hs hC
  have hq : 0 < dualExponent p := dualExponent_pos hp
  have hκ : 1 ≤ lemmaA4Const (s / dualExponent p) := one_le_lemmaA4Const (div_pos (by linarith) hq)
  refine ⟨(lemmaA4Const (s / dualExponent p) * (2 * R₀ + 5) ^ 2) ^ (1 / dualExponent p) * (4 * K),
    mul_pos (Real.rpow_pos_of_pos (mul_pos (by linarith) (by positivity)) _) (by positivity),
    fun P hP F ε hε hε2 => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hL : 0 < Real.sqrt |Real.log ε| :=
    Real.sqrt_pos.2 (abs_pos.2 (Real.log_neg hε (by linarith)).ne)
  have hY : ∀ n ∈ latticeBox 2 (⌈R₀ / ε⌉₊ + 1),
      OsBound P (F.twoScaleCubeBound ε n) s (4 * K * Real.sqrt |Real.log ε|) := fun n hn => by
    have hb := hK P hP F ε hε hε2 n hn
    have h := osBound_add
      (osBound_finset_sum Finset.univ Finset.univ_nonempty hs fun k _ => (hb k).2)
      (osBound_finset_sum Finset.univ Finset.univ_nonempty hs fun k _ => (hb k).1) hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h.mono_scale (le_of_eq (by ring))
  have h := osBound_weighted_lq_finset_sum (latticeBox 2 (⌈R₀ / ε⌉₊ + 1))
    (Y := fun n => F.twoScaleCubeBound ε n) (by linarith) (by positivity) hq (by positivity)
    (by positivity : (0 : ℝ) < (2 * R₀ + 5) ^ 2) (pow_mul_card_latticeBox_le hε (by linarith) hR₀)
    (fun n a => F.twoScaleCubeBound_nonneg ε n a) hY
  have heq : F.twoScaleBound R₀ p ε = fun a => (ε ^ 2 * ∑ n ∈ latticeBox 2 (⌈R₀ / ε⌉₊ + 1),
      F.twoScaleCubeBound ε n a ^ dualExponent p) ^ (1 / dualExponent p) := by
    funext a; rw [PlanarCorrectorFields.twoScaleBound, Finset.mul_sum]
  rw [heq]
  exact h.mono_scale (le_of_eq (by ring))

/-- **Remark 6.5, (6.25) for `d = 2`** (p. 252): from (4.7) with `log^{1/2}` and
(6.16), the form of `twoScaleXOn_stochastic_bound` at `d = 2`, with `s ∈ (0, 2)`. -/
theorem twoScaleXOn_stochastic_bound_two (h47 : theorem_4_1_oscillation_sqrtLog_statement)
    (h616 : proposition_6_2_oscillation_sqrtLog_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < 2 → ∀ U : Set (Vec 2), Bornology.IsBounded U →
      ∃ C : ℝ≥0∞ → ℝ, (∀ p, 0 < C p) ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∃ X : ℝ≥0∞ → ℝ → CoefficientField 2 Λ → ℝ,
          (∀ p : ℝ≥0∞, 2 < p → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
            OsBound P (X p ε) (twoScaleIntegrabilityExponent 2 s δ)
              (C p * correctorSizeFactor 2 ε)) ∧
          ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ p : ℝ≥0∞, 2 < p →
            ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
              twoScaleXOn U ε p D.φ D.S ≤ ENNReal.ofReal (X p ε a) := by
  obtain ⟨δ, hδ, hF⟩ := exists_planarCorrectorFields h47 h616 hΛ
  refine ⟨δ, hδ, fun s hs0 hs2 U hU => ?_⟩
  obtain ⟨C, hC, hFC⟩ := hF (max s 1) (zero_lt_one.trans_le (le_max_right _ _))
    (max_lt hs2 one_lt_two)
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hU
  have hU' : ∀ x ∈ U, ∀ i, |x i| ≤ max R₁ 0 := fun x hx i =>
    (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans ((hR₁ x hx).trans (le_max_left _ _))
  choose K hK0 hKb using fun p : {p : ℝ≥0∞ // 2 < p} => exists_osBound_planarTwoScaleBound
    (Λ := Λ) (δ := δ) (le_max_right R₁ 0) (le_max_right s 1) hC p.2
  have hκ : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  classical
  refine ⟨fun p => if hp : 2 < p then (2 * Real.exp 1 - 1) ^ s⁻¹ * K ⟨p, hp⟩ else 1,
    fun p => ?_, fun P hP => ?_⟩
  · dsimp only
    split_ifs
    exacts [mul_pos (Real.rpow_pos_of_pos hκ _) (hK0 _), one_pos]
  obtain ⟨F⟩ := hFC P hP
  have : IsProbabilityMeasure P := hP.1
  refine ⟨fun p ε => F.twoScaleBound (max R₁ 0) p ε, fun p hp ε hε0 hε1 => ?_, ?_⟩
  · simp only [twoScaleIntegrabilityExponent, correctorSizeFactor, ↓reduceIte, hp, ↓reduceDIte]
    exact ((hKb ⟨p, hp⟩ P hP F ε hε0 hε1).mono_exponent hs0 (le_max_left s 1)).mono_scale
      (le_of_eq (by ring))
  · filter_upwards [F.ae_correctorData, F.ae_twoScaleXOn_le hU'] with a hD ha
    obtain ⟨D, hDφ, -, hDS, -⟩ := hD
    exact ⟨D, fun p hp ε hε0 hε1 => ha D.φ D.S hDφ hDS p hp ε hε0 hε1⟩

end QSH
