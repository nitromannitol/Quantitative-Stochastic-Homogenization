import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomCorrectorData
import QuantitativeStochasticHomogenization.Ch06.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma69
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianLatticeCellMajorant
import QuantitativeStochasticHomogenization.Ch04.Sec03.PeriodicAverages
import QuantitativeStochasticHomogenization.Ch04.Sec03.EnergyFromRate
import QuantitativeStochasticHomogenization.Ch04.Sec03.ImprovedAdditivity
import QuantitativeStochasticHomogenization.Ch04.Sec05.CubeDecomposition
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction

/-!
# Remark 6.5: the size of `X_{ε,p}`, (6.25) for `d ≥ 3`

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Remark 6.5.

"By Theorem 4.1, Proposition 6.2 and Lemma A.4": for `d > 2`, `X_{ε,p} ≤ O_{2+δ}(C)`, (6.25), with
`X_{ε,p}` the random variable (6.23) (`twoScaleXOn`). The correctors and flux correctors are the
stationary fields of `StationaryCorrectorFields` (Theorem 4.1 and Proposition 6.2 give their bounds
`‖φ_{e_k}‖_{L²(z + □₀)}, ‖S_{e_k}‖_{L²(z + □₀)} ≤ O_{2+δ}(C)` on the unit lattice cells).

* The cube `z + 2ε□₀`, `z = εn`, is `ε (n + 2□₀)`, covered by the `3^d` unit cells `n + m`,
  `m ∈ {-1, 0, 1}^d`; the normalized `L²` norm of `φ_e(·/ε)` on it is at most the sum of the
  cell norms (`eLpNorm_rescaled_cube_le`).
* The constant `(φ_e ∗ Φ_{1/ε})(0)` of (6.17) is at most `∑_z w(z) ‖φ_e‖_{L²(z + □₀)}` with the
  Gaussian cell weights `w` (`lintegral_heatKernel_mul_enorm_le`).
* Lemma A.4 bounds the countable sum over the cells and the finite lattice sum of (6.23)
  (`osBound_tsum_countable`).
* `ae_twoScaleXOn_le`, `osBound_twoScaleBound`: the explicit majorant `twoScaleBound` of `X_{ε,p}`
  and its bound `O_{2+δ}(C)`; `twoScaleXOn_stochastic_bound`: (6.25) for `d ≥ 3`, with one choice
  of correctors for every `ε` and `p`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Lemma A.4 for countable sums -/

/-- **Lemma A.4 on a countable index set** (every `s > 0`): nonnegative `X_n ≤ O_s(θ_n)` with
summable scales are almost surely summable, and `∑_n X_n ≤ O_s(C_s ∑_n θ_n)` with
`C_s = averageConstant s`. -/
theorem osBound_tsum_countable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Nonempty ι] {X : ι → Ω → ℝ} {θ : ι → ℝ} {s : ℝ}
    (hX0 : ∀ n ω, 0 ≤ X n ω) (hθ : Summable θ) (hX : ∀ n, OsBound Q (X n) s (θ n)) :
    (∀ᵐ ω ∂Q, Summable fun n => X n ω) ∧
      OsBound Q (fun ω => ∑' n, X n ω) s (averageConstant s * ∑' n, θ n) := by
  obtain ⟨n₀⟩ := ‹Nonempty ι›
  have hθ0 : ∀ n, 0 < θ n := fun n => (hX n).scale_pos
  have integral_eq_tsum {f : ι → ℝ} (hf : Integrable f Measure.count) :
      (∫ n, f n ∂Measure.count) = ∑' n, f n := by
    rw [integral_countable hf]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hXm : Measurable (Function.uncurry X) :=
    measurable_from_prod_countable_right fun n => (hX n).1
  have hθi : Integrable θ Measure.count :=
    integrable_count_iff.2 (by simpa only [Real.norm_eq_abs, abs_of_pos (hθ0 _)] using hθ)
  have hθpos : 0 < ∫ n, θ n ∂Measure.count := by
    rw [integral_eq_tsum hθi]
    exact hθ.tsum_pos (fun n => (hθ0 n).le) n₀ (hθ0 n₀)
  have hsum0 : 0 ≤ ∑' n, θ n := tsum_nonneg fun n => (hθ0 n).le
  have hXmeas : Measurable fun ω => ∑' n, X n ω := Measurable.tsum fun n => (hX n).1
  rcases le_or_gt 1 s with hs1 | hs1
  · obtain ⟨hInt, hos⟩ := osBound_integral (μ := Measure.count) hs1 hXm hX0
      (measurable_of_countable _) hθi hθpos hX
    rw [integral_eq_tsum hθi] at hos
    refine ⟨hInt.mono fun ω hω => ?_,
      (hos.mono_scale (le_mul_of_one_le_left hsum0 (one_le_averageConstant s))).of_le_ae
        hXmeas ?_⟩
    · simpa only [Real.norm_eq_abs, abs_of_nonneg (hX0 _ ω)] using integrable_count_iff.1 hω
    · filter_upwards [hInt] with ω hω
      rw [integral_eq_tsum hω]
  · obtain ⟨hInt, hos⟩ := osBound_integral_of_lt_one (μ := Measure.count) hs1 hXm hX0
      (measurable_of_countable _) hθi hθpos hX
    rw [integral_eq_tsum hθi] at hos
    refine ⟨hInt.mono fun ω hω => ?_,
      (hos.mono_scale (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum0)).of_le_ae
        hXmeas ?_⟩
    · simpa only [Real.norm_eq_abs, abs_of_nonneg (hX0 _ ω)] using integrable_count_iff.1 hω
    · filter_upwards [hInt] with ω hω
      rw [integral_eq_tsum hω]

/-! ## Gaussian cell weights -/

theorem gaussianLatticeCellWeight_pos (y : Vec d) {r : ℝ} (hr : 0 < r) (z : LatticeIndex d) :
    0 < gaussianLatticeCellWeight y r z := by
  unfold gaussianLatticeCellWeight heatKernel euclideanHeatKernel
  exact mul_pos (gaussianLatticeCellFactor_pos d)
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _))

/-- `w_r ≤ (R/r)^d w_R` for `0 < r ≤ R`, from `Φ_{z,2r} ≤ (R/r)^d Φ_{z,2R}`. -/
theorem gaussianLatticeCellWeight_le_mul (y : Vec d) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (z : LatticeIndex d) :
    gaussianLatticeCellWeight y r z ≤ (R / r) ^ d * gaussianLatticeCellWeight y R z := by
  unfold gaussianLatticeCellWeight
  have h := heatKernel_le_mul y (by positivity : 0 < 2 * r) (by linarith : 2 * r ≤ 2 * R)
    (latticeShift z)
  rw [mul_div_mul_left R r two_ne_zero] at h
  calc gaussianLatticeCellFactor d * heatKernel y (2 * r) (latticeShift z)
      ≤ gaussianLatticeCellFactor d * ((R / r) ^ d * heatKernel y (2 * R) (latticeShift z)) :=
        mul_le_mul_of_nonneg_left h (gaussianLatticeCellFactor_pos d).le
    _ = _ := by ring

/-! ## Cell norms -/

/-- The norm `(∫_{z + □₀} Q)^{1/2}` on a unit lattice cell, for a density `Q` (`Q = φ²` or
`Q = |S|²`). -/
def latticeCellL2 (Q : Vec d → ℝ) (z : LatticeIndex d) : ℝ :=
  Real.sqrt (∫ x in latticeCell 1 z, Q x)

/-- The cell norms entering the cube `εn + 2ε□₀` at scale `ε`: the `3^d` cells `n + m`,
`m ∈ {-1, 0, 1}^d`, which cover `n + 2□₀`, and the Gaussian sum `∑_z w_{1/ε}(z) c(z)` which bounds
the constant `(· ∗ Φ_{1/ε})(0)` of (6.17), (6.18). -/
def latticeCellBlock (c : LatticeIndex d → ℝ) (ε : ℝ) (n : LatticeIndex d) : ℝ :=
  ∑ m ∈ latticeBox d 1, c (n + m) + ∑' z, gaussianLatticeCellWeight 0 ε⁻¹ z * c z

theorem latticeCellL2_nonneg (Q : Vec d → ℝ) (z : LatticeIndex d) : 0 ≤ latticeCellL2 Q z :=
  Real.sqrt_nonneg _

theorem latticeCellBlock_latticeCellL2_nonneg (Q : Vec d → ℝ) (ε : ℝ) (n : LatticeIndex d) :
    0 ≤ latticeCellBlock (latticeCellL2 Q) ε n :=
  add_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    (tsum_nonneg fun _ => mul_nonneg (gaussianLatticeCellWeight_nonneg _ _ _) (Real.sqrt_nonneg _))

theorem zero_mem_latticeBox (N : ℕ) : (0 : LatticeIndex d) ∈ latticeBox d N := by
  rw [mem_latticeBox]
  intro i
  simp

theorem card_latticeBox (N : ℕ) : (latticeBox d N).card = (2 * N + 1) ^ d := by
  simp only [latticeBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- The cube `n + 2□₀` is covered by the cells `n + m`, `m ∈ {-1, 0, 1}^d`. -/
theorem exists_mem_latticeBox_one_of_mem_cube {n : LatticeIndex d} {x : Vec d}
    (hx : x ∈ cube (latticeShift n) 2) : ∃ m ∈ latticeBox d 1, x ∈ latticeCell 1 (n + m) := by
  refine ⟨cellIndex 1 x - n, ?_, ?_⟩
  · rw [mem_latticeBox]
    intro i
    have h := hx i
    simp only [latticeShift] at h
    rw [abs_lt] at h
    have h1 : ⌊x i / 1 + 1 / 2⌋ ≤ n i + 1 := by
      rw [Int.floor_le_iff]
      push_cast
      linarith [div_one (x i)]
    have h2 : n i - 1 ≤ ⌊x i / 1 + 1 / 2⌋ := by
      rw [Int.le_floor]
      push_cast
      linarith [div_one (x i)]
    simp only [Pi.sub_apply, cellIndex, Nat.cast_one]
    rw [abs_le]
    constructor <;> omega
  · rw [mem_latticeCell_iff one_pos]
    abel

/-! ## Normalized `L²` norms -/

theorem eLpNorm_two_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) {T : ℝ≥0∞}
    (h : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ ≤ T ^ (2 : ℝ)) : eLpNorm f 2 μ ≤ T := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ (T ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = T := by
        rw [← ENNReal.rpow_mul]
        norm_num

/-- `∫_A |f|² ≤ ((∫_A Q)^{1/2})²` for `f² ≤ Q`. -/
theorem setLIntegral_enorm_rpow_two_le {f Q : Vec d → ℝ} (hfQ : ∀ x, f x ^ 2 ≤ Q x)
    {A : Set (Vec d)} (hQ : IntegrableOn Q A) :
    ∫⁻ x in A, ‖f x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt (∫ x in A, Q x)) ^ (2 : ℝ) := by
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => (sq_nonneg _).trans (hfQ x)
  have hI0 : 0 ≤ ∫ x in A, Q x := integral_nonneg hQ0
  conv_rhs => rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hI0]
  rw [ofReal_integral_eq_lintegral_ofReal hQ (Filter.Eventually.of_forall hQ0)]
  refine lintegral_mono fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
    Real.rpow_two, sq_abs]
  exact ENNReal.ofReal_le_ofReal (hfQ x)

private theorem sum_sq_le_sq_sum_rtx {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0∞) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq]
    calc a i ^ 2 + ∑ j ∈ s, a j ^ 2 ≤ a i ^ 2 + (∑ j ∈ s, a j) ^ 2 := add_le_add le_rfl ih
      _ ≤ a i ^ 2 + 2 * a i * ∑ j ∈ s, a j + (∑ j ∈ s, a j) ^ 2 := by
        rw [add_assoc]
        exact add_le_add le_rfl le_add_self

/-- **Rescaling the cube** `εn + 2ε□₀` to `n + 2□₀` and covering it by unit cells:
`⨍_{εn + 2ε□₀} G(x/ε) dx ≤ ∑_{m ∈ {-1,0,1}^d} ∫_{n + m + □₀} G`. -/
theorem lintegral_normalizedVolumeOn_cube_le {ε : ℝ} (hε : 0 < ε) {G : Vec d → ℝ≥0∞}
    (hG : Measurable G) (n : LatticeIndex d) :
    ∫⁻ x, G (ε⁻¹ • x) ∂(PDE.normalizedVolumeOn (cube (ε • latticeShift n) (2 * ε))) ≤
      ∑ m ∈ latticeBox d 1, ∫⁻ y in latticeCell 1 (n + m), G y := by
  set A := cube (ε • latticeShift n) (2 * ε) with hAdef
  set B := cube (latticeShift n) (2 : ℝ) with hBdef
  have hmem : ∀ x, x ∈ A ↔ ε⁻¹ • x ∈ B := by
    intro x
    simp only [hAdef, hBdef, cube, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, latticeShift]
    refine forall_congr' fun i => ?_
    have e : ε⁻¹ * x i - (n i : ℝ) = ε⁻¹ * (x i - ε * n i) := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hε), inv_mul_lt_iff₀ hε]
    constructor <;> intro h <;> linarith
  have hAm : MeasurableSet A := measurableSet_cube_eq _ _
  have hBm : MeasurableSet B := measurableSet_cube_eq _ _
  have hA0 : volume A ≠ 0 := volume_cube_ne_zero _ (by positivity)
  have hAt : volume A ≠ ∞ := (volume_cube_lt_top _ _).ne
  have hscale : ∫⁻ x in A, G (ε⁻¹ • x) = ENNReal.ofReal (ε ^ d) * ∫⁻ y in B, G y := by
    have h1 : ∫⁻ x in A, G (ε⁻¹ • x) = ∫⁻ x, B.indicator G (ε⁻¹ • x) := by
      rw [← lintegral_indicator hAm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hmem x).1 hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx ((hmem x).2 h))]
    rw [h1, ← lintegral_map (hG.indicator hBm) (measurable_const_smul ε⁻¹),
      Measure.map_addHaar_smul volume (inv_ne_zero hε.ne'), lintegral_smul_measure,
      Module.finrank_fin_fun, lintegral_indicator hBm]
    congr 2
    rw [inv_pow, inv_inv, abs_of_pos (by positivity)]
  have hcoef : (volume A)⁻¹ * ENNReal.ofReal (ε ^ d) ≤ 1 := by
    rw [ENNReal.inv_mul_le_iff hA0 hAt, mul_one, hAdef, volume_cube_eq_ofReal_pow,
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * ε)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le (by linarith) d)
  have hpt : ∀ y, B.indicator G y ≤
      ∑ m ∈ latticeBox d 1, (latticeCell 1 (n + m)).indicator G y := by
    intro y
    by_cases hy : y ∈ B
    · obtain ⟨m, hm, hym⟩ := exists_mem_latticeBox_one_of_mem_cube hy
      rw [Set.indicator_of_mem hy]
      calc G y = (latticeCell 1 (n + m)).indicator G y := (Set.indicator_of_mem hym _).symm
        _ ≤ _ := Finset.single_le_sum (f := fun m => (latticeCell 1 (n + m)).indicator G y)
            (fun _ _ => zero_le) hm
    · rw [Set.indicator_of_notMem hy]
      exact zero_le
  rw [PDE.normalizedVolumeOn, lintegral_smul_measure]
  change (volume A)⁻¹ * ∫⁻ x in A, G (ε⁻¹ • x) ≤ _
  rw [hscale, ← mul_assoc]
  calc (volume A)⁻¹ * ENNReal.ofReal (ε ^ d) * ∫⁻ y in B, G y ≤ 1 * ∫⁻ y in B, G y := by
        gcongr
    _ = ∫⁻ y, B.indicator G y := by rw [one_mul, lintegral_indicator hBm]
    _ ≤ ∫⁻ y, ∑ m ∈ latticeBox d 1, (latticeCell 1 (n + m)).indicator G y := lintegral_mono hpt
    _ = _ := by
      rw [lintegral_finsetSum _ fun m _ => hG.indicator (measurableSet_latticeCell 1 _)]
      exact Finset.sum_congr rfl fun m _ => lintegral_indicator (measurableSet_latticeCell 1 _) _

/-- **The normalized `L²` norm on the cube `εn + 2ε□₀`** of `g(·/ε)` is at most the sum of the
cell norms of the `3^d` unit cells covering `n + 2□₀`. -/
theorem eLpNorm_rescaled_cube_le {ε : ℝ} (hε : 0 < ε) {g Q : Vec d → ℝ} (hg : Measurable g)
    (hgQ : ∀ x, g x ^ 2 ≤ Q x) (hQ : ∀ z, IntegrableOn Q (latticeCell 1 z))
    (n : LatticeIndex d) :
    eLpNorm (fun x => g (ε⁻¹ • x)) 2
        (PDE.normalizedVolumeOn (cube (ε • latticeShift n) (2 * ε))) ≤
      ∑ m ∈ latticeBox d 1, ENNReal.ofReal (latticeCellL2 Q (n + m)) := by
  refine eLpNorm_two_le_of_lintegral_le (hg.comp (measurable_const_smul _)).aestronglyMeasurable ?_
  calc ∫⁻ x, ‖g (ε⁻¹ • x)‖ₑ ^ (2 : ℝ)
        ∂(PDE.normalizedVolumeOn (cube (ε • latticeShift n) (2 * ε)))
      ≤ ∑ m ∈ latticeBox d 1, ∫⁻ y in latticeCell 1 (n + m), ‖g y‖ₑ ^ (2 : ℝ) :=
        lintegral_normalizedVolumeOn_cube_le hε (G := fun y => ‖g y‖ₑ ^ (2 : ℝ))
          (hg.enorm.pow_const _) n
    _ ≤ ∑ m ∈ latticeBox d 1, ENNReal.ofReal (latticeCellL2 Q (n + m)) ^ (2 : ℝ) :=
        Finset.sum_le_sum fun m _ => setLIntegral_enorm_rpow_two_le hgQ (hQ _)
    _ ≤ _ := by
        simp only [ENNReal.rpow_two]
        exact sum_sq_le_sq_sum_rtx _ _

/-- **The heat average by cells**: `∫ Φ_r |f| ≤ ∑_z w_r(z) ‖f‖_{L²(z + □₀)}` for `r ≥ 1`
(`Φ_r ≤ w_r(z)` on the cell `z + □₀`, and Cauchy-Schwarz on a cell of volume one). -/
theorem lintegral_heatKernel_mul_enorm_le {r : ℝ} (hr : 1 ≤ r) {f Q : Vec d → ℝ}
    (hf : Measurable f) (hfQ : ∀ x, f x ^ 2 ≤ Q x) (hQ : ∀ z, IntegrableOn Q (latticeCell 1 z))
    (hs : Summable fun z => gaussianLatticeCellWeight 0 r z * latticeCellL2 Q z) :
    ∫⁻ y, ENNReal.ofReal (heatKernel 0 r y) * ‖f y‖ₑ ≤
      ENNReal.ofReal (∑' z, gaussianLatticeCellWeight 0 r z * latticeCellL2 Q z) := by
  have hterm : ∀ z, 0 ≤ gaussianLatticeCellWeight 0 r z * latticeCellL2 Q z := fun z =>
    mul_nonneg (gaussianLatticeCellWeight_nonneg _ _ _) (Real.sqrt_nonneg _)
  rw [← setLIntegral_univ, ← iUnion_latticeCell_one,
    lintegral_iUnion (fun z => measurableSet_latticeCell 1 z) pairwise_disjoint_latticeCell_one,
    ENNReal.ofReal_tsum_of_nonneg hterm hs]
  refine ENNReal.tsum_le_tsum fun z => ?_
  have hcell : ∫⁻ y in latticeCell 1 z, ‖f y‖ₑ ≤ ENNReal.ofReal (latticeCellL2 Q z) := by
    have hμ : (volume.restrict (latticeCell 1 z)) Set.univ = 1 := by
      rw [Measure.restrict_apply_univ, volume_latticeCell_one]
    rw [← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num)
      hf.aestronglyMeasurable).trans ?_
    rw [hμ, ENNReal.one_rpow, mul_one]
    exact eLpNorm_two_le_of_lintegral_le hf.aestronglyMeasurable
      (setLIntegral_enorm_rpow_two_le hfQ (hQ z))
  calc ∫⁻ y in latticeCell 1 z, ENNReal.ofReal (heatKernel 0 r y) * ‖f y‖ₑ
      ≤ ∫⁻ y in latticeCell 1 z, ENNReal.ofReal (gaussianLatticeCellWeight 0 r z) * ‖f y‖ₑ := by
        refine setLIntegral_mono' (measurableSet_latticeCell 1 z) fun y hy => ?_
        gcongr
        exact heatKernel_le_gaussianLatticeCellWeight 0 hr hy
    _ = ENNReal.ofReal (gaussianLatticeCellWeight 0 r z) * ∫⁻ y in latticeCell 1 z, ‖f y‖ₑ :=
        lintegral_const_mul _ hf.enorm
    _ ≤ ENNReal.ofReal (gaussianLatticeCellWeight 0 r z) * ENNReal.ofReal (latticeCellL2 Q z) := by
        gcongr
    _ = _ := (ENNReal.ofReal_mul (gaussianLatticeCellWeight_nonneg _ _ _)).symm

/-- **The cube norm of a rescaled corrector** (deterministic): for `f_e = ∑_k e_k f_k` with
`|e_k| ≤ 1`, `‖f_e(·/ε) - (f_e ∗ Φ_{1/ε})(0)‖_{L̲²(εn + 2ε□₀)}` is at most the sum over `k` of
`latticeCellBlock` of the cell norms of `f_k`. -/
theorem cubeMeanL2_combination_sub_heat_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {f Q : Fin d → Vec d → ℝ} (hf : ∀ k, Measurable (f k)) (hfQ : ∀ k x, f k x ^ 2 ≤ Q k x)
    (hQ : ∀ k z, IntegrableOn (Q k) (latticeCell 1 z))
    (hs : ∀ k, Summable fun z => gaussianLatticeCellWeight 0 ε⁻¹ z * latticeCellL2 (Q k) z)
    {e : Vec d} (he : ∀ k, |e k| ≤ 1) (n : LatticeIndex d) :
    cubeMeanL2 ε (fun x => (∑ k, e k * f k (ε⁻¹ • x)) -
        ∫ y, heatKernel 0 ε⁻¹ y * ∑ k, e k * f k y) (ε • latticeShift n) ≤
      ENNReal.ofReal (∑ k, latticeCellBlock (latticeCellL2 (Q k)) ε n) := by
  set ν := PDE.normalizedVolumeOn (cube (ε • latticeShift n) (2 * ε)) with hν
  have hprob : IsProbabilityMeasure ν :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top
      (pos_iff_ne_zero.mpr (volume_cube_ne_zero _ (by positivity))) (volume_cube_lt_top _ _)
  set h : ℝ := ∫ y, heatKernel 0 ε⁻¹ y * ∑ k, e k * f k y with hh
  have hr : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hmeas : ∀ k, Measurable fun x => f k (ε⁻¹ • x) := fun k =>
    (hf k).comp (measurable_const_smul _)
  have hA : eLpNorm (fun x => ∑ k, e k * f k (ε⁻¹ • x)) 2 ν ≤
      ∑ k, ∑ m ∈ latticeBox d 1, ENNReal.ofReal (latticeCellL2 (Q k) (n + m)) := by
    calc eLpNorm (fun x => ∑ k, e k * f k (ε⁻¹ • x)) 2 ν
        ≤ eLpNorm (fun x => ∑ k, |f k (ε⁻¹ • x)|) 2 ν := by
          refine eLpNorm_mono_real (Finset.measurable_sum _ fun k _ =>
            measurable_const.mul (hmeas k)).aestronglyMeasurable fun x => ?_
          rw [Real.norm_eq_abs]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (he k)
      _ = eLpNorm (∑ k, fun x => |f k (ε⁻¹ • x)|) 2 ν := by
          congr 1
          funext x
          simp only [Finset.sum_apply]
      _ ≤ ∑ k, eLpNorm (fun x => |f k (ε⁻¹ • x)|) 2 ν := eLpNorm_sum_le (by norm_num)
      _ ≤ _ := Finset.sum_le_sum fun k _ =>
          eLpNorm_rescaled_cube_le hε (g := fun y => |f k y|)
            (continuous_abs.measurable.comp (hf k))
            (fun x => by rw [sq_abs]; exact hfQ k x) (hQ k) n
  have hpt : ∀ y, ‖heatKernel 0 ε⁻¹ y * ∑ k, e k * f k y‖ₑ ≤
      ∑ k, ENNReal.ofReal (heatKernel 0 ε⁻¹ y) * ‖f k y‖ₑ := by
    intro y
    rw [enorm_mul, Real.enorm_of_nonneg (heatKernel_nonneg _ _ _), ← Finset.mul_sum]
    gcongr
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [enorm_mul]
    calc ‖e k‖ₑ * ‖f k y‖ₑ ≤ 1 * ‖f k y‖ₑ := by
          gcongr
          rw [Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_one.mpr (he k)
      _ = _ := one_mul _
  have hB : ‖h‖ₑ ≤
      ∑ k, ENNReal.ofReal (∑' z, gaussianLatticeCellWeight 0 ε⁻¹ z * latticeCellL2 (Q k) z) := by
    calc ‖h‖ₑ ≤ ∫⁻ y, ‖heatKernel 0 ε⁻¹ y * ∑ k, e k * f k y‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y, ∑ k, ENNReal.ofReal (heatKernel 0 ε⁻¹ y) * ‖f k y‖ₑ := lintegral_mono hpt
      _ = ∑ k, ∫⁻ y, ENNReal.ofReal (heatKernel 0 ε⁻¹ y) * ‖f k y‖ₑ :=
          lintegral_finsetSum _ fun k _ =>
            (measurable_heatKernel_fixed 0 _).ennreal_ofReal.mul (hf k).enorm
      _ ≤ _ := Finset.sum_le_sum fun k _ =>
          lintegral_heatKernel_mul_enorm_le hr (hf k) (hfQ k) (hQ k) (hs k)
  have hsub : eLpNorm (fun x => (∑ k, e k * f k (ε⁻¹ • x)) - h) 2 ν ≤
      eLpNorm (fun x => ∑ k, e k * f k (ε⁻¹ • x)) 2 ν + ‖h‖ₑ := by
    have := eLpNorm_sub_le (μ := ν) (p := 2) (f := fun x => ∑ k, e k * f k (ε⁻¹ • x))
      (g := fun _ => h) (by norm_num)
    rwa [eLpNorm_const _ (by norm_num) (IsProbabilityMeasure.ne_zero ν), measure_univ,
      ENNReal.one_rpow, mul_one] at this
  rw [cubeMeanL2, PDE.eLpMeanNormOn]
  refine hsub.trans ((add_le_add hA hB).trans_eq ?_)
  rw [← Finset.sum_add_distrib,
    ENNReal.ofReal_sum_of_nonneg fun k _ => latticeCellBlock_latticeCellL2_nonneg _ _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [latticeCellBlock, ENNReal.ofReal_add
      (Finset.sum_nonneg fun m _ => latticeCellL2_nonneg (Q k) (n + m))
      (tsum_nonneg fun z => mul_nonneg (gaussianLatticeCellWeight_nonneg _ _ _)
        (latticeCellL2_nonneg (Q k) z)),
    ENNReal.ofReal_sum_of_nonneg fun m _ => latticeCellL2_nonneg (Q k) (n + m)]

/-! ## The lattice sum -/

/-- The weighted lattice norm of (6.23) is at most the real lattice sum of majorants over any
finite set of indices containing the lattice points of `V`. -/
theorem latticeLqNorm_le_ofReal {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) {V : Set (Vec d)}
    {I : Finset (LatticeIndex d)} (hI : ∀ n, ε • latticeShift n ∈ V → n ∈ I)
    {A : Vec d → ℝ≥0∞} {B : LatticeIndex d → ℝ} (hB0 : ∀ n, 0 ≤ B n)
    (hAB : ∀ n, ε • latticeShift n ∈ V → A (ε • latticeShift n) ≤ ENNReal.ofReal (B n)) :
    latticeLqNorm ε V q A ≤ ENNReal.ofReal ((∑ n ∈ I, ε ^ d * B n ^ q) ^ (1 / q)) := by
  unfold latticeLqNorm
  have hS0 : 0 ≤ ∑ n ∈ I, ε ^ d * B n ^ q := Finset.sum_nonneg fun n _ =>
    mul_nonneg (pow_nonneg hε.le d) (Real.rpow_nonneg (hB0 n) q)
  rw [← ENNReal.ofReal_rpow_of_nonneg hS0 (one_div_pos.mpr hq).le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have key : ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ V}, A (ε • latticeShift z.1) ^ q ≤
      ∑ n ∈ I, ENNReal.ofReal (B n) ^ q := by
    rw [show (∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ V}, A (ε • latticeShift z.1) ^ q)
        = ∑' n, {n : LatticeIndex d | ε • latticeShift n ∈ V}.indicator
          (fun n => A (ε • latticeShift n) ^ q) n from
        tsum_subtype {n : LatticeIndex d | ε • latticeShift n ∈ V}
          (fun n => A (ε • latticeShift n) ^ q)]
    rw [tsum_eq_sum (s := I) fun n hn => Set.indicator_of_notMem
      (show n ∉ {n : LatticeIndex d | ε • latticeShift n ∈ V} from fun h => hn (hI n h)) _]
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases h : ε • latticeShift n ∈ V
    · rw [Set.indicator_of_mem (show n ∈ {n : LatticeIndex d | ε • latticeShift n ∈ V} from h)]
      exact ENNReal.rpow_le_rpow (hAB n h) hq.le
    · rw [Set.indicator_of_notMem (show n ∉ {n : LatticeIndex d | ε • latticeShift n ∈ V} from h)]
      exact zero_le
  calc ENNReal.ofReal (ε ^ d) *
        ∑' z : {n : LatticeIndex d // ε • latticeShift n ∈ V}, A (ε • latticeShift z.1) ^ q
      ≤ ENNReal.ofReal (ε ^ d) * ∑ n ∈ I, ENNReal.ofReal (B n) ^ q := by gcongr
    _ = _ := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun n _ =>
        mul_nonneg (pow_nonneg hε.le d) (Real.rpow_nonneg (hB0 n) q)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [ENNReal.ofReal_mul (pow_nonneg hε.le d), ENNReal.ofReal_rpow_of_nonneg (hB0 n) hq.le]

/-- The lattice points `n` with `εn ∈ U + ε□₀` lie in the box `|n_i| ≤ ⌈R₀/ε⌉ + 1` when
`|x_i| ≤ R₀` on `U`. -/
theorem mem_latticeBox_of_mem_cubeThickening {U : Set (Vec d)} {R₀ ε : ℝ} (hε : 0 < ε)
    (hU : ∀ x ∈ U, ∀ i, |x i| ≤ R₀) {n : LatticeIndex d}
    (hn : ε • latticeShift n ∈ cubeThickening U ε) : n ∈ latticeBox d (⌈R₀ / ε⌉₊ + 1) := by
  obtain ⟨y, hy, hny⟩ := hn
  rw [mem_latticeBox]
  intro i
  have h1 : |ε * (n i : ℝ) - y i| < ε / 2 := by
    have := hny i
    simpa only [Pi.smul_apply, smul_eq_mul, latticeShift] using this
  have h2 := hU y hy i
  have h3 : |ε * (n i : ℝ)| < R₀ + ε := by
    have := abs_sub_abs_le_abs_sub (ε * (n i : ℝ)) (y i)
    linarith
  rw [abs_mul, abs_of_pos hε] at h3
  have h4 : |(n i : ℝ)| < R₀ / ε + 1 := by
    have h5 : |(n i : ℝ)| < (R₀ + ε) / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    rwa [add_div, div_self hε.ne'] at h5
  have h6 := Nat.le_ceil (R₀ / ε)
  have h7 : ((|n i| : ℤ) : ℝ) ≤ ((⌈R₀ / ε⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast h7

/-- `ε^d #{|n_i| ≤ ⌈R₀/ε⌉ + 1} ≤ (2R₀ + 5)^d` for `ε ∈ (0, 1]`. -/
theorem pow_mul_card_latticeBox_le {ε R₀ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hR₀ : 0 ≤ R₀) :
    ε ^ d * ((latticeBox d (⌈R₀ / ε⌉₊ + 1)).card : ℝ) ≤ (2 * R₀ + 5) ^ d := by
  rw [card_latticeBox, Nat.cast_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have hc : (⌈R₀ / ε⌉₊ : ℝ) < R₀ / ε + 1 := Nat.ceil_lt_add_one (div_nonneg hR₀ hε.le)
  have h2 : ε * (R₀ / ε) = R₀ := mul_div_cancel₀ R₀ hε.ne'
  have h3 : ε * (⌈R₀ / ε⌉₊ : ℝ) < R₀ + ε := by
    have := mul_lt_mul_of_pos_left hc hε
    rwa [mul_add, h2, mul_one] at this
  push_cast
  nlinarith

/-! ## Lemma A.4 for the cell sums -/

/-- **The Gaussian sum of cell norms** (Lemma A.4 on `ℤ^d`): if `c(z) ≤ O_s(C)` for every cell,
then almost surely `∑_z w_r(z) c(z)` converges, and it is `≤ O_s(C_s S_d C)` for `r ≥ 1`, with
`S_d = gaussianLatticeCellSumBound d`. -/
theorem summable_and_osBound_heatCellSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : LatticeIndex d → Ω → ℝ} {s C : ℝ} (hc0 : ∀ z ω, 0 ≤ c z ω)
    (hc : ∀ z, OsBound P (c z) s C) {r : ℝ} (hr : 1 ≤ r) :
    (∀ᵐ ω ∂P, Summable fun z => gaussianLatticeCellWeight 0 r z * c z ω) ∧
      OsBound P (fun ω => ∑' z, gaussianLatticeCellWeight 0 r z * c z ω) s
        (averageConstant s * (gaussianLatticeCellSumBound d * C)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hC : 0 < C := (hc 0).scale_pos
  have hw : ∀ z, 0 < gaussianLatticeCellWeight (0 : Vec d) r z :=
    gaussianLatticeCellWeight_pos 0 hr0
  obtain ⟨hsum, hos⟩ := osBound_tsum_countable
    (X := fun z ω => gaussianLatticeCellWeight 0 r z * c z ω)
    (θ := fun z => gaussianLatticeCellWeight 0 r z * C)
    (fun z ω => mul_nonneg (hw z).le (hc0 z ω))
    ((summable_gaussianLatticeCellWeight 0 hr0).mul_right C) (fun z => (hc z).const_mul (hw z))
  refine ⟨hsum, hos.mono_scale ?_⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (tsum_gaussianLatticeCellWeight_le 0 hr) hC.le)
    (zero_le_one.trans (one_le_averageConstant s))

/-- The scale of `latticeCellBlock` of cell norms `≤ O_s(C)`. -/
def latticeCellBlockScale (d : ℕ) (s C : ℝ) : ℝ :=
  ((latticeBox d 1).card : ℝ) * C + averageConstant s * (gaussianLatticeCellSumBound d * C)

/-- `latticeCellBlock` of cell norms `c(z) ≤ O_s(C)`, `s ≥ 1`, is `≤ O_s(3^d C + C_s S_d C)`. -/
theorem osBound_latticeCellBlock {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : LatticeIndex d → Ω → ℝ} {s C : ℝ} (hs : 1 ≤ s)
    (hc0 : ∀ z ω, 0 ≤ c z ω) (hc : ∀ z, OsBound P (c z) s C) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (n : LatticeIndex d) :
    OsBound P (fun ω => latticeCellBlock (fun z => c z ω) ε n) s (latticeCellBlockScale d s C) := by
  have hM : (latticeBox d 1).Nonempty := ⟨0, zero_mem_latticeBox 1⟩
  have h1 := osBound_finset_sum (latticeBox d 1) hM hs (X := fun m ω => c (n + m) ω)
    (θ := fun _ => C) fun m _ => hc (n + m)
  have h2 := (summable_and_osBound_heatCellSum hc0 hc ((one_le_inv₀ hε0).mpr hε1)).2
  have h3 := osBound_add h1 h2 hs
  rw [Finset.sum_const, nsmul_eq_mul] at h3
  exact h3

/-! ## The random variable -/

/-- The scale of `twoScaleCubeBound`. -/
def twoScaleCubeScale (d : ℕ) (δ C : ℝ) : ℝ :=
  (d * d : ℝ) * (d * latticeCellBlockScale d (2 + δ) C) + d * latticeCellBlockScale d (2 + δ) C

/-- The constant of (6.25) for `d ≥ 3`: `(C_{s/q} (2R₀ + 5)^d θ^q)^{1/q}`, `s = 2 + δ`,
`q = 2p/(p - 2)`, `θ = twoScaleCubeScale d δ C`. -/
def twoScaleBoundConstant (d : ℕ) (δ C R₀ q : ℝ) : ℝ :=
  (averageConstant ((2 + δ) / q) * ((2 * R₀ + 5) ^ d * twoScaleCubeScale d δ C ^ q)) ^ (1 / q)

theorem twoScaleBoundConstant_pos (hd : 0 < d) {δ C R₀ : ℝ} (hC : 0 < C) (hR₀ : 0 ≤ R₀)
    (q : ℝ) : 0 < twoScaleBoundConstant d δ C R₀ q := by
  have hb : 0 < latticeCellBlockScale d (2 + δ) C := by
    unfold latticeCellBlockScale
    have := gaussianLatticeCellSumBound_pos d
    have := one_le_averageConstant (2 + δ)
    have : (0 : ℝ) ≤ ((latticeBox d 1).card : ℝ) := Nat.cast_nonneg _
    positivity
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hθ : 0 < twoScaleCubeScale d δ C := by
    unfold twoScaleCubeScale
    positivity
  have := one_le_averageConstant ((2 + δ) / q)
  unfold twoScaleBoundConstant
  exact Real.rpow_pos_of_pos (mul_pos (by linarith)
    (mul_pos (pow_pos (by linarith) d) (Real.rpow_pos_of_pos hθ q))) _

namespace StationaryCorrectorFields

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {δ C : ℝ}

/-- **The majorant of the cube term of (6.23)** at `z = εn`: `d²` times the cell blocks of
`S_{e_k}` plus the cell blocks of `φ_{e_k}`, summed over `k`. -/
def twoScaleCubeBound (R : StationaryCorrectorFields P δ C) (ε : ℝ) (n : LatticeIndex d)
    (a : CoefficientField d Λ) : ℝ :=
  (d * d : ℝ) * ∑ k, latticeCellBlock (latticeCellL2 fun x => frobeniusSq (R.S k a x)) ε n +
    ∑ k, latticeCellBlock (latticeCellL2 fun x => R.φ k a x ^ 2) ε n

/-- **The majorant of `X_{ε,p}`** (6.23) on a set contained in `{|x_i| ≤ R₀}`:
`(ε^d ∑_{|n_i| ≤ ⌈R₀/ε⌉ + 1} twoScaleCubeBound(ε, n)^q)^{1/q}`, `q = 2p/(p - 2)`. -/
def twoScaleBound (R : StationaryCorrectorFields P δ C) (R₀ : ℝ) (p : ℝ≥0∞) (ε : ℝ)
    (a : CoefficientField d Λ) : ℝ :=
  (∑ n ∈ latticeBox d (⌈R₀ / ε⌉₊ + 1), ε ^ d * R.twoScaleCubeBound ε n a ^ dualExponent p) ^
    (1 / dualExponent p)

theorem twoScaleCubeBound_nonneg (R : StationaryCorrectorFields P δ C) (ε : ℝ)
    (n : LatticeIndex d) (a : CoefficientField d Λ) : 0 ≤ R.twoScaleCubeBound ε n a :=
  add_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => latticeCellBlock_latticeCellL2_nonneg _ _ _))
    (Finset.sum_nonneg fun _ _ => latticeCellBlock_latticeCellL2_nonneg _ _ _)

private theorem measurable_entry_rtx {α : Type*} [MeasurableSpace α] {U : α → Mat d}
    (hU : Measurable U) (i j : Fin d) : Measurable fun x => U x i j := by
  have hcont : Continuous (fun M : Mat d => M i j) := by
    change Continuous (fun M : Fin d → Fin d → ℝ => M i j)
    exact (continuous_apply j).comp (continuous_apply i)
  exact hcont.measurable.comp hU

/-- **The cube term of (6.23) at `z = εn`** is at most `twoScaleCubeBound`, for every unit slope,
when the cell norms are finite and their Gaussian sums converge. -/
theorem cubeTerm_le_twoScaleCubeBound (R : StationaryCorrectorFields P δ C)
    {a : CoefficientField d Λ}
    (hφi : ∀ k z, IntegrableOn (fun x => R.φ k a x ^ 2) (latticeCell 1 z))
    (hSi : ∀ k z, IntegrableOn (fun x => frobeniusSq (R.S k a x)) (latticeCell 1 z))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsφ : ∀ k, Summable fun z =>
      gaussianLatticeCellWeight 0 ε⁻¹ z * latticeCellL2 (fun x => R.φ k a x ^ 2) z)
    (hsS : ∀ k, Summable fun z =>
      gaussianLatticeCellWeight 0 ε⁻¹ z * latticeCellL2 (fun x => frobeniusSq (R.S k a x)) z)
    {φ' : Vec d → Vec d → ℝ} {S' : Vec d → Vec d → Mat d}
    (hφ' : ∀ e x, φ' e x = ∑ k, e k * R.φ k a x) (hS' : ∀ e x, S' e x = ∑ k, e k • R.S k a x)
    {e : Vec d} (he : euclideanNorm e = 1) (n : LatticeIndex d) :
    cubeMeanL2Matrix ε (rescaledFluxCorrector ε (S' e)) (ε • latticeShift n) +
        cubeMeanL2 ε (rescaledCorrector ε (φ' e)) (ε • latticeShift n) ≤
      ENNReal.ofReal (R.twoScaleCubeBound ε n a) := by
  have hek : ∀ k, |e k| ≤ 1 := fun k => (abs_apply_le_euclideanNorm' e k).trans he.le
  have hmφ : ∀ k, Measurable (R.φ k a) := fun k =>
    (R.stationary_φ k).1.comp measurable_prodMk_left
  have hmS : ∀ k i j, Measurable fun x => R.S k a x i j := fun k i j =>
    measurable_entry_rtx ((R.stationary_S k).1.comp measurable_prodMk_left) i j
  have hφeq : rescaledCorrector ε (φ' e) = fun x => (∑ k, e k * R.φ k a (ε⁻¹ • x)) -
      ∫ y, heatKernel 0 ε⁻¹ y * ∑ k, e k * R.φ k a y := by
    funext x
    simp only [rescaledCorrector, hφ']
  have hSeq : ∀ i j, (fun x => rescaledFluxCorrector ε (S' e) x i j) = fun x =>
      (∑ k, e k * R.S k a (ε⁻¹ • x) i j) - ∫ y, heatKernel 0 ε⁻¹ y * ∑ k, e k * R.S k a y i j := by
    intro i j
    funext x
    simp only [rescaledFluxCorrector, Matrix.of_apply, hS', Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
  have h1 : cubeMeanL2 ε (rescaledCorrector ε (φ' e)) (ε • latticeShift n) ≤
      ENNReal.ofReal (∑ k, latticeCellBlock (latticeCellL2 fun x => R.φ k a x ^ 2) ε n) := by
    rw [hφeq]
    exact cubeMeanL2_combination_sub_heat_le hε0 hε1 (f := fun k => R.φ k a)
      (Q := fun k x => R.φ k a x ^ 2) hmφ (fun k x => le_rfl) hφi hsφ hek n
  have hS1 : ∀ i j, cubeMeanL2 ε (fun x => rescaledFluxCorrector ε (S' e) x i j)
      (ε • latticeShift n) ≤ ENNReal.ofReal
        (∑ k, latticeCellBlock (latticeCellL2 fun x => frobeniusSq (R.S k a x)) ε n) := by
    intro i j
    rw [hSeq i j]
    exact cubeMeanL2_combination_sub_heat_le hε0 hε1 (f := fun k y => R.S k a y i j)
      (Q := fun k x => frobeniusSq (R.S k a x)) (fun k => hmS k i j)
      (fun k x => sq_entry_le_frobeniusSq _ i j) hSi hsS hek n
  have hT0 : 0 ≤ ∑ k, latticeCellBlock (latticeCellL2 fun x => frobeniusSq (R.S k a x)) ε n :=
    Finset.sum_nonneg fun _ _ => latticeCellBlock_latticeCellL2_nonneg _ _ _
  have hT0' : 0 ≤ ∑ k, latticeCellBlock (latticeCellL2 fun x => R.φ k a x ^ 2) ε n :=
    Finset.sum_nonneg fun _ _ => latticeCellBlock_latticeCellL2_nonneg _ _ _
  unfold cubeMeanL2Matrix
  calc (∑ i : Fin d, ∑ j : Fin d, cubeMeanL2 ε (fun x => rescaledFluxCorrector ε (S' e) x i j)
          (ε • latticeShift n)) + cubeMeanL2 ε (rescaledCorrector ε (φ' e)) (ε • latticeShift n)
      ≤ (∑ _i : Fin d, ∑ _j : Fin d, ENNReal.ofReal
          (∑ k, latticeCellBlock (latticeCellL2 fun x => frobeniusSq (R.S k a x)) ε n)) +
        ENNReal.ofReal (∑ k, latticeCellBlock (latticeCellL2 fun x => R.φ k a x ^ 2) ε n) :=
        add_le_add (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hS1 i j) h1
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hdd : (0 : ℝ) ≤ d * d := by positivity
        rw [twoScaleCubeBound, ENNReal.ofReal_add (mul_nonneg hdd hT0) hT0',
          ENNReal.ofReal_mul hdd, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, mul_assoc]

/-- **(6.25), the deterministic half**: almost surely, for all correctors `φ_e = ∑_k e_k φ_{e_k}`,
`S_e = ∑_k e_k S_{e_k}` of the stationary fields, every `p > 2` and every `ε ∈ (0, 1/2]`,
`X_{ε,p}(U) ≤ twoScaleBound(R₀, p, ε)`, for `U ⊆ {|x_i| ≤ R₀}`. The exceptional set does not
depend on `p` or `ε`. -/
theorem ae_twoScaleXOn_le (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P)
    {U : Set (Vec d)} {R₀ : ℝ} (hU : ∀ x ∈ U, ∀ i, |x i| ≤ R₀) :
    ∀ᵐ a ∂P, ∀ (φ' : Vec d → Vec d → ℝ) (S' : Vec d → Vec d → Mat d),
      (∀ e x, φ' e x = ∑ k, e k * R.φ k a x) → (∀ e x, S' e x = ∑ k, e k • R.S k a x) →
      ∀ p : ℝ≥0∞, 2 < p → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        twoScaleXOn U ε p φ' S' ≤ ENNReal.ofReal (R.twoScaleBound R₀ p ε a) := by
  have : IsProbabilityMeasure P := hP.1
  have hN1 : ∀ N : ℕ, (1 : ℝ) ≤ (N : ℝ) + 1 := fun N => by linarith [N.cast_nonneg (α := ℝ)]
  have hsumφ : ∀ k, ∀ N : ℕ, ∀ᵐ a ∂P, Summable fun z =>
      gaussianLatticeCellWeight 0 ((N : ℝ) + 1) z * latticeCellL2 (fun x => R.φ k a x ^ 2) z :=
    fun k N => (summable_and_osBound_heatCellSum
      (c := fun z a => latticeCellL2 (fun x => R.φ k a x ^ 2) z) (fun _ _ => Real.sqrt_nonneg _)
      (fun z => R.osBound_φ_latticeCell hP k z) (hN1 N)).1
  have hsumS : ∀ k, ∀ N : ℕ, ∀ᵐ a ∂P, Summable fun z =>
      gaussianLatticeCellWeight 0 ((N : ℝ) + 1) z *
        latticeCellL2 (fun x => frobeniusSq (R.S k a x)) z :=
    fun k N => (summable_and_osBound_heatCellSum
      (c := fun z a => latticeCellL2 (fun x => frobeniusSq (R.S k a x)) z)
      (fun _ _ => Real.sqrt_nonneg _) (fun z => R.osBound_S_latticeCell hP k z) (hN1 N)).1
  filter_upwards [R.ae_integrableOn_φ_latticeCell hP, R.ae_integrableOn_S_latticeCell hP,
    ae_all_iff.mpr fun k => ae_all_iff.mpr (hsumφ k),
    ae_all_iff.mpr fun k => ae_all_iff.mpr (hsumS k)] with a hφi hSi hsφ hsS
  intro φ' S' hφ' hS' p hp ε hε0 hε1
  have hε1' : ε ≤ 1 := by linarith
  have hdom : ∀ c : LatticeIndex d → ℝ, (∀ z, 0 ≤ c z) →
      (∀ N : ℕ, Summable fun z => gaussianLatticeCellWeight 0 ((N : ℝ) + 1) z * c z) →
      Summable fun z => gaussianLatticeCellWeight 0 ε⁻¹ z * c z := by
    intro c hc0 hc
    have hr0 : 0 < ε⁻¹ := inv_pos.mpr hε0
    have hrN : ε⁻¹ ≤ (⌊ε⁻¹⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    refine Summable.of_nonneg_of_le
      (fun z => mul_nonneg (gaussianLatticeCellWeight_nonneg _ _ _) (hc0 z)) (fun z => ?_)
      ((hc ⌊ε⁻¹⌋₊).mul_left ((((⌊ε⁻¹⌋₊ : ℝ) + 1) / ε⁻¹) ^ d))
    calc gaussianLatticeCellWeight 0 ε⁻¹ z * c z
        ≤ ((((⌊ε⁻¹⌋₊ : ℝ) + 1) / ε⁻¹) ^ d *
            gaussianLatticeCellWeight 0 ((⌊ε⁻¹⌋₊ : ℝ) + 1) z) * c z :=
          mul_le_mul_of_nonneg_right (gaussianLatticeCellWeight_le_mul 0 hr0 hrN z) (hc0 z)
      _ = _ := mul_assoc _ _ _
  have hq : 0 < dualExponent p := dualExponent_pos hp
  unfold twoScaleXOn
  refine iSup_le fun e => ?_
  exact latticeLqNorm_le_ofReal hε0 hq
    (fun n hn => mem_latticeBox_of_mem_cubeThickening hε0 hU hn)
    (fun n => R.twoScaleCubeBound_nonneg ε n a)
    (fun n _ => R.cubeTerm_le_twoScaleCubeBound hφi hSi hε0 hε1'
      (fun k => hdom _ (fun _ => Real.sqrt_nonneg _) (hsφ k))
      (fun k => hdom _ (fun _ => Real.sqrt_nonneg _) (hsS k)) hφ' hS' e.2 n)

/-- `twoScaleCubeBound(ε, n) ≤ O_{2+δ}(θ)`, `θ = twoScaleCubeScale d δ C`. -/
theorem osBound_twoScaleCubeBound (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P)
    (hd : 0 < d) (hδ : 0 ≤ δ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (n : LatticeIndex d) :
    OsBound P (R.twoScaleCubeBound ε n) (2 + δ) (twoScaleCubeScale d δ C) := by
  have : IsProbabilityMeasure P := hP.1
  have hs : 1 ≤ 2 + δ := by linarith
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hφ := osBound_finset_sum Finset.univ hne hs
    (X := fun k a => latticeCellBlock (latticeCellL2 fun x => R.φ k a x ^ 2) ε n)
    (θ := fun _ => latticeCellBlockScale d (2 + δ) C) fun k _ =>
      osBound_latticeCellBlock hs (c := fun z a => latticeCellL2 (fun x => R.φ k a x ^ 2) z)
        (fun _ _ => Real.sqrt_nonneg _) (fun z => R.osBound_φ_latticeCell hP k z) hε0 hε1 n
  have hS := osBound_finset_sum Finset.univ hne hs
    (X := fun k a => latticeCellBlock (latticeCellL2 fun x => frobeniusSq (R.S k a x)) ε n)
    (θ := fun _ => latticeCellBlockScale d (2 + δ) C) fun k _ =>
      osBound_latticeCellBlock hs
        (c := fun z a => latticeCellL2 (fun x => frobeniusSq (R.S k a x)) z)
        (fun _ _ => Real.sqrt_nonneg _) (fun z => R.osBound_S_latticeCell hP k z) hε0 hε1 n
  have hdd : (0 : ℝ) < d * d := mul_pos (Nat.cast_pos.mpr hd) (Nat.cast_pos.mpr hd)
  have h := osBound_add (hS.const_mul hdd) hφ hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

/-- **(6.25), the bound**: `twoScaleBound(R₀, p, ε) ≤ O_{2+δ}(C')` for `ε ∈ (0, 1]`, with
`C' = twoScaleBoundConstant d δ C R₀ q` depending only on `d, δ, C, R₀` and `q = 2p/(p - 2)`.
The proof is `OsBound.rpow` (exponent `q`), Lemma A.4 on the at most `(2R₀ + 5)^d ε^{-d}` lattice
points, and `OsBound.rpow` (exponent `1/q`). -/
theorem osBound_twoScaleBound (R : StationaryCorrectorFields P δ C) (hP : LawHypotheses P)
    (hd : 0 < d) (hδ : 0 ≤ δ) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {p : ℝ≥0∞} (hp : 2 < p) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    OsBound P (R.twoScaleBound R₀ p ε) (2 + δ)
      (twoScaleBoundConstant d δ C R₀ (dualExponent p)) := by
  have : IsProbabilityMeasure P := hP.1
  set q := dualExponent p with hqdef
  have hq : 0 < q := dualExponent_pos hp
  set I := latticeBox d (⌈R₀ / ε⌉₊ + 1) with hIdef
  have hB := fun n => R.osBound_twoScaleCubeBound hP hd hδ hε0 hε1 n
  have hθ : 0 < twoScaleCubeScale d δ C := (hB 0).scale_pos
  have hY : ∀ n : I, OsBound P (fun a => ε ^ d * R.twoScaleCubeBound ε n a ^ q) ((2 + δ) / q)
      (ε ^ d * twoScaleCubeScale d δ C ^ q) := fun n =>
    ((hB n).rpow (fun a => R.twoScaleCubeBound_nonneg ε n a) hq).const_mul (pow_pos hε0 d)
  have : Nonempty I := ⟨⟨0, zero_mem_latticeBox _⟩⟩
  obtain ⟨-, hos⟩ := osBound_tsum_countable (ι := I)
    (X := fun n a => ε ^ d * R.twoScaleCubeBound ε n a ^ q)
    (θ := fun _ => ε ^ d * twoScaleCubeScale d δ C ^ q)
    (fun n a => mul_nonneg (pow_nonneg hε0.le d)
      (Real.rpow_nonneg (R.twoScaleCubeBound_nonneg ε n a) q))
    (Summable.of_finite) hY
  have hK : averageConstant ((2 + δ) / q) * ∑' _n : I, ε ^ d * twoScaleCubeScale d δ C ^ q ≤
      averageConstant ((2 + δ) / q) * ((2 * R₀ + 5) ^ d * twoScaleCubeScale d δ C ^ q) := by
    rw [Finset.tsum_subtype I (fun _ => ε ^ d * twoScaleCubeScale d δ C ^ q), Finset.sum_const,
      nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans (one_le_averageConstant _))
    calc (I.card : ℝ) * (ε ^ d * twoScaleCubeScale d δ C ^ q)
        = ε ^ d * (I.card : ℝ) * twoScaleCubeScale d δ C ^ q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_mul_card_latticeBox_le hε0 hε1 hR₀)
          (Real.rpow_nonneg hθ.le q)
  have hsum : OsBound P (fun a => ∑ n ∈ I, ε ^ d * R.twoScaleCubeBound ε n a ^ q) ((2 + δ) / q)
      (averageConstant ((2 + δ) / q) * ((2 * R₀ + 5) ^ d * twoScaleCubeScale d δ C ^ q)) :=
    (hos.mono_scale hK).of_le
      (Finset.measurable_sum I fun n _ => measurable_const.mul ((hB n).1.pow_const q))
      fun a => (Finset.tsum_subtype I fun n => ε ^ d * R.twoScaleCubeBound ε n a ^ q).ge
  have hroot := hsum.rpow (fun a => Finset.sum_nonneg fun n _ => mul_nonneg
    (pow_nonneg hε0.le d) (Real.rpow_nonneg (R.twoScaleCubeBound_nonneg ε n a) q))
    (one_div_pos.mpr hq)
  have hexp : (2 + δ) / q / (1 / q) = 2 + δ := by
    field_simp
  rw [hexp] at hroot
  exact hroot

end StationaryCorrectorFields

/-- **Remark 6.5, (6.25) for `d ≥ 3`**: there is `δ(d, Λ) > 0` such that for every bounded `U`
there are constants `C(p)` (depending on `p, U, d, Λ`) with, for every law satisfying
`LawHypotheses`, random variables `X_{p,ε} ≤ O_{2+δ}(C(p))` (`ε ∈ (0, 1/2]`, `p > 2`) and,
almost surely, one choice of correctors and flux correctors `D` with `X_{ε,p}(U) ≤ X_{p,ε}` for
every `p > 2` and `ε ∈ (0, 1/2]`. The exponent and the size are written as in
`section_6_4_stochastic_input_statement` (`twoScaleIntegrabilityExponent d s δ = 2 + δ` and
`correctorSizeFactor d ε = 1` for `d ≠ 2`). -/
theorem twoScaleXOn_stochastic_bound (hd : 3 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, ∀ U : Set (Vec d), Bornology.IsBounded U →
      ∃ C : ℝ≥0∞ → ℝ, (∀ p, 0 < C p) ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ X : ℝ≥0∞ → ℝ → CoefficientField d Λ → ℝ,
          (∀ p : ℝ≥0∞, 2 < p → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
            OsBound P (X p ε) (twoScaleIntegrabilityExponent d s δ)
              (C p * correctorSizeFactor d ε)) ∧
          ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ p : ℝ≥0∞, 2 < p →
            ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
              twoScaleXOn U ε p D.φ D.S ≤ ENNReal.ofReal (X p ε a) := by
  obtain ⟨δ, C, hδ, hC, hR⟩ := exists_stationaryCorrectorFields hd hΛ
  refine ⟨δ, hδ, fun s U hU => ?_⟩
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.1 hU
  have hU' : ∀ x ∈ U, ∀ i, |x i| ≤ max R₁ 0 := fun x hx i => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans ((hR₁ x hx).trans (le_max_left _ _))
  have hd0 : 0 < d := by omega
  have hd2 : d ≠ 2 := by omega
  refine ⟨fun p => twoScaleBoundConstant d δ C (max R₁ 0) (dualExponent p),
    fun p => twoScaleBoundConstant_pos hd0 hC (le_max_right _ _) _, fun P hP => ?_⟩
  obtain ⟨R⟩ := hR P hP
  refine ⟨fun p ε => R.twoScaleBound (max R₁ 0) p ε, fun p hp ε hε0 hε1 => ?_, ?_⟩
  · simp only [twoScaleIntegrabilityExponent, correctorSizeFactor, hd2, ↓reduceIte, mul_one]
    exact R.osBound_twoScaleBound hP hd0 hδ.le (le_max_right _ _) hp hε0 (by linarith)
  · filter_upwards [R.ae_correctorData, R.ae_twoScaleXOn_le hP hU'] with a hD ha
    obtain ⟨D, hDφ, -, hDS, -⟩ := hD
    exact ⟨D, fun p hp ε hε0 hε1 => ha D.φ D.S hDφ hDS p hp ε hε0 hε1⟩

end QSH
