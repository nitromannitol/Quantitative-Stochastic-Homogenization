import SubdiffusiveProcess.Compactness.UniformFiniteApproximation
import EllipticRegularity.Parabolic.WeakSlice.DuBoisReymond
import EllipticRegularity.Parabolic.WeakSlice.Flux
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice

/-!
# Tools for the compactness of caloric functions

Filled gap: Step 2 of the proof of (3.46) (AKM 6127-6135, "Weak compactness in H¹ and Rellich's
theorem"), transposed to parabolic cylinders for Theorem 8.12 (AKM 19806-19814), uses a
compactness theorem of Rellich type which the library does not have (ruling of 10 Dec 08:37Z: the
proof follows the print, with this compactness theorem as a filled gap). This file holds the
generic tools of its proof, a discrete Fréchet–Kolmogorov argument:

* `parCompact_exists_subseq_cauchy`: a sequence of `L²(μ)` functions uniformly close to a bounded
  family in a fixed finite span has a subsequence which is Cauchy in `L²(μ)` (from
  `SubdiffusiveProcess.exists_subseq_of_totallyBounded_approximations`);
* the grid of `N^d` open cells `cubeGridCell L N k` of side `L / N` of the cube `□_L(0)`: they
  lie in `□_L(0)`, are pairwise disjoint and cover it up to a null set;
* the `C¹` bump `trapBump z h ε` of the cell `□_h(z)`, a product of the plateaus
  `PDE.Parabolic.WeakSlice.trap`: it is supported in `□_h(z)`, has values in `[0, 1]`, its
  gradient is square integrable, and `∫ (1_{□_h(z)} - trapBump z h ε)² → 0` as `ε → 0`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The compactness criterion -/

/-- **The compactness criterion, `L²` form.** If, for every `η > 0`, every `f n` is within `η` in
`L²(μ)` of a combination `∑ⱼ c j e j` of a fixed finite family `e` with coefficients bounded by a
fixed `B`, then some subsequence of `f` is Cauchy in `L²(μ)`. -/
theorem parCompact_exists_subseq_cauchy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ → X → ℝ) (hf : ∀ n, MemLp (f n) 2 μ)
    (happrox : ∀ η > (0 : ℝ), ∃ (N : ℕ) (e : Fin N → X → ℝ) (B : ℝ),
      (∀ j, MemLp (e j) 2 μ) ∧ ∀ n, ∃ c : Fin N → ℝ, (∀ j, |c j| ≤ B) ∧
        eLpNorm (fun x => f n x - ∑ j, c j * e j x) 2 μ ≤ ENNReal.ofReal η) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ η > (0 : ℝ), ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ l ≥ N₀,
      eLpNorm (fun x => f (φ m) x - f (φ l) x) 2 μ ≤ ENNReal.ofReal η := by
  set F : ℕ → Lp ℝ 2 μ := fun n => (hf n).toLp (f n) with hF
  have hdist : ∀ (g h : Lp ℝ 2 μ) (u w : X → ℝ), (g : X → ℝ) =ᵐ[μ] u → (h : X → ℝ) =ᵐ[μ] w →
      dist g h = (eLpNorm (fun x => u x - w x) 2 μ).toReal := by
    intro g h u w hg hh
    rw [Lp.dist_def]
    congr 1
    exact eLpNorm_congr_ae (hg.sub hh)
  obtain ⟨φ, w, hφ, hlim⟩ := SubdiffusiveProcess.exists_subseq_of_totallyBounded_approximations F
    (fun eps heps => by
      obtain ⟨N, e, B, he, hc⟩ := happrox (eps / 2) (half_pos heps)
      choose c hcB hce using hc
      set E : Fin N → Lp ℝ 2 μ := fun j => (he j).toLp (e j) with hE
      set S : (Fin N → ℝ) → Lp ℝ 2 μ := fun c => ∑ j, c j • E j with hS
      refine ⟨fun n => S (c n), ?_, fun n => ?_⟩
      · have hSc : Continuous S := continuous_finsetSum _ fun j _ =>
          (continuous_apply j).smul continuous_const
        have hK : IsCompact (S '' Set.pi univ fun _ => Icc (-B) B) :=
          (isCompact_univ_pi fun _ => isCompact_Icc).image hSc
        refine hK.totallyBounded.subset ?_
        rintro _ ⟨n, rfl⟩
        exact ⟨c n, fun j _ => abs_le.1 (hcB n j), rfl⟩
      · have hj : ∀ᵐ x ∂μ, ∀ j, (c n j • E j : Lp ℝ 2 μ) x = c n j * e j x :=
          ae_all_iff.2 fun j => by
            filter_upwards [Lp.coeFn_smul (c n j) (E j), MemLp.coeFn_toLp (he j)] with x h1 h2
            rw [h1, Pi.smul_apply, smul_eq_mul]
            exact congrArg (c n j * ·) h2
        have hSae : ((S (c n) : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ] fun x => ∑ j, c n j * e j x := by
          filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => c n j • E j), hj]
            with x h1 h2
          rw [h1]
          exact Finset.sum_congr rfl fun j _ => h2 j
        rw [hdist _ _ _ _ (MemLp.coeFn_toLp (hf n)) hSae]
        exact (ENNReal.toReal_le_of_le_ofReal (half_pos heps).le (hce n)).trans_lt
          (half_lt_self heps))
  refine ⟨φ, hφ, fun η hη => ?_⟩
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq η hη
  refine ⟨N₀, fun m hm l hl => ?_⟩
  have h := hN₀ m hm l hl
  rw [hdist _ _ _ _ (MemLp.coeFn_toLp (hf (φ m))) (MemLp.coeFn_toLp (hf (φ l)))] at h
  have hfin : eLpNorm (fun x => f (φ m) x - f (φ l) x) 2 μ ≠ ⊤ :=
    ((hf (φ m)).sub (hf (φ l))).eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal h.le

/-! ## The grid of cells of a cube -/

/-- The center of the cell `k` of the grid of side `L / N` of `□_L(0)`. -/
def cubeGridCenter (L : ℝ) (N : ℕ) (k : Fin d → Fin N) : Vec d :=
  fun i => -(L / 2) + (((k i : ℕ) : ℝ) + 1 / 2) * (L / N)

/-- The open cell `k` of side `L / N` of `□_L(0)`, for `k : Fin d → Fin N`. -/
def cubeGridCell (L : ℝ) (N : ℕ) (k : Fin d → Fin N) : Set (Vec d) :=
  cube (cubeGridCenter L N k) (L / N)

theorem measurableSet_cube_center (z : Vec d) (R : ℝ) : MeasurableSet (cube z R) := by
  rw [cube_eq_pi_Ioo]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem measurableSet_cubeGridCell (L : ℝ) (N : ℕ) (k : Fin d → Fin N) :
    MeasurableSet (cubeGridCell L N k) :=
  measurableSet_cube_center _ _

private theorem natCast_add_one_le_of_lt {m N : ℕ} (h : m < N) : (m : ℝ) + 1 ≤ N := by
  exact_mod_cast h

theorem cubeGridCell_subset {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (k : Fin d → Fin N) :
    cubeGridCell L N k ⊆ cube 0 L := by
  intro x hx
  show ∀ i, |x i - (0 : Vec d) i| < L / 2
  intro i
  have hxi : |x i - cubeGridCenter L N k i| < L / N / 2 := hx i
  simp only [cubeGridCenter] at hxi
  simp only [Pi.zero_apply, sub_zero]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hh : 0 < L / N := div_pos hL (by exact_mod_cast hN)
  have hNh : (N : ℝ) * (L / N) = L := by field_simp
  have hk := natCast_add_one_le_of_lt (k i).isLt
  have hk0 : (0 : ℝ) ≤ ((k i : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨h1, h2⟩ := abs_lt.1 hxi
  rw [abs_lt]
  constructor
  · nlinarith
  · nlinarith

theorem pairwise_disjoint_cubeGridCell {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) :
    Pairwise (Function.onFun Disjoint (cubeGridCell (d := d) L N)) := by
  intro k k' hkk'
  show Disjoint (cubeGridCell L N k) (cubeGridCell L N k')
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hkk'
  have h1 : |x i - cubeGridCenter L N k i| < L / N / 2 := hx i
  have h2 : |x i - cubeGridCenter L N k' i| < L / N / 2 := hx' i
  simp only [cubeGridCenter] at h1 h2
  obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
  obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
  have hh : 0 < L / N := div_pos hL (by exact_mod_cast hN)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hi) with h | h
  · have hk := natCast_add_one_le_of_lt h
    nlinarith
  · have hk := natCast_add_one_le_of_lt h
    nlinarith

/-- The closed cell, which contains the open cell up to a null set. -/
private def cubeGridClosedCell (L : ℝ) (N : ℕ) (k : Fin d → Fin N) : Set (Vec d) :=
  Set.pi univ fun i => Icc (cubeGridCenter L N k i - L / N / 2) (cubeGridCenter L N k i + L / N / 2)

private theorem volume_closedCell_diff_cell (L : ℝ) (N : ℕ) (k : Fin d → Fin N) :
    volume (cubeGridClosedCell L N k \ cubeGridCell L N k) = 0 := by
  have h := Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
    (s := univ) (f := fun i => cubeGridCenter L N k i - L / N / 2)
    (g := fun i => cubeGridCenter L N k i + L / N / 2)
  rw [← volume_pi] at h
  unfold cubeGridClosedCell cubeGridCell
  rw [cube_eq_pi_Ioo]
  exact (ae_eq_set.1 h).2

private theorem cube_subset_iUnion_closedCell {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) :
    cube (0 : Vec d) L ⊆ ⋃ k, cubeGridClosedCell L N k := by
  intro x hx
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0' : (N : ℝ) ≠ 0 := hN0.ne'
  have hh : 0 < L / N := div_pos hL hN0
  have hNh : (N : ℝ) * (L / N) = L := by field_simp
  have hfl : ∀ i, ⌊(x i + L / 2) / (L / N)⌋₊ < N := fun i => by
    have hxi : |x i - (0 : Vec d) i| < L / 2 := hx i
    simp only [Pi.zero_apply, sub_zero] at hxi
    obtain ⟨hxa, hxb⟩ := abs_lt.1 hxi
    have hy : (x i + L / 2) / (L / N) < N := by
      rw [div_lt_iff₀ hh]; nlinarith
    have hy0 : 0 ≤ (x i + L / 2) / (L / N) := div_nonneg (by linarith) hh.le
    exact_mod_cast (Nat.floor_le hy0).trans_lt hy
  refine mem_iUnion.2 ⟨fun i => ⟨_, hfl i⟩, ?_⟩
  unfold cubeGridClosedCell
  rw [mem_univ_pi]
  intro i
  have hxi : |x i - (0 : Vec d) i| < L / 2 := hx i
  simp only [Pi.zero_apply, sub_zero] at hxi
  obtain ⟨hxa, hxb⟩ := abs_lt.1 hxi
  simp only [cubeGridCenter, mem_Icc]
  set y := (x i + L / 2) / (L / N) with hydef
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hh.le
  have hyx : x i + L / 2 = y * (L / N) := by rw [hydef, div_mul_cancel₀ _ hh.ne']
  have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have h2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
  have h1' := mul_le_mul_of_nonneg_right h1 hh.le
  have h2' := mul_lt_mul_of_pos_right h2 hh
  constructor
  · nlinarith
  · nlinarith

theorem volume_cube_diff_iUnion_cubeGridCell {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) :
    volume (cube (0 : Vec d) L \ ⋃ k, cubeGridCell L N k) = 0 := by
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null fun k =>
    volume_closedCell_diff_cell (d := d) L N k)
  obtain ⟨k, hk⟩ := mem_iUnion.1 (cube_subset_iUnion_closedCell hL hN hx.1)
  exact mem_iUnion.2 ⟨k, hk, fun h => hx.2 (mem_iUnion.2 ⟨k, h⟩)⟩

/-- The integral over `□_L(0)` is the sum of the integrals over the cells. -/
theorem setIntegral_cube_eq_sum_cubeGridCell {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {f : Vec d → ℝ} (hf : IntegrableOn f (cube 0 L)) :
    ∫ x in cube 0 L, f x = ∑ k, ∫ x in cubeGridCell L N k, f x := by
  have hsub : (⋃ k, cubeGridCell (d := d) L N k) ⊆ cube 0 L :=
    iUnion_subset fun k => cubeGridCell_subset hL hN k
  have hae : (⋃ k, cubeGridCell (d := d) L N k) =ᵐ[volume] cube 0 L :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsub]; exact measure_empty,
      volume_cube_diff_iUnion_cubeGridCell hL hN⟩
  rw [← setIntegral_congr_set hae]
  exact integral_iUnion_fintype (measurableSet_cubeGridCell L N)
    (pairwise_disjoint_cubeGridCell hL hN) fun k => hf.mono_set (cubeGridCell_subset hL hN k)

/-! ## The bump of a cell -/

/-- The `C¹` bump of the cube `□_h(z)`: the product of the plateaus
`PDE.Parabolic.WeakSlice.trap (z i - h/2) (z i + h/2) ε` of the coordinates. -/
def trapBump (z : Vec d) (h ε : ℝ) : Vec d → ℝ :=
  fun x => ∏ i, PDE.Parabolic.WeakSlice.trap (z i - h / 2) (z i + h / 2) ε (x i)

theorem trapBump_contDiff (z : Vec d) (h ε : ℝ) : ContDiff ℝ 1 (trapBump z h ε) :=
  contDiff_prod fun i _ => PDE.Parabolic.WeakSlice.trap_contDiff.comp (by fun_prop)

private theorem trapBump_eq_zero {z : Vec d} {h ε : ℝ} (hε : 0 < ε) (h3 : 3 * ε ≤ h) {x : Vec d}
    {i : Fin d} (hx : x i ∉ Icc (z i - h / 2 + ε) (z i + h / 2 - ε)) : trapBump z h ε x = 0 := by
  have h3' : 3 * ε ≤ z i + h / 2 - (z i - h / 2) := by linarith
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hx | hx
  · exact PDE.Parabolic.WeakSlice.trap_eq_zero_of_lt h3' hε hx
  · exact PDE.Parabolic.WeakSlice.trap_eq_zero_of_gt h3' hε hx

private theorem tsupport_trapBump_subset_pi (z : Vec d) {h ε : ℝ} (hε : 0 < ε) (h3 : 3 * ε ≤ h) :
    tsupport (trapBump z h ε) ⊆
      Set.pi univ fun i => Icc (z i - h / 2 + ε) (z i + h / 2 - ε) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_set_pi fun _ _ => isClosed_Icc)
  rw [mem_univ_pi]
  intro i
  by_contra hn
  exact hx (trapBump_eq_zero hε h3 hn)

theorem trapBump_hasCompactSupport (z : Vec d) {h ε : ℝ} (hε : 0 < ε) (h3 : 3 * ε ≤ h) :
    HasCompactSupport (trapBump z h ε) :=
  (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_trapBump_subset_pi z hε h3)

theorem tsupport_trapBump_subset (z : Vec d) {h ε : ℝ} (hε : 0 < ε) (h3 : 3 * ε ≤ h) :
    tsupport (trapBump z h ε) ⊆ cube z h := by
  intro x hx
  show ∀ i, |x i - z i| < h / 2
  intro i
  have hxi := mem_univ_pi.1 (tsupport_trapBump_subset_pi z hε h3 hx) i
  rw [mem_Icc] at hxi
  rw [abs_lt]
  constructor <;> linarith [hxi.1, hxi.2]

theorem trapBump_mem_Icc (z : Vec d) {h ε : ℝ} (hε : 0 < ε) (h3 : 3 * ε ≤ h) (x : Vec d) :
    trapBump z h ε x ∈ Icc 0 1 := by
  have h3' : ∀ i : Fin d, 3 * ε ≤ z i + h / 2 - (z i - h / 2) := fun i => by linarith
  have h0 : ∀ i ∈ Finset.univ,
      0 ≤ PDE.Parabolic.WeakSlice.trap (z i - h / 2) (z i + h / 2) ε (x i) :=
    fun i _ => PDE.Parabolic.WeakSlice.trap_nonneg (h3' i) hε _
  exact ⟨Finset.prod_nonneg h0, Finset.prod_le_one₀ h0 fun i _ =>
    PDE.Parabolic.WeakSlice.trap_le_one _⟩

/-- `|∇ζ|²` is continuous for a `C¹` function `ζ`. -/
theorem continuous_euclideanSq_spaceGradC1 {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ) :
    Continuous fun x => euclideanSq (PDE.spaceGradC1 ζ x) := by
  have hc : Continuous (PDE.spaceGradC1 ζ) :=
    continuous_pi fun i => (hζ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  unfold euclideanSq dot
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp hc).mul ((continuous_apply i).comp hc)

/-- The gradient of a compactly supported `C¹` function is square integrable. -/
theorem integrable_euclideanSq_spaceGradC1 {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) :
    Integrable (fun x => euclideanSq (PDE.spaceGradC1 ζ x)) := by
  refine (continuous_euclideanSq_spaceGradC1 hζ).integrable_of_hasCompactSupport ?_
  refine hζc.mono' fun x hx => ?_
  by_contra hn
  exact hx (by
    show euclideanSq (PDE.spaceGradC1 ζ x) = 0
    rw [PDE.Parabolic.WeakSlice.spaceGradC1_eq_zero_of_notMem hn]
    simp [euclideanSq, dot])

/-- **The bump tends to the indicator of its cell**: `∫ (1_{□_h(z)} - trapBump z h ε)² → 0` as
`ε → 0⁺`. -/
theorem tendsto_integral_sq_indicator_sub_trapBump (z : Vec d) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun ε => ∫ x, ((cube z h).indicator 1 x - trapBump z h ε x) ^ 2) (𝓝[>] 0)
      (𝓝 0) := by
  have hcube : MeasurableSet (cube z h) := measurableSet_cube_center z h
  have hfin : volume (cube z h) ≠ ⊤ := by
    rw [cube_eq_pi_Ioo, Real.volume_pi_Ioo]
    exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ 3 * ε ≤ h := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < h / 3 by positivity)).filter_mono nhdsWithin_le_nhds]
      with ε hε hεh
    exact ⟨hε, by linarith⟩
  have hbd : Integrable ((cube z h).indicator (1 : Vec d → ℝ)) :=
    (integrableOn_const hfin).integrable_indicator hcube
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (l := 𝓝[>] (0 : ℝ)) (f := fun _ : Vec d => (0 : ℝ))
    (F := fun ε x => ((cube z h).indicator 1 x - trapBump z h ε x) ^ 2)
    ((cube z h).indicator 1) ?_ ?_ hbd ?_
  · simpa only [integral_zero] using key
  · filter_upwards [hsmall] with ε hε
    exact (((measurable_one.indicator hcube).aestronglyMeasurable).sub
      (trapBump_contDiff z h ε).continuous.aestronglyMeasurable).pow 2
  · filter_upwards [hsmall] with ε hε
    refine ae_of_all _ fun x => ?_
    have hb := trapBump_mem_Icc z hε.1 hε.2 x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ cube z h
    · rw [indicator_of_mem hx, Pi.one_apply]
      nlinarith [hb.1, hb.2]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport
        (fun h' => hx (tsupport_trapBump_subset z hε.1 hε.2 h'))]
      norm_num
  · refine ae_of_all _ fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ cube z h
    · have hev : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          PDE.Parabolic.WeakSlice.trap (z i - h / 2) (z i + h / 2) ε (x i) = 1 := fun i => by
        have hxi : |x i - z i| < h / 2 := hx i
        have hpos : 0 < (h / 2 - |x i - z i|) / 2 := by linarith
        filter_upwards [hsmall, (eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds]
          with ε hε hεx
        exact PDE.Parabolic.WeakSlice.trap_eq_one (by linarith [hε.2]) hε.1
          (by linarith [neg_abs_le (x i - z i)]) (by linarith [le_abs_self (x i - z i)])
      filter_upwards [eventually_all.2 hev] with ε hε
      simp [indicator_of_mem hx, trapBump, hε]
    · filter_upwards [hsmall] with ε hε
      simp [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport
        (fun h' => hx (tsupport_trapBump_subset z hε.1 hε.2 h'))]

end QSH
