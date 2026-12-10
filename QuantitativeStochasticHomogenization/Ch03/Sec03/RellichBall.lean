import QuantitativeStochasticHomogenization.Ch06.Sec02.FracPoincare
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# The Rellich theorem on balls

FILL: Rellich's theorem, used in the proof of Lemma 3.9 (AKM.txt 6127, "by the Rellich theorem"),
is not in the library and not proved in the book. This file proves the form used there: a sequence
bounded in `L²(B_R)` whose weak gradients are bounded in `L²(B_R)` has a subsequence converging in
`L²(B_{R/2})` (`exists_subseq_tendsto_eLpNorm_ball`).

The proof is the classical one. On each lattice cube of side `s` meeting `B_{R/2}`, the Poincaré
inequality on cubes (`eLpNorm_sub_setAverage_cube_le_gradient_of_ne_top`) puts `f` within
`C s ‖∇f‖_{L²(B_R)}` of its step function of cube averages (`eLpNorm_sub_rellichStep_le`). The step
functions lie in a bounded set of a finite-dimensional space (`rellichStepSpace`), so the range of
the sequence in `L²(B_{R/2})` is totally bounded (`totallyBounded_range_toLp_ball`), and its closure
is
compact since `L²` is complete.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Two cubes `s n + s □₀`, `s m + s □₀` of the lattice `sℤ^d` with `n ≠ m` are disjoint. -/
theorem disjoint_lattice_cube {s : ℝ} (hs : 0 < s) {n m : LatticeIndex d} (hnm : n ≠ m) :
    Disjoint (cube (s • latticeShift n) s) (cube (s • latticeShift m) s) := by
  rw [Set.disjoint_left]
  intro x hn hm
  apply hnm
  funext i
  have h1 := hn i
  have h2 := hm i
  simp only [Pi.smul_apply, latticeShift, smul_eq_mul] at h1 h2
  rw [abs_lt] at h1 h2
  have h3 : |((n i : ℤ) : ℝ) - m i| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have h4 : |n i - m i| < 1 := by exact_mod_cast h3
  have h5 := abs_lt.1 h4
  omega

/-- The cubes `s n + s □₀` of the lattice `sℤ^d` inside `B_R`, with `|n_i| ≤ ⌈R/s⌉`. -/
def rellichCubes (R s : ℝ) : Finset (LatticeIndex d) := by
  classical
  exact (Fintype.piFinset fun _ : Fin d =>
    Finset.Icc (-((⌈R / s⌉₊ : ℕ) : ℤ)) ((⌈R / s⌉₊ : ℕ) : ℤ)).filter
      fun n => cube (s • latticeShift n) s ⊆ ball 0 R

theorem cube_subset_ball_of_mem_rellichCubes {R s : ℝ} {n : LatticeIndex d}
    (hn : n ∈ rellichCubes R s) : cube (s • latticeShift n) s ⊆ ball 0 R := by
  classical
  unfold rellichCubes at hn
  exact (Finset.mem_filter.1 hn).2

/-- **The cover**: off the null set of the lattice boundaries, every point of `B_{R/2}` lies in
one of the cubes of `rellichCubes R s`, when `√d s ≤ R/2`. -/
theorem exists_mem_rellichCubes {R s : ℝ} (hs : 0 < s) (hsR : Real.sqrt d * s ≤ R / 2)
    {x : Vec d} (hx : x ∈ ball 0 (R / 2)) (hb : x ∉ latticeCubeBoundary d s) :
    ∃ n ∈ rellichCubes R s, x ∈ cube (s • latticeShift n) s := by
  classical
  obtain ⟨n, hn⟩ := exists_lattice_cube_of_notMem hs hb
  refine ⟨n, ?_, hn⟩
  have hx' : euclideanNorm x < R / 2 := by simpa [ball] using hx
  have hsub : cube (s • latticeShift n) s ⊆ ball 0 R := by
    intro y hy
    have h1 := euclideanNorm_sub_le_of_mem_cube hs hy hn
    have h2 := euclideanNorm_add_le (y - x) x
    simp only [ball, sub_zero, Set.mem_ofPred_eq, sub_add_cancel] at h2 ⊢
    linarith
  unfold rellichCubes
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, hsub⟩
  have hd : (1 : ℝ) ≤ Real.sqrt d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
    simpa using Real.sqrt_le_sqrt this
  have hxi : |x i| ≤ euclideanNorm x :=
    (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans (mollifier_norm_le_euclideanNorm x)
  have hni := hn i
  simp only [Pi.smul_apply, latticeShift, smul_eq_mul] at hni
  have h5 : |s * n i| < R := by
    have h6 := abs_sub_abs_le_abs_sub (s * n i) (x i)
    rw [abs_sub_comm] at h6
    nlinarith
  have hbound : |(n i : ℝ)| ≤ R / s := by
    rw [le_div_iff₀ hs]
    rw [abs_mul, abs_of_pos hs] at h5
    linarith
  have hc : R / s ≤ ((⌈R / s⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  rw [Finset.mem_Icc]
  have h3 : |(n i : ℝ)| ≤ ((⌈R / s⌉₊ : ℕ) : ℝ) := hbound.trans hc
  rw [abs_le] at h3
  constructor
  · have : (-(((⌈R / s⌉₊ : ℕ) : ℤ)) : ℝ) ≤ (n i : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : (n i : ℝ) ≤ (((⌈R / s⌉₊ : ℕ) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

/-- The step function of the averages of `f` on the cubes of `rellichCubes R s`. -/
def rellichStep (R s : ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ n ∈ rellichCubes R s, (cube (s • latticeShift n) s).indicator
    (fun _ => ⨍ y in cube (s • latticeShift n) s, f y) x

theorem rellichStep_eq_of_mem {R s : ℝ} (hs : 0 < s) (f : Vec d → ℝ) {n : LatticeIndex d}
    (hn : n ∈ rellichCubes R s) {x : Vec d} (hx : x ∈ cube (s • latticeShift n) s) :
    rellichStep R s f x = ⨍ y in cube (s • latticeShift n) s, f y := by
  unfold rellichStep
  rw [Finset.sum_eq_single n]
  · exact Set.indicator_of_mem hx _
  · intro m _ hmn
    exact Set.indicator_of_notMem (Set.disjoint_right.1 (disjoint_lattice_cube hs hmn) hx) _
  · intro h
    exact absurd hn h

theorem pairwiseDisjoint_rellichCubes {R s : ℝ} (hs : 0 < s) :
    (↑(rellichCubes (d := d) R s) : Set (LatticeIndex d)).PairwiseDisjoint
      fun n => cube (s • latticeShift n) s :=
  fun _ _ _ _ hnm => disjoint_lattice_cube hs hnm

theorem ball_ae_le_iUnion_rellichCubes {R s : ℝ} (hs : 0 < s) (hsR : Real.sqrt d * s ≤ R / 2) :
    ball (0 : Vec d) (R / 2) ≤ᵐ[volume]
      ⋃ n ∈ rellichCubes (d := d) R s, cube (s • latticeShift n) s := by
  refine ae_le_set.2 (measure_mono_null (fun x hx => ?_) (volume_latticeCubeBoundary d s))
  by_contra hb
  obtain ⟨n, hn, hxn⟩ := exists_mem_rellichCubes hs hsR hx.1 hb
  exact hx.2 (Set.mem_biUnion hn hxn)

/-- **The Poincaré step of the Rellich theorem**: on `B_{R/2}`, `f` is within `C s ‖∇f‖_{L²(B_R)}`
of the step function of its averages on the cubes of side `s` (squared, in `L²`). -/
theorem lintegral_sub_rellichStep_le {R s C : ℝ} (hs : 0 < s) (hsR : Real.sqrt d * s ≤ R / 2)
    (hC : 2 ^ d * Real.sqrt d ≤ C) (hC0 : 0 < C) {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict (ball 0 R))) (hg : HasWeakGradient (ball 0 R) f g) :
    ∫⁻ x in ball 0 (R / 2), ‖f x - rellichStep R s f x‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (C * s) ^ (2 : ℝ) *
        ∫⁻ x in ball 0 R, ‖euclideanNorm (g x)‖ₑ ^ (2 : ℝ) := by
  set Z := rellichCubes (d := d) R s
  set Q : LatticeIndex d → Set (Vec d) := fun n => cube (s • latticeShift n) s with hQ
  have hQm : ∀ n, MeasurableSet (Q n) := fun n => measurableSet_cube_eq _ _
  have hQsub : ∀ n ∈ Z, Q n ⊆ ball 0 R := fun n hn => cube_subset_ball_of_mem_rellichCubes hn
  have hdisj := pairwiseDisjoint_rellichCubes (d := d) (R := R) hs
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hgm : AEStronglyMeasurable (fun x => euclideanNorm (g x)) (volume.restrict (ball 0 R)) :=
    aestronglyMeasurable_euclideanNorm_of_hasWeakGradient hg
  calc ∫⁻ x in ball 0 (R / 2), ‖f x - rellichStep R s f x‖ₑ ^ (2 : ℝ)
      ≤ ∫⁻ x in ⋃ n ∈ Z, Q n, ‖f x - rellichStep R s f x‖ₑ ^ (2 : ℝ) :=
        lintegral_mono' (Measure.restrict_mono_ae (ball_ae_le_iUnion_rellichCubes hs hsR))
          le_rfl
    _ = ∑ n ∈ Z, ∫⁻ x in Q n, ‖f x - rellichStep R s f x‖ₑ ^ (2 : ℝ) :=
        lintegral_biUnion_finset hdisj (fun n _ => hQm n) _
    _ = ∑ n ∈ Z, eLpNorm (fun x => f x - ⨍ y in Q n, f y) 2 (volume.restrict (Q n)) ^ (2 : ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hfQ : MemLp f 2 (volume.restrict (Q n)) :=
          hf.mono_measure (Measure.restrict_mono (hQsub n hn) le_rfl)
        have hm : AEStronglyMeasurable (fun x => f x - ⨍ y in Q n, f y)
            (volume.restrict (Q n)) := hfQ.aestronglyMeasurable.sub aestronglyMeasurable_const
        rw [← h2, eLpNorm_toReal_rpow_eq_lintegral hp hm]
        exact setLIntegral_congr_fun (hQm n) fun x hx => by
          rw [rellichStep_eq_of_mem hs f hn hx]
    _ ≤ ∑ n ∈ Z, ENNReal.ofReal (C * s) ^ (2 : ℝ) *
          eLpNorm (fun x => euclideanNorm (g x)) 2 (volume.restrict (Q n)) ^ (2 : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hfQ : MemLp f 2 (volume.restrict (Q n)) :=
          hf.mono_measure (Measure.restrict_mono (hQsub n hn) le_rfl)
        have hP := eLpNorm_sub_setAverage_cube_le_gradient_of_ne_top hs hC hC0
          (p := 2) (by norm_num) (by norm_num) hfQ (hasWeakGradient_mono (hQsub n hn) hg)
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact ENNReal.rpow_le_rpow hP (by norm_num)
    _ = ENNReal.ofReal (C * s) ^ (2 : ℝ) *
          ∫⁻ x in ⋃ n ∈ Z, Q n, ‖euclideanNorm (g x)‖ₑ ^ (2 : ℝ) := by
        rw [← Finset.mul_sum, lintegral_biUnion_finset hdisj (fun n _ => hQm n)]
        congr 1
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [← h2]
        exact eLpNorm_toReal_rpow_eq_lintegral hp
          (hgm.mono_measure (Measure.restrict_mono (hQsub n hn) le_rfl))
    _ ≤ ENNReal.ofReal (C * s) ^ (2 : ℝ) *
          ∫⁻ x in ball 0 R, ‖euclideanNorm (g x)‖ₑ ^ (2 : ℝ) := by
        gcongr
        exact Set.iUnion₂_subset hQsub


/-- The step function is measurable. -/
theorem measurable_rellichStep (R s : ℝ) (f : Vec d → ℝ) : Measurable (rellichStep R s f) := by
  unfold rellichStep
  exact Finset.measurable_sum _ fun n _ =>
    measurable_const.indicator (measurableSet_cube_eq _ _)

/-- **The Poincaré step**, in `L²` norm: `‖f - S f‖_{L²(B_{R/2})} ≤ C s ‖∇f‖_{L²(B_R)}`. -/
theorem eLpNorm_sub_rellichStep_le {R s C : ℝ} (hs : 0 < s) (hsR : Real.sqrt d * s ≤ R / 2)
    (hC : 2 ^ d * Real.sqrt d ≤ C) (hC0 : 0 < C) {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hf : MemLp f 2 (volume.restrict (ball 0 R))) (hg : HasWeakGradient (ball 0 R) f g) :
    eLpNorm (fun x => f x - rellichStep R s f x) 2 (volume.restrict (ball 0 (R / 2))) ≤
      ENNReal.ofReal (C * s) *
        eLpNorm (fun x => euclideanNorm (g x)) 2 (volume.restrict (ball 0 R)) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsub : ball (0 : Vec d) (R / 2) ⊆ ball 0 R := by
    intro x hx
    have hx' : euclideanNorm (x - 0) < R / 2 := hx
    have h0 : 0 ≤ euclideanNorm (x - 0) := Real.sqrt_nonneg _
    show euclideanNorm (x - 0) < R
    linarith
  have hfm : AEStronglyMeasurable (fun x => f x - rellichStep R s f x)
      (volume.restrict (ball 0 (R / 2))) :=
    (hf.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl)).sub
      (measurable_rellichStep R s f).aestronglyMeasurable
  have hgm : AEStronglyMeasurable (fun x => euclideanNorm (g x)) (volume.restrict (ball 0 R)) :=
    aestronglyMeasurable_euclideanNorm_of_hasWeakGradient hg
  have key := lintegral_sub_rellichStep_le hs hsR hC hC0 hf hg
  have e1 := eLpNorm_toReal_rpow_eq_lintegral hp hfm
  have e2 := eLpNorm_toReal_rpow_eq_lintegral hp hgm
  rw [h2] at e1 e2
  rw [← e1, ← e2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at key
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).1 key

/-- The step functions of side `s` form a finite-dimensional subspace of `L²(B_{R/2})`: the span
of the indicator functions of the cubes of `rellichCubes R s`. -/
def rellichStepSpace (R s : ℝ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (ball (0 : Vec d) (R / 2)))) :=
  Submodule.span ℝ (Set.range fun n : rellichCubes (d := d) R s =>
    indicatorConstLp 2 (measurableSet_cube_eq (s • latticeShift n.1) s)
      (by
        rw [Measure.restrict_apply (measurableSet_cube_eq _ _)]
        exact (measure_mono Set.inter_subset_left).trans_lt (volume_cube_lt_top _ _) |>.ne)
      (1 : ℝ))

instance (R s : ℝ) : FiniteDimensional ℝ (rellichStepSpace (d := d) R s) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The step function of `f`, as an element of `rellichStepSpace R s`, agrees a.e. with
`rellichStep R s f`. -/
theorem exists_rellichStepSpace_coeFn (R s : ℝ) (f : Vec d → ℝ) :
    ∃ v ∈ rellichStepSpace (d := d) R s,
      (v : Vec d → ℝ) =ᵐ[volume.restrict (ball (0 : Vec d) (R / 2))] rellichStep R s f := by
  classical
  set μ := volume.restrict (ball (0 : Vec d) (R / 2))
  have hfin : ∀ n : LatticeIndex d, μ (cube (s • latticeShift n) s) ≠ ⊤ := fun n => by
    rw [Measure.restrict_apply (measurableSet_cube_eq _ _)]
    exact (measure_mono Set.inter_subset_left).trans_lt (volume_cube_lt_top _ _) |>.ne
  set I : LatticeIndex d → Lp ℝ 2 μ := fun n =>
    indicatorConstLp 2 (measurableSet_cube_eq (s • latticeShift n) s) (hfin n) (1 : ℝ)
  set c : LatticeIndex d → ℝ := fun n => ⨍ y in cube (s • latticeShift n) s, f y
  refine ⟨∑ n ∈ rellichCubes R s, c n • I n, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨n, hn⟩, rfl⟩
  · unfold rellichStep
    induction (rellichCubes (d := d) R s) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
      rw [hx]
      rfl
    | insert m t hm ih =>
      rw [Finset.sum_insert hm]
      filter_upwards [Lp.coeFn_add (c m • I m) (∑ n ∈ t, c n • I n), Lp.coeFn_smul (c m) (I m),
        indicatorConstLp_coeFn (p := 2) (μ := μ)
          (hs := measurableSet_cube_eq (s • latticeShift m) s)
          (hμs := hfin m) (c := (1 : ℝ)), ih] with x h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert hm]
      congr 1
      by_cases hx : x ∈ cube (s • latticeShift m) s
      · simp [Set.indicator_of_mem hx, c]
      · simp [Set.indicator_of_notMem hx]

/-- **Total boundedness** (the core of the Rellich theorem on balls): a sequence bounded in
`L²(B_R)` with weak gradients bounded in `L²(B_R)` is totally bounded in `L²(B_{R/2})`. -/
theorem totallyBounded_range_toLp_ball {R M : ℝ} (hR : 0 < R) {f : ℕ → Vec d → ℝ}
    {g : ℕ → Vec d → Vec d} (hf : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 (R / 2))))
    (hfR : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 R)))
    (hg : ∀ n, HasWeakGradient (ball 0 R) (f n) (g n))
    (hfM : ∀ n, eLpNorm (f n) 2 (volume.restrict (ball 0 (R / 2))) ≤ ENNReal.ofReal M)
    (hgM : ∀ n, eLpNorm (fun x => euclideanNorm (g n x)) 2 (volume.restrict (ball 0 R)) ≤
      ENNReal.ofReal M) :
    TotallyBounded (Set.range fun n => (hf n).toLp (f n)) := by
  set μ := volume.restrict (ball (0 : Vec d) (R / 2))
  rw [Metric.totallyBounded_iff]
  intro ε hε
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set C : ℝ := 2 ^ d * Real.sqrt d + 1 with hCdef
  have hC0 : 0 < C := by positivity
  set s : ℝ := min (R / (2 * (Real.sqrt d + 1))) (ε / (4 * C * (M' + 1))) with hsdef
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsR : Real.sqrt d * s ≤ R / 2 := by
    have h1 : s ≤ R / (2 * (Real.sqrt d + 1)) := min_le_left _ _
    have h2 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hCsM : C * s * M' < ε / 2 := by
    have h1 : s ≤ ε / (4 * C * (M' + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  -- the step functions, their distance to `f n` and their norm
  choose v hvV hv using fun n => exists_rellichStepSpace_coeFn (d := d) R s (f n)
  have hdist : ∀ n, dist ((hf n).toLp (f n)) (v n) < ε / 2 := by
    intro n
    rw [Lp.dist_def]
    have hae : (fun x => f n x - rellichStep R s (f n) x) =ᵐ[μ]
        ⇑((hf n).toLp (f n)) - ⇑(v n) := by
      filter_upwards [(hf n).coeFn_toLp, hv n] with x h1 h2
      rw [Pi.sub_apply, h1, h2]
    rw [← eLpNorm_congr_ae hae]
    have hle := eLpNorm_sub_rellichStep_le hs hsR (by linarith) hC0 (hfR n) (hg n)
    have hgM' : eLpNorm (fun x => euclideanNorm (g n x)) 2 (volume.restrict (ball 0 R)) ≤
        ENNReal.ofReal M' := (hgM n).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have h3 : eLpNorm (fun x => f n x - rellichStep R s (f n) x) 2 μ ≤
        ENNReal.ofReal (C * s * M') := by
      refine hle.trans ?_
      have e : ENNReal.ofReal (C * s * M') = ENNReal.ofReal (C * s) * ENNReal.ofReal M' :=
        ENNReal.ofReal_mul (by positivity)
      rw [e]
      gcongr
    have h4 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
    rw [ENNReal.toReal_ofReal (by positivity)] at h4
    linarith
  have hnorm : ∀ n, ‖v n‖ ≤ M' + ε := by
    intro n
    have h1 : ‖(hf n).toLp (f n)‖ ≤ M' := by
      rw [Lp.norm_toLp]
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((hfM n).trans (ENNReal.ofReal_le_ofReal (le_max_left M 0)))
      rwa [ENNReal.toReal_ofReal hM'0] at this
    have h3 := hdist n
    rw [dist_eq_norm] at h3
    have h4 : ‖v n‖ ≤ ‖(hf n).toLp (f n)‖ + ‖(hf n).toLp (f n) - v n‖ := by
      have := norm_sub_norm_le (v n) ((hf n).toLp (f n))
      rw [norm_sub_rev] at this
      linarith
    linarith
  -- the compact set of step functions of norm at most `M' + ε`
  set V := rellichStepSpace (d := d) R s
  set K : Set (Lp ℝ 2 μ) := Subtype.val '' Metric.closedBall (0 : V) (M' + ε)
  have hK : IsCompact K := (isCompact_closedBall _ _).image continuous_subtype_val
  obtain ⟨t, ht, hKt⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (ε / 2) (by positivity)
  refine ⟨t, ht, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hvK : v n ∈ K := ⟨⟨v n, hvV n⟩, by simpa using hnorm n, rfl⟩
  obtain ⟨y, hy, hvy⟩ := Set.mem_iUnion₂.1 (hKt hvK)
  refine Set.mem_iUnion₂.2 ⟨y, hy, ?_⟩
  rw [Metric.mem_ball] at hvy ⊢
  calc dist ((hf n).toLp (f n)) y ≤ dist ((hf n).toLp (f n)) (v n) + dist (v n) y :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hdist n) hvy
    _ = ε := by ring

/-- **Rellich's theorem on balls** (interior form, used in Step 2 of the proof of (3.46)): a
sequence bounded in `L²(B_R)` with weak gradients bounded in `L²(B_R)` has a subsequence converging
in `L²(B_{R/2})`. -/
theorem exists_subseq_tendsto_eLpNorm_ball {R M : ℝ} (hR : 0 < R) {f : ℕ → Vec d → ℝ}
    {g : ℕ → Vec d → Vec d} (hfR : ∀ n, MemLp (f n) 2 (volume.restrict (ball 0 R)))
    (hg : ∀ n, HasWeakGradient (ball 0 R) (f n) (g n))
    (hfM : ∀ n, eLpNorm (f n) 2 (volume.restrict (ball 0 R)) ≤ ENNReal.ofReal M)
    (hgM : ∀ n, eLpNorm (fun x => euclideanNorm (g n x)) 2 (volume.restrict (ball 0 R)) ≤
      ENNReal.ofReal M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : Vec d → ℝ, MemLp F 2 (volume.restrict (ball 0 (R / 2))) ∧
      Tendsto (fun k => eLpNorm (fun x => f (φ k) x - F x) 2 (volume.restrict (ball 0 (R / 2))))
        atTop (𝓝 0) := by
  set μ := volume.restrict (ball (0 : Vec d) (R / 2))
  have hsub : ball (0 : Vec d) (R / 2) ⊆ ball 0 R := by
    intro x hx
    have hx' : euclideanNorm (x - 0) < R / 2 := hx
    have h0 : 0 ≤ euclideanNorm (x - 0) := Real.sqrt_nonneg _
    show euclideanNorm (x - 0) < R
    linarith
  have hres : μ ≤ volume.restrict (ball 0 R) := Measure.restrict_mono hsub le_rfl
  have hf : ∀ n, MemLp (f n) 2 μ := fun n => (hfR n).mono_measure hres
  have hTB := totallyBounded_range_toLp_ball hR hf hfR hg
    (fun n => (eLpNorm_mono_measure _ hres).trans (hfM n)) hgM
  have hcpt : IsCompact (closure (Set.range fun n => (hf n).toLp (f n))) :=
    hTB.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨F, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨φ, hφ, F, Lp.memLp F, ?_⟩
  have h := (tendsto_iff_dist_tendsto_zero.1 hlim)
  have he : ∀ k, eLpNorm (fun x => f (φ k) x - F x) 2 μ =
      ENNReal.ofReal (dist ((hf (φ k)).toLp (f (φ k))) F) := by
    intro k
    rw [Lp.dist_def, ENNReal.ofReal_toReal]
    · refine eLpNorm_congr_ae ?_
      filter_upwards [(hf (φ k)).coeFn_toLp] with x hx
      rw [Pi.sub_apply, hx]
    · exact (Lp.memLp _).sub (Lp.memLp _) |>.eLpNorm_ne_top
  simp_rw [he]
  rw [← ENNReal.ofReal_zero]
  exact (ENNReal.continuous_ofReal.tendsto 0).comp h

end QSH
