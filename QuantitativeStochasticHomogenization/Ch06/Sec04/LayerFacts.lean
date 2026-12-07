import QuantitativeStochasticHomogenization.Ch06.Sec04.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma614
import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma614Reduction
import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma613
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerGeometry

/-!
# Section 6.4: facts on boundary layers used by Proposition 6.18

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4.

* `boundaryLayer_subset_thickening`: the open layer of width `ρ` lies in `{dist(·, ∂U) < ρ}`;
* `diff_innerParallelSet_subset_boundaryLayer`: `U \ U_r` lies in the open layer of width `2r`
  (the print's `U \ U_r` includes the level set `{dist = r}`);
* `exists_eLpNorm_thickening_le_of_le`: Lemma 6.14 for all radii `r ≤ T` (Lemma 6.14 is stated for
  `r ≤ 1`; for `1 < r ≤ T` Hölder's inequality on the bounded set `{dist(·, ∂U) < T}` gives the
  same bound, since `r^β ≥ 1`);
* `latticeLqNorm_eq_ofReal_rpow_mul_layerLatticeNorm`: the lattice norm of the layer is the width to
  the power `1/dualExponent p` times `layerLatticeNorm`;
* elementary `L²` norm lemmas (`eLpNorm_two_norm_le`, `eLpNorm_two_const_mul_norm_le`,
  `eLpNorm_two_sum_fun_le`) for sums of norms, which need no measurability.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Geometry of the layers -/

/-- A bounded subset of `ℝ^d`, `d ≠ 0`, has a nonempty complement. -/
theorem compl_nonempty_of_isBounded_of_neZero [NeZero d] {U : Set (Vec d)}
    (hb : Bornology.IsBounded U) : Uᶜ.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
  exact NormedSpace.unbounded_univ ℝ (Vec d) (h ▸ hb)

/-- The open layer of width `ρ` lies in the `ρ`-neighbourhood of `∂U`. -/
theorem boundaryLayer_subset_thickening {U : Set (Vec d)} (hUo : IsOpen U) (hne : Uᶜ.Nonempty)
    (ρ : ℝ) : boundaryLayer U ρ ⊆ Metric.thickening ρ (frontier U) := by
  intro y hy
  obtain ⟨w, hw, hyw⟩ := exists_frontier_dist_lt_of_mem_boundaryLayer hUo hne hy
  exact Metric.mem_thickening_iff.2 ⟨w, hw, hyw⟩

/-- **`U \ U_r` lies in the open layer of width `2r`**, for `r > 0`. -/
theorem diff_innerParallelSet_subset_boundaryLayer {U : Set (Vec d)} {r : ℝ} (hr : 0 < r) :
    U \ innerParallelSet U r ⊆ boundaryLayer U (2 * r) := by
  rintro x ⟨hxU, hx⟩
  refine ⟨hxU, ?_⟩
  have h : Metric.infDist x Uᶜ ≤ r := by
    by_contra h
    exact hx ⟨hxU, not_le.1 h⟩
  linarith

/-! ## Lemma 6.14 for radii up to `T` -/

/-- **Lemma 6.14 for all radii `r ≤ T`**: the estimate of `lemma_6_14_statement` holds for
`0 < r ≤ T` (with a constant depending on `T`), for `β ≥ 0` in the range of Lemma 6.14. For
`r ≤ 1` this is Lemma 6.14; for `1 < r ≤ T` it is Hölder's inequality on the bounded set
`{dist(·, ∂U) < T}` and `r^β ≥ 1`. -/
theorem exists_eLpNorm_thickening_le_of_le (h14 : lemma_6_14_statement) [NeZero d]
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U) {α β T : ℝ}
    {p q : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α ≤ 1) (hp : 1 < p) (hq : 1 ≤ q) (hqp : q ≤ p)
    (hβ : 0 < β) (hβq : β ≤ 1 / q.toReal) (hβlt : β < 1 / q.toReal - 1 / p.toReal + α)
    (hT : 1 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d), MemLp f p volume →
      (α = 1 → HasWeakGradient Set.univ f Df) → ∀ r : ℝ, 0 < r → r ≤ T →
      eLpNorm f q (volume.restrict (Metric.thickening r (frontier U))) ≤
        ENNReal.ofReal (C * r ^ β) * (eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df) := by
  obtain ⟨C0, hC0, hC⟩ := h14 d U hU hb α β p q hα0 hα1 hp hq hqp hβ hβq hβlt
  have hfb : Bornology.IsBounded (frontier U) := hb.closure.subset frontier_subset_closure
  have hfin : volume (Metric.thickening T (frontier U)) ≠ ⊤ := hfb.thickening.measure_lt_top.ne
  set V : ℝ := (volume (Metric.thickening T (frontier U))).toReal
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set s : ℝ := 1 / q.toReal - 1 / p.toReal
  have hT0 : 0 < T := by linarith
  have hs0 : 0 ≤ s := one_div_toReal_sub_nonneg hq hqp
  refine ⟨max C0 ((V * T) ^ s), lt_max_of_lt_left hC0, fun f Df hf hDf r hr hrT => ?_⟩
  by_cases hr1 : r ≤ 1
  · refine (hC f Df hf hDf r hr hr1).trans ?_
    gcongr
    exact le_max_left _ _
  · replace hr1 := (not_le.1 hr1).le
    have hvol : volume (Metric.thickening r (frontier U)) ≤ ENNReal.ofReal (V * r) := by
      calc volume (Metric.thickening r (frontier U))
          ≤ volume (Metric.thickening T (frontier U)) :=
            measure_mono (Metric.thickening_mono hrT _)
        _ = ENNReal.ofReal V := (ENNReal.ofReal_toReal hfin).symm
        _ ≤ ENNReal.ofReal (V * r) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hV0 (sub_nonneg.2 hr1)])
    refine (exists_eLpNorm_thickening_frontier_le_mul hq hqp hvol (by positivity)
      hf.aestronglyMeasurable).trans ?_
    have hN : eLpNorm f p volume ≤ eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df :=
      le_self_add
    calc eLpNorm f p (volume.restrict (Metric.thickening r (frontier U))) *
          ENNReal.ofReal ((V * r) ^ s)
        ≤ (eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df) *
            ENNReal.ofReal ((V * T) ^ s) := by
          refine mul_le_mul' ((eLpNorm_mono_measure f Measure.restrict_le_self).trans hN) ?_
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (by positivity)
              (by nlinarith [mul_le_mul_of_nonneg_left hrT hV0]) hs0)
      _ ≤ ENNReal.ofReal (max C0 ((V * T) ^ s) * r ^ β) *
            (eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df) := by
          refine le_trans (le_of_eq (mul_comm _ _))
            (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
          have h1 : (1 : ℝ) ≤ r ^ β := Real.one_le_rpow hr1 hβ.le
          have h2 : (V * T) ^ s ≤ max C0 ((V * T) ^ s) := le_max_right _ _
          have h3 : 0 ≤ (V * T) ^ s := by positivity
          nlinarith [mul_nonneg (h3.trans h2) (sub_nonneg.2 h1)]

/-! ## The lattice norm of the layer -/

/-- The lattice norm of the layer of width `ρ` is `ρ^{1/dualExponent p}` times
`layerLatticeNorm U ρ ε p`. -/
theorem latticeLqNorm_eq_ofReal_rpow_mul_layerLatticeNorm {U : Set (Vec d)} {ρ : ℝ} (ε : ℝ)
    (hρ : 0 < ρ) (p : ℝ≥0∞) (A : Vec d → ℝ≥0∞) :
    latticeLqNorm ε (cubeThickening (boundaryLayer U ρ) ε) (dualExponent p) A =
      ENNReal.ofReal (ρ ^ (1 / dualExponent p)) * layerLatticeNorm U ρ ε p A := by
  unfold layerLatticeNorm
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _), ← Real.rpow_add hρ]
  simp

/-! ## `L²` norms of sums of norms, without measurability -/

/-- `‖ ‖f‖ ‖_{L²} ≤ ‖f‖_{L²}`. -/
theorem eLpNorm_two_norm_le (f : Vec d → ℝ) (μ : Measure (Vec d)) :
    eLpNorm (fun x => ‖f x‖) 2 μ ≤ eLpNorm f 2 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact (eLpNorm_norm f hf).le
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

/-- `‖c ‖f‖‖_{L²} ≤ c ‖f‖_{L²}` for `c ≥ 0`. -/
theorem eLpNorm_two_const_mul_norm_le {c : ℝ} (hc : 0 ≤ c) (f : Vec d → ℝ)
    (μ : Measure (Vec d)) :
    eLpNorm (fun x => c * ‖f x‖) 2 μ ≤ ENNReal.ofReal c * eLpNorm f 2 μ := by
  have h : (fun x => c * ‖f x‖) = c • fun x => ‖f x‖ := rfl
  rw [h, eLpNorm_const_smul, Real.enorm_eq_ofReal hc]
  exact mul_le_mul' le_rfl (eLpNorm_two_norm_le f μ)

/-- The `L²` norm of a finite sum is at most the sum of the `L²` norms. -/
theorem eLpNorm_two_sum_fun_le {ι : Type*} (s : Finset ι) (g : ι → Vec d → ℝ)
    (μ : Measure (Vec d)) :
    eLpNorm (fun x => ∑ i ∈ s, g i x) 2 μ ≤ ∑ i ∈ s, eLpNorm (g i) 2 μ := by
  have h : (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, g i := by
    funext x
    simp [Finset.sum_apply]
  rw [h]
  exact eLpNorm_sum_le (by norm_num)

/-- The `L²` norm of a sum of two functions. -/
theorem eLpNorm_two_add_fun_le (f g : Vec d → ℝ) (μ : Measure (Vec d)) :
    eLpNorm (fun x => f x + g x) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ :=
  eLpNorm_add_le (f := f) (g := g) (by norm_num)

/-- The Euclidean length of a finite sum of vectors is at most the sum of the lengths. -/
theorem euclideanNorm_finsetSum_le {ι : Type*} (S : Finset ι) (v : ι → Vec d) :
    euclideanNorm (∑ n ∈ S, v n) ≤ ∑ n ∈ S, euclideanNorm (v n) := by
  classical
  refine Finset.induction_on S ?_ ?_
  · simp [euclideanNorm, euclideanSq, dot]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (euclideanNorm_add_le _ _).trans (add_le_add_right ih _)

end QSH
