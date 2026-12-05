import QuantitativeStochasticHomogenization.Ch11.Sec04.OverlapComparison

/-!
# The overlap term of the two-scale expansion

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of Theorem 11.10, Step 5.

The cutoffs `θₙ` are supported in the boxes of half-width `3ᵏ ε` around `3ᵏ ε n`, so the product
`θₙ θₘ` vanishes unless `|n - m|_∞ ≤ 2`. The overlap term is therefore dominated by the sum, over
such pairs, of the integral of `|Gₘ(·/ε) - Gₙ(·/ε)|²` over the `ε`-box of `n`; after the change of
variables `x = ε y` each of these integrals is `εᵈ` times the unit-scale integral bounded by the
overlap comparison `QSH.Lagrangian.IsMinimizer.setIntegral_box_euclideanSq_sub_le`.

* `QSH.setIntegral_overlap_term_le`: the resulting bound on the overlap term.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The unit-scale box of half-width `3ᵏ` around `3ᵏ n`. -/
private def overlapBox (k : ℕ) (n : Fin d → ℤ) : Set (Vec d) :=
  {y | ∀ i, |y i - (3 : ℝ) ^ k * (n i : ℝ)| ≤ (3 : ℝ) ^ k}

private theorem mem_overlapBox_iff {k : ℕ} {n : Fin d → ℤ} {y : Vec d} :
    y ∈ overlapBox k n ↔ ∀ i, |y i - (3 : ℝ) ^ k * (n i : ℝ)| ≤ (3 : ℝ) ^ k :=
  Iff.rfl

private theorem isClosed_overlapBox (k : ℕ) (n : Fin d → ℤ) : IsClosed (overlapBox k n) := by
  have h : overlapBox k n = ⋂ i, {y : Vec d | |y i - (3 : ℝ) ^ k * (n i : ℝ)| ≤ (3 : ℝ) ^ k} := by
    ext y
    simp [mem_overlapBox_iff]
  rw [h]
  exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const

private theorem overlapBox_subset_patch (k : ℕ) {n m : Fin d → ℤ} (hnm : ∀ i, |n i - m i| ≤ 2) :
    overlapBox k n ⊆ {y | y - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)} := by
  intro y hy
  show y - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)
  rw [mem_triadicCube_iff]
  intro i
  have ht : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have e : (y - latticeShift ((3 ^ k : ℤ) • m)) i = y i - (3 : ℝ) ^ k * (m i : ℝ) := by
    simp [latticeShift]
  have h1 := abs_le.mp (mem_overlapBox_iff.mp hy i)
  have h2 : |((n i : ℝ) - (m i : ℝ))| ≤ 2 := by exact_mod_cast hnm i
  have h3 := abs_le.mp h2
  have e2 : (3 : ℝ) ^ (k + 2) = 9 * (3 : ℝ) ^ k := by ring
  rw [e, abs_lt, e2]
  constructor <;>
    nlinarith [mul_nonneg ht.le (sub_nonneg.2 h3.1), mul_nonneg ht.le (sub_nonneg.2 h3.2)]

private theorem volume_patch_ne_top (k : ℕ) (m : Fin d → ℤ) :
    volume {y : Vec d | y - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)} ≠ ⊤ := by
  have h : volume {y : Vec d | y - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)} =
      volume (triadicCube d (k + 2)) :=
    (measurePreserving_sub_right volume (latticeShift ((3 ^ k : ℤ) • m))).measure_preimage
      (isOpen_triadicCube (k + 2)).measurableSet.nullMeasurableSet
  rw [h]
  exact volume_triadicCube_ne_top d _

private theorem memLp_restrict_of_subset_isMinimizer {Λ K : ℝ} {L : Lagrangian d Λ K}
    {W C : Set (Vec d)} {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer W p v g) (hWt : volume W ≠ ⊤) (hCW : C ⊆ W) :
    MemLp g 2 (volume.restrict C) := by
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWt
  have h : MemLp g 2 (volume.restrict W) := by
    have := hv.1.2.1
    convert this.add (memLp_const p) using 1
    funext x
    simp
  exact h.mono_measure (Measure.restrict_mono_set _ hCW)

/-- **The overlap term at scale `ε`** (Step 5 of the proof of Theorem 11.10): with cutoffs `θₙ`
in `[0, 1]` supported in the boxes of half-width `ρ = 3^k ε` around `ρ n`, and unit-scale
minimizers `(vₙ, Gₙ)` on the patches `3^k n + □_{k+2}` with slopes `pₙ`, the overlap term of the
two-scale expansion is bounded by the overlap comparison (11.90) of neighbouring patches. -/
theorem setIntegral_overlap_term_le {Λ K : ℝ} {L : Lagrangian d Λ K}
    {P : Measure (Lagrangian d Λ K)} (U : Set (Vec d)) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (S : Finset (Fin d → ℤ)) (θ : (Fin d → ℤ) → Vec d → ℝ)
    (hθ0 : ∀ n x, 0 ≤ θ n x) (hθ1 : ∀ n x, θ n x ≤ 1)
    (hθs : ∀ n x, θ n x ≠ 0 → ∀ i, |x i - (3 : ℝ) ^ k * ε * (n i : ℝ)| ≤ (3 : ℝ) ^ k * ε)
    (p : (Fin d → ℤ) → Vec d) (v : (Fin d → ℤ) → Vec d → ℝ) (G : (Fin d → ℤ) → Vec d → Vec d)
    (hv : ∀ n, L.IsMinimizer {y | y - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)}
      (p n) (v n) (G n))
    (D : (Fin d → ℤ) → ℝ)
    (hD : ∀ n ∈ S, ∀ m ∈ S, (∀ i, |n i - m i| ≤ 2) →
      (∀ j : Fin d → Fin (3 ^ 2), |L.mu {x | x - latticeShift ((3 ^ k : ℤ) • m) ∈
        partitionCube k 2 j} (p n) - effLagrangian P (p n)| ≤ D n) ∧
      |L.mu {x | x - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)} (p n) -
        effLagrangian P (p n)| ≤ D n) :
    ∫ x in U, ∑ n ∈ S, ∑ m ∈ S, θ n x * θ m x * euclideanSq (G m (ε⁻¹ • x) - G n (ε⁻¹ • x)) ≤
      ε ^ d * ∑ n ∈ S, ∑ m ∈ S.filter (fun m => ∀ i, |n i - m i| ≤ 2),
        3 ^ d * (8 * Λ * volume.real (triadicCube d (k + 2)) * euclideanSq (p m - p n) +
          32 * volume.real (triadicCube d (k + 2)) * D n) := by
  classical
  have ht : (0 : ℝ) < (3 : ℝ) ^ k * ε := by positivity
  -- the boxes seen by the cutoffs
  have hbox : ∀ n x, θ n x ≠ 0 → ε⁻¹ • x ∈ overlapBox k n := by
    intro n x hx
    rw [mem_overlapBox_iff]
    intro i
    have h := hθs n x hx i
    have e : (ε⁻¹ • x) i - (3 : ℝ) ^ k * (n i : ℝ) = ε⁻¹ * (x i - (3 : ℝ) ^ k * ε * (n i : ℝ)) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hε)]
    calc ε⁻¹ * |x i - (3 : ℝ) ^ k * ε * (n i : ℝ)| ≤ ε⁻¹ * ((3 : ℝ) ^ k * ε) :=
          mul_le_mul_of_nonneg_left h (inv_nonneg.2 hε.le)
      _ = 3 ^ k := by field_simp
  have hnear : ∀ n m x, θ n x ≠ 0 → θ m x ≠ 0 → ∀ i, |n i - m i| ≤ 2 := by
    intro n m x hn hm i
    have h1 := abs_le.mp (hθs n x hn i)
    have h2 := abs_le.mp (hθs m x hm i)
    have h3 : (n i : ℝ) - m i ≤ 2 := by
      by_contra hc
      nlinarith [mul_pos ht (sub_pos.2 (not_le.mp hc))]
    have h4 : -2 ≤ (n i : ℝ) - m i := by
      by_contra hc
      nlinarith [mul_pos ht (sub_pos.2 (not_le.mp hc))]
    exact abs_le.mpr ⟨by exact_mod_cast h4, by exact_mod_cast h3⟩
  -- the majorant
  obtain ⟨M, hM⟩ : ∃ M : Vec d → ℝ, M = fun x => ∑ n ∈ S,
      ∑ m ∈ S.filter (fun m => ∀ i, |n i - m i| ≤ 2),
        (overlapBox k n).indicator (fun y => euclideanSq (G m y - G n y)) (ε⁻¹ • x) := ⟨_, rfl⟩
  have hint : ∀ n, ∀ m ∈ S.filter (fun m => ∀ i, |n i - m i| ≤ 2),
      Integrable ((overlapBox k n).indicator (fun y => euclideanSq (G m y - G n y))) := by
    intro n m hm
    have hnm := (Finset.mem_filter.1 hm).2
    have hGn := memLp_restrict_of_subset_isMinimizer (hv n) (volume_patch_ne_top k n)
      (overlapBox_subset_patch k (n := n) (m := n) (fun i => by simp))
    have hGm := memLp_restrict_of_subset_isMinimizer (hv m) (volume_patch_ne_top k m)
      (overlapBox_subset_patch k hnm)
    exact (integrable_indicator_iff (isClosed_overlapBox k n).measurableSet).2
      (integrable_euclideanSq_of_memLp (hGm.sub hGn))
  have hint' : ∀ n, ∀ m ∈ S.filter (fun m => ∀ i, |n i - m i| ≤ 2),
      Integrable (fun x => (overlapBox k n).indicator (fun y => euclideanSq (G m y - G n y))
        (ε⁻¹ • x)) :=
    fun n m hm => (hint n m hm).comp_smul (inv_ne_zero hε.ne')
  have hMint : Integrable M := by
    rw [hM]
    exact integrable_finsetSum _ fun n _ => integrable_finsetSum _ fun m hm => hint' n m hm
  have hM0 : ∀ x, 0 ≤ M x := fun x => by
    rw [hM]
    exact Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun m _ =>
      Set.indicator_nonneg (fun y _ => euclideanSq_nonneg _) _
  -- the pointwise comparison
  have hpt : ∀ x, ∑ n ∈ S, ∑ m ∈ S,
      θ n x * θ m x * euclideanSq (G m (ε⁻¹ • x) - G n (ε⁻¹ • x)) ≤ M x := by
    intro x
    rw [hM]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← Finset.sum_filter_of_ne (p := fun m => ∀ i, |n i - m i| ≤ 2) fun m _ hne =>
      hnear n m x (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
        (right_ne_zero_of_mul (left_ne_zero_of_mul hne))]
    refine Finset.sum_le_sum fun m _ => ?_
    by_cases hx : ε⁻¹ • x ∈ overlapBox k n
    · rw [Set.indicator_of_mem hx]
      exact mul_le_of_le_one_left (euclideanSq_nonneg _)
        (by simpa using mul_le_mul (hθ1 n x) (hθ1 m x) (hθ0 m x) zero_le_one)
    · have h0 : θ n x = 0 := by
        by_contra hne
        exact hx (hbox n x hne)
      rw [Set.indicator_of_notMem hx, h0]
      simp
  calc ∫ x in U, ∑ n ∈ S, ∑ m ∈ S,
        θ n x * θ m x * euclideanSq (G m (ε⁻¹ • x) - G n (ε⁻¹ • x))
      ≤ ∫ x in U, M x :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun n _ =>
            Finset.sum_nonneg fun m _ =>
              mul_nonneg (mul_nonneg (hθ0 n x) (hθ0 m x)) (euclideanSq_nonneg _))
          hMint.integrableOn (Filter.Eventually.of_forall hpt)
    _ ≤ ∫ x, M x := setIntegral_le_integral hMint (Filter.Eventually.of_forall hM0)
    _ = ∑ n ∈ S, ∑ m ∈ S.filter (fun m => ∀ i, |n i - m i| ≤ 2),
          ε ^ d * ∫ y in overlapBox k n, euclideanSq (G m y - G n y) := by
        rw [hM, integral_finsetSum _ fun n _ =>
          integrable_finsetSum _ fun m hm => hint' n m hm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [integral_finsetSum _ fun m hm => hint' n m hm]
        refine Finset.sum_congr rfl fun m _ => ?_
        have h := Measure.integral_comp_inv_smul_of_nonneg volume
          ((overlapBox k n).indicator (fun y => euclideanSq (G m y - G n y))) hε.le
        rw [h, integral_indicator (isClosed_overlapBox k n).measurableSet,
          Module.finrank_fin_fun, smul_eq_mul]
    _ ≤ ε ^ d * ∑ n ∈ S, ∑ m ∈ S.filter (fun m => ∀ i, |n i - m i| ≤ 2),
          3 ^ d * (8 * Λ * volume.real (triadicCube d (k + 2)) * euclideanSq (p m - p n) +
            32 * volume.real (triadicCube d (k + 2)) * D n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hnm := (Finset.mem_filter.1 hm).2
        have hDn := hD n hn n hn (fun i => by simp)
        have hDm := hD n hn m (Finset.mem_filter.1 hm).1 hnm
        exact mul_le_mul_of_nonneg_left
          (Lagrangian.IsMinimizer.setIntegral_box_euclideanSq_sub_le (P := P) k n m hnm
            hDn.1 hDm.1 hDn.2 hDm.2 (hv n) (hv m)) (pow_nonneg hε.le d)

end QSH
