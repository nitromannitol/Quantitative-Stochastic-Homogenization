import QuantitativeStochasticHomogenization.Ch11.Sec04.CellComparison

/-!
# Comparison of two overlapping patch minimizers

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of Theorem 11.10, Step 5 (11.90): if two patches `3^k n + □_{k+2}` and
`3^k m + □_{k+2}` satisfy `|n - m|_∞ ≤ 2`, then their minimizers are `L²`-close on the box of
half-width `3^k` around `3^k n`.

The box is covered, up to a null set, by the `3^d` cells `3^k (n + s) + □_k` with
`s ∈ {-1, 0, 1}^d`, each of which is a cell of both patches; on every such cell both minimizers
are compared with a minimizer of the cell
(`Lagrangian.IsMinimizer.setIntegral_euclideanSq_sub_le_cell`).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Lagrangian

private theorem volume_translate_eq {U : Set (Vec d)} (hU : IsOpen U) (y : Vec d) :
    volume {x | x - y ∈ U} = volume U :=
  (measurePreserving_sub_right volume y).measure_preimage hU.measurableSet.nullMeasurableSet

private theorem measurableSet_translate {U : Set (Vec d)} (hU : IsOpen U) (y : Vec d) :
    MeasurableSet {x | x - y ∈ U} :=
  (hU.preimage (continuous_id.sub continuous_const)).measurableSet

private theorem isBounded_translate {U : Set (Vec d)} (hU : Bornology.IsBounded U) (y : Vec d) :
    Bornology.IsBounded {x | x - y ∈ U} := by
  have h := hU.vadd y
  convert h using 1
  ext x
  simp [Set.mem_vadd_set_iff_neg_vadd_mem, sub_eq_neg_add]

private theorem mem_translate_partitionCube_iff (k : ℕ) (n : Fin d → ℤ) (j : Fin d → Fin (3 ^ 2))
    (x : Vec d) :
    x - latticeShift ((3 ^ k : ℤ) • n) ∈ partitionCube k 2 j ↔
      ∀ i, |x i - (3 : ℝ) ^ k * ((n i : ℝ) + ((j i : ℕ) : ℝ) - 4)| < (3 : ℝ) ^ k / 2 := by
  rw [mem_partitionCube_iff]
  refine forall_congr' fun i => ?_
  have h : latticeShift ((3 ^ k : ℤ) • n) i = (3 : ℝ) ^ k * n i := by simp [latticeShift]
  have h4 : ((3 : ℝ) ^ 2 - 1) / 2 = 4 := by norm_num
  have e : x i - (3 : ℝ) ^ k * n i - (3 : ℝ) ^ k * (((j i : ℕ) : ℝ) - 4) =
      x i - (3 : ℝ) ^ k * ((n i : ℝ) + ((j i : ℕ) : ℝ) - 4) := by ring
  rw [Pi.sub_apply, h, h4, e]

private theorem memLp_restrict_of_isMinimizer {Λ K : ℝ} {L : Lagrangian d Λ K}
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

/-- **Overlapping patches (11.90)**: if the patches `3^k n + □_{k+2}` and `3^k m + □_{k+2}` have
`|n - m|_∞ ≤ 2`, the minimizers of `μ(3^k n + □_{k+2}, p)` and `μ(3^k m + □_{k+2}, q)` differ
in `L²` on the box of half-width `3^k` around `3^k n` by at most
`3^d (8 Λ |□_{k+2}| |q - p|² + 32 |□_{k+2}| D)`, where `D` bounds `|μ(·, p) - L̄(p)|` on both
patches and on all their cells `3^k j + □_k`. -/
theorem IsMinimizer.setIntegral_box_euclideanSq_sub_le {Λ K : ℝ} {L : Lagrangian d Λ K}
    {P : Measure (Lagrangian d Λ K)} (k : ℕ) (n m : Fin d → ℤ) (hnm : ∀ i, |n i - m i| ≤ 2)
    {p q : Vec d} {D : ℝ}
    (hDn : ∀ j : Fin d → Fin (3 ^ 2), |L.mu {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈
      partitionCube k 2 j} p - effLagrangian P p| ≤ D)
    (hDm : ∀ j : Fin d → Fin (3 ^ 2), |L.mu {x | x - latticeShift ((3 ^ k : ℤ) • m) ∈
      partitionCube k 2 j} p - effLagrangian P p| ≤ D)
    (hPn : |L.mu {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)} p -
      effLagrangian P p| ≤ D)
    (hPm : |L.mu {x | x - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)} p -
      effLagrangian P p| ≤ D)
    {v w : Vec d → ℝ} {G H : Vec d → Vec d}
    (hv : L.IsMinimizer {x | x - latticeShift ((3 ^ k : ℤ) • n) ∈ triadicCube d (k + 2)} p v G)
    (hw : L.IsMinimizer {x | x - latticeShift ((3 ^ k : ℤ) • m) ∈ triadicCube d (k + 2)} q w H) :
    ∫ y in {y : Vec d | ∀ i, |y i - (3 : ℝ) ^ k * (n i : ℝ)| ≤ (3 : ℝ) ^ k},
        euclideanSq (H y - G y) ≤
      3 ^ d * (8 * Λ * volume.real (triadicCube d (k + 2)) * euclideanSq (q - p) +
        32 * volume.real (triadicCube d (k + 2)) * D) := by
  classical
  set yn : Vec d := latticeShift ((3 ^ k : ℤ) • n) with hyn
  set ym : Vec d := latticeShift ((3 ^ k : ℤ) • m) with hym
  set V : ℝ := volume.real (triadicCube d (k + 2)) with hV
  have hWnt : volume {x | x - yn ∈ triadicCube d (k + 2)} ≠ ⊤ := by
    rw [volume_translate_eq (isOpen_triadicCube (d := d) (k + 2)) yn]
    exact volume_triadicCube_ne_top d _
  have hWmt : volume {x | x - ym ∈ triadicCube d (k + 2)} ≠ ⊤ := by
    rw [volume_translate_eq (isOpen_triadicCube (d := d) (k + 2)) ym]
    exact volume_triadicCube_ne_top d _
  have h0 : euclideanSq (p - p) = 0 := by simp [euclideanSq, dot]
  -- the cells of the box
  let J : Finset (Fin d → Fin (3 ^ 2)) := Fintype.piFinset fun _ =>
    Finset.univ.filter fun a : Fin (3 ^ 2) => 3 ≤ (a : ℕ) ∧ (a : ℕ) ≤ 5
  have hJcard : J.card = 3 ^ d := by
    have h3 : (Finset.univ.filter fun a : Fin (3 ^ 2) => 3 ≤ (a : ℕ) ∧ (a : ℕ) ≤ 5).card = 3 := by
      decide
    show (Fintype.piFinset _).card = _
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, h3]
  have hJmem : ∀ j ∈ J, ∀ i, 3 ≤ (j i : ℕ) ∧ (j i : ℕ) ≤ 5 := by
    intro j hj i
    have := Fintype.mem_piFinset.mp hj i
    simpa using this
  -- the estimate on one cell
  have hcell : ∀ j ∈ J,
      IntegrableOn (fun y => euclideanSq (H y - G y)) {x | x - yn ∈ partitionCube k 2 j} ∧
      ∫ y in {x | x - yn ∈ partitionCube k 2 j}, euclideanSq (H y - G y) ≤
        8 * Λ * V * euclideanSq (q - p) + 32 * V * D := by
    intro j hj
    obtain ⟨hj3, hj5⟩ : (∀ i, 3 ≤ (j i : ℕ)) ∧ ∀ i, (j i : ℕ) ≤ 5 :=
      ⟨fun i => (hJmem j hj i).1, fun i => (hJmem j hj i).2⟩
    have hex : ∀ i, ∃ a : Fin (3 ^ 2), ((a : ℕ) : ℤ) = ((j i : ℕ) : ℤ) + n i - m i := by
      intro i
      obtain ⟨hl, hr⟩ := abs_le.mp (hnm i)
      have h3 := hj3 i
      have h5 := hj5 i
      exact ⟨⟨(((j i : ℕ) : ℤ) + n i - m i).toNat, by norm_num; omega⟩, by simp; omega⟩
    choose jm hjm using hex
    have hset : {x | x - ym ∈ partitionCube k 2 jm} = {x | x - yn ∈ partitionCube k 2 j} := by
      ext x
      simp only [Set.mem_ofPred_eq, hym, hyn, mem_translate_partitionCube_iff]
      refine forall_congr' fun i => ?_
      have h := congrArg (Int.cast : ℤ → ℝ) (hjm i)
      push_cast at h
      have e : (m i : ℝ) + ((jm i : ℕ) : ℝ) - 4 = (n i : ℝ) + ((j i : ℕ) : ℝ) - 4 := by
        rw [h]; ring
      rw [e]
    set C : Set (Vec d) := {x | x - yn ∈ partitionCube k 2 j} with hC
    have hCWn : C ⊆ {x | x - yn ∈ triadicCube d (k + 2)} := fun x hx =>
      partitionCube_subset k 2 j hx
    have hCWm : C ⊆ {x | x - ym ∈ triadicCube d (k + 2)} := by
      rw [← hset]
      exact fun x hx => partitionCube_subset k 2 jm hx
    have hCt : volume C ≠ ⊤ := ne_top_of_le_ne_top hWnt (measure_mono hCWn)
    have hC0 : volume C ≠ 0 := by
      rw [hC, volume_translate_eq (isOpen_partitionCube (d := d) k 2 j) yn]
      exact volume_partitionCube_ne_zero k 2 j
    obtain ⟨v', g', hv'⟩ := L.exists_isMinimizer (isBounded_translate
      (isBounded_partitionCube (d := d) k 2 j) yn) hC0 p
    have hv'm : L.IsMinimizer {x | x - ym ∈ partitionCube k 2 jm} p v' g' := by
      rw [hset]; exact hv'
    have h1 := IsMinimizer.setIntegral_euclideanSq_sub_le_cell (P := P) k yn hDn hPn hv j hv'
    have h2 := IsMinimizer.setIntegral_euclideanSq_sub_le_cell (P := P) k ym hDm hPm hw jm hv'm
    rw [hset] at h2
    have hG := memLp_restrict_of_isMinimizer hv hWnt hCWn
    have hH := memLp_restrict_of_isMinimizer hw hWmt hCWm
    have hg' := memLp_restrict_of_isMinimizer hv' hCt (subset_refl C)
    have hint : IntegrableOn (fun y => euclideanSq (H y - G y)) C volume :=
      integrable_euclideanSq_of_memLp (hH.sub hG)
    refine ⟨hint, ?_⟩
    have i5 : Integrable (fun y => euclideanSq (H y - g' y)) (volume.restrict C) :=
      integrable_euclideanSq_of_memLp (hH.sub hg')
    have i6 : Integrable (fun y => euclideanSq (G y - g' y)) (volume.restrict C) :=
      integrable_euclideanSq_of_memLp (hG.sub hg')
    calc ∫ y in C, euclideanSq (H y - G y)
        ≤ ∫ y in C, (2 * euclideanSq (H y - g' y) + 2 * euclideanSq (G y - g' y)) :=
          integral_mono hint ((i5.const_mul 2).add (i6.const_mul 2)) fun y => by
            have := euclideanSq_sub_le_two (H y - g' y) (G y - g' y)
            have e : H y - g' y - (G y - g' y) = H y - G y := by abel
            rwa [e] at this
      _ = 2 * (∫ y in C, euclideanSq (H y - g' y)) + 2 * (∫ y in C, euclideanSq (G y - g' y)) := by
          have h := integral_add (i5.const_mul 2) (i6.const_mul 2)
          rw [integral_const_mul, integral_const_mul] at h
          exact h
      _ ≤ _ := by
          rw [h0] at h1
          linarith
  -- the box is covered by the cells, up to a null set
  have hcov : {y : Vec d | ∀ i, |y i - (3 : ℝ) ^ k * (n i : ℝ)| ≤ (3 : ℝ) ^ k} ≤ᵐ[volume]
      ⋃ j ∈ J, {x | x - yn ∈ partitionCube k 2 j} := by
    have hnull : ∀ᵐ y : Vec d ∂volume, ∀ i, y i ≠ (3 : ℝ) ^ k * n i + (3 : ℝ) ^ k / 2 ∧
        y i ≠ (3 : ℝ) ^ k * n i - (3 : ℝ) ^ k / 2 := by
      rw [ae_all_iff]
      intro i
      exact (Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) i _).and
        (Measure.ae_eval_ne (fun _ : Fin d => (volume : Measure ℝ)) i _)
    refine hnull.mono fun y hy hyB => ?_
    have hex : ∀ i, ∃ a : Fin (3 ^ 2), 3 ≤ (a : ℕ) ∧ (a : ℕ) ≤ 5 ∧
        |y i - (3 : ℝ) ^ k * ((n i : ℝ) + ((a : ℕ) : ℝ) - 4)| < (3 : ℝ) ^ k / 2 := by
      intro i
      obtain ⟨hlo, hhi⟩ := abs_le.mp (hyB i)
      obtain ⟨h1, h2⟩ := hy i
      have ht : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      rcases lt_or_gt_of_ne h2 with hlt | hgt
      · refine ⟨⟨3, by norm_num⟩, le_rfl, by norm_num, ?_⟩
        rw [abs_lt]
        simp only [Nat.cast_ofNat]
        constructor <;> nlinarith
      · rcases lt_or_gt_of_ne h1 with hlt' | hgt'
        · refine ⟨⟨4, by norm_num⟩, by norm_num, by norm_num, ?_⟩
          rw [abs_lt]
          simp only [Nat.cast_ofNat]
          constructor <;> nlinarith
        · refine ⟨⟨5, by norm_num⟩, by norm_num, le_rfl, ?_⟩
          rw [abs_lt]
          simp only [Nat.cast_ofNat]
          constructor <;> nlinarith
    choose a ha3 ha5 haab using hex
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨a, ?_, (mem_translate_partitionCube_iff k n a y).mpr haab⟩
    exact Fintype.mem_piFinset.mpr fun i => by simpa using ⟨ha3 i, ha5 i⟩
  calc ∫ y in {y : Vec d | ∀ i, |y i - (3 : ℝ) ^ k * (n i : ℝ)| ≤ (3 : ℝ) ^ k},
        euclideanSq (H y - G y)
      ≤ ∫ y in ⋃ j ∈ J, {x | x - yn ∈ partitionCube k 2 j}, euclideanSq (H y - G y) :=
        setIntegral_mono_set (integrableOn_finset_iUnion.mpr fun j hj => (hcell j hj).1)
          (Filter.Eventually.of_forall fun y => euclideanSq_nonneg _) hcov
    _ = ∑ j ∈ J, ∫ y in {x | x - yn ∈ partitionCube k 2 j}, euclideanSq (H y - G y) :=
        integral_biUnion_finset J
          (fun j _ => measurableSet_translate (isOpen_partitionCube (d := d) k 2 j) yn)
          (fun j _ j' _ hne => (pairwise_disjoint_partitionCube (d := d) k 2 hne).preimage _)
          fun j hj => (hcell j hj).1
    _ ≤ ∑ j ∈ J, (8 * Λ * V * euclideanSq (q - p) + 32 * V * D) :=
        Finset.sum_le_sum fun j hj => (hcell j hj).2
    _ = 3 ^ d * (8 * Λ * V * euclideanSq (q - p) + 32 * V * D) := by
        rw [Finset.sum_const, hJcard, nsmul_eq_mul]
        push_cast
        rfl

end Lagrangian

end QSH
