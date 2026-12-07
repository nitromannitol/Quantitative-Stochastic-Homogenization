import QuantitativeStochasticHomogenization.Ch11.Sec04.BoundaryLayer

/-!
# The parallel sets of one Lipschitz chart

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, proof of Lemma 6.14 (Step 1): the level sets `{dist(·, ∂U) = t}` of a Lipschitz domain
are, near `∂U`, Lipschitz graphs with the constant of `∂U`. The book does not prove this; the
argument below is the cone argument, for **one** chart (Definition B.1 in the one-sided form of
`AppB/DefinitionB1.lean`).

Fix an orthogonal matrix `Q`, a coordinate `i` and an `L`-Lipschitz function `γ` of the other
`d - 1` coordinates (supremum norm), and let
`Ω = {w : γ (coordsExcept i (Q w)) < (Q w) i}` (`chartRegion`) and `D w = dist(w, Ωᶜ)`
(`chartDist`), with distances of the supremum norm of `Vec d`.

* The cone `K = {v : L ‖coordsExcept i (Q v)‖ < (Q v) i}` (`chartCone`) satisfies `Ω + K ⊆ Ω`
  (`add_mem_chartRegion_of_mem_chartCone`), hence `D (w + v) ≥ D w` for `v ∈ K`
  (`chartDist_le_chartDist_add`), and with `M = √d (1 + L) + 1` (`chartSlope`),
  `D (w + τ Qᵀ e_i) ≥ D w + τ / M` for `w ∈ Ω`, `τ ≥ 0`
  (`chartDist_add_smul_chartDirection_ge`).
* For `t ≥ 0` the set `{t < D}` is the region above the graph of
  `chartLevel t w' = sInf {s | t < D (Qᵀ (w', s))}` (`lt_chartDist_iff`); `chartLevel t` is
  `L`-Lipschitz (`lipschitzWith_chartLevel`), `γ ≤ chartLevel t ≤ γ + M t`
  (`le_chartLevel`, `chartLevel_le_add`), `t ↦ chartLevel t w'` is monotone and `M`-Lipschitz
  (`monotoneOn_chartLevel`, `lipschitzOnWith_chartLevel_param`),
  `D (Qᵀ (w', chartLevel t w')) = t` (`chartDist_chartPoint_chartLevel`), and for `t > 0`
  `frontier {t < D} = {D = t}` (`frontier_lt_chartDist`).
* Localization: if an open `U` agrees with `Ω` on a ball `B_ρ(x₀)`, then for `y` in the core
  `B_{ρ/4}(x₀)` with `dist(y, Uᶜ) < ρ/4` one has `dist(y, Uᶜ) = D y`
  (`infDist_compl_eq_chartDist`); and on the outside, `(closure U)ᶜ` agrees with the region of the
  reflected chart `Q' = diag(1, …, -1, …) Q`, `γ' = -γ` on the same ball
  (`compl_closure_inter_ball_eq`), whence `dist(y, Ū) = D' y`
  (`infDist_closure_eq_chartDist_reflect`).
-/

open Set Filter Metric
open scoped NNReal Matrix Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Coordinates -/

/-- The point of `ℝ^d` whose `i`-th coordinate is `s` and whose other coordinates are `w'`. -/
def insCoord (i : Fin d) (w' : {k : Fin d // k ≠ i} → ℝ) (s : ℝ) : Vec d :=
  fun k => if h : k = i then s else w' ⟨k, h⟩

@[simp] theorem insCoord_self (i : Fin d) (w' : {k : Fin d // k ≠ i} → ℝ) (s : ℝ) :
    insCoord i w' s i = s := by
  simp [insCoord]

@[simp] theorem coordsExcept_insCoord (i : Fin d) (w' : {k : Fin d // k ≠ i} → ℝ) (s : ℝ) :
    coordsExcept i (insCoord i w' s) = w' := by
  ext ⟨k, hk⟩
  simp [coordsExcept, insCoord, hk]

theorem insCoord_coordsExcept (i : Fin d) (y : Vec d) :
    insCoord i (coordsExcept i y) (y i) = y := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [insCoord, coordsExcept, hk]

theorem insCoord_add_smul (i : Fin d) (w' : {k : Fin d // k ≠ i} → ℝ) (s τ : ℝ) :
    insCoord i w' (s + τ) = insCoord i w' s + τ • Pi.single i 1 := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [insCoord, hk]

theorem transpose_mulVec_mulVec_of_mem_orthogonalGroup {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) : Qᵀ *ᵥ (Q *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ, Matrix.one_mulVec]

theorem coordsExcept_mulVec_add (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (v w : Vec d) :
    coordsExcept i (Q *ᵥ (v + w)) = coordsExcept i (Q *ᵥ v) + coordsExcept i (Q *ᵥ w) := by
  ext j
  simp [coordsExcept, Matrix.mulVec_add]

theorem norm_coordsExcept_mulVec_le {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) (a : Vec d) :
    ‖coordsExcept i (Q *ᵥ a)‖ ≤ Real.sqrt d * ‖a‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  exact abs_mulVec_apply_le_of_mem_orthogonalGroup hQ a j.1

theorem lipschitzWith_add_le {E : Type*} [NormedAddCommGroup E] {L : ℝ≥0} {γ : E → ℝ}
    (hγ : LipschitzWith L γ) (a b : E) : γ (a + b) ≤ γ a + L * ‖b‖ := by
  have := hγ.dist_le_mul (a + b) a
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at this
  linarith [le_abs_self (γ (a + b) - γ a)]

/-! ## The region, the cone and the distance to the complement -/

/-- The open region above the graph of `γ` in the orthogonal coordinates `Q`, `i`. -/
def chartRegion (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) : Set (Vec d) :=
  {w | γ (coordsExcept i (Q *ᵥ w)) < (Q *ᵥ w) i}

/-- The distance from `w` to the complement of the region above the graph. -/
def chartDist (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (w : Vec d) : ℝ :=
  Metric.infDist w (chartRegion Q i γ)ᶜ

/-- The cone `{v : L ‖coordsExcept i (Q v)‖ < (Q v) i}`. -/
def chartCone (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) : Set (Vec d) :=
  {v | (L : ℝ) * ‖coordsExcept i (Q *ᵥ v)‖ < (Q *ᵥ v) i}

/-- The vertical direction `Qᵀ e_i`. -/
def chartDirection (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : Vec d :=
  Qᵀ *ᵥ Pi.single i 1

/-- The constant `M = √d (1 + L) + 1` of the gain `D (w + τ Qᵀ e_i) ≥ D w + τ / M`. -/
def chartSlope (d : ℕ) (L : ℝ≥0) : ℝ :=
  Real.sqrt d * (1 + L) + 1

/-- The point `Qᵀ (w', s)` of the vertical line over `w'`. -/
def chartPoint (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (w' : {k : Fin d // k ≠ i} → ℝ)
    (s : ℝ) : Vec d :=
  Qᵀ *ᵥ insCoord i w' s

section Chart

variable {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
  {L : ℝ≥0}

theorem one_le_chartSlope : 1 ≤ chartSlope d L := by
  have : 0 ≤ Real.sqrt d * (1 + (L : ℝ)) := by positivity
  unfold chartSlope
  linarith

theorem chartSlope_pos : 0 < chartSlope d L := lt_of_lt_of_le one_pos one_le_chartSlope

theorem mulVec_chartDirection (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    Q *ᵥ chartDirection Q i = Pi.single i 1 :=
  mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ _

theorem mulVec_chartPoint (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (w' : {k : Fin d // k ≠ i} → ℝ) (s : ℝ) : Q *ᵥ chartPoint Q i w' s = insCoord i w' s :=
  mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ _

theorem chartPoint_add_smul (w' : {k : Fin d // k ≠ i} → ℝ) (s τ : ℝ) :
    chartPoint Q i w' (s + τ) = chartPoint Q i w' s + τ • chartDirection Q i := by
  simp [chartPoint, chartDirection, insCoord_add_smul, Matrix.mulVec_add, Matrix.mulVec_smul]

theorem chartPoint_eq_add_smul (w' : {k : Fin d // k ≠ i} → ℝ) (s : ℝ) :
    chartPoint Q i w' s = chartPoint Q i w' 0 + s • chartDirection Q i := by
  have := chartPoint_add_smul (Q := Q) w' 0 s
  rwa [zero_add] at this

theorem continuous_chartPoint (w' : {k : Fin d // k ≠ i} → ℝ) :
    Continuous fun s : ℝ => chartPoint Q i w' s := by
  have : (fun s : ℝ => chartPoint Q i w' s) =
      fun s : ℝ => chartPoint Q i w' 0 + s • chartDirection Q i :=
    funext (chartPoint_eq_add_smul w')
  rw [this]
  exact continuous_const.add (continuous_id.smul continuous_const)

theorem chartPoint_coordsExcept (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (w : Vec d) :
    chartPoint Q i (coordsExcept i (Q *ᵥ w)) ((Q *ᵥ w) i) = w := by
  rw [chartPoint, insCoord_coordsExcept, transpose_mulVec_mulVec_of_mem_orthogonalGroup hQ]

theorem isOpen_chartRegion (hγ : Continuous γ) : IsOpen (chartRegion Q i γ) := by
  have hQc : Continuous fun y : Vec d => Q *ᵥ y := continuous_const.matrix_mulVec continuous_id
  exact isOpen_lt (hγ.comp ((continuous_coordsExcept i).comp hQc)) ((continuous_apply i).comp hQc)

theorem chartPoint_mem_chartRegion_iff (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (w' : {k : Fin d // k ≠ i} → ℝ) (s : ℝ) :
    chartPoint Q i w' s ∈ chartRegion Q i γ ↔ γ w' < s := by
  simp only [chartRegion, mem_ofPred_eq, mulVec_chartPoint hQ, coordsExcept_insCoord,
    insCoord_self]

theorem nonempty_compl_chartRegion (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    (chartRegion Q i γ)ᶜ.Nonempty :=
  ⟨chartPoint Q i 0 (γ 0), by
    rw [mem_compl_iff, chartPoint_mem_chartRegion_iff hQ]
    exact lt_irrefl _⟩

theorem continuous_chartDist : Continuous (chartDist Q i γ) :=
  Metric.continuous_infDist_pt _

theorem chartDist_pos_iff (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hγ : Continuous γ)
    {w : Vec d} : 0 < chartDist Q i γ w ↔ w ∈ chartRegion Q i γ := by
  have := (isOpen_chartRegion (Q := Q) hγ).isClosed_compl.notMem_iff_infDist_pos
    (nonempty_compl_chartRegion hQ) (x := w)
  rw [mem_compl_iff, not_not] at this
  exact this.symm

/-! ## The cone lemma -/

/-- **Cone lemma, first half.** `Ω + K ⊆ Ω`. -/
theorem add_mem_chartRegion_of_mem_chartCone (hγ : LipschitzWith L γ) {w v : Vec d}
    (hw : w ∈ chartRegion Q i γ) (hv : v ∈ chartCone Q i L) : w + v ∈ chartRegion Q i γ := by
  have h1 := lipschitzWith_add_le hγ (coordsExcept i (Q *ᵥ w)) (coordsExcept i (Q *ᵥ v))
  have h2 : (Q *ᵥ (w + v)) i = (Q *ᵥ w) i + (Q *ᵥ v) i := by simp [Matrix.mulVec_add]
  have hw' : γ (coordsExcept i (Q *ᵥ w)) < (Q *ᵥ w) i := hw
  have hv' : (L : ℝ) * ‖coordsExcept i (Q *ᵥ v)‖ < (Q *ᵥ v) i := hv
  show γ (coordsExcept i (Q *ᵥ (w + v))) < (Q *ᵥ (w + v)) i
  rw [coordsExcept_mulVec_add, h2]
  linarith

/-- **Cone lemma, second half.** `D (w + v) ≥ D w` for `v ∈ K`. -/
theorem chartDist_le_chartDist_add (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) {v : Vec d} (hv : v ∈ chartCone Q i L) (w : Vec d) :
    chartDist Q i γ w ≤ chartDist Q i γ (w + v) := by
  refine (Metric.le_infDist (nonempty_compl_chartRegion hQ)).2 fun u hu => ?_
  have hu' : u - v ∈ (chartRegion Q i γ)ᶜ := fun h =>
    hu (by simpa using add_mem_chartRegion_of_mem_chartCone hγ h hv)
  calc chartDist Q i γ w ≤ dist w (u - v) := Metric.infDist_le_dist_of_mem hu'
    _ = dist (w + v) u := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel

/-- **Cone lemma, quantitative form.** For `w ∈ Ω` and `τ ≥ 0`,
`D (w + τ Qᵀ e_i) ≥ D w + τ / M`, with `M = √d (1 + L) + 1`. -/
theorem chartDist_add_smul_chartDirection_ge (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) {w : Vec d} (hw : w ∈ chartRegion Q i γ) {τ : ℝ} (hτ : 0 ≤ τ) :
    chartDist Q i γ w + τ / chartSlope d L ≤ chartDist Q i γ (w + τ • chartDirection Q i) := by
  rcases hτ.eq_or_lt with rfl | hτ
  · simp
  have hM1 : 1 ≤ chartSlope d L := one_le_chartSlope
  have hMpos : 0 < chartSlope d L := chartSlope_pos
  have hDpos : 0 < chartDist Q i γ w := (chartDist_pos_iff hQ hγ.continuous).2 hw
  have hspos : 0 < τ / chartSlope d L := div_pos hτ hMpos
  have hsd : (chartSlope d L - 1) * (τ / chartSlope d L) < τ := by
    have : (chartSlope d L - 1) * (τ / chartSlope d L) = τ - τ / chartSlope d L := by
      field_simp
    linarith
  have hMdef : Real.sqrt d * (1 + (L : ℝ)) = chartSlope d L - 1 := by
    unfold chartSlope
    ring
  generalize hDdef : chartDist Q i γ w = D at hDpos ⊢
  generalize hsdef : τ / chartSlope d L = s at hspos hsd ⊢
  have key : ∀ u ∈ (chartRegion Q i γ)ᶜ,
      D + s ≤ dist (w + τ • chartDirection Q i) u := by
    intro u hu
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨a, ha⟩ : ∃ a : Vec d, a = w + τ • chartDirection Q i - u := ⟨_, rfl⟩
    have hnorm : ‖a‖ < D + s := by rw [ha, ← dist_eq_norm]; exact hcon
    have hDs : 0 < D + s := by linarith
    have hsum : D / (D + s) + s / (D + s) = 1 := by field_simp
    have hn1 : ‖(D / (D + s)) • a‖ < D := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc D / (D + s) * ‖a‖ < D / (D + s) * (D + s) :=
            mul_lt_mul_of_pos_left hnorm (by positivity)
        _ = D := div_mul_cancel₀ _ hDs.ne'
    have hn2 : ‖(s / (D + s)) • a‖ ≤ s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc s / (D + s) * ‖a‖ ≤ s / (D + s) * (D + s) :=
            mul_le_mul_of_nonneg_left hnorm.le (by positivity)
        _ = s := div_mul_cancel₀ _ hDs.ne'
    have h1 : w - (D / (D + s)) • a ∈ chartRegion Q i γ := by
      by_contra hnot
      have := Metric.infDist_le_dist_of_mem (x := w) (show _ ∈ (chartRegion Q i γ)ᶜ from hnot)
      rw [dist_eq_norm, sub_sub_cancel] at this
      have hDw : chartDist Q i γ w = D := hDdef
      unfold chartDist at hDw
      linarith
    have h2 : τ • chartDirection Q i - (s / (D + s)) • a ∈ chartCone Q i L := by
      set a2 : Vec d := (s / (D + s)) • a with ha2
      have hQv : Q *ᵥ (τ • chartDirection Q i - a2) = τ • Pi.single i 1 - Q *ᵥ a2 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, mulVec_chartDirection hQ]
      have hcoord : coordsExcept i (Q *ᵥ (τ • chartDirection Q i - a2)) =
          - coordsExcept i (Q *ᵥ a2) := by
        rw [hQv]
        ext j
        simp [coordsExcept, j.2]
      have hnc : ‖coordsExcept i (Q *ᵥ (τ • chartDirection Q i - a2))‖ ≤ Real.sqrt d * s := by
        rw [hcoord, norm_neg]
        exact (norm_coordsExcept_mulVec_le hQ i a2).trans
          (mul_le_mul_of_nonneg_left hn2 (Real.sqrt_nonneg _))
      have hi : (Q *ᵥ (τ • chartDirection Q i - a2)) i ≥ τ - Real.sqrt d * s := by
        rw [hQv]
        have := (abs_le.1 ((abs_mulVec_apply_le_of_mem_orthogonalGroup hQ a2 i).trans
          (mul_le_mul_of_nonneg_left hn2 (Real.sqrt_nonneg d)))).2
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        linarith
      show (L : ℝ) * ‖coordsExcept i (Q *ᵥ (τ • chartDirection Q i - a2))‖ <
        (Q *ᵥ (τ • chartDirection Q i - a2)) i
      have hL0 : (0 : ℝ) ≤ L := L.2
      have h3 : (L : ℝ) * ‖coordsExcept i (Q *ᵥ (τ • chartDirection Q i - a2))‖ ≤
          L * (Real.sqrt d * s) := mul_le_mul_of_nonneg_left hnc hL0
      have h4 : (L : ℝ) * (Real.sqrt d * s) + Real.sqrt d * s =
          (Real.sqrt d * (1 + L)) * s := by ring
      rw [hMdef] at h4
      linarith
    have hu_eq : u = (w - (D / (D + s)) • a) + (τ • chartDirection Q i - (s / (D + s)) • a) := by
      have hsplit : (D / (D + s)) • a + (s / (D + s)) • a = a := by
        rw [← add_smul, hsum, one_smul]
      have : u = w + τ • chartDirection Q i - a := by rw [ha]; abel
      calc u = w + τ • chartDirection Q i - a := this
        _ = w + τ • chartDirection Q i - ((D / (D + s)) • a + (s / (D + s)) • a) := by
          rw [hsplit]
        _ = _ := by abel
    exact hu (hu_eq ▸ add_mem_chartRegion_of_mem_chartCone hγ h1 h2)
  exact (Metric.le_infDist (nonempty_compl_chartRegion hQ)).2 key

/-- The gain along the vertical line over `w'`, above the graph. -/
theorem chartDist_chartPoint_add_ge (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) {w' : {k : Fin d // k ≠ i} → ℝ} {s : ℝ} (hs : γ w' < s) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    chartDist Q i γ (chartPoint Q i w' s) + τ / chartSlope d L ≤
      chartDist Q i γ (chartPoint Q i w' (s + τ)) := by
  rw [chartPoint_add_smul]
  exact chartDist_add_smul_chartDirection_ge hQ hγ
    ((chartPoint_mem_chartRegion_iff hQ w' s).2 hs) hτ

/-! ## The graphs of the parallel sets -/

/-- The set `{s : t < D (Qᵀ (w', s))}` of heights over `w'` at distance `> t`. -/
def chartLevelSet (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (t : ℝ) (w' : {k : Fin d // k ≠ i} → ℝ) : Set ℝ :=
  {s | t < chartDist Q i γ (chartPoint Q i w' s)}

/-- The graph function `γ_t w' = sInf {s : t < D (Qᵀ (w', s))}` of the parallel set `{t < D}`. -/
def chartLevel (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (t : ℝ) (w' : {k : Fin d // k ≠ i} → ℝ) : ℝ :=
  sInf (chartLevelSet Q i γ t w')

variable {t : ℝ} {w' : {k : Fin d // k ≠ i} → ℝ}

theorem lt_of_mem_chartLevelSet (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ chartLevelSet Q i γ t w') :
    γ w' < s :=
  (chartPoint_mem_chartRegion_iff hQ w' s).1
    ((chartDist_pos_iff hQ hγ.continuous).1 (lt_of_le_of_lt ht hs))

theorem chartLevelSet_upward (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) (ht : 0 ≤ t) {s s' : ℝ} (hs : s ∈ chartLevelSet Q i γ t w')
    (hss' : s ≤ s') : s' ∈ chartLevelSet Q i γ t w' := by
  have h := chartDist_chartPoint_add_ge hQ hγ (lt_of_mem_chartLevelSet hQ hγ ht hs)
    (sub_nonneg.2 hss')
  rw [add_sub_cancel] at h
  have : 0 ≤ (s' - s) / chartSlope d L := div_nonneg (sub_nonneg.2 hss') chartSlope_pos.le
  exact lt_of_lt_of_le (by linarith [hs.out]) h

theorem chartLevelSet_nonempty (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) (ht : 0 ≤ t) : (chartLevelSet Q i γ t w').Nonempty := by
  have h0 : γ w' < γ w' + 1 := by linarith
  have hpos : 0 < chartDist Q i γ (chartPoint Q i w' (γ w' + 1)) :=
    (chartDist_pos_iff hQ hγ.continuous).2 ((chartPoint_mem_chartRegion_iff hQ w' _).2 h0)
  have h := chartDist_chartPoint_add_ge hQ hγ h0 (τ := chartSlope d L * (t + 1))
    (mul_nonneg chartSlope_pos.le (by linarith))
  rw [mul_div_cancel_left₀ _ chartSlope_pos.ne'] at h
  exact ⟨_, show t < _ by linarith⟩

theorem isOpen_chartLevelSet : IsOpen (chartLevelSet Q i γ t w') :=
  isOpen_lt continuous_const (continuous_chartDist.comp (continuous_chartPoint w'))

theorem bddBelow_chartLevelSet (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) (ht : 0 ≤ t) : BddBelow (chartLevelSet Q i γ t w') :=
  ⟨γ w', fun _ hs => (lt_of_mem_chartLevelSet hQ hγ ht hs).le⟩

/-- `{s : t < D (Qᵀ (w', s))}` is the open half line above `γ_t w'`. -/
theorem mem_chartLevelSet_iff (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) (ht : 0 ≤ t) {s : ℝ} :
    s ∈ chartLevelSet Q i γ t w' ↔ chartLevel Q i γ t w' < s := by
  constructor
  · intro hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_chartLevelSet s hs
    have hmem : s - ε / 2 ∈ chartLevelSet Q i γ t w' :=
      hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)
    exact lt_of_le_of_lt (csInf_le (bddBelow_chartLevelSet hQ hγ ht) hmem) (by linarith)
  · intro hs
    obtain ⟨s', hs', hlt⟩ := exists_lt_of_csInf_lt (chartLevelSet_nonempty hQ hγ ht) hs
    exact chartLevelSet_upward hQ hγ ht hs' hlt.le

theorem chartDist_chartPoint_chartLevel (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) (ht : 0 ≤ t) :
    chartDist Q i γ (chartPoint Q i w' (chartLevel Q i γ t w')) = t := by
  refine le_antisymm ?_ ?_
  · by_contra hcon
    rw [not_le] at hcon
    have := (mem_chartLevelSet_iff hQ hγ ht (w' := w')).1 (show chartLevel Q i γ t w' ∈ _ from hcon)
    exact lt_irrefl _ this
  · have htend : Tendsto (fun s : ℝ => chartDist Q i γ (chartPoint Q i w' s))
        (𝓝[>] (chartLevel Q i γ t w')) (𝓝 (chartDist Q i γ
          (chartPoint Q i w' (chartLevel Q i γ t w')))) :=
      ((continuous_chartDist.comp (continuous_chartPoint w')).tendsto _).mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((mem_chartLevelSet_iff hQ hγ ht (w' := w')).2 hs).le

theorem chartLevel_zero (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hγ : LipschitzWith L γ) :
    chartLevel Q i γ 0 w' = γ w' := by
  have : chartLevelSet Q i γ 0 w' = Ioi (γ w') := by
    ext s
    simp only [chartLevelSet, mem_ofPred_eq, mem_Ioi]
    rw [chartDist_pos_iff hQ hγ.continuous, chartPoint_mem_chartRegion_iff hQ]
  rw [chartLevel, this, csInf_Ioi]

/-- `γ ≤ γ_t`. -/
theorem le_chartLevel (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hγ : LipschitzWith L γ)
    (ht : 0 ≤ t) : γ w' ≤ chartLevel Q i γ t w' :=
  le_csInf (chartLevelSet_nonempty hQ hγ ht) fun _ hs => (lt_of_mem_chartLevelSet hQ hγ ht hs).le

/-- `t ↦ γ_t w'` is monotone. -/
theorem chartLevel_mono (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hγ : LipschitzWith L γ)
    {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') :
    chartLevel Q i γ t w' ≤ chartLevel Q i γ t' w' :=
  csInf_le_csInf (bddBelow_chartLevelSet hQ hγ ht) (chartLevelSet_nonempty hQ hγ (ht.trans htt'))
    fun _ hs => lt_of_le_of_lt htt' hs

/-- `t ↦ γ_t w'` has slope at most `M`. -/
theorem chartLevel_le_add (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hγ : LipschitzWith L γ)
    {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') :
    chartLevel Q i γ t' w' ≤ chartLevel Q i γ t w' + chartSlope d L * (t' - t) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  have hs : chartLevel Q i γ t w' < chartLevel Q i γ t w' + ε / 2 := by linarith
  have hmem := (mem_chartLevelSet_iff hQ hγ ht (w' := w')).2 hs
  have hg := chartDist_chartPoint_add_ge hQ hγ (lt_of_mem_chartLevelSet hQ hγ ht hmem)
    (τ := chartSlope d L * (t' - t)) (mul_nonneg chartSlope_pos.le (sub_nonneg.2 htt'))
  rw [mul_div_cancel_left₀ _ chartSlope_pos.ne'] at hg
  have : chartLevel Q i γ t' w' < chartLevel Q i γ t w' + ε / 2 + chartSlope d L * (t' - t) :=
    (mem_chartLevelSet_iff hQ hγ (ht.trans htt') (w' := w')).1
      (show t' < _ by have := hmem.out; linarith)
  linarith

/-- `γ_t ≤ γ + M t`. -/
theorem chartLevel_le (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hγ : LipschitzWith L γ)
    (ht : 0 ≤ t) : chartLevel Q i γ t w' ≤ γ w' + chartSlope d L * t := by
  have := chartLevel_le_add (w' := w') hQ hγ (le_refl (0 : ℝ)) ht
  rw [chartLevel_zero hQ hγ, sub_zero] at this
  exact this

theorem monotoneOn_chartLevel (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) :
    MonotoneOn (fun t : ℝ => chartLevel Q i γ t w') (Ici 0) :=
  fun _ ht _ _ htt' => chartLevel_mono hQ hγ ht htt'

/-- `t ↦ γ_t w'` is `M`-Lipschitz on `[0, ∞)`. -/
theorem lipschitzOnWith_chartLevel_param (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) :
    LipschitzOnWith (Real.toNNReal (chartSlope d L)) (fun t : ℝ => chartLevel Q i γ t w')
      (Ici 0) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Real.coe_toNNReal _ chartSlope_pos.le, Real.dist_eq, Real.dist_eq]
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → |chartLevel Q i γ x w' - chartLevel Q i γ y w'| ≤
      chartSlope d L * |x - y| := by
    intro x y hx hxy
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (chartLevel_mono hQ hγ hx hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith [chartLevel_le_add (w' := w') hQ hγ hx hxy]
  rcases le_total x y with h | h
  · exact key x y hx h
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact key y x hy h

/-- **`γ_t` is `L`-Lipschitz**, with the constant of `γ`. -/
theorem lipschitzWith_chartLevel (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) (ht : 0 ≤ t) : LipschitzWith L (chartLevel Q i γ t) := by
  have key : ∀ x y : {k : Fin d // k ≠ i} → ℝ,
      chartLevel Q i γ t y ≤ chartLevel Q i γ t x + L * dist y x := by
    intro x y
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    set s : ℝ := chartLevel Q i γ t x + ε / 2 with hs
    have hsmem : s ∈ chartLevelSet Q i γ t x :=
      (mem_chartLevelSet_iff hQ hγ ht).2 (by rw [hs]; linarith)
    set s' : ℝ := s + (L * dist y x + ε / 2) with hs'
    set v : Vec d := chartPoint Q i y s' - chartPoint Q i x s with hv
    have hQv : Q *ᵥ v = insCoord i y s' - insCoord i x s := by
      rw [hv, Matrix.mulVec_sub, mulVec_chartPoint hQ, mulVec_chartPoint hQ]
    have hvc : coordsExcept i (Q *ᵥ v) = y - x := by
      rw [hQv]
      ext j
      simp [coordsExcept, insCoord, j.2]
    have hvi : (Q *ᵥ v) i = L * dist y x + ε / 2 := by
      rw [hQv]
      simp [hs']
    have hvK : v ∈ chartCone Q i L := by
      show (L : ℝ) * ‖coordsExcept i (Q *ᵥ v)‖ < (Q *ᵥ v) i
      rw [hvc, hvi, ← dist_eq_norm]
      linarith
    have hP : chartPoint Q i y s' = chartPoint Q i x s + v := by rw [hv]; abel
    have hdist := chartDist_le_chartDist_add hQ hγ hvK (chartPoint Q i x s)
    have hs'mem : s' ∈ chartLevelSet Q i γ t y := by
      show t < chartDist Q i γ (chartPoint Q i y s')
      rw [hP]
      exact lt_of_lt_of_le hsmem hdist
    have := (mem_chartLevelSet_iff hQ hγ ht).1 hs'mem
    rw [hs', hs] at this
    linarith
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [key y x]
  · have := key x y
    rw [dist_comm y x] at this
    linarith

/-- **The parallel set is the region above the graph of `γ_t`.** For `t ≥ 0`,
`{t < D} = {w : γ_t (coordsExcept i (Q w)) < (Q w) i}`. -/
theorem lt_chartDist_iff (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hγ : LipschitzWith L γ)
    (ht : 0 ≤ t) (w : Vec d) :
    t < chartDist Q i γ w ↔ chartLevel Q i γ t (coordsExcept i (Q *ᵥ w)) < (Q *ᵥ w) i := by
  rw [← mem_chartLevelSet_iff hQ hγ ht]
  show t < chartDist Q i γ w ↔ t < chartDist Q i γ (chartPoint Q i (coordsExcept i (Q *ᵥ w))
    ((Q *ᵥ w) i))
  rw [chartPoint_coordsExcept hQ]

/-- **The level set is the frontier of the parallel set.** For `t > 0`,
`frontier {t < D} = {D = t}`. -/
theorem frontier_lt_chartDist (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) (ht : 0 < t) :
    frontier {w | t < chartDist Q i γ w} = {w | chartDist Q i γ w = t} := by
  have hopen : IsOpen {w | t < chartDist Q i γ w} := isOpen_lt continuous_const continuous_chartDist
  rw [hopen.frontier_eq]
  ext w
  simp only [Set.mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨hcl, hnot⟩
    have hle : t ≤ chartDist Q i γ w :=
      closure_minimal (fun x hx => (le_of_lt hx : t ≤ chartDist Q i γ x))
        (isClosed_le continuous_const continuous_chartDist) hcl
    exact le_antisymm (not_lt.1 hnot) hle
  · intro hw
    refine ⟨?_, by rw [hw]; exact lt_irrefl _⟩
    have hwΩ : w ∈ chartRegion Q i γ :=
      (chartDist_pos_iff hQ hγ.continuous).1 (by rw [hw]; exact ht)
    have hf : Continuous fun τ : ℝ => w + τ • chartDirection Q i :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Tendsto (fun τ : ℝ => w + τ • chartDirection Q i) (𝓝[>] 0) (𝓝 w) := by
      have := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have h1 := chartDist_add_smul_chartDirection_ge hQ hγ hwΩ (le_of_lt (show (0 : ℝ) < τ from hτ))
    have h2 : 0 < τ / chartSlope d L := div_pos hτ chartSlope_pos
    show t < _
    linarith

end Chart

/-! ## Localization -/

/-- **Localization of the distance.** If `Uᶜ` and `Ωᶜ` agree on the ball `B_ρ(x₀)`, then for `y` in
the core `B_{ρ/4}(x₀)` with `dist(y, Uᶜ) < ρ/4` one has `dist(y, Uᶜ) = dist(y, Ωᶜ)`. -/
theorem infDist_compl_eq_of_inter_ball_eq {U Ω : Set (Vec d)} {x₀ y : Vec d} {ρ : ℝ}
    (hΩ : Ωᶜ.Nonempty) (hU : Uᶜ.Nonempty) (h : U ∩ Metric.ball x₀ ρ = Ω ∩ Metric.ball x₀ ρ)
    (hy : y ∈ Metric.ball x₀ (ρ / 4)) (hd : infDist y Uᶜ < ρ / 4) :
    infDist y Uᶜ = infDist y Ωᶜ := by
  have hiff : ∀ u, dist y u < ρ / 4 → (u ∈ Uᶜ ↔ u ∈ Ωᶜ) := by
    intro u hu
    have hub : u ∈ Metric.ball x₀ ρ := by
      rw [mem_ball] at hy ⊢
      have := dist_triangle u y x₀
      rw [dist_comm u y] at this
      linarith [dist_nonneg (x := y) (y := x₀)]
    have := Set.ext_iff.1 h u
    simp only [mem_inter_iff, hub, and_true] at this
    simp only [mem_compl_iff, this]
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hΩ).2 fun u hu => ?_
    by_cases hlt : dist y u < ρ / 4
    · exact Metric.infDist_le_dist_of_mem ((hiff u hlt).2 hu)
    · exact (lt_of_lt_of_le hd (not_lt.1 hlt)).le
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hlt : infDist y Uᶜ < min (infDist y Uᶜ + ε) (ρ / 4) := lt_min (by linarith) hd
    obtain ⟨u, hu, hyu⟩ := (infDist_lt_iff hU).1 hlt
    have h1 : infDist y Ωᶜ ≤ dist y u :=
      Metric.infDist_le_dist_of_mem ((hiff u (lt_of_lt_of_le hyu (min_le_right _ _))).1 hu)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hyu (min_le_left _ _))

section Localization

variable {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
  {L : ℝ≥0} {U : Set (Vec d)} {x₀ y : Vec d} {ρ : ℝ}

/-- **Localization (inside).** If `U` agrees with the region above the graph on the ball `B_ρ(x₀)`,
then for `y ∈ B_{ρ/4}(x₀)` with `dist(y, Uᶜ) < ρ/4` one has `dist(y, Uᶜ) = D y`. (`Uᶜ` is assumed
nonempty: for `U = ℝ^d` the distance to `Uᶜ` is the junk value `0`.) -/
theorem infDist_compl_eq_chartDist (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hU : Uᶜ.Nonempty) (h : U ∩ Metric.ball x₀ ρ = chartRegion Q i γ ∩ Metric.ball x₀ ρ)
    (hy : y ∈ Metric.ball x₀ (ρ / 4)) (hd : infDist y Uᶜ < ρ / 4) :
    infDist y Uᶜ = chartDist Q i γ y :=
  infDist_compl_eq_of_inter_ball_eq (nonempty_compl_chartRegion hQ) hU h hy hd

/-! ### The reflected chart on the outside -/

variable (i) in
/-- The diagonal matrix with `-1` at `i` and `1` elsewhere. -/
def reflectCoord : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal (Function.update (1 : Fin d → ℝ) i (-1))

theorem reflectCoord_mulVec_apply (i : Fin d) (v : Vec d) (k : Fin d) :
    (reflectCoord i *ᵥ v) k = if k = i then -v k else v k := by
  rw [reflectCoord, Matrix.mulVec_diagonal]
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

theorem reflectCoord_mem_orthogonalGroup (i : Fin d) :
    reflectCoord i ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, reflectCoord, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

theorem reflectCoord_mul_mem_orthogonalGroup (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    reflectCoord i * Q ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  Submonoid.mul_mem _ (reflectCoord_mem_orthogonalGroup i) hQ

/-- The region of the reflected chart `Q' = diag(…, -1, …) Q`, `γ' = -γ` is the region below the
graph of `γ`. -/
theorem mem_chartRegion_reflect_iff (w : Vec d) :
    w ∈ chartRegion (reflectCoord i * Q) i (fun w' => -γ w') ↔
      (Q *ᵥ w) i < γ (coordsExcept i (Q *ᵥ w)) := by
  have h1 : coordsExcept i ((reflectCoord i * Q) *ᵥ w) = coordsExcept i (Q *ᵥ w) := by
    rw [← Matrix.mulVec_mulVec]
    ext j
    simp [coordsExcept, reflectCoord_mulVec_apply, j.2]
  have h2 : ((reflectCoord i * Q) *ᵥ w) i = -(Q *ᵥ w) i := by
    rw [← Matrix.mulVec_mulVec, reflectCoord_mulVec_apply]
    simp
  show -γ (coordsExcept i ((reflectCoord i * Q) *ᵥ w)) < ((reflectCoord i * Q) *ᵥ w) i ↔ _
  rw [h1, h2]
  constructor <;> intro h <;> linarith

/-- A point of the ball on or above the graph is in the closure of the region above the graph. -/
theorem mem_closure_of_le_of_mem_ball (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (h : U ∩ Metric.ball x₀ ρ = chartRegion Q i γ ∩ Metric.ball x₀ ρ) {w : Vec d} (hb : w ∈ Metric.ball x₀ ρ)
    (hw : γ (coordsExcept i (Q *ᵥ w)) ≤ (Q *ᵥ w) i) : w ∈ closure U := by
  have hf : Continuous fun τ : ℝ => w + τ • chartDirection Q i :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Tendsto (fun τ : ℝ => w + τ • chartDirection Q i) (𝓝[>] 0) (𝓝 w) := by
    have := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  refine mem_closure_of_tendsto htend ?_
  have hball : ∀ᶠ τ in 𝓝[>] (0 : ℝ), w + τ • chartDirection Q i ∈ Metric.ball x₀ ρ :=
    htend.eventually (isOpen_ball.mem_nhds hb)
  filter_upwards [hball, self_mem_nhdsWithin] with τ hτb hτ
  have hτ0 : (0 : ℝ) < τ := hτ
  have hmem : w + τ • chartDirection Q i ∈ chartRegion Q i γ := by
    show γ (coordsExcept i (Q *ᵥ (w + τ • chartDirection Q i))) <
      (Q *ᵥ (w + τ • chartDirection Q i)) i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_chartDirection hQ]
    have : coordsExcept i (Q *ᵥ w + τ • (Pi.single i 1 : Vec d)) = coordsExcept i (Q *ᵥ w) := by
      ext j
      simp [coordsExcept, j.2]
    rw [this]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    linarith
  have : w + τ • chartDirection Q i ∈ U ∩ Metric.ball x₀ ρ := by
    rw [h]
    exact ⟨hmem, hτb⟩
  exact this.1

/-- **The outside of `U` on the ball is the region of the reflected chart.** If `U` agrees with
`Ω` on `B_ρ(x₀)`, then `(closure U)ᶜ` agrees with the region of the reflected chart
`Q' = diag(…, -1, …) Q`, `γ' = -γ` on `B_ρ(x₀)`. -/
theorem compl_closure_inter_ball_eq (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : Continuous γ) (h : U ∩ Metric.ball x₀ ρ = chartRegion Q i γ ∩ Metric.ball x₀ ρ) :
    (closure U)ᶜ ∩ Metric.ball x₀ ρ =
      chartRegion (reflectCoord i * Q) i (fun w' => -γ w') ∩ Metric.ball x₀ ρ := by
  ext w
  constructor
  · rintro ⟨hcl, hb⟩
    refine ⟨(mem_chartRegion_reflect_iff w).2 ?_, hb⟩
    by_contra hnot
    exact hcl (mem_closure_of_le_of_mem_ball hQ h hb (not_lt.1 hnot))
  · rintro ⟨hR, hb⟩
    refine ⟨fun hcl => ?_, hb⟩
    have hRo : IsOpen (chartRegion (reflectCoord i * Q) i (fun w' => -γ w')) :=
      isOpen_chartRegion hγ.neg
    obtain ⟨u, hu, huU⟩ := mem_closure_iff.1 hcl _ (hRo.inter isOpen_ball) ⟨hR, hb⟩
    have huΩ : u ∈ chartRegion Q i γ ∩ Metric.ball x₀ ρ := by
      rw [← h]
      exact ⟨huU, hu.2⟩
    have h1 := (mem_chartRegion_reflect_iff u).1 hu.1
    have h2 : γ (coordsExcept i (Q *ᵥ u)) < (Q *ᵥ u) i := huΩ.1
    linarith

/-- **Localization (outside).** If `U` agrees with the region above the graph on the ball
`B_ρ(x₀)`, then for `y ∈ B_{ρ/4}(x₀)` with `dist(y, Ū) < ρ/4` one has `dist(y, Ū) = D' y` for the
reflected chart `Q' = diag(…, -1, …) Q`, `γ' = -γ`. (`U` is assumed nonempty, for the same reason as
in `infDist_compl_eq_chartDist`.) -/
theorem infDist_closure_eq_chartDist_reflect (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : Continuous γ) (hU : U.Nonempty) (h : U ∩ Metric.ball x₀ ρ = chartRegion Q i γ ∩ Metric.ball x₀ ρ)
    (hy : y ∈ Metric.ball x₀ (ρ / 4)) (hd : infDist y (closure U) < ρ / 4) :
    infDist y (closure U) = chartDist (reflectCoord i * Q) i (fun w' => -γ w') y := by
  have hU' : ((closure U)ᶜ)ᶜ.Nonempty := by
    rw [compl_compl]
    exact hU.mono subset_closure
  rw [← compl_compl (closure U)] at hd ⊢
  exact infDist_compl_eq_chartDist (reflectCoord_mul_mem_orthogonalGroup hQ) hU'
    (compl_closure_inter_ball_eq hQ hγ h) hy hd

end Localization

end QSH
