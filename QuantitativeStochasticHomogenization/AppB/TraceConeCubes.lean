import QuantitativeStochasticHomogenization.AppB.TraceUpperDensity

/-!
# Cubes in the cones of the Lipschitz charts

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources (no deviation row): averages over cubes in the cones of the Lipschitz charts.

For a chart `(B_ρ(x₀), Q, i, γ)` of an open set `U` (`U ∩ B_ρ(x₀)` is the region above the graph of
the `L`-Lipschitz `γ` in the coordinates `Q y`), a boundary point `y` and a height `t`, the cone
cube `coneCube Q i L y t` is the cube of side `κ t`, `κ = 1/(4(d + 1)(1 + L))` (`coneRatio`),
centred at `y + t Qᵀ e_i` (`coneCubeCenter`, `Qᵀ e_i` the inner direction of the chart).

* `cube_coneCubeCenter_subset`: a cube of side `R` centred at `y + t Qᵀ e_i` lies in `U` if
  `d (1 + L) R < t` and it lies in the chart ball;
* `coneCube_double_subset`, `coneCube_subset`: for `y ∈ ∂U ∩ B_{ρ/4}(x₀)` and `0 < t ≤ ρ/4`, the
  cone cube and its double lie in `U`;
* `le_infDist_frontier_of_mem_coneCube`: points of the cone cube are at distance `≥ κ t / 2` from
  `∂U`;
* `coneCube_subset_cube`: the cone cube lies in `cube y (4t)`;
* `exists_coneChartData`: a bounded Lipschitz domain has finitely many chart balls with one
  constant `L` and a radius `r₀ > 0` such that for every `z ∈ ∂U` the ball `B_{4 r₀}(z)` lies in
  the quarter `B_{ρ_j/4}(x_j)` of one chart ball, with `8 r₀ ≤ ρ_j`: pairs of boundary points at
  distance `< r₀` lie in one chart, and cone cubes of height `t ≤ 2 r₀` are available there.

Distances and balls are those of the supremum norm of `Vec d`, as in the chart data of
`AppB/TraceStatements.lean`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The inner direction `Qᵀ e_i` of the chart `(Q, i)`. -/
def coneDirection (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) : Vec d :=
  Qᵀ *ᵥ Pi.single i 1

/-- The centre `y + t Qᵀ e_i` of the cone cube at height `t` above `y`. -/
def coneCubeCenter (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (y : Vec d) (t : ℝ) : Vec d :=
  y + t • coneDirection Q i

/-- The side ratio `κ = 1/(4(d + 1)(1 + L))` of the cone cubes. -/
def coneRatio (d : ℕ) (L : ℝ≥0) : ℝ := 1 / (4 * ((d : ℝ) + 1) * (1 + (L : ℝ)))

/-- The cone cube `Q_t⁺(y)`: the cube of side `κ t` centred at `y + t Qᵀ e_i`. -/
def coneCube (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) (y : Vec d) (t : ℝ) :
    Set (Vec d) :=
  cube (coneCubeCenter Q i y t) (coneRatio d L * t)

theorem coneRatio_pos (d : ℕ) (L : ℝ≥0) : 0 < coneRatio d L := by
  unfold coneRatio
  positivity

theorem coneRatio_le_one (d : ℕ) (L : ℝ≥0) : coneRatio d L ≤ 1 := by
  unfold coneRatio
  rw [div_le_one (by positivity)]
  nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), L.coe_nonneg]

/-- `|(Q v)_m| ≤ d a` if every coordinate of `v` is at most `a` in absolute value. -/
theorem abs_mulVec_apply_le_of_orthogonal {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {v : Vec d} {a : ℝ} (hv : ∀ l, |v l| ≤ a)
    (m : Fin d) : |(Q *ᵥ v) m| ≤ d * a := by
  calc |(Q *ᵥ v) m| = |∑ l, Q m l * v l| := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ l, |Q m l * v l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin d, a := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        calc |Q m l| * |v l| ≤ 1 * a :=
              mul_le_mul (abs_apply_le_one_of_mem_orthogonalGroup hQ m l) (hv l) (abs_nonneg _)
                zero_le_one
          _ = a := one_mul a
    _ = d * a := by simp

theorem mulVec_coneDirection {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) :
    Q *ᵥ coneDirection Q i = Pi.single i 1 :=
  mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ _

theorem abs_coneDirection_le {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i l : Fin d) : |coneDirection Q i l| ≤ 1 := by
  have : coneDirection Q i l = Q i l := by
    simp [coneDirection, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.transpose_apply]
  rw [this]
  exact abs_apply_le_one_of_mem_orthogonalGroup hQ i l

/-- A point of `cube (y + t Qᵀ e_i) R` is within `t + R/2` of `y` in every coordinate. -/
theorem abs_sub_lt_of_mem_cube_coneCubeCenter {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {y w : Vec d} {t R : ℝ} (ht : 0 ≤ t)
    (hw : w ∈ cube (coneCubeCenter Q i y t) R) (l : Fin d) : |w l - y l| < t + R / 2 := by
  have h1 := hw l
  have h2 : |t * coneDirection Q i l| ≤ t := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht (abs_coneDirection_le hQ i l)
  have e : w l - y l = (w l - coneCubeCenter Q i y t l) + t * coneDirection Q i l := by
    simp only [coneCubeCenter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- **A cube above the graph lies in `U`.** In a chart `U ∩ B = {y ∈ B : γ(y') < (Q y)_i}` with an
`L`-Lipschitz `γ`, if `y` is on the graph, `0 ≤ R`, `d (1 + L) R < t` and the cube of side `R`
centred at `y + t Qᵀ e_i` lies in `B`, then it lies in `U`. -/
theorem cube_coneCubeCenter_subset {U B : Set (Vec d)} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hUB : U ∩ B = {y ∈ B | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}) {y : Vec d}
    (hy : (Q *ᵥ y) i = γ (coordsExcept i (Q *ᵥ y))) {t R : ℝ} (hR : 0 ≤ R)
    (hRt : d * (1 + (L : ℝ)) * R < t) (hB : cube (coneCubeCenter Q i y t) R ⊆ B) :
    cube (coneCubeCenter Q i y t) R ⊆ U := by
  intro w hw
  set v : Vec d := w - coneCubeCenter Q i y t with hv
  have hvl : ∀ l, |v l| ≤ R / 2 := fun l => (hw l).le
  have hQv : ∀ m, |(Q *ᵥ v) m| ≤ d * (R / 2) := abs_mulVec_apply_le_of_orthogonal hQ hvl
  have hw' : Q *ᵥ w = (Q *ᵥ y + Q *ᵥ v) + t • Pi.single i 1 := by
    have : w = y + t • coneDirection Q i + v := by rw [hv, coneCubeCenter]; abel
    rw [this, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_coneDirection hQ]
    abel
  have hi : (Q *ᵥ w) i = (Q *ᵥ y) i + (Q *ᵥ v) i + t := by
    rw [hw']
    simp
  have hc : coordsExcept i (Q *ᵥ w) = coordsExcept i (Q *ᵥ y + Q *ᵥ v) := by
    rw [hw', coordsExcept_add_smul_single]
  have hdist : dist (coordsExcept i (Q *ᵥ y + Q *ᵥ v)) (coordsExcept i (Q *ᵥ y)) ≤ d * (R / 2) := by
    refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
    rw [Real.dist_eq]
    simpa [coordsExcept] using hQv j.1
  have hγle : γ (coordsExcept i (Q *ᵥ w)) ≤ γ (coordsExcept i (Q *ᵥ y)) + L * (d * (R / 2)) := by
    rw [hc]
    have := hγ.dist_le_mul (coordsExcept i (Q *ᵥ y + Q *ᵥ v)) (coordsExcept i (Q *ᵥ y))
    rw [Real.dist_eq] at this
    have h2 := (le_abs_self _).trans this
    nlinarith [L.coe_nonneg]
  have hvi := (abs_le.1 (hQv i)).1
  have hmem : w ∈ U ∩ B := by
    rw [hUB]
    refine ⟨hB hw, ?_⟩
    rw [hi]
    have hk : 0 ≤ (d : ℝ) * (1 + L) * R := by positivity
    have he : (d : ℝ) * (R / 2) + L * (d * (R / 2)) = d * (1 + L) * R / 2 := by ring
    linarith
  exact hmem.1

/-- A cube of side `R ≤ t` centred at `y + t Qᵀ e_i` lies in the ball `B_{2t}(y)`. -/
theorem cube_coneCubeCenter_subset_ball {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {y : Vec d} {t R : ℝ} (ht : 0 < t)
    (hRt : R ≤ t) : cube (coneCubeCenter Q i y t) R ⊆ Metric.ball y (2 * t) := fun w hw => by
  rw [Metric.mem_ball, dist_pi_lt_iff (by linarith)]
  intro l
  rw [Real.dist_eq]
  have := abs_sub_lt_of_mem_cube_coneCubeCenter hQ ht.le hw l
  linarith

/-- **The doubled cone cube lies in `U`.** For a chart `U ∩ B_ρ(x₀) = {γ(y') < (Q y)_i}` of an
open `U` with an `L`-Lipschitz `γ`, `y ∈ ∂U ∩ B_{ρ/4}(x₀)` and `0 < t ≤ ρ/4`, the cube of side
`2 κ t` centred at `y + t Qᵀ e_i` lies in `U`. -/
theorem coneCube_double_subset {U : Set (Vec d)} (hUo : IsOpen U) {x₀ : Vec d} {ρ : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {L : ℝ≥0} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {y : Vec d} (hy : y ∈ frontier U) (hyx : dist y x₀ < ρ / 4) {t : ℝ} (ht : 0 < t)
    (htρ : t ≤ ρ / 4) :
    cube (coneCubeCenter Q i y t) (2 * (coneRatio d L * t)) ⊆ U := by
  have hκ := coneRatio_pos d L
  have hyN : y ∈ frontier U ∩ Metric.ball x₀ ρ := ⟨hy, by rw [Metric.mem_ball]; linarith⟩
  rw [frontier_inter_eq_graph_of_continuousOn hUo Metric.isOpen_ball hQ (W := univ)
    hγ.continuous.continuousOn (mapsTo_univ _ _) hch] at hyN
  have hR0 : 0 ≤ 2 * (coneRatio d L * t) := by positivity
  have hRt : d * (1 + (L : ℝ)) * (2 * (coneRatio d L * t)) < t := by
    have e : d * (1 + (L : ℝ)) * (2 * (coneRatio d L * t)) = (d / (2 * (d + 1))) * t := by
      unfold coneRatio
      field_simp
      ring
    rw [e]
    have : (d : ℝ) / (2 * (d + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have hRt' : 2 * (coneRatio d L * t) ≤ t := by
    have h1 : coneRatio d L ≤ 1 / 4 := by
      unfold coneRatio
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), L.coe_nonneg]
    nlinarith
  refine cube_coneCubeCenter_subset hQ hγ hch hyN.2 hR0 hRt fun w hw => ?_
  have hw' := cube_coneCubeCenter_subset_ball hQ ht hRt' hw
  rw [Metric.mem_ball] at hw' ⊢
  calc dist w x₀ ≤ dist w y + dist y x₀ := dist_triangle _ _ _
    _ < 2 * t + ρ / 4 := add_lt_add hw' hyx
    _ ≤ ρ := by linarith

/-- **The cone cube lies in `U`** (same hypotheses as `coneCube_double_subset`). -/
theorem coneCube_subset {U : Set (Vec d)} (hUo : IsOpen U) {x₀ : Vec d} {ρ : ℝ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {L : ℝ≥0} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {y : Vec d} (hy : y ∈ frontier U) (hyx : dist y x₀ < ρ / 4) {t : ℝ} (ht : 0 < t)
    (htρ : t ≤ ρ / 4) : coneCube Q i L y t ⊆ U :=
  (cube_subset_cube_of_le _ (by nlinarith [coneRatio_pos d L])).trans
    (coneCube_double_subset hUo hQ hγ hch hy hyx ht htρ)

/-- **Distance to the boundary.** If the cube of side `2R` centred at `c` lies in the open set `U`,
the points of the cube of side `R` centred at `c` are at distance `≥ R/2` from `∂U`. -/
theorem le_dist_of_mem_cube_of_double_subset {U : Set (Vec d)} (hUo : IsOpen U) {c w b : Vec d}
    {R : ℝ} (hsub : cube c (2 * R) ⊆ U) (hw : w ∈ cube c R) (hb : b ∈ frontier U) :
    R / 2 ≤ dist w b := by
  have hbU : b ∉ U := fun h => eq_empty_iff_forall_notMem.1 hUo.inter_frontier_eq b ⟨h, hb⟩
  have hbc : b ∉ cube c (2 * R) := fun h => hbU (hsub h)
  simp only [cube, Set.mem_ofPred_eq, not_forall, not_lt] at hbc
  obtain ⟨l, hl⟩ := hbc
  have hwl := hw l
  have h1 : R / 2 ≤ |w l - b l| := by
    have := abs_sub_abs_le_abs_sub (b l - c l) (w l - c l)
    rw [show b l - c l - (w l - c l) = -(w l - b l) by ring, abs_neg] at this
    linarith
  exact h1.trans (by rw [← Real.dist_eq]; exact dist_le_pi_dist w b l)

/-- Points of the cone cube are at distance `≥ κ t / 2` from `∂U`. -/
theorem le_infDist_frontier_of_mem_coneCube {U : Set (Vec d)} (hUo : IsOpen U) {x₀ : Vec d}
    {ρ : ℝ} {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {L : ℝ≥0} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {y : Vec d} (hy : y ∈ frontier U) (hyx : dist y x₀ < ρ / 4) {t : ℝ} (ht : 0 < t)
    (htρ : t ≤ ρ / 4) {w : Vec d} (hw : w ∈ coneCube Q i L y t) :
    coneRatio d L * t / 2 ≤ Metric.infDist w (frontier U) :=
  (Metric.le_infDist ⟨y, hy⟩).2 fun _ hb =>
    le_dist_of_mem_cube_of_double_subset hUo (coneCube_double_subset hUo hQ hγ hch hy hyx ht htρ)
      hw hb

/-- The cone cube at height `t > 0` lies in `cube y (4t)`. -/
theorem coneCube_subset_cube {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) (y : Vec d) {t : ℝ}
    (ht : 0 < t) : coneCube Q i L y t ⊆ cube y (4 * t) := fun w hw l => by
  have h := abs_sub_lt_of_mem_cube_coneCubeCenter hQ ht.le hw l
  have : coneRatio d L * t ≤ t := mul_le_of_le_one_left ht.le (coneRatio_le_one d L)
  linarith

/-- **Chart balls with a uniform radius.** A bounded Lipschitz domain has finitely many chart
balls `B_{ρ_j}(x_j)` with one Lipschitz constant `L` (as in `exists_lipschitzChartBalls`) and a
radius `r₀ > 0` with `8 r₀ ≤ ρ_j` for every `j`, such that for every `z ∈ ∂U` there is a chart
with `B_{4 r₀}(z) ⊆ B_{ρ_j/4}(x_j)` (balls of the sup norm, `Metric.ball` on `Vec d`). -/
theorem exists_coneChartData {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) :
    ∃ (J : ℕ) (L : ℝ≥0) (x : Fin J → Vec d) (ρ : Fin J → ℝ)
      (Q : Fin J → Matrix (Fin d) (Fin d) ℝ) (i : Fin J → Fin d)
      (γ : (j : Fin J) → ({k : Fin d // k ≠ i j} → ℝ) → ℝ) (r₀ : ℝ),
      (∀ j, 0 < ρ j) ∧ (∀ j, Q j ∈ Matrix.orthogonalGroup (Fin d) ℝ) ∧
      (∀ j, LipschitzWith L (γ j)) ∧
      (∀ j, U ∩ Metric.ball (x j) (ρ j) =
        {y ∈ Metric.ball (x j) (ρ j) | γ j (coordsExcept (i j) (Q j *ᵥ y)) < (Q j *ᵥ y) (i j)}) ∧
      0 < r₀ ∧ (∀ j, 8 * r₀ ≤ ρ j) ∧
      ∀ z ∈ frontier U, ∃ j, Metric.ball z (4 * r₀) ⊆ Metric.ball (x j) (ρ j / 4) := by
  obtain ⟨J, L, x, ρ, Q, i, γ, hρ, hQ, hγ, hch, hcov⟩ := exists_lipschitzChartBalls hU hUb
  set S : ℝ := ∑ j, 32 / ρ j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => (div_pos (by norm_num) (hρ j)).le
  have hr : ∀ j, 1 / (1 + S) ≤ ρ j / 32 := fun j => by
    have h1 : 32 / ρ j ≤ 1 + S := by
      have := Finset.single_le_sum (f := fun j => 32 / ρ j)
        (fun k _ => (div_pos (by norm_num) (hρ k)).le) (Finset.mem_univ j)
      linarith
    calc 1 / (1 + S) ≤ 1 / (32 / ρ j) :=
          one_div_le_one_div_of_le (div_pos (by norm_num) (hρ j)) h1
      _ = ρ j / 32 := by rw [one_div_div]
  refine ⟨J, L, x, ρ, Q, i, γ, 1 / (1 + S), hρ, hQ, hγ, hch, by positivity,
    fun j => by linarith [hr j, hρ j], fun z hz => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hz)
  refine ⟨j, Metric.ball_subset_ball' ?_⟩
  rw [Metric.mem_ball] at hj
  linarith [hr j]

end QSH
