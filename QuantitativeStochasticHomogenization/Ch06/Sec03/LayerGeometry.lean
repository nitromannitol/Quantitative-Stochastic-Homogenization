import QuantitativeStochasticHomogenization.Ch06.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice
import QuantitativeStochasticHomogenization.Ch11.Sec04.BoundaryLayer

/-!
# Section 6.3: the geometry of the boundary layer

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, (6.42)-(6.49).

The sets on which the proof of Lemma 6.13 lives are the boundary layers `{x ∈ U : dist(x, ∂U) < r}`
and their thickenings by the cubes `z + ε □₀` of the lattice `εℤ^d`. This file collects their
geometry; the distance on `ℝ^d = Fin d → ℝ` is the sup norm, the one of the cubes `cube z R`.

* `infDist_frontier_eq_of_mem`: for open `U`, `x ∈ U` and `Uᶜ` nonempty,
  `dist(x, ∂U) = dist(x, Uᶜ)`; hence `boundaryLayer_eq`;
* `cubeThickening_boundaryLayer_subset_thickening`: `(boundaryLayer U r) + ρ □₀` lies in the
  `(r + ρ / 2)`-neighbourhood of `∂U`, with `ρ = ε` (`..._eps`, the set carrying `X¹_ε` and `X²_ε`)
  and `ρ = 3 ε` (`..._three_eps`, the set where Lemma 6.9 integrates);
* `exists_volume_thickening_frontier_le`: for a bounded Lipschitz domain the two-sided layer
  `{x : dist(x, ∂U) < r}` has volume at most `C r` for `0 < r ≤ r₀`; the proof is the chart
  argument of `exists_volume_boundaryLayer_le`, with a slab on both sides of the graph;
* `volume_cubeThickening_boundaryLayer_le` and the lattice count
  `latticeCount_cubeThickening_boundaryLayer_le`:
  `ε^d #{z ∈ εℤ^d : z ∈ (boundaryLayer U r) + ε □₀} ≤ C (r + ε)` for `r + ε ≤ r₀`, and its form
  `latticeLqNorm_one_cubeThickening_boundaryLayer_le` for the norms of `Statements.lean`.
-/

open MeasureTheory Set
open scoped ENNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The distance to the boundary -/

/-- If `U` is open, `x ∈ U` and `y ∉ U`, then `∂U` is nonempty. -/
theorem frontier_nonempty_of_mem_of_notMem {U : Set (Vec d)} (hUo : IsOpen U) {x y : Vec d}
    (hx : x ∈ U) (hy : y ∉ U) : (frontier U).Nonempty :=
  (exists_frontier_dist_le hUo hx hy).imp fun _ h => h.1

/-- **`dist(x, ∂U) = dist(x, Uᶜ)`** for `x ∈ U`, `U` open with nonempty complement. -/
theorem infDist_frontier_eq_of_mem {U : Set (Vec d)} (hUo : IsOpen U) (hne : Uᶜ.Nonempty)
    {x : Vec d} (hx : x ∈ U) : Metric.infDist x (frontier U) = Metric.infDist x Uᶜ := by
  obtain ⟨z, hz⟩ := hne
  have hfne := frontier_nonempty_of_mem_of_notMem hUo hx hz
  have hsub : frontier U ⊆ Uᶜ := fun w hw => by
    rw [hUo.frontier_eq] at hw
    exact hw.2
  refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset hsub hfne)
  obtain ⟨z', hz'U, hxz'⟩ := hUo.isClosed_compl.exists_infDist_eq_dist ⟨z, hz⟩ x
  obtain ⟨w, hw, hxw⟩ := exists_frontier_dist_le hUo hx hz'U
  rw [hxz']
  exact (Metric.infDist_le_dist_of_mem hw).trans hxw

/-- The boundary layer is `{x ∈ U : dist(x, ∂U) < r}`. -/
theorem boundaryLayer_eq {U : Set (Vec d)} (hUo : IsOpen U) (hne : Uᶜ.Nonempty) (r : ℝ) :
    boundaryLayer U r = {x | x ∈ U ∧ Metric.infDist x (frontier U) < r} := by
  ext x
  constructor
  · rintro ⟨hxU, hxr⟩
    exact ⟨hxU, (infDist_frontier_eq_of_mem hUo hne hxU).symm ▸ hxr⟩
  · rintro ⟨hxU, hxr⟩
    exact ⟨hxU, (infDist_frontier_eq_of_mem hUo hne hxU) ▸ hxr⟩

/-- A point of the boundary layer of width `r` is at distance less than `r` from `∂U`. -/
theorem exists_frontier_dist_lt_of_mem_boundaryLayer {U : Set (Vec d)} (hUo : IsOpen U)
    (hne : Uᶜ.Nonempty) {r : ℝ} {y : Vec d} (hy : y ∈ boundaryLayer U r) :
    ∃ w ∈ frontier U, dist y w < r := by
  obtain ⟨z, hz⟩ := hne
  have hfne := frontier_nonempty_of_mem_of_notMem hUo hy.1 hz
  have h : Metric.infDist y (frontier U) < r :=
    (infDist_frontier_eq_of_mem hUo ⟨z, hz⟩ hy.1).symm ▸ hy.2
  exact (Metric.infDist_lt_iff hfne).1 h

/-! ## Cube thickenings of the layer -/

theorem dist_lt_half_of_mem_cube {x y : Vec d} {R : ℝ} (hR : 0 < R) (hx : x ∈ cube y R) :
    dist x y < R / 2 := by
  rw [dist_pi_lt_iff (half_pos hR)]
  intro i
  rw [Real.dist_eq]
  exact hx i

theorem mem_cube_of_dist_lt_half {x y : Vec d} {R : ℝ} (hR : 0 < R) (h : dist x y < R / 2) :
    x ∈ cube y R := by
  intro i
  have := (dist_pi_lt_iff (half_pos hR)).1 h i
  rwa [Real.dist_eq] at this

/-- **The thickening of the layer by cubes** lies in a neighbourhood of `∂U`: for `ρ > 0`,
`(boundaryLayer U r) + ρ □₀ ⊆ {x : dist(x, ∂U) < r + ρ / 2}` (sup-norm distance, so the constant
`c(d) = 1 / 2` does not depend on `d`). -/
theorem cubeThickening_boundaryLayer_subset_thickening {U : Set (Vec d)} (hUo : IsOpen U)
    (hne : Uᶜ.Nonempty) (r : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    cubeThickening (boundaryLayer U r) ρ ⊆ Metric.thickening (r + ρ / 2) (frontier U) := by
  rintro x ⟨y, hy, hxy⟩
  obtain ⟨w, hw, hyw⟩ := exists_frontier_dist_lt_of_mem_boundaryLayer hUo hne hy
  rw [Metric.mem_thickening_iff]
  refine ⟨w, hw, ?_⟩
  have := dist_lt_half_of_mem_cube hρ hxy
  linarith [dist_triangle x y w]

/-- The set carrying `X¹_ε` and `X²_ε` (the norms `latticeLqNorm ε (cubeThickening V ε)`):
`(boundaryLayer U r) + ε □₀ ⊆ {x : dist(x, ∂U) < r + ε / 2}`. -/
theorem cubeThickening_boundaryLayer_subset_thickening_eps {U : Set (Vec d)} (hUo : IsOpen U)
    (hne : Uᶜ.Nonempty) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    cubeThickening (boundaryLayer U r) ε ⊆ Metric.thickening (r + ε / 2) (frontier U) :=
  cubeThickening_boundaryLayer_subset_thickening hUo hne r hε

/-- The set where Lemma 6.9 integrates on `U' = boundaryLayer U r`, namely `U' + 3ε □₀`:
`(boundaryLayer U r) + 3ε □₀ ⊆ {x : dist(x, ∂U) < r + 3ε / 2}`. -/
theorem cubeThickening_boundaryLayer_subset_thickening_three_eps {U : Set (Vec d)}
    (hUo : IsOpen U) (hne : Uᶜ.Nonempty) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    cubeThickening (boundaryLayer U r) (3 * ε) ⊆
      Metric.thickening (r + 3 * ε / 2) (frontier U) := by
  exact cubeThickening_boundaryLayer_subset_thickening hUo hne r (ρ := 3 * ε) (by positivity)

/-! ## The two-sided layer of a Lipschitz domain -/

/-- **The two-sided layer in a chart ball.** Near a boundary point `x` of a Lipschitz domain there
are `ρ > 0` and `C` such that the points of `B_ρ(x)` within distance `r < ρ` of `∂U` have volume at
most `C r`. -/
theorem exists_volume_frontier_layer_ball_le [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) {x : Vec d} (hx : x ∈ frontier U) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r < ρ →
      volume {y ∈ Metric.ball x ρ | ∃ w ∈ frontier U, dist y w < r} ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  obtain ⟨N, hNo, hxN, Q, hQ, i, γ, W, hWo, hNW, hγ, hfr⟩ :=
    IsCkAlphaDomain.exists_frontier_inter_eq hU hx
  obtain ⟨L, hL⟩ := isCkAlphaOn_zero_one_iff.1 hγ
  obtain ⟨g, hg, hgeq⟩ := hL.extend_real
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hNo x hxN
  have hL0 : (0 : ℝ) ≤ L := L.2
  set s : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  let φ : (Fin n → ℝ) → ({j : Fin (n + 1) // j ≠ i} → ℝ) := fun u j =>
    u (Classical.choose (Fin.exists_succAbove_eq j.2))
  have hφc : Continuous φ := continuous_pi fun j => continuous_apply _
  have hφ : ∀ w : Vec (n + 1), coordsExcept i w = φ fun k => w (i.succAbove k) := fun w => by
    ext j
    simp only [coordsExcept, φ]
    rw [Classical.choose_spec (Fin.exists_succAbove_eq j.2)]
  set ρ : ℝ := ε / 2 with hρ
  set M : ℝ := s * (‖x‖ + ρ) with hM
  set B : Set (Fin n → ℝ) := Metric.closedBall 0 M with hB
  have hBm : volume B < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  refine ⟨ρ, 4 * ((L + 1) * s) * (volume B).toReal, by positivity, by positivity,
    fun r hr hrρ => ?_⟩
  set t : ℝ := (L + 1) * s * r with ht
  have ht0 : 0 < t := mul_pos (mul_pos (by linarith) hs0) hr
  have hsub : {y ∈ Metric.ball x ρ | ∃ w ∈ frontier U, dist y w < r} ⊆
      (fun y => Q *ᵥ y) ⁻¹' {w : Fin (n + 1) → ℝ | (fun k => w (i.succAbove k)) ∈ B ∧
        g (φ fun k => w (i.succAbove k)) - 2 * t < w i ∧
          w i ≤ g (φ fun k => w (i.succAbove k)) - 2 * t + 4 * t} := by
    rintro y ⟨hyx, w, hwf, hyw⟩
    have hyx' : dist y x < ρ := Metric.mem_ball.1 hyx
    have hyN : y ∈ N := hεN (Metric.ball_subset_ball (by rw [hρ]; linarith) hyx)
    have hwN : w ∈ N := by
      refine hεN ?_
      rw [Metric.mem_ball]
      calc dist w x ≤ dist w y + dist y x := dist_triangle _ _ _
        _ < ε := by rw [dist_comm w y]; linarith
    have hw1 : (Q *ᵥ w) i = γ (coordsExcept i (Q *ᵥ w)) := by
      have : w ∈ frontier U ∩ N := ⟨hwf, hwN⟩
      rw [hfr] at this
      exact this.2
    have hgw : g (coordsExcept i (Q *ᵥ w)) = γ (coordsExcept i (Q *ᵥ w)) := (hgeq (hNW hwN)).symm
    have hdiff : ∀ j, |(Q *ᵥ y) j - (Q *ᵥ w) j| ≤ s * r := fun j => by
      have := abs_mulVec_apply_le_of_mem_orthogonalGroup hQ (y - w) j
      rw [Matrix.mulVec_sub, ← dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_left hyw.le hs0.le)
    have hcoord : ‖coordsExcept i (Q *ᵥ y) - coordsExcept i (Q *ᵥ w)‖ ≤ s * r := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hs0.le hr.le)).2 fun j => ?_
      rw [Real.norm_eq_abs]
      exact hdiff j.1
    have hlip : |g (coordsExcept i (Q *ᵥ y)) - g (coordsExcept i (Q *ᵥ w))| ≤ L * (s * r) := by
      have := hg.dist_le_mul (coordsExcept i (Q *ᵥ y)) (coordsExcept i (Q *ᵥ w))
      rw [Real.dist_eq, dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_left hcoord hL0)
    have hyi := hdiff i
    have hnorm : ‖y‖ ≤ ‖x‖ + ρ := by
      rw [dist_eq_norm] at hyx'
      linarith [norm_le_insert' y x, norm_sub_rev y x]
    have e : g (φ fun k => (Q *ᵥ y) (i.succAbove k)) = g (coordsExcept i (Q *ᵥ y)) := by
      rw [hφ]
    have hab := abs_le.1 hyi
    have hlip' := abs_le.1 hlip
    rw [hgw, ← hw1] at hlip'
    refine ⟨?_, ?_, ?_⟩
    · rw [hB, Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      rw [Real.norm_eq_abs]
      exact (abs_mulVec_apply_le_of_mem_orthogonalGroup hQ y _).trans
        (mul_le_mul_of_nonneg_left hnorm hs0.le)
    · show g (φ fun k => (Q *ᵥ y) (i.succAbove k)) - 2 * t < (Q *ᵥ y) i
      rw [e]
      nlinarith [hab.1, hab.2, hlip'.1, hlip'.2]
    · show (Q *ᵥ y) i ≤ g (φ fun k => (Q *ᵥ y) (i.succAbove k)) - 2 * t + 4 * t
      rw [e]
      nlinarith [hab.1, hab.2, hlip'.1, hlip'.2]
  have hS := volume_slab_eq i (g := fun u => g (φ u) - 2 * t)
    ((hg.continuous.comp hφc).sub continuous_const)
    (measurableSet_closedBall (x := (0 : Fin n → ℝ)) (ε := M)) (t := 4 * t)
  calc volume {y ∈ Metric.ball x ρ | ∃ w ∈ frontier U, dist y w < r}
      ≤ volume ((fun y => Q *ᵥ y) ⁻¹' {w : Fin (n + 1) → ℝ |
        (fun k => w (i.succAbove k)) ∈ B ∧ g (φ fun k => w (i.succAbove k)) - 2 * t < w i ∧
          w i ≤ g (φ fun k => w (i.succAbove k)) - 2 * t + 4 * t}) := measure_mono hsub
    _ = ENNReal.ofReal (4 * t) * volume B := (volume_preimage_mulVec hQ _).trans hS
    _ = ENNReal.ofReal (4 * ((L + 1) * s) * (volume B).toReal * r) := by
        rw [← ENNReal.ofReal_toReal hBm.ne, ← ENNReal.ofReal_mul (by linarith),
          ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ht]
        congr 1
        ring

/-- **The two-sided boundary layer of a bounded Lipschitz domain**: there are `r₀, C > 0` with
`|{x : dist(x, ∂U) < r}| ≤ C r` for `0 < r ≤ r₀` (points on both sides of `∂U`). -/
theorem exists_volume_thickening_frontier_le [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      volume (Metric.thickening r (frontier U)) ≤ ENNReal.ofReal (C * r) := by
  have hK : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hUb.closure.subset frontier_subset_closure)
  choose! ρ C hρ hC hloc using fun x (hx : x ∈ frontier U) =>
    exists_volume_frontier_layer_ball_le hU hx
  obtain ⟨t, htU, hcov⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (ρ x / 2)) fun x hx =>
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith [hρ x hx]))
  obtain ⟨r₀, hr₀, hr₀t⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ t, r₀ ≤ ρ x / 2 := by
    by_cases ht : t.Nonempty
    · exact ⟨t.inf' ht fun x => ρ x / 2, (Finset.lt_inf'_iff ht).2 fun x hx => by
        linarith [hρ x (htU x hx)], fun x hx => Finset.inf'_le _ hx⟩
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ ht⟩
  have hsum : 0 ≤ ∑ x ∈ t, C x := Finset.sum_nonneg fun x hx => hC x (htU x hx)
  refine ⟨r₀, ∑ x ∈ t, C x + 1, hr₀, by positivity, fun r hr hrr => ?_⟩
  have hsub : Metric.thickening r (frontier U) ⊆ ⋃ x ∈ t,
      {y ∈ Metric.ball x (ρ x) | ∃ w ∈ frontier U, dist y w < r} := by
    intro y hy
    obtain ⟨w, hwf, hyw⟩ := Metric.mem_thickening_iff.1 hy
    obtain ⟨x, hxt, hwx⟩ := mem_iUnion₂.1 (hcov hwf)
    have hρx := hρ x (htU x hxt)
    have hrx := hr₀t x hxt
    have hwx' : dist w x < ρ x / 2 := Metric.mem_ball.1 hwx
    refine mem_iUnion₂.2 ⟨x, hxt, ?_, w, hwf, hyw⟩
    rw [Metric.mem_ball]
    calc dist y x ≤ dist y w + dist w x := dist_triangle _ _ _
      _ < ρ x := by linarith
  calc volume (Metric.thickening r (frontier U))
      ≤ volume (⋃ x ∈ t, {y ∈ Metric.ball x (ρ x) | ∃ w ∈ frontier U, dist y w < r}) :=
        measure_mono hsub
    _ ≤ ∑ x ∈ t, volume {y ∈ Metric.ball x (ρ x) | ∃ w ∈ frontier U, dist y w < r} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ x ∈ t, ENNReal.ofReal (C x * r) := Finset.sum_le_sum fun x hx =>
        hloc x (htU x hx) r hr (by linarith [hr₀t x hx, hρ x (htU x hx)])
    _ = ENNReal.ofReal ((∑ x ∈ t, C x) * r) := by
        rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun x hx =>
          mul_nonneg (hC x (htU x hx)) hr.le]
    _ ≤ ENNReal.ofReal ((∑ x ∈ t, C x + 1) * r) :=
        ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ## Volume and lattice count of the thickened layer -/

private theorem compl_nonempty_of_bounded {U : Set (Vec d)} [NeZero d]
    (hUb : Bornology.IsBounded U) : Uᶜ.Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
  exact NormedSpace.unbounded_univ ℝ (Vec d) (h ▸ hUb)

/-- **Volume of the cube thickening of the layer**: with `r₀, C` of
`exists_volume_thickening_frontier_le`, `|(boundaryLayer U r) + ρ □₀| ≤ C (r + ρ)` if
`0 < ρ`, `0 < r` and `r + ρ ≤ r₀`. -/
theorem volume_cubeThickening_boundaryLayer_le [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ r ρ : ℝ, 0 < r → 0 < ρ → r + ρ ≤ r₀ →
      volume (cubeThickening (boundaryLayer U r) ρ) ≤ ENNReal.ofReal (C * (r + ρ)) := by
  obtain ⟨r₀, C, hr₀, hC, h⟩ := exists_volume_thickening_frontier_le hU hUb
  refine ⟨r₀, C, hr₀, hC, fun r ρ hr hρ hrρ => ?_⟩
  have hne := compl_nonempty_of_bounded hUb
  calc volume (cubeThickening (boundaryLayer U r) ρ)
      ≤ volume (Metric.thickening (r + ρ / 2) (frontier U)) :=
        measure_mono (cubeThickening_boundaryLayer_subset_thickening hU.1 hne r hρ)
    _ ≤ ENNReal.ofReal (C * (r + ρ / 2)) := h _ (by positivity) (by linarith)
    _ ≤ ENNReal.ofReal (C * (r + ρ)) := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- **The lattice count of the layer**: with `r₀, C` of `exists_volume_thickening_frontier_le`,
`ε^d #{z ∈ εℤ^d : z ∈ (boundaryLayer U r) + ε □₀} ≤ C (r + ε)` if `r + ε ≤ r₀`. The count is the
sum of `1` over the index type of `latticeLqNorm`. -/
theorem latticeCount_cubeThickening_boundaryLayer_le [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ r ε : ℝ, 0 < r → 0 < ε → r + ε ≤ r₀ →
      ENNReal.ofReal (ε ^ d) *
          ∑' _ : {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening (boundaryLayer U r) ε},
            (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C * (r + ε)) := by
  obtain ⟨r₀, C, hr₀, hC, h⟩ := exists_volume_thickening_frontier_le hU hUb
  refine ⟨r₀, C, hr₀, hC, fun r ε hr hε hrε => ?_⟩
  have hne := compl_nonempty_of_bounded hUb
  set ι := {n : LatticeIndex d // ε • latticeShift n ∈ cubeThickening (boundaryLayer U r) ε}
    with hι
  have hdisj : Pairwise (Function.onFun Disjoint fun a : ι => cube (ε • latticeShift a.1) ε) := by
    intro a b hab
    refine Set.disjoint_left.2 fun x hxa hxb => ?_
    have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hab'
    have h1 : (1 : ℝ) ≤ |((a.1 i : ℤ) : ℝ) - ((b.1 i : ℤ) : ℝ)| := by
      have := Int.one_le_abs (sub_ne_zero.2 hi)
      exact_mod_cast this
    have h2 : |x i - ε * ((a.1 i : ℤ) : ℝ)| < ε / 2 := hxa i
    have h3 : |x i - ε * ((b.1 i : ℤ) : ℝ)| < ε / 2 := hxb i
    obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
    obtain ⟨h3a, h3b⟩ := abs_lt.1 h3
    rcases le_abs'.1 h1 with h | h
    · have := mul_le_mul_of_nonneg_left h hε.le
      linarith
    · have := mul_le_mul_of_nonneg_left h hε.le
      linarith
  have hunion : (⋃ a : ι, cube (ε • latticeShift a.1) ε) ⊆
      Metric.thickening (r + ε) (frontier U) := by
    intro x hx
    obtain ⟨a, hxa⟩ := mem_iUnion.1 hx
    have hz := cubeThickening_boundaryLayer_subset_thickening hU.1 hne r hε a.2
    obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.1 hz
    have := dist_lt_half_of_mem_cube hε hxa
    exact Metric.mem_thickening_iff.2 ⟨w, hw, by linarith [dist_triangle x (ε • latticeShift a.1) w]⟩
  have hvol : volume (⋃ a : ι, cube (ε • latticeShift a.1) ε) =
      ENNReal.ofReal (ε ^ d) * ∑' _ : ι, (1 : ℝ≥0∞) := by
    rw [measure_iUnion hdisj fun a => measurableSet_cube_eq _ _]
    simp_rw [volume_cube_eq_ofReal_pow]
    rw [← ENNReal.tsum_mul_left, ENNReal.ofReal_pow hε.le]
    simp
  rw [← hvol]
  calc volume (⋃ a : ι, cube (ε • latticeShift a.1) ε)
      ≤ volume (Metric.thickening (r + ε) (frontier U)) := measure_mono hunion
    _ ≤ ENNReal.ofReal (C * (r + ε)) := h _ (by positivity) hrε

/-- The lattice count in the form of the norms of `Statements.lean`: with `r₀, C` as above,
`latticeLqNorm ε ((boundaryLayer U r) + ε □₀) q 1 ≤ (C (r + ε))^{1/q}` for `q ≥ 0` and
`r + ε ≤ r₀`. -/
theorem latticeLqNorm_one_cubeThickening_boundaryLayer_le [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ (r ε q : ℝ), 0 < r → 0 < ε → 0 ≤ q → r + ε ≤ r₀ →
      latticeLqNorm ε (cubeThickening (boundaryLayer U r) ε) q (fun _ => 1) ≤
        ENNReal.ofReal (C * (r + ε)) ^ (1 / q) := by
  obtain ⟨r₀, C, hr₀, hC, h⟩ := latticeCount_cubeThickening_boundaryLayer_le hU hUb
  refine ⟨r₀, C, hr₀, hC, fun r ε q hr hε hq hrε => ?_⟩
  unfold latticeLqNorm
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  simpa using h r ε hr hε hrε

end QSH
