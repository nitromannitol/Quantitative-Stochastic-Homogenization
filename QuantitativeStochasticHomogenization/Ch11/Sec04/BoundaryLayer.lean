import QuantitativeStochasticHomogenization.AppB.DefinitionB1

/-!
# The boundary layer of a bounded Lipschitz domain

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10: for a bounded Lipschitz domain `U` (Definition B.1) there is
`C` with `|{x ∈ U : dist(x, Uᶜ) ≤ r}| ≤ C r` for every `r > 0`
(`exists_volume_boundaryLayer_le`).

In a one-sided chart `U ∩ N = {γ(y') < y_i}` with `y = Qx` and `γ` `L`-Lipschitz, a point of the
layer of width `r` has `0 < y_i - γ(y') ≤ (1 + L) √d r` (`exists_volume_layer_ball_le`). Splitting
off the coordinate `i` (`volume_slab_eq`) and using that orthogonal matrices preserve Lebesgue
measure (`volume_preimage_mulVec`) bounds the volume of the layer inside a chart ball by a constant
times `r`. Finitely many chart balls cover the compact set `∂U`, and each point of the layer lies
within `r` of `∂U` (`exists_frontier_dist_le`).
-/

open MeasureTheory Set
open scoped NNReal ENNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Fubini for a slab over a graph**: the set of points of `ℝ^{n+1}` whose coordinates other
than `i` lie in `B` and whose `i`-th coordinate lies in `(g(y'), g(y') + t]` has volume
`t |B|`. -/
theorem volume_slab_eq {n : ℕ} (i : Fin (n + 1)) {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) {t : ℝ} :
    volume {w : Fin (n + 1) → ℝ | (fun k => w (i.succAbove k)) ∈ B ∧
        g (fun k => w (i.succAbove k)) < w i ∧ w i ≤ g (fun k => w (i.succAbove k)) + t} =
      ENNReal.ofReal t * volume B := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i with he
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  set T : Set (ℝ × (Fin n → ℝ)) := {p | p.2 ∈ B ∧ g p.2 < p.1 ∧ p.1 ≤ g p.2 + t} with hTdef
  have hT : MeasurableSet T := by
    refine (measurable_snd hB).inter ?_
    refine (measurableSet_lt (hg.measurable.comp measurable_snd) measurable_fst).inter ?_
    exact measurableSet_le measurable_fst ((hg.measurable.comp measurable_snd).add_const t)
  have hS : {w : Fin (n + 1) → ℝ | (fun k => w (i.succAbove k)) ∈ B ∧
      g (fun k => w (i.succAbove k)) < w i ∧ w i ≤ g (fun k => w (i.succAbove k)) + t} =
        e ⁻¹' T := rfl
  rw [hS, hmp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_apply_symm hT]
  have hslice : ∀ u : Fin n → ℝ, volume ((fun x : ℝ => (x, u)) ⁻¹' T) =
      B.indicator (fun _ => ENNReal.ofReal t) u := fun u => by
    by_cases hu : u ∈ B
    · have : (fun x : ℝ => (x, u)) ⁻¹' T = Ioc (g u) (g u + t) := by
        ext x
        simp [hTdef, hu]
      rw [this, Real.volume_Ioc, indicator_of_mem hu]
      congr 1
      ring
    · have : (fun x : ℝ => (x, u)) ⁻¹' T = ∅ := by
        ext x
        simp [hTdef, hu]
      rw [this, measure_empty, indicator_of_notMem hu]
  simp_rw [hslice]
  rw [lintegral_indicator_const hB]

/-- Orthogonal matrices preserve Lebesgue measure. -/
theorem volume_preimage_mulVec {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (S : Set (Vec d)) :
    volume ((fun y => Q *ᵥ y) ⁻¹' S) = volume S := by
  have hQ' := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ
  have hdet : Q.det * Q.det = 1 := by
    have := congrArg Matrix.det hQ'
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  have hne : LinearMap.det (Matrix.toLin' Q) ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h
    rw [h] at hdet
    simp at hdet
  have habs : |(LinearMap.det (Matrix.toLin' Q))⁻¹| = 1 := by
    rw [LinearMap.det_toLin', abs_inv]
    rcases mul_self_eq_one_iff.1 hdet with h | h <;> simp [h]
  have := Measure.addHaar_preimage_linearMap volume hne S
  rw [habs, ENNReal.ofReal_one, one_mul] at this
  exact this

/-- Orthogonal matrices preserve the sum of squares of the coordinates. -/
theorem sq_sum_mulVec {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) :
    ∑ j, (Q *ᵥ v) j ^ 2 = ∑ j, v j ^ 2 := by
  have h : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ, Matrix.vecMul_one]
  simpa [dotProduct, sq] using h

/-- A coordinate of `Q v`, with `Q` orthogonal, is at most `√d` times the sup norm of `v`. -/
theorem abs_mulVec_apply_le_of_mem_orthogonalGroup {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) (j : Fin d) :
    |(Q *ᵥ v) j| ≤ Real.sqrt d * ‖v‖ := by
  have h1 : (Q *ᵥ v) j ^ 2 ≤ ∑ k, (Q *ᵥ v) k ^ 2 :=
    Finset.single_le_sum (f := fun k => (Q *ᵥ v) k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ j)
  have h2 : ∑ k, v k ^ 2 ≤ d * ‖v‖ ^ 2 := by
    calc ∑ k, v k ^ 2 ≤ ∑ _k : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun k _ => by
          have := norm_le_pi_norm v k
          rw [Real.norm_eq_abs] at this
          exact sq_le_sq.2 (by rwa [abs_norm])
      _ = d * ‖v‖ ^ 2 := by simp
  calc |(Q *ᵥ v) j| ≤ Real.sqrt (d * ‖v‖ ^ 2) :=
        Real.abs_le_sqrt (h1.trans ((sq_sum_mulVec hQ v).le.trans h2))
    _ = Real.sqrt d * ‖v‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]


/-- **The boundary layer in a chart ball.** Near a boundary point `x` of a Lipschitz domain there
are `ρ > 0` and `C` such that the points of `U ∩ B_ρ(x)` within distance `r < ρ` of the complement
of `U` have volume at most `C r`. -/
theorem exists_volume_layer_ball_le [NeZero d] {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    {x : Vec d} (hx : x ∈ frontier U) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ r : ℝ, 0 < r → r < ρ →
      volume {y ∈ U ∩ Metric.ball x ρ | ∃ z, z ∉ U ∧ dist y z ≤ r} ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  obtain ⟨N, hNo, hxN, Q, hQ, i, γ, W, hWo, hNW, hγ, hUN⟩ := hU.2.2 x hx
  obtain ⟨L, hL⟩ := isCkAlphaOn_zero_one_iff.1 hγ
  obtain ⟨g, hg, hgeq⟩ := hL.extend_real
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hNo x hxN
  have hL0 : (0 : ℝ) ≤ L := L.2
  set s : ℝ := Real.sqrt ((n + 1 : ℕ) : ℝ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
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
  refine ⟨ρ, (L + 1) * s * (volume B).toReal, by positivity, by positivity, fun r hr hrρ => ?_⟩
  set t : ℝ := (L + 1) * s * r with ht
  have ht0 : 0 ≤ t := by positivity
  have hsub : {y ∈ U ∩ Metric.ball x ρ | ∃ z, z ∉ U ∧ dist y z ≤ r} ⊆
      (fun y => Q *ᵥ y) ⁻¹' {w : Fin (n + 1) → ℝ | (fun k => w (i.succAbove k)) ∈ B ∧
        g (φ fun k => w (i.succAbove k)) < w i ∧
          w i ≤ g (φ fun k => w (i.succAbove k)) + t} := by
    rintro y ⟨⟨hyU, hyx⟩, z, hzU, hyz⟩
    have hyN : y ∈ N := hεN (Metric.ball_subset_ball (by rw [hρ]; linarith) hyx)
    have hzN : z ∈ N := by
      refine hεN ?_
      have hyx' : dist y x < ρ := Metric.mem_ball.1 hyx
      rw [Metric.mem_ball]
      calc dist z x ≤ dist z y + dist y x := dist_triangle _ _ _
        _ < ε := by rw [dist_comm z y]; linarith
    have hy1 : γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i := by
      have : y ∈ U ∩ N := ⟨hyU, hyN⟩
      rw [hUN] at this
      exact this.2
    have hz1 : (Q *ᵥ z) i ≤ γ (coordsExcept i (Q *ᵥ z)) := by
      by_contra hcon
      have : z ∈ {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i} := ⟨hzN, not_le.1 hcon⟩
      rw [← hUN] at this
      exact hzU this.1
    have hyW := hNW hyN
    have hzW := hNW hzN
    have hgy := hgeq hyW
    have hgz := hgeq hzW
    have hdiff : ∀ j, |(Q *ᵥ y) j - (Q *ᵥ z) j| ≤ s * r := fun j => by
      have := abs_mulVec_apply_le_of_mem_orthogonalGroup hQ (y - z) j
      rw [Matrix.mulVec_sub, ← dist_eq_norm] at this
      exact this.trans (mul_le_mul_of_nonneg_left hyz hs0)
    have hcoord : ‖coordsExcept i (Q *ᵥ y) - coordsExcept i (Q *ᵥ z)‖ ≤ s * r := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      rw [Real.norm_eq_abs]
      exact hdiff j.1
    have hlip : g (coordsExcept i (Q *ᵥ z)) - g (coordsExcept i (Q *ᵥ y)) ≤ L * (s * r) := by
      have := hg.dist_le_mul (coordsExcept i (Q *ᵥ z)) (coordsExcept i (Q *ᵥ y))
      rw [Real.dist_eq, dist_eq_norm, ← norm_neg, neg_sub] at this
      exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_left hcoord hL0))
    have hyi := hdiff i
    have hnorm : ‖y‖ ≤ ‖x‖ + ρ := by
      have : dist y x < ρ := Metric.mem_ball.1 hyx
      rw [dist_eq_norm] at this
      linarith [norm_le_insert' y x, norm_sub_rev y x]
    refine ⟨?_, ?_, ?_⟩
    · rw [hB, Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
      rw [Real.norm_eq_abs]
      exact (abs_mulVec_apply_le_of_mem_orthogonalGroup hQ y _).trans
        (mul_le_mul_of_nonneg_left hnorm hs0)
    · have e : g (φ fun k => (Q *ᵥ y) (i.succAbove k)) = g (coordsExcept i (Q *ᵥ y)) := by
        rw [hφ]
      show g (φ fun k => (Q *ᵥ y) (i.succAbove k)) < (Q *ᵥ y) i
      rw [e, ← hgy]
      exact hy1
    · have e : g (φ fun k => (Q *ᵥ y) (i.succAbove k)) = g (coordsExcept i (Q *ᵥ y)) := by
        rw [hφ]
      show (Q *ᵥ y) i ≤ g (φ fun k => (Q *ᵥ y) (i.succAbove k)) + t
      rw [e, ht]
      rw [← hgz] at hlip
      have := (abs_le.1 hyi).2
      linarith
  have hS := volume_slab_eq i (g := fun u => g (φ u)) (hg.continuous.comp hφc)
    (measurableSet_closedBall (x := (0 : Fin n → ℝ)) (ε := M)) (t := t)
  calc volume {y ∈ U ∩ Metric.ball x ρ | ∃ z, z ∉ U ∧ dist y z ≤ r}
      ≤ volume ((fun y => Q *ᵥ y) ⁻¹' {w : Fin (n + 1) → ℝ |
        (fun k => w (i.succAbove k)) ∈ B ∧ g (φ fun k => w (i.succAbove k)) < w i ∧
          w i ≤ g (φ fun k => w (i.succAbove k)) + t}) := measure_mono hsub
    _ = ENNReal.ofReal t * volume B := (volume_preimage_mulVec hQ _).trans hS
    _ = ENNReal.ofReal ((L + 1) * s * (volume B).toReal * r) := by
        rw [← ENNReal.ofReal_toReal hBm.ne, ← ENNReal.ofReal_mul ht0, ENNReal.toReal_ofReal
          ENNReal.toReal_nonneg, ht]
        congr 1
        ring


/-- A point of an open set and a point outside it are joined by a segment meeting the frontier, so
the point is at least as close to the frontier as to the outside point. -/
theorem exists_frontier_dist_le {U : Set (Vec d)} (hUo : IsOpen U) {y z : Vec d} (hy : y ∈ U)
    (hz : z ∉ U) : ∃ w ∈ frontier U, dist y w ≤ dist y z := by
  have hseg : (segment ℝ y z ∩ frontier U).Nonempty := by
    by_contra hne
    have hzc : z ∉ closure U := fun hzc => hne ⟨z, right_mem_segment ℝ y z, by
      rw [hUo.frontier_eq]; exact ⟨hzc, hz⟩⟩
    have hpre := (convex_segment y z).isPreconnected U (closure U)ᶜ hUo
      isClosed_closure.isOpen_compl
      (fun w hw => by
        by_cases hwU : w ∈ U
        · exact Or.inl hwU
        · refine Or.inr fun hwc => hne ⟨w, hw, ?_⟩
          rw [hUo.frontier_eq]; exact ⟨hwc, hwU⟩)
      ⟨y, left_mem_segment ℝ y z, hy⟩ ⟨z, right_mem_segment ℝ y z, hzc⟩
    obtain ⟨w, -, hwU, hwc⟩ := hpre
    exact hwc (subset_closure hwU)
  obtain ⟨w, hw, hwf⟩ := hseg
  refine ⟨w, hwf, ?_⟩
  have := (convex_closedBall y (dist y z)).segment_subset (Metric.mem_closedBall_self dist_nonneg)
    (Metric.mem_closedBall.2 (dist_comm z y).le) hw
  rw [dist_comm]; exact Metric.mem_closedBall.1 this

/-- **The boundary layer of a bounded Lipschitz domain**: `|{x ∈ U : dist(x, Uᶜ) ≤ r}| ≤ C r`. -/
theorem exists_volume_boundaryLayer_le [NeZero d] {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
      volume.real {x ∈ U | Metric.infDist x Uᶜ ≤ r} ≤ C * r := by
  have hK : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hUb.closure.subset frontier_subset_closure)
  have hne : Uᶜ.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact NormedSpace.unbounded_univ ℝ (Vec d) (h ▸ hUb)
  choose! ρ C hρ hC hloc using fun x (hx : x ∈ frontier U) => exists_volume_layer_ball_le hU hx
  obtain ⟨t, htU, hcov⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (ρ x / 2)) fun x hx =>
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith [hρ x hx]))
  obtain ⟨r₀, hr₀, hr₀t⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ t, r₀ ≤ ρ x / 2 := by
    by_cases ht : t.Nonempty
    · exact ⟨t.inf' ht fun x => ρ x / 2, (Finset.lt_inf'_iff ht).2 fun x hx => by
        linarith [hρ x (htU x hx)], fun x hx => Finset.inf'_le _ hx⟩
    · exact ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ ht⟩
  have hsum : 0 ≤ ∑ x ∈ t, C x := Finset.sum_nonneg fun x hx => hC x (htU x hx)
  have hV : 0 ≤ volume.real U / r₀ := by positivity
  refine ⟨∑ x ∈ t, C x + volume.real U / r₀ + 1, by positivity, fun r hr => ?_⟩
  have hfin : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  rcases le_or_gt r₀ r with hrr | hrr
  · calc volume.real {x ∈ U | Metric.infDist x Uᶜ ≤ r} ≤ volume.real U :=
          measureReal_mono (fun y hy => hy.1) hfin
      _ = volume.real U / r₀ * r₀ := by field_simp
      _ ≤ volume.real U / r₀ * r := mul_le_mul_of_nonneg_left hrr hV
      _ ≤ _ := by nlinarith
  · have hsub : {x ∈ U | Metric.infDist x Uᶜ ≤ r} ⊆ ⋃ x ∈ t,
        {y ∈ U ∩ Metric.ball x (ρ x) | ∃ z, z ∉ U ∧ dist y z ≤ r} := by
      rintro y ⟨hyU, hyr⟩
      obtain ⟨z, hzU, hyz⟩ := hU.1.isClosed_compl.exists_infDist_eq_dist hne y
      obtain ⟨w, hwf, hyw⟩ := exists_frontier_dist_le hU.1 hyU hzU
      obtain ⟨x, hxt, hwx⟩ := mem_iUnion₂.1 (hcov hwf)
      have hρx := hρ x (htU x hxt)
      have hrx := hr₀t x hxt
      have hwx' : dist w x < ρ x / 2 := Metric.mem_ball.1 hwx
      refine mem_iUnion₂.2 ⟨x, hxt, ⟨hyU, ?_⟩, z, hzU, by linarith⟩
      rw [Metric.mem_ball]
      calc dist y x ≤ dist y w + dist w x := dist_triangle _ _ _
        _ < ρ x := by linarith
    have hle : volume {x ∈ U | Metric.infDist x Uᶜ ≤ r} ≤
        ENNReal.ofReal ((∑ x ∈ t, C x) * r) := by
      calc volume {x ∈ U | Metric.infDist x Uᶜ ≤ r}
          ≤ volume (⋃ x ∈ t, {y ∈ U ∩ Metric.ball x (ρ x) | ∃ z, z ∉ U ∧ dist y z ≤ r}) :=
            measure_mono hsub
        _ ≤ ∑ x ∈ t, volume {y ∈ U ∩ Metric.ball x (ρ x) | ∃ z, z ∉ U ∧ dist y z ≤ r} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ x ∈ t, ENNReal.ofReal (C x * r) := Finset.sum_le_sum fun x hx =>
            hloc x (htU x hx) r hr (by linarith [hr₀t x hx, hρ x (htU x hx)])
        _ = ENNReal.ofReal ((∑ x ∈ t, C x) * r) := by
            rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun x hx =>
              mul_nonneg (hC x (htU x hx)) hr.le]
    calc volume.real {x ∈ U | Metric.infDist x Uᶜ ≤ r}
        ≤ (∑ x ∈ t, C x) * r := by
          rw [Measure.real]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
            (ENNReal.toReal_ofReal (by positivity)).le
      _ ≤ _ := by nlinarith

end QSH
