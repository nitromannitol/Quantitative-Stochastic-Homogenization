import QuantitativeStochasticHomogenization.AppB.TraceGradientCone
import QuantitativeStochasticHomogenization.AppB.TraceDyadicStrips
import QuantitativeStochasticHomogenization.AppB.TraceTelescope

/-!
# The gradient estimates on distance strips

For Proposition B.15 at order one, two averages over successive cone cubes
are compared through their convex hull. The enlarged cubes stay in the cone
and give the lower distance bound for the hull. The gradient integral can
then be restricted to a strip comparable to the scale.
-/

open MeasureTheory Set Function
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem coneRatio_le_quarter (d : ℕ) (L : ℝ≥0) : coneRatio d L ≤ 1 / 4 := by
  unfold coneRatio
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Nat.cast_nonneg (α := ℝ) d, L.coe_nonneg]

/-- The doubled cone cube lies in the cone over its boundary point. -/
theorem coneCube_double_subset_chartCone {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) (L : ℝ≥0)
    (x : Vec d) {t : ℝ} (ht : 0 < t) :
    cube (coneCubeCenter Q i x t) (2 * (coneRatio d L * t)) ⊆ chartConeAt Q i L x := by
  refine cube_subset_chartCone hQ (a := 0) (h := t) (u := 0) le_rfl (by have := coneRatio_pos d L; positivity)
    (fun j => by simp) (by simp [coneCubeCenter]) ?_
  have he : (d : ℝ) * (1 + (L : ℝ)) * (0 + 2 * (coneRatio d L * t) / 2) =
      (d / (4 * (d + 1))) * t := by
    unfold coneRatio
    field_simp
    ring
  rw [he]
  have h : (d : ℝ) / (4 * (d + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  nlinarith

private theorem coneCube_double_subset_chartBall {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) (L : ℝ≥0)
    {x x₀ : Vec d} {ρ t : ℝ} (hx : dist x x₀ < ρ / 4) (ht : 0 < t) (htρ : t ≤ ρ / 4) :
    cube (coneCubeCenter Q i x t) (2 * (coneRatio d L * t)) ⊆ Metric.ball x₀ ρ := by
  have hκ : 2 * (coneRatio d L * t) ≤ t := by nlinarith [coneRatio_le_quarter d L]
  intro y hy
  have hy' := cube_coneCubeCenter_subset_ball hQ ht hκ hy
  rw [Metric.mem_ball] at hy' ⊢
  exact (dist_triangle y x x₀).trans_lt (by linarith)

/-- The hull of the successive cone cubes is in the domain, in the cube of side
`4t` centred at the boundary point, and at distance between `κt/8` and `2t`
from the boundary. -/
theorem coneCube_incrementHull_subset_strip {U : Set (Vec d)} (hU : IsOpen U)
    {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    {x x₀ : Vec d} {ρ t : ℝ} (ht : 0 < t) (htρ : t ≤ ρ / 4)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    (hx : x ∈ frontier U) (hx₀ : dist x x₀ < ρ / 4) :
    convexHull ℝ (coneCube Q i L x (t / 2) ∪ coneCube Q i L x t) ⊆
      U ∩ (cube x (4 * t) ∩ {y | coneRatio d L * t / 8 ≤ Metric.infDist y (frontier U) ∧
        Metric.infDist y (frontier U) ≤ 2 * t}) := by
  let κ := coneRatio d L
  have hκ : 0 < κ := coneRatio_pos d L
  let K := chartConeAt Q i L x ∩ Metric.ball x₀ ρ
  have hK : Convex ℝ K := (convex_chartConeAt Q i L x).inter (convex_ball x₀ ρ)
  have hxg : (Q *ᵥ x) i = γ (coordsExcept i (Q *ᵥ x)) := by
    have hm : x ∈ frontier U ∩ Metric.ball x₀ ρ := ⟨hx, by
      rw [Metric.mem_ball]; linarith⟩
    rw [frontier_inter_eq_graph_of_continuousOn hU Metric.isOpen_ball hQ (W := univ)
      hγ.continuous.continuousOn (mapsTo_univ _ _) hch] at hm
    exact hm.2
  have hKU : K ⊆ U := chartCone_inter_subset hγ hch hxg
  have hg (τ : ℝ) (hτ : 0 < τ) (hτt : τ ≤ t) :
      cube (coneCubeCenter Q i x τ) (2 * (κ * τ)) ⊆ K :=
    fun y hy => ⟨coneCube_double_subset_chartCone hQ i L x hτ hy,
      coneCube_double_subset_chartBall hQ i L hx₀ hτ (hτt.trans htρ) hy⟩
  have hsub₁ : coneCube Q i L x (t / 2) ⊆ cube x (2 * (2 * t)) :=
    (coneCube_subset_cube hQ i L x (half_pos ht)).trans
      (cube_subset_cube_of_le _ (by linarith))
  have hsub₂ : coneCube Q i L x t ⊆ cube x (2 * (2 * t)) := by
    convert coneCube_subset_cube hQ i L x ht using 1
    ring
  have h₁ : cube (coneCubeCenter Q i x (t / 2)) (κ * (t / 2) + κ * t / 2) ⊆ K :=
    (cube_subset_cube_of_le _ (by ring_nf; exact le_rfl)).trans
      (hg _ (half_pos ht) (by linarith))
  have h₂ : cube (coneCubeCenter Q i x t) (κ * t + κ * t / 2) ⊆ K :=
    (cube_subset_cube_of_le _ (by nlinarith)).trans (hg _ ht le_rfl)
  have hs := convexHull_cubes_subset_distanceStrip hU hK hKU hx
    (r := κ * t / 2) (D := 2 * t) (by positivity) (by positivity)
    hsub₁ hsub₂ h₁ h₂
  intro y hy
  have hym : y ∈ K :=
    convexHull_min (union_subset
      ((cube_subset_cube_of_le _ (by nlinarith : κ * (t / 2) ≤ 2 * (κ * (t / 2)))).trans
        (hg _ (half_pos ht) (by linarith)))
      ((cube_subset_cube_of_le _ (by nlinarith : κ * t ≤ 2 * (κ * t))).trans
        (hg _ ht le_rfl))) hK hy
  refine ⟨hKU hym, ?_, ?_, ?_⟩
  · convert (hs hy).1 using 1; ring
  · have := (hs hy).2.1
    dsimp [κ] at this
    linarith
  · exact (hs hy).2.2

/-- A common higher cube joins the cones over two nearby boundary points.
Each hull with this cube lies in the same distance strip near the first
point. The chosen height and chart radius guarantee the required room. -/
theorem coneCube_middleHulls_subset_strip {U : Set (Vec d)} (hU : IsOpen U)
    {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    {x y x₀ : Vec d} {ρ t : ℝ} (ht : 0 < t)
    (hch : U ∩ Metric.ball x₀ ρ =
      {z ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ z)) < (Q *ᵥ z) i})
    (hx : x ∈ frontier U) (hy : y ∈ frontier U)
    (hx₀ : dist x x₀ < ρ / 4) (hy₀ : dist y x₀ < ρ / 4) (hxy : dist x y ≤ t)
    (htρ : (2 * ((d : ℝ) * (1 + (L : ℝ))) + 2) * t ≤ ρ / 4) :
    let H := 2 * ((d : ℝ) * (1 + (L : ℝ))) + 1
    let T := cube (coneCubeCenter Q i x (H * t)) t
    let V := U ∩ (cube x (4 * (H + 1) * t) ∩
      {z | coneRatio d L * t / 8 ≤ Metric.infDist z (frontier U) ∧
        Metric.infDist z (frontier U) ≤ 2 * (H + 1) * t})
    convexHull ℝ (coneCube Q i L x t ∪ T) ⊆ V ∧
      convexHull ℝ (coneCube Q i L y t ∪ T) ⊆ V := by
  let slope := (d : ℝ) * (1 + (L : ℝ))
  let H := 2 * slope + 1
  let κ := coneRatio d L
  let r := κ * t / 2
  let T := cube (coneCubeCenter Q i x (H * t)) t
  let D := 2 * (H + 1) * t
  let V := U ∩ (cube x (4 * (H + 1) * t) ∩
      {z | κ * t / 8 ≤ Metric.infDist z (frontier U) ∧ Metric.infDist z (frontier U) ≤ D})
  have hslope : 0 ≤ slope := by dsimp [slope]; positivity
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hκ : 0 < κ := coneRatio_pos d L
  have hr : 0 < r := by dsimp [r]; positivity
  have hrt : r ≤ t / 2 := by dsimp [r]; nlinarith [coneRatio_le_one d L]
  have htρ' : (H + 1) * t ≤ ρ / 4 := by
    dsimp [H, slope]; nlinarith
  have ht' : t ≤ ρ / 4 := (le_mul_of_one_le_left ht.le (by linarith : 1 ≤ H + 1)).trans htρ'
  have hTopB : cube (coneCubeCenter Q i x (H * t)) (t + r) ⊆ Metric.ball x₀ ρ := by
    intro z hz
    have hz' : dist z x < (H + 1) * t := by
      rw [dist_pi_lt_iff (by positivity)]
      intro k
      rw [Real.dist_eq]
      have h := abs_sub_lt_of_mem_cube_coneCubeCenter hQ (mul_nonneg hH0.le ht.le) hz k
      linarith
    exact (dist_triangle z x x₀).trans_lt (by linarith)
  have hTopC : T ⊆ cube x (2 * D) := by
    intro z hz k
    have h := abs_sub_lt_of_mem_cube_coneCubeCenter hQ (mul_nonneg hH0.le ht.le) hz k
    dsimp [D]
    linarith [mul_le_mul_of_nonneg_right hH ht.le]
  have hcommon (w : Vec d) (hw : w ∈ frontier U) (hw₀ : dist w x₀ < ρ / 4)
      (hwx : dist x w ≤ t) : convexHull ℝ (coneCube Q i L w t ∪ T) ⊆ V := by
    let K := chartConeAt Q i L w ∩ Metric.ball x₀ ρ
    have hK : Convex ℝ K := (convex_chartConeAt Q i L w).inter (convex_ball x₀ ρ)
    have hwg : (Q *ᵥ w) i = γ (coordsExcept i (Q *ᵥ w)) := by
      have hw' : w ∈ frontier U ∩ Metric.ball x₀ ρ := ⟨hw, by
        rw [Metric.mem_ball]; linarith⟩
      rw [frontier_inter_eq_graph_of_continuousOn hU Metric.isOpen_ball hQ (W := univ)
        hγ.continuous.continuousOn (mapsTo_univ _ _) hch] at hw'
      exact hw'.2
    have hKU : K ⊆ U := chartCone_inter_subset hγ hch hwg
    have hsmall : cube (coneCubeCenter Q i w t) (κ * t + r) ⊆ K := by
      intro z hz
      have hz' : z ∈ cube (coneCubeCenter Q i w t) (2 * (κ * t)) :=
        cube_subset_cube_of_le _ (by dsimp [r]; nlinarith) hz
      exact ⟨coneCube_double_subset_chartCone hQ i L w ht hz',
        coneCube_double_subset_chartBall hQ i L hw₀ ht ht' hz'⟩
    have htop : cube (coneCubeCenter Q i x (H * t)) (t + r) ⊆ K := by
      refine fun z hz => ⟨?_, hTopB hz⟩
      refine cube_subset_chartCone hQ (a := t) (h := H * t) (u := x - w) ht.le
        (by positivity) ?_ ?_ ?_ hz
      · intro k
        change |x k - w k| ≤ t
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist x w k).trans hwx
      · simp only [coneCubeCenter]
        abel
      · change slope * (t + (t + r) / 2) < H * t
        dsimp [H]
        nlinarith [mul_le_mul_of_nonneg_left hrt hslope, mul_nonneg hslope ht.le]
    have hsmallC : coneCube Q i L w t ⊆ cube x (2 * D) := by
      intro z hz k
      have h := abs_sub_lt_of_mem_cube_coneCubeCenter hQ ht.le hz k
      have hwk : |w k - x k| ≤ t := by
        rw [← Real.dist_eq, dist_comm]
        exact (dist_le_pi_dist x w k).trans hwx
      have he : z k - x k = (z k - w k) + (w k - x k) := by ring
      rw [he]
      have hlt := (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le h hwk)
      dsimp [D]
      nlinarith [coneRatio_le_one d L, mul_le_mul_of_nonneg_right hH ht.le]
    have hstrip := convexHull_cubes_subset_distanceStrip hU hK hKU hx hr
      (by positivity : 0 ≤ D) hsmallC hTopC hsmall htop
    intro z hz
    have hzK : z ∈ K := convexHull_min
      (union_subset ((cube_subset_cube_of_le _ (by linarith [hr.le])).trans hsmall)
        ((cube_subset_cube_of_le _ (by linarith [hr.le])).trans htop)) hK hz
    refine ⟨hKU hzK, ?_, ?_, (hstrip hz).2.2⟩
    · convert (hstrip hz).1 using 1; dsimp [D]; ring
    · have := (hstrip hz).2.1
      dsimp [r] at this
      linarith
  exact ⟨hcommon x hx hx₀ (by simpa using ht.le), hcommon y hy hy₀ hxy⟩

/-- Tonelli over moving cubes. If the first measure assigns at most `M` to every
cube of side `s`, integrating the second measure on these cubes costs at most
`M` times its own integral. The second measure may be restricted to a strip. -/
theorem lintegral_movingCube_le (σ μ : Measure (Vec d)) [SFinite σ] [SFinite μ] (s : ℝ)
    {M : ℝ≥0∞} (hM : ∀ z : Vec d, σ (cube z s) ≤ M)
    {H : Vec d → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x, ∫⁻ z in cube x s, H z ∂μ ∂σ) ≤ M * ∫⁻ z, H z ∂μ := by
  let A : Set (Vec d × Vec d) := {p | p.2 ∈ cube p.1 s}
  have hA : MeasurableSet A := by
    have hEq : A = ⋂ l : Fin d, {p : Vec d × Vec d | |p.2 l - p.1 l| < s / 2} := by
      ext p
      simp [A, cube]
    rw [hEq]
    exact (isOpen_iInter_of_finite fun l => isOpen_lt
      ((((continuous_apply l).comp continuous_snd).sub
        ((continuous_apply l).comp continuous_fst)).abs) continuous_const).measurableSet
  have hAm : Measurable (uncurry fun x z => (cube x s).indicator H z) :=
    show Measurable (A.indicator fun p => H p.2) from (hH.comp measurable_snd).indicator hA
  calc (∫⁻ x, ∫⁻ z in cube x s, H z ∂μ ∂σ)
      = ∫⁻ x, ∫⁻ z, (cube x s).indicator H z ∂μ ∂σ := by
        exact lintegral_congr fun x => (lintegral_indicator (measurableSet_cube x s) H).symm
    _ = ∫⁻ z, ∫⁻ x, (cube x s).indicator H z ∂σ ∂μ :=
      lintegral_lintegral_swap hAm.aemeasurable
    _ ≤ ∫⁻ z, H z * M ∂μ := by
      refine lintegral_mono fun z => ?_
      have he : (∫⁻ x, (cube x s).indicator H z ∂σ) =
          (∫⁻ x, (cube z s).indicator (fun _ => H z) x ∂σ) := by
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ cube z s
        · rw [indicator_of_mem hx, indicator_of_mem (mem_cube_comm.1 hx)]
        · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (mem_cube_comm.1 h))]
      rw [he]
      exact (lintegral_indicator_const_le _ _).trans (mul_le_mul' le_rfl (hM z))
    _ = _ := by rw [lintegral_mul_const _ hH, mul_comm]

/-! ## One-scale estimates -/

/-- The difference of successive cone-cube averages is bounded by the gradient
energy in their common distance strip. The prefactor is kept in terms of the
two cube volumes for the dyadic scale computation. -/
theorem coneCube_increment_rpow_le_gradient_strip {U : Set (Vec d)} (hU : IsOpen U)
    (hd : 0 < d) {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {i : Fin d} {L : ℝ≥0} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    {x x₀ : Vec d} {ρ t : ℝ} (ht : 0 < t) (htρ : t ≤ ρ / 4)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    (hx : x ∈ frontier U) (hx₀ : dist x x₀ < ρ / 4) {q : ℝ} (hq : 1 ≤ q)
    {f : Vec d → ℝ} {Df : Vec d → Vec d} (hf : Continuous f) (hDf : HasWeakGradient U f Df) :
    ‖(⨍ z in coneCube Q i L x (t / 2), f z) - ⨍ z in coneCube Q i L x t, f z‖ₑ ^ q ≤
      (((volume (cube (0 : Vec d) (coneRatio d L * (t / 2))))⁻¹ ^ (1 / q) +
          (volume (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ ^ (1 / q)) *
        ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * (4 * t)))) ^ q *
        ∫⁻ z in U ∩ (cube x (4 * t) ∩ {y | coneRatio d L * t / 8 ≤ Metric.infDist y (frontier U) ∧
          Metric.infDist y (frontier U) ≤ 2 * t}), ‖euclideanNorm (Df z)‖ₑ ^ q := by
  have hs := coneCube_incrementHull_subset_strip hU hQ hγ ht htρ hch hx hx₀
  have hκ := coneRatio_pos d L
  have h := enorm_cubeAverage_sub_rpow_le_gradient
    (a := coneCubeCenter Q i x (t / 2)) (b := coneCubeCenter Q i x t)
    (R := coneRatio d L * (t / 2)) (S := coneRatio d L * t) (z := x) (D := 4 * t)
    (by positivity) (by positivity) (by positivity) hd inter_subset_left hs
    (hs.trans inter_subset_right |>.trans inter_subset_left) hq hf hDf
  simpa only [volume_cube_eq_ofReal_pow, coneCube] using h

/-- Difference of the two cone means over nearby boundary points, via their
common higher cube and the convex Poincaré inequality. -/
theorem coneCube_middle_rpow_le_gradient_strip {U : Set (Vec d)} (hU : IsOpen U)
    (hd : 0 < d) {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {i : Fin d} {L : ℝ≥0} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    {x y x₀ : Vec d} {ρ t : ℝ} (ht : 0 < t)
    (hch : U ∩ Metric.ball x₀ ρ =
      {z ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ z)) < (Q *ᵥ z) i})
    (hx : x ∈ frontier U) (hy : y ∈ frontier U) (hx₀ : dist x x₀ < ρ / 4)
    (hy₀ : dist y x₀ < ρ / 4) (hxy : dist x y ≤ t)
    (htρ : (2 * ((d : ℝ) * (1 + (L : ℝ))) + 2) * t ≤ ρ / 4)
    {q : ℝ} (hq : 1 ≤ q) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : Continuous f) (hDf : HasWeakGradient U f Df) :
    let H := 2 * ((d : ℝ) * (1 + (L : ℝ))) + 1
    ‖(⨍ z in coneCube Q i L x t, f z) - ⨍ z in coneCube Q i L y t, f z‖ₑ ^ q ≤
      (2 : ℝ≥0∞) ^ q *
        (((volume (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ ^ (1 / q) +
          (volume (cube (0 : Vec d) t))⁻¹ ^ (1 / q)) *
          ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * (4 * (H + 1) * t)))) ^ q *
          ∫⁻ z in U ∩ (cube x (4 * (H + 1) * t) ∩ {v |
            coneRatio d L * t / 8 ≤ Metric.infDist v (frontier U) ∧
            Metric.infDist v (frontier U) ≤ 2 * (H + 1) * t}), ‖euclideanNorm (Df z)‖ₑ ^ q := by
  let H := 2 * ((d : ℝ) * (1 + (L : ℝ))) + 1
  let D := 4 * (H + 1) * t
  let c := coneCubeCenter Q i x (H * t)
  let T := cube c t
  let V := U ∩ (cube x D ∩ {v | coneRatio d L * t / 8 ≤ Metric.infDist v (frontier U) ∧
    Metric.infDist v (frontier U) ≤ 2 * (H + 1) * t})
  let K := (((volume (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ ^ (1 / q) +
      (volume (cube (0 : Vec d) t))⁻¹ ^ (1 / q)) *
      ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * D))) ^ q
  let I := ∫⁻ z in V, ‖euclideanNorm (Df z)‖ₑ ^ q
  have hκ := coneRatio_pos d L
  have hD : 0 < D := by dsimp [D,H]; positivity
  have hxyh := coneCube_middleHulls_subset_strip hU hQ hγ ht hch hx hy hx₀ hy₀ hxy htρ
  have hstep (w : Vec d) (hw : convexHull ℝ (coneCube Q i L w t ∪ T) ⊆ V) :
      ‖(⨍ z in coneCube Q i L w t, f z) - ⨍ z in T, f z‖ₑ ^ q ≤ K * I := by
    have h := enorm_cubeAverage_sub_rpow_le_gradient (a := coneCubeCenter Q i w t)
      (b := c) (R := coneRatio d L * t) (S := t) (z := x) (D := D) (by positivity) ht hD hd
      inter_subset_left hw (hw.trans (inter_subset_right.trans inter_subset_left)) hq hf hDf
    simpa only [coneCube, T, K, I, volume_cube_eq_ofReal_pow] using h
  have hxT := hstep x hxyh.1
  have hyT := hstep y hxyh.2
  let mx := ⨍ z in coneCube Q i L x t, f z
  let my := ⨍ z in coneCube Q i L y t, f z
  let mT := ⨍ z in T, f z
  change ‖mx - my‖ₑ ^ q ≤ (2 : ℝ≥0∞) ^ q * K * I
  have hle : ‖mx - my‖ₑ ≤ ‖mx - mT‖ₑ + ‖my - mT‖ₑ := by
    rw [show mx - my = (mx - mT) - (my - mT) by ring]
    exact enorm_sub_le
  calc ‖mx - my‖ₑ ^ q ≤ (‖mx - mT‖ₑ + ‖my - mT‖ₑ) ^ q :=
        ENNReal.rpow_le_rpow hle (by linarith)
    _ ≤ (2 : ℝ≥0∞) ^ (q - 1) * (‖mx - mT‖ₑ ^ q + ‖my - mT‖ₑ ^ q) :=
        ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
    _ ≤ (2 : ℝ≥0∞) ^ (q - 1) * (K * I + K * I) :=
        mul_le_mul' le_rfl (add_le_add hxT hyT)
    _ = _ := by
      rw [show (2 : ℝ≥0∞) ^ q = 2 ^ (q - 1 + 1) by congr 1; ring,
        ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
      ring

/-- The one-scale first-order estimate integrated over a chart. The volume growth of the
boundary cubes bounds the number of occurrences of each point of the distance strip. -/
theorem lintegral_coneIncrement_rpow_le_gradient_strip {U : Set (Vec d)} (hU : IsOpen U)
    (hd : 0 < d) {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {i : Fin d} {L : ℝ≥0} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    {x₀ : Vec d} {ρ t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀ρ : t₀ ≤ ρ / 4) (j : ℕ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤)
    {M : ℝ≥0∞} (hM : ∀ z, μH[(d : ℝ) - 1]
      (frontier U ∩ cube z (4 * (t₀ * (2⁻¹ : ℝ) ^ j))) ≤ M)
    {q : ℝ} (hq : 1 ≤ q) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : Continuous f) (hDf : HasWeakGradient U f Df)
    {H : Vec d → ℝ≥0∞} (hH : Measurable H)
    (hHae : H =ᵐ[volume.restrict U] fun z => ‖euclideanNorm (Df z)‖ₑ ^ q) :
    let t := t₀ * (2⁻¹ : ℝ) ^ j
    (∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), coneIncrement Q i L t₀ f x j ^ q
        ∂μH[(d : ℝ) - 1]) ≤
      (((volume (cube (0 : Vec d) (coneRatio d L * (t / 2))))⁻¹ ^ (1 / q) +
          (volume (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ ^ (1 / q)) *
        ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * (4 * t)))) ^ q *
        (M * ∫⁻ z in U ∩ {y | coneRatio d L * t / 8 ≤ Metric.infDist y (frontier U) ∧
          Metric.infDist y (frontier U) ≤ 2 * t}, H z) := by
  let t := t₀ * (2⁻¹ : ℝ) ^ j
  have ht : 0 < t := by dsimp [t]; positivity
  have htρ : t ≤ ρ / 4 := (mul_le_of_le_one_right ht₀.le
    (pow_le_one₀ (by norm_num) (by norm_num))).trans ht₀ρ
  let Γ := frontier U ∩ Metric.ball x₀ (ρ / 4)
  have hΓ : MeasurableSet Γ := isClosed_frontier.measurableSet.inter Metric.isOpen_ball.measurableSet
  let σ := (μH[(d : ℝ) - 1] : Measure (Vec d)).restrict Γ
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  let S := U ∩ {y | coneRatio d L * t / 8 ≤ Metric.infDist y (frontier U) ∧
    Metric.infDist y (frontier U) ≤ 2 * t}
  let K := (((volume (cube (0 : Vec d) (coneRatio d L * (t / 2))))⁻¹ ^ (1 / q) +
          (volume (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ ^ (1 / q)) *
        ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * (4 * t)))) ^ q
  have hK : K ≠ ⊤ := by
    have hκ := coneRatio_pos d L
    have hq0 : 0 < q := by linarith
    dsimp only [K]
    refine ENNReal.rpow_ne_top_of_nonneg hq0.le
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) ENNReal.ofReal_ne_top)
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.inv_ne_top.2 (volume_cube_ne_zero _ (by positivity)))
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.inv_ne_top.2 (volume_cube_ne_zero _ (by positivity)))
  have hpt : ∀ᵐ x ∂σ, coneIncrement Q i L t₀ f x j ^ q ≤
      K * ∫⁻ z in cube x (4 * t), H z ∂volume.restrict S := by
    filter_upwards [ae_restrict_mem hΓ] with x hx
    have h := coneCube_increment_rpow_le_gradient_strip hU hd hQ hγ ht htρ hch
      hx.1 (Metric.mem_ball.1 hx.2) hq hf hDf
    simp only [coneIncrement, coneMean]
    rw [show t₀ * (2⁻¹ : ℝ) ^ (j+1) = t / 2 by
      dsimp [t]; rw [pow_succ]; ring]
    have hsets : U ∩ (cube x (4 * t) ∩ {y | coneRatio d L * t / 8 ≤
        Metric.infDist y (frontier U) ∧ Metric.infDist y (frontier U) ≤ 2 * t}) =
        cube x (4 * t) ∩ S := by ext y; simp only [S, mem_inter_iff]; tauto
    rw [hsets] at h
    have hsub : cube x (4 * t) ∩ S ⊆ U := inter_subset_right.trans inter_subset_left
    have he : (∫⁻ z in cube x (4 * t) ∩ S, H z) =
        ∫⁻ z in cube x (4 * t) ∩ S, ‖euclideanNorm (Df z)‖ₑ ^ q :=
      lintegral_congr_ae (hHae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
    refine h.trans_eq ?_
    rw [← he, Measure.restrict_restrict (measurableSet_cube _ _)]
  change (∫⁻ x, coneIncrement Q i L t₀ f x j ^ q ∂σ) ≤ K * (M * ∫⁻ z in S, H z)
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ hK]
  refine mul_le_mul' le_rfl (lintegral_movingCube_le σ (volume.restrict S) (4*t) ?_ hH)
  intro z
  rw [Measure.restrict_apply (measurableSet_cube _ _)]
  exact (measure_mono (show cube z (4*t) ∩ Γ ⊆ frontier U ∩ cube z (4*t)
    from fun _ h => ⟨h.2.1, h.1⟩)).trans (hM z)

private theorem inv_cube_volume_rpow_scale {a t q : ℝ} (ha : 0 < a) (ht : 0 < t) (_hq : 0 < q) :
    (volume (cube (0 : Vec d) (a * t)))⁻¹ ^ (1 / q) =
      ENNReal.ofReal (a ^ (-(d : ℝ) / q)) * ENNReal.ofReal (t ^ (-(d : ℝ) / q)) := by
  rw [volume_cube_eq_ofReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg,
    ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (mul_pos ha ht),
    show -(d : ℝ) * (1 / q) = -(d : ℝ) / q by ring,
    Real.mul_rpow ha.le ht.le, ENNReal.ofReal_mul (by positivity)]

/-- Homogeneity of the one-scale prefactor, before integrating over boundary
points. The factor at scale `t` is proportional to `t^(q-d)`. -/
private theorem exists_twoCube_gradient_scale (d : ℕ) {a b D q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hq : 1 ≤ q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t →
      (((volume (cube (0 : Vec d) (a * t)))⁻¹ ^ (1 / q) +
          (volume (cube (0 : Vec d) (b * t)))⁻¹ ^ (1 / q)) *
        ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * (D * t)))) ^ q =
        ENNReal.ofReal A * ENNReal.ofReal (t ^ (q - (d : ℝ))) := by
  let P := a ^ (-(d : ℝ) / q) + b ^ (-(d : ℝ) / q)
  let B := (2 : ℝ) ^ d * (Real.sqrt d * D)
  have hq0 : 0 < q := by linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨(P * B) ^ q, by positivity, fun t ht => ?_⟩
  rw [inv_cube_volume_rpow_scale ha ht hq0,
    inv_cube_volume_rpow_scale hb ht hq0, ← add_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (2 : ℝ) ^ d * (Real.sqrt d * (D * t)) = B * t by dsimp [B]; ring,
    ← ENNReal.ofReal_mul hP, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le]
  rw [
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show P * t ^ (-(d : ℝ) / q) * (B * t) =
      (P * B) * (t ^ (-(d : ℝ) / q) * t) by ring, Real.mul_rpow (by positivity) (by positivity),
    show t ^ (-(d : ℝ) / q) * t = t ^ (-(d : ℝ) / q + 1) by
      rw [Real.rpow_add ht, Real.rpow_one],
    ← Real.rpow_mul ht.le, show (-(d : ℝ) / q + 1) * q = q - (d : ℝ) by field_simp; ring]

/-- The one-scale prefactor for successive cone cubes. -/
theorem exists_coneIncrement_gradient_scale (d : ℕ) (L : ℝ≥0) {q : ℝ} (hq : 1 ≤ q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t →
      (((volume (cube (0 : Vec d) (coneRatio d L * (t / 2))))⁻¹ ^ (1 / q) +
          (volume (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ ^ (1 / q)) *
        ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * (4 * t)))) ^ q =
        ENNReal.ofReal A * ENNReal.ofReal (t ^ (q - (d : ℝ))) := by
  obtain ⟨A, hA, h⟩ := exists_twoCube_gradient_scale d (a := coneRatio d L / 2)
    (b := coneRatio d L) (D := 4) (half_pos (coneRatio_pos d L)) (coneRatio_pos d L)
    (by norm_num) hq
  refine ⟨A, hA, fun t ht => ?_⟩
  rw [show coneRatio d L * (t / 2) = (coneRatio d L / 2) * t by ring]
  exact h t ht

/-! ## Summing the increments -/

/-- The weighted sum of first-order cone increments. The powers of each scale
cancel, leaving the sum over the distance strips. Their overlap is bounded. -/
theorem exists_tsum_lintegral_coneIncrement_le_gradient
    {U : Set (Vec d)} (hUo : IsOpen U) {x₀ : Vec d} {ρ : ℝ} {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {y ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀ρ : t₀ ≤ ρ / 4) (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ (z : Vec d) (r : ℝ), 0 ≤ r →
      μH[(d : ℝ) - 1] (frontier U ∩ cube z r) ≤ ENNReal.ofReal C * ENNReal.ofReal r ^ (d - 1))
    (hd : 1 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d),
        Continuous f → HasWeakGradient U f Df →
      ∑' j, ((2 : ℝ≥0∞) ^ (q - 1)) ^ j *
        ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), coneIncrement Q i L t₀ f x j ^ q
          ∂μH[(d : ℝ) - 1] ≤
        K * ∫⁻ z in U, ‖euclideanNorm (Df z)‖ₑ ^ q := by
  obtain ⟨A, hA, hscale⟩ := exists_coneIncrement_gradient_scale d L hq.le
  let κ := coneRatio d L
  have hκ : 0 < κ := coneRatio_pos d L
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < (κ / 8) / 2 by positivity)
    (by norm_num : (2⁻¹ : ℝ) < 1)
  have hN' : 2 * (2⁻¹ : ℝ) ^ N < κ / 8 := by
    have h := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hN
    simpa only [mul_comm] using h
  let D := A * C * (4 : ℝ) ^ (d - 1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let K := ENNReal.ofReal D * ENNReal.ofReal t₀ ^ (q - 1)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
  have hNt : (N : ℝ≥0∞) ≠ ⊤ := by simp
  refine ⟨K * (N : ℝ≥0∞), ENNReal.mul_ne_top hK hNt, fun f Df hf hDf => ?_⟩
  let G : Vec d → ℝ≥0∞ := fun z => ‖euclideanNorm (Df z)‖ₑ ^ q
  have hG : AEMeasurable G (volume.restrict U) :=
    (aestronglyMeasurable_euclideanNorm_of_hasWeakGradient hDf).aemeasurable.enorm.pow_const q
  let H := hG.mk G
  have hHm : Measurable H := hG.measurable_mk
  have hHe : H =ᵐ[volume.restrict U] G := hG.ae_eq_mk.symm
  let t (j : ℕ) := t₀ * (2⁻¹ : ℝ) ^ j
  let S (j : ℕ) :=
    {z : Vec d | (κ / 8) * t j ≤ Metric.infDist z (frontier U) ∧
      Metric.infDist z (frontier U) ≤ 2 * t j}
  let b := (2 : ℝ≥0∞) ^ (q - 1)
  have hb0 : b ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have hbt : b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
  have hsum (j : ℕ) :
      b ^ j * (∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4), coneIncrement Q i L t₀ f x j ^ q
          ∂μH[(d : ℝ) - 1]) ≤ K * ∫⁻ z in S j, H z ∂volume.restrict U := by
    have h := lintegral_coneIncrement_rpow_le_gradient_strip hUo (by omega) hQ hγ
      ht₀ ht₀ρ j hch hfin (M := ENNReal.ofReal C * ENNReal.ofReal (4 * t j) ^ (d - 1))
      (fun z => hC z _ (by positivity)) hq.le hf hDf hHm hHe
    have ht : 0 < t j := by dsimp [t]; positivity
    dsimp only at h
    change _ ≤ _ * (_ * ∫⁻ z in _, H z) at h
    have heS : U ∩ {y | coneRatio d L * t j / 8 ≤ Metric.infDist y (frontier U) ∧
        Metric.infDist y (frontier U) ≤ 2 * t j} = S j ∩ U := by
      ext z
      simp [S, κ, show coneRatio d L * t j / 8 = (coneRatio d L / 8) * t j by ring, and_comm]
    rw [hscale (t j) ht, heS] at h
    have hSm : MeasurableSet (S j) :=
      (measurableSet_le measurable_const (Metric.continuous_infDist_pt _).measurable).inter
        (measurableSet_le (Metric.continuous_infDist_pt _).measurable measurable_const)
    rw [← Measure.restrict_restrict hSm] at h
    refine (mul_le_mul' le_rfl h).trans_eq ?_
    have he : ENNReal.ofReal A * ENNReal.ofReal (t j ^ (q - (d : ℝ))) *
        (ENNReal.ofReal C * ENNReal.ofReal (4 * t j) ^ (d - 1)) =
        ENNReal.ofReal D * ENNReal.ofReal (t j) ^ (q - 1) := by
      simp only [← ENNReal.ofReal_pow (by positivity : 0 ≤ 4 * t j)]
      rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hC0,
        ← ENNReal.ofReal_mul (mul_nonneg hA (Real.rpow_nonneg ht.le _)),
        ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.ofReal_mul hD]
      congr 1
      rw [mul_pow, show A * t j ^ (q - (d : ℝ)) * (C * (4 ^ (d - 1) * t j ^ (d - 1))) =
        D * (t j ^ (q - (d : ℝ)) * t j ^ (d - 1)) by dsimp [D]; ring,
        ← Real.rpow_natCast, ← Real.rpow_add ht, Nat.cast_sub hd, Nat.cast_one]
      congr 2
      ring
    have hcancel : b ^ j * ENNReal.ofReal (t j) ^ (q - 1) = ENNReal.ofReal t₀ ^ (q - 1) := by
      dsimp only [t]
      rw [ofReal_mul_inv_two_pow_rpow ht₀, show (2 : ℝ≥0∞) ^ (-(q-1)) = b⁻¹ by
        rw [ENNReal.rpow_neg]]
      rw [mul_left_comm, ← mul_pow, ENNReal.mul_inv_cancel hb0 hbt, one_pow, mul_one]
    calc _ = b ^ j * (ENNReal.ofReal A * ENNReal.ofReal (t j ^ (q - (d : ℝ))) *
          (ENNReal.ofReal C * ENNReal.ofReal (4 * t j) ^ (d - 1))) *
          ∫⁻ z in S j, H z ∂volume.restrict U := by ring
      _ = _ := by rw [he, mul_left_comm (b ^ j), hcancel]
  calc _ ≤ ∑' j, K * ∫⁻ z in S j, H z ∂volume.restrict U :=
        ENNReal.tsum_le_tsum hsum
    _ ≤ K * ((N : ℝ≥0∞) * ∫⁻ z, H z ∂volume.restrict U) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (tsum_lintegral_dyadicDistance_le (volume.restrict U)
        (Metric.continuous_infDist_pt _).measurable hHm (by norm_num) ht₀ hN')
    _ = _ := by rw [lintegral_congr_ae hHe, ← mul_assoc]

/-! ## Middle terms -/

/-- The one-scale middle term has two boundary multiplicity factors and one
gradient integral over the distance strip. -/
theorem lintegral_lintegral_coneMean_sub_le_gradient_strip
    {U : Set (Vec d)} (hU : IsOpen U) (hd : 0 < d) {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    {x₀ : Vec d} {ρ t : ℝ} (ht : 0 < t)
    (hch : U ∩ Metric.ball x₀ ρ =
      {z ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ z)) < (Q *ᵥ z) i})
    (htρ : (2 * ((d : ℝ) * (1 + (L : ℝ))) + 2) * t ≤ ρ / 4)
    (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤)
    {M : ℝ≥0∞} (hMt : M ≠ ⊤)
    (hM : ∀ z, μH[(d : ℝ) - 1] (frontier U ∩
      cube z (4 * (2 * ((d : ℝ) * (1 + (L : ℝ))) + 2) * t)) ≤ M)
    {q : ℝ} (hq : 1 ≤ q) {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : Continuous f) (hDf : HasWeakGradient U f Df)
    {E : Vec d → ℝ≥0∞} (hE : Measurable E)
    (hEae : E =ᵐ[volume.restrict U] fun z => ‖euclideanNorm (Df z)‖ₑ ^ q) :
    let H := 2 * ((d : ℝ) * (1 + (L : ℝ))) + 1
    let Γ := frontier U ∩ Metric.ball x₀ (ρ / 4)
    (∫⁻ x in Γ, ∫⁻ y in Γ, {p : Vec d × Vec d | dist p.1 p.2 ≤ t}.indicator
        (fun p => ‖(⨍ z in coneCube Q i L p.1 t, f z) -
          ⨍ z in coneCube Q i L p.2 t, f z‖ₑ ^ q) (x,y) ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1]) ≤
      (2 : ℝ≥0∞) ^ q *
        (((volume (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ ^ (1 / q) +
          (volume (cube (0 : Vec d) t))⁻¹ ^ (1 / q)) *
          ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * (4 * (H + 1) * t)))) ^ q *
        (M * M * ∫⁻ z in U ∩ {v | coneRatio d L * t / 8 ≤ Metric.infDist v (frontier U) ∧
          Metric.infDist v (frontier U) ≤ 2 * (H + 1) * t}, E z) := by
  let H := 2 * ((d : ℝ) * (1 + (L : ℝ))) + 1
  let D := 4 * (H + 1) * t
  let Γ := frontier U ∩ Metric.ball x₀ (ρ / 4)
  let S := U ∩ {v | coneRatio d L * t / 8 ≤ Metric.infDist v (frontier U) ∧
    Metric.infDist v (frontier U) ≤ 2 * (H + 1) * t}
  let σ := (μH[(d : ℝ) - 1] : Measure (Vec d)).restrict Γ
  have hΓ : MeasurableSet Γ := isClosed_frontier.measurableSet.inter Metric.isOpen_ball.measurableSet
  have : IsFiniteMeasure σ := isFiniteMeasure_restrict.2
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  let K := (2 : ℝ≥0∞) ^ q *
        (((volume (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ ^ (1 / q) +
          (volume (cube (0 : Vec d) t))⁻¹ ^ (1 / q)) *
          ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * D))) ^ q
  have hK : K ≠ ⊤ := by
    have hκ := coneRatio_pos d L
    dsimp only [K]
    apply ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
    refine ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) ENNReal.ofReal_ne_top)
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.inv_ne_top.2 (volume_cube_ne_zero _ (by positivity)))
    · exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (ENNReal.inv_ne_top.2 (volume_cube_ne_zero _ ht))
  let I (x : Vec d) := ∫⁻ z in cube x D, E z ∂volume.restrict S
  let B : Set (Vec d × Vec d) := {p | dist p.1 p.2 ≤ t}
  let J (p : Vec d × Vec d) :=
    ‖(⨍ z in coneCube Q i L p.1 t, f z) - ⨍ z in coneCube Q i L p.2 t, f z‖ₑ ^ q
  have hMσ (z : Vec d) : σ (cube z D) ≤ M := by
    rw [Measure.restrict_apply (measurableSet_cube _ _)]
    exact (measure_mono (show cube z D ∩ Γ ⊆ frontier U ∩ cube z D
      from fun _ h => ⟨h.2.1, h.1⟩)).trans (by dsimp [D,H]; convert hM z using 2; ring)
  have hinner : ∀ᵐ x ∂σ, ∫⁻ y, B.indicator J (x,y) ∂σ ≤ K * I x * M := by
    filter_upwards [ae_restrict_mem hΓ] with x hx
    have hpt : ∀ᵐ y ∂σ, B.indicator J (x,y) ≤ (cube x D).indicator (fun _ => K * I x) y := by
      filter_upwards [ae_restrict_mem hΓ] with y hy
      by_cases hxy : dist x y ≤ t
      · have hyC : y ∈ cube x D := fun k => by
          have h := dist_le_pi_dist y x k
          rw [Real.dist_eq, dist_comm y x] at h
          have hH : 1 ≤ H := by
            dsimp [H]
            linarith [show 0 ≤ (d : ℝ) * (1 + (L : ℝ)) by positivity]
          dsimp [D]
          linarith [h.trans hxy, mul_le_mul_of_nonneg_right hH ht.le]
        rw [indicator_of_mem (show (x,y) ∈ B from hxy), indicator_of_mem hyC]
        have hp := coneCube_middle_rpow_le_gradient_strip hU hd hQ hγ ht hch hx.1 hy.1
          hx.2 hy.2 hxy htρ hq hf hDf
        have heS : U ∩ (cube x D ∩ {v | coneRatio d L * t / 8 ≤
            Metric.infDist v (frontier U) ∧ Metric.infDist v (frontier U) ≤ 2 * (H+1)*t}) =
            cube x D ∩ S := by ext z; simp only [S, mem_inter_iff]; tauto
        have hsub : cube x D ∩ S ⊆ U := inter_subset_right.trans inter_subset_left
        have he := lintegral_congr_ae (hEae.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
        change J (x,y) ≤ K * I x
        change J (x,y) ≤ K * ∫⁻ z in U ∩ (cube x D ∩ _), ‖euclideanNorm (Df z)‖ₑ ^ q at hp
        rw [heS, ← he, ← Measure.restrict_restrict (measurableSet_cube _ _)] at hp
        exact hp
      · rw [indicator_of_notMem (show (x,y) ∉ B from hxy)]
        exact bot_le
    exact (lintegral_mono_ae hpt).trans ((lintegral_indicator_const_le _ _).trans
      (mul_le_mul' le_rfl (hMσ x)))
  change (∫⁻ x, ∫⁻ y, B.indicator J (x,y) ∂σ ∂σ) ≤ K * (M*M* ∫⁻ z in S, E z)
  refine (lintegral_mono_ae hinner).trans ?_
  calc _ = ∫⁻ x, (K * M) * I x ∂σ := lintegral_congr fun x => by ring
    _ ≤ K * (M * M * ∫⁻ z in S, E z) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top hK hMt)]
      have h := lintegral_movingCube_le σ (volume.restrict S) D hMσ hE
      exact (mul_le_mul' le_rfl h).trans_eq (by ring)

/-- The middle terms summed over all shells at order one. Each weighted
term is bounded by a fixed multiple of the gradient integral over a dyadic
distance strip. The strips have uniformly bounded overlap. -/
theorem exists_tsum_lintegral_lintegral_coneMean_sub_le_gradient
    {U : Set (Vec d)} (hUo : IsOpen U) {x₀ : Vec d} {ρ : ℝ} {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hch : U ∩ Metric.ball x₀ ρ =
      {z ∈ Metric.ball x₀ ρ | γ (coordsExcept i (Q *ᵥ z)) < (Q *ᵥ z) i})
    {t₀ : ℝ} (ht₀ : 0 < t₀)
    (ht₀ρ : (2 * ((d : ℝ) * (1 + (L : ℝ))) + 2) * t₀ ≤ ρ / 4)
    (hfin : μH[(d : ℝ) - 1] (frontier U) ≠ ⊤)
    {C : ℝ} (_hC0 : 0 ≤ C) (hC : ∀ (z : Vec d) (r : ℝ), 0 ≤ r →
      μH[(d : ℝ) - 1] (frontier U ∩ cube z r) ≤ ENNReal.ofReal C * ENNReal.ofReal r ^ (d - 1))
    (hd : 1 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d),
      Continuous f → HasWeakGradient U f Df →
      ∑' k, ENNReal.ofReal (t₀ * (2⁻¹ : ℝ) ^ (k + 1)) ^ (-((d : ℝ) - 1 + (q - 1))) *
        ∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4),
          ∫⁻ y in frontier U ∩ Metric.ball x₀ (ρ / 4),
            {p : Vec d × Vec d | dist p.1 p.2 ≤ t₀ * (2⁻¹ : ℝ) ^ k}.indicator
              (fun p => ‖coneMean Q i L t₀ f p.1 k - coneMean Q i L t₀ f p.2 k‖ₑ ^ q) (x,y)
              ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1] ≤
        K * ∫⁻ z in U, ‖euclideanNorm (Df z)‖ₑ ^ q := by
  let κ := coneRatio d L
  let H := 2 * ((d : ℝ) * (1 + (L : ℝ))) + 1
  let D := 4 * (H + 1)
  have hκ : 0 < κ := coneRatio_pos d L
  have hH : 0 < H := by dsimp [H]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨A, hA, hscale⟩ := exists_twoCube_gradient_scale d (a := κ) (b := 1) (D := D)
    hκ one_pos hD hq.le
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one
    (show 0 < (κ / 8) / (2 * (H + 1)) by positivity) (by norm_num : (2⁻¹ : ℝ) < 1)
  have hN' : 2 * (H + 1) * (2⁻¹ : ℝ) ^ N < κ / 8 := by
    simpa only [mul_comm] using (lt_div_iff₀ (show 0 < 2 * (H + 1) by positivity)).1 hN
  let n := d - 1
  let s := (d : ℝ) - 1 + (q - 1)
  have hs : 0 ≤ s := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    dsimp [s]; linarith
  let B : ℝ≥0∞ := ENNReal.ofReal C * ENNReal.ofReal D ^ n
  let K : ℝ≥0∞ := (ENNReal.ofReal (2⁻¹ : ℝ)) ^ (-s) * (2 : ℝ≥0∞) ^ q * ENNReal.ofReal A * B * B
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero
      (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))) ENNReal.ofReal_ne_top) hB) hB
  refine ⟨K * (N : ℝ≥0∞), ENNReal.mul_ne_top hK (by simp), fun f Df hf hDf => ?_⟩
  let G : Vec d → ℝ≥0∞ := fun z => ‖euclideanNorm (Df z)‖ₑ ^ q
  have hG : AEMeasurable G (volume.restrict U) :=
    (aestronglyMeasurable_euclideanNorm_of_hasWeakGradient hDf).aemeasurable.enorm.pow_const q
  let E := hG.mk G
  have hE : Measurable E := hG.measurable_mk
  have hEe : E =ᵐ[volume.restrict U] G := hG.ae_eq_mk.symm
  let t (k : ℕ) := t₀ * (2⁻¹ : ℝ) ^ k
  let S (k : ℕ) := {z : Vec d | (κ / 8) * t k ≤ Metric.infDist z (frontier U) ∧
    Metric.infDist z (frontier U) ≤ 2 * (H + 1) * t k}
  let M (k : ℕ) := ENNReal.ofReal C * ENNReal.ofReal (D * t k) ^ n
  have ht (k : ℕ) : 0 < t k := by dsimp [t]; positivity
  have hM (k : ℕ) : M k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hsum (k : ℕ) : ENNReal.ofReal (t (k + 1)) ^ (-s) *
        (∫⁻ x in frontier U ∩ Metric.ball x₀ (ρ / 4),
          ∫⁻ y in frontier U ∩ Metric.ball x₀ (ρ / 4),
            {p : Vec d × Vec d | dist p.1 p.2 ≤ t k}.indicator
              (fun p => ‖coneMean Q i L t₀ f p.1 k - coneMean Q i L t₀ f p.2 k‖ₑ ^ q) (x,y)
              ∂μH[(d : ℝ) - 1] ∂μH[(d : ℝ) - 1]) ≤
      K * ∫⁻ z in S k, E z ∂volume.restrict U := by
    have htρ : (2 * ((d : ℝ) * (1 + (L : ℝ))) + 2) * t k ≤ ρ / 4 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht₀ρ
      exact mul_le_of_le_one_right ht₀.le (pow_le_one₀ (by norm_num) (by norm_num))
    have h := lintegral_lintegral_coneMean_sub_le_gradient_strip hUo (by omega) hQ hγ
      (ht k) hch htρ hfin (M := M k) (hM k) (fun z => by
        simpa only [M, D, H, n, show 2 * ((d : ℝ) * (1 + (L : ℝ))) + 2 =
          2 * ((d : ℝ) * (1 + (L : ℝ))) + 1 + 1 by ring] using hC z (D * t k) (by positivity))
      hq.le hf hDf hE hEe
    dsimp only at h
    change _ ≤ (2 : ℝ≥0∞) ^ q *
      (((volume (cube (0 : Vec d) (κ * t k)))⁻¹ ^ (1 / q) +
        (volume (cube (0 : Vec d) (t k)))⁻¹ ^ (1 / q)) *
        ENNReal.ofReal ((2 : ℝ) ^ d * (Real.sqrt d * (D * t k)))) ^ q *
        (M k * M k * ∫⁻ z in _, E z) at h
    have hc := hscale (t k) (ht k)
    rw [one_mul] at hc
    rw [hc] at h
    have heS : U ∩ {v | κ * t k / 8 ≤ Metric.infDist v (frontier U) ∧
        Metric.infDist v (frontier U) ≤ 2 * (H + 1) * t k} = S k ∩ U := by
      ext z
      simp only [S, mem_inter_iff, mem_ofPred_eq, show κ * t k / 8 = (κ / 8) * t k by ring]
      tauto
    rw [heS, ← Measure.restrict_restrict (show MeasurableSet (S k) from
      (measurableSet_le measurable_const (Metric.continuous_infDist_pt _).measurable).inter
        (measurableSet_le (Metric.continuous_infDist_pt _).measurable measurable_const))] at h
    have htk : t (k + 1) = (2⁻¹ : ℝ) * t k := by dsimp [t]; rw [pow_succ]; ring
    have ht0 : ENNReal.ofReal (t k) ≠ 0 := (ENNReal.ofReal_pos.2 (ht k)).ne'
    have hMt : M k = B * ENNReal.ofReal (t k) ^ (n : ℝ) := by
      dsimp only [M, B]
      rw [ENNReal.ofReal_mul hD.le, mul_pow, ENNReal.rpow_natCast]; ring
    have hpow : ENNReal.ofReal (t k) ^ (-s) * ENNReal.ofReal (t k) ^ (q - (d : ℝ)) *
        ENNReal.ofReal (t k) ^ (n : ℝ) * ENNReal.ofReal (t k) ^ (n : ℝ) = 1 := by
      rw [← ENNReal.rpow_add _ _ ht0 ENNReal.ofReal_ne_top,
        ← ENNReal.rpow_add _ _ ht0 ENNReal.ofReal_ne_top,
        ← ENNReal.rpow_add _ _ ht0 ENNReal.ofReal_ne_top,
        show -s + (q - (d : ℝ)) + (n : ℝ) + (n : ℝ) = 0 by
          dsimp [s,n]; rw [Nat.cast_sub hd, Nat.cast_one]; ring, ENNReal.rpow_zero]
    refine (mul_le_mul' le_rfl h).trans_eq ?_
    rw [htk, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), ENNReal.mul_rpow_of_ne_zero (by norm_num) ht0 _]
    rw [hMt, ← ENNReal.ofReal_rpow_of_pos (ht k)]
    calc _ = K * (ENNReal.ofReal (t k) ^ (-s) * ENNReal.ofReal (t k) ^ (q - (d : ℝ)) *
        ENNReal.ofReal (t k) ^ (n : ℝ) * ENNReal.ofReal (t k) ^ (n : ℝ)) *
          ∫⁻ z in S k, E z ∂volume.restrict U := by dsimp only [K]; ring
      _ = _ := by rw [hpow, mul_one]
  calc _ ≤ ∑' k, K * ∫⁻ z in S k, E z ∂volume.restrict U := ENNReal.tsum_le_tsum hsum
    _ ≤ K * ((N : ℝ≥0∞) * ∫⁻ z, E z ∂volume.restrict U) := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul' le_rfl (tsum_lintegral_dyadicDistance_le (volume.restrict U)
        (Metric.continuous_infDist_pt _).measurable hE (by positivity) ht₀ hN')
    _ = _ := by rw [lintegral_congr_ae hEe, ← mul_assoc]

end QSH
