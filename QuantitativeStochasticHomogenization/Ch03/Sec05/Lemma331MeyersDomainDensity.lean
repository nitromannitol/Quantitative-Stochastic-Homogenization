import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331MeyersDomainChart
import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinderDensity
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoliLemma

/-!
# Lemma 3.31: boundary density of `B_t ∩ U`, uniform in `t`

Filled gap (L331-unif), Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (pp. 111–112), piece
`g4` of the boundary Meyers estimate (`BoundaryMeyersStatement`, ROUTE A: the domain of
Theorem C.7 is `D_t = B_t ∩ U` itself).

For a `C^{1,γ}` domain `U` with `0 ∈ ∂U` there is `T > 0` such that for `t ∈ (0, T]`, `D_t` has
boundary density `(1/64)^d` up to the scale `2t` and `|B_{t/8}| ≤ |D_t|`
(`exists_hasBoundaryDensity_ball_inter`). The constant does not depend on `t` or on `U`.

The proof covers the three kinds of boundary points of `D_t` (the sphere points, the `∂U` points
and the corner points `∂B_t ∩ ∂U`) at once:
* interior density: `D_t` is star-shaped with respect to a ball `B_{t/8}(p)`
  (`exists_starShaped_ball_inter`); for `z ∈ closure D_t`, `y ∈ D_t` close to `z` and
  `λ = r/(8t)`, the ball `(1 - λ) y + λ B_{t/8}(p)` of radius `r/64` lies in `B_r(z) ∩ D_t`
  (`density_of_starShaped`);
* exterior density: at `z ∈ B_t \ U` the same argument runs in `B_t \ U`, which is star-shaped
  with respect to a ball (`exists_starShaped_ball_diff`); at `|z| = t` the ball
  `B_{r/64}(z + (r/2t) z)` lies in `B_r(z) \ B_t`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH

namespace Lemma331MeyersDomain

variable {d : ℕ}

private theorem isOpen_ball_md (z : Vec d) (r : ℝ) : IsOpen (ball z r) := by
  have hc : Continuous fun y : Vec d => euclideanNorm (y - z) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact isOpen_lt hc continuous_const

private theorem euclideanNorm_smul_md (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  have h : euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [euclideanNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, euclideanNorm]

/-- `|x - z| ≤ |x - y| + |y - z|`. -/
private theorem euclideanNorm_sub_le_add (x y z : Vec d) :
    euclideanNorm (x - z) ≤ euclideanNorm (x - y) + euclideanNorm (y - z) := by
  have := euclideanNorm_add_le (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

/-- **Density in a set star-shaped with respect to a ball.** If `S ⊆ B_t`, `B_{t/8}(p) ⊆ S` and
`[w, y] ⊆ S` for `w ∈ B_{t/8}(p)`, `y ∈ S`, then at every `z ∈ closure S` and `0 < r ≤ 2t`,
`(1/64)^d |B_r| ≤ |B_r(z) ∩ S|`. -/
theorem density_of_starShaped {S : Set (Vec d)} {t : ℝ} (ht : 0 < t) {p : Vec d}
    (hS : S ⊆ ball 0 t) (hp : ball p (t / 8) ⊆ S)
    (hseg : ∀ y ∈ S, ∀ w ∈ ball p (t / 8), segment ℝ w y ⊆ S) {z : Vec d}
    (hz : z ∈ closure S) {r : ℝ} (hr : 0 < r) (hrt : r ≤ 2 * t) :
    (1 / 64 : ℝ) ^ d * volume.real (ball z r) ≤ volume.real (ball z r ∩ S) := by
  obtain ⟨y, hyz, hyS⟩ := mem_closure_iff_nhds.1 hz (ball z (r / 16))
    ((isOpen_ball_md z _).mem_nhds (by
      change euclideanNorm (z - z) < r / 16
      rw [sub_self, show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot]]
      positivity))
  have hpS : p ∈ ball (0 : Vec d) t := hS (hp (by
    change euclideanNorm (p - p) < t / 8
    rw [sub_self, show euclideanNorm (0 : Vec d) = 0 by simp [euclideanNorm, euclideanSq, dot]]
    positivity))
  have hyt : euclideanNorm y < t := by simpa [ball] using hS hyS
  have hpt : euclideanNorm p < t := by simpa [ball] using hpS
  set l := r / (8 * t) with hldef
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 / 4 := by
    rw [hldef, div_le_iff₀ (by positivity)]
    linarith
  set c := (1 - l) • y + l • p with hcdef
  refine GraphCylinderGeometry.density_of_ball_subset (c := c) hr (by norm_num) inter_subset_left ?_
  intro q hq
  have hq' : euclideanNorm (q - c) < r / 64 := by
    have : euclideanNorm (q - c) < 1 / 64 * r := hq
    linarith
  constructor
  · -- `|q - z| ≤ |q - c| + |c - y| + |y - z| < r/64 + r/4 + r/16`
    have hcy : euclideanNorm (c - y) ≤ r / 4 := by
      have e : c - y = l • (p - y) := by rw [hcdef]; module
      rw [e, euclideanNorm_smul_md, abs_of_pos hl0]
      have h1 := GraphCylinderGeometry.euclideanNorm_sub_le'' p y
      have h2 : l * euclideanNorm (p - y) ≤ l * (2 * t) :=
        mul_le_mul_of_nonneg_left (by linarith) hl0.le
      have h3 : l * (2 * t) = r / 4 := by rw [hldef]; field_simp; ring
      linarith
    have hyz' : euclideanNorm (y - z) < r / 16 := hyz
    have := euclideanNorm_sub_le_add q c z
    have := euclideanNorm_sub_le_add c y z
    change euclideanNorm (q - z) < r
    linarith
  · -- `q = (1 - l) y + l w` with `w = p + l⁻¹ (q - c) ∈ B_{t/8}(p)`
    set w := p + l⁻¹ • (q - c) with hwdef
    have hw : w ∈ ball p (t / 8) := by
      change euclideanNorm (w - p) < t / 8
      rw [hwdef, add_sub_cancel_left, euclideanNorm_smul_md, abs_of_pos (inv_pos.2 hl0)]
      rw [inv_mul_lt_iff₀ hl0]
      have : l * (t / 8) = r / 64 := by rw [hldef]; field_simp; ring
      linarith
    refine hseg y hyS w hw ⟨l, 1 - l, hl0.le, by linarith, by ring, ?_⟩
    rw [hwdef, hcdef, smul_add, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
    module

/-- **Exterior density at the sphere.** If `|z| = t` and `0 < r`, the ball `B_{r/64}(c)`,
`c = z + (r/2t) z`, lies in `B_r(z) \ B_t`. -/
theorem density_sphere {D : Set (Vec d)} {t : ℝ} (ht : 0 < t) (hD : D ⊆ ball 0 t) {z : Vec d}
    (hz : euclideanNorm z = t) {r : ℝ} (hr : 0 < r) :
    (1 / 64 : ℝ) ^ d * volume.real (ball z r) ≤ volume.real (ball z r \ D) := by
  set c := z + (r / (2 * t)) • z with hcdef
  have hcz : euclideanNorm (c - z) = r / 2 := by
    rw [hcdef, add_sub_cancel_left, euclideanNorm_smul_md, abs_of_pos (by positivity), hz]
    field_simp
  have hc : euclideanNorm c = t + r / 2 := by
    have e : c = (1 + r / (2 * t)) • z := by rw [hcdef]; module
    rw [e, euclideanNorm_smul_md, abs_of_pos (by positivity), hz]
    field_simp
  refine GraphCylinderGeometry.density_of_ball_subset (c := c) hr (by norm_num) sdiff_subset ?_
  intro q hq
  have hq' : euclideanNorm (q - c) < r / 64 := by
    have : euclideanNorm (q - c) < 1 / 64 * r := hq
    linarith
  constructor
  · have := euclideanNorm_sub_le_add q c z
    change euclideanNorm (q - z) < r
    linarith
  · intro hqD
    have hqt : euclideanNorm q < t := by simpa [ball] using hD hqD
    have h1 := euclideanNorm_sub_le_add c q 0
    rw [sub_zero, sub_zero, ← GraphCylinderGeometry.euclideanNorm_neg'' (c - q), neg_sub] at h1
    linarith

end Lemma331MeyersDomain

open Lemma331MeyersDomain

variable {d : ℕ}

/-- Filled gap (L331-unif): **boundary density of `B_t ∩ U` from the two star shapes.** If
`B_t ∩ U` and `B_t \ U` are star-shaped with respect to balls of radius `t/8` (as given by
`exists_starShaped_ball_inter` and `exists_starShaped_ball_diff`), then `B_t ∩ U` has boundary
density `(1/64)^d` up to the scale `2t` and `|B_{t/8}| ≤ |B_t ∩ U|`. -/
theorem hasBoundaryDensity_ball_inter_of_starShaped {U : Set (Vec d)} (hUo : IsOpen U) {t : ℝ}
    (ht : 0 < t)
    (hin : ∃ p : Vec d, ball p (t / 8) ⊆ ball 0 t ∩ U ∧
      ∀ y ∈ ball 0 t ∩ U, ∀ w ∈ ball p (t / 8), segment ℝ w y ⊆ ball 0 t ∩ U)
    (hout : ∃ p : Vec d, ball p (t / 8) ⊆ ball 0 t \ U ∧
      ∀ y ∈ ball 0 t \ U, ∀ w ∈ ball p (t / 8), segment ℝ w y ⊆ ball 0 t \ U) :
    HasBoundaryDensity (ball 0 t ∩ U) ((1 / 64 : ℝ) ^ d) (2 * t) ∧
      volume.real (ball (0 : Vec d) (t / 8)) ≤ volume.real (ball 0 t ∩ U) := by
  obtain ⟨p, hp, hseg⟩ := hin
  obtain ⟨p', hp', hseg'⟩ := hout
  have hDo : IsOpen (ball (0 : Vec d) t ∩ U) := (isOpen_ball_md 0 t).inter hUo
  refine ⟨fun z hz r hr hrt => ⟨?_, ?_⟩, ?_⟩
  · exact density_of_starShaped ht inter_subset_left hp hseg (frontier_subset_closure hz) hr hrt
  · have hzD : z ∉ ball (0 : Vec d) t ∩ U := fun h => (hDo.frontier_eq ▸ hz).2 h
    by_cases hzt : z ∈ ball (0 : Vec d) t
    · have hzU : z ∉ U := fun h => hzD ⟨hzt, h⟩
      refine (density_of_starShaped ht sdiff_subset hp' hseg' (subset_closure ⟨hzt, hzU⟩) hr
        hrt).trans (measureReal_mono ?_ (ne_top_of_le_ne_top
          (volume_ball_ne_top' z r) (measure_mono inter_subset_left)))
      exact fun q hq => ⟨hq.1, fun h => hq.2.2 h.2⟩
    · have hcl : z ∈ closure (ball (0 : Vec d) t) :=
        closure_mono inter_subset_left (frontier_subset_closure hz)
      have hle : euclideanNorm z ≤ t := by
        have hcl' : closure (ball (0 : Vec d) t) ⊆ {y | euclideanNorm y ≤ t} :=
          closure_minimal (fun y hy => by simpa [ball] using (le_of_lt (by simpa [ball] using hy)))
            (isClosed_le (by unfold euclideanNorm euclideanSq dot; fun_prop) continuous_const)
        exact hcl' hcl
      have hge : t ≤ euclideanNorm z := not_lt.1 fun h => hzt (by simpa [ball] using h)
      exact density_sphere ht inter_subset_left (le_antisymm hle hge) hr
  · have e1 := volume_real_ball_eq_unit p (show 0 < t / 8 by positivity)
    have e2 := volume_real_ball_eq_unit (0 : Vec d) (show 0 < t / 8 by positivity)
    rw [e2, ← e1]
    exact measureReal_mono hp (ne_top_of_le_ne_top (volume_ball_ne_top' 0 t)
      (measure_mono inter_subset_left))

/-- Filled gap (L331-unif): **boundary density of `B_t ∩ U`, uniform in `t`.** For a `C^{1,γ}`
domain `U` with `0 ∈ ∂U` there is `T > 0` such that for every `t ∈ (0, T]`, `B_t ∩ U` has
boundary density `(1/64)^d` up to the scale `2t` (at the sphere points, the `∂U` points and the
corner points `∂B_t ∩ ∂U`), and `|B_{t/8}| ≤ |B_t ∩ U|`. -/
theorem exists_hasBoundaryDensity_ball_inter {U : Set (Vec d)} {γ : NNReal}
    (hU : IsCkAlphaDomain 1 γ U) (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 < t → t ≤ T →
      HasBoundaryDensity (ball 0 t ∩ U) ((1 / 64 : ℝ) ^ d) (2 * t) ∧
      volume.real (ball (0 : Vec d) (t / 8)) ≤ volume.real (ball 0 t ∩ U) := by
  obtain ⟨ρ₁, hρ₁, hin⟩ := exists_starShaped_ball_inter hU h0
  obtain ⟨ρ₂, hρ₂, hout⟩ := exists_starShaped_ball_diff hU h0
  exact ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun t ht htT =>
    hasBoundaryDensity_ball_inter_of_starShaped hU.1 ht (hin t ht (htT.trans (min_le_left _ _)))
      (hout t ht (htT.trans (min_le_right _ _)))⟩

end QSH
